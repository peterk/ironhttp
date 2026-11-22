//! ironhttp-shell: the UNVERIFIED tokio shell around the verified core (M5).
//!
//! The shell owns sockets, buffers, timeouts, configuration and logging. It parses no HTTP and
//! makes no forwarding decision: every octet written is one the core appended (TCB.md S-2, S-17).

pub mod config;
pub mod conn;

use std::future::Future;
use std::io;
use std::net::SocketAddr;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use tokio::net::TcpListener;
use tokio::sync::{watch, Semaphore};
use tracing::{info, warn};

pub use config::Config;

/// Bound listeners, ready to run.
pub struct Server {
    cfg: Arc<Config>,
    listeners: Vec<(TcpListener, Arc<config::Route>)>,
}

impl Server {
    /// Bind every listener of a validated configuration.
    pub async fn bind(cfg: Config) -> io::Result<Server> {
        let mut listeners = Vec::new();
        for r in &cfg.routes {
            let l = TcpListener::bind(r.listen).await?;
            info!(listen = %l.local_addr()?, upstream = %r.upstream_name, addrs = ?r.upstream_addrs, "listening");
            listeners.push((l, Arc::new(r.clone())));
        }
        Ok(Server { cfg: Arc::new(cfg), listeners })
    }

    /// The bound addresses, in configuration order (port 0 resolved).
    pub fn local_addrs(&self) -> Vec<SocketAddr> {
        self.listeners.iter().filter_map(|(l, _)| l.local_addr().ok()).collect()
    }

    /// Accept and serve until `shutdown` completes; then stop accepting, let connections finish
    /// their exchange for at most `shutdown_grace`, and return.
    pub async fn run<F: Future<Output = ()>>(self, shutdown: F) {
        let (tx, rx) = watch::channel(false);
        let max = self.cfg.max_connections;
        let sem = Arc::new(Semaphore::new(max));
        let next_id = Arc::new(AtomicU64::new(1));
        let mut accept_tasks = Vec::new();
        for (l, route) in self.listeners {
            let cfg = self.cfg.clone();
            let sem = sem.clone();
            let mut rx = rx.clone();
            let next_id = next_id.clone();
            accept_tasks.push(tokio::spawn(async move {
                loop {
                    // Max concurrent connections: wait for a permit before accepting.
                    let permit = tokio::select! {
                        p = sem.clone().acquire_owned() => match p { Ok(p) => p, Err(_) => break },
                        _ = rx.changed() => break,
                    };
                    let (sock, peer) = tokio::select! {
                        a = l.accept() => match a {
                            Ok(a) => a,
                            Err(e) => {
                                warn!(error = %e, "accept failed");
                                tokio::time::sleep(std::time::Duration::from_millis(50)).await;
                                continue;
                            }
                        },
                        _ = rx.changed() => break,
                    };
                    let id = next_id.fetch_add(1, Ordering::Relaxed);
                    let (route, cfg, rx2) = (route.clone(), cfg.clone(), rx.clone());
                    tokio::spawn(async move {
                        conn::serve(sock, peer, route, cfg, rx2, id).await;
                        drop(permit);
                    });
                }
            }));
        }
        shutdown.await;
        info!("shutdown: no longer accepting");
        let _ = tx.send(true);
        for t in accept_tasks {
            let _ = t.await;
        }
        let grace = self.cfg.timeouts.shutdown_grace;
        let done = tokio::time::timeout(grace, sem.acquire_many(max as u32)).await.is_ok();
        if done {
            info!("shutdown: all connections closed");
        } else {
            warn!(open = max - sem.available_permits(), "shutdown: grace period over, dropping connections");
        }
    }
}
