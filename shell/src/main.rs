//! `ironhttp --config <file.toml> [--check]`
//!
//! Validates the configuration (refusing to start on any error, TCB.md S-8), binds the listeners
//! and serves until SIGTERM or SIGINT, then shuts down gracefully. Logging: `tracing`, filtered by
//! RUST_LOG (default `info`), key=value text on stderr. Request and response octets are never logged.

use std::path::PathBuf;
use std::process::ExitCode;

use ironhttp_shell::{Config, Server};
use tracing::{error, info};

fn usage() -> ExitCode {
    eprintln!("usage: ironhttp --config <file.toml> [--check]");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    tracing_subscriber::fmt()
        .with_env_filter(tracing_subscriber::EnvFilter::try_from_default_env().unwrap_or_else(|_| "info".into()))
        .with_writer(std::io::stderr)
        .with_ansi(std::io::IsTerminal::is_terminal(&std::io::stderr()))
        .init();

    let mut path: Option<PathBuf> = None;
    let mut check_only = false;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "-c" | "--config" => match args.next() {
                Some(p) => path = Some(p.into()),
                None => return usage(),
            },
            "--check" => check_only = true,
            _ => return usage(),
        }
    }
    let Some(path) = path else { return usage() };

    let cfg = match Config::from_file(&path) {
        Ok(c) => c,
        Err(errs) => {
            for e in &errs {
                error!("invalid configuration: {}", e);
            }
            eprintln!("ironhttp: refusing to start: {} configuration error(s) in {}", errs.len(), path.display());
            return ExitCode::from(1);
        }
    };
    if check_only {
        println!("configuration OK");
        return ExitCode::SUCCESS;
    }

    let rt = match tokio::runtime::Builder::new_multi_thread().enable_all().build() {
        Ok(rt) => rt,
        Err(e) => {
            error!(error = %e, "cannot start the runtime");
            return ExitCode::from(1);
        }
    };
    rt.block_on(async move {
        let server = match Server::bind(cfg).await {
            Ok(s) => s,
            Err(e) => {
                error!(error = %e, "cannot bind");
                return ExitCode::from(1);
            }
        };
        server.run(shutdown_signal()).await;
        info!("stopped");
        ExitCode::SUCCESS
    })
}

async fn shutdown_signal() {
    use tokio::signal::unix::{signal, SignalKind};
    let mut term = match signal(SignalKind::terminate()) {
        Ok(s) => s,
        Err(e) => {
            error!(error = %e, "cannot install the SIGTERM handler; use SIGINT");
            let _ = tokio::signal::ctrl_c().await;
            return;
        }
    };
    tokio::select! {
        _ = term.recv() => info!("SIGTERM"),
        _ = tokio::signal::ctrl_c() => info!("SIGINT"),
    }
}
