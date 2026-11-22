//! The shell with nginx 1.26.3 as the upstream (test code, unverified).
//!
//! Starts a private, unprivileged nginx (`/usr/sbin/nginx` or `nginx` on PATH) on 127.0.0.1 with
//! a temporary config, on the first free port from 18090 (IRONHTTP_SHELL_NGINX_PORT overrides),
//! and stops it at the end. The system nginx service is never touched. Skipped (with a note)
//! when no nginx binary is found.

mod common;

use std::net::SocketAddr;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::time::Duration;

use common::*;

struct Nginx {
    child: Child,
    dir: PathBuf,
    addr: SocketAddr,
}

impl Drop for Nginx {
    fn drop(&mut self) {
        let _ = Command::new("kill").arg("-QUIT").arg(self.child.id().to_string()).status();
        for _ in 0..50 {
            if let Ok(Some(_)) = self.child.try_wait() {
                break;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn nginx_bin() -> Option<PathBuf> {
    for p in ["/usr/sbin/nginx", "/usr/local/sbin/nginx", "/usr/bin/nginx"] {
        if std::path::Path::new(p).exists() {
            return Some(p.into());
        }
    }
    None
}

fn start_nginx() -> Option<Nginx> {
    let bin = nginx_bin()?;
    let first: u16 = std::env::var("IRONHTTP_SHELL_NGINX_PORT").ok().and_then(|v| v.parse().ok()).unwrap_or(18090);
    let port = (first..first + 20).find(|p| std::net::TcpListener::bind(("127.0.0.1", *p)).is_ok())?;
    let dir = std::env::temp_dir().join(format!("ironhttp-shell-nginx-{}-{}", std::process::id(), port));
    std::fs::create_dir_all(dir.join("www")).ok()?;
    std::fs::write(dir.join("www/small.txt"), "hello static\n").ok()?;
    let big: String = (1..=4000).map(|i| format!("line {:05} of the big static file for ironhttp M5.\n", i)).collect();
    std::fs::write(dir.join("www/big.txt"), big).ok()?;
    let d = dir.display();
    let conf = format!(
        r#"
daemon off;
master_process off;
worker_processes 1;
pid {d}/nginx.pid;
error_log {d}/error.log info;
events {{ worker_connections 256; }}
http {{
    access_log off;
    server_tokens off;
    client_body_temp_path {d}/tmp-body;
    proxy_temp_path       {d}/tmp-proxy;
    fastcgi_temp_path     {d}/tmp-fastcgi;
    uwsgi_temp_path       {d}/tmp-uwsgi;
    scgi_temp_path        {d}/tmp-scgi;
    types {{ text/plain txt; }}
    server {{
        listen 127.0.0.1:{port};
        server_name _;
        keepalive_requests 1000;
        gzip_proxied any;
        location = /len   {{ return 200 "hello\n"; }}
        location = /204   {{ return 204; }}
        location = /close {{ keepalive_timeout 0; return 200 "bye\n"; }}
        location /static/ {{ alias {d}/www/; }}
        location /gzip/   {{ alias {d}/www/; gzip on; gzip_min_length 1; gzip_types text/plain; }}
        location /until/  {{ alias {d}/www/; gzip on; gzip_min_length 1; gzip_types text/plain; chunked_transfer_encoding off; }}
        location / {{ return 200 "ok\n"; }}
    }}
}}
"#
    );
    std::fs::write(dir.join("nginx.conf"), conf).ok()?;
    let child = Command::new(&bin)
        .arg("-p")
        .arg(&dir)
        .arg("-e")
        .arg(dir.join("error.log"))
        .arg("-c")
        .arg(dir.join("nginx.conf"))
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    let addr: SocketAddr = format!("127.0.0.1:{}", port).parse().ok()?;
    let ng = Nginx { child, dir, addr };
    for _ in 0..100 {
        if std::net::TcpStream::connect(addr).is_ok() {
            return Some(ng);
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    None
}

const BIG_LIMITS: &str = r#"
[limits.response_body]
max_content_length = 16777216
max_trailer_len = 4096
max_trailer_fields = 32
"#;

async fn fetch(addr: SocketAddr, req: &str, head: bool) -> Resp {
    let mut c = Client::connect(addr).await;
    c.send(req.as_bytes()).await;
    c.response(head).await.unwrap()
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn nginx_upstream() {
    let Some(ng) = start_nginx() else {
        eprintln!("note: nginx not found or not startable - nginx_upstream skipped");
        return;
    };
    let px = Proxy::start_toml(&config_toml(&ng.addr.to_string(), BIG_LIMITS, &T_DEFAULT, 64)).await;

    // Basic and keep-alive.
    let mut c = Client::connect(px.addr).await;
    for _ in 0..20 {
        c.send(b"GET /len HTTP/1.1\r\nHost: x\r\n\r\n").await;
        let r = c.response(false).await.unwrap();
        assert_eq!((r.status, r.body.as_slice()), (200, &b"hello\n"[..]));
    }
    // POST with a body (nginx discards it), then 204 and HEAD on the same connection.
    c.send(b"POST /len HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\n\r\nabcde").await;
    assert_eq!(c.response(false).await.unwrap().body, b"hello\n");
    c.send(b"POST /len HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n").await;
    assert_eq!(c.response(false).await.unwrap().body, b"hello\n");
    c.send(b"GET /204 HTTP/1.1\r\nHost: x\r\n\r\n").await;
    assert_eq!(c.response(false).await.unwrap().status, 204);
    c.send(b"HEAD /static/small.txt HTTP/1.1\r\nHost: x\r\n\r\n").await;
    let r = c.response(true).await.unwrap();
    assert_eq!(r.status, 200);
    c.send(b"GET /static/small.txt HTTP/1.1\r\nHost: x\r\n\r\n").await;
    assert_eq!(c.response(false).await.unwrap().body, b"hello static\n");

    // Content-Length, chunked (gzip), close-delimited (gzip without chunking): the body through
    // the proxy equals the body fetched directly from nginx.
    for (path, gz) in [("/static/big.txt", false), ("/gzip/big.txt", true), ("/until/big.txt", true)] {
        let req = format!(
            "GET {} HTTP/1.1\r\nHost: x\r\n{}\r\n",
            path,
            if gz { "Accept-Encoding: gzip\r\nVia: 1.1 test\r\n" } else { "" }
        );
        let direct = fetch(ng.addr, &req, false).await;
        let via = fetch(px.addr, &req, false).await;
        assert!(direct.complete && via.complete, "{}", path);
        assert_eq!(via.status, 200);
        assert_eq!(via.body.len(), direct.body.len(), "{}", path);
        assert!(via.body == direct.body, "{}: bodies differ", path);
        if path.starts_with("/until/") {
            assert!(direct.header("content-length").is_none() && direct.header("transfer-encoding").is_none(), "nginx close-delimited");
            assert_eq!(via.header("transfer-encoding"), Some("chunked"), "re-framed by the core");
        }
    }

    // Connection: close from the upstream.
    let mut c = Client::connect(px.addr).await;
    c.send(b"GET /close HTTP/1.1\r\nHost: x\r\n\r\n").await;
    assert_eq!(c.response(false).await.unwrap().body, b"bye\n");
    assert_eq!(c.until_eof().await.unwrap(), b"");

    // A smuggling attempt never reaches nginx as a second request.
    let mut c = Client::connect(px.addr).await;
    c.send(b"POST /len HTTP/1.1\r\nHost: x\r\nContent-Length: 6\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\nG").await;
    assert_eq!(c.response(false).await.unwrap().status, 400);
    assert_eq!(c.until_eof().await.unwrap(), b"");
    drop(ng);
}
