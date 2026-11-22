//! Start-up validation (TCB.md S-8) and the static upstream allowlist (test code, unverified).

use std::process::Command;

use ironhttp_shell::Config;

fn base(extra: &str) -> String {
    format!(
        r#"
[[listener]]
listen = "127.0.0.1:0"
upstream = "app"

[[upstream]]
name = "app"
addr = "127.0.0.1:9"
{extra}
"#
    )
}

fn errors(toml: &str) -> String {
    match Config::from_toml_str(toml) {
        Ok(_) => panic!("accepted:\n{}", toml),
        Err(e) => e.join("\n"),
    }
}

#[test]
fn defaults_are_valid() {
    let c = Config::from_toml_str(&base("")).unwrap();
    assert_eq!(c.routes.len(), 1);
    assert_eq!(c.routes[0].upstream_name, "app");
    // S-13 buffer sizes.
    assert!(c.client_buf_cap() >= 16384 + 4096);
    assert!(c.upstream_buf_cap() >= 16384);
}

#[test]
fn hostname_upstream_resolves() {
    let c = Config::from_toml_str(&base("").replace("127.0.0.1:9", "localhost:9")).unwrap();
    assert!(!c.routes[0].upstream_addrs.is_empty());
}

#[test]
fn listener_must_reference_the_allowlist() {
    let t = base("").replace("upstream = \"app\"", "upstream = \"other\"");
    assert!(errors(&t).contains("not in the upstream allowlist"));
}

#[test]
fn bad_addresses_rejected() {
    assert!(errors(&base("").replace("127.0.0.1:0", "localhost:80")).contains("listen must be ip:port"));
    assert!(errors(&base("").replace("127.0.0.1:9", "127.0.0.1")).contains("not host:port"));
    assert!(errors(&base("").replace("127.0.0.1:9", "127.0.0.1:0")).contains("not host:port"));
    assert!(errors(&base("").replace("127.0.0.1:9", "no-such-host.invalid:80")).contains("resolve"));
}

#[test]
fn duplicates_and_empty_rejected() {
    assert!(errors(&base("[[upstream]]\nname = \"app\"\naddr = \"127.0.0.1:10\"\n")).contains("defined twice"));
    assert!(errors("[[upstream]]\nname = \"app\"\naddr = \"127.0.0.1:10\"\n").contains("no [[listener]]"));
    let two = format!("{}\n[[listener]]\nlisten = \"127.0.0.1:7777\"\nupstream = \"app\"\n[[listener]]\nlisten = \"127.0.0.1:7777\"\nupstream = \"app\"\n", base(""));
    assert!(errors(&two).contains("defined twice"));
}

#[test]
fn unknown_fields_rejected() {
    assert!(errors(&base("[proxy]\nvia = \"x\"\n")).contains("unknown field"));
    assert!(errors(&base("[[route]]\nhost = \"x\"\n")).contains("unknown field"));
}

#[test]
fn limits_checked_by_the_verified_checker() {
    // Pseudonym must be a token (proxy_config_wf).
    assert!(errors(&base("[proxy]\nvia_pseudonym = \"bad name\"\n")).contains("conn_config_wf"));
    assert!(errors(&base("[proxy]\nvia_pseudonym = \"\"\n")).contains("conn_config_wf"));
    // limits_wf: max_line_len >= 12.
    let lim = |which: &str, head: usize, fields: usize, line: usize| {
        format!(
            "[limits.{which}]\nmax_head_len = {head}\nmax_fields = {fields}\nmax_line_len = {line}\n"
        )
    };
    assert!(errors(&base(&lim("request_head", 100, 10, 11))).contains("conn_config_wf"));
    // resp_limits_wf: max_line_len >= 13 (12 is fine for requests, not for responses).
    assert!(Config::from_toml_str(&base(&lim("request_head", 100, 10, 12))).is_ok());
    assert!(errors(&base(&lim("response_head", 100, 10, 12))).contains("conn_config_wf"));
    // max_line_len + 4 <= max_head_len.
    assert!(errors(&base(&lim("request_head", 100, 10, 97))).contains("conn_config_wf"));
    // D-097 overflow bound.
    let huge = usize::MAX - 10;
    assert!(errors(&base(&lim("response_head", huge, 100, 1000))).contains("conn_config_wf"));
    // body_limits_wf: max_trailer_len >= 2.
    let body = "[limits.request_body]\nmax_content_length = 10\nmax_trailer_len = 1\nmax_trailer_fields = 1\n";
    assert!(errors(&base(body)).contains("conn_config_wf"));
}

#[test]
fn timeouts_and_connections_must_be_positive() {
    assert!(errors(&base("[timeouts]\nio_ms = 0\n")).contains("io_ms"));
    assert!(errors(&base("[proxy]\nmax_connections = 0\n")).contains("max_connections"));
}

/// The binary refuses to start on an invalid configuration (exit status 1) and accepts a valid
/// one with --check.
#[test]
fn binary_refuses_invalid_config() {
    let dir = std::env::temp_dir().join(format!("ironhttp-shell-cfg-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let bad = dir.join("bad.toml");
    std::fs::write(&bad, base("").replace("upstream = \"app\"", "upstream = \"evil\"")).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ironhttp")).arg("--config").arg(&bad).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(String::from_utf8_lossy(&out.stderr).contains("refusing to start"));
    let good = dir.join("good.toml");
    std::fs::write(&good, base("")).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ironhttp")).arg("--config").arg(&good).arg("--check").output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let _ = std::fs::remove_dir_all(&dir);
}

/// SIGTERM: the binary stops accepting and exits 0.
#[test]
fn binary_exits_on_sigterm() {
    let dir = std::env::temp_dir().join(format!("ironhttp-shell-sig-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let port = {
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        l.local_addr().unwrap().port()
    };
    let cfg = dir.join("c.toml");
    std::fs::write(&cfg, base("").replace("127.0.0.1:0", &format!("127.0.0.1:{}", port))).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_ironhttp")).arg("--config").arg(&cfg).env("RUST_LOG", "warn").spawn().unwrap();
    let mut up = false;
    for _ in 0..100 {
        if std::net::TcpStream::connect(("127.0.0.1", port)).is_ok() {
            up = true;
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    assert!(up, "the binary did not start listening");
    let st = Command::new("kill").arg("-TERM").arg(child.id().to_string()).status().unwrap();
    assert!(st.success());
    let mut code = None;
    for _ in 0..100 {
        if let Some(s) = child.try_wait().unwrap() {
            code = Some(s);
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    let code = code.unwrap_or_else(|| {
        let _ = child.kill();
        panic!("no exit after SIGTERM")
    });
    assert!(code.success(), "{:?}", code);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn example_config_is_valid() {
    let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("ironhttp.example.toml");
    Config::from_file(&p).unwrap();
}
