//! Configuration file (TOML) and its start-up validation (TCB.md S-8).
//!
//! The limits are checked by the VERIFIED `ironhttp_core::conn::config::conn_config_ok`, which
//! ensures `r == conn_config_wf(cfg.view())`, the precondition of `ConnectionCore::new`. The shell
//! refuses to start unless it returns true, so every `Conn::new` call meets its precondition.
//!
//! Routing is static: each listener names exactly one upstream from the allowlist. The shell
//! never looks at a request (no Host-header routing), see docs/M5_SHELL_NOTES.md.

use std::collections::BTreeSet;
use std::net::{SocketAddr, ToSocketAddrs};
use std::time::Duration;

use serde::Deserialize;

use ironhttp_core::conn::config::conn_config_ok;
use ironhttp_core::spec::body_limits::BodyLimits;
use ironhttp_core::spec::conn_contract::ConnConfig;
use ironhttp_core::spec::limits::Limits;
use ironhttp_core::spec::proxy_contract::ProxyConfig;

/// The file as written.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConfigFile {
    #[serde(rename = "listener", default)]
    pub listeners: Vec<ListenerFile>,
    #[serde(rename = "upstream", default)]
    pub upstreams: Vec<UpstreamFile>,
    #[serde(default)]
    pub proxy: ProxyFile,
    #[serde(default)]
    pub limits: LimitsFile,
    #[serde(default)]
    pub timeouts: TimeoutsFile,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ListenerFile {
    /// "ip:port" to bind.
    pub listen: String,
    /// Name of an entry of the upstream allowlist.
    pub upstream: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UpstreamFile {
    pub name: String,
    /// "host:port" or "ip:port". Resolved once at start-up and pinned.
    pub addr: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct ProxyFile {
    /// RFC 9110 §7.6.3 received-by pseudonym written in Via (must be a token).
    pub via_pseudonym: String,
    /// Max simultaneous client connections (over all listeners).
    pub max_connections: usize,
    /// Max interim (1xx) responses accepted per request (D-081).
    pub max_interim: usize,
}

impl Default for ProxyFile {
    fn default() -> Self {
        ProxyFile { via_pseudonym: "ironhttp".into(), max_connections: 1024, max_interim: 4 }
    }
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HeadLimitsFile {
    pub max_head_len: usize,
    pub max_fields: usize,
    pub max_line_len: usize,
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BodyLimitsFile {
    pub max_content_length: u64,
    pub max_trailer_len: usize,
    pub max_trailer_fields: usize,
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct LimitsFile {
    pub request_head: HeadLimitsFile,
    pub request_body: BodyLimitsFile,
    pub response_head: HeadLimitsFile,
    pub response_body: BodyLimitsFile,
}

impl Default for LimitsFile {
    fn default() -> Self {
        let head = HeadLimitsFile { max_head_len: 16384, max_fields: 100, max_line_len: 8192 };
        LimitsFile {
            request_head: head,
            request_body: BodyLimitsFile { max_content_length: 64 << 20, max_trailer_len: 4096, max_trailer_fields: 32 },
            response_head: head,
            response_body: BodyLimitsFile { max_content_length: 1 << 30, max_trailer_len: 4096, max_trailer_fields: 32 },
        }
    }
}

/// All in milliseconds.
#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct TimeoutsFile {
    /// TCP connect to the upstream.
    pub connect_ms: u64,
    /// From the first octet of a request head (or the accept, for the first request) until the
    /// head has been forwarded.
    pub header_ms: u64,
    /// Keep-alive: between the end of an answer and the first octet of the next request.
    pub idle_ms: u64,
    /// Inactivity during an exchange (no octet read or written on either connection).
    pub io_ms: u64,
    /// Whole exchange: head forwarded .. answer complete.
    pub exchange_ms: u64,
    /// Lingering close: max time spent draining the client after shutting down our write side.
    pub linger_ms: u64,
    /// SIGTERM: max time to let in-progress exchanges finish.
    pub shutdown_grace_ms: u64,
}

impl Default for TimeoutsFile {
    fn default() -> Self {
        TimeoutsFile {
            connect_ms: 5_000,
            header_ms: 10_000,
            idle_ms: 60_000,
            io_ms: 30_000,
            exchange_ms: 300_000,
            linger_ms: 2_000,
            shutdown_grace_ms: 10_000,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Timeouts {
    pub connect: Duration,
    pub header: Duration,
    pub idle: Duration,
    pub io: Duration,
    pub exchange: Duration,
    pub linger: Duration,
    pub shutdown_grace: Duration,
}

/// Max octets discarded during a lingering close.
pub const LINGER_MAX_OCTETS: usize = 1 << 20;

/// A validated listener with its pinned upstream.
#[derive(Debug, Clone)]
pub struct Route {
    pub listen: SocketAddr,
    pub upstream_name: String,
    pub upstream_addrs: Vec<SocketAddr>,
}

/// The validated configuration: only this can start the proxy.
#[derive(Debug, Clone)]
pub struct Config {
    pub routes: Vec<Route>,
    pub max_connections: usize,
    pub timeouts: Timeouts,
    conn: ConnConfigParts,
}

/// `ConnConfig` has no Clone; keep its parts and rebuild it per connection.
#[derive(Debug, Clone)]
struct ConnConfigParts {
    pseudonym: Vec<u8>,
    req_head: HeadLimitsFile,
    req_body: BodyLimitsFile,
    resp_head: HeadLimitsFile,
    resp_body: BodyLimitsFile,
    max_interim: usize,
}

fn limits(l: HeadLimitsFile) -> Limits {
    Limits { max_head_len: l.max_head_len, max_fields: l.max_fields, max_line_len: l.max_line_len }
}

fn body_limits(l: BodyLimitsFile) -> BodyLimits {
    BodyLimits { max_content_length: l.max_content_length, max_trailer_len: l.max_trailer_len, max_trailer_fields: l.max_trailer_fields }
}

impl ConnConfigParts {
    fn build(&self) -> ConnConfig {
        ConnConfig {
            proxy: ProxyConfig { via_pseudonym: self.pseudonym.clone(), head_limits: limits(self.req_head), body_limits: body_limits(self.req_body) },
            resp_head_limits: limits(self.resp_head),
            resp_body_limits: body_limits(self.resp_body),
            max_interim: self.max_interim,
        }
    }
}

impl Config {
    /// A fresh `ConnConfig`; `conn_config_wf` holds for it (checked by `validate`).
    pub fn conn_config(&self) -> ConnConfig {
        self.conn.build()
    }

    /// S-13: the client buffer holds at least `wait_bound` = request max_head_len + max_trailer_len.
    pub fn client_buf_cap(&self) -> usize {
        let wb = self.conn.req_head.max_head_len.saturating_add(self.conn.req_body.max_trailer_len);
        wb.max(16 * 1024)
    }

    /// S-13: the upstream buffer holds at least max(response max_head_len, max_trailer_len).
    pub fn upstream_buf_cap(&self) -> usize {
        self.conn.resp_head.max_head_len.max(self.conn.resp_body.max_trailer_len).max(16 * 1024)
    }

    pub fn from_toml_str(s: &str) -> Result<Config, Vec<String>> {
        let f: ConfigFile = toml::from_str(s).map_err(|e| vec![format!("config: {}", e)])?;
        validate(&f)
    }

    pub fn from_file(path: &std::path::Path) -> Result<Config, Vec<String>> {
        let s = std::fs::read_to_string(path).map_err(|e| vec![format!("{}: {}", path.display(), e)])?;
        Self::from_toml_str(&s)
    }
}

/// Every check; all errors are reported together.
pub fn validate(f: &ConfigFile) -> Result<Config, Vec<String>> {
    let mut errs = Vec::new();

    // Upstream allowlist: unique names, resolvable addresses (pinned at start-up).
    let mut names = BTreeSet::new();
    let mut resolved: Vec<(String, Vec<SocketAddr>)> = Vec::new();
    for u in &f.upstreams {
        if u.name.is_empty() {
            errs.push("upstream with an empty name".into());
        }
        if !names.insert(u.name.clone()) {
            errs.push(format!("upstream {:?} is defined twice", u.name));
        }
        match split_host_port(&u.addr) {
            None => errs.push(format!("upstream {:?}: addr {:?} is not host:port", u.name, u.addr)),
            Some(_) => match u.addr.to_socket_addrs() {
                Ok(it) => {
                    let v: Vec<SocketAddr> = it.collect();
                    if v.is_empty() {
                        errs.push(format!("upstream {:?}: {:?} resolves to no address", u.name, u.addr));
                    } else {
                        resolved.push((u.name.clone(), v));
                    }
                }
                Err(e) => errs.push(format!("upstream {:?}: cannot resolve {:?}: {}", u.name, u.addr, e)),
            },
        }
    }

    // Listeners: parseable, unique, referencing an allowlisted upstream.
    if f.listeners.is_empty() {
        errs.push("no [[listener]] configured".into());
    }
    let mut seen = BTreeSet::new();
    let mut routes = Vec::new();
    for l in &f.listeners {
        let addr: Option<SocketAddr> = match l.listen.parse() {
            Ok(a) => Some(a),
            Err(_) => {
                errs.push(format!("listener {:?}: listen must be ip:port", l.listen));
                None
            }
        };
        if let Some(a) = addr {
            if a.port() != 0 && !seen.insert(a) {
                errs.push(format!("listener {} is defined twice", a));
            }
        }
        if !names.contains(&l.upstream) {
            errs.push(format!("listener {:?}: upstream {:?} is not in the upstream allowlist", l.listen, l.upstream));
        }
        if let (Some(a), Some((_, addrs))) = (addr, resolved.iter().find(|(n, _)| n == &l.upstream)) {
            routes.push(Route { listen: a, upstream_name: l.upstream.clone(), upstream_addrs: addrs.clone() });
        }
    }

    if f.proxy.max_connections == 0 || f.proxy.max_connections > 1_000_000 {
        errs.push("proxy.max_connections must be in 1..=1000000".into());
    }

    let t = f.timeouts;
    for (name, v) in [
        ("connect_ms", t.connect_ms),
        ("header_ms", t.header_ms),
        ("idle_ms", t.idle_ms),
        ("io_ms", t.io_ms),
        ("exchange_ms", t.exchange_ms),
        ("linger_ms", t.linger_ms),
        ("shutdown_grace_ms", t.shutdown_grace_ms),
    ] {
        if v == 0 {
            errs.push(format!("timeouts.{} must be > 0", name));
        }
    }

    let parts = ConnConfigParts {
        pseudonym: f.proxy.via_pseudonym.as_bytes().to_vec(),
        req_head: f.limits.request_head,
        req_body: f.limits.request_body,
        resp_head: f.limits.response_head,
        resp_body: f.limits.response_body,
        max_interim: f.proxy.max_interim,
    };
    // S-8: the verified checker decides `conn_config_wf` (which includes `proxy_config_wf`,
    // `limits_wf`, `resp_limits_wf`, `body_limits_wf` and the D-097 overflow bounds).
    if !conn_config_ok(&parts.build()) {
        errs.push(
            "limits / via_pseudonym rejected by conn_config_wf: the pseudonym must be an RFC 9110 token; \
             request head max_line_len >= 12, response head max_line_len >= 13, max_line_len + 4 <= max_head_len; \
             max_trailer_len >= 2; no usize overflow (D-097)"
                .into(),
        );
    }

    if errs.is_empty() {
        let ms = Duration::from_millis;
        Ok(Config {
            routes,
            max_connections: f.proxy.max_connections,
            timeouts: Timeouts {
                connect: ms(t.connect_ms),
                header: ms(t.header_ms),
                idle: ms(t.idle_ms),
                io: ms(t.io_ms),
                exchange: ms(t.exchange_ms),
                linger: ms(t.linger_ms),
                shutdown_grace: ms(t.shutdown_grace_ms),
            },
            conn: parts,
        })
    } else {
        Err(errs)
    }
}

/// "host:port" / "ip:port" / "[v6]:port" with a non-zero port.
fn split_host_port(s: &str) -> Option<(&str, u16)> {
    let (h, p) = s.rsplit_once(':')?;
    let port: u16 = p.parse().ok()?;
    if h.is_empty() || port == 0 {
        return None;
    }
    if h.contains(':') && !(h.starts_with('[') && h.ends_with(']')) {
        return None;
    }
    Some((h, port))
}
