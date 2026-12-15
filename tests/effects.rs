use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT_TEMP: AtomicUsize = AtomicUsize::new(0);

fn run_cli_file(rel: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .args(["effects", rel])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap()
}

fn run_script(label: &str, source: &str) -> Result<String, String> {
    let path = std::env::temp_dir().join(format!(
        "bean-effects-test-{label}-{}-{}.bean",
        std::process::id(),
        NEXT_TEMP.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&path, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .arg("effects")
        .arg(&path)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    let _ = fs::remove_file(&path);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    if out.status.success() {
        Ok(stdout)
    } else {
        Err(stderr)
    }
}

#[test]
fn examples_effects_all_run_cleanly_via_cli() {
    for rel in [
        "examples/effects/file_offsets.bean",
        "examples/effects/loopback_tcp.bean",
        "examples/effects/loopback_udp.bean",
        "examples/effects/cancel_timeout.bean",
    ] {
        let out = run_cli_file(rel);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("EFFECTS OK"),
            "bean effects {rel} failed:\nstdout: {stdout}\nstderr: {stderr}"
        );
    }
}

#[test]
fn b29_file_offset_read_preserves_position_raw_byte_paths_and_rejects_reuse_after_close() {
    let closed_err = run_script(
        "closed-file",
        "\
effects Closed Reuse
  create temp file f named \"a.txt\"
  write f text \"hello\"
  close f
  read 1 bytes from f into x
",
    )
    .unwrap_err();
    assert!(closed_err.contains("already closed"), "{closed_err}");

    let overwrite_err = run_script(
        "dup-temp",
        "\
effects Duplicate Temp
  create temp file f1 named \"same.txt\"
  create temp file f2 named \"same.txt\"
",
    )
    .unwrap_err();
    assert!(
        overwrite_err.contains("cannot create temp file"),
        "{overwrite_err}"
    );

    for unsafe_name in [
        "../outside.txt",
        "sub/file.txt",
        "C:drive.txt",
        "a\\\\b.txt",
    ] {
        let err = run_script(
            "unsafe-name",
            &format!("effects Unsafe Name\n  create temp file f named \"{unsafe_name}\"\n"),
        )
        .unwrap_err();
        assert!(err.contains("unsafe temp filename"), "{unsafe_name}: {err}");
    }

    let read_local_err = run_script(
        "local-read",
        "\
effects Local Read Blocked
  open file f for reading \"README.md\"
",
    )
    .unwrap_err();
    assert!(
        read_local_err.contains("script-created temp files"),
        "{read_local_err}"
    );

    let append_local_err = run_script(
        "local-append",
        "\
effects Local Append Blocked
  open file f for appending \"README.md\"
",
    )
    .unwrap_err();
    assert!(
        append_local_err.contains("script-created temp files"),
        "{append_local_err}"
    );

    let append_uncreated_err = run_script(
        "uncreated-append",
        "\
effects Uncreated Temp Append Blocked
  open file f for appending temp \"never_created.txt\"
",
    )
    .unwrap_err();
    assert!(
        append_uncreated_err.contains("not created by this script"),
        "{append_uncreated_err}"
    );

    let huge_read_err = run_script(
        "huge-read",
        "\
effects Bounded Read
  create temp file f named \"small.txt\"
  read 2000000 bytes from f into x
",
    )
    .unwrap_err();
    assert!(huge_read_err.contains("exceeds limit"), "{huge_read_err}");

    let overflow_offset_err = run_script(
        "overflow-offset",
        "\
effects Offset Overflow
  create temp file f named \"small.txt\"
  read 16 bytes from f at offset 18446744073709551610 into x
",
    )
    .unwrap_err();
    assert!(
        overflow_offset_err.contains("overflows u64"),
        "{overflow_offset_err}"
    );

    {
        let out = run_script(
            "raw-bytes",
            "\
effects Raw Byte Filename
  create temp file w named bytes \"62 61 64 ff 2e 62 69 6e\"
  write w bytes \"ff 02 03 fe 05\"
  flush w
  close w
  open file r for reading temp bytes \"62 61 64 ff 2e 62 69 6e\"
  read 2 bytes from r into head
  expect head is \"hex:ff02\"
  position of r into p1
  expect p1 is 2
  read 2 bytes from r at offset 3 into peek
  expect peek is \"hex:fe05\"
  position of r into p2
  expect p2 is 2
  close r
",
        )
        .unwrap();
        assert!(out.contains("EFFECTS OK"), "{out}");

        // Colon byte (0x3a) in raw byte filename is rejected too.
        let colon_bytes_err = run_script(
            "colon-bytes",
            "\
effects Colon Byte Filename
  create temp file w named bytes \"43 3a 61\"
",
        )
        .unwrap_err();
        assert!(
            colon_bytes_err.contains("unsafe raw byte filename"),
            "{colon_bytes_err}"
        );
    }
}

#[test]
fn b30_tcp_loopback_distinguishes_short_write_no_data_yet_and_closed_peer() {
    let out = run_script(
        "tcp-states",
        "\
effects TCP Short Write and States
  listen tcp ln on loopback
  connect tcp cli to ln
  accept tcp srv from ln
  set nonblocking on cli
  set nonblocking on srv

  poll receive tcp 8 bytes from srv into st_idle data d_idle
  expect st_idle is \"pending\"

  # Oversized non-blocking writes fill the loopback send buffer and produce a short write.
  send tcp cli repeat \"41\" times 8388608 into w1
  send tcp cli repeat \"41\" times 8388608 into w2
  expect w1 is at least 1
  expect w2 is less than 8388608

  receive tcp 4 bytes from srv into st_data data d_data
  expect st_data is \"data\"
  expect d_data is \"AAAA\"

  close cli
  close srv
  close ln

  # Separate clean EOF check on a fresh loopback connection.
  listen tcp ln2 on loopback
  connect tcp c2 to ln2
  accept tcp s2 from ln2
  send tcp c2 text \"ok\" into n2
  expect n2 is 2
  receive tcp 8 bytes from s2 into st_ok data d_ok
  expect st_ok is \"data\"
  expect d_ok is \"ok\"
  shutdown write on c2
  receive tcp 8 bytes from s2 into st_eof data d_eof
  expect st_eof is \"eof\"
  close c2
  close s2
  close ln2
",
    )
    .unwrap();
    assert!(out.contains("EFFECTS OK"), "{out}");

    for bad in ["8.8.8.8:80", "example.com:80", "127.0.0.1:1234"] {
        let err = run_script(
            "bad-tcp-addr",
            &format!("effects External TCP\n  connect tcp c to \"{bad}\"\n"),
        )
        .unwrap_err();
        assert!(
            err.contains("arbitrary addresses are not allowed"),
            "{bad}: {err}"
        );
    }

    let huge_send_err = run_script(
        "huge-tcp-send",
        "\
effects Huge TCP Send
  listen tcp ln on loopback
  connect tcp cli to ln
  accept tcp srv from ln
  send tcp cli repeat \"41\" times 999999999 into w
",
    )
    .unwrap_err();
    assert!(huge_send_err.contains("exceeds limit"), "{huge_send_err}");

    let closed = run_script(
        "closed-tcp",
        "\
effects Closed TCP
  listen tcp ln on loopback
  connect tcp cli to ln
  close cli
  close ln
  send tcp cli text \"after-close\"
",
    )
    .unwrap_err();
    assert!(closed.contains("already closed"), "{closed}");
}

#[test]
fn b31_udp_loopback_preserves_sender_and_zero_length_datagram() {
    let out = run_script(
        "udp-zero",
        "\
effects UDP Zero Length and Sender
  bind udp a on loopback
  bind udp b on loopback
  address of a into addr_a

  poll receive udp 32 bytes on b into st0 data d0 from f0
  expect st0 is \"pending\"

  send udp a to b empty
  receive udp 32 bytes on b into st1 data d1 from f1
  expect st1 is \"received\"
  expect d1 is \"\"
  expect f1 equals addr_a

  send udp a to b text \"msg\"
  receive udp 32 bytes on b into st2 data d2 from f2
  expect st2 is \"received\"
  expect d2 is \"msg\"
  expect f2 equals addr_a

  close a
  close b
",
    )
    .unwrap();
    assert!(out.contains("EFFECTS OK"), "{out}");

    for bad in ["1.1.1.1:53", "127.0.0.1:9999"] {
        let ext = run_script(
            "bad-udp-addr",
            &format!(
                "effects External UDP\n  bind udp a on loopback\n  send udp a to \"{bad}\" empty\n"
            ),
        )
        .unwrap_err();
        assert!(
            ext.contains("arbitrary addresses are not allowed"),
            "{bad}: {ext}"
        );
    }

    let closed = run_script(
        "closed-udp",
        "\
effects Closed UDP
  bind udp a on loopback
  close a
  poll receive udp 8 bytes on a into s data d from f
",
    )
    .unwrap_err();
    assert!(closed.contains("already closed"), "{closed}");
}

#[test]
fn l55_controlled_local_http_races_cancel_and_timeout_and_blocks_external_dns() {
    let out = run_script(
        "l55-race",
        "\
effects Async Cancel vs Timeout
  resolve loopback \"localhost\" into ip_local
  resolve loopback \"127.0.0.1\" into ip_v4
  expect ip_v4 is \"127.0.0.1\"

  start local http server slow status 200 delay 500 ms body \"too-late\"
  start local http server fast status 201 delay 0 ms body \"pong\"

  new cancel token c1
  cancel c1 after 20 ms
  race http get slow path \"/work\" with cancel c1 timeout 400 ms into o1 status s1 body b1
  expect o1 is \"cancelled\"
  expect s1 is 0

  new cancel token c2
  race http get slow path \"/work\" with cancel c2 timeout 35 ms into o2 status s2 body b2
  expect o2 is \"timed_out\"
  expect s2 is 0

  race http get fast path \"/ping\" with cancel c2 timeout 500 ms into o3 status s3 body b3
  expect o3 is \"completed\"
  expect s3 is 201
  expect b3 is \"pong\"

  race timer 20 ms with cancel c2 into t_timeout
  expect t_timeout is \"timed_out\"
  new cancel token c3
  cancel c3
  race timer 200 ms with cancel c3 into t_cancel
  expect t_cancel is \"cancelled\"

  stop slow
  stop fast
",
    )
    .unwrap();
    assert!(out.contains("EFFECTS OK"), "{out}");

    let dns_err = run_script(
        "ext-dns",
        "\
effects External DNS
  resolve loopback \"example.com\" into ip
",
    )
    .unwrap_err();
    assert!(dns_err.contains("non-loopback"), "{dns_err}");

    let timeout_err = run_script(
        "unbounded-sleep",
        "\
effects Unbounded Sleep
  sleep 60000 ms
",
    )
    .unwrap_err();
    assert!(timeout_err.contains("exceeds maximum"), "{timeout_err}");
}

#[test]
fn effects_runner_stays_strictly_outside_verifier() {
    let prog_out = run_cli_file("examples/orders.bean");
    assert!(!prog_out.status.success());
    let prog_err = String::from_utf8_lossy(&prog_out.stderr);
    assert!(
        prog_err.contains("explicit 'effects <Name>' header"),
        "{prog_err}"
    );

    let verdict_out = Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .args(["verdict", "examples/effects/file_offsets.bean"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    assert!(
        !verdict_out.status.success(),
        "bean verdict must reject effects scripts, stdout: {}",
        String::from_utf8_lossy(&verdict_out.stdout)
    );

    // Sanity check that the example file itself exists on disk.
    assert!(Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/effects/file_offsets.bean")
        .exists());
}

#[test]
fn failure_checks_require_a_specific_error_and_cannot_recurse() {
    for step in [
        r#"expect failure "" on close missing"#,
        r#"expect failure "error" on expect failure "error" on close missing"#,
    ] {
        let error = run_script("nested", &format!("effects Bad\n  {step}")).unwrap_err();
        assert!(error.contains("one expected error"), "{error}");
    }
}

#[test]
fn byte_names_share_text_aliases_without_colliding_or_losing_bytes() {
    run_script(
        "aliases",
        r#"
effects Names
  create temp file first named bytes "ff"
  create temp file second named bytes "fe"
  create temp file text named "0"
  expect failure "cannot create temp file" on create temp file same named bytes "30"
  write first text "one"
  write second text "two"
  close first
  close second
  open file reader for reading temp bytes "ff"
  read 3 bytes from reader into got
  expect got is "one"
"#,
    )
    .unwrap();
}

#[test]
fn cancellation_and_timeouts_keep_the_earliest_deadline() {
    run_script(
        "deadlines",
        r#"
effects Deadlines
  start local http server server status 200 delay 50 ms body "late"
  new cancel token token
  race http get server path "/" with cancel token timeout 0 ms into first status s body b
  expect first is "timed_out"
  cancel token after 0 ms
  cancel token after 1000 ms
  race http get server path "/" with cancel token timeout 500 ms into second status s body b
  expect second is "cancelled"
  stop server
"#,
    )
    .unwrap();
}
