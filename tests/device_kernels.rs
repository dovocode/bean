mod common;
use common::bean;

#[test]
fn device_exports_share_the_verified_program_gate() {
    let source = include_str!("../examples/batch.bean");
    let with_io = format!("{source}\n  io fn report(x: Int) -> Int\n    print x\n    x");
    for target in ["metal", "cuda", "wgsl"] {
        let emit = |text: &str| bean(&["emit", target], text, &[]);
        let good = emit(&with_io);
        assert!(
            good.status.success(),
            "{}",
            String::from_utf8_lossy(&good.stderr)
        );
        let shader = String::from_utf8(good.stdout).unwrap();
        for entry in ["map_double", "reduce_total", "reduce_product"] {
            assert!(shader.contains(entry), "{target} skipped {entry}");
        }
        assert!(!shader.contains("map_report"));
        for bad in [
            source.replace("value * 2", "value * 3"),
            include_str!("../examples/choices.bean").into(),
        ] {
            let out = emit(&bad);
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{target} emitted a broken program or model"
            );
        }
    }
}
