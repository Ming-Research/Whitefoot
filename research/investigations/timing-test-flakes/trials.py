"""Shows that the verdict's tests fail on each wrong variant of it.

trials.py, from the root of a throwaway checkout: applies one variant at a
time, runs the tests it names and restores the file."""
import subprocess

TIMING = "compiler/tests/programs/timing.rs"
SUM = "excess <= waited.unwrap_or_default() + input_late"
UNIT = ["programs::timing"]
VARIANTS = [
    ("the program's wait not subtracted", TIMING, SUM, "excess <= input_late", UNIT),
    ("the input's delay not subtracted", TIMING, SUM, "excess <= waited.unwrap_or_default()", UNIT),
    ("250 excused", TIMING, "late < 250 =>", "late < 100_000 =>", UNIT),
    ("nothing measured excused", TIMING, SUM, "waited.is_none() || " + SUM, UNIT),
    ("251 read as one over the limit", TIMING, "=> Some(milliseconds),", "=> Some(limit + i32::from(milliseconds > 0)),", UNIT),
    ("more than half excused", TIMING, "0..2 * wanted", "0..4 * wanted", UNIT),
    ("the harness measures no input delay", "compiler/tests/programs/support.rs",
     "Ok::<_, std::io::Error>(late + reached.waited.unwrap_or_default())",
     "Ok::<_, std::io::Error>((late + reached.waited.unwrap_or_default()) * 0)",
     ["programs::busy_driver::a_read_whose_byte_arrives_returns_beside_a_computation"]),
    ("the runtime prints no wait", "compiler/src/backend/completion/bridge.c",
     'if (measured) fprintf(stderr, "waited: us=%llu\\n", sum / 1000u);', "(void)measured; (void)sum;",
     ["programs::contexts::a_periodic_sleeping_reader"]),
]
for name, path, old, new, tests in VARIANTS:
    with open(path) as handle:
        text = handle.read()
    assert text.count(old) == 1, old
    with open(path, "w") as handle:
        handle.write(text.replace(old, new))
    done = subprocess.run(["cargo", "test", "--manifest-path", "compiler/Cargo.toml", "--profile", "gate", "--locked",
                           "--test", "corpus", "--", *tests], capture_output=True, text=True)
    with open(path, "w") as handle:
        handle.write(text)
    lines = (done.stdout + done.stderr).splitlines()
    shown = [l for l in lines if l.startswith("test result") or " FAILED" in l or "panicked at" in l
             or "reported no wait" in l or l.startswith("error")]
    print(f"== {name}: {'detected' if done.returncode and any(' FAILED' in l for l in lines) else 'NOT DETECTED'}")
    print("\n".join(shown[:12]), flush=True)
