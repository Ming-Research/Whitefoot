import Fixtures.Provisional
import Fixtures.FragmentRelations
import Fixtures.SourceStates

/-!
# Temporary probe of item #1222, removed after its one run

For each candidate program: whether the model's syntax judgment derives a
tree; where its one execution on the construct rows ends under the
provisional parameters, and after how many steps; and how many points of
part L8's symbolic code of it get a state under the fragment's setting. Each
report is an error, so that the `proof` check lists it.
-/

namespace Tmp1222

open Kernel

def w1 : String := "alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn fill(values: &Array<u64, 4>, count: u64, base: u64) -> result: unit writes(values) contract {
  requires count <= 4_u64;
} {
  for (i in 0_u64..count) {
    let v = base +wrap i;
    set values^[i] = v;
  }
  return unit;
}

fn total(values: &Array<u64, 4>) -> sum: u64 reads(values) {
  let sum = 0_u64;
  for (i in 0_u64..4_u64) {
    let v = values^[i];
    set sum = sum +wrap v;
  }
  return sum;
}

fn main() -> status: ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  fill(values: &values, count: 4_u64, base: 3_u64);
  let sum = total(values: &values);
  if sum == 18_u64 {
    return exit_status(code: 0_u8);
  }
  return exit_status(code: 1_u8);
}
"

def w2 : String := "alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn total(xs: &[u64]) -> sum: u64 reads(xs) contract {
  requires xs^.len <= 4_u64;
} {
  let n = xs^.len;
  let sum = 0_u64;
  for (i in 0_u64..n) {
    let v = xs^[i];
    set sum = sum +wrap v;
  }
  return sum;
}

fn main() -> status: ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 3_u64);
  let view = &values[0_u64..4_u64];
  let sum = total(xs: view);
  if sum == 12_u64 {
    return exit_status(code: 0_u8);
  }
  return exit_status(code: 1_u8);
}
"

def stopText : Stop → String
  | .stuck why => s!"stuck: {why}"
  | .waits _ => "waits"
  | .exhausted => "exhausted"
  | .ended => "ended"

def whereText (m : Machine SourcePt) (s : StrandId) : String :=
  match m.strand? s with
  | some st =>
    match st.frames.head? with
    | some f => s!"{f.point.fn} {f.point.pos} phase {f.point.phase}"
    | none => "no frame"
  | none => "no strand"

def countRun (c : SourceCode) : Nat → Nat → Machine SourcePt → Nat × String
  | 0, k, _ => (k, "out of fuel")
  | n + 1, k, m =>
    match m.ended with
    | some v => (k, s!"ended, status {Fixture.statusOf v}")
    | none =>
      match pick c {} m with
      | some m' => countRun c n (k + 1) m'
      | none =>
        (k, "stopped: " ++ ", ".intercalate ((stopsOf c {} m).map fun (s, x) => s!"{whereText m s}: {stopText x}"))

def report (name : String) (text : String) : String :=
  match judgeRecord .source (bytesOf text) with
  | .derived t _ =>
    let src := readSource t
    let (steps, how) := countRun (Fixture.codeOf src) 200000 0 (Machine.start (Fixture.codeOf src))
    let fns := Fixture.fnInfos t src
    let sym := Fixture.srcCode src fns
    let sts := statesOf sym Fixture.srcDerives
    let missing := (sym.table.map (·.1)).filter fun q => !(sts.any (·.1 == q))
    let miss := (missing.take 6).map fun q => s!"{q.fn} {q.pos} {q.phase} {q.tag}"
    s!"{name}: derived; {steps} steps, {how}; symbolic points {sym.table.length}, with a state {sts.length}; first without: {miss}"
  | .segment _ => s!"{name}: segment failure"
  | .complete _ => s!"{name}: complete failure"

def fileText (path : String) : IO String := do
  try IO.FS.readFile path
  catch _ =>
    try IO.FS.readFile (path.drop 3).toString
    catch e => return s!"unreadable {path} from {← IO.currentDir}: {e}"

#eval show IO Unit from do
  let ipv4 ← fileText "../tests/programs/ipv4_checksum.wf"
  let heap ← fileText "../tests/programs/heap_run.wf"
  let gray ← fileText "../tests/programs/grayscale_pixels.wf"
  let lines := [report "w1" w1, report "w2" w2, report "ipv4_checksum" ipv4, report "heap_run" heap,
    report "grayscale_pixels" gray]
  throw (IO.userError ("probe1222 | " ++ " | ".intercalate lines))

end Tmp1222
