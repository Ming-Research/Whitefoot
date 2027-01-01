import Fixtures.Review2428

/-! Interference after substituting a range argument into an indexed effect.
The alias reaches slot 2. Moving the second access to 3 makes it disjoint. -/
namespace Kernel.ReadProgram.Fixtures.RangeInterference
open Review2428

def readText := "fn at(p: &[u8], k: u64) -> r: u8 reads(p[k]) contract {\n  requires k < p^.len;\n} {\n  return p^[k];\n}\n\nfn pair(a: &Array<u8, 4>, b: &u8, i: u64, j: u64, k: u64) -> r: u8 reads(a[i..j][k]), writes(b) contract {\n  requires i <= j;\n  requires j <= 4_u64;\n  requires k + i < j;\n} {\n  let x = at(p: &a^[i..j], k: k);\n  set b^ = 9_u8;\n  return x;\n}\n\nfn main(xs: Array<u8, 4>) -> r: u8 pure {\n  let y = pair(a: &xs, b: &xs[2_u64], i: 1_u64, j: 3_u64, k: 1_u64);\n  return y;\n}\n"

def writeText := "fn put(p: &[u8], k: u64) -> r: unit writes(p[k]) contract {\n  requires k < p^.len;\n} {\n  set p^[k] = 9_u8;\n  return unit;\n}\n\nfn pair(a: &Array<u8, 4>, b: &u8, i: u64, j: u64, k: u64) -> r: u8 reads(b), writes(a[i..j][k]) contract {\n  requires i <= j;\n  requires j <= 4_u64;\n  requires k + i < j;\n} {\n  let x = b^;\n  put(p: &a^[i..j], k: k);\n  return x;\n}\n\nfn main(xs: Array<u8, 4>) -> r: u8 pure {\n  let y = pair(a: &xs, b: &xs[2_u64], i: 1_u64, j: 3_u64, k: 1_u64);\n  return y;\n}\n"

def bothText := "fn at(p: &[u8], k: u64) -> r: u8 reads(p[k]) contract {\n  requires k < p^.len;\n} {\n  return p^[k];\n}\n\nfn pair(a: &Array<u8, 4>, b: &[u8], i: u64, j: u64, k: u64, z: u64) -> r: u8 reads(a[i..j][k]), writes(b[z]) contract {\n  requires i <= j;\n  requires j <= 4_u64;\n  requires k + i < j;\n  requires z < b^.len;\n} {\n  let x = at(p: &a^[i..j], k: k);\n  set b^[z] = 9_u8;\n  return x;\n}\n\nfn main(xs: Array<u8, 4>) -> r: u8 pure {\n  let y = pair(a: &xs, b: &xs[2_u64..4_u64], i: 1_u64, j: 3_u64, k: 1_u64, z: 0_u64);\n  return y;\n}\n"

def throughRun (s : String) :=
  ((s.replace "a: &Array<u8, 4>" "a: &[u8]").replace "j <= 4_u64" "j <= a^.len").replace
    "a: &xs," "a: &xs[0_u64..3_u64],"

def localArray (s : String) :=
  (throughRun s).replace "fn main(xs: Array<u8, 4>) -> r: u8 pure {"
    "fn main() -> r: u8 pure {\n  let xs = array_filled::<u8, 4>(value: 1_u8);"

def interference (p : SourceProgram) := testRead p fun r =>
  letI : DecidableEq Ty := Ty.decEq
  letI := r.built.typeSys
  r.calls.functions.any fun f =>
    match fnCheck r.calls.functions (r.calls.nodeStates f.name) f with
    | some (.eff5 ..) => true
    | _ => false

def checkPair (s : String) (other : List String) : Bool :=
  let clash := bundle s
  let control := bundle (s.replace "b: &xs[2_u64" "b: &xs[3_u64")
  [clash, control].all (fun p => recordsOK p && modVerdict p == "ok" && Review2428.agrees p) &&
    interference clash && !interference control &&
    faults clash == (other.takeWhile (· == "ownership") ++ ["other call"] ++ other.dropWhile (· == "ownership")) &&
    faults control == other

-- Only EFF-5 distinguishes these calls. All checks pass on the control.
#guard checkPair readText []

-- A write through the interval is formed as a read through it is.
#guard checkPair writeText []
#eval [readText, writeText, bothText].flatMap fun s => [s, throughRun s, localArray s].map fun s => faults (bundle s)
#guard checkPair bothText ["ownership"]

#guard [throughRun, localArray].all fun make =>
  checkPair (make readText) ["ownership"] &&
  checkPair (make writeText) ["ownership"] &&
  checkPair (make bothText) ["ownership"]

end Kernel.ReadProgram.Fixtures.RangeInterference
