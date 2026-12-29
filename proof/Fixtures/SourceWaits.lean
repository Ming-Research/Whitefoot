import Whitefoot.ConcurrencyProof.WaitCalls
import Fixtures.FirstCaseCorners
import Whitefoot.SiteLaunches
import Whitefoot.LaunchViews

/-! # Waiting rows and the member that reaches them

These sites are supplied by hand. Taking one exercises the machine's choice
independently of whether the source judgment would grant it [PAR-1, PAR-2].
The checks inspect the row before the step, even for a join with no children.
-/

namespace SourceWaitsFixture

open Kernel FirstCaseCorners

private def early : SourceSite := { fn := "f", first := [1], form := .loop }

private def returning := textOf [
  "fn work() -> done: unit pure waits {",
  "  return unit;",
  "}",
  "fn f(n: u64) -> r: u8 pure waits {",
  "  spawn work();",
  "  for (i in 0_u64..n) {",
  "    return 1_u8;",
  "  }",
  "  return 0_u8;",
  "}",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let code = f(n: 1_u64);",
  "  return std::process::exit_status(code: code);",
  "}"]

private def pair : SourceSite := { fn := "main", first := [0], count := 2 }

private def indirect (declared : Bool) := textOf [
  "fn quiet() -> done: unit pure {",
  "  return unit;",
  "}",
  "fn leaf() -> done: unit pure waits {",
  "  let cell = shared_new::<u64>(value: 0_u64);",
  "  atomic value = &cell {",
  "    set value^ = 1_u64;",
  "  }",
  "  return unit;",
  "}",
  "fn middle() -> done: unit pure" ++ (if declared then " waits" else "") ++ " {",
  "  leaf();",
  "  return unit;",
  "}",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  quiet();",
  "  middle();",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

private def sample (text : String) (site : SourceSite) (taken : Bool)
    (test : SiteCode → Machine SourcePt → Frame SourcePt → Control SourcePt → MemberKey → Bool) : Bool :=
  match codeFor text (releasing [("leaf", binderName "cell" [0])]) with
  | none => false
  | some base =>
    let c : SiteCode := ⟨base, [site]⟩
    let env : Env := { overlap := fun _ _ => taken }
    (picked c env 100 (Machine.start c)).any fun m =>
      m.strands.any fun st =>
        match st.mode, st.pending, st.frames with
        | .run, [], f :: _ =>
          match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | .ok _ _ ctl =>
            ctl.waits && m.members.any fun (y, k) =>
              k.taken == taken && y.isPrefixOf f.origin && test c m f ctl k
          | _ => false
        | _, _, _ => false

private def earlyJoin (marked : Bool) : Bool :=
  sample returning early false fun c m f ctl k =>
    let view := viewsAt c c.launchView m k.origin k.site
    f.point.fn == "f" && f.point.pos == [1, 0, 0] && k.index == 0 &&
      (match ctl with | .join _ => true | _ => false) &&
      (view.member k.index).leaves && (view.member k.index).mayWait == marked &&
      !(sitesOf c.base.params c.base.source).contains early

private def atomicMark (declared taken swap marked : Bool) : Bool :=
  sample (indirect declared) pair taken fun c m f ctl k =>
    let view := viewsAt c c.launchView m k.origin k.site
    CallsDeclareWaits c.base.params c.base.source == declared &&
      f.point.fn == "leaf" && k.index == 1 &&
      (match ctl with | .atomicBegin .. => true | _ => false) &&
      (m.members.any fun (_, j) => j.origin == k.origin && j.site == k.site && j.index == 0 && j.taken == taken) &&
      !(view.member 0).mayWait && (view.member 1).mayWait == declared &&
      (view.member (if swap then 0 else k.index)).mayWait == marked

#guard earlyJoin false
#guard [false, true].all fun taken => atomicMark true taken false true
#guard [false, true].all fun taken => atomicMark true taken true false
#guard [false, true].all fun taken => atomicMark false taken false false

#guard !earlyJoin true
#guard [false, true].all fun taken => !atomicMark true taken true true
#guard [false, true].all fun taken => !atomicMark false taken false true

end SourceWaitsFixture
