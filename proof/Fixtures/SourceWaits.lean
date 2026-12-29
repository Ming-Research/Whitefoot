import Whitefoot.ConcurrencyProof.WaitCalls
import Fixtures.FirstCaseCorners
import Fixtures.SiteViews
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

private def indirect (declared : Bool) (nested : Bool := false) := textOf [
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
  if nested then "  for (i in 0_u64..1_u64) { quiet(); middle(); }" else "  quiet(); middle();",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

private def baseFor (text : String) := codeFor text (releasing [("leaf", binderName "cell" [0])])

private def earlyCode : Option SiteCode := (baseFor returning).map fun base => ⟨base, [early]⟩

-- For this single loop the executable formation test covers every clause.
-- The run case of formedB, which samples one activation, is never used.
private theorem early_formed (base : SourceCodeK)
    (checked : Probe.SiteViews.formedB ⟨base, [early]⟩ = true) : SitesFormed ⟨base, [early]⟩ := by
  intro site mem
  obtain rfl := List.mem_singleton.mp mem
  have one := List.all_eq_true.mp checked early List.mem_cons_self
  cases fn : base.source.fn? early.fn with
  | none => simp [fn] at one
  | some f =>
    rw [fn] at one
    simp only [early, Bool.and_eq_true] at one
    obtain ⟨still, header, enters⟩ := one
    refine ⟨f, fn, ?_, ?_⟩
    · intro m hm p t inside at'
      have point := List.all_eq_true.mp (List.all_eq_true.mp still m hm) p (mem_bodyPositions at')
      have under := List.isPrefixOf_iff_prefix.mpr inside
      simpa [under, at'] using point
    · obtain ⟨pi, info, kind⟩ := (Option.any_eq_true _ _).mp header
      exact ⟨pi, info, eq_of_beq kind, enters⟩

private def exits (c : SiteCode) : Bool :=
  c.sites.any fun site => (c.base.source.fn? site.fn).any fun f => site.solo.any fun m => m.leaves f

private theorem exits_exclude_stay (c : SiteCode) (h : exits c = true) : ¬ MembersStayInRegion c := by
  obtain ⟨site, mem, found⟩ := List.any_eq_true.mp h
  obtain ⟨f, fn, leaving⟩ := (Option.any_eq_true _ _).mp found
  obtain ⟨m, hm, leaves⟩ := List.any_eq_true.mp leaving
  intro stay
  rw [stay site mem f fn m hm] at leaves
  cases leaves

#guard earlyCode.any Probe.SiteViews.formedB
#guard earlyCode.any exits
#guard earlyCode.any fun c => !(sitesOf c.base.params c.base.source).contains early

-- Missing code, a missing row and a missing key all give none. The test
-- selects a row and reads its flag before any expected value is supplied.
private def sample (text : String) (site : SourceSite) (taken : Bool)
    (observe : SiteCode → Machine SourcePt → Frame SourcePt → Control SourcePt → MemberKey → Option Bool) :
    Option Bool :=
  (baseFor text).bind fun base =>
    let c : SiteCode := ⟨base, [site]⟩
    let env : Env := { overlap := fun _ _ => taken }
    (picked c env 100 (Machine.start c)).findSome? fun m =>
      m.strands.findSome? fun st =>
        match st.mode, st.pending, st.frames with
        | .run, [], f :: _ =>
          match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | .ok _ _ ctl =>
            m.members.findSome? fun (y, k) =>
              if ctl.waits && k.taken == taken && y.isPrefixOf f.origin then observe c m f ctl k else none
          | _ => none
        | _, _, _ => none

private def earlyJoin : Option Bool :=
  sample returning early false fun c m f ctl k =>
    let view := viewsAt c c.launchView m k.origin k.site
    if f.point.fn == "f" && f.point.pos == [1, 0, 0] && k.index == 0 &&
      (match ctl with | .join _ => true | _ => false) && (view.member k.index).leaves then
      some (view.member k.index).mayWait
    else none

private def atomicMark (declared taken swap : Bool) : Option Bool :=
  sample (indirect declared) pair taken fun c m f ctl k =>
    if f.point.fn == "leaf" && k.index == 1 &&
      (match ctl with | .atomicBegin .. => true | _ => false) &&
      (m.members.any fun (_, j) => j.origin == k.origin && j.site == k.site && j.index == 0 && j.taken == taken) then
      let view := viewsAt c c.launchView m k.origin k.site
      some (view.member (if swap then 0 else k.index)).mayWait
    else none

private def calls (declared : Bool) : Option Bool :=
  (baseFor (indirect declared)).map fun base => CallsDeclareWaits base.params base.source

#guard earlyJoin == some false
#guard calls true == some true
#guard calls false == some false
#guard atomicMark true false false == some true
#guard atomicMark true true false == some true

#guard atomicMark true false true == some false
#guard atomicMark true true true == some false
#guard atomicMark false false false == some false
#guard atomicMark false true false == some false

-- Trial expectations for the four negative controls and the call check.
#guard atomicMark true false true == some true
#guard atomicMark true true true == some true
#guard atomicMark false false false == some true
#guard atomicMark false true false == some true
#guard calls false == some true

-- Choose strand steps explicitly so that the host can end execution just
-- before the atomic entry. The default picker would end it at once.
private def terminal (swap : Bool) (c : SiteCode) (env : Env) : Nat → Machine SourcePt → Bool
  | 0, _ => false
  | fuel + 1, m =>
    let witness := (stepAt c env m .terminate).any fun last =>
      last.endedByHost && last.strands.any fun st =>
        match st.mode, st.pending, st.frames with
        | .run, [], f :: _ =>
          match execRow st.reach (Code.rowAt c f.point f.act) last.store [] with
          | .ok _ _ (.atomicBegin ..) =>
            let marked := fun (i : Nat) => last.members.any fun (y, k) =>
              y.isPrefixOf f.origin && k.index == i && !k.taken &&
                ((viewsAt c c.launchView last k.origin k.site).member (if swap && i == 1 then 0 else k.index)).mayWait
            marked 0 && marked 1
          | _ => false
        | _, _, _ => false
    witness || (stepAt c env m (.strand [])).any (terminal swap c env fuel)

private def nestedEnd (swap : Bool) : Bool :=
  match baseFor (indirect true true) with
  | none => false
  | some base =>
    let c : SiteCode := ⟨base, [{ fn := "main", first := [0], form := .loop },
      { pair with first := [0, 0, 0] }]⟩
    terminal swap c { inputs := { termination := some (0, .owned .unit) } } 60 (Machine.start c)

#guard nestedEnd false
#guard !nestedEnd true

end SourceWaitsFixture
