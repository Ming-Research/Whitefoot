import Whitefoot.LaunchViewsProof
import Whitefoot.SourceLaunches
import Whitefoot.BodyPositions
import Fixtures.ConcurrencyPremises
import Fixtures.OverlapCase

/-!
# Which site an origin reaches depends on the execution

A site's view is given by the origin that reaches it and how many sites that
origin reached before (`Views`). The two programs here show that this key
names a site only together with the execution: a function called before a
site of its caller runs its own site first, whatever their order in the
source, and an input selects which of two sites is reached first. So no view
given by the key alone fits their launches, and the view of the point each
launch is recorded at (`viewsAt`) fits them, as it does a site in a loop.

The last two parts run the condition on the implementation's choice
(`PermittedLaunches`) and the one on a reader's sites (`SitesFormed`) on an
instance that meets each and on instances that break it.
-/

namespace Probe.SiteViews

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises

section Launches

variable {C P Q : Type} [Code C P]

/-- The sites the root's origin reaches in one execution that overlaps
nothing: how many it reached before, and how many members it launches. -/
def launches (c : C) (env : Env) : Nat → Machine P → List (Nat × Nat)
  | 0, _ => []
  | n + 1, m =>
    let here := m.strands.filterMap fun st =>
      match st.mode, st.pending, st.frames with
      | .run, [], f :: _ =>
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok _ _ (.overlap members _ _) => some ((m.counts f.origin).sites, members.length)
        | _ => none
      | _, _, _ => none
    here ++ match pick c env m with
      | some m' => launches c env n m'
      | none => []

/-- The machines of one run, in order. -/
def runOf (c : C) (env : Env) : Nat → Machine P → List (Machine P)
  | 0, m => [m]
  | n + 1, m =>
    m :: match pick c env m with
      | some m' => runOf c env n m'
      | none => []

/-- Whether each launch of a run fits its view (`LaunchesFitIn`), read by
`views` at the machine at hand: at every machine of the run, for the launch
each machine before it, or it itself, stands at. -/
def launchesFit (c : C) (env : Env) (J : Judges Q) (views : Machine P → Views Q) : Bool :=
  go [] (runOf c env 200 (Machine.start c))
where
  go : List (Machine P) → List (Machine P) → Bool
    | _, [] => true
    | before, m :: rest =>
      (m :: before).all (siteChecks (fun o n sv count => sv.fitsLaunch (env.overlap o n) count) J
        { view := views m, place := fun _ _ _ _ => none } c) && go (m :: before) rest

/-- `PermittedLaunches` at one machine: each strand that stands at a site the
choice takes has a point whose view the judgment permits. -/
def choicePermitted (c : C) (env : Env) (J : Judges Q) (views : P → SiteView Q) (m : Machine P) : Bool :=
  m.strands.all fun x =>
    match m.strand? x.id with
    | none => true
    | some st =>
      match st.frames with
      | [] => true
      | f :: _ =>
        match st.sitePoint? c m f.origin with
        | none => true
        | some pt => !env.overlap f.origin (m.counts f.origin).sites || (views pt).permits J

/-- A choice whose check fails at a reached machine is not permitted. -/
theorem choice_refused {c : C} {env : Env} {J : Judges Q} {views : P → SiteView Q} {start m : Machine P}
    (reach : Reaches c env start m) (h : choicePermitted c env J views m = false) :
    ¬ PermittedLaunches c env J views start := by
  intro permitted
  have all : choicePermitted c env J views m = true := by
    unfold choicePermitted
    refine List.all_eq_true.mpr fun x _ => ?_
    split
    · rfl
    · rename_i st hst
      split
      · rfl
      · rename_i f callers hf
        split
        · rfl
        · rename_i pt here
          have id : st.id = x.id := by
            have same := List.find?_some (p := fun y : Strand P => y.id == x.id) hst
            simpa using same
          obtain ⟨g, ms, cells, next, site, origin, point⟩ :=
            LaunchViews.atSite_of_strandPoint (by rw [id]; exact hst) here
          cases taken : env.overlap f.origin (m.counts f.origin).sites with
          | false => rfl
          | true =>
            have ok := permitted m st g ms cells next reach site (by rw [origin]; exact taken)
            rw [point] at ok
            simpa using ok
  rw [all] at h
  cases h

end Launches

/-- The view of the site launched at each point of a source's code. -/
def pointViews (c : SiteCode) (pt : SourcePt) : SiteView SitePlace :=
  match c.siteAt pt with
  | some s => (s.view c.base.source (((s.members c.base.params c.base.source).getD []).map (·.1))).getD (.run [])
  | none => .run []

/-- `launchesFit` with the view of the point each launch is recorded at. -/
def pointsFit (c : SiteCode) (env : Env) : Bool := launchesFit c env c.judges (viewsAt c (pointViews c))

/-- `main` calls `helper`, whose site has two members, before its own site of
three; `main` comes first in the source. -/
def calledSite : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
    "  set slot^ = value;",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let a = 0_u64;",
    "  let b = 0_u64;",
    "  let c = 0_u64;",
    "  helper();",
    "  let d = 0_u64;",
    "  store(slot: &a, value: 1_u64);",
    "  store(slot: &b, value: 2_u64);",
    "  store(slot: &c, value: 3_u64);",
    "  return std::process::exit_status(code: 0_u8);",
    "}",
    "",
    "fn helper() -> result: unit pure {",
    "  let x = 0_u64;",
    "  let y = 0_u64;",
    "  store(slot: &x, value: 4_u64);",
    "  store(slot: &y, value: 5_u64);",
    "  return unit;",
    "}"])))

/-- Its code with the two runs of calls as its sites, each a permitted one. -/
def calledSiteCode : SiteCode :=
  ⟨{ source := calledSite, params := overlapCaseParams },
    [{ fn := "main", first := [5], count := 3 }, { fn := "helper", first := [2], count := 2 }]⟩

#guard calledSiteCode.sites.all (sitePermitted overlapCaseParams calledSite)

/-- How many members the view of the root's `n`-th site has. -/
def viewCount (n : Nat) : Option Nat :=
  match calledSiteCode.views [] n with
  | .run ms => some ms.length
  | _ => none


-- The views give the root's first site three members and its second two; the
-- execution launches two and then three.
#guard [viewCount 0, viewCount 1] == [some 3, some 2]
#guard launches calledSiteCode {} 200 (Machine.start calledSiteCode) == [(0, 2), (1, 3)]
#guard !launchesFit calledSiteCode {} calledSiteCode.judges fun _ => calledSiteCode.views
#guard !launchesFit calledSiteCode takeAll calledSiteCode.judges fun _ => calledSiteCode.views
#guard pointsFit calledSiteCode {}
#guard pointsFit calledSiteCode takeAll

/-- A site of two members or a site of three, as an input selects. -/
def inputSite : Script := ⟨[
  [ fun a => .finish (.input (v a "x") (0, 1)),
    fun a => .read (v a "x") fun x => .finish (.goto (0, match x with
      | .owned (.int _ _ 0) => 2
      | _ => 3)),
    fun _ => .finish (.overlap [((1, 0), []), ((1, 0), [])] [] (0, 4)),
    fun _ => .finish (.overlap [((1, 0), []), ((1, 0), []), ((1, 0), [])] [] (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- The inputs whose every value is `n`. -/
def inputOf (n : Int) : Env := { inputs := { inputValue := fun _ _ => .owned (u8 n) } }

-- The same key names a site of two members under one input and of three
-- under another, so no run's view given by the key alone fits both.
#guard launches inputSite (inputOf 0) 40 (Machine.start inputSite) == [(0, 2)]
#guard launches inputSite (inputOf 1) 40 (Machine.start inputSite) == [(0, 3)]

/-- A view of `n` members that touch nothing. -/
def idle (n : Nat) : SiteView Path' := .run (List.replicate n { accesses := [] })

#guard launchesFit inputSite (inputOf 0) pathJudges fun _ _ _ => idle 2
#guard !launchesFit inputSite (inputOf 1) pathJudges fun _ _ _ => idle 2
#guard !launchesFit inputSite (inputOf 0) pathJudges fun _ _ _ => idle 3

/-- The views of its two sites, by their points. -/
def inputViews : Pt → SiteView Path'
  | (0, 2) => idle 2
  | (0, 3) => idle 3
  | _ => .run []

#guard [0, 1].all fun n => [false, true].all fun taken =>
  launchesFit inputSite { inputOf n with overlap := fun _ _ => taken } pathJudges (viewsAt inputSite inputViews)

/-- A site in a loop's body, launched once in each of two iterations. -/
def loopSiteBase : SourceCodeK := {
  params := overlapCaseParams
  source := readSource (.node "program" (judgedItems (linesBytes [
    "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
    "  set slot^ = value;",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let a = 0_u64;",
    "  let b = 0_u64;",
    "  for (i in 0_u64..2_u64) {",
    "    store(slot: &a, value: 1_u64);",
    "    store(slot: &b, value: 2_u64);",
    "  }",
    "  return std::process::exit_status(code: 0_u8);",
    "}"]))) }

def loopSiteCode : SiteCode := ⟨loopSiteBase, [{ fn := "main", first := [2, 0, 0], count := 2 }]⟩

-- The run is permitted, and the loop, whose iterations write the same two
-- bindings, is no site.
#guard loopSiteCode.sites.all (sitePermitted overlapCaseParams loopSiteBase.source)
#guard (sitesOf overlapCaseParams loopSiteBase.source).all (·.form == .run)
#guard launches loopSiteCode {} 200 (Machine.start loopSiteCode) == [(0, 2), (1, 2)]
#guard pointsFit loopSiteCode {}
#guard pointsFit loopSiteCode takeAll

/-! ## The implementation's choice -/

/-- `choicePermitted` along a run of a source's code. -/
def choiceAlong (c : SiteCode) (env : Env) : Bool :=
  (runOf c env 200 (Machine.start c)).all (choicePermitted c env c.judges (pointViews c))

/-- The first overlap case's control whose two calls write one binding, with
its refused site listed. -/
def refusedSite : SiteCode := OverlapCaseProbe.forced sameBindingSource

#guard choiceAlong overlapCaseCode takeAll
#guard choiceAlong refusedSite {}
-- The choice that takes the refused site fails, at a machine of its run.
#guard !choiceAlong refusedSite takeAll

/-! ## The sites of a reader -/

/-- `SitesFormed` decided, the entries read for one activation: whether one is
made does not depend on it. -/
def formedB (c : SiteCode) : Bool :=
  c.sites.all fun s =>
    match c.base.source.fn? s.fn with
    | none => false
    | some f =>
      (s.solo.all fun m => (bodyPositions f.body).all fun p => !m.region.isPrefixOf p ||
        (stmtAt f.body p).all fun t =>
          (spawnBinding? t).isNone && (spawnStatement? t).isNone && t.stmt.prod != "atomic_stmt") &&
      match s.form with
      | .run => decide (2 ≤ s.count) && !s.first.isEmpty &&
        (s.positions.all fun p => (siteMember c.base.params c.base.source s f none ([], 0) [] p).isOk) &&
        (s.positions.getLast?.bind (followingWith f.body)).isSome
      | _ => (posInfo f s.first).any (·.stmt.prod == "for_stmt") && (enterWith f.body s.first 0).isSome

/-- Whether a statement has an entry does not depend on the launching frame. -/
private theorem entry_anywhere {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} {p : SPos}
    (made : (siteMember prm src s f none ([], 0) [] p).isOk = true) (inside : Option MemberAt) (act : ActId)
    (refs : List (String × Held)) : ∃ e, siteMember prm src s f inside act refs p = .ok e := by
  unfold siteMember at made ⊢
  cases info : posInfo f p with
  | none => simp [info, Except.isOk, Except.toBool] at made
  | some pi =>
    cases moves : partMove? pi.scope pi.stmt with
    | some _ => simp [info, moves, Except.isOk, Except.toBool] at made
    | none =>
      cases leads : s.leadsOn f p with
      | false => simp [info, moves, leads, Except.isOk, Except.toBool] at made
      | true =>
        simp only [moves, leads, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split <;> exact ⟨_, rfl⟩

theorem sitesFormed_of_formedB {c : SiteCode} (checked : formedB c = true) : SitesFormed c := by
  intro s mem
  have one := List.all_eq_true.mp checked s mem
  cases fn : c.base.source.fn? s.fn with
  | none => simp [fn] at one
  | some f =>
    rw [fn] at one
    obtain ⟨still, shape⟩ := Bool.and_eq_true_iff.mp one
    refine ⟨f, rfl, ?_, ?_⟩
    · intro m hm p t inside at'
      have point := List.all_eq_true.mp (List.all_eq_true.mp still m hm) p (mem_bodyPositions at')
      have under := List.isPrefixOf_iff_prefix.mpr inside
      simpa [under, at'] using point
    · cases form : s.form with
      | run =>
        simp only [form, Bool.and_eq_true, decide_eq_true_eq] at shape
        obtain ⟨⟨⟨two, placed⟩, made⟩, goes⟩ := shape
        refine ⟨two, fun none_ => ?_, fun inside act refs p hp =>
          entry_anywhere (List.all_eq_true.mp made p hp) inside act refs, goes⟩
        rw [none_] at placed
        cases placed
      | loop | certified =>
        simp only [form, Bool.and_eq_true] at shape
        obtain ⟨pi, info, kind⟩ := (Option.any_eq_true _ _).mp shape.1
        exact ⟨pi, info, eq_of_beq kind, shape.2⟩

/-- `MembersStayInRegion` decided. -/
def staysB (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).all fun f => s.solo.all fun m => !m.leaves f

theorem membersStay_of_staysB {c : SiteCode} (checked : staysB c = true) : MembersStayInRegion c := by
  intro s mem f fn m hm
  have one := List.all_eq_true.mp checked s mem
  rw [fn, Option.all_some] at one
  simpa using List.all_eq_true.mp one m hm

/-- A function whose site is of its block's first two statements. -/
def leadingSiteCode : SiteCode := siteCodeOf {
  params := overlapCaseParams
  source := readSource (.node "program" (judgedItems (linesBytes [
    "fn stay(slot: &u64) -> result: unit pure {",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let x = 0_u64;",
    "  relay(p: &x);",
    "  return std::process::exit_status(code: 0_u8);",
    "}",
    "",
    "fn relay(p: &u64) -> result: unit pure {",
    "  stay(slot: p);",
    "  stay(slot: p);",
    "  return unit;",
    "}"]))) }

/-- The first overlap case with another list of sites. -/
def withSites (sites : List SourceSite) : SiteCode := { overlapCaseCode with sites }

#guard [overlapCaseCode, calledSiteCode, loopSiteCode].all formedB
-- Two `let` statements are a run; one statement is none, nor is a function
-- the source does not have, nor a loop where the source has a call.
#guard formedB (withSites [{ fn := "main", first := [0], count := 2 }])
#guard !formedB (withSites [{ fn := "main", first := [2], count := 1 }])
-- The conditional before the last return is the last statement of a run that
-- goes on; a run that ends with the return has nowhere to go on.
#guard formedB (withSites [{ fn := "main", first := [4], count := 2 }])
#guard !formedB (withSites [{ fn := "main", first := [5], count := 2 }])
#guard !formedB (withSites [{ fn := "main", first := [2], form := .loop }])
#guard !formedB (withSites [{ fn := "absent", first := [2], count := 2 }])
-- `relay` is `pure`, so its call makes no access of `x` that conflicts with the
-- write of its declaration [PAR-1, EFF-5], and `main` has a site too.
#guard leadingSiteCode.sites == [{ fn := "main", first := [0], count := 2 }, { fn := "relay", first := [0], count := 2 }]
#guard formedB leadingSiteCode
-- The first position in no block, though the same two statements follow.
#guard !formedB { leadingSiteCode with sites := [{ fn := "relay", first := [], count := 2 }] }

end Probe.SiteViews
