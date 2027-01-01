import Whitefoot.SafetyProof.MemberTransitions
import Fixtures.PinnedActs
import Fixtures.LaunchRun

/-! # A member binds the value of a subscript [PAR-2, STATE-1]

The input slots differ. Keep the machines on both sides of the binding so
that a read with no destination write cannot pass the same check. -/

namespace MemberBinding

open Kernel

def body (init : String) : List String :=
  [init, "  set a[1_u64] = 7_u64;"] ++
    DerivedSites.times 2 ["    let q = i;", "    let y = a[q];", "    let z = y;"]

def direct : Source := DerivedSites.mainOf (body (DerivedSites.array "a" 2))

def source : Source :=
  DerivedSites.programOf (["alias exit_status = std::process::exit_status;",
    "fn make() -> result: Array<u64, 2> pure {", DerivedSites.array "x" 2, "  return x;", "}",
    "fn main() -> status: std::process::ExitStatus pure {"] ++ body "  let a = make();" ++
    ["  return exit_status(code: 0_u8);", "}"])

structure Binding where
  code : SiteCode
  strand : StrandId
  before : Machine SourcePt
  after : Machine SourcePt
  frame : Frame SourcePt
  q : String
  original : Held

def bindingIn (src : Source) (i : Nat) : Option Binding := do
  let site ← LaunchRun.siteIn src
  let code := LaunchRun.codeOf src site
  let prefixMachines := LaunchRun.toLaunch code 200 (Machine.start code)
  let launch ← prefixMachines.getLast?
  let first ← stepBy code SharedOffsets.env launch []
  let (strand, _) ← first.members.find? fun x =>
    !launch.members.contains x && x.2.taken && x.2.index == i
  let start ← rowFrame? first (.strand strand)
  let before ← stepBy code SharedOffsets.env.solo first strand
  let frame ← rowFrame? before (.strand strand)
  let after ← stepBy code SharedOffsets.env.solo before strand
  let original ← prefixMachines.findSome? fun m =>
    m.store.get? (memberBinding frame (binderName "a" [0]))
  return { code, strand, before, after, frame, original, q := binderName "q" start.point.pos }

def binding := bindingIn source

def slot (b : Binding) (i : Nat) : Option Held :=
  let a := memberBinding b.frame (binderName "a" [0])
  b.before.store.get? { a with path := a.path ++ Layout.slotPath i }

def destination (b : Binding) (m : Machine SourcePt) : Option Held :=
  m.store.get? (memberBinding b.frame (binderName "y" b.frame.point.pos))

def checked (b : Binding) (i n : Nat) : Bool :=
  countIn b.before.store b.frame b.q == some i &&
  slot b i == some (.owned (.int 64 false n)) &&
  (destination b b.before).isNone && destination b b.after == slot b i

#guard (bindingIn direct 1).any fun b =>
  checked b 1 7 && destination b b.after != slot b 0 && !checked { b with after := b.before } 1 7
#guard (bindingIn direct 0).any fun b => checked b 0 0

#guard (binding 1).any fun b =>
  checked b 1 7 && destination b b.after != slot b 0 && !checked { b with after := b.before } 1 7
#guard (binding 0).any fun b => checked b 0 0

open Kernel.SiteSteps

variable {src : Source}

def quiet : SiteState src → List (Act (siteStateSetting src)) → Bool
  | _, [] => true
  | st, act :: rest => st.known.isEmpty && !(taken st act).writes && quiet (siteAct st act) rest

theorem supported {st : SiteState src} {acts : List (Act (siteStateSetting src))}
    (ok : quiet st acts = true) (id : ActId) (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop) :
    StepsSupport [] id st acts a prior := by
  apply LaunchRun.support_of
  intro pre act post eq
  subst acts
  induction pre generalizing st with
  | nil =>
    simp only [List.nil_append, quiet, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at ok
    exact ok.1
  | cons x pre ih =>
    simp only [List.cons_append, quiet, Bool.and_eq_true] at ok
    exact ih ok.2

/-- Recover the actual incoming edge of the next statement. Require both
the subscript read and the declaration of the destination on that edge. -/
def edgeFor (src : Source) (b : Binding) : Option (SiteState src × List (Act (siteStateSetting src))) := do
  let site ← LaunchRun.siteIn src
  let f ← src.fn? "main"
  let c := soloCode secondCaseParams src f [.iteration site.first]
  let next ← rowFrame? b.after (.strand b.strand)
  let .step p acts := (SymCode.into c (SPt.of next.point) : Into (siteStateSetting src) SPt) | none
  guard (p == SPt.of b.frame.point)
  let st ← siteAt c (siteDerivationFor src c) p
  guard (acts.any fun
    | .read _ r path => r == binderName "a" [0] && !path.isEmpty
    | _ => false)
  guard (acts.any fun
    | .declare _ r _ _ => r == binderName "y" b.frame.point.pos
    | _ => false)
  return (st, acts)

def edge := edgeFor source

-- The chapter setting cannot evaluate the array construction in the
-- direct caller. Its machine still executes the read and declaration.
#guard ((bindingIn direct 1).bind (edgeFor direct)).any fun (st, acts) =>
  quiet st acts && st.nodes.any fun n =>
    match n.kind with
    | .val (.row r _) => (rowKeyParts r).1 == "array_filled" &&
        ((siteStateSetting direct).apply r [.int 64 false 0]).isNone
    | _ => false

#guard ((binding 1).bind edge).any fun (st, acts) => quiet st acts

#print axioms supported

open StatementInstances Kernel.StateProof

def simple : Act (siteStateSetting src) → Bool
  | .read .. | .declare .. => true
  | _ => false

def replay (hist : (siteStateSetting src).History) :
    SiteState src → List (Act (siteStateSetting src)) → ArrivalAt (siteStateSetting src) → SValuation →
    Option (ArrivalAt (siteStateSetting src))
  | _, [], a, _ => some a
  | st, act :: rest, a, v =>
    if (simple act && st.WellFormed && act.formedIn st && !st.has "%quotient bound") = true then
      (pinAct (fun _ _ _ _ => hist) LaunchRun.blank st act a v).bind fun x =>
        replay hist (siteAct st act) rest x.1 x.2
    else none

theorem replay_sound (laws : StateLaws (siteStateSetting src)) {hist : (siteStateSetting src).History} :
    ∀ {acts : List (Act (siteStateSetting src))} {st : SiteState src} {a b : ArrivalAt (siteStateSetting src)}
      {v : SValuation} {prior : SValuation → Prop}, Pinned st a prior v →
      replay hist st acts a v = some b → ∃ out, Performs st acts a b prior out
  | [], st, a, b, _, prior, _, h => by
    cases h
    exact ⟨prior, .nil st a prior⟩
  | act :: rest, st, a, b, v, prior, pinned, h => by
    simp only [replay] at h
    split at h
    case isFalse => cases h
    rename_i ok
    obtain ⟨⟨d, w⟩, one, more⟩ := Option.bind_eq_some_iff.1 h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨plain, wf⟩, formed⟩, free⟩ := ok
    have same : taken st act = act ∧ siteAct st act = st.perform act := by
      cases act with
      | read | declare => exact ⟨rfl, rfl⟩
      | _ => cases plain
    obtain ⟨runs, next⟩ := pinAct_sound LaunchRun.noConstants laws wf formed pinned one
    rw [← same.2] at next
    obtain ⟨out, tail⟩ := replay_sound laws next more
    refine ⟨out, .cons st act rest a d b prior out ?_ free ?_ ?_ ?_⟩
    · rw [same.1]
      exact formed
    · rw [same.1]
      exact runs
    · intro _ _ _ _ _ _ name r args ty occ row rt eq
      subst eq
      cases plain
    · rw [same.1]
      exact tail

section

variable (program : Source)

def arrival (b : Binding) : ArrivalAt (siteStateSetting program) :=
  { store := b.before.store, entry := {}, history := ValidityDigest.ofTrace b.before.trace,
    place := fun r => some (memberBinding b.frame r), took := fun _ => none }

/-- The machine supplies the array when first bound and the local index
at the read. This assignment to the symbolic inputs is a candidate checked
by coversB, with no claim about valuations on the way to this edge. -/
def inputs (b : Binding) (st : SiteState program) : SValuation :=
  let q := b.before.store.get? (memberBinding b.frame b.q)
  let own := fun x => if st.tyOf x == some ((siteStateSetting program).int 64 false) then q else some b.original
  { (placed LaunchRun.blank (arrival program b)) with own, base := fun x => (own x).bind fun
      | .owned n => some n
      | _ => none }

def sameStore (s t : Store) : Bool := decide (s.roots = t.roots ∧ s.acts = t.acts)

theorem sameStore_eq {s t : Store} (h : sameStore s t = true) : s = t := by
  obtain ⟨roots, acts⟩ := of_decide_eq_true h
  cases s
  cases t
  simp_all

def matchesEdge (b : Binding) (st : SiteState program) (acts : List (Act (siteStateSetting program))) : Bool :=
  quiet st acts && acts.all simple && coversB st (arrival program b) (inputs program b st) &&
    (replay (ValidityDigest.ofTrace b.after.trace) st acts (arrival program b) (inputs program b st)).any fun result =>
      sameStore result.store b.after.store

/-- The input constraint has a witness. The replay gives an edge ending
in the actual machine store and supports every action of that edge. -/
theorem matchesEdge_sound (laws : StateLaws (siteStateSetting program)) {b : Binding}
    {st : SiteState program} {acts : List (Act (siteStateSetting program))}
    (ok : matchesEdge program b st acts = true) :
    CoversUnder _ st (arrival program b) (inputs program b st) ∧
    ∃ (result : ArrivalAt (siteStateSetting program)) (out : SValuation → Prop), result.store = b.after.store ∧
      SiteEdge [] b.frame.act st acts (arrival program b) result (fun v => v = inputs program b st) out := by
  simp only [matchesEdge, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨support, shapes⟩, covered⟩, done⟩ := ok
  obtain ⟨result, ran, after⟩ := (Option.any_eq_true _ _).mp done
  have pinned : Pinned st (arrival program b) (fun v => v = inputs program b st) (inputs program b st) :=
    ⟨rfl, rfl, by rintro _ rfl _ _ _; rfl⟩
  obtain ⟨out, run⟩ := replay_sound laws pinned ran
  refine ⟨coversB_sound covered, result, out, sameStore_eq after, run, ?_, supported support _ _ _⟩
  intro act mem
  have plain := List.all_eq_true.mp shapes act mem
  cases act with
  | read | declare => rfl
  | _ => cases plain

open Kernel.SiteEdges

def stepB (c : SrcCode (siteStateSetting program)) (b : Binding) (q : SPt) : Bool :=
  match (SymCode.into c q : Into (siteStateSetting program) SPt) with
  | .step p acts =>
    decide (q ∈ c.order) && decide (p = SPt.of b.frame.point) &&
      (siteAt c (siteDerivationFor program c) p).any fun st => matchesEdge program b st acts
  | _ => false

theorem stepB_inv (c : SrcCode (siteStateSetting program)) (b : Binding) (q : SPt)
    (ok : stepB program c b q = true) :
    ∃ acts st, q ∈ c.order ∧ SymCode.into c q = .step (SPt.of b.frame.point) acts ∧
      siteAt c (siteDerivationFor program c) (SPt.of b.frame.point) = some st ∧
      matchesEdge program b st acts = true := by
  unfold stepB at ok
  split at ok
  · rename_i p acts into
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at ok
    obtain ⟨⟨listed, rfl⟩, st, look, checkedEdge⟩ := ok
    exact ⟨acts, st, listed, into, look, checkedEdge⟩
  · cases ok

theorem step_sound (laws : StateLaws (siteStateSetting program)) (f : SourceFn) (site : SourceSite)
    (b : Binding) (q : SPt) (D : SPt → Prop) (alive : String → Prop)
    (ok : stepB program (soloCode secondCaseParams program f [.iteration site.first]) b q = true) :
    let ms := [SoloMember.iteration site.first]
    let derive := siteJudge secondCaseParams program f ms
    ∃ (st : SiteState program) (result : ArrivalAt (siteStateSetting program)) (out : SValuation → Prop),
      codeAt secondCaseParams program f ms derive (SPt.of b.frame.point) = some st ∧
      CoversUnder _ st (arrival program b) (inputs program b st) ∧ result.store = b.after.store ∧
      ∀ base, Segment secondCaseParams program f ms derive D [] alive b.frame.act base
        ⟨SPt.of b.frame.point, arrival program b, fun v => v = inputs program b st, []⟩ ⟨q, result, out, []⟩ := by
  obtain ⟨acts, st, listed, into, look, checkedEdge⟩ := stepB_inv program _ _ _ ok
  obtain ⟨covered, result, out, store, run⟩ := matchesEdge_sound program laws checkedEdge
  exact ⟨st, result, out, look, covered, store,
    fun _ => .snoc .nil (.step listed into look run (fun _ mem => (List.not_mem_nil mem).elim))⟩

end

def agrees (b : Binding) : Bool := Id.run do
  let some site := LaunchRun.siteIn source | return false
  let some f := source.fn? "main" | return false
  let some next := rowFrame? b.after (.strand b.strand) | return false
  return (edge b).isSome &&
    stepB source (soloCode secondCaseParams source f [.iteration site.first]) b (SPt.of next.point)

#print axioms step_sound
#print axioms matchesEdge_sound

#guard (binding 1).any fun b =>
  agrees b && b.original == .owned (Owned.fullArray [.int 64 false 0, .int 64 false 0]) &&
    !agrees { b with original := .owned (Owned.fullArray [.int 64 false 3, .int 64 false 0]) }
#guard (binding 0).any agrees

#print axioms replay_sound

end MemberBinding

namespace MemberBinding
open Kernel

theorem index_read (b : Binding) :
    SiteEdges.ReadsMachine (arrival source b) b.before b.frame b.q :=
  SiteEdges.ReadsMachine.of_lookup (loc := memberBinding b.frame b.q) rfl rfl rfl

/-- The accumulated target and its temporary have one symbolic value.
Only the actual uses of a binding can justify reading it as an offset. -/
def copied (initial : Nat) : Option (Nat × Nat × Bool) := do
  let src := DerivedSites.mainOf ([s!"  let s = {initial}_u64;"] ++
    DerivedSites.times 4 ["    let t = s;", "    set s = t +wrap 1_u64;"])
  let site : SourceSite := { fn := "main", first := [1], form := .loop }
  guard ((sitesOf secondCaseParams src).contains site)
  let c : SiteCode := ⟨{ source := src, params := secondCaseParams }, [site]⟩
  let (m, _) ← SharedOffsets.launched c
  let b ← stepBy c SharedOffsets.env m []
  let (y, _) ← b.members.find? fun x => !m.members.contains x && x.2.taken && x.2.index == 0
  let s ← b.strand? y
  let before ← rowFrame? b (.strand y)
  let u ← stepBy c SharedOffsets.env.solo b y
  let g ← rowFrame? u (.strand y)
  let r := binderName "s" [0]
  let t := binderName "t" before.point.pos
  let f ← src.fn? "main"
  let code := soloCode secondCaseParams src f [.iteration site.first]
  let st ← (siteStatesOf code (siteDerivationFor src code)).lookup (SPt.of g.point)
  guard ((st.formal? r).isNone && (st.formal? t).isNone)
  let x ← (st.rootVer r).bind st.valueOf
  let z ← (st.rootVer t).bind st.valueOf
  guard (x == z && standsAt y "main" [1,0,1] u)
  let target ← offsetAt y "main" u (.value r [1,0,1])
  let temp ← offsetAt y "main" u (.value t [1,0,1])
  let current ← u.strand? y
  -- Equal contents at initial zero still leave distinct target addresses.
  guard (current.reached (memberBinding g r) != memberBinding g r)
  guard (current.reached (memberBinding g t) == memberBinding g t)
  guard ((current.reach.redirect.find? (fun (cell, _) => cell.covers (memberBinding g t))).isNone)
  return (target, temp, b.store.get? (s.reached (memberBinding before r)) == some (.owned (.int 64 false 0)))

#guard copied 10 == some (10, 0, true)
#guard copied 0 == some (0, 0, true)

end MemberBinding

namespace MemberBinding
open Kernel Kernel.SiteEdges Kernel.SiteSteps

def running (b : Binding) : Started SiteCode :=
  ⟨b.code, Code.entryStart b.code, Code.entryStart_formed b.code⟩

theorem binding_step {i : Nat} {b : Binding} (found : binding i = some b) :
    stepBy (running b) SharedOffsets.env.solo b.before b.strand = some b.after := by
  rw [stepBy_started]
  simp only [binding, bindingIn, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at found
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ran, _, _, rfl⟩ := found
  exact ran

def atNext (b : Binding) (next : SPos) : Bool :=
  standsAt b.strand "main" next b.after && !(next == b.frame.point.pos)

def nextCheck (src : Source) (b : Binding) : Bool :=
  (src.fn? "main").any fun f =>
    (LaunchRun.siteIn src).any fun site =>
      (rowFrame? b.after (.strand b.strand)).any fun g =>
        atNext b g.point.pos &&
          stepB src (soloCode secondCaseParams src f [.iteration site.first]) b
            { fn := "main", pos := g.point.pos }

#guard (binding 1).any (nextCheck source)
#guard (binding 0).any (nextCheck source)

theorem nextCheck_inv {program : Source} {b : Binding} (ok : nextCheck program b = true) :
    ∃ f site g, program.fn? "main" = some f ∧ LaunchRun.siteIn program = some site ∧
      rowFrame? b.after (.strand b.strand) = some g ∧ atNext b g.point.pos = true ∧
      stepB program (soloCode secondCaseParams program f [.iteration site.first]) b
        { fn := "main", pos := g.point.pos } = true := by
  simp only [nextCheck, Option.any_eq_true, Bool.and_eq_true] at ok
  obtain ⟨f, fn, site, launch, g, frame, ready, checkedEdge⟩ := ok
  exact ⟨f, site, g, fn, launch, frame, ready, checkedEdge⟩

/-- The next visible statement is past the use of q. No equality
between the logical and physical stores of other members is needed. -/
theorem next_aligned {b : Binding} {next : SPos} (ok : atNext b next = true)
    (a : ArrivalAt (siteStateSetting source)) (out : SValuation → Prop) :
    Aligned b.strand "main" [.value b.q b.frame.point.pos] b.after
      (⟨{ fn := "main", pos := next }, a, out, []⟩ : EdgeCut source) := by
  simp only [atNext, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at ok
  obtain ⟨s, g, tail, strand, frames, _, _, pos, _⟩ := visible_here ok.1
  rintro p ⟨t, h, rest, atT, atH, _, _, atP, _⟩
  obtain rfl := Option.some.inj (strand.symm.trans atT)
  obtain ⟨rfl, _⟩ := List.cons.inj (frames.symm.trans atH)
  have eq := pos.symm.trans atP
  rw [← eq]
  refine ⟨rfl, ?_⟩
  intro r i n hit
  cases i with
  | zero => simp [Ne.symm ok.2] at hit
  | succ i => simp at hit

theorem binding_at (laws : StateLaws (siteStateSetting source)) {i : Nat} {b : Binding}
    (found : binding i = some b) (f : SourceFn) (site : SourceSite) (next : SPos)
    (D : SPt → Prop) (alive : String → Prop) (e : Entered source)
    (ready : atNext b next = true)
    (ok : stepB source (soloCode secondCaseParams source f [.iteration site.first]) b
      { fn := "main", pos := next } = true) :
    let ms := [SoloMember.iteration site.first]
    let derive := siteJudge secondCaseParams source f ms
    ∃ st, codeAt secondCaseParams source f ms derive (SPt.of b.frame.point) = some st ∧
      CoversUnder _ st (arrival source b) (inputs source b st) ∧
      StepAt (running b) SharedOffsets.env b.strand "main" [.value b.q b.frame.point.pos]
        secondCaseParams f ms derive D [] alive b.frame.act e (fun w z => z.arrival.store = w.store)
        b.before ⟨SPt.of b.frame.point, arrival source b, fun v => v = inputs source b st, []⟩ := by
  obtain ⟨st, result, out, look, cover, store, segment⟩ :=
    step_sound source laws f site b _ D alive ok
  refine ⟨st, look, cover, ?_⟩
  intro w step
  obtain rfl := Option.some.inj (step.symm.trans (binding_step found))
  exact ⟨_, segment (some e), store, next_aligned ready result out⟩

theorem checked_at (laws : StateLaws (siteStateSetting source)) {i : Nat} {b : Binding}
    (found : binding i = some b) (ok : nextCheck source b = true)
    (D : SPt → Prop) (alive : String → Prop) (e : Entered source) :
    ∃ (f : SourceFn) (site : SourceSite) (st : SiteState source), source.fn? "main" = some f ∧ LaunchRun.siteIn source = some site ∧
      CoversUnder _ st (arrival source b) (inputs source b st) ∧
      StepAt (running b) SharedOffsets.env b.strand "main" [.value b.q b.frame.point.pos]
        secondCaseParams f [.iteration site.first] (siteJudge secondCaseParams source f [.iteration site.first])
        D [] alive b.frame.act e (fun w z => z.arrival.store = w.store)
        b.before ⟨SPt.of b.frame.point, arrival source b, fun v => v = inputs source b st, []⟩ := by
  obtain ⟨f, site, g, fn, launch, _, ready, checkedEdge⟩ := nextCheck_inv ok
  obtain ⟨st, _, cover, step⟩ := binding_at laws found f site g.point.pos D alive e ready checkedEdge
  exact ⟨f, site, st, fn, launch, cover, step⟩

#print axioms checked_at
#print axioms binding_at

/-- The same machine step above an arbitrary suspended caller stack. -/
theorem checked_stack (laws : StateLaws (siteStateSetting source)) {i : Nat} {b : Binding}
    (found : binding i = some b) (ok : nextCheck source b = true)
    (D region : SPt → Prop) (alive : String → Prop) (rest : List (ActiveCut source)) :
    ∃ (f : SourceFn) (site : SourceSite) (st : SiteState source), source.fn? "main" = some f ∧
      LaunchRun.siteIn source = some site ∧ CoversUnder _ st (arrival source b) (inputs source b st) ∧
      CutStepAt (running b) SharedOffsets.env b.strand "main" [.value b.q b.frame.point.pos]
        secondCaseParams f [.iteration site.first] (siteJudge secondCaseParams source f [.iteration site.first])
        D [] alive (fun w xs => ∃ x, xs = x :: rest ∧ x.cut.arrival.store = w.store)
        b.before (⟨b.frame.act, region,
          ⟨SPt.of b.frame.point, arrival source b, fun v => v = inputs source b st, []⟩⟩ :: rest) := by
  obtain ⟨f, site, g, fn, launch, _, ready, checkedEdge⟩ := nextCheck_inv ok
  obtain ⟨st, result, out, _, cover, store, segments⟩ :=
    step_sound source laws f site b _ D alive checkedEdge
  refine ⟨f, site, st, fn, launch, cover, ?_⟩
  intro w step
  obtain rfl := Option.some.inj (step.symm.trans (binding_step found))
  exact ⟨_, rest, .ordinary (fun e _ => segments (some e)), ⟨_, rfl, store⟩, next_aligned ready result out⟩

#print axioms checked_stack
end MemberBinding

namespace MemberBinding
open Kernel

/-- The outer strand runs the inner members in order. Record the
activation and binder each time the inner body becomes visible. -/
def innerVisits (c : SiteCode) (y : StrandId) : Nat → Machine SourcePt → List (ActId × Option Nat)
  | 0, _ => []
  | fuel + 1, u =>
    let here := [1, 0, 0, 0, 0]
    let now := if standsAt y "main" here u then
        (rowFrame? u (.strand y)).toList.map fun g =>
          (g.act, countIn u.store g (binderName "j" [1, 0, 0, 0]))
      else []
    match stepBy c SharedOffsets.env.solo u y with
    | none => now
    | some w => now ++ innerVisits c y fuel w

def nestedCuts : Option (List (ActId × Option Nat) × Bool × Bool × Bool) := do
  let src := DerivedSites.nested
  let prm := DerivedSites.params
  let c : SiteCode := ⟨{ source := src, params := prm }, sitesOf prm src⟩
  let (m, frame) ← SharedOffsets.launched c
  let first ← stepBy c SharedOffsets.env m []
  let (y, _) ← first.members.find? fun x => x.2.taken && x.2.index == 0
  let f ← src.fn? "main"
  let outer := [SoloMember.iteration [1]]
  let both := outer ++ [.iteration [1, 0, 0]]
  let h : SPt := { fn := "main", pos := [1, 0, 0], tag := "header" }
  let hasPath := ((c.launchView frame.point).member 0).accesses.any fun a =>
    a.place.any fun p => p.path == both
  return (innerVisits c y 60 first, hasPath,
    (SymCode.nextInputs (soloCode prm src f outer) h).isEmpty,
    (SymCode.nextInputs (soloCode prm src f both) h).isEmpty)

#guard nestedCuts == some ([(([0,0],0), some 0), (([0,1],0), some 1), (([0,2],0), some 2)],
  true, false, true)

/-- The machine entering the inner launch and its immediate predecessor. -/
def innerLaunch (c : SiteCode) (y : StrandId) :
    Nat → Machine SourcePt → Option (Machine SourcePt × Machine SourcePt × Frame SourcePt)
  | 0, _ => none
  | fuel + 1, prior => do
    let u ← stepBy c SharedOffsets.env prior y
    let st ← u.strand? y
    let g ← st.frames.head?
    match execRow st.reach (Code.rowAt c g.point g.act) u.store [] with
    | .ok _ _ (.overlap ..) => return (prior, u, g)
    | _ => innerLaunch c y fuel u

/-- Compare the enclosing binding in the raw stores and in the namespace
used to read the inner launch. Check the two endpoints there as well. -/
def nestedStores : Option (Bool × Bool × Bool × Bool × List (Option Nat)) := do
  let src := DerivedSites.nested
  let prm := DerivedSites.params
  let c : SiteCode := ⟨{ source := src, params := prm }, sitesOf prm src⟩
  let (m, _) ← SharedOffsets.launched c
  let first ← stepBy c SharedOffsets.env m []
  let (y, _) ← first.members.find? fun x => x.2.taken && x.2.index == 0
  let (prior, u, g) ← innerLaunch c y 60 first
  let s := binderName "s" [0]
  let owner := homeIn g.point.inside g.act s
  let localKey := Place.binding g.act s
  let view := siteStore src {} u g
  return (g.point.pos == [1,0,0] && owner != g.act,
    u.store.get? (Place.binding owner s) == some (.owned (.int 64 false 10)),
    (prior.store.get? localKey).isNone && (u.store.get? localKey).isNone,
    view.get? localKey == some (.owned (.int 64 false 10)),
    [binderName "j" [1,0,0,0], hiddenName "upper" [1,0,0]].map (countIn view g))

#eval show IO Unit from do
  let result := nestedStores
  unless result == some (true, true, true, true, [some 0, some 3]) do
    throw (IO.userError s!"inner launch stores: {repr result}")

/-- A missing local binding in the predecessor suffices to separate the
two stores for every choice of launch ledger. -/
theorem distinctStores {c : Started SiteCode} {env : Env} {prior u : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger)
    {x : String} {pos : SPos} {value : Owned}
    (read : u.store.get? (Place.binding (homeIn g.point.inside g.act (binderName x pos)) (binderName x pos)) =
      some (.owned value))
    (missing : prior.store.get? (Place.binding g.act (binderName x pos)) = none) :
    prior.store ≠ siteLaunchStore c env u g history := by
  intro eq
  rw [eq, SiteEdges.launch_binder (c := c) (env := env) (g := g) (x := x) (pos := pos) history read] at missing
  contradiction

#print axioms distinctStores

/-- Use the binder as an actual offset in the access list. -/
def nestedIndex : Source :=
  DerivedSites.mainOf ([DerivedSites.array "a" 3, "  let s = 10_u64;"] ++
    DerivedSites.times 2 ["    for (j in 0_u64..3_u64) {", "      set s = s +wrap a[j];", "    }"])

def nestedEnv : Env := { overlap := fun _ site => site == 1 }

def loopLaunch (c : SiteCode) : Nat → Machine SourcePt → Option (Machine SourcePt × Frame SourcePt)
  | 0, _ => none
  | fuel + 1, u => do
    if let some (_, g) := SharedOffsets.launchFrom c 1 u then
      if g.point.pos == [2] then return (u, g)
    loopLaunch c fuel (← stepBy c nestedEnv u [])

def readsAt (c : SiteCode) (y : StrandId) (p : SitePlace) :
    Nat → Machine SourcePt → List (List (Option Nat))
  | 0, _ => []
  | fuel + 1, u =>
    let now := if standsAt y p.fn p.here u then [p.offsets.map (offsetAt y p.fn u)] else []
    match stepBy c nestedEnv.solo u y with
    | none => now
    | some w => now ++ readsAt c y p fuel w

def nestedReads : Option (List SPos × List (Bool × List (List (Option Nat)))) := do
  let prm := DerivedSites.params
  let sites := sitesOf prm nestedIndex
  let c : SiteCode := ⟨{ source := nestedIndex, params := prm }, sites⟩
  let (m, frame) ← loopLaunch c 100 (Machine.start c)
  let first ← stepBy c nestedEnv m []
  let (y, _) ← first.members.find? fun x => x.2.taken && x.2.index == 0
  let ps := ((c.launchView frame.point).member 0).accesses.filterMap (·.place)
  let here := [2, 0, 0, 0, 0]
  let j := binderName "j" [2, 0, 0, 0]
  return (sites.map (·.first), (ps.filter fun p => p.offsets.contains (.value j here)).map fun p =>
    (p.here == here && p.path == [.iteration [2], .iteration [2, 0, 0]], readsAt c y p 60 first))

#eval show IO Unit from do
  let result := nestedReads
  unless result == some ([[0], [2], [2,0,0]], [(true, [[some 0], [some 1], [some 2]])]) do
    throw (IO.userError s!"inner offset observations: {repr result}")
end MemberBinding
