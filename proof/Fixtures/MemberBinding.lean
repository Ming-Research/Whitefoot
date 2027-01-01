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

def bindingIn (src : Source) (i : Nat) : Option Binding := do
  let site ← LaunchRun.siteIn src
  let code := LaunchRun.codeOf src site
  let (launch, _) ← SharedOffsets.launched code
  let first ← stepBy code SharedOffsets.env launch []
  let (strand, _) ← first.members.find? fun x =>
    !launch.members.contains x && x.2.taken && x.2.index == i
  let start ← rowFrame? first (.strand strand)
  let before ← stepBy code SharedOffsets.env.solo first strand
  let frame ← rowFrame? before (.strand strand)
  let after ← stepBy code SharedOffsets.env.solo before strand
  return { code, strand, before, after, frame, q := binderName "q" start.point.pos }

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

def arrival (b : Binding) : ArrivalAt (siteStateSetting source) :=
  { store := b.before.store, entry := {}, history := ValidityDigest.ofTrace b.before.trace,
    place := fun r => some (memberBinding b.frame r), took := fun _ => none }

def inputs (b : Binding) (st : SiteState source) : SValuation :=
  let q := b.before.store.get? (memberBinding b.frame b.q)
  let array := Owned.arrayParts 2 (Parts.ofList [some (.int 64 false 0), some (.int 64 false 0)])
  let own := fun x => if st.tyOf x == some ((siteStateSetting source).int 64 false) then q else some (.owned array)
  { (placed LaunchRun.blank (arrival b)) with own, base := fun x => (own x).bind fun
      | .owned n => some n
      | _ => none }

def agrees (b : Binding) : Bool :=
  (edge b).any fun (st, acts) =>
    (replay (ValidityDigest.ofTrace b.after.trace) st acts (arrival b) (inputs b st)).any fun result =>
      result.store.roots == b.after.store.roots && result.store.acts == b.after.store.acts

#eval show IO Unit from do
  let some b := binding 1 | return
  let some (st, acts) := edge b | return
  let mut t := st
  let mut v := inputs b st
  let mut a := arrival b
  let hist : HistoryOf (siteStateSetting source) := fun _ _ _ _ => ValidityDigest.ofTrace b.after.trace
  for act in acts do
    let w := v.supply (supplied t act LaunchRun.blank)
    IO.println s!"binding checks {simple act} {t.WellFormed} {act.formedIn t} {t.has "%quotient bound"} {pinsB t act (supplied t act LaunchRun.blank)} {State.makesPinned t act} {(takeAct hist LaunchRun.blank t w a act).isSome}"
    IO.println s!"binding nodes {repr (evalAll _ w (t.perform act))}"
    let some (next, val) := pinAct hist LaunchRun.blank t act a v | return
    t := siteAct t act
    a := next
    v := val
  IO.println s!"binding stores {repr a.store.roots} {repr b.after.store.roots}"

#guard (binding 1).any agrees
#guard (binding 0).any agrees

#print axioms replay_sound

end MemberBinding
