import Fixtures.MemberProbe
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.ReferenceInputs

/-! # A taken member launches a run through an outer array reference -/

namespace NestedSelection
open Kernel Kernel.ReferenceSelection

def lines : List String := [
  "fn main() -> status: std::process::ExitStatus pure {",
  DerivedSites.array "a" 2,
  "  let r = &a[1_u64];",
  "  if 1_u64 == 1_u64 {",
  "    let v = r^;",
  "    let k = 4_u64;",
  "  }",
  "  let z = 3_u64;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lines))
def source := readSource (.node "program" (CTree.toTreeList items))
def inner : SourceSite := { fn := "main", first := [2, 0, 0], count := 2 }
def code : SiteCode := ⟨MemberProbe.codeOf source, [{ fn := "main", first := [2], count := 2 }, inner]⟩
def subject : Started SiteCode := ⟨code, {}, EntryStart.formed_empty⟩
def env := MemberProbe.taking.unordered
def a := binderName "a" [0]
def r := binderName "r" [1]
def base := Place.binding ([], 0) a

def child : ActId := ([0], 0)
def parent : ActId := ([], 0)
def home (_ : String) := parent
def slot := base.below (Layout.slotPath 1)
def path : RPlace String := ⟨.binding a, [.index arrayCell (.at 1)]⟩

def turn (i : Nat) : StepSource := .strand (if i < 4 then [] else [0])

def machine : Nat → M
  | 0 => Machine.start subject
  | i + 1 => (stepAt subject env (machine i) (turn i)).getD (machine i)

def ledger : Nat → Ledger
  | 0 => {}
  | i + 1 => (ledger i).step code (machine i) (turn i) (machine (i+1))

def focus (i : Nat) : Frame SourcePt :=
  (rowFrame? (machine i) (turn i)).getD { point := source.entryPt, act := parent, origin := [] }

def single (f : Frame SourcePt) (crossed : Bool) : Watch :=
  fun _ _ name => name = ⟨f, r, crossed, [base]⟩

def heldAt (i : Nat) := needsOf code (single (focus i) false) (machine i) (ledger i)

def req (i : Nat) (act : ActId) : Request :=
  ⟨.binding act r, owner (focus i), path, [base]⟩

abbrev PrefixAt (i : Nat) := Checked subject env (machine i) (ledger i) (heldAt i)

theorem runs {i : Nat} (ok : (stepAt subject env (machine i) (turn i)).isSome = true) :
    stepAt subject env (machine i) (turn i) = some (machine (i+1)) := by
  rw [machine]
  cases eq : stepAt subject env (machine i) (turn i) with
  | none => rw [eq] at ok; cases ok
  | some => rfl

def matchesAt (i : Nat) (act : ActId) : Bool :=
  (rowFrame? (machine i) (turn i)).isSome && owner (focus i) r == act &&
    Name.path ⟨focus i, r, false, [base]⟩ code (ledger i) == some path

theorem recorded {i : Nat} {act : ActId} (check : matchesAt i act = true) :
    Name.request ⟨focus i, r, false, [base]⟩ code (ledger i) = some (req i act) := by
  simp only [matchesAt, Bool.and_eq_true, beq_iff_eq] at check
  simp only [Name.request, check.2, Option.map_some, Name.atPath, check.1.2, req]

theorem prior {i : Nat} {act : ActId} (check : matchesAt i act = true) :
    (heldAt i).binding (req i act) := ⟨_, rfl, recorded check⟩

theorem word (i : Nat) : (heldAt i).descriptor base :=
  ⟨⟨focus i, r, false, [base]⟩, rfl, List.mem_singleton_self _⟩

theorem advance {i : Nat} {before : Needs} {act : ActId}
    (old : Checked subject env (machine i) (ledger i) before)
    (ok : (stepAt subject env (machine i) (turn i)).isSome = true)
    (after : matchesAt (i+1) act = true)
    (change : RowChange code (machine i) (machine (i+1)) (turn i) (ledger i) before.binding (req (i+1) act))
    (words : Words (machine i).store (machine (i+1)).store before base) : PrefixAt (i+1) := by
  refine old.step (runs ok) (single (focus (i+1)) false) ?_
  intro name eq
  change name = (⟨focus (i+1), r, false, [base]⟩ : Kernel.ReferenceSelection.Name) at eq
  subst name
  refine ⟨⟨_, recorded after, change⟩, ?_⟩
  intro p mem
  change p ∈ [base] at mem
  rw [List.mem_singleton.mp mem]
  exact words

theorem formedAt : PrefixAt 2 := by
  let empty : Watch := fun _ _ _ => False
  have start : Checked subject env (machine 0) (ledger 0) ⟨fun _ => False, fun _ => False⟩ :=
    .start ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
  have array := start.step (runs (i := 0) (by decide +kernel)) empty (fun _ h => False.elim h)
  refine advance (i := 1) (act := parent) array (by decide +kernel) (by decide +kernel) ?_ ?_
  · refine RowChange.form parent r a (owner (focus 2)) [.index arrayCell (.at 1)] (.ref slot) [base]
      (by decide +kernel) ?_ (by decide +kernel)
    have owned : owner (focus 2) a = parent := by decide +kernel
    rw [owned]
    exact .cons (.index base [] arrayCell directSubscript 1 2 0 2 rfl (by decide +kernel)
      (by decide) rfl) (.nil _)
  · exact .supplied 2 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem carry {i : Nat} {act : ActId} (old : PrefixAt i)
    (ok : (stepAt subject env (machine i) (turn i)).isSome = true)
    (before : matchesAt i act = true) (after : matchesAt (i+1) act = true)
    (quiet : rebound (machine i) (machine (i+1)) (.binding act r) = false)
    (read : (machine (i+1)).store.root? (.binding act r) = (machine i).store.root? (.binding act r))
    (kept : descriptor (machine (i+1)).store base = descriptor (machine i).store base)
    (same : owner (focus i) a = owner (focus (i+1)) a) : PrefixAt (i+1) := by
  exact advance old ok after (.kept (req i act) (owner (focus (i+1))) (prior before) quiet read same)
    (.kept (word i) kept)

theorem inMember : PrefixAt 5 := by
  have prepared : PrefixAt 3 := carry (act := parent) formedAt (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have launched : PrefixAt 4 := by
    refine advance (i := 3) (act := child) prepared (by decide +kernel) (by decide +kernel) ?_
      (.kept (word 3) (by decide +kernel))
    refine .copied (req 3 parent) child r (owner (focus 4)) (prior (i := 3) (act := parent) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    change owner (focus 3) a = owner (focus 4) a
    decide +kernel
  exact carry (act := child) launched (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#guard (formation code (machine 2) (machine 3) (turn 2) (ledger 2) parent r).isSome

def nestedFrame (m : M) : Option (Frame SourcePt) := do
  let st ← m.strand? [0]
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ =>
    match execRow st.reach (Code.rowAt subject f.point f.act) m.store [] with
    | .ok _ _ (.overlap ..) => some f
    | _ => none
  | _, _, _ => none

theorem siteOf {m : M} {f : Frame SourcePt} (found : nestedFrame m = some f) :
    ∃ st members cells next, AtSite subject m st f members cells next := by
  unfold nestedFrame at found
  obtain ⟨st, lookup, rest⟩ := Option.bind_eq_some_iff.mp found
  have id : st.id = [0] := by
    unfold Machine.strand? at lookup
    simpa using List.find?_some lookup
  split at rest
  · rename_i g gs pending mode frames
    split at rest
    · rename_i store events members cells next ran
      cases rest
      exact ⟨st, members, cells, next, by rw [id]; exact lookup, pending, mode, ⟨gs, frames⟩,
        store, events, ran⟩
    · cases rest
  · cases rest

def here (f : Frame SourcePt) := (ledger 6).atLaunch code.base.params source f

def actual (f : Frame SourcePt) : Option TargetPlace := do
  let w ← flowOf code.base.params source f.point
  ((here f).now w.reads f.act r).target.place

def observed (f : Frame SourcePt) : Bool :=
  f.act == child && owner f a == parent && owner f r == child && code.siteAt f.point == some inner &&
    refValid (machine 6).trace (.binding child r) &&
    (machine 6).members.any (fun x => x.1 == [0] && x.2.taken) &&
    (code.outerReferences inner).any fun x => x.1 == r && x.2.any fun q => q.any fun q =>
      actual f == some q.toTargetPlace && capture (here f) f.act q.toTargetPlace == some path

private theorem some_of_any {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨_, rfl, h⟩

/-- An explicit, nonempty launch selection. The activation that holds the
array is the parent, while the read of r uses the member's private copy. -/
theorem nested :
    ∃ f qs q h, Followed subject env (machine 6) (ledger 6) ∧
      LaunchingAt subject env (machine 6) f ∧ code.siteAt f.point = some inner ∧
      f.act = child ∧ owner f a = parent ∧ owner f r = child ∧
      (∃ k, ([0], k) ∈ (machine 6).members ∧ k.taken = true) ∧
      refValid (machine 6).trace (.binding child r) = true ∧
      (r, qs) ∈ code.outerReferences inner ∧ some q ∈ qs ∧ actual f = some q.toTargetPlace ∧
      Selected (here f) (launchStore (machine 6) f) f.act r q h
        [(Place.binding child a).below (Layout.slotPath 1)] := by
  have checked : (nestedFrame (machine 6)).any observed = true := by decide +kernel
  obtain ⟨f, found, data⟩ := some_of_any checked
  simp only [observed, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at data
  obtain ⟨⟨⟨⟨⟨⟨act, array⟩, holder⟩, site⟩, valid⟩, ⟨⟨s, k⟩, member, id, taken⟩⟩, ⟨⟨name, qs⟩, mem, eq, choice⟩⟩ := data
  change s = [0] at id
  change name = r at eq
  subst s name
  obtain ⟨candidate, listed, ok⟩ := choice
  obtain ⟨q, rfl, both⟩ := some_of_any ok
  simp only [Bool.and_eq_true, beq_iff_eq] at both
  have record := both.1
  unfold actual at record
  obtain ⟨w, flow, target⟩ := Option.bind_eq_some_iff.mp record
  let watch : Watch := fun _ _ name => name = ⟨f, r, true, [base]⟩
  have seen : watch (machine 6) (ledger 6) ⟨f, r, true, [base]⟩ := rfl
  have decoded : Name.request ⟨f, r, true, [base]⟩ code (ledger 6) =
      some ⟨.binding child r, owner f, path, [base]⟩ := by
    change flowOf code.base.params code.base.source f.point = some w at flow
    change (((ledger 6).atLaunch code.base.params code.base.source f).now w.reads f.act r).target.place =
      some q.toTargetPlace at target
    have got := both.2
    change capture ((ledger 6).atLaunch code.base.params code.base.source f) f.act q.toTargetPlace =
      some path at got
    simp only [Name.request, Name.path, Name.view, flow, Option.bind_eq_bind, Option.bind_some,
      ↓reduceIte, target, got, Option.map_some, Name.atPath, holder]
    all_goals rfl
  have there : Checked subject env (machine 6) (ledger 6) (needsOf code watch (machine 6) (ledger 6)) := by
    refine inMember.step (runs (i := 5) (by decide +kernel)) watch ?_
    intro nm eqn
    change nm = (⟨f, r, true, [base]⟩ : Kernel.ReferenceSelection.Name) at eqn
    subst nm
    constructor
    · refine ⟨_, decoded, .kept (req 5 child) (owner f) (prior (i := 5) (act := child) (by decide +kernel))
        (by decide +kernel) (by decide +kernel) ?_⟩
      change owner (focus 5) a = owner f a
      rw [array]
      decide +kernel
    · intro p hp
      change p ∈ [base] at hp
      rw [List.mem_singleton.mp hp]
      exact .kept (word 5) (by decide +kernel)
  obtain ⟨history, available⟩ := there.facts
  have launch : LaunchingAt subject env (machine 6) f :=
    ⟨history.reached, by unfold Race; decide +kernel, siteOf found⟩
  have use := required_of_request seen decoded flow target
  obtain ⟨h, ps, selected⟩ := available.select (q := q) use
  have stored : (machine 6).store.root? (.binding child r) = some (.ref slot) := by decide +kernel
  rw [← holder] at stored
  have hEq := Option.some.inj (selected.binding.symm.trans (launchLookup (f := f) stored))
  subst h
  have renamed : names f (.binding parent a) = .binding child a := by
    have sw : names f (.binding child a) = .binding parent a := by
      rw [← act, ← array]
      simp [names, swapOwner, owner]
    rw [← sw]
    exact swapOwner_twice _ _ _
  have slots := selected.targets
  simp [Held.renamed, Held.targets, Place.renamed, slot, base, Place.binding, Place.below] at slots
  refine ⟨f, qs, q, (Held.ref slot).renamed (names f), history, launch, site, act, array, holder, ⟨k, member, taken⟩, valid,
    mem, listed, both.1, ?_⟩
  rw [← slots] at selected
  unfold parent at renamed
  rw [renamed] at selected
  exact selected

#print axioms nested

end NestedSelection
