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

def empty : Needs := ⟨fun _ => False, fun _ => False⟩
def need (act : ActId) (atHome : String → ActId) : Needs :=
  ⟨fun d => d = ⟨.binding act r, atHome, path, [base]⟩, fun p => p = base⟩

def turn (i : Nat) : StepSource := .strand (if i < 4 then [] else [0])

def machine : Nat → M
  | 0 => Machine.start subject
  | i + 1 => (stepAt subject env (machine i) (turn i)).getD (machine i)

def ledger : Nat → Ledger
  | 0 => {}
  | i + 1 => (ledger i).step code.base.params source (machine i) (turn i) (machine (i+1))

structure Reached (i : Nat) (needs : Needs) : Prop where
  history : Followed subject env (machine i) (ledger i)
  reach : Reaches subject env (Machine.start subject) (machine i)
  storage : Available (machine i).store needs

theorem Reached.advance {i : Nat} {before after : Needs} (old : Reached i before)
    (ok : (stepAt subject env (machine i) (turn i)).isSome = true)
    (edge : Edge (machine i).store (machine (i+1)).store before after) : Reached (i+1) after := by
  have step : stepAt subject env (machine i) (turn i) = some (machine (i+1)) := by
    rw [machine]
    cases eq : stepAt subject env (machine i) (turn i) with
    | none => rw [eq] at ok; cases ok
    | some => rfl
  exact ⟨.step old.history step, old.reach.tail step, old.storage.step edge⟩

theorem formedAt : Reached 2 (need parent home) := by
  have start : Reached 0 empty :=
    ⟨.start, .refl _, Initial.available ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩⟩
  have array : Reached 1 empty := start.advance (by decide +kernel)
    ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
  apply array.advance (by decide +kernel)
  constructor
  · rintro _ rfl
    refine Change.form _ home a _ (.ref slot) _ ?_ (by decide +kernel)
    exact .cons (.index base [] arrayCell directSubscript 1 2 0 2 rfl (by decide +kernel)
      (by decide) rfl) (.nil _)
  · rintro _ rfl
    exact .supplied 2 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem carry {i : Nat} {u v : ActId} {names : String → ActId} (old : Reached i (need u home))
    (ok : (stepAt subject env (machine i) (turn i)).isSome = true)
    (read : (machine (i+1)).store.root? (.binding v r) = (machine i).store.root? (.binding u r))
    (kept : descriptor (machine (i+1)).store base = descriptor (machine i).store base)
    (same : home a = names a) : Reached (i+1) (need v names) := by
  apply old.advance ok
  constructor
  · rintro _ rfl
    exact .transfer ⟨.binding u r, home, path, [base]⟩ _ names rfl read same
  · rintro _ rfl
    exact .kept rfl kept

theorem inMember : Reached 5 (need child home) := by
  have prepared : Reached 3 (need parent home) :=
    carry formedAt (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  have launched : Reached 4 (need child home) :=
    carry prepared (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  exact carry launched (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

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
        [(Place.binding child a).below (Layout.slotPath 0)] := by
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
  have there : Reached 6 (need child (owner f)) :=
    carry inMember (by decide +kernel) (by decide +kernel) (by decide +kernel) array.symm
  have launch : LaunchingAt subject env (machine 6) f :=
    ⟨there.reach, by unfold Race; decide +kernel, siteOf found⟩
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
    simp only [Name.request, Name.view, flow, Option.bind_eq_bind, Option.bind_some,
      ↓reduceIte, target, got, holder]
    all_goals rfl
  have available : Available (machine 6).store (needsOf code watch (machine 6) (ledger 6)) := by
    constructor
    · rintro d ⟨name, eq, req⟩
      change name = (⟨f, r, true, [base]⟩ : Kernel.ReferenceSelection.Name) at eq
      subst name
      rw [decoded] at req
      cases req
      exact there.storage.binding _ rfl
    · rintro p ⟨name, eq, memBase⟩
      change name = (⟨f, r, true, [base]⟩ : Kernel.ReferenceSelection.Name) at eq
      subst name
      exact there.storage.words p (List.mem_singleton.mp memBase)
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
  refine ⟨f, qs, q, (Held.ref slot).renamed (names f), there.history, launch, site, act, array, holder, ⟨k, member, taken⟩, valid,
    mem, listed, both.1, ?_⟩
  rw [← slots] at selected
  unfold parent at renamed
  rw [renamed] at selected
  exact selected

#print axioms nested

end NestedSelection
