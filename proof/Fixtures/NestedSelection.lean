import Fixtures.MemberProbe
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.ReferencePrefixes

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
  guard (st.pending.isEmpty && st.mode == .run)
  let f ← st.frames.head?
  match execRow st.reach (Code.rowAt subject f.point f.act) m.store [] with
  | .ok _ _ (.overlap ..) => some f
  | _ => none

theorem siteOf {m : M} {f : Frame SourcePt} (found : nestedFrame m = some f) :
    ∃ st members cells next, AtSite subject m st f members cells next := by
  unfold nestedFrame at found
  obtain ⟨st, lookup, rest⟩ := Option.bind_eq_some_iff.mp found
  have id : st.id = [0] := by
    unfold Machine.strand? at lookup
    exact beq_iff_eq.mp (List.find?_some lookup)
  cases pending : st.pending with
  | cons => simp [pending] at rest
  | nil =>
    cases mode : st.mode <;> simp [pending, mode] at rest
    cases frames : st.frames with
    | nil => simp [frames] at rest
    | cons g gs =>
      simp [frames] at rest
      split at rest <;> simp_all only [Option.some.injEq, reduceCtorEq]
      subst g
      exact ⟨st, _, _, _, by rw [id]; exact lookup, pending, mode, ⟨gs, frames⟩, _, _, by assumption⟩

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

#guard ((nestedFrame (machine 6)).any observed)
#guard (machine 6).store.root? (.binding child r) == some (.ref (base.below (Layout.slotPath 0)))

end NestedSelection
