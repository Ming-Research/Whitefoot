module

public import Whitefoot.MemberSelections
public import Whitefoot.CallProof.Walks

/-! # The binding names of one call occurrence [REF-1, PAR-1]

An ordinary member retains the installed lookup table of this
occurrence. A direct call wrapper runs its operand row in the caller.
Keep this map when looking in a later store, even after other members
have entered or left. The machine's roots and events do not change.
-/

@[expose] public section


namespace Kernel.CallProof

structure FrameNames where
  act : ActId
  home : String → ActId

namespace FrameNames

def ofFrame (g : Frame SourcePt) : FrameNames :=
  ⟨g.act, match g.point.callAct? with
    | some caller => fun _ => caller
    | none => homeIn g.point.inside g.act⟩

variable (N : FrameNames)

def exchange : Root → Root := swapOwner N.act N.home

def store (s : Store) : Store := s.renamed N.exchange

def recalled (before now : Store) : Store := (N.store before).recall (N.store now) N.act

def selection : Sel → Sel := MemberSelections.renamed N.exchange

def targets (tg : Nat × String → Option Sel) (t : Nat × String) : Option Sel :=
  (tg t).map N.selection

/-- The input store has frame names. Return the physical selection. -/
def select {T : Type} [DecidableEq T] (tc : TypeCells T) (v : Valuation) (viewed : Store)
    (tg : Nat × String → Option Sel) (l : Loc T) : Option Sel :=
  (l.select tc v viewed N.act (N.targets tg)).map N.selection

theorem twice (r : Root) : N.exchange (N.exchange r) = r :=
  swapOwner_twice N.act N.home r

theorem inj (a b : Root) (eq : N.exchange a = N.exchange b) : a = b :=
  swapOwner_injective N.act N.home eq

theorem binding (x : String) : N.exchange (.binding N.act x) = .binding (N.home x) x := by
  simp [exchange, swapOwner]

theorem lookup (s : Store) (x : String) :
    (N.store s).root? (.binding N.act x) =
      (s.root? (.binding (N.home x) x)).map (Held.renamed N.exchange) := by
  have eq := s.root?_renamed N.inj (N.exchange (.binding N.act x))
  rw [N.twice, N.binding] at eq
  exact eq

theorem place_twice (p : Place) : (p.renamed N.exchange).renamed N.exchange = p := by
  simp [Place.renamed, N.twice]

theorem held_twice (v : Held) : (v.renamed N.exchange).renamed N.exchange = v := by
  rw [Held.renamed_comp, show N.exchange ∘ N.exchange = id from funext N.twice, Held.renamed_id]

theorem selection_twice (u : Sel) : N.selection (N.selection u) = u := by
  cases u with
  | one p => exact congrArg Sel.one (N.place_twice p)
  | elems b es =>
    change Sel.elems ⟨(b.toPlace.renamed N.exchange).renamed N.exchange, b.keyed⟩
      ((es.map (Place.renamed N.exchange)).map (Place.renamed N.exchange)) = _
    have back : Place.renamed N.exchange ∘ Place.renamed N.exchange = id := funext N.place_twice
    rw [N.place_twice, List.map_map, back, List.map_id]

theorem selection_prefix {u v : Sel} (h : u.IsPrefix v) : (N.selection u).IsPrefix (N.selection v) := by
  cases u <;> cases v
  · exact congrArg (Place.renamed N.exchange) h
  · exact h
  · exact h
  · obtain ⟨rfl, more, keyed⟩ := h
    exact ⟨rfl, more.map _, fun yes => congrArg (List.map (Place.renamed N.exchange)) (keyed yes)⟩

theorem prefix_iff (u v : Sel) : (N.selection u).IsPrefix (N.selection v) ↔ u.IsPrefix v := by
  refine ⟨fun h => ?_, N.selection_prefix⟩
  simpa only [N.selection_twice] using N.selection_prefix h

theorem saved (s : Store) (x : String) :
    rootSel (N.store s) N.act (.refParam x) =
      (rootSel s (N.home (entryName x)) (.refParam x)).map N.selection := by
  simp only [rootSel, N.lookup]
  cases s.root? (.binding (N.home (entryName x)) (entryName x)) with
  | none => rfl
  | some h => cases h <;> rfl

theorem recalled_saved (before now : Store) (x : String) :
    rootSel (N.recalled before now) N.act (.refParam x) =
      (rootSel before (N.home (entryName x)) (.refParam x)).map N.selection := by
  rw [recalled, rootSel_recall, N.saved]

theorem recalled_storage (before now : Store) (r : Root)
    (outside : (N.store before).recalls (N.store now) N.act (N.exchange r) = false) :
    (N.recalled before now).root? (N.exchange r) = (now.root? r).map (Held.renamed N.exchange) := by
  rw [recalled, recall_other outside]
  exact now.root?_renamed N.inj r

theorem ordinary (g : Frame SourcePt) (plain : g.point.callAct? = none) (outside : g.point.inside = none) :
    (ofFrame g).exchange = id := by
  funext r
  cases r with
  | binding a x =>
    by_cases h : a = g.act <;> simp [exchange, ofFrame, plain, outside, homeIn, swapOwner, h]
  | _ => rfl

theorem ordinary_store (g : Frame SourcePt) (plain : g.point.callAct? = none)
    (outside : g.point.inside = none) (s : Store) : (ofFrame g).store s = s := by
  rw [store, ordinary g plain outside, Store.renamed_id]

#print axioms recalled_saved
#print axioms prefix_iff

end FrameNames
end Kernel.CallProof
