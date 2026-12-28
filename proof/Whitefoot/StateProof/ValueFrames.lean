import Whitefoot.OwnTypes
import Whitefoot.StateProof.Basics

/-!
# A clause over values, read in two stores (#2011)

A type invariant is a clause over one value and the constants. A frame whose
roots each hold a value selects no referent: a referent selection follows a
reference, and no value holds one [EXEC-1]. So what such a clause says does not
depend on the store it is read in, nor on the history, only on the constants
(`holds_values`). `holds_stable` says this of a clause that writes no referent
selection; here one that is written reads nothing in either frame.
-/

namespace Kernel
namespace StateProof
namespace ValueFrames

open RelSubst

variable {τ : RelSetting} {f g : RelFrame τ}

/-- A read so far that is at no root holding a reference. -/
def Plain (a : Option (ReadSoFar τ)) : Prop :=
  ∀ r h ty e, a = some (.held r h, ty, e) → ∃ w, h = .owned w

theorem plain_none : Plain (none : Option (ReadSoFar τ)) := by
  intro _ _ _ _ eq
  cases eq

theorem part_unheld {c : Cursor} {i : Nat} {pre : Path} {r : Root} {h : Held} : c.part i pre ≠ some (.held r h) := by
  intro eq
  cases c with
  | held r' hd => cases hd <;> simp [Cursor.part] at eq
  | value v => simp [Cursor.part] at eq
  | place s p => simp [Cursor.part] at eq
  | through s hd => simp [Cursor.part] at eq

theorem plain_part (parents : τ.Ty → Path) (sel : τ.Ty → Option Owned → Option (Nat × τ.Ty))
    (a : Option (ReadSoFar τ)) : Plain (a.bind (partStep parents sel)) := by
  intro r h ty e eq
  obtain ⟨⟨c, u, k⟩, -, eq⟩ := Option.bind_eq_some_iff.mp eq
  unfold partStep at eq
  obtain ⟨p, -, eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨c', part, eq⟩ := Option.map_eq_some_iff.mp eq
  cases eq
  exact (part_unheld part).elim

theorem plain_index (z : Int) (a : Option (ReadSoFar τ)) : Plain (a.bind (stepIndex τ z)) := by
  intro r h ty e eq
  obtain ⟨⟨c, u, k⟩, -, eq⟩ := Option.bind_eq_some_iff.mp eq
  by_cases through : ∃ s hd, c = .through s hd
  · obtain ⟨s, hd, rfl⟩ := through
    simp only [stepIndex] at eq
    split at eq
    · split at eq
      · cases eq
      · cases eq
    · cases eq
  · rw [rel_stepIndex_value u k (fun s hd h' => through ⟨s, hd, h'⟩)] at eq
    obtain ⟨i, part⟩ := rel_indexValue_part eq
    exact (part_unheld part).elim

/-- A referent selection from such a read reads nothing. -/
theorem deref_none (F : RelFrame τ) (b : Bool) {a : Option (ReadSoFar τ)} (plain : Plain a) :
    a.bind (stepDeref τ F b) = none := by
  cases a with
  | none => rfl
  | some r =>
    obtain ⟨c, ty, e⟩ := r
    show stepDeref τ F b (c, ty, e) = none
    cases c with
    | held r h =>
      obtain ⟨w, rfl⟩ := plain r h ty e rfl
      exact own_deref F b (.inr ⟨r, rfl⟩) ty e
    | value v => exact own_deref F b (.inl rfl) ty e
    | place s p => simp [stepDeref]
    | through s hd => simp [stepDeref]

theorem plain_flag {a : Option (ReadSoFar τ)} (b : Bool) (plain : Plain a) : Plain (a.map (relFlag b)) := by
  intro r h ty e eq
  obtain ⟨⟨c, u, k⟩, eq', eq⟩ := Option.map_eq_some_iff.mp eq
  simp only [relFlag] at eq
  cases eq
  exact plain r h ty k eq'

/-- Reads so far of two frames that hold values at their roots. -/
def Alike (a b : Option (ReadSoFar τ)) : Prop := StableRead a b ∧ Plain a ∧ Plain b

def alikeSim (f g : RelFrame τ) : ReadSim f g True where
  W := Alike
  D := Alike
  S := Alike
  weak := fun h => h
  strong := fun h => h
  empty := ⟨.same _, plain_none, plain_none⟩
  flag := by
    intro _ a b h
    exact ⟨h.1.flag, plain_flag true h.2.1, plain_flag true h.2.2⟩
  flagged := by
    intro _ a b h
    exact ⟨h.1.flag, plain_flag true h.2.1, plain_flag true h.2.2⟩
  field := by
    intro fl a b h
    rw [stepField_eq]
    exact ⟨h.1.part _ _, plain_part _ _ a, plain_part _ _ b⟩
  payload := by
    intro v fl a b h
    rw [stepPayload_eq]
    exact ⟨h.1.part _ _, plain_part _ _ a, plain_part _ _ b⟩
  index := by
    intro z a b h
    exact ⟨h.1.index z, plain_index z a, plain_index z b⟩
  deref := by
    intro x _ a b h
    rw [deref_none f x h.2.1, deref_none g x h.2.2]
    exact ⟨.same _, plain_none, plain_none⟩
  value := by
    intro a b h
    exact h.1.value
  measure := by
    intro m a b h
    exact h.1.measure m
  variant := by
    intro neg v a b h
    exact h.1.variant neg v
  whole := by
    intro _ a b h
    obtain ⟨h, -, -⟩ := h
    cases h with
    | same => rfl
    | placed s t p ty e hp =>
      simp only [Option.bind_some, curVal, Cursor.value?, get?_of_same_root p hp]

/-- A frame whose roots each hold a value. -/
def Values (f : RelFrame τ) : Prop := ∀ en ∈ f.roots, ∃ w, en.held = .owned w

theorem plain_name (values : Values f) (b : Bool) (x : String) : Plain (readAt τ f b (.name x)) := by
  intro r h ty e eq
  simp only [readAt] at eq
  split at eq
  · cases eq
  · split at eq
    · rename_i en found
      have mem : en ∈ f.roots := List.mem_of_find?_eq_some found
      obtain ⟨w, held⟩ := values en mem
      cases eq
      exact ⟨w, held⟩
    · have shape := (rel_constRead_shape eq).1
      cases shape

theorem name_alike (h : StableFrame f g) (left : Values f) (right : Values g) (x : String) :
    NameSim (alikeSim f g) Term.name x where
  ty := congrFun h.types x
  val := h.valueName x
  read := ⟨h.readName x false, plain_name left false x, plain_name right false x⟩
  operand := rfl
  ent := fun _ => ⟨⟨h.readName x true, plain_name left true x, plain_name right true x⟩, by
    rw [Frames.evalVal_entry_name, Frames.evalVal_entry_name]
    exact (h.readName x true).value, rfl⟩

theorem mapR_name : ∀ r : Rel, mapR Term.name r = r
  | .truth1 _ a => by simp only [mapR, mapR_name a]
  | .truth2 _ a b => by simp only [mapR, mapR_name a, mapR_name b]
  | .cmp .. | .defined .. | .paired .. | .isV .. | .unchanged _ | .bare _ => by simp only [mapR, mapT_name]

theorem rel (h : StableFrame f g) (left : Values f) (right : Values g) (r : Rel) :
    evalRel τ f r = evalRel τ g r := by
  have eq := simRel_of (alikeSim f g) (φ := Term.name) r (.inr trivial) fun y _ => name_alike h left right y
  rwa [mapR_name] at eq

theorem term (h : StableFrame f g) (left : Values f) (right : Values g) (t : Term) :
    evalVal τ f t = evalVal τ g t ∧ (readAt τ f false t).isSome = (readAt τ g false t).isSome := by
  have eq := sim_of (alikeSim f g) (φ := Term.name) t (.inr trivial) fun y _ => name_alike h left right y
  rw [mapT_name] at eq
  exact ⟨eq.1, eq.2.1.1.present⟩

theorem definedIn (h : StableFrame f g) (left : Values f) (right : Values g) (t : Term) :
    t.definedIn τ f = t.definedIn τ g := by
  unfold Term.definedIn
  rw [(term h left right t).1, (term h left right t).2]

theorem conclusion (h : StableFrame f g) (left : Values f) (right : Values g) (gs : List Rel) (r : Rel) :
    concludes τ f gs r ↔ concludes τ g gs r := by
  unfold concludes
  simp only [definedIn h left right, rel h left right]

theorem range (c : RangeClause) : ∀ (bs : List Binder) {f g : RelFrame τ}, StableFrame f g → Values f → Values g →
    (holdsFrom τ c f bs ↔ holdsFrom τ c g bs)
  | [], f, g, h, left, right => by
    simp only [holdsFrom, conclusion h left right]
  | b :: bs, f, g, h, left, right => by
    have ih := fun z => range c bs (h.bind b.var z) left right
    simp only [holdsFrom, evalInt, (term h left right b.lo).1, (term h left right b.hi).1, ih]

/-- What a clause says in a frame whose roots each hold a value it says in
every frame with those roots and those constants. -/
theorem holds_values (h : StableFrame f g) (left : Values f) (s : Stated) : Holds τ f s ↔ Holds τ g s := by
  have right : Values g := by
    intro en mem
    rw [← h.roots] at mem
    exact left en mem
  cases s with
  | rel r => exact Iff.of_eq (congrArg (· = some true) (rel h left right r))
  | range c => exact range c c.binders h left right

end ValueFrames

/-- The invariants a value's type carries hold of it in every store with the
constants, after every history. -/
theorem invariantsMet_store {σ : StateSetting} {history history' : σ.History} {s t : Store} {root : Root}
    {w : Owned} {ty : σ.Ty} (constants : ConstantsKept σ.toRelSetting s t)
    (met : InvariantsMet σ history s root w ty) : InvariantsMet σ history' t root w ty := by
  intro k carried
  refine (ValueFrames.holds_values
    (f := { entry := s, now := s, history, roots := [{ name := (σ.carriedClause k).1, root, held := .owned w, ty }] })
    (g := { entry := t, now := t, history := history',
            roots := [{ name := (σ.carriedClause k).1, root, held := .owned w, ty }] })
    ⟨rfl, rfl, constants, constants⟩ ?_ _).mp (met k carried)
  intro en mem
  exact ⟨w, by rw [List.mem_singleton.mp mem]⟩

end StateProof
end Kernel
