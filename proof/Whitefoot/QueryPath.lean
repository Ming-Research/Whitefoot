module

public import Whitefoot.QueryComparison
public import Whitefoot.OwnProofs.CallFill

/-! # Storage paths of ownership comparisons -/

@[expose] public section


namespace Kernel.ArrivalValues

open RelSubst ClauseRoots

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}
  {T : Type} {b : Body T} {j : Nat} {act : ActId} {val v : Valuation} {tc : TypeCells T}

/-- The two ways of looking at storage. A by-value read descends in
the owned value. A read through a reference stays in the store. -/
inductive Located (s : Store) : Cursor → Sel → Prop
  | value {w p} : s.get? p = some (.owned w) → Located s (.value w) (.one p)
  | held {w p} : s.get? p = some (.owned w) → Located s (.held p.root (.owned w)) (.one p)
  | place (p) : Located s (.place s p) (.one p)
  | run (base es ks) : Located s (.through s (.range base es ks)) (.elems base es)

variable {s : Store} {c : Cursor} {p : Place} {w : Owned}

theorem Located.valueAt (loc : Located s c (.one p)) (get : s.get? p = some (.owned w)) :
    c.value? = some w := by
  cases loc with
  | value h | held h => cases Option.some.inj (h.symm.trans get); rfl
  | place => simp [Cursor.value?, get]

theorem Located.partAt (loc : Located s c (.one p)) {path : Path} {k : Nat}
    (get : s.get? (p.below (path ++ [k])) = some (.owned w)) :
    ∃ c', c.part k path = some c' ∧ Located s c' (.one (p.below (path ++ [k]))) := by
  cases loc with
  | value h | held h =>
    have atPart := (CallFill.below h (path ++ [k])).symm.trans get
    obtain ⟨w', hw, eq⟩ := Option.map_eq_some_iff.mp atPart
    cases eq
    exact ⟨.value _, by simp [Cursor.part, hw], .value get⟩
  | place =>
    refine ⟨.place _ _, ?_, .place _⟩
    simp [Cursor.part, Place.below] at get ⊢
    simp [get]

/-- Static slot correspondence on typed storage, independent of the
particular subscript. A range indexes its element list directly. -/
def SlotCell (σ : StateSetting) (tc : TypeCells T) (ty : σ.Ty) (t : T) : Prop :=
  σ.slotsPath ty ≠ [] →
  σ.slotsPath ty = [Layout.slots] ∧
  ∀ s : Store, ∀ p w n h cap, s.get? p = some (.owned w) → σ.typed w ty = true →
    descriptor s p = some (n, h, cap) → ∀ i, i < n →
      σ.slot ty w i = some ((tc.subscript t).slot h cap i)

/-- A typed path from the base binding to the storage whose measure is
asked for. A measure itself cannot be the base of another subscript. -/
inductive Trail (tc : TypeCells T) (b : Body T) (j : Nat) (st : State σ) :
    σ.Ty → List (StepR T) → σ.Ty → Prop
  | stop (ty) : Trail tc b j st ty [] ty
  | index {ty et t i rest last} : OffsetAt b j st i → σ.element ty = some et →
      SlotCell σ tc ty t → Trail tc b j st et rest last →
      Trail tc b j st ty (.index t i :: rest) last

/-- Physical slot reads of an event, using the recorded offsets. These
are facts about the machine's slot map, with no symbolic terms. -/
inductive Slots (σ : StateSetting) (tc : TypeCells T) (s : Store) (val : Valuation) :
    σ.Ty → Sel → List (StepR T) → Sel → Prop
  | stop (ty sel) : Slots σ tc s val ty sel [] sel
  | storage {ty et p w n h cap i t rest last child} :
      σ.slotsPath ty ≠ [] → s.get? p = some (.owned w) → σ.typed w ty = true → descriptor s p = some (n, h, cap) →
      val i < n → σ.element ty = some et →
      s.get? (p.below (Layout.slotPath ((tc.subscript t).slot h cap (val i)))) = some (.owned child) →
      Slots σ tc s val et (.one (p.below (Layout.slotPath ((tc.subscript t).slot h cap (val i))))) rest last →
      Slots σ tc s val ty (.one p) (.index t i :: rest) last
  | range {ty et base es i t rest last p w} :
      es[val i]? = some p → s.get? p = some (.owned w) → σ.element ty = some et →
      Slots σ tc s val et (.one p) rest last →
      Slots σ tc s val ty (.elems base es) (.index t i :: rest) last

def follow (tc : TypeCells T) (val : Valuation) (s : Store) (sel : Option Sel) (steps : List (StepR T)) :=
  steps.foldl (fun acc step => acc.bind fun x => selStep tc val s x step) sel

structure PathRead (st : State σ) (a : ArrivalAt σ) (t : Term) (ty : σ.Ty) (sel : Sel) : Prop where
  operand : Operand st a t
  cursor : ∃ c, readAt σ.toRelSetting (a.frameOf st) false t = some (c, ty, false) ∧ Located a.store c sel

theorem indexRead {t off : Term} {ty et : σ.Ty} {sel next : Sel} {n : Nat}
    (base : PathRead st a t ty sel) (idx : Operand st a off)
    (value : evalInt σ.toRelSetting (a.frameOf st) off = some (n : Int))
    (step : ∀ c, Located a.store c sel →
      ∃ d, stepIndex σ.toRelSetting n (c, ty, false) = some (d, et, false) ∧ Located a.store d next) :
    PathRead st a (.index t off) et next := by
  obtain ⟨c, read, loc⟩ := base.cursor
  obtain ⟨d, moved, there⟩ := step c loc
  refine ⟨⟨⟨base.operand.now, idx.now⟩, ⟨base.operand.rooted, idx.rooted⟩⟩, d, ?_, there⟩
  unfold evalInt at value
  simp only [readAt, value, read]
  exact moved

/-- The terms used for the indices along this particular path must denote
the captured offsets, also when a reader supplies literal terms. -/
def PathOffsets (b : Body T) (j : Nat) (st : State σ) (a : ArrivalAt σ)
    (val v : Valuation) (term : Sym → Option Term) (steps : List (StepR T)) : Prop :=
  ∀ tag i, StepR.index tag i ∈ steps → OffsetAt b j st i → ∀ off, term i = some off →
    v i = val i ∧ Operand st a off ∧ evalInt σ.toRelSetting (a.frameOf st) off = some (v i : Int)

theorem pathOffsets (cover : CoversUnder σ st a u) (formation : Formation b j st a act val)
    (keys : KeyVals val v) (steps : List (StepR T)) :
    PathOffsets b j st a val v (symTerm b j st) steps := by
  intro tag i _ site off hi
  have plain : i.keyed = false := by cases i <;> first | rfl | cases hi
  exact ⟨keys i plain, offsetTerm cover formation site hi keys⟩

theorem Trail.read {term : Sym → Option Term} {ty last : σ.Ty} {steps : List (StepR T)}
    (trail : Trail tc b j st ty steps last) {sel dest : Sel} (slots : Slots σ tc a.store val ty sel steps dest)
    {t out : Term} {ot : σ.Ty} (base : PathRead st a t ty sel)
    (indices : PathOffsets b j st a val v term steps)
    (tr : stepsTerm σ term (t, ty) steps = some (out, ot)) :
    ot = last ∧ PathRead st a out last dest ∧ follow tc v a.store (some sel) steps = some dest := by
  induction trail generalizing sel t with
  | stop =>
    cases slots
    cases tr
    exact ⟨rfl, base, rfl⟩
  | @index ty et tag i rest last site elem cell _ ih =>
    cases hi : term i with
    | none => simp [stepsTerm, hi] at tr
    | some off =>
      obtain ⟨same, idx, value⟩ := indices tag i (List.mem_cons_self ..) site off hi
      have later : PathOffsets b j st a val v term rest :=
        fun t k mem => indices t k (List.mem_cons_of_mem _ mem)
      rw [same] at value
      simp only [stepsTerm, hi, elem] at tr
      cases slots with
      | @storage _ et' p w n h cap _ _ _ _ child storage get typed desc bound el got tail =>
        cases Option.some.inj (elem.symm.trans el)
        have layout := cell storage
        have next := indexRead (et := et) (next := .one (p.below (Layout.slotPath
          ((tc.subscript tag).slot h cap (val i))))) base idx value (by
            intro c loc
            have slot := layout.2 _ _ _ _ _ _ get typed desc _ bound
            obtain ⟨d, part, there⟩ := loc.partAt (path := [Layout.slots])
              (k := (tc.subscript tag).slot h cap (val i)) got
            refine ⟨d, ?_, there⟩
            have cv := loc.valueAt get
            cases loc <;> simp only [stepIndex, elem, cv, slot, layout.1, part, Option.map_some])
        obtain ⟨eq, path, found⟩ := ih tail next later tr
        refine ⟨eq, path, ?_⟩
        simpa [follow, selStep, desc, same, slotPlaces] using found
      | @range _ et' base' es _ _ _ _ p w atIdx got el tail =>
        cases Option.some.inj (elem.symm.trans el)
        have next := indexRead (et := et) (next := .one p) base idx value (by
          intro c loc
          cases loc
          refine ⟨.place _ _, ?_, .place _⟩
          simp [stepIndex, elem, derefStep, atIdx, got])
        obtain ⟨eq, path, found⟩ := ih tail next later tr
        refine ⟨eq, path, ?_⟩
        simpa [follow, selStep, same, atIdx] using found

end Kernel.ArrivalValues
