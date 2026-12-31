module

public import Whitefoot.QueryPath

/-! # Roots of storage paths at an ownership node -/

@[expose] public section


namespace Kernel.ArrivalValues

open ClauseRoots ReadMapProof

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}
  {T : Type} {b : Body T} {j : Nat} {act : ActId} {val v : Valuation} {tc : TypeCells T}

inductive Target : Held → Sel → Prop
  | ref (p ks) : Target (.ref p ks) (.one p)
  | range (base es ks) : Target (.range base es ks) (.elems base es)

theorem referencePath (cover : CoversUnder σ st a u) {x r : String} {ty rt : σ.Ty}
    {p : Place} {h : Held} {sel : Sel} (cell : ReferenceCell st a x r ty rt p h) (target : Target h sel) :
    PathRead st a (.deref (.name x)) rt sel := by
  have ref : RefName st a x := ⟨r, ty, rt, p, h, cell⟩
  refine ⟨⟨trivial, ⟨?_, Or.inr (Or.inr ref)⟩⟩, ?_⟩
  · intro y hy
    cases hy
    exact ⟨by simp, ref⟩
  have lookup := cell.toCell.lookup cover
  have valid : σ.refValid (a.frameOf st).history p.root = true := cell.valid
  have free : (a.frameOf st).bound = [] := rfl
  cases target with
  | ref q ks =>
    refine ⟨.place _ _, ?_, .place q⟩
    simp [readAt, free, lookup, stepDeref, cell.ref, valid, derefStep]; rfl
  | range base es ks =>
    refine ⟨.through _ _, ?_, .run base es ks⟩
    simp [readAt, free, lookup, stepDeref, cell.ref, valid, derefStep]; rfl

/-- The written binding, a dereference in the written path, or the
resolved target of the reference parameter at its entry version. -/
inductive Origin (b : Body T) (st : State σ) (r x : String) (ty : σ.Ty) (rest : List (StepR T)) :
    RPlace T → σ.Ty → Prop
  | own : (∀ tail, rest ≠ .deref :: tail) → Origin b st r x ty rest ⟨.binding r, rest⟩ ty
  | deref {rt} : b.isRef r = true → σ.referent ty = some rt →
      Origin b st r x ty rest ⟨.binding r, .deref :: rest⟩ rt
  | parameter {rt} : st.rootVer r = some (entryVerName r) → σ.referent ty = some rt →
      Origin b st r x ty rest ⟨.refParam r, rest⟩ rt

/-- A typed occurrence in the reader. All fields are independent of
the machine and of the answer the derivation gives. -/
structure Base (tc : TypeCells T) (b : Body T) (j : Nat) (st : State σ) (p : RPlace T) (last : σ.Ty) where
  r : String
  x : String
  ty : σ.Ty
  rt : σ.Ty
  rest : List (StepR T)
  name : st.sourceNameOf r = some x
  type : st.rootTyOf r = some ty
  origin : Origin b st r x ty rest p rt
  trail : Trail tc b j st rt rest last

/-- Row evidence for an operand, indexed by its physical binding. The
saved entry binding is needed only for a resolved parameter. -/
inductive Load (s : Store) (act : ActId) (r : String) : SRoot → List (StepR T) → Held → Sel → Prop
  | own (w) : Load s act r (.binding r) [] (.owned w) (.one (Place.binding act r))
  | ref {h sel} : Target h sel → Load s act r (.binding r) [.deref] h sel
  | param {h sel} : Target h sel → s.root? (.binding act (entryName r)) = some h →
      Load s act r (.refParam r) [] h sel

variable {path : RPlace T} {last : σ.Ty}

/-- The physical observations made along this path. -/
structure Visit (base : Base tc b j st path last) (a : ArrivalAt σ) (act : ActId)
    (val : Valuation) (dest : Sel) : Prop where
  read : ∃ h sel, a.store.get? (Place.binding act base.r) = some h ∧
    Load a.store act base.r path.root (path.steps.take (path.steps.length - base.rest.length)) h sel ∧
    (∀ rt, σ.referent base.ty = some rt →
      (∀ ver, st.rootVer base.r = some ver → st.placesKnown ver = true) ∧
      σ.refValid a.history (.binding act base.r) = true ∧ h.counted ∧ ReferentThere σ a.store rt h) ∧
    Slots σ tc a.store val base.rt sel base.rest dest

theorem Base.read {base : Base tc b j st path last} (cover : CoversUnder σ st a u)
    (formation : Formation b j st a act val) (keys : KeyVals val v) {dest : Sel}
    (visit : Visit base a act val dest) {t : Term} {ot : σ.Ty} (tr : placeTerm b j st path = some (t, ot)) :
    ot = last ∧ PathRead st a t last dest ∧ concretize tc v a.store act path = some dest := by
  rcases base with ⟨r, x, ty, rt, rest, name, type, origin, trail⟩
  obtain ⟨h, sel, get, load, valid, slots⟩ := visit.read
  have hn := sourceName name
  have cell : Cell st a x r ty (Place.binding act r) h := by
    obtain ⟨ver, hv, ht⟩ := Option.bind_eq_some_iff.mp type
    exact ⟨hn, ⟨ver, hv, ht⟩, formation.bindings _ _ hn, get⟩
  have refRead : ∀ rt, σ.referent ty = some rt → Target h sel →
      PathRead st a (.deref (.name x)) rt sel := by
    intro rt ref target
    obtain ⟨known, live, count, typed⟩ := valid rt ref
    exact referencePath cover ⟨cell, ref, known, live, count, typed⟩ target
  change Slots σ tc a.store val rt sel rest dest at slots
  change Load a.store act r path.root (path.steps.take (path.steps.length - rest.length)) h sel at load
  cases origin with
  | own plain =>
    simp only [Nat.sub_self, List.take_zero] at load
    cases load with
    | own w =>
      have start : PathRead st a (.name x) ty (.one (Place.binding act r)) := by
        refine ⟨⟨trivial, Or.inr (Or.inl ⟨_, _, _, _, cell⟩)⟩, _, ?_, .held cell.held⟩
        have free : (a.frameOf st).bound = [] := rfl
        simp [readAt, free, cell.lookup cover]
      have steps : stepsTerm b j st (.name x, ty) rest = some (t, ot) := by
        have unroll : ∀ xs : List (StepR T), (∀ tail, xs ≠ .deref :: tail) →
            placeTerm b j st ⟨.binding r, xs⟩ = stepsTerm b j st (.name x, ty) xs := by
          intro xs no
          cases xs with
          | nil => simp [placeTerm, rootTerm, name, type]
          | cons first tail =>
            cases first <;> first | exact (no tail rfl).elim | simp [placeTerm, rootTerm, name, type]
        rwa [← unroll rest plain]
      exact trail.read cover formation keys slots start steps
  | deref isRef ref =>
    simp [List.take] at load
    cases load with
    | ref target =>
      have steps := trail.read cover formation keys slots (refRead _ ref target)
        (out := t) (ot := ot) (by simpa [placeTerm, rootTerm, name, type, isRef, ref] using tr)
      refine ⟨steps.1, steps.2.1, ?_⟩
      have root : selStep tc v a.store (.one (Place.binding act r)) .deref = some sel := by
        change a.store.get? (Place.binding act r) = some _ at get
        cases target <;> simp only [selStep, get] <;> rfl
      change follow tc v a.store (selStep tc v a.store (.one (Place.binding act r)) .deref) rest = some dest
      rw [root]
      exact steps.2.2
  | parameter entry ref =>
    simp only [Nat.sub_self, List.take_zero] at load
    cases load with
    | param target saved =>
      have steps := trail.read cover formation keys slots (refRead _ ref target)
        (out := t) (ot := ot) (by simpa [placeTerm, rootTerm, name, type, entry, ref] using tr)
      refine ⟨steps.1, steps.2.1, ?_⟩
      have root : rootSel a.store act (.refParam r) = some sel := by
        cases target <;> simp [rootSel, saved]
      simpa only [concretize, root, follow] using steps.2.2

end Kernel.ArrivalValues
