module

public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.ReadRecords.GraphsProof

/-! # Projections of the step and callee tables -/

@[expose] public section

namespace Kernel.ReadProgram.Laws

open ReadBodies (BodyTypes)

/-- A measure of a type is no field of it. -/
theorem measure_apart {b : Built} {fn : String} {bt : BodyTypes Ty} (h : b.types fn = some bt)
    (t : Ty) (x : String) (how : MeasureRead) (hm : bt.measure t x = some how) : bt.field t x = none := by
  obtain ⟨i, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m,f,d⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bt', read, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold BodyTypes.ofRecords at read
  obtain ⟨⟨_,_,_⟩, _, h⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at h
  split at h
  · cases h
    change ReadBodies.measureOf b.relationInput t x = some how at hm
    change (b.relationInput.field (.owned t) x).map Prod.fst = none
    unfold ReadBodies.measureOf at hm
    split at hm
    · cases hm
    · rename_i miss
      rw [Option.not_isSome_iff_eq_none.mp miss]
      rfl
  · cases h

private theorem stepApart {b : Built} {fn : String} {bt : BodyTypes Ty} (h : b.types fn = some bt)
    (t : Ty) (s : Tree) (how : MeasureRead)
    (hm : (stepRead b.relationInput.cells bt t s).measure = some how) :
    (stepRead b.relationInput.cells bt t s).step = none := by
  unfold stepRead at hm ⊢
  split at hm <;> try contradiction
  · rename_i _ x eq
    exact measure_apart h t x.text how hm
  · split at hm <;> first | contradiction | split at hm <;> contradiction

private theorem placeApart {b : Built} {fn : String} {bt : BodyTypes Ty} (h : b.types fn = some bt)
    {pos : SPos} {p n : Tree} {r : StepRead}
    (mem : (n, some r) ∈ placeReads b.relationInput.cells bt pos p)
    {how : MeasureRead} (hm : r.measure = some how) : r.step = none := by
  obtain ⟨⟨i,s⟩, _, eq⟩ := List.mem_map.mp mem
  dsimp only at eq
  split at eq
  · split at eq <;> cases eq
    · rfl
    · exact stepApart h _ _ _ hm
  · obtain ⟨t, _, e⟩ := Option.bind_eq_some_iff.mp (Prod.mk.inj eq).2
    unfold typedStep at e
    split at e
    · split at e
      · split at e <;> try contradiction
        split at e
        · split at e <;> cases e <;> contradiction
        · cases e; contradiction
        · contradiction
      · cases e; exact stepApart h _ _ _ hm
    · cases e; exact stepApart h _ _ _ hm

private theorem selectedApart {b : Built} {k : Nat} {r : StepRead}
    (mem : (k,r) ∈ (selectedOf b).steps) {how : MeasureRead}
    (hm : r.measure = some how) : r.step = none := by
  unfold selectedOf at mem
  dsimp only at mem
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp mem
  split at eq <;> try contradiction
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp eq
  cases he
  obtain ⟨f, _, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨pos, _, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨s, _, ha⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨a, ha, eq⟩ := List.mem_map.mp ha
    cases eq
    obtain ⟨p, _, ha⟩ := List.mem_flatMap.mp ha
    split at ha
    · exact placeApart (by assumption) ha hm
    · obtain ⟨_, _, he⟩ := List.mem_map.mp ha
      cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp ha
    cases he

theorem PlacesRead.measures (b : Built) (o : Outer) (s : Tree) (how : MeasureRead)
    (h : (rowInputs b o (selectedOf b)).measure b.source s = some how) :
    (rowInputs b o (selectedOf b)).step b.source s = none := by
  let answer := (startOf s).bind ((selectedOf b).steps.lookup ·)
  change answer.bind StepRead.measure = some how at h
  change answer.bind StepRead.step = none
  obtain ⟨r, hr, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [hr]
  obtain ⟨k, _, hk⟩ := Option.bind_eq_some_iff.mp hr
  exact selectedApart (b := b) (ReadRecords.mem_of_lookup hk) hm

private theorem noObject (hosts : List String) (src : Source) (path : List String) (op : ObjectOp) :
    calleeAt hosts src path ≠ .object op := by
  intro h
  unfold calleeAt at h
  repeat' first | contradiction | split at h

theorem TypesRead.objects (b : Built) (o : Outer) (sel : Selected) (I : ChapterInput)
    (f : SourceFn) (_ : f ∈ b.source.fns) (x : SPos × Tree) (_ : x ∈ typedExprs f)
    (op : ObjectOp) (a : Tree) (ty : MT)
    (h : objectOf (rowInputs b o sel) b.source x.2 = some (op, [a]))
    (_ : (stateParams b o (rowInputs b o sel) I).exprTy f x.1 x.2 = some ty) :
    (∀ id, I.chapterSetting.typed (.handle id) ty = true) ∧
    HandleState (stateParams b o (rowInputs b o sel) I) op ty
      (operandTy (stateParams b o (rowInputs b o sel) I) f x.1 a) := by
  unfold objectOf at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i target
  unfold resolveCall at target
  split at target <;> try contradiction
  exact False.elim (noObject ((b.callables.filter (fun c : Callable => !c.bodied)).map Callable.name) b.source _ _ target)

end Kernel.ReadProgram.Laws
