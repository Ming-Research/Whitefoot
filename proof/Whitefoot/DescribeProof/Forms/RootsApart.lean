module

public import Whitefoot.DescribeProof.Forms.PlainRows
public import Whitefoot.StateProof.ExitView

/-!
# No root has a slot's name (part L8, #2025)

A state's root is a binding of the function, the referent of one, the slot of a
value a part move holds, or a root an edge's acts make for themselves
(`RootTypes.Kinds`). None has the name of the temporary an assignment keeps a
displaced value in, nor that of the slot of a call's result (`slots_apart`), nor
that of the copy kept of a parameter's reference (`declared_entries_apart`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.RootTypes

theorem binder_ne_displaced (x : String) (q : SPos) : binderName x q ≠ displacedName := by
  intro e
  have mem : '@' ∈ (binderName x q).toList := by
    rw [binder_chars]
    exact List.mem_append_right _ List.mem_cons_self
  rw [e] at mem
  exact absurd mem (by decide +kernel)

theorem root_apart_at {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String}
    (known : Slot r ∨ Kinds f r) {key : String} (slot : key = "result" ∨ key = "ret0") :
    r ≠ displacedName ∧ ∀ pos, r ≠ hiddenName key pos := by
  have word : ∀ {x : String} {q pos : SPos}, x ≠ "#" ++ key → binderName x q ≠ hiddenName key pos :=
    fun ne e => ne (binder_name e)
  rcases known with ⟨n, q, rfl⟩ | bind | ⟨y, _, rfl⟩ | ⟨w, hw, q, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨binder_ne_displaced _ _, fun pos => word fun e => ?_⟩
    have e := congrArg String.toList e
    rw [held_chars] at e
    have second : ("#" ++ key).toList[1]? = some 'r' := by
      rcases slot with rfl | rfl <;> decide +kernel
    have clash := (congrArg (fun l => l[1]?) e).trans second
    simp at clash
  · rcases binding_root reads hf bind with param | ⟨x, q, rfl, kind⟩
    · refine ⟨fun e => param_char reads hf param (c := '$') (by decide) ?_, fun pos => param_binder reads hf param _ _⟩
      rw [e]
      decide +kernel
    · refine ⟨binder_ne_displaced _ _, fun pos => word fun e => ?_⟩
      subst e
      rcases slot with rfl | rfl <;> rcases kind with free | capture
      all_goals first | exact free.1 (by decide +kernel) | exact absurd capture (by decide +kernel)
  · refine ⟨fun e => ?_, fun pos e => binder_no_referent _ _ _ e.symm⟩
    have mem : '^' ∈ (referentName y).toList := by
      rw [referentName, String.toList_append]
      exact List.mem_append_right _ (by decide +kernel)
    rw [e] at mem
    exact absurd mem (by decide +kernel)
  · refine ⟨binder_ne_displaced _ _, fun pos => word fun e => ?_⟩
    subst e
    rcases slot with rfl | rfl <;> exact absurd hw (by decide +kernel)
  · refine ⟨fun e => ?_, constant_no_hidden k key⟩
    have head := constant_head k
    rw [e] at head
    exact absurd head (by decide +kernel)

theorem root_apart {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String}
    (known : Slot r ∨ Kinds f r) : r ≠ displacedName ∧ ∀ pos, r ≠ hiddenName "result" pos :=
  root_apart_at reads hf known (.inl rfl)

theorem typed_root_kind {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {fn : SourceFn} {pos : SPos} {phase : Nat} {st : State σ}
    (wf : StateProof.Extend.WF st) (typed : Typed (Want prm sp src fn pos phase) st) :
    ∀ r ∈ st.roots, Slot r.1 ∨ Kinds fn r.1 := by
  intro r mem
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r.2) mem)
  obtain ⟨ty, there⟩ := StateProof.Writes.version_typed wf found
  have want := typed r.1 ty (rootTyOf_some found there)
  by_cases slot : Slot r.1
  · exact .inl slot
  · exact .inr (want.kind slot)

/-- Root typing excludes the reserved slots also in the middle of a
statement, in particular at a call's continuation. -/
theorem typed_slots_apart {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {fn : SourceFn} {pos : SPos} {phase : Nat} {st : State σ}
    (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (wf : StateProof.Extend.WF st) (typed : Typed (Want prm sp src fn pos phase) st) : SlotsApart st := by
  intro r mem
  exact root_apart reads hf (typed_root_kind wf typed r mem)

theorem slots_apart {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop} (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) : SlotsApart st0 := by
  obtain ⟨wf, typed⟩ := (coded R src accepts reads laws h.mem).rows f.point h.named st0 h.state h.caller
  exact typed_slots_apart reads h.mem wf typed

theorem declared_entry_apart {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String}
    (known : Slot r ∨ Kinds f r) {y : String} (param : y ∈ f.params) : r ≠ entryName y := by
  have parts : (entryName y).toList = "$in".toList ++ y.toList := by
    show ("$in" ++ y).toList = _
    exact String.toList_append
  have off : ∀ {c : Char}, isLowerCont c.toNat = false → c ∉ "$in".toList → c ∈ r.toList → r ≠ entryName y := by
    intro c no first mem e
    rw [e, parts] at mem
    exact (List.mem_append.1 mem).elim first (param_char reads hf param no)
  have keyed : ∀ x q, r = binderName x q → r ≠ entryName y := fun x q e =>
    off (c := '@') (by decide) (by decide +kernel) (by
      rw [e, binder_chars]
      exact List.mem_append_right _ List.mem_cons_self)
  rcases known with ⟨n, q, eq⟩ | bind | ⟨z, _, eq⟩ | ⟨w, _, q, eq⟩ | ⟨k, eq⟩
  · exact keyed _ _ eq
  · rcases binding_root reads hf bind with own | ⟨x, q, eq, _⟩
    · intro e
      refine param_char reads hf own (c := '$') (by decide) ?_
      rw [e, parts]
      exact List.mem_append_left _ (by decide +kernel)
    · exact keyed _ _ eq
  · refine off (c := '^') (by decide) (by decide +kernel) ?_
    rw [eq, referentName, String.toList_append]
    exact List.mem_append_right _ (by decide +kernel)
  · exact keyed _ _ eq

  · intro e
    have head := constant_head k
    rw [← eq, e, parts] at head
    cases head

/-- No root of a point's state is a parameter's entry copy. -/
theorem declared_entries_apart {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {fn : SourceFn} (hf : fn ∈ (R.source src).fns) {p : SourcePt}
    (named : p.fn = fn.name) (caller : p.caller = none) {st : State (R.setting src)}
    (state : R.stateAt src (SPt.of p) = some st) {r : String × String} (mem : r ∈ st.roots) {y : String}
    (param : y ∈ fn.params) : r.1 ≠ entryName y := by
  obtain ⟨wf, typed⟩ := (coded R src accepts reads laws hf).rows p named st state caller
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r.2) mem)
  obtain ⟨ty, there⟩ := StateProof.Writes.version_typed wf found
  have want := typed r.1 ty (rootTyOf_some found there)
  refine declared_entry_apart reads hf ?_ param
  by_cases slot : Slot r.1
  · exact .inl slot
  · exact .inr (want.kind slot)

end FormsProof

end Kernel
