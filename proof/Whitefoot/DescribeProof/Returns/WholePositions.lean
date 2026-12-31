module

public import Whitefoot.DescribeProof.Returns.WholeInputs

/-! # Reference ordinals for a successful whole-operand call -/

@[expose] public section


namespace Kernel.DescribeProof.Returns.WholeInputs

variable {σ : StateSetting} {v : SValuation} {memo : List (String × Option Held)}
  {tyOf : String → Option σ.Ty} {s : Store} {params : List (RootEntry σ.toRelSetting)}
  {call : TableCall} {k : Nat} {t : TableTarget}

def refs (args : List TableOperand) : List (List TableTarget) :=
  args.filterMap fun
    | .ref ts => some ts
    | .value _ => none

private theorem position_at {args : List TableOperand} {ts : List TableTarget}
    {os : List (σ.Ty × Owned)} (inputs : WholeInputs σ v memo tyOf s args params)
    (read : params.mapM (storeOperand σ s) = some os)
    (atRef : (refs args)[k]? = some ts) (mem : t ∈ ts)
    (selected : t.target.selected v memo = true) :
    ∃ p q, t.place v memo = some (p, q) ∧ (windowPlaces params)[k]? = some p := by
  induction inputs generalizing k os with
  | nil => cases k <;> cases atRef
  | value held _ _ _ ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, tail, _⟩ := Option.bind_eq_some_iff.mp more
    simp only [windowPlaces, List.filterMap_cons, held]
    exact ih tail atRef
  | @ref args params p ks q old targets target e held only place _ _ _ _ ih =>
    change (targets :: refs args)[k]? = some ts at atRef
    cases k with
    | zero =>
      have eq : targets = ts := Option.some.inj atRef
      subst ts
      have chosen : t ∈ targets.filter (fun u => u.target.selected v memo) :=
        List.mem_filter.mpr ⟨mem, selected⟩
      rw [only, List.mem_singleton] at chosen
      subst t
      exact ⟨p, q, place, by simp [windowPlaces, held]⟩
    | succ j =>
      rw [List.mapM_cons] at read
      obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_, tail, _⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨r, path, atPlace, atWindow⟩ := ih (k := j) tail atRef
      exact ⟨r, path, atPlace, by simpa [windowPlaces, held] using atWindow⟩
  | range held _ _ _ _ =>
    rw [List.mapM_cons] at read
    obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp read
    simp [storeOperand, held] at first

/-- Successful operand lookup excludes a range anywhere in the
argument list, so skipping values preserves the window ordinal. -/
theorem position {ws : List Owned} {r : Owned}
    (inputs : WholeInputs σ v memo tyOf s call.operands params)
    (store : storeGives σ call.op s params = some (ws, r))
    (member : (k, t) ∈ call.windows) (selected : t.target.selected v memo = true) :
    ∃ p q, t.place v memo = some (p, q) ∧ (windowPlaces params)[k]? = some p := by
  unfold storeGives at store
  obtain ⟨_, read, _⟩ := Option.bind_eq_some_iff.mp store
  unfold TableCall.windows at member
  obtain ⟨⟨ts, j⟩, atRef, target⟩ := List.mem_flatMap.mp member
  obtain ⟨_, mem, eq⟩ := List.mem_map.mp target
  cases eq
  exact position_at inputs read (List.mk_mem_zipIdx_iff_getElem?.mp atRef) mem selected

theorem sufficient (inputs : WholeInputs σ v memo tyOf s call.operands params)
    (member : (k, t) ∈ call.windows)
    (bounds : t.target.selected v memo = true →
      t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn memo))
        (contentIn memo t.src.ref) (tyOf t.src.ref) (tyOf t.before) (contentValue memo t.before) = true)
    (complete : σ.changesLess call.callee = true → completeWindows σ call.op s params = true) :
    call.lacks σ v memo tyOf k t = false := by
  apply inputs.not_lacking bounds
  intro selected less
  obtain ⟨⟨ws, r⟩, store, size⟩ := (Option.any_eq_true _ _).mp (complete less)
  obtain ⟨p, q, place, atWindow⟩ := inputs.position store member selected
  exact ⟨p, q, ws, r, place, store, eq_of_beq size, (List.getElem?_eq_some_iff.mp atWindow).1⟩

end Kernel.DescribeProof.Returns.WholeInputs
