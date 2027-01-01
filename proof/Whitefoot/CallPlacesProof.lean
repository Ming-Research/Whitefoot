module

public import Whitefoot.CallPlaces

/-! # From corresponding actuals to the write listing used by chapter 8 -/

@[expose] public section


namespace Kernel.CallPlaces

/-- The steps known for a target match an actual path up to a captured
descendant, or up to the end of the known prefix for a partial target. -/
inductive Aligned : List RStep → List RStep → Bool → Prop where
  | exactEnd : Aligned [] [] true
  | partialEnd {xs} : Aligned xs [] false
  | captured {i x xs ys whole} : Aligned (.below i x :: xs) ys whole
  | step {x y xs ys whole} : x.alike y = true → Aligned xs ys whole → Aligned (x :: xs) (y :: ys) whole
  | page {i j xs ys whole} : Aligned xs ys whole → Aligned (.page i :: xs) (.field "pages" :: .index j :: ys) whole

private theorem isAt (p : CodePath) {xs ys : List RStep} {whole : Bool} (h : Aligned xs ys whole) :
    ({ p with steps := xs } : CodePath).isAt ys whole = true := by
  change RStep.along whole xs ys = true
  induction h with
  | exactEnd => rfl
  | @partialEnd xs => cases xs with
    | nil => rfl
    | cons x xs => cases x <;> rfl
  | captured => rfl
  | @step x y xs ys w alike _ ih =>
    cases x <;> cases y <;> simp [RStep.alike] at alike <;> simp [RStep.along, RStep.isBelow, RStep.alike, ih, *]
  | page _ ih => simpa [RStep.along, RStep.isBelow] using ih

variable {σ : StateSetting} {T K : Type} {info : CallInfo σ} {st : State σ}
  {b : Boundary T K} {args : List CallArg} {name : String → String}
  {paths : Nat → String → List CodePath}

private theorem suffixes (b : Boundary T K) (args : List CallArg) (body : Bool)
    (f : String → String) (xs : List RStep) :
    Aligned ((xs.map (substStep b args)).map RStep.duringCall)
      ((xs.map (atCall body f)).map RStep.duringCall) true := by
  induction xs with
  | nil => exact .exactEnd
  | cons x xs ih =>
    apply Aligned.step _ ih
    cases x <;> cases body <;> simp [substStep, atCall, RStep.duringCall, RStep.alike]
    all_goals rename_i w; cases w <;> rfl

private theorem extend {xs ys us vs : List RStep} {whole : Bool} (h : Aligned xs ys whole)
    (suffix : Aligned us vs true) :
    Aligned (xs ++ us) (if whole then ys ++ vs else ys) whole := by
  induction h with
  | exactEnd => exact suffix
  | partialEnd => exact .partialEnd
  | captured => exact .captured
  | @step x y xs ys w alike _ ih =>
    cases w <;> exact .step alike ih
  | @page i j xs ys w _ ih =>
    cases w <;> exact .page ih

/-- #2170 supplies the paths of each actual reference, before any effects
are appended. -/
def TargetsRead (st : State σ) (args : List CallArg) (paths : Nat → String → List CodePath)
    (info : CallInfo σ) (b : Boundary T K) : Prop :=
  ∀ x i ref, b.params.findIdx? (·.name == x) = some i → info.refs.lookup x = some ref →
    args[i]? = some (.ref (paths i (st.canon ref))) →
    ∀ t ∈ st.targetsOf st.nodes.length (st.canon ref), ∀ d, st.formal? t.root = some d →
    ∀ k ∈ st.targetSteps t [], ∃ p ∈ paths i (st.canon ref), p.root = .refParam d.parameter ∧
      Aligned (p.steps.map RStep.duringCall) (k.1.map RStep.duringCall) k.2

theorem writesListed (a : ArgumentsRead info st.canon b args name paths)
    (regions : b.regionsRead σ info.callee = true)
    (formed : Formed b (σ.rowWrites info.callee)) (targets : TargetsRead st args paths info b)
    (contributed : List CodePath)
    (includes : ∀ e ∈ b.substRow args, e.access.write = true → e.access.path ∈ contributed) :
    info.writesListed st contributed = true := by
  apply List.all_eq_true.mpr
  rintro ⟨u, q⟩ hu
  obtain ⟨⟨x, r⟩, hd, actualEq⟩ := List.mem_filterMap.mp hu
  obtain ⟨hx, hr⟩ := formed _ hd
  obtain ⟨i, ref, hi, root, arg⟩ := a.refs x hx
  obtain ⟨steps, mem, written⟩ := regionsWritten_left (Bool.and_eq_true_iff.mp regions).2 hd
  obtain ⟨row, actualRow, code⟩ := actual_code root (supplied a hr) written
  rw [actualRow] at actualEq
  cases actualEq
  obtain ⟨e, he, pair⟩ := List.mem_map.mp mem
  obtain ⟨er, es⟩ := Prod.mk.inj pair
  obtain ⟨inRow, cat⟩ := List.mem_filter.mp he
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  cases h : st.formal? t.root with
  | none => rfl
  | some d =>
    apply (Option.any_eq_true _ _).mpr
    refine ⟨_, code, List.all_eq_true.mpr ?_⟩
    rintro ⟨known, whole⟩ hk
    obtain ⟨p, hp, atRoot, aligned⟩ := targets x i ref hi root arg t ht d h _ hk
    let path := { p with steps := p.steps ++ steps.map (substStep b args) }
    have present : path ∈ contributed := by
      refine includes { arg := i, declared := some steps, access := { write := true, path } } ?_ rfl
      apply List.mem_flatMap.mpr
      refine ⟨e, inRow, ?_⟩
      rw [er, hi]
      simp only [arg, es, cat]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    apply List.any_eq_true.mpr
    refine ⟨path, present, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr atRoot, ?_⟩⟩
    apply isAt
    dsimp only [path]
    rw [List.map_append]
    have ok := extend aligned (suffixes b args (!(σ.rowOp info.callee).isSome) (name ∘ substName b args) steps)
    cases whole <;> simpa only [List.map_append, ↓reduceIte, Bool.false_eq_true] using ok

end Kernel.CallPlaces
