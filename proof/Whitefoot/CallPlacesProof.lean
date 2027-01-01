module

public import Whitefoot.CallPlaces
public import Whitefoot.StateCallLengths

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
    cases x <;> cases y <;> simp [RStep.alike] at alike <;> simp [RStep.along, RStep.isBelow, RStep.alike, *]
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

private theorem steps_known {f : String → Option String} : ∀ {p q : SPath},
    p.mapM (fun s => match s with
      | .index n => (f n).map SStep.index
      | s => some s) = some q → ∀ n ∈ p.subscripts, (f n).isSome = true
  | [], _, _, n, mem => by cases mem
  | a :: p, q, h, n, mem => by
    rw [List.mapM_cons] at h
    obtain ⟨b, here, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, tail, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hs, eq⟩ := List.mem_filterMap.mp mem
    rcases List.mem_cons.mp hs with rfl | hs
    · cases s <;> simp only [reduceCtorEq, Option.some.injEq] at eq
      subst eq
      obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp here
      exact congrArg Option.isSome hv
    · exact steps_known tail n (List.mem_filterMap.mpr ⟨s, hs, eq⟩)

/-- A write the call makes is of an entry whose every position the call was given. An entry
that names a position by another name gives no write. -/
theorem positions_given {canon : String → String} {d q : String × RowRegion}
    (h : info.actualWrite canon d = some q) : ∀ n ∈ d.2.positions, ∃ v, info.values.lookup n = some v := by
  obtain ⟨x, a, sel, b⟩ := d
  unfold CallInfo.actualWrite at h
  obtain ⟨ref, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨left, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨right, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨chosen, hs, _⟩ := Option.bind_eq_some_iff.mp h
  have known : ∀ n, ((info.values.lookup n).map canon).isSome = true → ∃ v, info.values.lookup n = some v := by
    intro n some_
    rw [Option.isSome_map] at some_
    exact Option.isSome_iff_exists.mp some_
  intro n mem
  apply known
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact steps_known (f := fun n => (info.values.lookup n).map canon) hl n mem
    · cases sel with
      | interval lo hi =>
        obtain ⟨l, el, hs⟩ := Option.bind_eq_some_iff.mp hs
        obtain ⟨u, eu, _⟩ := Option.bind_eq_some_iff.mp hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact Option.isSome_iff_exists.mpr ⟨l, el⟩
        · exact Option.isSome_iff_exists.mpr ⟨u, eu⟩
      | page i | segment i =>
        obtain ⟨v, ev, _⟩ := Option.map_eq_some_iff.mp hs
        cases List.mem_singleton.mp mem
        exact Option.isSome_iff_exists.mpr ⟨v, ev⟩
      | _ => cases mem
  · exact steps_known (f := fun n => (info.values.lookup n).map canon) hr n mem

/-- Each region written is below a reference parameter where chapter 9 accepts the row. -/
theorem written_below_reference [TypeSys T] {fn : String} (regions : b.regionsRead σ fn = true)
    (form : eff1Check b.params b.row = none) : ∀ d ∈ σ.rowWrites fn, d.1 ∈ b.refParams := by
  rintro ⟨x, r⟩ hd
  obtain ⟨p, hp, _⟩ := regionsWritten_left (Bool.and_eq_true_iff.mp regions).2 hd
  obtain ⟨e, he, pair⟩ := List.mem_map.mp hp
  obtain ⟨rfl, _⟩ := Prod.mk.inj pair
  exact (eff1Check_entry form (List.mem_filter.mp he).1).1

theorem writesListed (a : ArgumentsRead info st.canon b args name paths)
    (regions : b.regionsRead σ info.callee = true)
    (rooted : ∀ d ∈ σ.rowWrites info.callee, d.1 ∈ b.refParams)
    (given : ∀ x v, info.values.lookup x = some v → x ∈ b.valueParams) (targets : TargetsRead st args paths info b)
    (contributed : List CodePath)
    (includes : ∀ e ∈ b.substRow args, e.access.write = true → e.access.path ∈ contributed) :
    info.writesListed st contributed = true := by
  apply List.all_eq_true.mpr
  rintro ⟨u, q⟩ hu
  obtain ⟨⟨x, r⟩, hd, actualEq⟩ := List.mem_filterMap.mp hu
  have hr : ∀ n ∈ r.positions, n ∈ b.valueParams := fun n hn =>
    have ⟨v, hv⟩ := positions_given actualEq n hn
    given n v hv
  obtain ⟨i, ref, hi, root, arg⟩ := a.refs x (rooted _ hd)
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

/-- Chapter 9 lists the writes of a call at the node `j` of the body `fn`, where the node is that
call and its arguments and the places they lead to are those of the state. -/
theorem contributed [TypeSys T] {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap} {fn j n : Nat}
    {f : Fn T K} {body : BodyView T} {o : OverlapAt T} {site : CallSite}
    (view : viewAt prog states vm fn j = some (f, body, n, o))
    (call : (∃ k, body.node n = .call site k) ∨ ∃ facts, body.node n = .tail site facts)
    (callee : boundaryOf prog site.callee = some b) (form : eff1Check b.params b.row = none)
    (regions : b.regionsRead σ info.callee = true) (a : ArgumentsRead info st.canon b site.args name paths)
    (given : ∀ x v, info.values.lookup x = some v → x ∈ b.valueParams)
    (targets : TargetsRead st site.args paths info b) :
    info.writesListed st (contributedPaths prog states vm fn j) = true := by
  refine writesListed a regions (written_below_reference regions form) given targets _ fun e he write => ?_
  unfold contributedPaths
  rw [view]
  refine List.mem_map.mpr ⟨e.access, List.mem_filter.mpr ⟨List.mem_append_right _ ?_, write⟩, rfl⟩
  have mem : e.access ∈ (callAccesses b site.args).map (·.access) :=
    List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩
  rcases call with ⟨k, node⟩ | ⟨facts, node⟩
  · rw [node]
    dsimp only
    rw [callee]
    exact mem
  · rw [node]
    dsimp only
    rw [callee]
    exact mem

end Kernel.CallPlaces
