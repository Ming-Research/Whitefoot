module

public import Whitefoot.CallArguments
public import Whitefoot.DescribeProof.DeclaredCalls
public import Whitefoot.ReadProgram.CallBoundaries

/-!
# The parameters a call passes its arguments to (FN-1, GRAM-8, EFF-5)

The state chapter reads a callee's declaration and chapter 9 its boundary. A name selects
both from one function of the program or from one application of the prelude's, so they have
the same parameters in the same order, each a reference in both or in neither. A call writes
its arguments in that order.
-/

@[expose] public section


namespace Kernel.ReadProgram.Declarations

variable {J : ChapterInput}

/-! ## One callee, two readings -/

/-- The parameters a declaration gives a caller's state are those of the boundary: the same
names in the same order, and a reference in the one where it is one in the other. -/
structure ParamsMatch (J : ChapterInput) (ps : List (String × J.chapterSetting.Ty)) (qs : List (BoundaryParam Ty)) :
    Prop where
  names : ps.map (·.1) = qs.map (·.name)
  modes : ∀ (k : Nat) x ty q, ps[k]? = some (x, ty) → qs[k]? = some q →
    (J.chapterSetting.referent ty).isSome = (q.mode != .owned)

private theorem passed_mode {t : MT} {q : BoundaryParam Ty} (h : Passed t q) :
    (J.chapterSetting.referent t).isSome = (q.mode != .owned) := by
  cases h <;> rfl

theorem declaredParams {b : Built} {o : Outer} {c : Callable} {d : DeclaredFn J.chapterSetting}
    (decl : declaredOf b o J.chapterSetting some c = some d) : d.ctx.params = c.params := by
  unfold declaredOf at decl
  erw [allParams J] at decl
  obtain ⟨_, params, decl⟩ := Option.bind_eq_some_iff.mp decl
  cases params
  obtain ⟨_, _, decl⟩ := Option.bind_eq_some_iff.mp decl
  cases decl
  rfl

/-- A function of the program. -/
theorem callableParams {b : Built} {o : Outer} {c : Callable} {d : DeclaredFn J.chapterSetting}
    {bd : Boundary Ty RelClause} (decl : declaredOf b o J.chapterSetting some c = some d)
    (boundary : b.boundary? c = some bd) : ParamsMatch J d.ctx.params bd.params := by
  rw [declaredParams decl]
  refine ⟨(boundaryNames boundary).symm, fun k x ty q hx hq => ?_⟩
  obtain ⟨t, there, passed⟩ := ((boundaryParams boundary).2 k).1 q hq
  cases Option.some.inj (hx.symm.trans there)
  exact passed_mode passed

/-- An application of a prelude function. -/
theorem suppliedParams {a : Prelude.Application} {s : Prelude.Specialization} {d : DeclaredFn J.chapterSetting}
    (decl : suppliedOf J.chapterSetting some a s = some d) : ParamsMatch J d.ctx.params s.fn.boundary.params := by
  unfold suppliedOf Prelude.Specialization.declared at decl
  obtain ⟨ps, params, decl⟩ := Option.bind_eq_some_iff.mp decl
  split at decl
  · obtain ⟨_, _, decl⟩ := Option.bind_eq_some_iff.mp decl
    cases decl
    change ParamsMatch J ps s.fn.boundary.params
    have each := read_at _ _ params
    have named : ∀ k : Nat, (ps.map (·.1))[k]? = (s.fn.boundary.params.map (·.name))[k]? := by
      intro k
      rw [List.getElem?_map, List.getElem?_map]
      cases hq : s.fn.boundary.params[k]? with
      | some q =>
        obtain ⟨y, hy, made⟩ := (each k).2 q hq
        cases made
        rw [hy]
        rfl
      | none =>
        cases hy : ps[k]? with
        | none => rfl
        | some y =>
          obtain ⟨q, there, _⟩ := (each k).1 y hy
          rw [hq] at there
          cases there
    refine ⟨List.ext_getElem? named, fun k x ty q hx hq => ?_⟩
    obtain ⟨y, hy, made⟩ := (each k).2 q hq
    cases Option.some.inj (hx.symm.trans hy)
    obtain ⟨n, mode, t⟩ := q
    cases mode <;> cases t <;> cases made <;> rfl
  · cases decl

/-- The declaration and the boundary one name selects have the same parameters. -/
theorem calleeParams {g : Given} {p : SourceProgram} {prm : RowParams} {bodies : String → Option (BodyView Ty)}
    {x : String} {d : DeclaredFn J.chapterSetting} {bd : Boundary Ty RelClause}
    (declared : (stateParams (builtOf g p) (outerOf (builtOf g p)) prm J).declared x = some d)
    (selected : boundaryOf (functionsOf (builtOf g p) (outerOf (builtOf g p)) bodies) x = some bd) :
    ParamsMatch J d.ctx.params bd.params := by
  change (match (builtOf g p).callable? x with
    | some c => declaredOf (builtOf g p) (outerOf (builtOf g p)) J.chapterSetting some c
    | none => ((outerOf (builtOf g p)).app? x).bind fun (a, s) => suppliedOf J.chapterSetting some a s) =
      some d at declared
  unfold boundaryOf Prog.fn? at selected
  obtain ⟨fn, found, rfl⟩ := Option.map_eq_some_iff.mp selected
  have name : fn.name = x := by simpa using List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  rcases List.mem_append.mp mem with own | supplied
  · obtain ⟨c, hc, made⟩ := List.mem_filterMap.mp own
    have called := (listed_name c fn made).symm.trans name
    have at_ : (builtOf g p).callable? x = some c := called ▸ callable_at hc
    rw [at_] at declared
    have boundary : (builtOf g p).boundary? c = some fn.boundary := by
      split at made
      · obtain ⟨_, got, rfl⟩ := Option.map_eq_some_iff.mp made
        exact got
      · obtain ⟨_, got, rfl⟩ := Option.map_eq_some_iff.mp made
        exact got
    exact callableParams declared boundary
  · obtain ⟨⟨a, s⟩, ha, rfl⟩ := List.mem_map.mp supplied
    obtain ⟨ids, applied⟩ := applications (builtOf g p)
    obtain ⟨id, j, n, prel, named⟩ := applied (a, s) ha
    have here : a.id = x := id.symm.trans name
    have outside : (builtOf g p).callable? x = none := by
      cases at_ : (builtOf g p).callable? x with
      | none => rfl
      | some c =>
        obtain ⟨hc, called⟩ := callable_mem at_
        obtain ⟨own, _, m, file, d, _, dec, _⟩ := callableOf hc
        have inst : c.inst = j :=
          name_injective (own.symm.trans (called.trans (here.symm.trans named)))
        rw [inst, prel] at dec
        have none_ : declarationOf (builtOf g p).parts.raw (.prel n) = none := rfl
        rw [none_] at dec
        cases dec
    have app : (outerOf (builtOf g p)).app? x = some (a, s) := by
      unfold Outer.app?
      rw [← here]
      exact find_named (fun a : Prelude.Application × Prelude.Specialization => a.1.id) _ ids (a, s) ha
    rw [outside, app] at declared
    exact suppliedParams declared

private theorem find_lookup {α : Type} {x : String} {t : α} : ∀ {ps : List (String × α)},
    ps.find? (fun y => y.1 == x) = some (x, t) → ps.lookup x = some t
  | [], h => by cases h
  | (y, u) :: ps, h => by
    cases same : y == x with
    | true =>
      obtain rfl := eq_of_beq same
      simp only [List.find?_cons, same, Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h
      simp [List.lookup]
    | false =>
      simp only [List.find?_cons, same] at h
      have other : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm (beq_eq_false_iff_ne.mp same))
      simp only [List.lookup, other]
      exact find_lookup h

/-- The modes `CallPlaces.argumentsRead` takes. Distinct names are TYPE-6's. -/
theorem ParamsMatch.byName {ps : List (String × J.chapterSetting.Ty)} {qs : List (BoundaryParam Ty)}
    (h : ParamsMatch J ps qs) (distinct : (qs.map (·.name)).Nodup) :
    ∀ q ∈ qs, ∀ ty, ps.lookup q.name = some ty →
      (J.chapterSetting.referent ty).isSome = (q.mode != .owned) := by
  intro q hq ty found
  obtain ⟨k, at_⟩ := List.getElem?_of_mem hq
  have named := congrArg (fun l : List String => l[k]?) h.names
  simp only [List.getElem?_map, at_, Option.map_some] at named
  obtain ⟨⟨x, t⟩, there, same⟩ := Option.map_eq_some_iff.mp named
  obtain rfl : x = q.name := same
  have keys : (ps.map (·.1)).Nodup := h.names ▸ distinct
  have got : ps.lookup q.name = some t :=
    find_lookup (find_named (·.1) ps keys (q.name, t) (List.mem_of_getElem? there))
  cases Option.some.inj (got.symm.trans found)
  exact h.modes k _ _ q there at_

/-! ## The order a call writes its arguments in -/

/-- A call of a function writes each parameter's name in declared order [GRAM-8], so each
argument stands for the parameter at its ordinal. -/
theorem writtenOrder : ∀ {args : List (Option String × Tree)} {ps : List String}, args.map (·.1) = ps.map some →
    let named := (args.zip ps).map fun ((n, a), p) => (n.getD p, a)
    named.map (·.1) = ps ∧ named.map (·.2) = args.map (·.2)
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (n, a) :: args, p :: ps, h => by
    obtain ⟨here, rest⟩ := List.cons.inj h
    obtain ⟨names, atoms⟩ := writtenOrder rest
    obtain rfl : n = some p := here
    simp only [List.zip_cons_cons, List.map_cons, Option.getD_some]
    exact ⟨congrArg _ names, congrArg _ atoms⟩

/-! ## The arguments chapter 9 has at each ordinal -/

/-- The paths of the reference argument at an ordinal. -/
def referencePaths (args : List CallArg) (i : Nat) : List CodePath :=
  match args[i]? with
  | some (.ref ps) => ps
  | _ => []

private theorem argument_shape {tc : TypeCells Ty} {concrete : Bool} {places : Modules.PlaceW → Option ActualPlaces}
    {value : Modules.AtomW → Option String} {formal : BoundaryParam Ty} {a : Modules.AtomW} {arg : CallArg}
    {sets : List CodePath} (h : argumentAt tc concrete places value formal a = some (arg, sets)) :
    if formal.mode = .owned then ∃ move src offsets w, value a = some w ∧ arg = .byValue move src offsets w
    else ∃ ps, arg = .ref ps := by
  by_cases mode : formal.mode = .owned
  · rw [ite_eq_left mode]
    have own : (formal.mode != .owned) = false := by rw [mode]; rfl
    simp only [argumentAt, own, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    cases a with
    | lit =>
      cases h
      exact ⟨_, _, _, w, hw, rfl⟩
    | borrow => cases h
    | read | move =>
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨_, _, _, w, hw, rfl⟩
  · rw [ite_eq_right mode]
    have ref : (formal.mode != .owned) = true := bne_iff_ne.mpr mode
    simp only [argumentAt, ref, ↓reduceIte] at h
    cases a with
    | lit | move => cases h
    | read | borrow =>
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨_, rfl⟩

/-- A call chapter 9 reads has one argument for each parameter. The state's value `v` of an
argument is the one chapter 9 has there as soon as both name a by-value operand alike: a
reference argument is known by its ordinal alone. -/
theorem argumentsAt {tc : TypeCells Ty} {concrete : Bool} {target : String} {b : Boundary Ty RelClause}
    {c : Modules.CallW} {places : Modules.PlaceW → Option ActualPlaces} {value : Modules.AtomW → Option String}
    {site : CallSite} (made : callAt tc concrete target b c places value = some site) :
    c.args.length = b.params.length ∧ site.args.length = b.params.length ∧
      ∀ (canon name : String → String) (i : Nat) (v : String),
        (∀ p x a w, b.params[i]? = some p → p.mode = .owned → c.args[i]? = some (x, a) → value a = some w →
          canon v = name w) →
        CallPlaces.ArgumentAt b site.args canon name (fun i _ => referencePaths site.args i) i v := by
  unfold callAt at made
  obtain ⟨_, count, made⟩ := Option.bind_eq_some_iff.mp made
  have count : c.args.length = b.params.length := by
    apply Decidable.byContradiction
    intro other
    rw [show (c.args.length == b.params.length) = false from beq_eq_false_iff_ne.mpr other] at count
    cases count
  obtain ⟨inputs, read, made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  have each := read_at _ _ read
  have pair : ∀ i : Nat, ∀ p, b.params[i]? = some p → ∃ x a arg sets, c.args[i]? = some (x, a) ∧
      argumentAt tc concrete places value p a = some (arg, sets) ∧ inputs[i]? = some (arg, sets) := by
    intro i p hp
    have short : i < c.args.length := count ▸ (List.getElem?_eq_some_iff.mp hp).1
    obtain ⟨⟨arg, sets⟩, there, got⟩ := (each i).2 (p, c.args[i])
      (List.getElem?_zip_eq_some.mpr ⟨hp, List.getElem?_eq_getElem short⟩)
    exact ⟨_, _, arg, sets, List.getElem?_eq_getElem short, got, there⟩
  have len : inputs.length = b.params.length := by
    have zipped : (b.params.zip c.args).length = b.params.length := by
      rw [List.length_zip, count, Nat.min_self]
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro more
      obtain ⟨_, there, _⟩ := (each _).1 _ (List.getElem?_eq_getElem more)
      rw [List.getElem?_eq_none (Nat.le_of_eq zipped)] at there
      cases there
    · apply Nat.le_of_not_lt
      intro more
      obtain ⟨_, _, _, _, _, _, there⟩ := pair _ _ (List.getElem?_eq_getElem more)
      rw [List.getElem?_eq_none (Nat.le_refl _)] at there
      cases there
  refine ⟨count, by rw [List.length_map]; exact len, fun canon name i v same p hp => ?_⟩
  obtain ⟨x, a, arg, sets, ha, got, there⟩ := pair i p hp
  have shape := argument_shape got
  have here : (inputs.map (·.1))[i]? = some arg := by rw [List.getElem?_map, there]; rfl
  by_cases mode : p.mode = .owned
  · rw [ite_eq_left mode] at shape ⊢
    obtain ⟨move, src, offsets, w, hw, rfl⟩ := shape
    exact ⟨move, src, offsets, w, here, same p x a w hp mode ha hw⟩
  · rw [ite_eq_right mode] at shape ⊢
    obtain ⟨ps, rfl⟩ := shape
    have paths : referencePaths (inputs.map (·.1)) i = ps := by
      unfold referencePaths
      rw [here]
    change (inputs.map (·.1))[i]? = some (.ref (referencePaths (inputs.map (·.1)) i))
    rw [paths]
    exact here

end Kernel.ReadProgram.Declarations
