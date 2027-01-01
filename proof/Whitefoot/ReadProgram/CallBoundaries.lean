module

public import Whitefoot.DescribeStatements.Premises
public import Whitefoot.ReadProgram.ReaderLinks
public import Whitefoot.ReadProgram.RegionProof

/-!
# The boundaries a program is read with (FN-1, FN-2, EFF-1, REL-3)

`functionsOf` lists a source function, a host function and an instance of a
prelude function under one name each, so a name selects one boundary. The
boundary and the signature of a function come from one `Callable`. They have
its parameters at the same ordinals, and each reference its referent's type.

A host call selects its callable by the declaration, and every later reading
finds one by the instance's name. The two are the same callable.
-/

@[expose] public section


namespace Kernel.ReadProgram.Declarations

open Modules (Inst)

/-! ## Lists with distinct names -/

private theorem find_named {α : Type} (key : α → String) : ∀ (xs : List α), (xs.map key).Nodup →
    ∀ x ∈ xs, xs.find? (fun y => key y == key x) = some x
  | [], _, _, mem => by cases mem
  | y :: ys, nd, x, mem => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · have ne : key y ≠ key x := fun e => nd.1 (List.mem_map.mpr ⟨x, tail, e.symm⟩)
      have other : (key y == key x) = false := beq_eq_false_iff_ne.mpr ne
      simp only [List.find?_cons, other]
      exact find_named key ys nd.2 x tail

private theorem filter_named {α : Type} (key : α → String) : ∀ (xs : List α), (xs.map key).Nodup →
    ∀ x ∈ xs, (xs.filter fun y => key y == key x).length = 1
  | [], _, _, mem => by cases mem
  | y :: ys, nd, x, mem => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · have rest : (ys.filter fun z => key z == key x) = [] :=
        List.filter_eq_nil_iff.mpr fun z hz e => nd.1 (List.mem_map.mpr ⟨z, hz, by simpa using e⟩)
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, rest, List.length_cons, List.length_nil, Nat.zero_add]
    · have ne : key y ≠ key x := fun e => nd.1 (List.mem_map.mpr ⟨x, tail, e.symm⟩)
      have other : (key y == key x) = false := beq_eq_false_iff_ne.mpr ne
      simp only [List.filter_cons, other, Bool.false_eq_true, ↓reduceIte]
      exact filter_named key ys nd.2 x tail

/-- Names that are all distinct tell the members of a list apart. -/
theorem named_once {α : Type} {key : α → String} {xs : List α} (nd : (xs.map key).Nodup)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (eq : key x = key y) : x = y := by
  have one := find_named key xs nd x hx
  rw [eq, find_named key xs nd y hy] at one
  exact (Option.some.inj one).symm

private theorem names_kept {α β γ : Type} {F : α → Option β} {ka : α → γ} {kb : β → γ}
    (keeps : ∀ x y, F x = some y → kb y = ka x) :
    ∀ xs : List α, ((xs.filterMap F).map kb).Sublist (xs.map ka)
  | [] => .slnil
  | x :: xs => by
    have ih := names_kept keeps xs
    cases e : F x with
    | none =>
      rw [List.filterMap_cons_none e]
      exact ih.cons _
    | some y =>
      rw [List.filterMap_cons_some e, List.map_cons, List.map_cons, keeps x y e]
      exact ih.cons_cons _

/-! ## Lists read element by element -/

private theorem read_at {α β : Type} {F : α → Option β} : ∀ (xs : List α) (ys : List β), xs.mapM F = some ys →
    ∀ k : Nat, (∀ y, ys[k]? = some y → ∃ x, xs[k]? = some x ∧ F x = some y) ∧
      ∀ x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ F x = some y
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact fun k => ⟨fun y no => by simp at no, fun x no => by simp at no⟩
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro k
    cases k with
    | zero =>
      refine ⟨fun z e => ⟨x, rfl, ?_⟩, fun z e => ⟨y, rfl, ?_⟩⟩
      · rw [List.getElem?_cons_zero] at e
        cases e
        exact hy
      · rw [List.getElem?_cons_zero] at e
        cases e
        exact hy
    | succ k =>
      simp only [List.getElem?_cons_succ]
      exact read_at xs tail ht k

/-! ## One name for each function -/

/-- A listed function is the declaration of its own instance, read there. -/
theorem callableOf {g : Given} {p : SourceProgram} {c : Callable} (mem : c ∈ (builtOf g p).callables) :
    c.name = (builtOf g p).parts.name c.inst ∧
      c.bodied = (Modules.definitionOf (builtOf g p).parts.raw c.inst.fn).isSome ∧
      ∃ m file d tree, declarationOf (builtOf g p).parts.raw c.inst.fn = some (m, file, d) ∧
        callableAt (builtOf g p).parts c.inst m file d c.bodied tree = some c := by
  obtain ⟨i, _, got⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨m, file, d⟩, dec, call⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨name, tree, body, inst, _⟩ := keyOf call
  subst inst
  refine ⟨name, body, m, file, d, c.tree, dec, ?_⟩
  rw [tree, body]
  exact call

theorem callableNames (g : Given) (p : SourceProgram) : ((builtOf g p).callables.map (·.name)).Nodup := by
  refine (names_kept (ka := (partsOf g p).name) ?_ (partsOf g p).instances).nodup ?_
  · intro i c h
    obtain ⟨⟨_, _, _⟩, _, call⟩ := Option.bind_eq_some_iff.mp h
    exact (keyOf call).1
  · exact List.pairwise_map.mpr ((instances_nodup (g := g)).imp fun ne e => ne (name_injective e))

/-- The callable a name finds is the one that has it. -/
theorem callable_at {g : Given} {p : SourceProgram} {c : Callable} (mem : c ∈ (builtOf g p).callables) :
    (builtOf g p).callable? c.name = some c :=
  find_named Callable.name _ (callableNames g p) c mem

theorem callable_mem {b : Built} {x : String} {c : Callable} (found : b.callable? x = some c) :
    c ∈ b.callables ∧ c.name = x :=
  ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- An application's name is that of its instance of a prelude function, and
the function it lists has it. -/
def Applied (b : Parts) (a : Prelude.Application × Prelude.Specialization) : Prop :=
  a.2.fn.name = a.1.id ∧ ∃ (j : Inst) (n : String), j.fn = .prel n ∧ a.1.id = b.name j

theorem applicationName {b : Parts} {cx : TCtx} {i : Inst} {pt : Nat} {w : Modules.CallW} {n : String}
    {a : Prelude.Application × Prelude.Specialization} (read : applicationOf b cx i pt w n = some a) :
    Applied b a := by
  unfold applicationOf at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  exact ⟨rfl, _, _, rfl, rfl⟩

/-- What a recorded call names: an instance of a prelude function, or a
listed function whose declaration has no body. -/
def Named (b : Built) : (Prelude.Application × Prelude.Specialization) ⊕ Callable → Prop
  | .inl a => Applied b.parts a
  | .inr h => h ∈ b.callables ∧ (Modules.definitionOf b.parts.raw h.inst.fn).isSome = false

theorem unitNamed {b : Built} {u : Piece} {tree : Option Tree} {c : OuterCall}
    (mem : Sum.inl c ∈ unitCalls b u tree) : Named b c.called := by
  unfold unitCalls at mem
  split at mem
  · cases mem
  split at mem
  · cases mem
  obtain ⟨⟨pt, w⟩, _, h⟩ := List.mem_filterMap.mp mem
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i read
      cases h
      exact applicationName read
    · cases h
  · split at h
    · cases h
    · rename_i bodiless
      split at h
      · rename_i host one
        have inside := List.mem_singleton_self host
        rw [← one] at inside
        cases h
        obtain ⟨listed, decl⟩ := List.mem_filter.mp inside
        refine ⟨listed, ?_⟩
        rw [eq_of_beq decl]
        exact Bool.eq_false_iff.mpr bodiless
      · cases h
  all_goals cases h

theorem outerNamed {b : Built} {c : OuterCall} (mem : c ∈ (outerOf b).calls) : Named b c.called := by
  obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp mem
  cases x with
  | inr _ => cases eq
  | inl y =>
    cases eq
    obtain ⟨⟨u, tree⟩, _, inside⟩ := List.mem_flatMap.mp hx
    exact unitNamed inside

private theorem kept_once {α : Type} (key : α → String) : ∀ xs : List α,
    ((xs.foldr (init := []) fun a as => if as.any (fun z => key z == key a) then as else a :: as).map key).Nodup ∧
      ∀ a ∈ (xs.foldr (init := []) fun a as => if as.any (fun z => key z == key a) then as else a :: as), a ∈ xs
  | [] => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | x :: xs => by
    obtain ⟨nd, sub⟩ := kept_once key xs
    rw [List.foldr_cons]
    split
    · exact ⟨nd, fun a ha => List.mem_cons_of_mem _ (sub a ha)⟩
    · rename_i fresh
      refine ⟨?_, fun a ha => ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun bad => fresh ?_, nd⟩
        obtain ⟨z, hz, eq⟩ := List.mem_map.mp bad
        exact List.any_eq_true.mpr ⟨z, hz, beq_iff_eq.mpr eq⟩
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub a ha)

theorem applications (b : Built) : ((outerOf b).apps.map (·.1.id)).Nodup ∧
    ∀ a ∈ (outerOf b).apps, Applied b.parts a := by
  obtain ⟨nd, sub⟩ := kept_once (fun a : Prelude.Application × Prelude.Specialization => a.1.id)
    ((outerOf b).calls.filterMap (·.called.getLeft?))
  refine ⟨nd, fun a ha => ?_⟩
  obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp (sub a ha)
  have named := outerNamed hc
  change c.called.getLeft? = some a at eq
  cases kind : c.called with
  | inr _ =>
    rw [kind] at eq
    cases eq
  | inl z =>
    rw [kind] at eq named
    cases eq
    exact named

private theorem listed_name {b : Built} {bodies : String → Option (BodyView Ty)} (c : Callable) (fn : Fn Ty RelClause)
    (made : (if c.bodied then (b.boundary? c).map fun boundary =>
      ({ name := c.name, boundary, body := bodies c.name } : Fn Ty RelClause) else b.hostFn c) = some fn) :
    fn.name = c.name := by
  split at made
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    rfl

/-- No two functions a call may name have one name: neither two instances of
the program's, nor two of the prelude's, nor one of each. -/
theorem functionNames (g : Given) (p : SourceProgram) (bodies : String → Option (BodyView Ty)) :
    ((functionsOf (builtOf g p) (outerOf (builtOf g p)) bodies).map (·.name)).Nodup := by
  obtain ⟨ids, applied⟩ := applications (builtOf g p)
  have same : ((outerOf (builtOf g p)).apps.map (·.2.fn)).map (·.name) =
      (outerOf (builtOf g p)).apps.map (·.1.id) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => (applied a ha).1
  unfold functionsOf
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨(names_kept (ka := Callable.name) listed_name _).nodup (callableNames g p), ?_, ?_⟩
  · rw [same]
    exact ids
  · intro x hx y hy eq
    rw [same] at hy
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    obtain ⟨c, hc, made⟩ := List.mem_filterMap.mp hfn
    obtain ⟨_, j, n, prel, id⟩ := applied a ha
    obtain ⟨name, _, m, file, d, _, dec, _⟩ := callableOf hc
    have inst : c.inst = j :=
      name_injective (name.symm.trans ((listed_name c fn made).symm.trans (eq.trans id)))
    rw [inst, prel] at dec
    have none_ : declarationOf (builtOf g p).parts.raw (.prel n) = none := rfl
    rw [none_] at dec
    cases dec

/-! ## The boundary a name selects -/

private theorem selects {fs : Prog Ty RelClause} (nd : (fs.map (·.name)).Nodup) {fn : Fn Ty RelClause} (mem : fn ∈ fs)
    {x : String} (name : fn.name = x) : boundaryOf fs x = some fn.boundary ∧ (fs.filter (·.name == x)).length = 1 := by
  subst x
  refine ⟨?_, filter_named (·.name) fs nd fn mem⟩
  unfold boundaryOf Prog.fn?
  rw [find_named (·.name) fs nd fn mem]
  rfl

private theorem none_unread {α : Type} {l : List α} (h : ¬ (!l.isEmpty) = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons => exact absurd rfl h

/-- The call reader fails on a source function with no boundary, so one that
succeeds gives each of them one. -/
theorem boundaryRead {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    (read : readCallsChecked b o sites = .ok calls) {f : SourceFn} (hf : f ∈ b.source.fns) :
    ∃ c bd, b.callable? f.name = some c ∧ b.boundary? c = some bd := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error e => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read
    · cases read
    rename_i good
    have given := List.filterMap_eq_nil_iff.mp (none_unread good) _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
    dsimp only at given
    split at given
    · rename_i body
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp body
      unfold readFunction at hv
      obtain ⟨r, record, hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨self, boundary, _⟩ := Option.bind_eq_some_iff.mp hv
      unfold recordBody at record
      obtain ⟨c, hc, record⟩ := Option.bind_eq_some_iff.mp record
      obtain ⟨⟨_, _, _⟩, _, record⟩ := Option.bind_eq_some_iff.mp record
      obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
      cases record
      exact ⟨c, self, hc, boundary⟩
    · cases given

/-- Chapter 9 has one boundary for each source function, that of its callable. -/
theorem boundaryListed {g : Given} {p : SourceProgram} {sites : List SourceSite} {calls : CallReading}
    (read : readCallsChecked (builtOf g p) (outerOf (builtOf g p)) sites = .ok calls)
    {f : SourceFn} (hf : f ∈ (builtOf g p).source.fns) :
    ∃ c bd, (builtOf g p).callable? f.name = some c ∧ (builtOf g p).boundary? c = some bd ∧
      boundaryOf calls.functions f.name = some bd ∧ (calls.functions.filter (·.name == f.name)).length = 1 := by
  obtain ⟨c, bd, hc, hb⟩ := boundaryRead read hf
  obtain ⟨mem, name⟩ := callable_mem hc
  rw [(callFunctions read).1]
  have made : ∃ fn ∈ functionsOf (builtOf g p) (outerOf (builtOf g p))
      (fun name => (calls.readings.lookup name).map FunctionReading.view), fn.name = c.name ∧ fn.boundary = bd := by
    cases body : c.bodied with
    | true =>
      refine ⟨{ name := c.name, boundary := bd, body := (calls.readings.lookup c.name).map FunctionReading.view },
        List.mem_append_left _ (List.mem_filterMap.mpr ⟨c, mem, ?_⟩), rfl, rfl⟩
      simp [body, hb]
    | false =>
      refine ⟨{ name := c.name, boundary := bd, body := none, host := true },
        List.mem_append_left _ (List.mem_filterMap.mpr ⟨c, mem, ?_⟩), rfl, rfl⟩
      simp [body, hb, Built.hostFn]
  obtain ⟨fn, inside, called, rfl⟩ := made
  obtain ⟨at_, once⟩ := selects (functionNames g p _) inside (called.trans name)
  exact ⟨c, fn.boundary, hc, hb, at_, once⟩

/-- The host function of a recorded call is the one its name selects, for the
boundaries and for the declarations a caller's state reads. -/
theorem hostSelected {g : Given} {p : SourceProgram} {o : OuterCall} {h : Callable} {fn : Fn Ty RelClause}
    (mem : o ∈ (outerOf (builtOf g p)).calls) (called : o.called = .inr h) (made : (builtOf g p).hostFn h = some fn)
    (bodies : String → Option (BodyView Ty)) :
    fn ∈ functionsOf (builtOf g p) (outerOf (builtOf g p)) bodies ∧
      boundaryOf (functionsOf (builtOf g p) (outerOf (builtOf g p)) bodies) fn.name = some fn.boundary ∧
      (builtOf g p).callable? fn.name = some h ∧ (builtOf g p).boundary? h = some fn.boundary := by
  have named := outerNamed mem
  rw [called] at named
  obtain ⟨listed, bodiless⟩ := named
  have body : h.bodied = false := (callableOf listed).2.1.trans bodiless
  have inside : fn ∈ functionsOf (builtOf g p) (outerOf (builtOf g p)) bodies := by
    refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨h, listed, ?_⟩)
    simp only [body, Bool.false_eq_true, ↓reduceIte]
    exact made
  refine ⟨inside, (selects (functionNames g p bodies) inside rfl).1, ?_⟩
  obtain ⟨bd, hb, rfl⟩ := Option.map_eq_some_iff.mp made
  exact ⟨callable_at listed, hb⟩

/-! ## The parameters by their ordinals -/

/-- A parameter of a boundary as the declaration's mode and type give it. -/
inductive Passed : MT → BoundaryParam Ty → Prop
  | owned (x : String) (t : Ty) : Passed (.owned t) { name := x, mode := .owned, type := t }
  | one (x : String) (t : Ty) : Passed (.ref (.one t)) { name := x, mode := .ref, type := t }
  | run (x : String) (q : Bool) (e : Ty) : Passed (.ref (.run q e)) { name := x, mode := .rangeRef, type := .run q e }

theorem Passed.isRef {t : MT} {q : BoundaryParam Ty} (h : Passed t q) : (q.mode != .owned) = t.isRef := by
  cases h <;> rfl

/-- The type a state gives the parameter's value, a reference's its referent's. -/
theorem Passed.type {t : MT} {q : BoundaryParam Ty} (h : Passed t q) (J : ChapterInput) :
    (if t.isRef then J.chapterSetting.referent t else some t) = some (MT.owned q.type) := by
  cases h <;> rfl

theorem boundaryParams {b : Built} {c : Callable} {bd : Boundary Ty RelClause} (h : b.boundary? c = some bd) :
    bd.row = c.row.map (·.entry) ∧ ∀ k : Nat,
      (∀ q, bd.params[k]? = some q → ∃ t, c.params[k]? = some (q.name, t) ∧ Passed t q) ∧
      ∀ x t, c.params[k]? = some (x, t) → ∃ q, bd.params[k]? = some q ∧ q.name = x ∧ Passed t q := by
  unfold Built.boundary? Callable.boundary at h
  obtain ⟨ps, params, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨rfl, fun k => ?_⟩
  have each := read_at _ _ params k
  refine ⟨fun q hq => ?_, fun x t hx => ?_⟩
  · obtain ⟨⟨x, t⟩, hx, made⟩ := each.1 q hq
    rcases t with t | ⟨t | ⟨p, e⟩⟩ | _ <;> cases made
    · exact ⟨_, hx, .owned _ _⟩
    · exact ⟨_, hx, .one _ _⟩
    · exact ⟨_, hx, .run _ _ _⟩
  · obtain ⟨q, hq, made⟩ := each.2 (x, t) hx
    rcases t with t | ⟨t | ⟨p, e⟩⟩ | _ <;> cases made
    · exact ⟨_, hq, rfl, .owned _ _⟩
    · exact ⟨_, hq, rfl, .one _ _⟩
    · exact ⟨_, hq, rfl, .run _ _ _⟩

private theorem zipped : ∀ xs : List (String × MT),
    ((xs.zip xs).map fun (p, x, t) => (x, t, p.2.isRef)) = xs.map fun x => (x.1, x.2, x.2.isRef)
  | [] => rfl
  | x :: xs => by rw [List.zip_cons_cons, List.map_cons, List.map_cons, zipped xs]

/-- The signature keeps the callable's parameters at their ordinals. -/
theorem signatureParams {b : Built} {o : Outer} {J : ChapterInput} {c : Callable} {s : EntrySig J.chapterSetting}
    (h : signatureOf b o J.chapterSetting some c = some s) :
    s.fn = c.name ∧ s.params = c.params.map fun x => (x.1, x.2, x.2.isRef) := by
  unfold signatureOf at h
  obtain ⟨d, decl, h⟩ := Option.bind_eq_some_iff.mp h
  have ctx : d.ctx.params = c.params := by
    unfold declaredOf at decl
    erw [allParams J] at decl
    obtain ⟨_, params, decl⟩ := Option.bind_eq_some_iff.mp decl
    cases params
    obtain ⟨_, _, decl⟩ := Option.bind_eq_some_iff.mp decl
    cases decl
    rfl
  cases h
  refine ⟨rfl, ?_⟩
  change ((c.params.zip d.ctx.params).map fun (p, x, t) => (x, t, p.2.isRef)) = _
  rw [ctx]
  exact zipped c.params

/-- One callable gives a reference at an ordinal the same name and referent
type in the signature and in the boundary, and so in the body numbered by it.
The mode distinguishes the kinds the body's `.ref` erases. -/
theorem referenceAt {b : Built} {o : Outer} {J : ChapterInput} {c : Callable} {s : EntrySig J.chapterSetting}
    {bd : Boundary Ty RelClause} (sig : signatureOf b o J.chapterSetting some c = some s)
    (boundary : b.boundary? c = some bd) {k : Nat} {x : String} {ty rty : MT}
    (atSig : s.params[k]? = some (x, ty, true)) (refers : J.chapterSetting.referent ty = some rty) :
    ∃ q, bd.params[k]? = some q ∧ q.name = x ∧ q.mode ≠ .owned ∧ Passed ty q ∧ rty = .owned q.type ∧
      bd.bodyParams[k]? = some (x, q.type, BindMode.ref) := by
  have listed : (c.params.map fun y => (y.1, y.2, y.2.isRef))[k]? = some (x, ty, true) := by
    rw [(signatureParams sig).2] at atSig
    exact atSig
  rw [List.getElem?_map] at listed
  obtain ⟨⟨y, t⟩, at_, eq⟩ := Option.map_eq_some_iff.mp listed
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, flag⟩ := eq
  obtain ⟨q, hq, name, passed⟩ := ((boundaryParams boundary).2 k).2 _ _ at_
  have mode : q.mode ≠ .owned := bne_iff_ne.mp (passed.isRef.trans flag)
  have type := passed.type J
  rw [flag] at type
  refine ⟨q, hq, name, mode, passed, Option.some.inj (refers.symm.trans type), ?_⟩
  rw [Boundary.bodyParams, List.getElem?_map, hq]
  simp [name, mode]

theorem boundaryNames {b : Built} {c : Callable} {bd : Boundary Ty RelClause} (h : b.boundary? c = some bd) :
    bd.params.map (·.name) = c.params.map Prod.fst := by
  have each := (boundaryParams h).2
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map, List.getElem?_map]
  cases left : bd.params[k]? with
  | some q =>
    obtain ⟨t, right, _⟩ := (each k).1 q left
    rw [right]
    rfl
  | none =>
    cases right : c.params[k]? with
    | none => rfl
    | some y =>
      obtain ⟨q, there, _⟩ := (each k).2 y.1 y.2 right
      rw [left] at there
      cases there

/-- The parameters of a boundary against a signature of the same callable.
Two parameters of one name would leave the types undetermined, which
TYPE-6 refuses. -/
theorem boundaryTypes {b : Built} {o : Outer} {J : ChapterInput} {c : Callable} {s : EntrySig J.chapterSetting}
    {bd : Boundary Ty RelClause} (sig : signatureOf b o J.chapterSetting some c = some s)
    (boundary : b.boundary? c = some bd) (distinct : (c.params.map Prod.fst).Nodup) :
    ∀ q ∈ bd.params, ∀ x ∈ s.params, x.1 = q.name → x.2.2 = (q.mode != .owned) ∧
      (if x.2.2 then J.chapterSetting.referent x.2.1 else some x.2.1) = some (MT.owned q.type) := by
  intro q hq x hx name
  obtain ⟨k, atQ⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨t, atC, passed⟩ := ((boundaryParams boundary).2 k).1 q atQ
  rw [(signatureParams sig).2] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have same : y = (q.name, t) := named_once distinct hy (List.mem_of_getElem? atC) name
  subst y
  exact ⟨passed.isRef.symm, passed.type J⟩

/-! ## The carried clauses of a source function -/

/-- A body is entered with the context its callers read, so each parameter
has the same clauses in the same order [REL-3]. -/
theorem parameterClauses {b : Built} {o : Outer} {prm : RowParams} {J : ChapterInput} {f : SourceFn} {c : Callable}
    (found : b.callable? f.name = some c) {sig : EntrySig J.chapterSetting} {d : DeclaredFn J.chapterSetting}
    (entry : (stateParams b o prm J).entry f = some sig) (declared : (stateParams b o prm J).declared f.name = some d) :
    ParameterClausesAgree sig d := by
  obtain ⟨_, _, _, _, _, _, z, hz, ctx, _⟩ := declaration found declared
  cases Option.some.inj (hz.symm.trans entry)
  intro _ _ _ k _
  rw [ctx]

/-! ## The steps of a declared row -/

private theorem split_nonempty : ∀ cs : List Char, splitAtDots cs ≠ []
  | [] => List.cons_ne_nil _ _
  | c :: cs => by
    unfold splitAtDots
    split
    · split <;> exact List.cons_ne_nil _ _
    · exact List.cons_ne_nil _ _

private theorem split_free : ∀ (cs : List Char), ∀ w ∈ splitAtDots cs, '.' ∉ w
  | [], w, h => by
    have eq : w = [] := List.mem_singleton.mp h
    rw [eq]
    exact List.not_mem_nil
  | c :: cs, w, h => by
    have ih := split_free cs
    unfold splitAtDots at h
    split at h
    · rename_i v vs eq
      rw [eq] at ih
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.not_mem_nil
        · exact ih w h
      · rename_i dot
        rcases List.mem_cons.mp h with rfl | h
        · intro inside
          rcases List.mem_cons.mp inside with e | e
          · exact dot (beq_iff_eq.mpr e.symm)
          · exact ih v List.mem_cons_self e
        · exact ih w (List.mem_cons_of_mem _ h)
    · rename_i nil
      exact absurd nil (split_nonempty cs)

private theorem name_free {s n : String} (h : n ∈ (suffixNames s).2) : '.' ∉ n.toList := by
  unfold suffixNames at h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  rw [String.toList_ofList]
  exact split_free _ w (List.mem_filter.mp hw).1

/-- The steps hold no measure spelled as a page count, and an entry marked as
one ends at the length. -/
private def Ended (xs : List RStep) (count : Bool) : Prop :=
  RStep.measure "pages.len" ∉ xs ∧ (count = true → xs.getLast? = some (.measure "len"))

private theorem extended {inv : Inventory} {t : Ty} {x : RStep} {rest : List String} {xs : List RStep} {n : Bool}
    (ih : ∀ u ys p, entrySteps inv u rest = some (ys, p) → Ended ys p) (ne : x ≠ .measure "pages.len")
    (h : ((l3Step inv t x).bind fun u => (entrySteps inv u rest).map fun (ys, p) => (x :: ys, p)) = some (xs, n)) :
    Ended xs n := by
  obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ys, p⟩, got, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  obtain ⟨ordinary, last⟩ := ih u ys _ got
  refine ⟨fun bad => ?_, fun flag => ?_⟩
  · rcases List.mem_cons.mp bad with e | e
    · exact ne e.symm
    · exact ordinary e
  · rw [List.getLast?_cons, last flag]
    rfl

private theorem step_names {inv : Inventory} : ∀ (ss : List String) (t : Ty) (xs : List RStep) (n : Bool),
    entrySteps inv t ss = some (xs, n) → Ended xs n
  | [], t, xs, n, h => by
    simp only [entrySteps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.not_mem_nil, fun no => by cases no⟩
  | s :: rest, t, xs, n, h => by
    have all (ss : List String) (lt : ss.length ≤ rest.length) (u : Ty) (ys : List RStep) (p : Bool)
        (got : entrySteps inv u ss = some (ys, p)) : Ended ys p := step_names ss u ys p got
    unfold entrySteps at h
    dsimp only at h
    split at h
    · exact extended (all rest (Nat.le_refl _)) (by simp) h
    · exact extended (all rest (Nat.le_refl _)) (by simp) h
    · exact extended (all rest (Nat.le_refl _)) (by simp) h
    · rename_i m eq
      have free : '.' ∉ m.toList := name_free (s := s) (by rw [eq]; exact List.mem_singleton_self m)
      split at h
      · refine extended (all rest (Nat.le_refl _)) (fun e => free ?_) h
        rw [RStep.measure.inj e]
        decide +kernel
      split at h
      · exact extended (all rest (Nat.le_refl _)) (by simp) h
      split at h
      · cases rest with
        | nil => cases h
        | cons s' rest' =>
          dsimp only at h
          split at h
          · exact extended (all rest' (Nat.le_succ _)) (by simp) h
          · split at h
            · cases h
              exact ⟨by simp, fun _ => rfl⟩
            · cases h
          · cases h
      · obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact extended (all rest (Nat.le_refl _)) (by simp) h
    · cases h
termination_by ss => ss.length
decreasing_by all_goals (simp only [List.length_cons] <;> omega)

private theorem entry_names {inv : Inventory} {ps : List (String × MT)} {w : WrittenEntry} {e : RowEntry}
    (read : readEntry inv ps w = some e) (counts : e.entry.pageCount = true → e.entry.cat = .reads) :
    EntryNames e.entry := by
  obtain ⟨cat, x, suffix⟩ := w
  unfold readEntry at read
  obtain ⟨t, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨steps, count⟩, got, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  obtain ⟨ordinary, last⟩ := step_names suffix t steps count got
  exact ⟨ordinary, fun flag => ⟨counts flag, last flag⟩⟩

private theorem row_read {b : Parts} {i : Inst} {m : Modules.ModId} {f : Modules.FileId} {d : Modules.DeclView}
    {bodied : Bool} {tree : Option Tree} {c : Callable} (made : callableAt b i m f d bodied tree = some c) :
    ∀ e ∈ c.row, ∃ w ps, readEntry b.inv ps w = some e := by
  unfold callableAt at made
  split at made
  · cases made
    intro e he
    obtain ⟨_, ho, eq⟩ := List.mem_filterMap.mp he
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ho
    exact ⟨w, _, eq⟩
  · cases made

/-- The path of a page count ends at the length. -/
theorem counted_last {g : Given} {p : SourceProgram} {fn : String} {c : Callable} {bd : Boundary Ty RelClause}
    (found : (builtOf g p).callable? fn = some c) (boundary : (builtOf g p).boundary? c = some bd) :
    ∀ e ∈ bd.row, e.pageCount = true → e.steps.getLast? = some (.measure "len") := by
  obtain ⟨_, _, _, _, _, _, _, made⟩ := callableOf (callable_mem found).1
  intro e he flag
  rw [(boundaryParams boundary).1] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain ⟨⟨_, _, suffix⟩, _, read⟩ := row_read made x hx
  unfold readEntry at read
  obtain ⟨t, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨steps, count⟩, got, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  exact (step_names suffix t steps count got).2 flag

/-- A row that read whole gives the caller's regions its own entries, in their
order. No name of a written suffix holds a `.`, so a length and a page count
stay apart. `counts` is EFF-1: the page count is read and never written. -/
theorem rowRegionsRead {g : Given} {p : SourceProgram} (o : Outer) (prm : RowParams) {fn : String} {c : Callable}
    {bd : Boundary Ty RelClause} (found : (builtOf g p).callable? fn = some c) (clean : c.unread = [])
    (boundary : (builtOf g p).boundary? c = some bd) (counts : ∀ e ∈ bd.row, e.pageCount = true → e.cat = .reads) :
    bd.regionsRead (chapterInput (builtOf g p) o prm).chapterSetting fn = true := by
  obtain ⟨_, _, m, file, d, tree, _, made⟩ := callableOf (callable_mem found).1
  refine callableAt_regionsRead (builtOf g p) o prm fn c bd found c.inst m file d c.bodied tree made clean boundary ?_
  intro e he
  have listed := he
  rw [(boundaryParams boundary).1] at listed
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp listed
  obtain ⟨_, _, read⟩ := row_read made x hx
  exact entry_names read (counts _ he)

/-! ## The reading of a program -/

section Program

variable {g : Given} {p : SourceProgram} {r : Parallel}

theorem parallelBoundary (read : readParallel g p = .ok r) {f : SourceFn} (hf : f ∈ r.built.source.fns) :
    ∃ c bd, r.built.callable? f.name = some c ∧ r.built.boundary? c = some bd ∧
      boundaryOf r.calls.functions f.name = some bd ∧
      (r.calls.functions.filter (·.name == f.name)).length = 1 := by
  obtain ⟨same, outer, calls, _⟩ := parallelOrigin read
  rw [outer, same] at calls
  rw [same] at hf ⊢
  exact boundaryListed calls hf

/-- `CallReading.once` of `StateCallsAgree.lean`. -/
theorem parallelOnce (read : readParallel g p = .ok r) :
    ∀ f ∈ r.built.source.fns, (r.calls.functions.filter (·.name == f.name)).length = 1 := by
  intro f hf
  obtain ⟨_, _, _, _, _, once⟩ := parallelBoundary read hf
  exact once

/-- `DescribePremises.parameterClauses`. -/
theorem parallelClauses (read : readParallel g p = .ok r) :
    ∀ f ∈ r.built.source.fns, ∀ sig, r.params.entry f = some sig →
      ∀ d, r.params.declared f.name = some d → ParameterClausesAgree sig d := by
  intro f hf sig entry d declared
  obtain ⟨c, _, hc, _⟩ := parallelBoundary read hf
  exact parameterClauses (prm := r.code.base.params) (J := r.input) hc entry declared

/-- The clauses of `BoundaryRead` that speak of the parameters, from the
signature of the same function. `distinct` is TYPE-6's of the declaration, and
`refs` the state reading's of the marks `&` [REF-1]. -/
theorem parallelParams (read : readParallel g p = .ok r) {t : Tree} (mem : t ∈ r.built.source.decls)
    (fn : t.prod = "fn_decl") (distinct : (readFn t).params.Nodup)
    {sig : EntrySig r.input.chapterSetting} (entry : r.params.entry (readFn t) = some sig)
    (refs : ∀ x ∈ sig.params, x.2.2 = (readFn t).refParams.contains x.1)
    {bd : Boundary Ty RelClause} (selected : boundaryOf r.calls.functions (readFn t).name = some bd) :
    bd.params.map (·.name) = (readFn t).params ∧
      (∀ q ∈ bd.params, (q.mode != .owned) = (readFn t).refParams.contains q.name) ∧
      ∀ q ∈ bd.params, ∀ x ∈ sig.params, x.1 = q.name →
        (if x.2.2 then r.input.chapterSetting.referent x.2.1 else some x.2.1) = some (MT.owned q.type) := by
  have same := (parallelOrigin read).1
  have hf : readFn t ∈ r.built.source.fns := by
    rw [same] at mem ⊢
    change readFn t ∈ (assemble ((builtOf g p).units.filterMap (·.2))).fns
    rw [assemble_fns]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr fn⟩, rfl⟩
  obtain ⟨c, bd', hc, hb, at_, _⟩ := parallelBoundary read hf
  cases Option.some.inj (at_.symm.trans selected)
  have written : c.params.map Prod.fst = (readFn t).params := by
    rw [same] at mem hc
    exact (names (g := g) (p := p) t mem fn c hc).1
  have signed : signatureOf r.built r.outer r.input.chapterSetting some c = some sig := by
    rw [stateEntry, hc] at entry
    exact entry
  have types := boundaryTypes signed hb (written ▸ distinct)
  refine ⟨(boundaryNames hb).trans written, fun q hq => ?_, fun q hq x hx name => (types q hq x hx name).2⟩
  obtain ⟨k, atQ⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨u, atC, _⟩ := ((boundaryParams hb).2 k).1 q atQ
  have there : (q.name, u, u.isRef) ∈ sig.params := by
    rw [(signatureParams signed).2]
    exact List.mem_map.mpr ⟨_, List.mem_of_getElem? atC, rfl⟩
  exact ((types q hq _ there rfl).1).symm.trans (refs _ there)

/-- `BoundaryRead.regions` of a function of the source. `counts` is EFF-1. -/
theorem parallelRegions (read : readParallel g p = .ok r) (clear : r.unread = []) {f : SourceFn}
    (hf : f ∈ r.built.source.fns) {bd : Boundary Ty RelClause}
    (selected : boundaryOf r.calls.functions f.name = some bd)
    (counts : ∀ e ∈ bd.row, e.pageCount = true → e.cat = .reads) :
    bd.regionsRead r.input.chapterSetting f.name = true := by
  obtain ⟨same, _, _, _, ok⟩ := parallelOrigin read
  obtain ⟨c, bd', hc, hb, at_, _⟩ := parallelBoundary read hf
  cases Option.some.inj (at_.symm.trans selected)
  rw [same] at hc hb
  have all : (builtOf g p).unreadCallables = [] := by
    have none_ := ok clear
    simp only [unreadData, Built.unread, List.append_eq_nil_iff] at none_
    exact none_.2.1.1.1.1.1.1
  have clean := (List.append_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp all c (callable_mem hc).1)).1
  have regions := rowRegionsRead r.outer r.code.base.params hc clean hb counts
  rw [← same] at regions
  exact regions

end Program

end Kernel.ReadProgram.Declarations
