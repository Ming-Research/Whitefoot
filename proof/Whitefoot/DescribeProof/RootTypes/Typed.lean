module

public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# The types the source fixes are those of the values (#2031)

`Evaluated.lean` asks for one equation for each atom whose type its act does
not state. `StateReading` gives them for each expression the reading types
(`expr_typed`): the source fixes a place's type by the path its steps write
(`selectedTy`), and the acts' path is that one, from the same binding, from
the binding's referent, or from the run its first range step forms
(`selected_below`, `selected_run`). An expression over held values is typed
through the tree the source wrote (`PartMove.written`). So its value has the
type the reading gives it wherever the roots have the types of the bindings
(`walk_typed`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn}

/-- One map of the types of a function's bindings that meets the source's
equations. -/
structure MapGiven (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (rootTy : String → Option σ.Ty) (pageTy : σ.Ty → Option σ.Ty) : Prop where
  pages : PageTypes pageTy
  given : AllGiven (typeEquations prm sp src f rootTy pageTy)

/-- One such map that takes the steps of the function's places as the rows
do. -/
structure MapRead (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (rootTy : String → Option σ.Ty) (pageTy : σ.Ty → Option σ.Ty) : Prop
    extends MapGiven prm sp src f rootTy pageTy where
  selects : ∀ x ∈ typedExprs f, ∀ p, x.2 = placeExpr p → PlaceSelects prm src f rootTy x.1 p

theorem map_read (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) :
    ∃ rootTy pageTy, MapRead prm sp src f rootTy pageTy := by
  obtain ⟨rootTy, pageTy, pages, given, selects⟩ := reads.places.places f hf
  exact ⟨rootTy, pageTy, ⟨pages, given⟩, selects⟩

/-- The type of a binding that every such map gives it. -/
def Fixed (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (b : String) (ty : σ.Ty) : Prop :=
  ∀ rootTy pageTy, MapGiven prm sp src f rootTy pageTy → rootTy b = some ty

variable {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

/-- An expression has the type the source fixes of it. -/
theorem MapGiven.expr (map : MapGiven prm sp src f rootTy pageTy) {q : SPos} {e : Tree} (mem : (q, e) ∈ typedExprs f)
    {ty : Option σ.Ty} (fixed : fixedType prm sp src rootTy pageTy f q e = some ty) :
    ∃ t, ty = some t ∧ sp.exprTy f q e = some t := by
  refine map.given (ty, sp.exprTy f q e) ?_
  unfold typeEquations
  refine List.mem_append_right _ (List.mem_filterMap.2 ⟨_, mem, ?_⟩)
  show (fixedType prm sp src rootTy pageTy f q e).map _ = _
  rw [fixed]
  rfl

theorem fixed_place (q : SPos) (pr : String) (ks : List Tree) :
    fixedType prm sp src rootTy pageTy f q (placeExpr (.node pr ks)) =
      if (measured? prm src (.node pr ks)).isSome then some (some (σ.int 64 false))
      else sourcePlaceTy prm sp src rootTy pageTy f q (.node pr ks) := by
  first
    | rfl
    | simp [fixedType, placeExpr, Tree.kids]

theorem fixed_literal (q : SPos) {t : Tok} {v : Owned} (hv : literalValue t = .ok v) :
    fixedType prm sp src rootTy pageTy f q (atomExpr (.node "atom" [.leaf t])) = some (sp.litTy v) := by
  first
    | (unfold fixedType atomExpr
       simp [Tree.kids, hv])
    | simp [fixedType, atomExpr, Tree.kids, hv]

theorem fixed_move (q : SPos) (word : Tok) (p : Tree) :
    fixedType prm sp src rootTy pageTy f q (atomExpr (.node "atom" [.leaf word, p])) =
      sourcePlaceTy prm sp src rootTy pageTy f q p := by
  first
    | rfl
    | simp [fixedType, atomExpr, Tree.kids]

theorem fixed_truth (q : SPos) (ks : List Tree) :
    fixedType prm sp src rootTy pageTy f q (.node "expr" [.node "truth_apply" ks]) = some (some σ.truth) := by
  first
    | rfl
    | simp [fixedType, Tree.kids]

theorem fixed_exchange (q : SPos) {ck : List Tree} (h : resolveCall prm src (.node "call" ck) = .exchange) :
    fixedType prm sp src rootTy pageTy f q (.node "expr" [.node "call" ck]) = some (sp.litTy .unit) := by
  first
    | (unfold fixedType
       simp [Tree.kids, h])
    | simp [fixedType, Tree.kids, h]

/-- A call of a declared function has the declared result's type. -/
theorem fixed_call (q : SPos) {ck : List Tree} {d : DeclaredFn σ}
    (h : calledDecl prm sp src f.name (.node "call" ck) = some d) :
    fixedType prm sp src rootTy pageTy f q (.node "expr" [.node "call" ck]) = some (some d.resultTy) := by
  have known : resolveCall prm src (.node "call" ck) ≠ .exchange := fun e => by
    unfold calledDecl at h
    rw [e] at h
    cases h
  have shape : fixedType prm sp src rootTy pageTy f q (.node "expr" [.node "call" ck]) =
      match resolveCall prm src (.node "call" ck) with
      | .exchange => some (sp.litTy .unit)
      | _ => (calledDecl prm sp src f.name (.node "call" ck)).map fun d => some d.resultTy := by
    first
      | rfl
      | simp [fixedType, Tree.kids]
  rw [shape]
  split
  · next e => exact absurd e known
  · rw [h] <;> rfl

/-! ## A place without a range step -/

section Place

variable {q : SPos} {p : Tree} {x : Tok} {b : String}

theorem parts_below {steps : List Tree} {held : Bool} {path : SPath}
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) (hb : (scopeAt f q).lookup x.text = some b)
    (below : Below steps held path) : placeParts f q p = some (b, held, anyOffset path) := by
  obtain ⟨first, as⟩ := below
  obtain ⟨wild, many, _⟩ := as.wildPath
  unfold placeParts
  rw [hk]
  show ((scopeAt f q).lookup x.text).bind (fun b =>
    if (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps).any selectsMany = true then none
    else (wildPath (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps)).bind fun path =>
      some (b, (steps.take 1).any isReferentStep, path)) = _
  rw [hb, first, Option.bind_some, many, wild] <;> rfl

theorem parts_many {steps : List Tree} (hk : p.kids = .node "pbase" [.leaf x] :: steps)
    (many : (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps).any selectsMany = true) :
    placeParts f q p = none := by
  unfold placeParts
  rw [hk]
  show ((scopeAt f q).lookup x.text).bind (fun b =>
    if (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps).any selectsMany = true then none
    else (wildPath (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps)).bind fun path =>
      some (b, (steps.take 1).any isReferentStep, path)) = _
  cases (scopeAt f q).lookup x.text with
  | none => rfl
  | some b => rw [Option.bind_some, ite_eq_left many]

theorem base_steps {steps : List Tree} (hk : p.kids = .node "pbase" [.leaf x] :: steps)
    (hb : (scopeAt f q).lookup x.text = some b) :
    placeBase? f q p = some (b, (steps.take 1).any isReferentStep,
      if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps) := by
  unfold placeBase?
  rw [hk]
  show ((scopeAt f q).lookup x.text).map _ = _
  rw [hb]
  rfl

/-- The last tree of a place is the last of its steps below the referent the
first one selects, where it is no referent step and no word. -/
theorem last_below {m : Tree} {steps : List Tree} {held : Bool} {path : SPath}
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) (below : Below steps held path) (last : p.kids.getLast? = some m)
    (more : ∀ t, m.kids ≠ [.leaf t]) :
    (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps).getLast? = some m := by
  have plain : isReferentStep m = false := by
    unfold isReferentStep
    split
    · next t kids => exact absurd kids (more t)
    · rfl
  rw [hk] at last
  cases steps with
  | nil =>
    have is : Tree.node "pbase" [.leaf x] = m := Option.some.inj last
    exact absurd (show m.kids = [.leaf x] by rw [← is] <;> rfl) (more x)
  | cons a steps =>
    have last : (a :: steps).getLast? = some m := by simpa using last
    show (if (isReferentStep a || false) = true then steps else a :: steps).getLast? = some m
    cases first : isReferentStep a with
    | false => exact last
    | true =>
      cases steps with
      | nil =>
        have is : a = m := Option.some.inj last
        rw [is, plain] at first
        cases first
      | cons a' steps =>
        have last : (a' :: steps).getLast? = some m := by simpa using last
        exact last

/-- The source gives such a place the type its path reaches, and the place ends in
no subscript by a key set. -/
theorem selected_below (sel : PlaceSelects prm src f rootTy q p) {steps : List Tree} {held : Bool} {path : SPath}
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) (hb : (scopeAt f q).lookup x.text = some b)
    (below : Below steps held path) {t u : σ.Ty} (ht : startTy (rootTy b) held = some t)
    (hu : pathTy σ t path = some u) :
    entriesBorrow? (prm.key src) p = none ∧ selectedTy sp rootTy pageTy f q p = some (some u) := by
  have base := base_steps (f := f) (q := q) hk hb
  have first := below.1
  rw [below.1] at base
  obtain ⟨t', ht', sel⟩ := sel _ _ _ base
  have ht' : startTy (rootTy b) held = some t' := ht'
  rw [ht] at ht'
  rw [← Option.some.inj ht'] at sel
  refine ⟨?_, ?_⟩
  · cases chosen : entriesBorrow? (prm.key src) p with
    | none => rfl
    | some r =>
      obtain ⟨m, o, a, c, last, kids, key⟩ := entriesBorrow?_last chosen
      have last := last_below hk below last (fun t h => by rw [kids] at h; cases h)
      rw [first] at last
      exact absurd hu (keyed_untyped kids key sel below.2 last)
  unfold selectedTy
  rw [parts_below hk hb below]
  show some ((startTy (rootTy b) held).bind fun t => reachedPath pageTy t (anyOffset path)) = _
  rw [ht, Option.bind_some, reached_of_path pageTy sel below.2 hu]

/-! ## A place that goes on from a run -/

/-- A step that forms a run selects no one part. -/
theorem range_many {s : Tree} (fit : Fit s) (range : hasNode s.kids "range_tail" = true) :
    selectsMany s = true ∧ isReferentStep s = false := by
  cases s with
  | leaf _ => cases range
  | node pr ks =>
    obtain ⟨_, o, a, more, hk, ho⟩ := fit.1 range
    have range : hasNode ks "range_tail" = true := range
    subst hk
    refine ⟨?_, rfl⟩
    have tail : hasNode more "range_tail" = true := by
      simpa [hasNode, Tree.prod] using range
    show (o.text == "[" && ((Tree.node "atom" a).prod != "atom" || hasNode more "range_tail")) = true
    rw [ho, tail, Bool.or_true] <;> rfl

variable {above rest : List Tree} {s : Tree}

/-- The run a place's first range step forms is the place up to that step. -/
theorem run_within (hk : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest))
    (no : ∀ a ∈ above, hasNode a.kids "range_tail" = false) (range : hasNode s.kids "range_tail" = true) :
    runWithin? p = some (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) := by
  unfold runWithin?
  rw [hk]
  have at_ : (Tree.node "pbase" [.leaf x] :: (above ++ s :: rest))[above.length + 1]? = some s := by
    rw [List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have found : (List.range (Tree.node "pbase" [.leaf x] :: (above ++ s :: rest)).length).find? (fun k =>
      ((Tree.node "pbase" [.leaf x] :: (above ++ s :: rest))[k]?).any fun s => hasNode s.kids "range_tail") =
      some (above.length + 1) := by
    refine index_first ?_ ?_ fun j hj => ?_
    · simp
    · show ((Tree.node "pbase" [.leaf x] :: (above ++ s :: rest))[above.length + 1]?).any _ = true
      rw [at_]
      exact range
    · show ((Tree.node "pbase" [.leaf x] :: (above ++ s :: rest))[j]?).any _ = false
      cases j with
      | zero => rfl
      | succ j =>
        have lt : j < above.length := by omega
        rw [List.getElem?_cons_succ, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
        exact no _ (List.getElem_mem lt)
  have cut : (above ++ s :: rest).take (above.length + 1) = above ++ [s] := by
    have e : above ++ s :: rest = (above ++ [s]) ++ rest := by simp
    have n : above.length + 1 = (above ++ [s]).length := by simp
    rw [e, n, take_own]
  rw [found]
  show some (Tree.node p.prod ((Tree.node "pbase" [.leaf x] :: (above ++ s :: rest)).take (above.length + 1 + 1))) = _
  rw [List.take_succ_cons, cut]

theorem drop_own {α : Type} : ∀ l r : List α, (l ++ r).drop l.length = r
  | [], _ => rfl
  | _ :: l, r => drop_own l r

theorem starts_index {path : SPath} (h : State.startsAtOffset path = true) : ∃ i more, path = .index i :: more := by
  cases path with
  | nil => cases h
  | cons st more => cases st <;> first | exact ⟨_, _, rfl⟩ | cases h

/-- The first of the steps up to a run and on, and those below the referent it
selects where it does. -/
theorem cut_steps {held : Bool} {path : SPath} (notRef : isReferentStep s = false) (reach : Below above held path) :
    ((above ++ s :: rest).take 1).any isReferentStep = held ∧
      (if held = true then (above ++ s :: rest).drop 1 else above ++ s :: rest) =
        (if held = true then above.drop 1 else above) ++ s :: rest := by
  constructor
  · cases above with
    | nil =>
      have h : false = held := reach.1
      show (isReferentStep s || false) = held
      rw [notRef, ← h]
      rfl
    | cons a l => exact reach.1
  · cases held with
    | false => rfl
    | true =>
      cases above with
      | nil => cases reach.1
      | cons a l => rfl

/-- The type the source gives a place that goes on from a run: what its path
reaches from what the run's borrow refers to. -/
theorem selected_suffix (fit : Fit s) (hk : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest))
    (hb : (scopeAt f q).lookup x.text = some b) (no : ∀ a ∈ above, hasNode a.kids "range_tail" = false)
    (range : hasNode s.kids "range_tail" = true) {held : Bool} {path path' : SPath} (reach : Below above held path)
    {run : RunBorrow} (forms : runBorrow? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) = some run)
    {last : Tree} {tail : List Tree} {finalRun : RunBorrow}
    (cut : runSuffix? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) rest = some (last, tail))
    (final : runBorrow? last = some finalRun) (as : StepsAs tail path') :
    selectedTy sp rootTy pageTy f q p =
      some (reachedTy pageTy (sp.exprTy f q (borrowOf last)) true (anyOffset path')) := by
  have within := run_within hk no range
  obtain ⟨many, notRef⟩ := range_many fit range
  have base : run.base = .node p.prod (.node "pbase" [.leaf x] :: above) := by
    rw [run_base forms]
    show Tree.node p.prod ((Tree.node "pbase" [.leaf x] :: above) ++ [s]).dropLast = _
    rw [List.dropLast_concat]
  have parts : placeParts f q (.node p.prod (.node "pbase" [.leaf x] :: above)) = some (b, held, anyOffset path) :=
    parts_below rfl hb reach
  obtain ⟨first, steps⟩ := cut_steps (rest := rest) notRef reach
  obtain ⟨wild, one, _⟩ := as.wildPath
  have dropped : p.kids.drop (Tree.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))).kids.length = rest := by
    rw [hk]
    show (above ++ s :: rest).drop (above ++ [s]).length = _
    rw [List.append_cons above s rest]
    exact drop_own _ _
  unfold selectedTy
  rw [parts_many hk (by
    rw [first, steps, List.any_append, List.any_cons, many]
    simp)]
  show afterRunTy sp pageTy f q p = _
  unfold afterRunTy
  rw [within]
  show (runBorrow? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s])))).bind _ = _
  rw [forms, Option.bind_some]
  show (placeParts f q run.base).bind _ = _
  rw [base, parts, Option.bind_some]
  show (runSuffix? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s])))
    (p.kids.drop (Tree.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))).kids.length)).bind _ = _
  rw [dropped, cut, Option.bind_some]
  show (runBorrow? last).bind _ = _
  rw [final, Option.bind_some]
  show (if tail.any selectsMany = true then none else
    (wildPath tail).bind fun path => some (reachedTy pageTy (sp.exprTy f q (borrowOf last)) true path)) = _
  rw [one, wild] <;> rfl

theorem RunStart.written {pr pr' : String} {m : PartMove} (atoms : HeldAtoms m.held)
    (is : ∀ a ∈ above ++ s :: rest, a.prod = "psuffix") (start : RunStart pr x above s rest) :
    RunStart pr' x (above.map m.written) (m.written s) (rest.map m.written) := by
  obtain ⟨front, first, more, rb, held, path, eq, no, range, reach, forms, cut⟩ := start
  rw [eq] at is
  have before : ∀ a ∈ front, a.prod = "psuffix" := fun a ha => is a (List.mem_append_left _ ha)
  have here := is first (List.mem_append_right _ List.mem_cons_self)
  have after : ∀ a ∈ more, a.prod = "psuffix" :=
    fun a ha => is a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  obtain ⟨rb', forms'⟩ := run_written (q' := pr') atoms here forms
  refine ⟨front.map m.written, m.written first, more.map m.written, rb', held, path, ?_, ?_,
    (range_written atoms here).trans range, reach.written atoms before, forms', ?_⟩
  · simpa only [List.map_append, List.map_cons] using congrArg (List.map m.written) eq
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    exact (range_written atoms (before a' ha')).trans (no a' ha')
  · simpa only [List.map_cons, written_base, List.map_append, List.map_nil] using
      runSuffix_written (pr' := pr') atoms after cut

theorem RunPath.written {pr pr' : String} {m : PartMove} (atoms : HeldAtoms m.held)
    (is : ∀ a ∈ above, a.prod = "psuffix") (walk : RunPath pr x above) :
    RunPath pr' x (above.map m.written) := by
  induction walk with
  | plain no reach =>
    refine .plain ?_ (reach.written atoms is)
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (range_written atoms (is b hb)).trans (no b hb)
  | @part front first next more run i path prior start range forms index steps ih =>
    have here := is first (List.mem_append_right _ List.mem_cons_self)
    have rest : ∀ a ∈ next :: more, a.prod = "psuffix" :=
      fun a ha => is a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    obtain ⟨_, forms'⟩ := run_written (q' := pr') atoms here forms
    rw [List.map_append, List.map_cons, List.map_cons]
    exact .part (ih fun a ha => is a (List.mem_append_left _ ha)) (start.written atoms is)
      ((range_written atoms here).trans range) forms' (index.written atoms (rest next List.mem_cons_self))
      (steps.written atoms fun a ha => rest a (List.mem_cons_of_mem _ ha))

theorem selected_after (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (typed : (q, placeExpr p) ∈ typedExprs f)
    (hk : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest))
    (hb : (scopeAt f q).lookup x.text = some b) (start : RunStart p.prod x above s rest)
    {run : RunBorrow} (forms : runBorrow? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) = some run)
    {path' : SPath} (as : StepsAs rest path') : selectedTy sp rootTy pageTy f q p = some (reachedTy pageTy
      (sp.exprTy f q (borrowOf (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))))) true (anyOffset path')) := by
  obtain ⟨front, first, more, rb, held, path, eq, no, range, reach, initial, cut⟩ := start
  rw [eq] at hk
  have fit : Each Fit p :=
    ((typed_fit reads hf _ typed).kid (k := .node "atom" [p]) List.mem_cons_self).kid List.mem_cons_self
  have fs : Fit first := (fit.kid (k := first) (by
    rw [hk]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).self
  exact selected_suffix fs hk hb no range reach initial cut forms as

/-- The type of the borrow of a run that a place goes on from is a reference's. -/
theorem run_refers (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (typed : (q, placeExpr p) ∈ typedExprs f)
    (hk : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest))
    (range : hasNode s.kids "range_tail" = true)
    {run : RunBorrow} (forms : runBorrow? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) = some run)
    {ty : σ.Ty}
    (borrow : sp.exprTy f q (borrowOf (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s])))) = some ty) :
    (σ.referent ty).isSome = true := by
  obtain ⟨_, fit, le, he, all⟩ := typed_root reads hf _ typed
  obtain ⟨t1, _⟩ := run_typed fit le he hk (run_at_step (front := .node "pbase" [.leaf x] :: above) hk range)
  obtain ⟨_, _, h1, _⟩ := reads.types.runs f hf _ (all _ t1) run ty forms borrow
  rw [h1]
  rfl

/-- What the borrow of a run refers to has elements, and the setting takes the steps of a
place that goes on from the run, after the next subscript, from an element of it. -/
theorem run_steps (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (typed : (q, placeExpr p) ∈ typedExprs f)
    {above : List Tree} {s next : Tree} {more : List Tree}
    (hk : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: next :: more)) (hb : (scopeAt f q).lookup x.text = some b)
    (walk : RunPath p.prod x above) (range : hasNode s.kids "range_tail" = true) {run : RunBorrow}
    (forms : runBorrow? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) = some run) {i : String}
    (sub : StepAs next (.index i)) {ty : σ.Ty}
    (borrow : sp.exprTy f q (borrowOf (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s])))) = some ty) :
    ∃ t el, σ.referent ty = some t ∧ σ.element t = some el ∧ prm.key src next = none ∧ StepsSelect prm src σ el more := by
  have within := run_at_step (front := .node "pbase" [.leaf x] :: above) (rest := next :: more) hk range
  obtain ⟨s0, fit, le, he, all⟩ := typed_root reads hf _ typed
  have fp : Each Fit p :=
    ((trees_fit fit _ he).kid (k := .node "atom" [p]) List.mem_cons_self).kid List.mem_cons_self
  have fs : Fit s := (fp.kid (k := s) (by
    rw [hk]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).self
  obtain ⟨_, notRef⟩ := range_many fs range
  obtain ⟨t1, t2⟩ := run_typed fit le he hk within
  have borrowed := all _ t1
  have based := all _ (t2 run forms)
  have base : run.base = .node p.prod (.node "pbase" [.leaf x] :: above) := by
    rw [run_base forms]
    show Tree.node p.prod ((Tree.node "pbase" [.leaf x] :: above) ++ [s]).dropLast = _
    rw [List.dropLast_concat]
  obtain ⟨target, baseTy_, h1, h2, h3, h4, _⟩ := reads.types.runs f hf _ borrowed run ty forms borrow
  rw [base] at h2 based
  have agrees : ∀ v, selectedTy sp rootTy pageTy f q (.node p.prod (.node "pbase" [.leaf x] :: above)) =
      some v → v = some baseTy_ := by
    intro v selected
    have fixed := fixed_place (prm := prm) (sp := sp) (src := src) (rootTy := rootTy) (pageTy := pageTy) (f := f) q
      p.prod (.node "pbase" [.leaf x] :: above)
    cases hm : (measured? prm src (.node p.prod (.node "pbase" [.leaf x] :: above))).isSome with
    | true =>
      rw [hm, ite_eq_left rfl] at fixed
      obtain ⟨_, e, h⟩ := map.expr based fixed
      cases e
      rw [h2] at h
      cases h
      rw [h4, laws.int_no_element] at h3
      cases h3
    | false =>
      rw [hm, ite_eq_right (by decide)] at fixed
      have single : entriesBorrow? (prm.key src) (.node p.prod (.node "pbase" [.leaf x] :: above)) = none := by
        cases chosen : entriesBorrow? (prm.key src) (.node p.prod (.node "pbase" [.leaf x] :: above)) with
        | none => rfl
        | some r =>
          obtain ⟨m, _, _, _, last, _, key⟩ := entriesBorrow?_last chosen
          have last : (Tree.node "pbase" [.leaf x] :: above).getLast? = some m := last
          obtain ⟨init, cut⟩ := List.getLast?_eq_some_iff.1 last
          refine absurd key (reads.places.sets f hf _ typed p rfl init m s (next :: more) ?_)
          rw [hk, ← List.cons_append, cut, List.append_assoc] <;> rfl
      rw [sourcePlaceTy_plain single] at fixed
      obtain ⟨_, e, h⟩ := map.expr based (fixed.trans selected)
      rw [h2] at h
      cases h
      exact e
  -- The length, named so that the recursive call below still knows it.
  obtain ⟨size, hsize⟩ : ∃ n, n = above.length := ⟨_, rfl⟩
  have after : AfterElement prm src σ baseTy_ next more := by
    cases walk with
    | @plain _ held path _ reach =>
      have parts : placeParts f q (.node p.prod (.node "pbase" [.leaf x] :: above)) = some (b, held, anyOffset path) :=
        parts_below rfl hb reach
      -- The place's steps, below the referent its first one selects.
      obtain ⟨first, steps⟩ := cut_steps (rest := next :: more) notRef reach
      have placed := base_steps (f := f) (q := q) hk hb
      rw [first, steps] at placed
      obtain ⟨t0, ht0, sel⟩ := map.selects _ typed p rfl _ _ _ placed
      have ht0 : startTy (rootTy b) held = some t0 := ht0
      have reached := agrees _ (by unfold selectedTy; rw [parts])
      unfold reachedTy at reached
      rw [ht0, Option.bind_some] at reached
      exact after_range map.pages range sub _ path t0 baseTy_ sel reach.2 reached
    | @part front first k mid rb j path prior start ranged initial index steps =>
      have selected := selected_after (rootTy := rootTy) (pageTy := pageTy) reads hf based rfl hb start initial
        (path' := .index j :: path) ⟨index, steps⟩
      have reached := agrees _ selected
      unfold reachedTy startTy at reached
      rw [ite_eq_left rfl] at reached
      obtain ⟨t, ht, reached⟩ := Option.bind_eq_some_iff.1 reached
      obtain ⟨prevTy, previous, refers⟩ := Option.bind_eq_some_iff.1 ht
      have full : p.kids = .node "pbase" [.leaf x] :: (front ++ first :: k :: (mid ++ s :: next :: more)) := by
        rw [hk, List.append_assoc] <;> rfl
      have shorter : size = front.length + (mid.length + 2) := by
        simp only [List.length_append, List.length_cons] at hsize
        omega
      obtain ⟨t', el', ref', element, _, sel⟩ :=
        run_steps reads laws hf map typed full hb prior ranged initial index previous
      rw [refers] at ref'
      cases ref'
      rw [reached_index pageTy element] at reached
      exact after_range map.pages range sub mid path el' baseTy_ sel steps reached
  obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 h3
  exact ⟨target, el, h1, hel, after el (h4.symm.trans hel)⟩
termination_by above.length
decreasing_by
  all_goals first
    | omega
    | (simp only [List.length_append, List.length_cons]; omega)

/-- Below a run, the steps after the next subscript start from an element of what
the run's borrow refers to, and the path after its first offset reaches there the
type the whole path does. -/
theorem run_element (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (typed : (q, placeExpr p) ∈ typedExprs f)
    (hk : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest)) (hb : (scopeAt f q).lookup x.text = some b)
    (walk : RunPath p.prod x above) (range : hasNode s.kids "range_tail" = true)
    {path' : SPath} {run : RunBorrow}
    (forms : runBorrow? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) = some run)
    (as : StepsAs rest path') (offset : State.startsAtOffset path' = true) {ty t u : σ.Ty}
    (borrow : sp.exprTy f q (borrowOf (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s])))) = some ty)
    (refers : σ.referent ty = some t) (hu : pathTy σ t path' = some u) :
    Fit s ∧ ∃ next more i path2 el, rest = next :: more ∧ path' = .index i :: path2 ∧ StepAs next (.index i) ∧
      StepsAs more path2 ∧ σ.element t = some el ∧ prm.key src next = none ∧ StepsSelect prm src σ el more ∧ pathTy σ el path2 = some u := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, fit, _, he, _⟩ := typed_root reads hf _ typed
    have fp : Each Fit p :=
      ((trees_fit fit _ he).kid (k := .node "atom" [p]) List.mem_cons_self).kid List.mem_cons_self
    exact (fp.kid (k := s) (by
      rw [hk]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).self
  · obtain ⟨i, path2, rfl⟩ := starts_index offset
    cases rest with
    | nil => exact False.elim as
    | cons next rest2 =>
      obtain ⟨sub, as2⟩ := as
      obtain ⟨target, el, h1, hel, key, after⟩ := run_steps reads laws hf map typed hk hb walk range forms sub borrow
      rw [refers] at h1
      cases h1
      have below : pathTy σ el path2 = some u := by
        simpa only [pathTy, hel, Option.bind_some] using hu
      exact ⟨next, rest2, i, path2, el, rfl, rfl, sub, as2, hel, key, after, below⟩

/-- The last of a list is the last of what stands after one of its elements. -/
theorem last_after {α : Type} (a : α) (l : List α) (b c : α) (more : List α) :
    (a :: (l ++ b :: c :: more)).getLast? = (c :: more).getLast? := by
  have parts : a :: (l ++ b :: c :: more) = (a :: (l ++ [b])) ++ (c :: more) := by simp
  have some_ : (c :: more).getLast? = some (more.getLast?.getD c) := List.getLast?_cons
  rw [parts, List.getLast?_append, some_]
  rfl

/-- The source gives a place that goes on from a run the type its path reaches
from what the run's borrow refers to, and the place ends in no subscript by a key
set. -/
theorem selected_run (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (typed : (q, placeExpr p) ∈ typedExprs f)
    (hk : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest)) (hb : (scopeAt f q).lookup x.text = some b)
    (start : RunStart p.prod x above s rest) (walk : RunPath p.prod x above) (range : hasNode s.kids "range_tail" = true)
    {path' : SPath} {run : RunBorrow}
    (forms : runBorrow? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) = some run)
    (as : StepsAs rest path') (offset : State.startsAtOffset path' = true) {ty t u : σ.Ty}
    (borrow : sp.exprTy f q (borrowOf (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s])))) = some ty)
    (refers : σ.referent ty = some t) (hu : pathTy σ t path' = some u) :
    entriesBorrow? (prm.key src) p = none ∧ selectedTy sp rootTy pageTy f q p = some (some u) := by
  obtain ⟨_, next, more, i, path2, el, rfl, rfl, sub, as2, hel, key, sel, below⟩ :=
    run_element reads laws hf map typed hk hb walk range forms as offset borrow refers hu
  refine ⟨?_, ?_⟩
  · cases chosen : entriesBorrow? (prm.key src) p with
    | none => rfl
    | some r =>
      obtain ⟨m, o, a, c, last, kids, set⟩ := entriesBorrow?_last chosen
      rw [hk] at last
      cases more with
      | nil =>
        have is : next = m := Option.some.inj ((last_after _ above s next []).symm.trans last)
        rw [is, set] at key
        cases key
      | cons a more =>
        exact absurd below (keyed_untyped kids set sel as2
          (List.getLast?_cons_cons.symm.trans ((last_after _ above s next (a :: more)).symm.trans last)))
  have goes : reachedPath pageTy t (anyOffset (.index i :: path2)) = some u := by
    rw [reached_index pageTy hel]
    exact reached_of_path pageTy sel as2 below
  rw [selected_after reads hf typed hk hb start forms (path' := .index i :: path2) ⟨sub, as2⟩]
  show some ((startTy (sp.exprTy f q _) true).bind fun t => reachedPath pageTy t _) = _
  rw [borrow]
  show some ((σ.referent ty).bind fun t => reachedPath pageTy t _) = _
  rw [refers, Option.bind_some, goes]

/-- The setting's fields reach no type along a place that ends in a measure, so
such a place has every type its path reaches. -/
theorem measured_place (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (typed : (q, placeExpr p) ∈ typedExprs f)
    (measured : (measured? prm src p).isSome = true) {rd : ActReads σ} {B : String → Option σ.Ty}
    (names : ∀ y, B y = ((scopeAt f q).lookup y).bind rootTy) (scope : ∀ y, rd.names.lookup y = (scopeAt f q).lookup y)
    (types : ∀ e, rd.exprTy e = sp.exprTy f q e) (o : Option σ.Ty) : PlaceTyped rd B p o := by
  obtain ⟨m, k, g, how, last, kids, word⟩ := measured_last measured
  constructor
  · intro x steps held path t u hk below ht hu
    exfalso
    rw [names] at ht
    cases hb : (scopeAt f q).lookup x.text with
    | none =>
      rw [hb] at ht
      cases held <;> cases ht
    | some b =>
      rw [hb] at ht
      have base := base_steps (f := f) (q := q) hk hb
      rw [below.1] at base
      obtain ⟨t', ht', sel⟩ := map.selects _ typed p rfl _ _ _ base
      have ht' : startTy (rootTy b) held = some t' := ht'
      have ht : startTy (rootTy b) held = some t := ht
      rw [ht] at ht'
      rw [← Option.some.inj ht'] at sel
      have last := last_below hk below last (fun t h => by rw [kids] at h; cases h)
      rw [below.1] at last
      exact measured_untyped kids word sel below.2 last hu
  · intro x above s rest run path' ty t u hk _ walk range named forms as offset borrow refers hu
    exfalso
    rw [scope] at named
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 named
    rw [types] at borrow
    obtain ⟨_, next, more, i, path2, el, rfl, rfl, sub, as2, _, _, sel, below⟩ :=
      run_element reads laws hf map typed hk hb walk range forms as offset borrow refers hu
    refine measured_untyped kids word sel as2 ?_ below
    rw [hk] at last
    cases more with
    | nil =>
      have is : next = m := Option.some.inj ((last_after _ above s next []).symm.trans last)
      obtain ⟨_, _, _, hn⟩ := index_kids sub
      rw [is, kids] at hn
      cases hn
    | cons a more => exact List.getLast?_cons_cons.symm.trans ((last_after _ above s next (a :: more)).symm.trans last)

end Place

/-! ## The trees of a walk -/

/-- What a walk reads names and types by, at the position `q`: the scope there
under the bindings of the held values, and the type of the tree the source
wrote. A moved part has the type it has as a place that is read. -/
structure WalkReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (q : SPos)
    (m : PartMove) (rd : ActReads σ) : Prop where
  names : ∀ x, rd.names.lookup x = (m.names q ++ scopeAt f q).lookup x
  exprs : ∀ e, rd.exprTy e = sp.exprTy f q (m.written e)
  lits : rd.litTy = sp.litTy
  measure : rd.measure = measured? prm src
  atoms : HeldAtoms m.held
  same : ∀ x a, m.held.lookup x = some a → (q, atomExpr a) ∈ typedExprs f →
    sp.exprTy f q (atomExpr a) = sp.exprTy f q (atomExpr (heldAtom a))

/-- The type of a name of a walk: a held value's, or its binding's. -/
def nameTy (sp : SourceStateParams σ) (f : SourceFn) (q : SPos) (m : PartMove) (rootTy : String → Option σ.Ty)
    (x : String) : Option σ.Ty :=
  match m.held.lookup x with
  | some a => operandTy sp f q (heldAtom a)
  | none => ((scopeAt f q).lookup x).bind rootTy

variable {q : SPos} {m : PartMove} {rd : ActReads σ}

theorem not_held (atoms : HeldAtoms m.held) {x : String} (h : x.toList.head? ≠ some '#') : m.held.lookup x = none := by
  cases e : m.held.lookup x with
  | none => rfl
  | some a => exact absurd (atoms _ (mem_of_lookup _ e)).1 h

theorem lookup_append {β : Type} {x : String} : ∀ l r : List (String × β),
    (l ++ r).lookup x = (l.lookup x).or (r.lookup x)
  | [], r => rfl
  | (k, c) :: l, r => by
    rw [List.cons_append, List.lookup_cons, List.lookup_cons]
    cases x == k with
    | true => rfl
    | false => exact lookup_append l r

theorem lookup_names (q : SPos) (x : String) : ∀ l : List (String × Tree),
    (l.map fun (y, _) => (y, binderName y q)).lookup x = (l.lookup x).map fun _ => binderName x q
  | [] => rfl
  | (k, c) :: l => by
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    cases h : x == k with
    | true =>
      rw [eq_of_beq h]
      rfl
    | false => exact lookup_names q x l

theorem lookup_saved_names (index : Option Nat) (q : SPos) (x : String) : ∀ l : List (String × Tree),
    (l.map fun (y, _) => (y, binderName (saveKey index y) q)).lookup x = (l.lookup x).map fun _ => binderName (saveKey index x) q
  | [] => rfl
  | (k, c) :: l => by
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    cases h : x == k with
    | true =>
      rw [eq_of_beq h]
      rfl
    | false => exact lookup_saved_names index q x l

theorem nameTy_scope {x : String} (h : m.held.lookup x = none) :
    nameTy sp f q m rootTy x = ((scopeAt f q).lookup x).bind rootTy := by
  unfold nameTy
  rw [h] <;> rfl

/-- What a walk reads names and types by, where `B` gives the types of its
names: a held value's, where `B` has one, is that of the atom the source wrote
for it. -/
structure WalkTypes (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (q : SPos)
    (m : PartMove) (rd : ActReads σ) (rootTy : String → Option σ.Ty) (B : String → Option σ.Ty) : Prop where
  names : ∃ index, ∀ x, rd.names.lookup x = (m.savedNames q index ++ scopeAt f q).lookup x
  exprs : ∀ e, rd.exprTy e = sp.exprTy f q (m.written e)
  lits : rd.litTy = sp.litTy
  measure : rd.measure = measured? prm src
  atoms : HeldAtoms m.held
  free : ∀ x, m.held.lookup x = none → B x = ((scopeAt f q).lookup x).bind rootTy
  held : ∀ x a, m.held.lookup x = some a → (q, atomExpr a) ∈ typedExprs f → ∀ t, B x = some t →
    sp.exprTy f q (atomExpr a) = some t

theorem WalkReads.types (w : WalkReads prm sp src f q m rd) :
    WalkTypes prm sp src f q m rd rootTy (nameTy sp f q m rootTy) where
  names := ⟨none, w.names⟩
  exprs := w.exprs
  lits := w.lits
  measure := w.measure
  atoms := w.atoms
  free _ h := nameTy_scope h
  held x a h mem t ht := by
    unfold nameTy at ht
    rw [h] at ht
    exact (w.same x a h mem).trans ht

variable {B : String → Option σ.Ty}

/-- A name no part move holds a value by is looked up in the scope. -/
theorem WalkTypes.scope (w : WalkTypes prm sp src f q m rd rootTy B) {x : String} (h : m.held.lookup x = none) :
    rd.names.lookup x = (scopeAt f q).lookup x := by
  obtain ⟨index, names⟩ := w.names
  rw [names, lookup_append]
  unfold PartMove.savedNames
  rw [lookup_saved_names, h] <;> rfl

section Walk

variable (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
  (map : MapRead prm sp src f rootTy pageTy) (w : WalkTypes prm sp src f q m rd rootTy B)
include reads laws hf map w

/-- A place whose written tree the reading types, in an expression typed as
that place, has the type its path reaches. -/
theorem place_typed {p e : Tree} (mem : (q, e) ∈ typedExprs f)
    (own : ∀ x steps, p.kids = .node "pbase" [.leaf x] :: steps → (q, placeExpr (m.written p)) ∈ typedExprs f)
    (fixed : ∀ x steps, p.kids = .node "pbase" [.leaf x] :: steps →
      entriesBorrow? (prm.key src) (m.written p) = none →
      fixedType prm sp src rootTy pageTy f q e = selectedTy sp rootTy pageTy f q (m.written p)) :
    PlaceTyped rd B p (sp.exprTy f q e) := by
  have fit : ∀ x steps, p.kids = .node "pbase" [.leaf x] :: steps → Each Fit (m.written p) := fun x steps hk =>
    ((typed_fit reads hf _ (own x steps hk)).kid (k := .node "atom" [m.written p]) List.mem_cons_self).kid
      List.mem_cons_self
  have ends : ∀ {u : σ.Ty} x steps, p.kids = .node "pbase" [.leaf x] :: steps →
      entriesBorrow? (prm.key src) (m.written p) = none ∧
        selectedTy sp rootTy pageTy f q (m.written p) = some (some u) → sp.exprTy f q e = some u := fun x steps hk h => by
    obtain ⟨_, e, h⟩ := map.expr mem ((fixed x steps hk h.1).trans h.2)
    cases e
    exact h
  constructor
  · intro x steps held path t u hk below ht hu
    obtain ⟨_, is, shape, word⟩ := place_shape w.atoms (fit x steps hk) hk
    have free := not_held w.atoms word
    rw [w.free _ free] at ht
    refine ends x steps hk ?_
    cases hb : (scopeAt f q).lookup x.text with
    | none =>
      rw [hb] at ht
      cases held <;> cases ht
    | some b =>
      rw [hb] at ht
      exact selected_below (map.selects _ (own x steps hk) _ rfl) (by rw [shape] <;> rfl) hb
        (below.written w.atoms is) ht hu
  · intro x above s rest run path' ty t u hk start walk range named forms as offset borrow refers hu
    obtain ⟨whole, is, shape, word⟩ := place_shape w.atoms (fit _ _ hk) hk
    have free := not_held w.atoms word
    rw [w.scope free] at named
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 named
    refine ends _ _ hk ?_
    have isRun : s.prod = "psuffix" := is s (List.mem_append_right _ List.mem_cons_self)
    have isRest : ∀ a ∈ rest, a.prod = "psuffix" := fun a ha =>
      is a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    have prod : p.prod = "place" := by rw [whole]; rfl
    have prod' : (m.written p).prod = "place" := by rw [shape]; rfl
    rw [prod] at forms borrow
    obtain ⟨run', forms'⟩ := run_written (q' := "place") w.atoms isRun forms
    have formed : m.written (.node "place" (.node "pbase" [.leaf x] :: (above ++ [s]))) =
        .node "place" (.node "pbase" [.leaf x] :: (above.map m.written ++ [m.written s])) := by
      rw [written_node (p := "place") (by decide) (by decide), List.map_cons, written_base, List.map_append] <;> rfl
    refine selected_run reads laws hf map (own _ _ hk) (s := m.written s) (rest := rest.map m.written)
      (above := above.map m.written) (by rw [shape, List.map_append] <;> rfl) hb ?_ ?_
      ((range_written w.atoms isRun).trans range) (by rw [prod']; exact forms')
      (StepsAs.written w.atoms isRest as) offset ?_ refers hu
    · exact start.written w.atoms is
    · exact walk.written w.atoms (fun a ha => is a (List.mem_append_left _ ha))
    · rw [w.exprs, written_borrow, formed] at borrow
      rw [prod']
      exact borrow

/-- A place the source types is typed as it, one that ends in a measure among
them. -/
theorem written_place (none_ : ∀ t : Tree, m.written t = t) (held : m.held = []) {p : Tree} (is : p.prod = "place")
    (mem : (q, placeExpr p) ∈ typedExprs f) :
    PlaceTyped rd B p (sp.exprTy f q (placeExpr p)) := by
  have free : ∀ y, m.held.lookup y = none := fun y => by rw [held]; rfl
  cases measured : (measured? prm src p).isSome with
  | true =>
    exact measured_place reads laws hf map mem measured (fun y => w.free y (free y)) (fun y => w.scope (free y))
      (fun e => (w.exprs e).trans (by rw [none_])) _
  | false =>
    refine place_typed reads laws hf map w mem (fun _ _ _ => by rw [none_]; exact mem) fun _ _ _ single => ?_
    rw [none_] at single ⊢
    cases p with
    | leaf _ => exact absurd (show "" = "place" from is) (by decide)
    | node pr ks => rw [fixed_place, measured, ite_eq_right (by decide), sourcePlaceTy_plain single]

omit laws map w in
/-- The place a typed `move` consumes is typed as one that is read. -/
theorem move_place {word x : Tok} {p : Tree} {steps : List Tree}
    (mem : (q, atomExpr (.node "atom" [.leaf word, p])) ∈ typedExprs f)
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) : (q, placeExpr p) ∈ typedExprs f := by
  obtain ⟨s, fit, le, he, all⟩ := typed_root reads hf _ mem
  refine all _ ?_
  have here : ∀ {n : Tree}, n ∈ ownNodes true ((s.tokens.length + 1) * 128) s → n = .node "atom" [.leaf word, p] →
      placeExpr p ∈ typedTrees s := fun hn e => by
    subst e
    obtain ⟨own, is⟩ := List.mem_filter.1 (atom_place fit le hn (List.mem_cons_of_mem _ List.mem_cons_self) hk)
    exact Listed.trees_place own (eq_of_beq is)
  have never : ∀ {a : Tree}, placeExpr a ≠ atomExpr (.node "atom" [.leaf word, p]) := fun e => by
    unfold placeExpr atomExpr at e
    injection e with _ e
    injection e with e _
    injection e with _ e
    cases e
  rcases typedTrees_cases he with he | extra
  case inr =>
    obtain ⟨_, eq, _, _, _⟩ := extra
    cases eq
  unfold sourceTrees statementParts at he
  dsimp only at he
  simp only [List.mem_append] at he
  rcases he with (((he | he) | he) | he) | he
  · exact here (own_child le (List.mem_filter.1 he).1 (y := .node "atom" [.leaf word, p]) List.mem_cons_self
      (live_of (.inr (.inl rfl))) (apart_of (.inr (.inl rfl)))) rfl
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 he
    unfold atomExpr at e
    injection e with _ e
    injection e with e _
    exact here (List.mem_filter.1 hn).1 e
  · obtain ⟨_, _, e⟩ := List.mem_map.1 he
    exact absurd e never
  · obtain ⟨_, _, e⟩ := List.mem_map.1 he
    unfold borrowOf atomExpr at e
    injection e with _ e
    injection e with e _
    injection e with _ e
    cases e
  · obtain ⟨_, _, hr⟩ := List.mem_filterMap.1 he
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hr
    exact absurd e never

/-- The equations of an atom whose written tree the reading types. -/
theorem atom_typed {ak : List Tree} (mem : (q, atomExpr (m.written (.node "atom" ak))) ∈ typedExprs f) :
    AtomTyped rd B (.node "atom" ak) := by
  have reading : rd.exprTy (atomExpr (.node "atom" ak)) = sp.exprTy f q (atomExpr (m.written (.node "atom" ak))) := by
    rw [w.exprs, written_expr]
  -- A held binding read or moved whole has the type of the atom it holds.
  have slot : ∀ (t : Tok) a, m.held.lookup t.text = some a → (q, atomExpr a) ∈ typedExprs f →
      PlaceTyped rd B (.node "place" [.node "pbase" [.leaf t]]) (sp.exprTy f q (atomExpr a)) := by
    intro t a held mem
    constructor
    · intro x' steps held' path t' u hk below ht hu
      have named : x' = t := by
        have h := (List.cons.inj hk).1
        cases h
        rfl
      have none_ : steps = [] := (List.cons.inj hk).2.symm
      rw [named] at ht
      rw [none_] at below
      obtain ⟨first, as⟩ := below
      have first : false = held' := first
      subst first
      cases path with
      | nil =>
        have ht : B t.text = some t' := ht
        have hu : some t' = some u := hu
        exact (w.held t.text a held mem t' ht).trans hu
      | cons _ _ => exact False.elim as
    · intro x' above s rest _ _ _ _ _ hk
      have hk : [] = above ++ s :: rest := (List.cons.inj hk).2
      cases above <;> cases hk
  constructor
  · intro t v hk hv
    have hk : ak = [.leaf t] := hk
    subst hk
    rw [reading, w.lits]
    rw [written_single _ (fun _ e => by cases e), written_leaf] at mem ⊢
    obtain ⟨_, e, h⟩ := map.expr mem (fixed_literal q hv)
    rw [e, h]
  · intro word p hk
    have hk : ak = [.leaf word, p] := hk
    subst hk
    rw [reading]
    have source : m.written (.node "atom" [.leaf word, p]) = .node "atom" [.leaf word, m.written p] →
        PlaceTyped rd B p
          (sp.exprTy f q (atomExpr (m.written (.node "atom" [.leaf word, p])))) := fun e => by
      rw [e] at mem ⊢
      refine place_typed reads laws hf map w mem (fun x steps hk => ?_) fun _ _ _ single =>
        (fixed_move q _ _).trans (sourcePlaceTy_plain single)
      obtain ⟨steps', hk'⟩ : ∃ steps', (m.written p).kids = .node "pbase" [.leaf x] :: steps' := by
        cases p with
        | leaf _ => cases hk
        | node pr l =>
          have hk : l = .node "pbase" [.leaf x] :: steps := hk
          subst hk
          by_cases callee : pr = "callee"
          · subst callee
            rw [written_callee]
            exact ⟨_, rfl⟩
          · have whole : movedWhole? pr (.node "pbase" [.leaf x] :: steps) = none :=
              not_whole (fun _ _ e => by cases e) fun _ e => node_apart (by decide) (List.cons.inj e).1
            rw [written_kept whole callee, List.map_cons, written_base]
            exact ⟨_, rfl⟩
      exact move_place reads hf mem hk'
    cases hw : movedWhole? "atom" [.leaf word, p] with
    | none =>
      refine source ?_
      rw [written_kept hw (by decide), List.map_cons, written_leaf] <;> rfl
    | some x =>
      obtain ⟨_, _, t, e, name⟩ := moved_two hw
      cases e
      cases held : m.held.lookup x with
      | none =>
        refine source ?_
        rw [written_unheld hw held, written_one (p := "place") _ (by decide) (by decide), written_base]
      | some a =>
        rw [written_held hw held] at mem ⊢
        exact slot t a (by rw [name]; exact held) mem
  · intro p hk hm
    have hk : ak = [p] := hk
    subst hk
    rw [w.measure] at hm
    have long : ∀ t, p ≠ .node "place" [.node "pbase" [.leaf t]] := fun t e => by
      rw [e] at hm
      cases hm
    obtain ⟨pr, ks, rfl, hm⟩ := measured_words (m := m) hm
    rw [reading]
    rw [written_single _ long] at mem ⊢
    cases hp : m.written (.node pr ks) with
    | leaf _ =>
      rw [hp] at hm
      cases hm
    | node pr' ks' =>
      rw [hp] at hm mem
      have fixed := fixed_place (prm := prm) (sp := sp) (src := src) (rootTy := rootTy) (pageTy := pageTy) (f := f) q
        pr' ks'
      rw [hm, ite_eq_left rfl] at fixed
      obtain ⟨_, e, h⟩ := map.expr mem fixed
      cases e
      exact h
  · intro p hk hm
    have hk : ak = [p] := hk
    subst hk
    rw [w.measure] at hm
    rw [reading]
    rcases written_read (m := m) p with same | ⟨t, a, e, held, same⟩
    case inr =>
      rw [same] at mem ⊢
      rw [e]
      exact slot t a held mem
    rw [same] at mem ⊢
    refine place_typed reads laws hf map w mem (fun _ _ _ => mem) fun x steps hk single => ?_
    have fit : Each Fit (m.written p) :=
      ((typed_fit reads hf _ mem).kid (k := .node "atom" [m.written p]) List.mem_cons_self).kid List.mem_cons_self
    obtain ⟨whole, is, shape, _⟩ := place_shape w.atoms fit hk
    rw [whole] at hm
    have none_ := measured_none w.atoms is hm
    rw [shape] at single ⊢
    refine (fixed_place q _ _).trans ?_
    rw [none_]
    exact sourcePlaceTy_plain single

omit reads laws hf map w in
theorem typed_prod : ∀ x ∈ typedExprs f, x.2.prod = "expr" := by
  intro x hx
  have trees : ∀ s, ∀ e ∈ typedTrees s, e.prod = "expr" := fun s e he => by
    rcases typedTrees_cases he with he | extra
    case inr =>
      obtain ⟨_, eq, _, _, _⟩ := extra
      rw [eq]; rfl
    unfold sourceTrees statementParts at he
    dsimp only at he
    simp only [List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact eq_of_beq (List.mem_filter.1 he).2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      rfl
    · obtain ⟨_, _, hr⟩ := List.mem_filterMap.1 he
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hr
      rfl
  unfold typedExprs at hx
  obtain ⟨⟨pos, s⟩, _, hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact trees _ e he
  · obtain ⟨g, _, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact trees _ e he

omit reads laws hf map w in
theorem callee_written (atoms : HeldAtoms m.held) : ∀ ck : List Tree,
    (ck.map m.written).find? (·.prod == "callee") = ck.find? (·.prod == "callee")
  | [] => rfl
  | k :: ck => by
    have ih := callee_written atoms ck
    rw [List.map_cons, List.find?_cons, List.find?_cons, written_prod atoms, ih]
    cases h : k.prod == "callee" with
    | false => rfl
    | true =>
      cases k with
      | leaf _ => cases h
      | node p ks =>
        have h : p = "callee" := eq_of_beq h
        subst h
        rw [written_callee]

omit reads laws hf map w in
/-- The callee is the same tree in both, so it resolves alike. -/
theorem resolve_written (atoms : HeldAtoms m.held) (ck : List Tree) :
    resolveCall prm src (.node "call" (ck.map m.written)) = resolveCall prm src (.node "call" ck) := by
  have found : (Tree.node "call" (ck.map m.written)).kids.find? (·.prod == "callee") =
      (Tree.node "call" ck).kids.find? (·.prod == "callee") := callee_written atoms ck
  unfold resolveCall
  rw [found]

omit reads laws hf map w in
theorem instance_written (atoms : HeldAtoms m.held) (caller : String) (ck : List Tree) :
    instanceAt prm caller (.node "call" (ck.map m.written)) = instanceAt prm caller (.node "call" ck) := by
  have found : (Tree.node "call" (ck.map m.written)).kids.find? (·.prod == "callee") =
      (Tree.node "call" ck).kids.find? (·.prod == "callee") := callee_written atoms ck
  unfold instanceAt
  rw [found]

omit reads laws hf map w in
theorem called_written (atoms : HeldAtoms m.held) {caller : String} (ck : List Tree) :
    calledDecl prm sp src caller (.node "call" (ck.map m.written)) = calledDecl prm sp src caller (.node "call" ck) := by
  unfold calledDecl
  rw [resolve_written atoms, instance_written atoms]

omit reads laws hf map w in
/-- The names of the results of a call, by what its callee resolves to. -/
theorem results_shape (caller : String) (ck : List Tree) :
    listResults prm sp src caller (.node "expr" [.node "call" ck]) =
      if (hasLeaf ck "musttail" || hasLeaf ck "spawn") = true then none
      else match resolveCall prm src (.node "call" ck) with
        | .function name => (src.fn? name).map (·.results)
        | .external _ => (instanceAt prm caller (.node "call" ck)).bind fun t =>
            (sp.declared t.name).map fun d => d.ctx.results.map (·.1)
        | _ => none := by
  have own : callOf prm src (.node "expr" [.node "call" ck]) =
      if (hasLeaf ck "musttail" || hasLeaf ck "spawn") = true then none
      else match resolveCall prm src (.node "call" ck) with
        | .function name => (src.fn? name).map fun g =>
            (g, ((callArgs ck).zip g.params).map fun ((n, a), p) => (n.getD p, a))
        | _ => none := rfl
  have other : instanceOf? prm src caller none (.node "expr" [.node "call" ck]) =
      if (hasLeaf ck "musttail" || hasLeaf ck "spawn") = true then none
      else match resolveCall prm src (.node "call" ck) with
        | .external _ => (instanceAt prm caller (.node "call" ck)).map fun t => (t, (callArgs ck).map (·.2))
        | _ => none := by
    have marks : (["musttail", "spawn"].any fun m => hasLeaf ck m != ((none : Option String) == some m)) =
        (hasLeaf ck "musttail" || hasLeaf ck "spawn") := by simp
    rw [← marks]
    rfl
  unfold listResults
  rw [own, other]
  by_cases marks : (hasLeaf ck "musttail" || hasLeaf ck "spawn") = true
  · rw [ite_eq_left marks, ite_eq_left marks, ite_eq_left marks]
    rfl
  · rw [ite_eq_right marks, ite_eq_right marks, ite_eq_right marks]
    cases resolveCall prm src (.node "call" ck) with
    | function name =>
      dsimp only
      cases src.fn? name <;> rfl
    | external name => cases instanceAt prm caller (.node "call" ck) <;> rfl
    | _ => rfl

/-- The equations of an expression whose written tree the reading types. -/
theorem expr_typed {e : Tree} (mem : (q, m.written e) ∈ typedExprs f) :
    ExprTyped prm src rd B e := by
  have prod : e.prod = "expr" := (written_prod w.atoms e).symm.trans (typed_prod _ mem)
  have node : ∀ {ks : List Tree}, e.kids = ks → e = .node "expr" ks := fun hk => by
    cases e with
    | leaf _ => exact absurd prod (by simp [Tree.prod])
    | node _ _ =>
      cases hk
      cases prod
      rfl
  refine ⟨prod, fun ak hk => ?_, fun row rest hk => ?_, fun ck hk hc => ?_⟩
  · have shape := node hk
    subst shape
    refine atom_typed reads laws hf map w ?_
    rwa [← written_expr]
  · have shape := node hk
    subst shape
    rw [w.exprs]
    have e : m.written (.node "expr" [.node "truth_apply" (row :: rest)]) =
        .node "expr" [.node "truth_apply" ((row :: rest).map m.written)] := by
      rw [written_one (p := "expr") _ (by decide) (by decide),
        written_node (p := "truth_apply") (by decide) (by decide)]
    rw [e] at mem ⊢
    obtain ⟨_, e, h⟩ := map.expr mem (fixed_truth q _)
    cases e
    exact h
  · have shape := node hk
    subst shape
    rw [w.exprs, w.lits]
    have e : m.written (.node "expr" [.node "call" ck]) = .node "expr" [.node "call" (ck.map m.written)] := by
      rw [written_one (p := "expr") _ (by decide) (by decide), written_node (p := "call") (by decide) (by decide)]
    rw [e] at mem ⊢
    have same : resolveCall prm src (.node "call" (ck.map m.written)) = .exchange :=
      (resolve_written w.atoms ck).trans hc
    obtain ⟨_, e, h⟩ := map.expr mem (fixed_exchange q same)
    rw [e, h]

/-- The reading gives an expression whose written tree it types and that has
acts a type, and its acts leave its name a value of that type, where the roots
have the types of the bindings. -/
theorem walk_typed {e : Tree} (mem : (q, m.written e) ∈ typedExprs f) {fuel : Nat} {name x : String}
    {acts : List (Act σ)} (h : exprActs prm sp src rd σ.truth fuel name e = some (acts, x)) {st : State σ} (wf : WF st)
    (hf' : st.actsFormed acts = true) (rooted : Rooted rd B st) :
    ∃ t, rd.exprTy e = some t ∧ (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some t := by
  obtain ⟨u, value, typed⟩ := expr_value laws h wf hf' rooted (expr_typed reads laws hf map w mem)
  exact ⟨u, typed, value⟩

end Walk

end Kernel.DescribeProof.RootTypes
