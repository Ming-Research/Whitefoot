module

public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Expressions.PlaceSteps
public import Whitefoot.DescribeProof.Expressions.RunsFormed

/-!
# The steps of a walked place, from the type of its root (part L8, #2200)

The setting takes the steps of each place the source writes as the rows do, from the
type the source gives the place's binding (`PlacesRead.places`). On an edge the
binding's root has that type (`RootsTyped`). So the setting takes the steps of a place a
statement walks from the type of the root's version (`OnEdge.root_selects`).

A statement's second row walks trees over held values. Their fields and payload fields
are the source's own words, and a subscript's step differs from the source's in the atom
in its brackets (`TakesPart.written`). The rows look a subscript's cell up by the step
itself, and the reading gives both steps one cell (`PlacesRead.heldCells`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.RootTypes StateProof

variable {prm : RowParams} {src : Source} {idx : String → Option Int} {m : PartMove}

theorem TakesPart.written (atoms : HeldAtoms m.held) {w : Owned} {s : Tree} {step : SStep} {p : Path}
    (cell_ : prm.subscript src (m.written s) = prm.subscript src s) (is : s.prod = "psuffix")
    (row : TakesPart prm src idx w s step p) :
    TakesPart prm src idx w (m.written s) step p := by
  cases step with
  | field f =>
    have own : m.written s = s := by
      obtain ⟨_, _, _, kids, _⟩ := row
      refine written_words fun k mem => ?_
      rw [kids] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact ⟨_, rfl⟩
    rw [own]
    exact row
  | payload v f =>
    have own : m.written s = s := by
      obtain ⟨_, _, _, _, _, kids, _⟩ := row
      refine written_words fun k mem => ?_
      rw [kids] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    rw [own]
    exact row
  | index x =>
    obtain ⟨o, pr, ks, more, sub, z, h, c, kids, wild, plain, cell, rest⟩ := row
    have shape : (m.written s).kids = .leaf o :: m.written (.node pr ks) :: more.map m.written := by
      rw [suffix_kids is, kids, List.map_cons, List.map_cons, written_leaf]
    cases inner : m.written (.node pr ks) with
    | leaf t => cases written_word atoms inner
    | node pr' ks' =>
      rw [inner] at shape
      refine ⟨o, pr', ks', more.map m.written, sub, z, h, c, shape, ?_, (range_written atoms is).trans plain,
        cell_.trans cell, rest⟩
      unfold wildStep at wild ⊢
      rw [kids] at wild
      rw [shape]
      exact wild

end FormsProof

namespace DescribeProof

open RootTypes StateProof StateProof.Extend FormsProof

/-! ## The scope of a walk -/

section Scope

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn}

/-- A walk of a statement reads the trees the source wrote over a part move's held
atoms. A name the source writes has the root the source gives it at the walk's position:
a binding of the function, or a constant's, of which the walk knows no referent. -/
theorem reading_scope (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) {pt : SourcePt} {tree : Tree}
    {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) :
    ∃ mv : PartMove, HeldAtoms mv.held ∧ written = mv.written ∧
      (∀ x r, x.toList.head? ≠ some '#' → rd.base x = some r →
        sourceRoot fn q x = r ∧ (r ∈ bindingRoots fn ∨
          ∃ c, usesConstant σ prm source fn c = true ∧ r = State.constRootName c ∧ rd.referent r = none)) := by
  have W := words reads hf
  have constant : ∀ {x r : String} {p : SPos}, (scopeAt fn p).lookup x = none →
      usesConstant σ prm source fn x = true → r = State.constRootName x →
      (referentAt fn pt.pos (State.constRootName x) = none → rd.referent r = none) →
      sourceRoot fn p x = r ∧ (r ∈ bindingRoots fn ∨
        ∃ c, usesConstant σ prm source fn c = true ∧ r = State.constRootName c ∧ rd.referent r = none) :=
    fun none_ used is none' =>
      ⟨(sourceRoot_constant none_).trans is.symm, .inr ⟨_, used, is, none' (constant_referent W (constant_free used))⟩⟩
  unfold rowReads at listed
  split at listed
  · cases listed
  · next s0 hs =>
    have here : pt.pos ∈ fnPositions fn := mem_bodyPositions hs
    have own : id = (PartMove.mk [] [] s0).written := funext fun e => (written_none rfl e).symm
    dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      refine ⟨⟨[], [], s0⟩, .nil, own, fun x r _ base => ?_⟩
      rcases ActReads.base_cases base with scope | ⟨none_, used, rfl⟩
      · exact ⟨sourceRoot_scope scope, .inl (scope_root here scope)⟩
      · exact constant none_ used rfl id
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, hm, is⟩ := List.mem_map.1 listed
        cases is
        have all := held_reads (body_derived reads hf) hs hm
        have atoms : HeldAtoms mv.held := fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩
        refine ⟨mv, atoms, rfl, fun x r word base => ?_⟩
        rcases ActReads.base_cases base with scope | ⟨none_, used, rfl⟩
        rotate_left
        · have none_ : (mv.names pt.pos ++ scopeAt fn pt.pos).lookup x = none := none_
          rw [lookup_append] at none_
          unfold PartMove.names at none_
          rw [lookup_names, not_held atoms word] at none_
          exact constant none_ used rfl id
        have scope : (mv.names pt.pos ++ scopeAt fn pt.pos).lookup x = some r := scope
        rw [lookup_append] at scope
        unfold PartMove.names at scope
        rw [lookup_names, not_held atoms word] at scope
        have scope : (scopeAt fn pt.pos).lookup x = some r := scope
        exact ⟨sourceRoot_scope scope, .inl (scope_root here scope)⟩
      · split at listed
        · next guard =>
          have is : s0.stmt.prod = "atomic_stmt" :=
            eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).2
          cases List.mem_singleton.1 listed
          refine ⟨⟨[], [], s0⟩, .nil, own, fun x r _ base => ?_⟩
          rcases ActReads.base_cases base with scope | ⟨none_, used, rfl⟩
          rotate_left
          · have none_ : (boundIn s0.stmt 0 (pt.pos ++ [0]) ++ scopeAt fn pt.pos).lookup x = none := none_
            refine constant (by rw [guard_scope hs is]; exact none_) used rfl fun known => ?_
            show (if (boundIn s0.stmt 0 (pt.pos ++ [0])).any (·.2 == State.constRootName x) then
              some (referentName (State.constRootName x)) else referentAt fn pt.pos (State.constRootName x)) = none
            split
            · next has =>
              obtain ⟨e, mem, same⟩ := List.any_eq_true.1 has
              unfold boundIn at mem
              obtain ⟨y, _, shape⟩ := List.mem_map.1 mem
              rw [← (Prod.mk.inj shape).2] at same
              exact (binder_not_constant (eq_of_beq same)).elim
            · exact known
          have scope : (boundIn s0.stmt 0 (pt.pos ++ [0]) ++ scopeAt fn pt.pos).lookup x = some r := scope
          refine ⟨sourceRoot_scope (by rw [guard_scope hs is]; exact scope), .inl ?_⟩
          rw [lookup_append] at scope
          cases e : (boundIn s0.stmt 0 (pt.pos ++ [0])).lookup x with
          | some r' =>
            rw [e] at scope
            cases (Option.some.inj scope : r' = r)
            rw [bound_atomic is] at e
            have mem := mem_of_lookup _ e
            unfold boundIn at mem
            obtain ⟨y, hy, shape⟩ := List.mem_map.1 mem
            obtain ⟨blk, hb⟩ := atomic_block is
            rw [← (Prod.mk.inj shape).2]
            exact introduced_root (e := (y, binderName y (pt.pos ++ [0]))) here hs
              (.inr ⟨0, (List.getElem?_eq_some_iff.1 hb).1, List.mem_reverse.1 hy, rfl⟩)
          | none =>
            rw [e] at scope
            exact scope_root here scope
        · cases listed

/-- A walk of a statement types an expression as the source types what it wrote there. -/
theorem reading_types {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) (e : Tree) :
    rd.exprTy e = sp.exprTy fn q (written e) := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      rfl
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        rfl
      · split at listed
        · cases List.mem_singleton.1 listed
          rfl
        · cases listed

end Scope

/-! ## The steps from a root -/

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn} {acts : List (Act (R.setting src))} {st : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}

/-- A step the acts write selects no referent. -/
theorem step_no_referent {k : Tree} {step : SStep} (as_ : StepAs k step) : isReferentStep k = false := by
  have no : ∀ t, k.kids ≠ [.leaf t] := fun t one => by
    cases step with
    | index i =>
      obtain ⟨_, _, _, hk, _⟩ := as_.2.2.2
      rw [one] at hk
      cases hk
    | field g =>
      have wild : wildStep k = some (.field g) := as_.2.2
      unfold wildStep at wild
      rw [one] at wild
      dsimp only at wild
      split at wild <;> cases wild
    | payload v g =>
      have wild : wildStep k = some (.payload v g) := as_.2.2
      unfold wildStep at wild
      rw [one] at wild
      dsimp only at wild
      split at wild <;> cases wild
  unfold isReferentStep
  split
  · next t one => exact absurd one (no t)
  · rfl

/-- The steps of a place reached with no reference are the ones below it. -/
theorem reached_own {steps : List Tree} {path : SPath} (as_ : StepsAs steps path) :
    (steps.take 1).any isReferentStep = false ∧ reachedSteps steps = steps := by
  have first : (steps.take 1).any isReferentStep = false := by
    cases steps with
    | nil => rfl
    | cons k rest =>
      cases path with
      | nil => exact False.elim as_
      | cons step tail =>
        show (isReferentStep k || false) = false
        rw [Bool.or_false, step_no_referent as_.1]
  have plain : ∀ k ∈ steps, hasNode k.kids "range_tail" = false := fun k mem => by
    have none_ := (StepsAs.wildPath as_).2.2
    rw [List.any_eq_false] at none_
    simpa using none_ k mem
  refine ⟨first, ?_⟩
  rw [reached_plain plain]
  cases steps with
  | nil => rfl
  | cons k rest =>
    have first : (isReferentStep k || false) = false := first
    rw [Bool.or_false] at first
    show (if isReferentStep k = true then rest else k :: rest) = k :: rest
    rw [first]
    rfl

/-- The steps after a referent step are the ones below what a binding refers to. -/
theorem reached_held {s : Tree} {t : Tok} {rest : List Tree} {path : SPath} (word : s.kids = [.leaf t])
    (as_ : StepsAs rest path) :
    ((s :: rest).take 1).any isReferentStep = true ∧ reachedSteps (s :: rest) = rest := by
  have referent : isReferentStep s = true := by
    unfold isReferentStep
    rw [word]
  have plain : ∀ k ∈ s :: rest, hasNode k.kids "range_tail" = false := fun k mem => by
    rcases List.mem_cons.1 mem with rfl | mem
    · rw [word]
      rfl
    · have none_ := (StepsAs.wildPath as_).2.2
      rw [List.any_eq_false] at none_
      simpa using none_ k mem
  refine ⟨?_, ?_⟩
  · show (isReferentStep s || false) = true
    rw [referent]
    rfl
  · rw [reached_plain plain]
    show (if isReferentStep s = true then rest else s :: rest) = rest
    rw [ite_eq_left referent]

/-- The steps the acts of a place write are those it is reached by. -/
theorem reached_as {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree} {acts : List (Act σ)}
    {at_ : PlaceAt} (gives : placeActs rd name fuel p = some (acts, at_)) :
    StepsAs (reachedSteps (p.kids.drop 1)) at_.path := by
  cases fuel with
  | zero =>
    unfold placeActs at gives
    cases gives
  | succ fuel =>
    obtain ⟨x, r, steps, kids, _, ⟨_, walk, _⟩ | ⟨t, s1, rest, as, rfl, word, walk, _⟩ |
      ⟨above, s1, rest, run, as, made, bs, rfl, each, range, _, _, walk, _⟩⟩ := place_cases gives
    all_goals
      have as_ := steps_as _ _ _ _ _ walk
      rw [kids]
    · show StepsAs (reachedSteps steps) _
      rw [(reached_own as_).2]
      exact as_
    · show StepsAs (reachedSteps (s1 :: rest)) _
      rw [(reached_held word as_).2]
      exact as_
    · show StepsAs (reachedSteps (above ++ s1 :: rest)) _
      rw [reached_ranged each range]
      exact as_

/-- The steps of a place that the source writes nowhere select no part. -/
theorem bare_steps {p : Tree} {x : Tok} {steps more : List Tree} (kids : p.kids = .node "pbase" [.leaf x] :: steps)
    (bare : barePlace (.node p.prod (p.kids ++ more)) = true) :
    (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps) = [] := by
  unfold barePlace at bare
  rw [kids] at bare
  cases steps with
  | nil => rfl
  | cons k steps =>
    cases steps with
    | cons k' steps =>
      have bare : false = true := bare
      cases bare
    | nil =>
      cases more with
      | cons k' more =>
        have bare : false = true := bare
        cases bare
      | nil =>
        have first : isReferentStep k = true := bare
        show (if (isReferentStep k || false) = true then [] else [k]) = []
        rw [first]
        rfl

/-- A walk knows the referent of a binding from the source, at the statement's own
position; a guard knows an atomic statement's binding to refer to its state. -/
theorem reading_referent {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {fn : SourceFn} {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) {r u : String} (known : rd.referent r = some u) :
    u = referentName r ∨ referentAt fn pt.pos r = some u := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact .inr known
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        exact .inr known
      · split at listed
        · cases List.mem_singleton.1 listed
          unfold guardReadsAt at known
          dsimp only at known
          split at known
          · exact .inl (Option.some.inj known).symm
          · exact .inr known
        · cases listed

/-- A step that selects a referent selects no part. -/
theorem referent_selects {σ : StateSetting} {prm : RowParams} {source : Source} {ty : σ.Ty} {k : Tree}
    (first : isReferentStep k = true) : StepsSelect prm source σ ty [k] := by
  obtain ⟨t, one⟩ : ∃ t, k.kids = [.leaf t] := by
    unfold isReferentStep at first
    split at first
    · next t one => exact ⟨t, one⟩
    · cases first
  have unpaged : pageStep σ ty k = false := by
    unfold pageStep wildStep
    rw [one]
    dsimp only
    split <;> rfl
  rw [stepsSelect_cons unpaged]
  refine ⟨?_, fun range => ?_, fun _ no => absurd rfl no⟩
  · unfold StepSelects
    rw [one]
    trivial
  · rw [one] at range
    cases range

/-- On an edge, the binding a walked place starts from has a type, which its root's
version has, and the setting takes the place's steps from that type, or from that of its
referent, as the rows do. The steps `more` the source writes after the place's follow, unless
the first of all is among them and goes to the binding's referent. A root the walk knows to be
the binding's referent has the referent's type. -/
theorem _root_.Kernel.OnEdge.root_selects (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (found : (R.source src).fn? f.point.fn = some fn)
    (edge : OnEdge R src m prior s f acts st a held) {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {p : Tree} {x : Tok} {steps more : List Tree} {r : String}
    (on : WalkSource fn q written (.node p.prod (p.kids ++ more)))
    (origin : RowOrigin R src f fn rd q written p) (kids : p.kids = .node "pbase" [.leaf x] :: steps)
    (scope : rd.base x.text = some r) :
    ∃ rootTy : String → Option (R.setting src).Ty, (∀ ver, st.rootVer r = some ver → st.tyOf ver = rootTy r) ∧
      ((q, written (placeExpr (.node p.prod (p.kids ++ more)))) ∈ typedExprs fn → ∀ u, rd.referent r = some u →
        ∀ ver, st.rootVer u = some ver → st.tyOf ver = baseTy (R.setting src) rootTy r true) ∧
      ((if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps) = [] ∨
        (baseTy (R.setting src) rootTy r ((steps.take 1).any isReferentStep)).isSome = true) ∧
      ∀ t, baseTy (R.setting src) rootTy r ((steps.take 1).any isReferentStep) = some t →
        ∃ on, ((steps = [] → (more.take 1).any isReferentStep = false) → on = more.map written) ∧
          StepsSelectedOn (R.params src) (R.source src) (R.setting src) t
            (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps) on := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  rcases Classical.em ((q, written (placeExpr (.node p.prod (p.kids ++ more)))) ∈ typedExprs fn) with typed | untyped
  case inr =>
    have bare := on.resolve_left untyped
    refine ⟨fun _ => (st.rootVer r).bind st.tyOf, fun ver at_ => by rw [at_, Option.bind_some],
      fun typed => absurd typed untyped, .inl (bare_steps kids bare), fun t _ => ⟨[], fun plain => ?_, ?_⟩⟩
    · unfold barePlace at bare
      rw [kids] at bare
      cases more with
      | nil => rfl
      | cons k more =>
        cases steps with
        | cons _ rest => cases rest <;> cases (show false = true from bare)
        | nil =>
          cases more with
          | cons _ _ => cases (show false = true from bare)
          | nil =>
            have first : isReferentStep k = true := bare
            have no : (isReferentStep k || false) = false := plain rfl
            rw [first] at no
            cases no
    · rw [bare_steps kids bare]
      exact .nil
  case inl =>
    obtain ⟨mv, atoms, rfl, namesBound⟩ := reading_scope reads hf listed
    have whole : (Tree.node p.prod (p.kids ++ more)).kids = .node "pbase" [.leaf x] :: (steps ++ more) := by
      show p.kids ++ more = _
      rw [kids, List.cons_append]
    have typed : (q, placeExpr (mv.written (.node p.prod (p.kids ++ more)))) ∈ typedExprs fn := by
      rw [show mv.written (placeExpr (.node p.prod (p.kids ++ more))) =
          placeExpr (mv.written (.node p.prod (p.kids ++ more))) from
        (written_expr (.node "atom" [.node p.prod (p.kids ++ more)])).trans (congrArg atomExpr (written_single _))] at typed
      exact typed
    have fit : Each Fit (mv.written (.node p.prod (p.kids ++ more))) :=
      ((typed_fit reads hf _ typed).kid (k := .node "atom" [mv.written (.node p.prod (p.kids ++ more))])
        List.mem_cons_self).kid List.mem_cons_self
    obtain ⟨_, suffix, shape, word⟩ := place_shape atoms fit whole
    obtain ⟨here, bound⟩ := namesBound _ _ word scope
    obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
    have kids' : (mv.written (.node p.prod (p.kids ++ more))).kids =
        .node "pbase" [.leaf x] :: (steps ++ more).map mv.written := by rw [shape] <;> rfl
    have selects := map.selects _ typed _ rfl _ _ _ (base_steps (f := fn) (q := q) kids' here)
    have own : ∀ k ∈ steps, k.prod = "psuffix" := fun k mem => suffix k (List.mem_append_left _ mem)
    have same : ∀ k ∈ steps, (∀ idx w step part, TakesPart (R.params src) (R.source src) idx w k step part →
        TakesPart (R.params src) (R.source src) idx w (mv.written k) step part) ∧
          ∀ step, StepAs k step → StepAs (mv.written k) step := fun k mem =>
      ⟨fun _ _ _ _ row => row.written atoms (origin.cell reads hf (by rw [kids]; exact List.mem_cons_of_mem _ mem) (own k mem)) (own k mem),
        fun _ as_ => as_.written atoms (own k mem)⟩
    have roots : ∃ phase, RootsTyped (R.params src) (R.stateParams src) (R.source src) fn rootTy f.point.pos phase st := by
      obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
      have named : (SPt.of f.point).fn = fn.name :=
        (eq_of_beq (by have is := List.find?_some found; exact is)).symm
      obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st0 _ before (acts ++ after) transfer named
        (List.append_assoc _ _ _)
      exact ⟨_, roots_typed reads hf map.toMapGiven wf wanted⟩
    obtain ⟨_, roots⟩ := roots
    have typedRoot : ∀ ver, st.rootVer r = some ver → st.tyOf ver = rootTy r := fun ver at_ => by
      rcases bound with bound | ⟨c, used, rfl, _⟩
      · exact roots.bindings r bound ver at_
      · exact roots.constants c used ver at_
    have typedReferent : ∀ u, rd.referent r = some u → ∀ ver, st.rootVer u = some ver →
        st.tyOf ver = baseTy (R.setting src) rootTy r true := fun u known ver at_ => by
      rcases bound with bound | ⟨_, _, _, none_⟩
      · exact roots.referents r bound u (reading_referent listed known) ver at_
      · rw [none_] at known
        cases known
    refine ⟨rootTy, typedRoot, fun _ => typedReferent, ?_, fun t base => ?_⟩
    · cases steps with
      | nil => exact .inl rfl
      | cons k rest =>
        have first : (((k :: rest) ++ more).map mv.written |>.take 1).any isReferentStep =
            ((k :: rest).take 1).any isReferentStep := by
          show (isReferentStep (mv.written k) || false) = (isReferentStep k || false)
          rw [referent_written atoms (own k List.mem_cons_self)]
        rw [first] at selects
        obtain ⟨t', base', _⟩ := selects
        exact .inr (by rw [base'] <;> rfl)
    · cases steps with
      | nil =>
        have base : baseTy (R.setting src) rootTy r false = some t := base
        show ∃ on, _ ∧ StepsSelectedOn _ _ _ t [] on
        cases more with
        | nil => exact ⟨[], fun _ => rfl, .nil⟩
        | cons k more =>
          have first : (((([] : List Tree) ++ k :: more).map mv.written).take 1).any isReferentStep = isReferentStep k := by
            show (isReferentStep (mv.written k) || false) = _
            rw [referent_written atoms (suffix k (List.mem_append_right _ List.mem_cons_self)), Bool.or_false]
          rw [first] at selects
          cases referent : isReferentStep k with
          | true =>
            refine ⟨[], fun plain => ?_, .nil⟩
            have no : (isReferentStep k || false) = false := plain rfl
            rw [referent] at no
            cases no
          | false =>
            rw [referent] at selects
            obtain ⟨t', base', selects⟩ := selects
            rw [base] at base'
            cases base'
            rw [ite_eq_right (by decide)] at selects
            exact ⟨_, fun _ => rfl, id, fun _ mem => (by cases mem), selects⟩
      | cons k rest =>
        have first : (((k :: rest) ++ more).map mv.written |>.take 1).any isReferentStep =
            ((k :: rest).take 1).any isReferentStep := by
          show (isReferentStep (mv.written k) || false) = (isReferentStep k || false)
          rw [referent_written atoms (own k List.mem_cons_self)]
        rw [first] at selects
        obtain ⟨t', base', selects⟩ := selects
        rw [base] at base'
        cases base'
        split at selects
        · next is =>
          rw [ite_eq_left is]
          refine ⟨more.map mv.written, fun _ => rfl, mv.written, fun k' mem => same k' (List.mem_cons_of_mem _ mem), ?_⟩
          show StepsSelect _ _ _ _ (rest.map mv.written ++ more.map mv.written)
          rw [← List.map_append]
          exact selects
        · next is =>
          rw [ite_eq_right is]
          refine ⟨more.map mv.written, fun _ => rfl, mv.written, same, ?_⟩
          rw [← List.map_append]
          exact selects

/-- The setting takes the steps of a place that the acts reach with no reference as the
rows do, from the type of the version of the place's root. -/
theorem _root_.Kernel.OnEdge.own_selects (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (found : (R.source src).fn? f.point.fn = some fn)
    (edge : OnEdge R src m prior s f acts st a held) {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {p : Tree} {more : List Tree} (on : WalkSource fn q written (.node p.prod (p.kids ++ more)))
    (origin : RowOrigin R src f fn rd q written p)
    {name : String} {fuel' : Nat} {as : List (Act (R.setting src))} {at_ : PlaceAt}
    (gives : placeActs rd name fuel' p = some (as, at_)) (direct : at_.through = none) {r : String}
    (root : at_.root = some r) {ver : String} (at_ver : st.rootVer r = some ver) {base : (R.setting src).Ty}
    (type : st.tyOf ver = some base) :
    ∃ on, ((more.take 1).any isReferentStep = false → on = more.map written) ∧
      StepsSelectedOn (R.params src) (R.source src) (R.setting src) base (reachedSteps (p.kids.drop 1)) on := by
  cases fuel' with
  | zero =>
    unfold placeActs at gives
    cases gives
  | succ fuel' =>
    obtain ⟨x, r', steps, kids, scope, ⟨_, walk, root', _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, goes, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, goes, _⟩⟩ := place_cases gives
    · rw [root] at root'
      cases root'
      obtain ⟨rootTy, same, _, _, selects⟩ := edge.root_selects accepts reads laws found listed on origin kids scope
      have as_ := steps_as _ _ _ _ _ walk
      obtain ⟨first, steps_⟩ := reached_own as_
      have below : reachedSteps (p.kids.drop 1) = steps := by
        rw [kids]
        exact steps_
      obtain ⟨on, is, selects⟩ := selects base (by
        rw [first]
        show rootTy r = some base
        rw [← same ver at_ver, type])
      rw [first, ite_eq_right (by decide)] at selects
      rw [below]
      exact ⟨on, fun plain => is fun _ => plain, selects⟩
    · rw [direct] at goes
      cases goes
    · rw [direct] at goes
      cases goes

/-- What acceptance and the source give of the type of a reference the acts of a place go
through: the reference refers to values of a type, unless the place is all it refers to and
the source types it nowhere, and the setting takes the place's steps as the rows do, from
that type where the reference is a binding's, and after a subscript from an element. The
steps `on` are those the source writes after the place's. -/
structure RefSelects (prm : RowParams) (source : Source) (σ : StateSetting) (st : State σ) (ref : String)
    (steps on : List Tree) (path : SPath) (refTy : σ.Ty) : Prop where
  type : st.tyOf (st.canon ref) = some refTy
  refers : path = [] ∨ (σ.referent refTy).isSome = true
  one : (∀ ty, σ.referent refTy = some ty → StepsSelectedOn prm source σ ty steps on) ∨ HasRun st ref refTy
  element : ∀ ty el i tail, σ.referent refTy = some ty → σ.element ty = some el → path = .index i :: tail →
    StepsSelectedOn prm source σ el (steps.drop 1) on

/-- The first step of a path that starts with a subscript. -/
theorem steps_indexed {steps : List Tree} {i : String} {tail : SPath} (as_ : StepsAs steps (.index i :: tail)) :
    ∃ s rest, steps = s :: rest ∧ StepAs s (.index i) := by
  cases steps with
  | nil => exact False.elim as_
  | cons s rest => exact ⟨s, rest, rfl, as_.1⟩

theorem _root_.Kernel.OnEdge.ref_selects (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (found : (R.source src).fn? f.point.fn = some fn)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {p : Tree} {more : List Tree} (on : WalkSource fn q written (.node p.prod (p.kids ++ more)))
    (origin : RowOrigin R src f fn rd q written p)
    {name : String} {fuel' : Nat} {at_ : PlaceAt}
    (gives : placeActs rd name fuel' p = some (acts, at_)) {later : List (Act (R.setting src))}
    (edge : OnEdge R src m prior s f (acts ++ later) st a held) {ref : String} (goes : at_.through = some ref) :
    ∃ refTy, RefSelects (R.params src) (R.source src) (R.setting src) (st.applyAll acts) ref
      (reachedSteps (p.kids.drop 1)) (more.map written) at_.path refTy := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  obtain ⟨wf, formed⟩ := edge.next.formed accepts reads laws
  have wf := wellFormed_iff.1 wf
  cases fuel' with
  | zero =>
    unfold placeActs at gives
    cases gives
  | succ fuel' =>
    obtain ⟨x, r, steps, kids, scope, ⟨_, _, _, none_, _⟩ | ⟨t, s1, rest, as, rfl, word, walk, rfl, _, goes', _⟩ |
      ⟨above, s1, rest, run, as, made, bs, rfl, each, range, forms, runs, walk, rfl, _, goes', _⟩⟩ := place_cases gives
    · rw [goes] at none_
      cases none_
    · -- The place goes on from what a binding refers to.
      rw [goes] at goes'
      cases goes'
      have started : ((Act.read (name ++ " reference") r [] : Act (R.setting src)).formedIn st &&
        (st.perform (.read (name ++ " reference") r [])).actsFormed as) = true := formed
      rw [Bool.and_eq_true] at started
      obtain ⟨t0, _, rooted, here, val⟩ := value_read laws wf started.1
      cases here
      have val : valueTy (st.applyAll (.read (name ++ " reference") r [] :: as)) (name ++ " reference") = some t0 :=
        (keeps_acts laws (perform_wf laws wf started.1) started.2).value val
      obtain ⟨rootTy, same, _, some_, selects⟩ := edge.root_selects accepts reads laws found listed on origin kids scope
      have root : rootTy r = some t0 := by
        unfold State.rootTyOf at rooted
        obtain ⟨ver, at_ver, type⟩ := Option.bind_eq_some_iff.1 rooted
        rw [← same ver at_ver]
        exact type
      have as_ := steps_as _ _ _ _ _ walk
      obtain ⟨first, steps_⟩ := reached_held word as_
      have below : reachedSteps (p.kids.drop 1) = rest := by
        rw [kids]
        exact steps_
      rw [first] at some_ selects
      have base : baseTy (R.setting src) rootTy r true = (R.setting src).referent t0 := by
        show (rootTy r).bind _ = _
        rw [root, Option.bind_some]
      rw [base] at some_
      have one : ∀ ty, (R.setting src).referent t0 = some ty →
          StepsSelectedOn (R.params src) (R.source src) (R.setting src) ty rest (more.map written) := fun ty refers => by
        obtain ⟨on, is, selects⟩ := selects ty (base.trans refers)
        cases is (fun no => by cases no)
        rw [ite_eq_left rfl] at selects
        exact selects
      rw [below]
      refine ⟨t0, val, some_.imp_left fun empty => ?_, .inl one, fun ty el i tail refers element path => ?_⟩
      · have empty : rest = [] := by
          rw [ite_eq_left rfl] at empty
          exact empty
        rw [empty] at as_
        cases path : at_.path with
        | nil => rfl
        | cons _ _ =>
          rw [path] at as_
          exact False.elim as_
      · rw [path] at as_
        obtain ⟨s2, rest2, rfl, step⟩ := steps_indexed as_
        exact (one ty refers).tail step element
    · -- The place goes on from a run a range step forms.
      rw [goes] at goes'
      cases goes'
      obtain ⟨formed1, formed2⟩ := formed_append formed
      obtain ⟨ty, type, has⟩ := run_value laws runs wf formed1
      have has := has.keep (keeps_acts laws (applyAll_wf laws wf formed1) formed2)
      rw [← applyAll_append] at has
      have below : reachedSteps (p.kids.drop 1) = rest := by
        rw [kids]
        exact reached_ranged each range
      have as_ := steps_as _ _ _ _ _ walk
      rw [below]
      -- A place a statement walks without the source typing it has no range step.
      rcases on with typed | bare
      case inr =>
        exfalso
        unfold barePlace at bare
        rw [kids] at bare
        cases above with
        | nil =>
          cases rest with
          | cons _ _ => cases (show false = true from bare)
          | nil =>
            cases more with
            | cons _ _ => cases (show false = true from bare)
            | nil =>
              have bare : isReferentStep s1 = true := bare
              unfold isReferentStep at bare
              split at bare
              · next t one =>
                rw [one] at range
                cases range
              · cases bare
        | cons k above =>
          cases above with
          | cons _ _ => cases (show false = true from bare)
          | nil => cases (show false = true from bare)
      case inl =>
      obtain ⟨mv, atoms, rfl, namesBound⟩ := reading_scope reads hf listed
      have whole : (Tree.node p.prod (p.kids ++ more)).kids =
          .node "pbase" [.leaf x] :: ((above ++ s1 :: rest) ++ more) := by
        show p.kids ++ more = _
        rw [kids, List.cons_append]
      have typed : (q, placeExpr (mv.written (.node p.prod (p.kids ++ more)))) ∈ typedExprs fn := by
        rw [show mv.written (placeExpr (.node p.prod (p.kids ++ more))) =
            placeExpr (mv.written (.node p.prod (p.kids ++ more))) from
          (written_expr (.node "atom" [.node p.prod (p.kids ++ more)])).trans (congrArg atomExpr (written_single _))] at typed
        exact typed
      have fit : Each Fit (mv.written (.node p.prod (p.kids ++ more))) :=
        ((typed_fit reads hf _ typed).kid (k := .node "atom" [mv.written (.node p.prod (p.kids ++ more))])
          List.mem_cons_self).kid List.mem_cons_self
      obtain ⟨own, suffix, shape, word⟩ := place_shape atoms fit whole
      obtain ⟨here, _⟩ := namesBound _ _ word scope
      obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
      have prod : p.prod = "place" := congrArg Tree.prod own
      have isAbove : ∀ k ∈ above, k.prod = "psuffix" := fun k mem =>
        suffix k (List.mem_append_left _ (List.mem_append_left _ mem))
      have isRun : s1.prod = "psuffix" :=
        suffix s1 (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      have isRest : ∀ k ∈ rest, k.prod = "psuffix" := fun k mem =>
        suffix k (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
      rw [prod] at forms runs type
      have base : run.base = .node "place" (.node "pbase" [.leaf x] :: above) := by
        rw [run_base forms]
        show Tree.node "place" ((Tree.node "pbase" [.leaf x] :: above) ++ [s1]).dropLast = _
        rw [List.dropLast_concat]
      obtain ⟨held', path', reach⟩ := run_below runs base each
      obtain ⟨run', forms'⟩ := RootTypes.run_written (q' := "place") atoms isRun forms
      have made_ : mv.written (.node "place" (.node "pbase" [.leaf x] :: (above ++ [s1]))) =
          .node "place" (.node "pbase" [.leaf x] :: (above.map mv.written ++ [mv.written s1])) := by
        rw [written_node (p := "place") (by decide) (by decide), List.map_cons, written_base, List.map_append] <;> rfl
      have type : (R.stateParams src).exprTy fn q (borrowOf (.node "place"
          (.node "pbase" [.leaf x] :: (above.map mv.written ++ [mv.written s1])))) = some ty := by
        rw [← made_, ← written_borrow, ← reading_types listed]
        exact type
      have prod' : (mv.written (.node p.prod (p.kids ++ more))).prod = "place" := by
        rw [shape]
        rfl
      have goes_on : ∀ {i : String} {k : Tree} {rest' : List Tree}, rest = k :: rest' → StepAs k (.index i) →
          ∃ t el, (R.setting src).referent ty = some t ∧ (R.setting src).element t = some el ∧
            (R.params src).key (R.source src) (mv.written k) = none ∧ StepsSelect (R.params src) (R.source src) (R.setting src) el (rest'.map mv.written ++ more.map mv.written) := by
        intro i k rest' split_ step
        subst split_
        refine run_steps reads laws hf map typed (x := x) (above := above.map mv.written) (s := mv.written s1)
          (next := mv.written k) (path := path') (run := run') (i := i) ?_ here ?_ ((range_written atoms isRun).trans range)
          (reach.written atoms isAbove) (by rw [prod']; exact forms')
          (step.written atoms (isRest k List.mem_cons_self)) (by rw [prod']; exact type)
        · rw [shape]
          show Tree.node "pbase" [.leaf x] :: ((above ++ s1 :: k :: rest') ++ more).map mv.written = _
          simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
        · intro k' mem
          obtain ⟨k0, mem0, rfl⟩ := List.mem_map.1 mem
          exact (range_written atoms (isAbove k0 mem0)).trans (each k0 mem0)
      refine ⟨ty, has.1, .inr ?_, .inr has, fun t el i tail refers element path => ?_⟩
      · refine run_refers reads hf typed (x := x) (above := above.map mv.written) (s := mv.written s1)
          (rest := (rest ++ more).map mv.written) (run := run') ?_ (fun k' mem => ?_)
          ((range_written atoms isRun).trans range) (by rw [prod']; exact forms') (by rw [prod']; exact type)
        · rw [shape]
          show Tree.node "pbase" [.leaf x] :: ((above ++ s1 :: rest) ++ more).map mv.written = _
          simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
        · obtain ⟨k0, mem0, rfl⟩ := List.mem_map.1 mem
          exact (range_written atoms (isAbove k0 mem0)).trans (each k0 mem0)
      · rw [path] at as_
        obtain ⟨k, rest', split_, step⟩ := steps_indexed as_
        obtain ⟨t', el', refers', element', _, selects⟩ := goes_on split_ step
        rw [refers] at refers'
        cases refers'
        rw [element] at element'
        cases element'
        subst split_
        exact ⟨mv.written, fun k' mem => ⟨fun _ _ _ _ row => row.written atoms (origin.cell reads hf (by
          rw [kids]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))))
          (isRest k' (List.mem_cons_of_mem _ mem)))
            (isRest k' (List.mem_cons_of_mem _ mem)), fun _ as' => as'.written atoms (isRest k' (List.mem_cons_of_mem _ mem))⟩, selects⟩

end DescribeProof
end Kernel
