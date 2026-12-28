import Whitefoot.DescribeProof.Expressions.EdgeTypes
import Whitefoot.DescribeProof.Expressions.PlaceSteps
import Whitefoot.DescribeProof.Expressions.RunsFormed

/-!
# The steps of a walked place, from the type of its root (part L8, #2200)

The setting takes the steps of each place the source writes as the rows do, from the
type the source gives the place's binding (`PlacesRead.places`). On an edge the
binding's root has that type (`RootsTyped`). So the setting takes the steps of a place a
statement walks from the type of the root's version (`OnEdge.root_selects`).

A statement's second row walks trees over held values. Their fields and payload fields
are the source's own words, and a subscript's step differs from the source's in the atom
in its brackets (`RowLeads.written`). The rows look a subscript's cell up by the step
itself, and the reading gives both steps one cell (`PlacesRead.heldCells`).
-/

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

theorem RowLeads.written (atoms : HeldAtoms m.held) :
    ∀ (steps : List Tree) {w : Owned} {path : SPath} {q : Path}, (∀ s ∈ steps, s.prod = "psuffix") →
      (∀ s ∈ steps, prm.subscript src (m.written s) = prm.subscript src s) →
      RowLeads prm src idx w steps path q → RowLeads prm src idx w (steps.map m.written) path q
  | [], _, _, _, _, _, row => row
  | s :: rest, _, _, _, is, cells, row => by
    obtain ⟨step, tail, p, more, path, place, one, row⟩ := row
    exact ⟨step, tail, p, more, path, place, one.written atoms (cells s List.mem_cons_self) (is s List.mem_cons_self),
      fun c there => RowLeads.written atoms rest (fun x hx => is x (List.mem_cons_of_mem _ hx))
        (fun x hx => cells x (List.mem_cons_of_mem _ hx)) (row c there)⟩

end FormsProof

namespace DescribeProof

open RootTypes StateProof StateProof.Extend FormsProof

/-! ## The scope of a walk -/

section Scope

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn}

/-- A walk of a statement reads the trees the source wrote over a part move's held
atoms. A name the source writes has the root the scope at the walk's position gives it,
a binding of the function. -/
theorem reading_scope (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) {pt : SourcePt} {tree : Tree}
    {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) :
    ∃ mv : PartMove, HeldAtoms mv.held ∧ written = mv.written ∧
      (∀ x r, x.toList.head? ≠ some '#' → List.lookup x rd.names = some r →
        (scopeAt fn q).lookup x = some r ∧ r ∈ bindingRoots fn) ∧
      ∀ p, (q, mv.written (placeExpr p)) ∈ typedExprs fn → ∀ s ∈ p.kids.drop 1,
        prm.subscript source (mv.written s) = prm.subscript source s := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · next s0 hs =>
    have here : pt.pos ∈ fnPositions fn := mem_bodyPositions hs
    have own : id = (PartMove.mk [] [] s0).written := funext fun e => (written_none rfl e).symm
    have same : ∀ p : Tree, (q, (PartMove.mk [] [] s0).written (placeExpr p)) ∈ typedExprs fn → ∀ s ∈ p.kids.drop 1,
        prm.subscript source ((PartMove.mk [] [] s0).written s) = prm.subscript source s := fun _ _ s _ =>
      congrArg _ (written_none rfl s)
    dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact ⟨⟨[], [], s0⟩, .nil, own, fun x r _ scope => ⟨scope, scope_root here scope⟩, same⟩
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, hm, is⟩ := List.mem_map.1 listed
        cases is
        have all := held_reads (body_derived reads hf) hs hm
        have atoms : HeldAtoms mv.held := fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩
        refine ⟨mv, atoms, rfl, fun x r word scope => ?_, reads.places.heldCells fn hf _ _ mv hm⟩
        have scope : (mv.names pt.pos ++ scopeAt fn pt.pos).lookup x = some r := scope
        rw [lookup_append] at scope
        unfold PartMove.names at scope
        rw [lookup_names, not_held atoms word] at scope
        have scope : (scopeAt fn pt.pos).lookup x = some r := scope
        exact ⟨scope, scope_root here scope⟩
      · split at listed
        · next guard =>
          have is : s0.stmt.prod = "atomic_stmt" :=
            eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).2
          cases List.mem_singleton.1 listed
          refine ⟨⟨[], [], s0⟩, .nil, own, fun x r _ scope => ?_, same⟩
          have scope : (boundIn s0.stmt 0 (pt.pos ++ [0]) ++ scopeAt fn pt.pos).lookup x = some r := scope
          refine ⟨by rw [guard_scope hs is]; exact scope, ?_⟩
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

/-- On an edge, the binding a walked place starts from has a type, which its root's
version has, and the setting takes the place's steps from that type, or from that of its
referent, as the rows do. -/
theorem _root_.Kernel.OnEdge.root_selects (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (found : (R.source src).fn? f.point.fn = some fn)
    (edge : OnEdge R src m prior s f acts st a held) {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {p : Tree} {x : Tok} {steps : List Tree} {r : String}
    (on : WalkedOn fn q written p) (kids : p.kids = .node "pbase" [.leaf x] :: steps)
    (scope : List.lookup x.text rd.names = some r) :
    ∃ rootTy : String → Option (R.setting src).Ty, (∀ ver, st.rootVer r = some ver → st.tyOf ver = rootTy r) ∧
      ∀ t, baseTy (R.setting src) rootTy r ((steps.take 1).any isReferentStep) = some t →
        StepsSelected (R.params src) (R.source src) (R.setting src) t
          (if (steps.take 1).any isReferentStep = true then steps.drop 1 else steps) := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  obtain ⟨more, typed | bare⟩ := on
  case inr =>
    refine ⟨fun _ => (st.rootVer r).bind st.tyOf, fun ver at_ => by rw [at_, Option.bind_some], fun t _ => ?_⟩
    rw [bare_steps kids bare]
    exact .nil
  case inl =>
    obtain ⟨mv, atoms, rfl, namesBound, cells⟩ := reading_scope reads hf listed
    have whole : (Tree.node p.prod (p.kids ++ more)).kids = .node "pbase" [.leaf x] :: (steps ++ more) := by
      show p.kids ++ more = _
      rw [kids, List.cons_append]
    have cells : ∀ k ∈ steps ++ more, (R.params src).subscript (R.source src) (mv.written k) =
        (R.params src).subscript (R.source src) k := fun k mem => cells _ typed k (by
      rw [whole]
      exact mem)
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
    refine ⟨rootTy, fun ver at_ => ?_, fun t base => ?_⟩
    · obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
      have named : (SPt.of f.point).fn = fn.name :=
        (eq_of_beq (by have is := List.find?_some found; exact is)).symm
      obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st0 _ before (acts ++ after) transfer named
        (List.append_assoc _ _ _)
      exact (roots_typed reads hf map.toMapGiven wf wanted).bindings r bound ver at_
    · have kids' : (mv.written (.node p.prod (p.kids ++ more))).kids =
          .node "pbase" [.leaf x] :: (steps ++ more).map mv.written := by rw [shape] <;> rfl
      have selects := map.selects _ typed _ rfl _ _ _ (base_steps (f := fn) (q := q) kids' here)
      have own : ∀ k ∈ steps, k.prod = "psuffix" := fun k mem => suffix k (List.mem_append_left _ mem)
      cases steps with
      | nil => exact .nil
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
          refine ⟨rest.map mv.written, fun _ _ _ _ row =>
            RowLeads.written atoms rest (fun k' mem => own k' (List.mem_cons_of_mem _ mem))
              (fun k' mem => cells k' (List.mem_append_left _ (List.mem_cons_of_mem _ mem))) row,
            more.map mv.written, ?_⟩
          rw [← List.map_append]
          exact selects
        · next is =>
          rw [ite_eq_right is]
          refine ⟨(k :: rest).map mv.written, fun _ _ _ _ row => RowLeads.written atoms _ own
              (fun k' mem => cells k' (List.mem_append_left _ mem)) row,
            more.map mv.written, ?_⟩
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
    {p : Tree} (on : WalkedOn fn q written p)
    {name : String} {fuel' : Nat} {as : List (Act (R.setting src))} {at_ : PlaceAt}
    (gives : placeActs rd name fuel' p = some (as, at_)) (direct : at_.through = none) {r : String}
    (root : at_.root = some r) {ver : String} (at_ver : st.rootVer r = some ver) {base : (R.setting src).Ty}
    (type : st.tyOf ver = some base) :
    StepsSelected (R.params src) (R.source src) (R.setting src) base (reachedSteps (p.kids.drop 1)) := by
  cases fuel' with
  | zero =>
    unfold placeActs at gives
    cases gives
  | succ fuel' =>
    obtain ⟨x, r', steps, kids, scope, ⟨_, walk, root', _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, goes, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, goes, _⟩⟩ := place_cases gives
    · rw [root] at root'
      cases root'
      obtain ⟨rootTy, same, selects⟩ := edge.root_selects accepts reads laws found listed on kids scope
      have as_ := steps_as _ _ _ _ _ walk
      have ranged : ∀ k ∈ steps, hasNode k.kids "range_tail" = false := fun k mem => by
        have none_ := (StepsAs.wildPath as_).2.2
        rw [List.any_eq_false] at none_
        simpa using none_ k mem
      have first : (steps.take 1).any isReferentStep = false := by
        cases steps with
        | nil => rfl
        | cons k rest =>
          cases path : at_.path with
          | nil =>
            rw [path] at as_
            exact False.elim as_
          | cons step tail =>
            rw [path] at as_
            show (isReferentStep k || false) = false
            rw [Bool.or_false, step_no_referent as_.1]
      have below : reachedSteps (p.kids.drop 1) = steps := by
        rw [kids]
        show reachedSteps steps = steps
        rw [reached_plain ranged]
        cases steps with
        | nil => rfl
        | cons k rest =>
          have first : (isReferentStep k || false) = false := first
          rw [Bool.or_false] at first
          show (if isReferentStep k = true then rest else k :: rest) = k :: rest
          rw [first]
          rfl
      have selects := selects base (by
        rw [first]
        show rootTy r = some base
        rw [← same ver at_ver, type])
      rw [first, ite_eq_right (by decide)] at selects
      rw [below]
      exact selects
    · rw [direct] at goes
      cases goes
    · rw [direct] at goes
      cases goes

end DescribeProof
end Kernel
