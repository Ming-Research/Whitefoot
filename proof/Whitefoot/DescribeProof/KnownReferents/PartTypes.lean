module

public import Whitefoot.DescribeProof.KnownReferents.Typed
public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# The type of a part a reference refers to

`referentPlaceAt` names the root a reference refers into and the path there. Each
reference on the way borrows a place, copies a reference or refers to a payload of
what a match reads, and the source's types give both ends one type. So the path
leads from the root's type to the type the reference refers to
(`part_refers`), where it has no subscript and no reference on the way refers
to a run. A borrow of a segment, a page or all segments refers to a run, not to the
type its place has, and `bindingOwner` finds each of those (`owner_none`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet FromArm MapGiven MapRead source_of guarded let_typed scope_root static_name Below StepsAs StepAs
  pathTy_append last_below base_steps measured_last measured_untyped selected_below fixed_place)
open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {r : String} {pos : SPos} {s0 p : Tree}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

/-- The path has no subscript. -/
def Unindexed (path : SPath) : Prop := ∀ i, SStep.index i ∉ path

/-! ## The steps of a place without subscripts -/

theorem step_as {s : Tree} {st : SStep} (w : wildStep s = some st) (no : hasNode s.kids "range_tail" = false)
    (plain : ∀ i, st ≠ .index i) : StepAs s st := by
  have many : selectsMany s = false := by
    unfold wildStep at w
    split at w
    · next o f hk =>
      split at w
      · next dot => simp [selectsMany, hk, eq_of_beq dot]
      · cases w
    · next o v o' f hk =>
      split at w
      · next dots => simp [selectsMany, hk, eq_of_beq (Bool.and_eq_true_iff.1 dots).1]
      · cases w
    · split at w
      · cases w
        exact absurd rfl (plain "*")
      · cases w
    · cases w
  refine ⟨no, many, ?_⟩
  cases st with
  | field _ => exact w
  | payload _ _ => exact w
  | index i => exact absurd rfl (plain i)

theorem steps_as : ∀ {ss : List Tree} {path : SPath}, wildPath ss = some path →
    (∀ s ∈ ss, hasNode s.kids "range_tail" = false) → Unindexed path → StepsAs ss path
  | [], path, h, _, _ => by
    have h : some [] = some path := h
    cases h
    trivial
  | s :: ss, path, h, no, plain => by
    unfold wildPath at h
    rw [List.filter_cons_of_pos (by rw [no s List.mem_cons_self]; rfl), List.mapM_cons] at h
    obtain ⟨st, w, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨path', more, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨step_as w (no s List.mem_cons_self) fun i e => plain i (by rw [e]; exact List.mem_cons_self),
      steps_as (show wildPath ss = some path' from more) (fun x mem => no x (List.mem_cons_of_mem _ mem))
        fun i mem => plain i (List.mem_cons_of_mem _ mem)⟩

/-- The steps read below a reference are the path's, where the whole has no
subscript and forms no run. -/
theorem below_parts {above : ReferentPlace} {below : List Tree} {path payload : SPath}
    (wild : wildPath (below.partition fun s => hasNode s.kids "range_tail").2 = some path)
    (noRun : (above.run || !(below.partition fun s => hasNode s.kids "range_tail").1.isEmpty) = false)
    (plain : Unindexed (above.path ++ path ++ payload)) :
    above.run = false ∧ Unindexed above.path ∧ wildPath below = some path ∧ StepsAs below path := by
  rw [List.partition_eq_filter_filter] at wild noRun
  dsimp only at wild noRun
  obtain ⟨noRun, none_⟩ := Bool.or_eq_false_iff.1 noRun
  have empty : (below.filter fun s => hasNode s.kids "range_tail") = [] := by simpa using none_
  have no : ∀ s ∈ below, hasNode s.kids "range_tail" = false := fun s mem => by
    have is := List.filter_eq_nil_iff.1 empty s mem
    simpa using is
  have all : below.filter (not ∘ fun s => hasNode s.kids "range_tail") = below :=
    List.filter_eq_self.2 fun s mem => by simp [no s mem]
  rw [all] at wild
  refine ⟨noRun, fun i mem => plain i ?_, wild, steps_as wild no fun i mem => plain i ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ mem)
  · exact List.mem_append_left _ (List.mem_append_right _ mem)

/-- A place that borrows a run ends in a range step. -/
theorem run_ranged {run : RunBorrow} (h : runBorrow? p = some run) :
    ∃ last, p.kids.getLast? = some last ∧ hasNode last.kids "range_tail" = true := by
  unfold runBorrow? at h
  obtain ⟨last, isLast, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨last, isLast, ?_⟩
  dsimp only at h
  split at h
  · next hk =>
    obtain ⟨t, found, _⟩ := Option.bind_eq_some_iff.1 h
    rw [hk]
    exact RootTypes.has_kid (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found)))
      (RootTypes.found_prod found)
  · cases h

/-! ## The references that are to runs -/

theorem guard_none {α : Type} {c : Bool} {k : Unit → α}
    (h : ((guard (c = true) : Option Unit).bind fun x => some (k x)) = none) : c = false := by
  cases c with
  | false => rfl
  | true => exact absurd h (by simp [guard])

theorem isSome_none {α : Type} {o : Option α} (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some _ => cases h

/-- Where no reference on the way borrows a run by a descriptor, this one does not,
nor one it is formed through. -/
theorem owner_none {storage : Tree → Option SelectorCells} {n : Nat} {path payload suffix : SPath} {y : Tok}
    {steps : List Tree} (h : bindingOwner storage f (n + 1) r path = none)
    (source : referenceSource f (fnPositions f) r = some (pos, p, payload))
    (hk : p.kids = .node "pbase" [.leaf y] :: steps)
    (wild : wildPath (if steps.head?.any isReferentStep = true then steps.drop 1 else steps) = some suffix) :
    descriptorBorrow? storage p = none ∧ (steps.head?.any isReferentStep = true →
      ∀ base, (scopeAt f pos).lookup y.text = some base → ∃ path', bindingOwner storage f n base path' = none) := by
  unfold bindingOwner at h
  simp only [source, Option.bind_eq_bind, Option.bind_some, hk, wild, Option.pure_def] at h
  obtain ⟨prior, desc⟩ := Bool.or_eq_false_iff.1 (guard_none h)
  refine ⟨isSome_none desc, fun through base hb => ?_⟩
  rw [ite_eq_left through, hb, Option.bind_some] at prior
  exact ⟨_, isSome_none prior⟩

/-! ## The place a reference is formed of -/

section
variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (map : MapRead prm sp src f rootTy pageTy)
include map

/-- A typed place has the type its path leads to. -/
theorem part_typed (typed : (pos, placeExpr p) ∈ typedExprs f) {y : Tok} {steps : List Tree} {b : String} {held : Bool}
    {path : SPath} {t u : σ.Ty} (hk : p.kids = .node "pbase" [.leaf y] :: steps)
    (hb : (scopeAt f pos).lookup y.text = some b) (below : Below steps held path) (ht : startTy (rootTy b) held = some t)
    (hu : pathTy σ t path = some u) : sp.exprTy f pos (placeExpr p) = some u := by
  have sel := map.selects _ typed p rfl
  obtain ⟨single, select⟩ := selected_below (sp := sp) (pageTy := pageTy) sel hk hb below ht hu
  have unmeasured : measured? prm src p = none := by
    cases h : measured? prm src p with
    | none => rfl
    | some _ =>
      exfalso
      obtain ⟨m, k, g, how, last, kids, word⟩ := measured_last (prm := prm) (src := src) (p := p) (by rw [h]; rfl)
      have base := base_steps (f := f) (q := pos) hk hb
      rw [below.1] at base
      obtain ⟨t', ht', sel⟩ := sel _ _ _ base
      have ht' : startTy (rootTy b) held = some t' := ht'
      rw [ht] at ht'
      rw [← Option.some.inj ht'] at sel
      have last := last_below hk below last (fun t h => by rw [kids] at h; cases h)
      rw [below.1] at last
      exact measured_untyped kids word sel below.2 last hu
  cases p with
  | leaf _ => cases hk
  | node pr ks =>
    have fixed := fixed_place (prm := prm) (sp := sp) (src := src) (rootTy := rootTy) (pageTy := pageTy) (f := f) pos pr ks
    rw [unmeasured, ite_eq_right (by decide), sourcePlaceTy_plain single, select] at fixed
    obtain ⟨v, e, h⟩ := map.expr typed fixed
    cases e
    exact h

include reads hf

/-- A binding a `let` makes a reference refers to the type of the place it is formed
of, where that is no run. -/
theorem let_part (hs : stmtAt f.body pos = some s0) (from_ : FromLet s0.stmt pos r p) {y : Tok} {steps : List Tree}
    {b : String} {held : Bool} {path : SPath} {t u : σ.Ty} (hk : p.kids = .node "pbase" [.leaf y] :: steps)
    (hb : (scopeAt f pos).lookup y.text = some b) (below : Below steps held path) (ht : startTy (rootTy b) held = some t)
    (hu : pathTy σ t path = some u) (whole : runBorrow? p = none)
    (single : descriptorBorrow? (prm.storage src) p = none) : (rootTy r).bind σ.referent = some u := by
  have here := mem_bodyPositions hs
  have again := from_
  obtain ⟨is, w, x, rest, rhs, e, ak, kids, same, right, expr, atom, refers⟩ := from_
  obtain ⟨R, before, own, isExpr, ty, hty, hroot⟩ := let_typed reads hf map.toMapGiven here hs is kids right expr
  have hroot := hroot _ _ map.toMapGiven
  rw [same] at hroot
  have listed : ∀ {e}, e ∈ typedTrees s0.stmt → (pos, e) ∈ typedExprs f := fun h =>
    Listed.typed_at here hs (by rw [before]; exact h)
  have typed : (pos, e) ∈ typedExprs f := listed (Listed.trees_expr own isExpr)
  obtain ⟨ek, rfl⟩ := RootTypes.node_of isExpr (by decide)
  have atom : ek = [.node "atom" ak] := atom
  subst atom
  unfold referredPlace? at refers
  split at refers
  · next amp p' hak =>
    cases refers
    have hak : ak = [.node "borrow_expr" [amp, p]] := hak
    subst hak
    have outright : borrowedOutright (.node "expr" [.node "atom" [.node "borrow_expr" [amp, p]]]) = some p := by
      show (if (runBorrow? p).isSome = true then none else some p) = _
      rw [whole] <;> rfl
    obtain ⟨v, hv, target⟩ := reads.types.borrows f hf _ typed p ty outright hty
    unfold BorrowTarget at target
    rw [single] at target
    have target : sp.exprTy f pos (placeExpr p) = some v := target
    have atomOwn := own.kid R List.mem_cons_self (show "atom" ∈ RootTypes.exprNames by decide)
    have borrow := atomOwn.kid R List.mem_cons_self (show "borrow_expr" ∈ RootTypes.exprNames by decide)
    have isPlace : p.prod = "place" := RootTypes.borrow_place (borrow.derived R).self
    have place := borrow.kid R (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [isPlace]; decide)
    rw [part_typed map (listed (Listed.trees_place place isPlace)) hk hb below ht hu] at target
    cases target
    rw [hroot, Option.bind_some, hv]
  · next base hak =>
    cases refers
    obtain ⟨e1, e2⟩ := List.cons.inj (show [base, .node "psuffix" [wordLeaf "^"]] = _ from hk)
    subst e1 e2
    have ref : true = held := below.1
    subst ref
    have as : StepsAs [] path := below.2
    cases path with
    | cons _ _ => exact False.elim as
    | nil =>
      obtain rfl : t = u := Option.some.inj hu
      rw [← ht]
      exact (RootTypes.let_refers reads hf map.toMapGiven here hs again rfl hb (held := true) below rfl rfl).symm
  · cases refers

/-- An arm's binder that refers to a payload refers to the type the payload has
in the place the match reads. -/
theorem arm_part {payload : SPath} (hs : stmtAt f.body pos = some s0) (h : FromArm s0.stmt pos r p payload) {y : Tok}
    {steps : List Tree} {b : String} {held : Bool} {path : SPath} {t u v : σ.Ty}
    (hk : p.kids = .node "pbase" [.leaf y] :: steps) (hb : (scopeAt f pos).lookup y.text = some b)
    (below : Below steps held path) (ht : startTy (rootTy b) held = some t) (hu : pathTy σ t path = some u)
    (hv : pathTy σ u payload = some v) : (rootTy r).bind σ.referent = some v := by
  obtain ⟨e, k, a, w, field, b', found, through, ha, first, hb', rfl, rfl⟩ := h
  obtain ⟨own, other, node⟩ := arm_own reads hf hs (zipped_mem ha) found
  have R := RootTypes.root_of (RootTypes.stmt_derived reads hf hs)
  obtain ⟨place, isPlace⟩ := RootTypes.through_place R own through
  have typed : (pos, placeExpr p) ∈ typedExprs f := by
    refine Listed.typed_at (mem_bodyPositions hs) hs ?_
    rw [Listed.no_guard node (RootTypes.no_when (RootTypes.stmt_derived reads hf hs) other)]
    exact Listed.trees_place place isPlace
  have placed := part_typed map typed hk hb below ht hu
  have bare := RootTypes.stmt_bare (StatementNodes.down_stmtAt (RootTypes.each_down RootTypes.Derived)
    (RootTypes.body_derived reads hf) hs)
  have same : armsOf s0.stmt = armsOf s0 := RootTypes.arms_kids bare
  rw [same] at ha
  obtain ⟨u', given, fixed⟩ := map.toMapGiven.binding (mem_bodyPositions hs) hs (b := binderName b' (pos ++ [k]))
    (ty := if (scrutineeThrough? e).isSome then
      ((sp.exprTy f pos (dispatchedExpr e)).bind fun t =>
        pathTy σ t [.payload (((firstLeaf? a.kids).map (·.text)).getD "") field]).bind sp.refOf
      else (sp.exprTy f pos (dispatchedExpr e)).bind fun t =>
        pathTy σ t [.payload (((firstLeaf? a.kids).map (·.text)).getD "") field]) (by
      unfold introduced
      refine List.mem_append_right _ ?_
      dsimp only
      rw [found]
      exact List.mem_flatMap.2 ⟨(a, k), ha, List.mem_map.2 ⟨(field, b'), hb', rfl⟩⟩)
  have dispatched : dispatchedExpr e = placeExpr p := by
    unfold dispatchedExpr
    rw [through] <;> rfl
  rw [dispatched, placed, Option.bind_some, through, ite_eq_left (show (some p).isSome = true from rfl), first] at given
  have given : (pathTy σ u [.payload w.text field]).bind sp.refOf = some u' := given
  rw [hv, Option.bind_some] at given
  rw [fixed _ _ map.toMapGiven, Option.bind_some]
  exact reads.references v u' given

/-! ## The references on the way -/

omit reads hf map in
/-- What the source says of the type of a root a reference refers into: it is the
referent of a binding, of the type that refers to, or a binding, of its type. -/
def StartsAt (σ : StateSetting) (f : SourceFn) (rootTy : String → Option σ.Ty) (root : String) (t : Option σ.Ty) : Prop :=
  (∃ b ∈ bindingRoots f, root = referentName b ∧ (rootTy b).bind σ.referent = t) ∨ (root ∈ bindingRoots f ∧ rootTy root = t)

theorem within_part : ∀ (n : Nat) (at_ : SPos) (r : String) (rp : ReferentPlace),
    referentWithin f (fnPositions f) n at_ r = some rp → r ∈ bindingRoots f → rp.run = false → Unindexed rp.path →
      (∃ path, bindingOwner (prm.storage src) f n r path = none) →
        ∃ start, StartsAt σ f rootTy rp.root start ∧
          ∀ t0 t1, start = some t0 → pathTy σ t0 rp.path = some t1 → (rootTy r).bind σ.referent = some t1 := by
  intro n
  induction n with
  | zero =>
    intro at_ r rp h
    unfold referentWithin at h
    cases h
  | succ n ih =>
    intro at_ r rp h bound run plain ⟨given, owner⟩
    unfold referentWithin at h
    obtain ⟨_, h⟩ := guarded h
    split at h
    · next root static =>
      cases h
      refine ⟨_, .inl ⟨r, bound, static_name static, rfl⟩, fun t0 t1 e type => ?_⟩
      obtain rfl : t0 = t1 := Option.some.inj type
      exact e
    · obtain ⟨⟨formed, p, payload⟩, source, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next y steps hk =>
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨here, s0, hs, from_⟩ := source_of source
        have bound' := scope_root here hb
        -- One reference, from the place it is formed of.
        have one : ∀ {held : Bool} {path : SPath} {t u v : σ.Ty}, Below steps held path →
            descriptorBorrow? (prm.storage src) p = none → startTy (rootTy b) held = some t →
              pathTy σ t path = some u → pathTy σ u payload = some v → (rootTy r).bind σ.referent = some v := by
          intro held path t u v below single ht hu hv
          rcases from_ with ⟨from_, none_⟩ | from_
          · subst none_
            obtain rfl : u = v := Option.some.inj hv
            refine let_part reads hf map hs from_ hk hb below ht hu ?_ single
            cases run : runBorrow? p with
            | none => rfl
            | some borrow =>
              exfalso
              have ranged := (below.2.wildPath).2.2
              obtain ⟨last, isLast, ranges⟩ := run_ranged run
              have last := last_below hk below isLast (fun t h => by rw [h] at ranges; cases ranges)
              rw [below.1] at last
              have no := List.any_eq_false.1 ranged last (List.mem_of_getLast? last)
              exact no ranges
          · exact arm_part reads hf map hs from_ hk hb below ht hu hv
        -- The three ways a place starts.
        have direct : ∀ {sel : SPath}, (steps.head?.any isReferentStep) = false → rp.root = b →
            rp.path = sel ++ payload → wildPath steps = some sel → StepsAs steps sel →
              ∃ start, StartsAt σ f rootTy rp.root start ∧
                ∀ t0 t1, start = some t0 → pathTy σ t0 rp.path = some t1 → (rootTy r).bind σ.referent = some t1 := by
          intro sel no root path wild as
          have below : Below steps false sel := by
            refine ⟨?_, as⟩
            cases steps with
            | nil => rfl
            | cons s rest => simpa using no
          have single := (owner_none owner source hk (by rw [ite_eq_right (by rw [no]; decide)]; exact wild)).1
          refine ⟨_, .inr ⟨root ▸ bound', rfl⟩, fun t0 t1 e type => ?_⟩
          rw [root] at e
          rw [path, pathTy_append] at type
          obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.1 type
          exact one below single e hu hv
        cases steps with
        | nil =>
          obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
          cases start
          obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          obtain ⟨_, _, wild, as⟩ := below_parts (above := { root := b }) (below := []) wild run plain
          exact direct rfl rfl rfl wild as
        | cons s rest =>
          dsimp only at h
          split at h
          · next ref =>
            obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨above, inner, e⟩ := Option.map_eq_some_iff.1 start
            cases e
            obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            obtain ⟨noRun, noIndex, wild, as⟩ := below_parts (above := above) (below := rest) wild run plain
            have first : ((s :: rest).head?.any isReferentStep) = true := ref
            obtain ⟨single, deeper⟩ := owner_none owner source hk (by rw [ite_eq_left first]; exact wild)
            obtain ⟨start, starts, types⟩ := ih formed b above inner bound' noRun noIndex (deeper first b hb)
            refine ⟨start, starts, fun t0 t1 e type => ?_⟩
            have type : pathTy σ t0 (above.path ++ sel ++ payload) = some t1 := type
            rw [pathTy_append, pathTy_append] at type
            obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.1 type
            obtain ⟨t, ht, hu⟩ := Option.bind_eq_some_iff.1 hu
            exact one (held := true) ⟨by simp [ref], as⟩ single (types t0 t e ht) hu hv
          · next ref =>
            obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            cases start
            obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            obtain ⟨_, _, wild, as⟩ := below_parts (above := { root := b }) (below := s :: rest) wild run plain
            have no : ((s :: rest).head?.any isReferentStep) = false := by simpa using ref
            exact direct no rfl rfl wild as
      · cases h

/-- The path to a part a reference refers to leads from its root's type to the type
the reference refers to, where the acts take it for one place of the state. -/
theorem part_refers {rp : ReferentPlace} (h : selectedReferent (prm.storage src) f pos r = some rp)
    (run : rp.run = false) (plain : Unindexed rp.path) (bound : r ∈ bindingRoots f) :
    referentPlaceAt f pos r = some rp ∧ ∃ start, StartsAt σ f rootTy rp.root start ∧
      ∀ t0 t1, start = some t0 → pathTy σ t0 rp.path = some t1 → (rootTy r).bind σ.referent = some t1 := by
  obtain ⟨old, hit, eq⟩ := Option.map_eq_some_iff.1 h
  split at eq
  · next none_ =>
    subst eq
    exact ⟨hit, within_part reads hf map _ _ _ _ hit bound run plain ⟨_, none_⟩⟩
  · cases eq
    cases run

end

end Kernel.DescribeProof.KnownReferents
