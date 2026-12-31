module

public import Whitefoot.StatePlaces
public import Whitefoot.StateProof.Values

/-!
# The type a place's path reaches (#2031)

`placeActs` gives a place a path whose subscripts name the values of its
offsets, and the source types the place by a path whose subscripts stand for
any offset (`wildPath`), a page selector apart from a field (`reachedPath`).
Where the setting takes the place's steps as the rows do (`StepsSelect`) and
the acts' path reaches a type, the source's path reaches the same one
(`reached_of_path`). After a range step, whose run has the elements of the
place it is taken of, the same holds of the steps that follow the next
subscript (`after_range`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

variable {σ : StateSetting}

/-- A path with each subscript standing for any offset. -/
def anyOffset (path : SPath) : SPath := path.canonical fun _ => "*"

/-- The act's step `st` is the place's step `s`: a subscript of one atom, or a
field or payload step. -/
def StepAs (s : Tree) (st : SStep) : Prop :=
  hasNode s.kids "range_tail" = false ∧ selectsMany s = false ∧
    match st with
    | .index _ => wildStep s = some (.index "*") ∧ ∃ o a more, s.kids = .leaf o :: a :: more ∧ a.prod = "atom"
    | st => wildStep s = some st

/-- The act's path is the place's steps, one for one. -/
def StepsAs : List Tree → SPath → Prop
  | [], [] => True
  | s :: ss, st :: path => StepAs s st ∧ StepsAs ss path
  | _, _ => False

/-- The acts' path is the steps of a place below its base, or below the referent
its first step selects where `held` says that one does. -/
def Below (steps : List Tree) (held : Bool) (path : SPath) : Prop :=
  (steps.take 1).any isReferentStep = held ∧ StepsAs (if held = true then steps.drop 1 else steps) path

theorem StepAs.wild {s : Tree} {st : SStep} (h : StepAs s st) : ∃ st', anyOffset [st] = [st'] ∧ wildStep s = some st' := by
  cases st with
  | field f => exact ⟨_, rfl, h.2.2⟩
  | payload v f => exact ⟨_, rfl, h.2.2⟩
  | index i => exact ⟨_, rfl, h.2.2.1⟩

theorem anyOffset_cons (st : SStep) (path : SPath) : anyOffset (st :: path) = anyOffset [st] ++ anyOffset path := by
  cases st <;> rfl

theorem StepsAs.wildPath : ∀ {ss : List Tree} {path : SPath}, StepsAs ss path →
    Kernel.wildPath ss = some (anyOffset path) ∧ ss.any selectsMany = false ∧
      (ss.any fun s => hasNode s.kids "range_tail") = false
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | s :: ss, st :: path, ⟨h, hs⟩ => by
    obtain ⟨h1, h2, h3⟩ := StepsAs.wildPath hs
    obtain ⟨st', e, w⟩ := h.wild
    refine ⟨?_, ?_, ?_⟩
    · unfold Kernel.wildPath at h1 ⊢
      rw [List.filter_cons_of_pos (by rw [h.1]; rfl), List.mapM_cons, w, h1, anyOffset_cons, e]
      rfl
    · rw [List.any_cons, h.2.1, h2]
      rfl
    · rw [List.any_cons, h.1, h3]
      rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem StepsAs.append : ∀ {ss : List Tree} {path : SPath} {ss' : List Tree} {path' : SPath}, StepsAs ss path →
    StepsAs ss' path' → StepsAs (ss ++ ss') (path ++ path')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h, hs⟩, h' => ⟨h, hs.append h'⟩
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h

theorem pathTy_any (t : σ.Ty) (path : SPath) : pathTy σ t (anyOffset path) = pathTy σ t path :=
  StateProof.ValueActs.pathTy_canonical _ path t

/-- A step from which the setting's fields reach a type is no page selector. -/
theorem reached_no_page {prm : RowParams} {src : Source} {s : Tree} {ss : List Tree} {st : SStep} {t v : σ.Ty}
    (sel : StepsSelect prm src σ t (s :: ss)) (w : wildStep s = some st) (hv : pathTy σ t [st] = some v) :
    pageStep σ t s = false ∧ selectsPage σ t st = false := by
  have page : pageStep σ t s = selectsPage σ t st := by
    unfold pageStep
    rw [w]
    rfl
  suffices plain : selectsPage σ t st = false from ⟨page.trans plain, plain⟩
  cases hp : selectsPage σ t st with
  | false => rfl
  | true =>
    rw [StepsSelect, ite_eq_left (page.trans hp)] at sel
    cases st with
    | field f =>
      unfold selectsPage at hp
      rw [Bool.and_eq_true] at hp
      rw [eq_of_beq hp.1] at hv
      simp only [pathTy, sel.1, Option.bind_none] at hv
      cases hv
    | payload _ _ => cases hp
    | index _ => cases hp

/-- The steps before a place's last one are no page selector's where the acts'
path reaches a type by the setting's fields. -/
theorem reached_of_path {prm : RowParams} {src : Source} (pageTy : σ.Ty → Option σ.Ty) :
    ∀ {ss : List Tree} {path : SPath} {t u : σ.Ty}, StepsSelect prm src σ t ss → StepsAs ss path →
      pathTy σ t path = some u → reachedPath pageTy t (anyOffset path) = some u
  | [], [], t, u, _, _, h => h
  | s :: ss, st :: path, t, u, sel, ⟨as, rest⟩, h => by
    obtain ⟨st', e, w⟩ := as.wild
    have first : pathTy σ t [st] = pathTy σ t [st'] := by rw [← e, pathTy_any]
    rw [pathTy_cons] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨page, plain⟩ := reached_no_page sel w (first.symm.trans hv)
    rw [anyOffset_cons, e, List.singleton_append, reachedPath.eq_def]
    dsimp only
    rw [ite_eq_right (by rw [plain]; decide), reachTy_of_path (first.symm.trans hv), Option.bind_some]
    rw [stepsSelect_cons page] at sel
    cases ss with
    | nil =>
      cases path with
      | nil => exact h
      | cons _ _ => exact False.elim rest
    | cons s' ss =>
      obtain ⟨x, hx, sel⟩ := sel.2.2 as.1 (by simp) st' w
      rw [reachTy_of_path (first.symm.trans hv)] at hx
      cases hx
      exact reached_of_path pageTy sel rest h
  | [], _ :: _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, h, _ => False.elim h

/-- No type is reached along a place's steps by the setting's fields where they
reach none by its last step. -/
theorem untyped_last {prm : RowParams} {src : Source} {s : Tree}
    (ends : ∀ (t u : σ.Ty) (st : SStep), StepSelects prm src σ t true s → wildStep s = some st → pathTy σ t [st] ≠ some u) :
    ∀ {ss : List Tree} {path : SPath} {t u : σ.Ty}, StepsSelect prm src σ t ss → StepsAs ss path →
      ss.getLast? = some s → pathTy σ t path ≠ some u
  | [], _, _, _, _, _, last, _ => by cases last
  | _ :: _, [], _, _, _, h, _, _ => False.elim h
  | a :: ss, st :: path, t, u, sel, ⟨as, rest⟩, last, h => by
    obtain ⟨st', e, w⟩ := as.wild
    have first : pathTy σ t [st] = pathTy σ t [st'] := by rw [← e, pathTy_any]
    rw [pathTy_cons] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    have hv' := first.symm.trans hv
    rw [stepsSelect_cons (reached_no_page sel w hv').1] at sel
    cases ss with
    | nil =>
      have is : a = s := Option.some.inj last
      rw [is] at sel w
      exact ends t v st' sel.1 w hv'
    | cons s' ss =>
      obtain ⟨x, hx, sel⟩ := sel.2.2 as.1 (by simp) st' w
      rw [reachTy_of_path hv'] at hx
      cases hx
      exact untyped_last ends sel rest (by simpa using last) h

/-- So where the last step names a measure. -/
theorem measured_untyped {prm : RowParams} {src : Source} {s : Tree} {o g : Tok} {how : MeasureRead}
    (kids : s.kids = [.leaf o, .leaf g]) (measured : prm.measure src s = some how) {ss : List Tree} {path : SPath}
    {t u : σ.Ty} (sel : StepsSelect prm src σ t ss) (as : StepsAs ss path) (last : ss.getLast? = some s) :
    pathTy σ t path ≠ some u := by
  refine untyped_last (fun t u st sel w hu => ?_) sel as last
  simp only [StepSelects, kids, ↓reduceIte, measured] at sel
  simp only [wildStep, kids] at w
  split at w
  · cases w
    simp only [pathTy, sel.1, Option.bind_none] at hu
    cases hu
  · cases w

/-- And where it is a subscript by a key, whose base is a map. -/
theorem keyed_untyped {prm : RowParams} {src : Source} {s : Tree} {o c : Tok} {a : List Tree} {k : KeyOffset}
    (kids : s.kids = [.leaf o, .node "atom" a, .leaf c]) (key : prm.key src s = some k) {ss : List Tree} {path : SPath}
    {t u : σ.Ty} (sel : StepsSelect prm src σ t ss) (as : StepsAs ss path) (last : ss.getLast? = some s) :
    pathTy σ t path ≠ some u := by
  refine untyped_last (fun t u st sel w hu => ?_) sel as last
  unfold StepSelects at sel
  rw [kids] at sel
  have sel : SubscriptSelects prm src σ t s ∧ KeySelects prm src σ t s := sel
  unfold wildStep at w
  rw [kids] at w
  dsimp only at w
  split at w
  · cases w
    simp only [pathTy, (sel.2 k key).2.1, Option.bind_none] at hu
    cases hu
  · cases w

/-- The last step of a place that names a measure. -/
theorem measured_last {prm : RowParams} {src : Source} {p : Tree} (h : (measured? prm src p).isSome = true) :
    ∃ s o g how, p.kids.getLast? = some s ∧ s.kids = [.leaf o, .leaf g] ∧ prm.measure src s = some how := by
  unfold measured? namedLast? at h
  cases last : p.kids.getLast? with
  | none =>
    rw [last] at h
    cases h
  | some s =>
    rw [last] at h
    dsimp only at h
    split at h
    · next o g kids =>
      cases measured : prm.measure src s with
      | none =>
        rw [Option.bind_some, measured] at h
        cases h
      | some how => exact ⟨s, o, g, how, rfl, kids, measured⟩
    · cases h

/-- A range step selects no page. -/
theorem range_no_page {t : σ.Ty} {s : Tree} (range : hasNode s.kids "range_tail" = true) : pageStep σ t s = false := by
  unfold pageStep
  cases h : wildStep s with
  | none => rfl
  | some st =>
    unfold wildStep at h
    split at h
    · next o f hk =>
      rw [hk] at range
      simp [hasNode, Tree.prod] at range
    · next o v o' f hk =>
      rw [hk] at range
      simp [hasNode, Tree.prod] at range
    · split at h
      · cases h
        rfl
      · cases h
    · cases h

/-- What the steps after a run's first subscript `next` select: they start from an
element of the place the run is taken of, which no key selects. -/
def AfterElement (prm : RowParams) (src : Source) (σ : StateSetting) (base : σ.Ty) (next : Tree) (rest : List Tree) :
    Prop :=
  ∀ e, σ.element base = some e → prm.key src next = none ∧ StepsSelect prm src σ e rest

theorem index_kids {s : Tree} {i : String} (h : StepAs s (.index i)) :
    ∃ o a more, s.kids = .leaf o :: .node "atom" a :: more := by
  obtain ⟨o, a, more, hk, ha⟩ := h.2.2.2
  cases a with
  | leaf t => exact absurd ha (by simp [Tree.prod])
  | node p ks => cases ha; exact ⟨o, ks, more, hk⟩

theorem reached_index (pageTy : σ.Ty → Option σ.Ty) {u v : σ.Ty} (elem : σ.element u = some v) (j : String)
    (path : SPath) : reachedPath pageTy u (anyOffset (.index j :: path)) = reachedPath pageTy v (anyOffset path) := by
  show reachedPath pageTy u (.index "*" :: anyOffset path) = _
  rw [reachedPath.eq_def]
  dsimp only
  rw [ite_eq_right (fun h => by cases h),
    reachTy_of_path (show pathTy σ u [.index "*"] = some v by simp only [pathTy, elem, Option.bind_some]),
    Option.bind_some]

mutual
/-- Below a run taken of the place the steps `above` reach, the steps after the
next subscript start from an element of that place. -/
theorem after_range {prm : RowParams} {src : Source} {pageTy : σ.Ty → Option σ.Ty} (pages : PageTypes pageTy)
    {s next : Tree} {i : String} {rest : List Tree} (range : hasNode s.kids "range_tail" = true)
    (sub : StepAs next (.index i)) : ∀ (above : List Tree) (path : SPath) (t base : σ.Ty),
      StepsSelect prm src σ t (above ++ s :: next :: rest) → StepsAs above path →
      reachedPath pageTy t (anyOffset path) = some base → AfterElement prm src σ base next rest
  | [], [], t, base, sel, _, h => by
    have h : some t = some base := h
    cases h
    rw [List.nil_append, stepsSelect_cons (range_no_page range)] at sel
    have sel := sel.2.1 range
    have plain : pageStep σ t next = false := by
      unfold pageStep
      rw [sub.2.2.1]
      rfl
    rw [stepsSelect_cons plain] at sel
    intro e he
    refine ⟨?_, ?_⟩
    · obtain ⟨o, ks, more, hk⟩ := index_kids sub
      have own := sel.1
      unfold StepSelects at own
      cases more with
      | nil =>
        rw [hk] at own
        have own : SubscriptSelects prm src σ t next ∧ KeySelects prm src σ t next := own
        exact Option.eq_none_iff_forall_ne_some.2 fun k key => by
          rw [(own.2 k key).2.1] at he
          cases he
      | cons c more =>
        rw [hk] at own
        have own : SubscriptSelects prm src σ t next ∧ KeySelects prm src σ t next := own
        exact Option.eq_none_iff_forall_ne_some.2 fun k key => by
          rw [(own.2 k key).2.1] at he
          cases he
    cases rest with
    | nil => rw [StepsSelect]; trivial
    | cons r rest =>
      obtain ⟨u, hu, sel⟩ := sel.2.2 sub.1 (by simp) _ sub.2.2.1
      rw [reachTy_of_path (show pathTy σ t [.index "*"] = some e by simp only [pathTy, he, Option.bind_some])] at hu
      cases hu
      exact sel
  | a :: above, st :: path, t, base, sel, ⟨as, steps⟩, h => by
    obtain ⟨st', e, w⟩ := as.wild
    have page : pageStep σ t a = selectsPage σ t st' := by
      unfold pageStep
      rw [w]
      rfl
    rw [anyOffset_cons, e, List.singleton_append, reachedPath.eq_def] at h
    dsimp only at h
    cases hp : selectsPage σ t st' with
    | false =>
      rw [ite_eq_right (by rw [hp]; decide)] at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      rw [List.cons_append, stepsSelect_cons (page.trans hp)] at sel
      obtain ⟨x, hx, sel⟩ := sel.2.2 as.1 (by simp) st' w
      rw [hu] at hx
      cases hx
      exact after_range pages range sub above path u base sel steps h
    | true =>
      rw [ite_eq_left hp] at h
      rw [List.cons_append, StepsSelect, ite_eq_left (page.trans hp)] at sel
      have sel := sel.2.2
      have cut : above = [] ∨ ∃ b above', above = b :: above' := by
        cases above with
        | nil => exact .inl rfl
        | cons b l => exact .inr ⟨b, l, rfl⟩
      rcases cut with cut | ⟨b, above', cut⟩
      · rw [cut] at steps
        cases path with
        | nil =>
          have h : (none : Option σ.Ty) = some base := h
          cases h
        | cons _ _ => exact False.elim steps
      · have shorter : above'.length < above.length := by
          rw [cut]
          exact Nat.lt_succ_self _
        rw [cut] at steps sel
        cases path with
        | nil => exact False.elim steps
        | cons st2 path =>
          obtain ⟨bs, steps⟩ := steps
          cases st2 with
          | field f =>
            have wb : wildStep b = some (.field f) := bs.2.2
            rw [List.cons_append, PagesSelect.eq_def] at sel
            dsimp only at sel
            unfold wildStep at wb
            split at wb
            · next o g hk =>
              rw [hk] at sel
              exact absurd sel.2.1 (by simp)
            · split at wb <;> cases wb
            · split at wb <;> cases wb
            · cases wb
          | payload v f =>
            cases path <;> (have h : (none : Option σ.Ty) = some base := h; cases h)
          | index j =>
            obtain ⟨o, ks, more, hk⟩ := index_kids bs
            rw [List.cons_append, PagesSelect.eq_def] at sel
            dsimp only at sel
            rw [hk] at sel
            have h' : (pageTy t).bind (fun u => reachedPath pageTy u (anyOffset path)) = some base := by
              cases path <;> exact h
            obtain ⟨u, hu, h'⟩ := Option.bind_eq_some_iff.1 h'
            obtain ⟨el, h1, h2⟩ := pages t u hu
            exact after_page pages range sub above' path t u base (h1.trans h2.symm) sel.2.2 steps h'
  | [], _ :: _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, h, _ => False.elim h
termination_by above => above.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

/-- The same from a page of the type `t`, whose own type `u` has its
elements. -/
theorem after_page {prm : RowParams} {src : Source} {pageTy : σ.Ty → Option σ.Ty} (pages : PageTypes pageTy)
    {s next : Tree} {i : String} {rest : List Tree} (range : hasNode s.kids "range_tail" = true)
    (sub : StepAs next (.index i)) : ∀ (above : List Tree) (path : SPath) (t u base : σ.Ty), σ.element t = σ.element u →
      PageSelects prm src σ t (above ++ s :: next :: rest) → StepsAs above path →
      reachedPath pageTy u (anyOffset path) = some base → AfterElement prm src σ base next rest
  | [], [], t, u, base, same, sel, _, h => by
    have h : some u = some base := h
    cases h
    rw [List.nil_append, PageSelects.eq_def] at sel
    dsimp only at sel
    split at sel
    · next hk =>
      rw [hk] at range
      simp [hasNode, Tree.prod] at range
    · next hk =>
      have sel := sel.2.1 (by first | exact range | (rw [← hk]; exact range))
      obtain ⟨o, ks, more, hk⟩ := index_kids sub
      rw [PageSelects.eq_def] at sel
      dsimp only at sel
      rw [hk] at sel
      have plain := sub.1
      rw [hk] at plain
      have key := sel.1.2
      obtain ⟨e, he, sel⟩ := sel.2.2 plain
      intro e' he'
      rw [← same, he] at he'
      cases he'
      exact ⟨key, sel⟩
    · exact False.elim sel
  | a :: above, st :: path, t, u, base, same, sel, ⟨as, steps⟩, h => by
    rw [List.cons_append, PageSelects.eq_def] at sel
    dsimp only at sel
    split at sel
    · exact absurd sel.2.1 (by simp)
    · next hk =>
      obtain ⟨e, he, sel⟩ := sel.2.2 (by first | exact as.1 | (rw [← hk]; exact as.1))
      have index : ∃ j, st = .index j := by
        cases st with
        | index j => exact ⟨j, rfl⟩
        | field f =>
          have w : wildStep a = some (.field f) := as.2.2
          unfold wildStep at w
          rw [hk] at w
          dsimp only at w
          split at w <;> cases w
        | payload v f =>
          have w : wildStep a = some (.payload v f) := as.2.2
          unfold wildStep at w
          rw [hk] at w
          dsimp only at w
          split at w <;> cases w
      obtain ⟨j, rfl⟩ := index
      have h' := (reached_index pageTy (same.symm.trans he) j path).symm.trans h
      exact after_range pages range sub above path e base sel steps h'
    · exact False.elim sel
  | [], _ :: _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, _, _, h, _ => False.elim h
termination_by above => above.length
decreasing_by all_goals (simp only [List.length_cons]; omega)
end

end Kernel.DescribeProof.RootTypes
