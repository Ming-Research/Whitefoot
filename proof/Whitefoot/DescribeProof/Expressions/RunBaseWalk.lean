module

public import Whitefoot.DescribeProof.Expressions.ExchangeBorrow
public import Whitefoot.DescribeProof.Expressions.ExchangeKept
public import Whitefoot.DescribeProof.Expressions.ExchangeOperandTypes
public import Whitefoot.DescribeProof.Expressions.RunBaseTypes
public import Whitefoot.DescribeProof.Expressions.RunElements

/-!
# The walk of the base of a run

An operand below a range step walks the run's base first, as the place it is, and then the
endpoints and the steps after them (`operand_base`). What it walks after the base only
empties roots (`ranged_words`), so the base is still in the store there. The act that forms
the run uses the base (`base_used`). At the end the operand's place is what its path selects
from the run that the acts formed (`run_end`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend

/-- A place above one that exists is there. -/
theorem exists_above {s : Store} {p a : Place} (over : p.covers a = true) (there : s.placeExists a = true) :
    s.placeExists p = true := by
  obtain ⟨root, front⟩ := StateProof.covers_iff.1 over
  have rooted : s.rootExists p.root = true := by
    rw [← root]
    unfold Store.placeExists at there
    simp only [Bool.and_eq_true] at there
    exact there.1.1
  obtain ⟨more, split⟩ := front
  cases more with
  | nil =>
    rw [List.append_nil] at split
    obtain rfl : p = a := by
      obtain ⟨pr, pp⟩ := p
      obtain ⟨ar, ap⟩ := a
      dsimp only at root split
      rw [root, split]
    exact there
  | cons i more =>
    obtain ⟨v, value⟩ := RowLastBinding.owned_prefix (r := a.root) (p := a.path) there p.path.length (by
      rw [← split, List.length_append, List.length_cons]
      omega)
    rw [← split, List.take_left, root] at value
    exact exists_of_value rooted value

/-- A single part that is a word has no range step among it. -/
theorem word_no_range {n : String} {t : Tok} {above rest : List Tree} {step : Tree}
    (same : [Tree.node n [.leaf t]] = above ++ step :: rest) (range : hasNode step.kids "range_tail" = true) : False := by
  cases above with
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj same
    exact absurd range (by simp [hasNode, Tree.kids, Tree.prod])
  | cons a more => exact absurd (List.cons.inj same).2.symm (by simp)

namespace RowReach

section Rows

variable {Q : Type} {r : StrandReach} {prm : RowParams} {source : Source} {act : ActId}
  {names : List (String × String)}

/-- The base of a run is walked as a place, but where it is all that a binding refers to. -/
theorem base_row {above : List Tree} (steps : BaseSteps above) (more : ∀ a t, above = [a] → a.kids ≠ [.leaf t])
    (b : Place) (g : Nat) : ∃ m, ∀ J : Held × Nat → Row Q,
      withBase prm source act names b (g + 1) above J =
        withSteps prm source act names (g + 1) { place := b } above fun q => J (q.borrowed, m) := by
  rcases steps with rfl | ⟨a, mid, rfl, first, each⟩
  · refine ⟨g, fun J => ?_⟩
    exact (withSteps_nil (prm := prm) (source := source) (act := act) (names := names) g { place := b }
      fun q : KeyedPlace => J (q.borrowed, g)).symm
  · rcases first with ⟨t, kids⟩ | taken
    · cases mid with
      | nil => exact absurd kids (more a t rfl)
      | cons c cs =>
        have is : isReferentStep a = true := by
          unfold isReferentStep
          rw [kids]
        refine ⟨g - cs.length - 1 - 1, fun J => ?_⟩
        exact (withBase_referent is).trans (withSteps_referent (prm := prm) (source := source) (act := act)
          (names := names) kids g { place := b } (c :: cs) fun q : KeyedPlace =>
            J (q.borrowed, g - cs.length - 1 - 1)).symm
    · have no : ¬ isReferentStep a = true := by
        rw [taken.not_referent]
        decide
      exact ⟨g - mid.length - 1, fun J => withBase_steps no⟩

/-- An operand below a range step walks the base of the run, and then the rest from the
place that gave. -/
theorem operand_base {o p base : Tree} (atom : o.prod = "atom") (refers : referredPlace? o = some p)
    (single : runBorrow? p = none) (key : entriesBorrow? (prm.key source) p = none)
    (plain : ∀ b, o = .node "atom" [.node "borrow_expr" [b, p]] →
      measured? prm source p = none ∧ descriptorBorrow? (prm.storage source) p = none)
    {x : Tok} {above rest : List Tree} {step lo hi : Tree}
    (kids : p.kids = .node "pbase" [.leaf x] :: (above ++ step :: rest))
    (baseKids : base.kids = .node "pbase" [.leaf x] :: above) (steps : BaseSteps above)
    (more : ∀ a t, above = [a] → a.kids ≠ [.leaf t]) (range : RunStep step lo hi) {b : String}
    (scope : List.lookup x.text names = some b) {fuel : Nat} {s s' : Store} {es : List RowEvent} {pl : Place}
    {ks : List Place} (walk : Walks (Q := Q) r s (withAtom prm source act names fuel o) (.gives s' es (.ref pl ks))) :
    ∃ (F : Nat) (J : (Held → Row Q) → KeyedPlace → Row Q) (u : Store) (es₁ : List RowEvent) (kp : KeyedPlace)
      (m : Nat) (es₂ : List RowEvent) (q : KeyedPlace),
      (∀ k, withAtom prm source act names fuel o k = withPlace prm source act names F base (J k)) ∧
        Walks (Q := Q) r s (withPlace prm source act names F base) (.gives u es₁ kp) ∧
          Walks (Q := Q) r u (fun k => withRanged prm source act names step rest k (kp.borrowed, m)) (.gives s' es₂ q) ∧
            pl = q.place := by
  have form : ∃ g, ∀ k : Held → Row Q, withAtom prm source act names fuel o k =
      withSteps prm source act names (g + 1) { place := Place.binding act b } (above ++ step :: rest)
        fun q => k q.borrowed := by
    obtain ⟨cs, rfl⟩ := RootTypes.node_of atom (by decide)
    cases fuel with
    | zero => exact (no_stop (why := "an atom nested deeper than its tokens") walk fun k => by rw [withAtom]).elim
    | succ fuel =>
    unfold referredPlace? at refers
    split at refers
    · next b' t' shape =>
      have shape : cs = [.node "borrow_expr" [b', t']] := shape
      subst cs
      cases refers
      obtain ⟨measure, descriptor⟩ := plain b' rfl
      have form := fun k : Held → Row Q =>
        withAtom_borrow (act := act) (names := names) (fuel := fuel) (n := .node "atom" [.node "borrow_expr" [b', p]])
          rfl single key descriptor (fun e is => by rw [measure] at is; cases is) k
      cases fuel with
      | zero => exact (no_stop walk fun k => (form k).trans (withPlace_zero _ _)).elim
      | succ fuel =>
        cases fuel with
        | zero =>
          exact (no_stop walk fun k => (form k).trans ((withPlace_steps kids scope 0 _).trans (withSteps_zero _ _ _))).elim
        | succ fuel => exact ⟨fuel, fun k => (form k).trans (withPlace_steps kids scope (fuel + 1) _)⟩
    · next top shape =>
      have shape : cs = [.node "place" [top]] := shape
      subst cs
      cases refers
      exact (word_no_range (List.cons.inj kids).2 range.ranged).elim
    · cases refers
  obtain ⟨g, form⟩ := form
  obtain ⟨m, same⟩ := base_row (Q := Q) (prm := prm) (source := source) (act := act) (names := names) steps more
    (Place.binding act b) g
  let J : (Held → Row Q) → KeyedPlace → Row Q := fun k q =>
    withRanged prm source act names step rest (fun q' => k q'.borrowed) (q.borrowed, m)
  have whole : ∀ k, withAtom prm source act names fuel o k = withPlace prm source act names (g + 1 + 1) base (J k) := by
    intro k
    show withAtom prm source act names fuel o k = withPlace prm source act names (g + 1 + 1) base fun q =>
      withRanged prm source act names step rest (fun q' => k q'.borrowed) (q.borrowed, m)
    rw [form k, withSteps_ranged steps range rest _ _ (g + 1), same, withPlace_steps baseKids scope (g + 1)]
  have placeEnds : Ends (P := Q) r (withPlace prm source act names (g + 1 + 1) base) := by
    have is : (withPlace prm source act names (g + 1 + 1) base : (KeyedPlace → Row Q) → Row Q) =
        withSteps prm source act names (g + 1) { place := Place.binding act b } above :=
      funext fun k => withPlace_steps baseKids scope (g + 1) k
    rw [is]
    exact ends_steps _ _ _
  have rangedEnds : ∀ q : KeyedPlace, Ends (P := Q) r fun k : KeyedPlace → Row Q =>
      withRanged prm source act names step rest k (q.borrowed, m) := fun q => ends_range m q.borrowed step rest
  have giveEnds : ∀ q : KeyedPlace, Ends (P := Q) r fun k : Held → Row Q => k q.borrowed := fun q => Ends.gives q.borrowed
  have walk : Walks (Q := Q) r s (fun k => withPlace prm source act names (g + 1 + 1) base fun q => J k q)
      (.gives s' es (.ref pl ks)) := fun k acc => by
    have here := walk k acc
    rw [whole k] at here
    exact here
  obtain ⟨u, es₁, kp, es₂, one, two⟩ := walk_parts (V := fun q k => J k q) placeEnds
    (fun q => Ends.andThen (V := fun (q' : KeyedPlace) (k : Held → Row Q) => k q'.borrowed) (rangedEnds q) giveEnds) walk
  obtain ⟨u₂, es₃, q, es₄, three, four⟩ := walk_parts
    (W := fun k => withRanged prm source act names step rest k (kp.borrowed, m))
    (V := fun (q' : KeyedPlace) (k : Held → Row Q) => k q'.borrowed) (rangedEnds kp) giveEnds two
  have last : Walks (Q := Q) r u₂ (fun k : Held → Row Q => k q.borrowed) (.gives u₂ [] q.borrowed) := fun k acc => by
    rw [List.append_nil]
  obtain ⟨here, _, same⟩ := WalkEnd.gives.inj (Walks.unique four last)
  subst here
  exact ⟨g + 1 + 1, J, u, es₁, kp, m, es₃, q, whole, one, three, (Held.ref.inj same).1⟩

end Rows

/-- What an operand walks from the base of a run to an element and on by ordinary steps only
takes words. -/
private theorem once_words {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)} {Q : Type}
    {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId} (keys : rd.key = prm.key src)
    (measures : rd.measure = measured? prm src) (plain : r.redirect = []) {x l h : Tree}
    (ends : RunStep x l h) {nlo nhi name lo hi : String} {fl fu fs j : Nat}
    {ls us as : List (Act (R.setting program))} (lower : atomActs rd nlo fl l = some (ls, lo))
    (upper : atomActs rd nhi fu h = some (us, hi)) {rest : List Tree} {path : SPath}
    (after : stepsActs rd name fs j rest = some (as, path)) {base : Held} {m : Nat} {s t : Store} {es : List RowEvent}
    {q : KeyedPlace} (walk : Walks (Q := Q) r s (withRangeStep prm src act rd.names m base x rest) (.gives t es q)) :
    Emptied s t := by
  have ranged : execRow r (withRangeStep prm src act rd.names m base x rest (fun _ => .finish (.ret []))) s [] =
      .ok t ([] ++ es) (Control.ret (P := Q) []) := walk (fun _ => .finish (.ret [])) []
  have atoms := fun n => ExchangeWords.atoms (Q := Q) (r := r) (act := act) keys measures plain n
  cases m with
  | zero => rw [withRangeStep_zero, execRow] at ranged; cases ranged
  | succ m =>
    rw [withRangeStep_ends ends] at ranged
    unfold withEnds at ranged
    obtain ⟨u, _, _, both, last⟩ := ExchangeWords.endpoints (atoms m) lower upper ranged
    cases m with
    | zero => rw [withElement_zero, execRow] at last; cases last
    | succ m =>
      obtain ⟨_, _, _, final, done⟩ := ExchangeWords.element keys (fun n _ => atoms n) after last
      rw [execRow] at done
      cases done
      exact both.emptied.trans final.emptied

/-- What an operand walks after the base of its first run only takes words. -/
theorem ranged_words {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)} {Q : Type}
    {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId} (keys : rd.key = prm.key src)
    (measures : rd.measure = measured? prm src) (plain : r.redirect = []) {x l h : Tree}
    (ends : RunStep x l h) {nlo nhi lo hi : String} {fl fu : Nat}
    {ls us : List (Act (R.setting program))} (lower : atomActs rd nlo fl l = some (ls, lo))
    (upper : atomActs rd nhi fu h = some (us, hi)) {rest : List Tree} {path : SPath}
    (after : RunTail rd rest path) {base : Held} {m : Nat} {s t : Store} {es : List RowEvent}
    {q : KeyedPlace} (walk : Walks (Q := Q) r s (withRangeStep prm src act rd.names m base x rest) (.gives t es q)) :
    Emptied s t := by
  induction after generalizing x l h nlo nhi lo hi fl fu ls us base m s t es q with
  | last gives => exact once_words keys measures plain ends lower upper gives walk
  | @more _ _ _ _ _ _ _ _ _ i x' _ _ mid rest _ _ _ path back gives range' lower' upper' _ ih =>
    have form : (withRangeStep prm src act rd.names m base x ((i :: mid) ++ x' :: rest) :
        (KeyedPlace → Row Q) → Row Q) = fun k => withRangeStep prm src act rd.names m base x (i :: mid) fun q =>
          withRangeStep prm src act rd.names (m - 1 - mid.length - 1 - 1) q.borrowed x' rest k :=
      funext fun k => withRangeStep_next ends range' i mid rest (steps_shapes gives) m base k
    rw [form] at walk
    obtain ⟨_, _, _, _, one, two⟩ := walk_parts
      (V := fun q k => withRangeStep prm src act rd.names (m - 1 - mid.length - 1 - 1) q.borrowed x' rest k)
      (ends_range _ _ _ _) (fun _ => ends_range _ _ _ _) walk
    exact (once_words keys measures plain ends lower upper gives one).trans (ih range' lower' upper' two)

end RowReach

/-! ## The act that forms the run -/

section Acts

open RootTypes StateProof.ValueActs

variable {σ : StateSetting} {rd : ActReads σ}

/-- The base of a run is in use at the act that forms the run, where that act goes to it. -/
theorem base_used (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name lo hi : String} {fuel : Nat}
    {run : RunBorrow} {e : Tree} {bs ls us form : List (Act σ)} {at_ : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at_ ls lo us hi ty made form)
    (good : st.actsFormed (bs ++ ((ls ++ us) ++ form)) = true) (still : Formed.Rootless (ls ++ us))
    (how : (∃ root, at_.root = some root ∧ made.place = some (root, at_.path)) ∨
      (at_.root = none ∧ made.place = none ∧ made.below = at_.path ∧ at_.path ≠ [] ∧ ∃ parent t,
        at_.through = some parent ∧ made.parent = some parent ∧
          (st.applyAll bs).tyOf ((st.applyAll bs).canon parent) = some t)) (more : List (Act σ)) :
    at_.InUse (st.applyAll bs) (((ls ++ us) ++ form) ++ more) := by
  obtain ⟨front, back⟩ := RootTypes.formed_append good
  obtain ⟨mid, last⟩ := RootTypes.formed_append back
  have well := applyAll_wf laws (wellFormed_iff.1 wf) front
  have forms := parts.forms
  rcases how with ⟨root, own, place⟩ | ⟨none_, place, below, some_, parent, t, through, from_, typed⟩
  · cases forms with
    | known root' path place' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (place.symm.trans place'))
      have one := formed_one last
      simp only [Act.formedIn, Bool.and_eq_true] at one
      have leads := one.1.1.1.2
      have version : ((st.applyAll bs).rootVer root).isSome = true := by
        cases type : ((st.applyAll bs).applyAll (ls ++ us)).versionType root at_.path with
        | none => simp [State.referenceRange, type] at leads
        | some u =>
          obtain ⟨_, _, ver, top, _⟩ := versionType_spec type
          obtain ⟨_, now, _⟩ := rootTyOf_ver (rootTyOf_back laws well mid still (rootTyOf_some ver top))
          rw [now]
          rfl
      refine ⟨fun _ r is => ?_, .inr ⟨_, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
        ⟨.root root, at_.path⟩, by simp [PlaceAt.paths, own], [], by simp [Act.place?]⟩, fun no => ?_⟩
      · cases own.symm.trans is
        exact version
      · rw [own] at no
        cases no
    | part _ place' => rw [place] at place'; cases place'
    | below _ _ place' => rw [place] at place'; cases place'
  · cases forms with
    | known _ _ place' => rw [place] at place'; cases place'
    | part _ _ _ empty => exact absurd (below.symm.trans empty) some_
    | below parent' baseTy _ from' _ _ =>
      obtain rfl : parent = parent' := Option.some.inj (from_.symm.trans from')
      have known := placesKnown_act (act := .refPart (name ++ " base") parent made.below baseTy) (path := made.below) rfl (Bool.and_eq_true_iff.1 last).1
      refine ⟨fun no => ?_, .inr ⟨_, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
        ⟨.through parent, at_.path⟩, by simp [PlaceAt.paths, through], [], by simp [Act.place?, below]⟩,
        fun _ ref is => ?_⟩
      · rw [through] at no
        cases no
      · cases through.symm.trans is
        exact placesKnown_before laws (wellFormed_iff.2 well) mid typed known

/-- The place of an operand below a run is what its path selects from the run the acts formed,
which its name still holds, and the path has the operand's type. -/
theorem run_end (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name : String} {fuel : Nat}
    {run : RunBorrow} {e : Tree} {as tail : List (Act σ)} {made : RunSource}
    (formed : runActs rd name fuel run e = some (as, made)) (good : st.actsFormed (as ++ tail) = true) {z : PlaceAt}
    (through : z.through = some name) {c : ArrivalAt σ} {v : SValuation} {pl : Place}
    (is_ : z.Is (st.applyAll (as ++ tail)) c v pl) {ty : σ.Ty} (type : PathTyped (st.applyAll (as ++ tail)) z ty) :
    ∃ t target idx b es ks, rd.exprTy e = some t ∧ σ.referent t = some target ∧
      contentIn (evalAll σ v (st.applyAll (as ++ tail))) ((st.applyAll (as ++ tail)).canon name) = some (.range b es ks) ∧
        selectedPlace σ c.store idx target (.range b es ks) (z.path.canonical (st.applyAll (as ++ tail)).canon) = some pl ∧
          pathTy σ target (z.path.canonical (st.applyAll (as ++ tail)).canon) = some ty := by
  obtain ⟨⟨tg, _, goes⟩, _⟩ := is_.2 name through
  obtain ⟨g, tr, target, content, typed, refers, sel⟩ := HeldReferences.through_parts goes
  obtain ⟨front, back⟩ := RootTypes.formed_append good
  have start := wellFormed_iff.1 wf
  obtain ⟨t, expr, runs⟩ := run_value laws formed start front
  have runs := runs.keep (keeps_acts laws (applyAll_wf laws start front) back)
  rw [← State.applyAll_append] at runs
  obtain ⟨b, es, ks, rfl⟩ := run_content (wellFormed_iff.2 (applyAll_wf laws start good)) runs content
  obtain rfl : tr = t := Option.some.inj (typed.symm.trans runs.1)
  obtain ⟨end_, reached⟩ := selected_path_type sel
  have eq : end_ = ty := by
    refine type.through name end_ through ?_
    have saved : valueTy (st.applyAll (as ++ tail)) name = some tr := runs.1
    rw [saved, Option.bind_some, refers, Option.bind_some]
    exact (pathTy_canonical _ _ _).symm.trans reached
  subst eq
  exact ⟨tr, target, _, b, es, ks, expr, refers, content, sel, reached⟩

end Acts

end DescribeProof
end Kernel
