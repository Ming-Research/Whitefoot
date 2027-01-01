module

public import Whitefoot.StateSource

/-!
# The parts of the acts of a place and of a run (part L8, #2200)

`place_cases` gives the parts of a place's acts: the steps below its binding, or below what
a reference binding refers to, or below a run that a range step forms. `run_cases` gives
those of a run: its base's acts, both endpoints' and the one or two that form it
(`RunForm`), from the place `source_cases` says the run is taken of.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

variable {σ : StateSetting}

/-- A range step, with its endpoints. -/
def RunStep (s lo hi : Tree) : Prop :=
  ∃ o tail d, s.kids = .leaf o :: lo :: tail ∧
    tail.find? (fun k => k.prod == "range_tail") = some (.node "range_tail" [d, hi])

theorem RunStep.ends {s lo hi : Tree} (h : RunStep s lo hi) : rangeEnds? s = some (lo, hi) := by
  obtain ⟨o, tail, d, kids, ends⟩ := h
  unfold rangeEnds?
  rw [kids]
  dsimp only
  rw [ends]

theorem RunStep.ranged {s lo hi : Tree} (h : RunStep s lo hi) : hasNode s.kids "range_tail" = true := by
  obtain ⟨o, tail, d, kids, ends⟩ := h
  rw [kids]
  unfold hasNode
  exact List.any_eq_true.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some ends)), rfl⟩

/-! ## The acts of a place -/

theorem take_drop_while (P : Tree → Bool) : ∀ l : List Tree,
    l = l.takeWhile P ++ l.drop (l.takeWhile P).length ∧ (∀ s ∈ l.takeWhile P, P s = true) ∧
      ∀ s rest, l.drop (l.takeWhile P).length = s :: rest → P s = false
  | [] => by
    refine ⟨rfl, fun s mem => ?_, fun s rest e => ?_⟩
    · cases mem
    · cases e
  | x :: l => by
    obtain ⟨whole, each, next⟩ := take_drop_while P l
    cases here : P x with
    | false =>
      have none_ : (x :: l).takeWhile P = [] := by rw [List.takeWhile_cons, here] <;> rfl
      rw [none_]
      refine ⟨rfl, fun _ mem => (by cases mem), fun s rest e => ?_⟩
      cases e
      exact here
    | true =>
      have some_ : (x :: l).takeWhile P = x :: l.takeWhile P := by rw [List.takeWhile_cons, here] <;> rfl
      rw [some_]
      refine ⟨congrArg (x :: ·) whole, fun s mem => ?_, next⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact here
      · exact each s mem

/-- The run a borrowed place ends in, by its parts. -/
theorem run_borrow_parts {p : Tree} {run : RunBorrow} (h : runBorrow? p = some run) :
    p.kids.getLast? = some run.step ∧ RunStep run.step run.lo run.hi ∧ run.base = .node p.prod p.kids.dropLast ∧
      run.holder = (if ((p.kids.dropLast.drop 1).getLast?.any isReferentStep) = true
        then some (Tree.node p.prod p.kids.dropLast.dropLast) else none) := by
  unfold runBorrow? at h
  obtain ⟨last, hl, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next o lo rest kids =>
    obtain ⟨tail, ends, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next d hi =>
      cases h
      exact ⟨hl, ⟨o, rest, d, kids, ends⟩, rfl, rfl⟩
    · cases h
  · cases h

/-- The parts of a place's acts: its steps below its binding, or below what the reference
binding refers to, or below a run formed at a range step. -/
theorem place_cases {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree} {acts : List (Act σ)}
    {at_ : PlaceAt} (found : placeActs rd name (fuel + 1) p = some (acts, at_)) :
    ∃ x r steps, p.kids = .node "pbase" [.leaf x] :: steps ∧ List.lookup x.text rd.names = some r ∧
      ((∃ fuel', stepsActs rd name fuel' 0 steps = some (acts, at_.path) ∧ at_.root = some r ∧ at_.through = none ∧
          at_.referent = none) ∨
        (∃ t s rest as, steps = s :: rest ∧ s.kids = [.leaf t] ∧ stepsActs rd name fuel 0 rest = some (as, at_.path) ∧
          acts = .read (name ++ " reference") r [] :: as ∧ at_.root = rd.referent r ∧
          at_.through = some (name ++ " reference") ∧ at_.referent = rd.place r) ∨
        ∃ above s rest run as made bs, steps = above ++ s :: rest ∧
          (∃ front first more, steps = front ++ first :: more ∧
            (∀ k ∈ front, hasNode k.kids "range_tail" = false) ∧ hasNode first.kids "range_tail" = true ∧
            runSuffix? (.node p.prod ((.node "pbase" [.leaf x] :: front) ++ [first])) more =
              some (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [s]), rest)) ∧
          hasNode s.kids "range_tail" = true ∧
          runBorrow? (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [s])) = some run ∧
          runActs rd (name ++ " run") fuel run (borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [s]))) =
            some (as, made) ∧
          stepsActs rd name fuel steps.length rest = some (bs, at_.path) ∧ acts = as ++ bs ∧ at_.root = none ∧
          at_.through = some (name ++ " run") ∧
          at_.referent = made.place.map fun q => { root := q.1, path := q.2, run := true, elements := true }) := by
  unfold placeActs at found
  split at found
  case h_2 => cases found
  next x steps kids =>
  obtain ⟨r, scope, found⟩ := Option.bind_eq_some_iff.1 found
  refine ⟨x, r, steps, kids, scope, ?_⟩
  dsimp only at found
  obtain ⟨whole, each, next_⟩ := take_drop_while (fun s => !hasNode s.kids "range_tail") steps
  split at found
  · next s rest after =>
    refine .inr (.inr ?_)
    obtain ⟨⟨last, tail⟩, cut, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨above, step, eq, rfl, ranged⟩ := placeSuffix_parts kids after cut
    obtain ⟨run, borrows, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨⟨as, made⟩, formed, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨⟨bs, path⟩, more, found⟩ := Option.bind_eq_some_iff.1 found
    cases found
    have firstRange : hasNode s.kids "range_tail" = true := by simpa using next_ s rest after
    refine ⟨above, step, tail, run, as, made, bs, eq, ?_, ranged firstRange,
      borrows, formed, more, rfl, rfl, rfl, rfl⟩
    refine ⟨steps.takeWhile fun k => !hasNode k.kids "range_tail", s, rest,
      by rw [← after]; exact whole, fun k mem => by simpa using each k mem, firstRange, ?_⟩
    rw [kids, List.take_succ_cons, (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm] at cut
    exact cut
  · cases steps with
    | nil =>
      change some _ = some _ at found
      cases found
      refine .inl ⟨1, ?_, rfl, rfl, rfl⟩
      show stepsActs rd name (0 + 1) 0 [] = _
      rw [stepsActs]
    | cons s rest =>
      by_cases referent : isReferentStep s = true
      · have found := (ite_eq_left referent).symm.trans found
        obtain ⟨⟨as, path⟩, more, found⟩ := Option.map_eq_some_iff.1 found
        cases found
        refine .inr (.inl ?_)
        unfold isReferentStep at referent
        split at referent
        · next t one => exact ⟨t, s, rest, as, rfl, one, more, rfl, rfl, rfl, rfl⟩
        · cases referent
      · have found := (ite_eq_right referent).symm.trans found
        obtain ⟨⟨as, path⟩, more, found⟩ := Option.map_eq_some_iff.1 found
        cases found
        exact .inl ⟨fuel, more, rfl, rfl, rfl⟩

/-! ## The acts -/

/-- The acts that form a run, from what its source says of the base (`runActs`). -/
inductive RunForm (rd : ActReads σ) (name : String) (run : RunBorrow) (made : RunSource) (lo hi : String) (ty : σ.Ty) :
    List (Act σ) → Prop
  | known (root : String) (path : SPath) : made.place = some (root, path) →
      RunForm rd name run made lo hi ty
        [.formRange name (name ++ " length") root path ty (.interval made.mode lo hi made.parent)
          (.sub (.name hi) (.name lo))]
  | part (parent : String) : made.place = none → made.parent = some parent → made.below = [] →
      RunForm rd name run made lo hi ty
        [.slice name (name ++ " length") parent made.mode lo hi ty (.sub (.name hi) (.name lo))]
  | below (parent : String) (baseTy : σ.Ty) : made.place = none → made.parent = some parent → made.below ≠ [] →
      rd.exprTy (borrowOf run.base) = some baseTy →
      RunForm rd name run made lo hi ty
        [.refPart ("%" ++ name ++ " base") parent made.below baseTy,
          .slice name (name ++ " length") ("%" ++ name ++ " base") made.mode lo hi ty (.sub (.name hi) (.name lo))]

/-- The acts of a run, part by part: its base's, its endpoints' and those that form it. -/
structure RunActsOf (rd : ActReads σ) (name : String) (fuel : Nat) (run : RunBorrow) (e : Tree) (bs : List (Act σ))
    (q : PlaceAt) (ls : List (Act σ)) (lo : String) (us : List (Act σ)) (hi : String) (ty : σ.Ty) (made : RunSource)
    (form : List (Act σ)) : Prop where
  base : placeActs rd name fuel run.base = some (bs, q)
  lower : atomActs rd (name ++ " lower") fuel run.lo = some (ls, lo)
  upper : atomActs rd (name ++ " upper") fuel run.hi = some (us, hi)
  type : rd.exprTy e = some ty
  source : runSource rd run q ty = some made
  forms : RunForm rd name run made lo hi ty form

theorem run_cases {rd : ActReads σ} {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree} {acts : List (Act σ)}
    {made : RunSource} (found : runActs rd name (fuel + 1) run e = some (acts, made)) :
    ∃ bs q ls lo us hi ty form, RunActsOf rd name fuel run e bs q ls lo us hi ty made form ∧
      acts = bs ++ ls ++ us ++ form := by
  unfold runActs at found
  obtain ⟨⟨bs, q⟩, base, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨⟨ls, lo⟩, lower, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨⟨us, hi⟩, upper, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨ty, type, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨src, source, found⟩ := Option.bind_eq_some_iff.1 found
  cases place : src.place with
  | some rp =>
    obtain ⟨root, path⟩ := rp
    simp only [place] at found
    obtain ⟨form, forms, found⟩ := Option.bind_eq_some_iff.1 found
    cases forms
    cases found
    exact ⟨bs, q, ls, lo, us, hi, ty, _, ⟨base, lower, upper, type, source, .known root path place⟩, rfl⟩
  | none =>
    cases parent : src.parent with
    | none =>
      simp only [place, parent] at found
      obtain ⟨form, forms, found⟩ := Option.bind_eq_some_iff.1 found
      cases forms
    | some ref =>
      simp only [place, parent] at found
      by_cases empty : src.below.isEmpty = true
      · rw [ite_eq_left empty] at found
        obtain ⟨form, forms, found⟩ := Option.bind_eq_some_iff.1 found
        cases forms
        cases found
        exact ⟨bs, q, ls, lo, us, hi, ty, _, ⟨base, lower, upper, type, source,
          .part ref place parent (List.isEmpty_iff.1 empty)⟩, rfl⟩
      · rw [ite_eq_right empty] at found
        obtain ⟨form, forms, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨baseTy, typed, forms⟩ := Option.map_eq_some_iff.1 forms
        cases forms
        cases found
        exact ⟨bs, q, ls, lo, us, hi, ty, _, ⟨base, lower, upper, type, source,
          .below ref baseTy place parent (fun none_ => empty (List.isEmpty_iff.2 none_)) typed⟩, rfl⟩

/-! ## What a run's source is -/

/-- The four ways a run is formed of its base's place (`runSource`). -/
theorem source_cases {rd : ActReads σ} {run : RunBorrow} {q : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (found : runSource rd run q ty = some made) :
    ∃ baseTy tc mode, rd.exprTy (.node "expr" [.node "atom" [run.base]]) = some baseTy ∧ σ.rangeCells = some tc ∧
      tc.rangeKind baseTy = some mode ∧ made.mode = mode ∧
      (((σ.referent ty).any (σ.sameTy baseTy) = true ∧ q.path = [] ∧ made.below = [] ∧
          (∃ parent, q.through = some parent ∧ made.parent = some parent) ∧
          ∀ root path, made.place = some (root, path) → ∃ rp, q.referent = some rp ∧
            rp.path.contains (.index "*") = false ∧ root = rp.root ∧ path = rp.path) ∨
        ((σ.referent ty).any (σ.sameTy baseTy) = false ∧
          ((∃ root, q.root = some root ∧ made.place = some (root, q.path) ∧ made.parent = none) ∨
            (q.root = none ∧ made.parent = none ∧ ∃ rp, q.referent = some rp ∧
              rp.path.contains (.index "*") = false ∧ rp.run = false ∧ made.place = some (rp.root, rp.path ++ q.path)) ∨
            (q.root = none ∧ made.place = none ∧ made.below = q.path ∧
              ∃ parent, q.through = some parent ∧ made.parent = some parent)))) := by
  unfold runSource at found
  obtain ⟨baseTy, typed, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨tc, cells, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨mode, kind, found⟩ := Option.bind_eq_some_iff.1 found
  dsimp only at found
  split at found
  · next same =>
    obtain ⟨_, empty, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨parent, through, found⟩ := Option.bind_eq_some_iff.1 found
    cases found
    have empty : q.path = [] := by
      unfold guard at empty
      split at empty
      · next is => exact List.isEmpty_iff.1 is
      · cases empty
    refine ⟨baseTy, tc, mode, typed, cells, kind, rfl, .inl ⟨same, empty, rfl, ⟨parent, through, rfl⟩, ?_⟩⟩
    intro root path place
    obtain ⟨rp, known, is⟩ := Option.map_eq_some_iff.1 place
    cases is
    obtain ⟨referent, plain⟩ := Option.filter_eq_some_iff.1 known
    exact ⟨rp, referent, by simpa using plain, rfl, rfl⟩
  · next other =>
    have other : (σ.referent ty).any (σ.sameTy baseTy) = false := by simpa using other
    split at found
    · next root known =>
      cases found
      exact ⟨baseTy, tc, mode, typed, cells, kind, rfl, .inr ⟨other, .inl ⟨root, known, rfl, rfl⟩⟩⟩
    · next none_ =>
      split at found
      · next rp known =>
        cases found
        obtain ⟨known, whole⟩ := Option.filter_eq_some_iff.1 known
        obtain ⟨referent, plain⟩ := Option.filter_eq_some_iff.1 known
        exact ⟨baseTy, tc, mode, typed, cells, kind, rfl, .inr ⟨other, .inr (.inl ⟨none_, rfl, rp, referent,
          by simpa using plain, by simpa using whole, rfl⟩)⟩⟩
      · obtain ⟨parent, through, found⟩ := Option.bind_eq_some_iff.1 found
        cases found
        exact ⟨baseTy, tc, mode, typed, cells, kind, rfl, .inr ⟨other, .inr (.inr ⟨none_, rfl, rfl, parent, through, rfl⟩)⟩⟩

end DescribeProof
end Kernel
