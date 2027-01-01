module

public import Whitefoot.DescribeProof.Expressions.RunWalks

/-!
# The parts of a place's walk (part L8, #2200)

A row walks a place in one piece, and its acts take it in parts: the reference binding it
is reached through, the steps up to a range step, the run that step forms, and the steps
after it. `place_cases` gives the parts of the acts. `withPlace_ranged` and
`withRunOf_base` say that the row walks the same parts: the base (`withBase`), which gives
the reference a run is taken of and the fuel left, and then what is done with it.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

/-! ## The steps the acts take one by one -/

/-- A subscript, a field or a payload field. -/
def TakenStep (s : Tree) : Prop :=
  (∃ o ak more, s.kids = .leaf o :: .node "atom" ak :: more ∧ hasNode more "range_tail" = false) ∨
    ∃ step, wildStep s = some step ∧ ∀ i, step ≠ .index i

theorem TakenStep.plain {s : Tree} (h : TakenStep s) : hasNode s.kids "range_tail" = false := by
  rcases h with ⟨o, ak, more, kids, plain⟩ | ⟨step, wild, no⟩
  · rw [kids]
    unfold hasNode at plain ⊢
    rw [List.any_cons, List.any_cons, plain] <;> rfl
  · rcases wild_shape wild no with ⟨o, f, kids, _⟩ | ⟨o, v, o', f, kids, _⟩
    all_goals
      rw [kids]
      rfl

theorem TakenStep.not_referent {s : Tree} (h : TakenStep s) : isReferentStep s = false := by
  rcases h with ⟨o, ak, more, kids, _⟩ | ⟨step, wild, no⟩
  · unfold isReferentStep
    rw [kids]
  · rcases wild_shape wild no with ⟨o, f, kids, _⟩ | ⟨o, v, o', f, kids, _⟩
    all_goals
      unfold isReferentStep
      rw [kids]

theorem steps_shapes {σ : StateSetting} {rd : ActReads σ} {name : String} : ∀ {steps : List Tree} {fuel j : Nat}
    {acts : List (Act σ)} {path : SPath}, stepsActs rd name fuel j steps = some (acts, path) →
    ∀ s ∈ steps, TakenStep s
  | [], _, _, _, _, _, _, mem => by cases mem
  | _ :: _, 0, _, _, _, gives, _, _ => by
    unfold stepsActs at gives
    cases gives
  | _ :: _, _ + 1, _, _, _, gives, t, mem => by
    rcases steps_cons gives with ⟨o, ak, more, as, i, bs, tail, kids, _, plain, _, _, two, _, _⟩ |
        ⟨step, tail, wild, no, more, _⟩
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact .inl ⟨o, ak, more, kids, plain⟩
      · exact steps_shapes two t mem
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact .inr ⟨step, wild, no⟩
      · exact steps_shapes more t mem

/-- The steps of a base: the first may be a reference's referent step. -/
def BaseSteps (above : List Tree) : Prop :=
  above = [] ∨ ∃ s mid, above = s :: mid ∧ ((∃ t, s.kids = [.leaf t]) ∨ TakenStep s) ∧ ∀ x ∈ mid, TakenStep x

theorem BaseSteps.of_taken {steps : List Tree} (h : ∀ s ∈ steps, TakenStep s) : BaseSteps steps := by
  cases steps with
  | nil => exact .inl rfl
  | cons s mid => exact .inr ⟨s, mid, rfl, .inr (h s List.mem_cons_self), fun x mem => h x (List.mem_cons_of_mem _ mem)⟩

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

/-! ## The row's walk of the steps -/

section Rows

variable {Q : Type} {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)}

theorem withSteps_zero (base : KeyedPlace) (steps : List Tree) (k : KeyedPlace → Row Q) :
    withSteps prm source act names 0 base steps k = .outside "a place nested deeper than its tokens" := by
  rw [withSteps]

theorem withSteps_nil (fuel : Nat) (base : KeyedPlace) (k : KeyedPlace → Row Q) :
    withSteps prm source act names (fuel + 1) base [] k = k base := by
  rw [withSteps]

theorem withElement_zero (run : Held) (steps : List Tree) (k : KeyedPlace → Row Q) :
    withElement prm source act names 0 run steps k = .outside "a place nested deeper than its tokens" := by
  rw [withElement]

theorem withRangeStep_zero (base : Held) (s : Tree) (rest : List Tree) (k : KeyedPlace → Row Q) :
    withRangeStep prm source act names 0 base s rest k = .outside "a place nested deeper than its tokens" := by
  rw [withRangeStep]

/-- The row takes a field, or a payload field, as its parameters give it, whatever is after it. -/
theorem withSteps_wild {s : Tree} {step : SStep} (wild : wildStep s = some step) (plain : ∀ i, step ≠ .index i) :
    ∃ why, ∀ (fuel : Nat) (base : KeyedPlace) (rest : List Tree) (k : KeyedPlace → Row Q),
      withSteps prm source act names (fuel + 1) base (s :: rest) k =
        match prm.step source s with
        | some i => withSteps prm source act names fuel (base.below [i]) rest k
        | none => .outside why := by
  rcases wild_shape wild plain with ⟨o, f, kids, _⟩ | ⟨o, v, o', f, kids, _⟩
  · refine ⟨"a field place waits for part L4", fun fuel base rest k => ?_⟩
    rw [withSteps, kids] <;> (cases prm.step source s <;> rfl)
  · refine ⟨"a payload field place waits for part L4", fun fuel base rest k => ?_⟩
    rw [withSteps, kids] <;> (cases prm.step source s <;> rfl)

theorem afterOffset_other {fuel : Nat} {base : KeyedPlace} {s : Tree} {rest : List Tree} {h : Held}
    (no : ¬ ∃ z, h = .owned (.int 64 false z)) (k : KeyedPlace → Row Q) :
    afterOffset prm source act names fuel base s rest h k = .outside "a subscript offset that is no u64" := by
  unfold afterOffset
  split
  · exact absurd ⟨_, rfl⟩ no
  · rfl

theorem afterElement_other {fuel : Nat} {run : Held} {rest : List Tree} {h : Held}
    (no : ¬ ∃ z, h = .owned (.int 64 false z)) (k : KeyedPlace → Row Q) :
    afterElement prm source act names fuel run rest h k = .outside "a subscript offset that is no u64" := by
  unfold afterElement
  split
  · exact absurd ⟨_, rfl⟩ no
  · rfl

/-- The walk of some steps and then of others. -/
theorem withSteps_append : ∀ (xs ys : List Tree) (fuel : Nat) (base : KeyedPlace) (k : KeyedPlace → Row Q),
    (∀ s ∈ xs, TakenStep s) → withSteps prm source act names fuel base (xs ++ ys) k =
      withSteps prm source act names fuel base xs fun q => withSteps prm source act names (fuel - xs.length) q ys k
  | _, _, 0, _, _, _ => by rw [withSteps_zero, withSteps_zero]
  | [], _, _ + 1, _, _, _ => by rw [withSteps_nil] <;> rfl
  | s :: xs, ys, fuel + 1, base, k, each => by
    have rest := fun s mem => each s (List.mem_cons_of_mem _ mem)
    have less : fuel + 1 - (s :: xs).length = fuel - xs.length := Nat.add_sub_add_right fuel 1 xs.length
    rw [less]
    show withSteps prm source act names (fuel + 1) base (s :: (xs ++ ys)) k = _
    rcases each s List.mem_cons_self with ⟨o, ak, more, kids, plain⟩ | ⟨step, wild, no⟩
    · cases key : prm.key source s with
      | some kind =>
        conv => lhs; rw [withSteps, kids]
        conv => rhs; rw [withSteps, kids]
        simp only [plain, Bool.false_eq_true, ↓reduceIte, key]
        cases kind with
        | set => rfl
        | bytes =>
          refine congrArg (withAtom prm source act names fuel (.node "atom" ak)) (funext fun h => ?_)
          cases h with
          | owned _ | ref _ _ => rfl
          | range _ ps _ =>
            refine congrArg (Row.readKeyBytes ps) (funext fun _ => ?_)
            exact withSteps_append xs ys fuel _ k rest
      | none =>
        rw [withSteps_offset kids plain key, withSteps_offset kids plain key]
        refine congrArg _ (funext fun h => ?_)
        by_cases word : ∃ z, h = .owned (.int 64 false z)
        · obtain ⟨z, rfl⟩ := word
          unfold afterOffset
          cases prm.subscript source s with
          | none => rfl
          | some sub =>
            refine congrArg (withSlot sub base.place z.toNat) (funext fun q => ?_)
            exact withSteps_append xs ys fuel _ k rest
        · rw [afterOffset_other word, afterOffset_other word]
    · obtain ⟨why, walk⟩ := withSteps_wild (Q := Q) (prm := prm) (source := source) (act := act) (names := names) wild no
      rw [walk, walk]
      cases prm.step source s with
      | none => rfl
      | some i => exact withSteps_append xs ys fuel _ k rest

/-- The same after a run, whose first step takes an element. -/
theorem withElement_append (s : Tree) (xs ys : List Tree) (fuel : Nat) (run : Held) (k : KeyedPlace → Row Q)
    (each : ∀ x ∈ s :: xs, TakenStep x) : withElement prm source act names fuel run (s :: xs ++ ys) k =
      withElement prm source act names fuel run (s :: xs) fun q =>
        withSteps prm source act names (fuel - xs.length - 1) q ys k := by
  cases fuel with
  | zero => rw [withElement_zero, withElement_zero]
  | succ fuel =>
    have less : fuel + 1 - xs.length - 1 = fuel - xs.length := by omega
    rw [less]
    show withElement prm source act names (fuel + 1) run (s :: (xs ++ ys)) k = _
    rcases each s List.mem_cons_self with ⟨o, ak, more, kids, plain⟩ | ⟨step, wild, no⟩
    · rw [withElement_offset kids plain, withElement_offset kids plain]
      refine congrArg _ (funext fun h => ?_)
      by_cases word : ∃ z, h = .owned (.int 64 false z)
      · obtain ⟨z, rfl⟩ := word
        have word (rest : List Tree) (k : KeyedPlace → Row Q) :
            afterElement prm source act names fuel run rest (.owned (.int 64 false z)) k =
              match derefStep run (.index z.toNat) with
              | some (.inl q) => withSteps prm source act names fuel { place := q, keys := run.selectors } rest k
              | _ => .outside "a subscript past the elements of a range reference" := rfl
        rw [word, word]
        rcases derefStep run (.index z.toNat) with _ | q | n
        · rfl
        · exact withSteps_append xs ys fuel _ k fun s mem => each s (List.mem_cons_of_mem _ mem)
        · rfl
      · rw [afterElement_other word, afterElement_other word]
    · rw [withElement_other wild no, withElement_other wild no]

/-- A range step leaves the walk of places. -/
theorem withSteps_range {s lo hi : Tree} (range : RunStep s lo hi) (rest : List Tree) (k : KeyedPlace → Row Q) :
    ∀ (fuel : Nat) (base : KeyedPlace), withSteps prm source act names fuel base (s :: rest) k =
      withRangeStep prm source act names (fuel - 1) base.borrowed s rest k
  | 0, _ => by rw [withSteps_zero, withRangeStep_zero]
  | _ + 1, _ => by
    obtain ⟨o, tail, d, kids, ends⟩ := range
    have ranged : hasNode tail "range_tail" = true := by
      unfold hasNode
      exact List.any_eq_true.2 ⟨_, List.mem_of_find?_eq_some ends, rfl⟩
    rw [withSteps, kids]
    split
    all_goals first
      | (rename_i e; cases e; cases ends; done)
      | (rename_i e; cases e; simp [Tree.prod] at ends; done)
      | (rename_i e; cases e; done)
      | (rename_i e; cases e; exact ite_eq_left ranged)
      | (rename_i e _; cases e; exact ite_eq_left ranged)
      | (rename_i e _ _; cases e; exact ite_eq_left ranged)
      | (rename_i e _ _ _; cases e; exact ite_eq_left ranged)
      | (rename_i no; exact (no _ _ _ rfl).elim)

/-- The row goes on from the reference a place holds, below its referent step. -/
def afterReferent (prm : RowParams) (source : Source) (act : ActId) (names : List (String × String)) (fuel : Nat)
    (rest : List Tree) (h : Held) (k : KeyedPlace → Row Q) : Row Q :=
  match h with
  | .ref p keys => withSteps prm source act names fuel { place := p, keys } rest k
  | .range _ _ _ =>
    match rest with
    | s :: more =>
      if hasNode s.kids "range_tail" then withRangeStep prm source act names fuel h s more k
      else withElement prm source act names fuel h (s :: more) k
    | [] => .outside "a range reference's referent read whole"
  | .owned _ => .outside "a referent step of a value that is no reference"

theorem withSteps_referent {s : Tree} {t : Tok} (kids : s.kids = [.leaf t]) (fuel : Nat) (base : KeyedPlace)
    (rest : List Tree) (k : KeyedPlace → Row Q) : withSteps prm source act names (fuel + 1) base (s :: rest) k =
      .read base.place fun h => afterReferent prm source act names fuel rest h k := by
  rw [withSteps, kids]
  refine congrArg (Row.read base.place) (funext fun h => ?_)
  cases h with
  | owned => rfl
  | ref => rfl
  | range => cases rest <;> rfl

/-- The fuel a walk has left below a reference, before the next step. -/
def leftBelow (fuel : Nat) : Held → Nat
  | .range _ _ _ => fuel
  | _ => fuel - 1

/-- The walk of what a run is taken of, from the binding `b` through the steps `above`: a
reference that the last step reads, or one to the place found, with the fuel left. -/
def withBase (prm : RowParams) (source : Source) (act : ActId) (names : List (String × String)) (b : Place) :
    Nat → List Tree → (Held × Nat → Row Q) → Row Q
  | 0, _, _ => .outside "a place nested deeper than its tokens"
  | fuel + 1, [], J => J (.ref b [], fuel)
  | fuel + 1, s :: mid, J =>
    if isReferentStep s then
      .read b fun h =>
        match mid with
        | [] => J (h, leftBelow fuel h)
        | t :: ts => afterReferent prm source act names fuel (t :: ts) h fun q => J (q.borrowed, fuel - ts.length - 1 - 1)
    else withSteps prm source act names (fuel + 1) { place := b } (s :: mid) fun q => J (q.borrowed, fuel - mid.length - 1)

theorem withBase_referent {a : Tree} (is : isReferentStep a = true) {b : Place} {fuel : Nat} {mid : List Tree}
    {J : Held × Nat → Row Q} : withBase prm source act names b (fuel + 1) (a :: mid) J =
      .read b fun h =>
        match mid with
        | [] => J (h, leftBelow fuel h)
        | t :: ts =>
          afterReferent prm source act names fuel (t :: ts) h fun q => J (q.borrowed, fuel - ts.length - 1 - 1) :=
  ite_eq_left is

theorem withBase_steps {a : Tree} (no : ¬ isReferentStep a = true) {b : Place} {fuel : Nat} {mid : List Tree}
    {J : Held × Nat → Row Q} : withBase prm source act names b (fuel + 1) (a :: mid) J =
      withSteps prm source act names (fuel + 1) { place := b } (a :: mid) fun q =>
        J (q.borrowed, fuel - mid.length - 1) :=
  ite_eq_right no

/-- The row goes on from the base of a range step. -/
def withRanged (prm : RowParams) (source : Source) (act : ActId) (names : List (String × String)) (s : Tree)
    (rest : List Tree) (k : KeyedPlace → Row Q) (h : Held × Nat) : Row Q :=
  match h.1 with
  | .owned _ => .outside "a referent step of a value that is no reference"
  | .ref _ _ | .range _ _ _ => withRangeStep prm source act names h.2 h.1 s rest k

theorem withSteps_ranged {above : List Tree} (base : BaseSteps above) {s lo hi : Tree} (range : RunStep s lo hi)
    (rest : List Tree) (b : Place) (k : KeyedPlace → Row Q) : ∀ fuel : Nat,
    withSteps prm source act names fuel { place := b } (above ++ s :: rest) k =
      withBase prm source act names b fuel above (withRanged prm source act names s rest k)
  | 0 => by rw [withSteps_zero]; rfl
  | fuel + 1 => by
    rcases base with rfl | ⟨a, mid, rfl, first, each⟩
    · show withSteps prm source act names (fuel + 1) { place := b } (s :: rest) k = _
      rw [withSteps_range range]
      rfl
    · rcases first with ⟨t, kids⟩ | first
      · have is : isReferentStep a = true := by
          unfold isReferentStep
          rw [kids]
        show withSteps prm source act names (fuel + 1) { place := b } (a :: (mid ++ s :: rest)) k = _
        rw [withSteps_referent kids]
        refine Eq.trans ?_ (withBase_referent is).symm
        refine congrArg (Row.read b) (funext fun h => ?_)
        cases mid with
        | nil =>
          show afterReferent prm source act names fuel (s :: rest) h k = _
          cases h with
          | owned => rfl
          | ref => exact withSteps_range range rest k fuel _
          | range => exact ite_eq_left range.ranged
        | cons m ms =>
          show afterReferent prm source act names fuel (m :: ms ++ s :: rest) h k = _
          cases h with
          | owned => rfl
          | ref p keys =>
            refine (withSteps_append (m :: ms) (s :: rest) fuel _ k each).trans ?_
            refine congrArg _ (funext fun q => ?_)
            exact withSteps_range range rest k _ q
          | range =>
            have plain : ¬ hasNode m.kids "range_tail" = true := by
              rw [(each m List.mem_cons_self).plain]
              decide
            refine (ite_eq_right plain).trans (Eq.trans ?_ (ite_eq_right plain).symm)
            refine (withElement_append m ms (s :: rest) fuel _ k each).trans ?_
            refine congrArg _ (funext fun q => ?_)
            exact withSteps_range range rest k _ q
      · have no : ¬ isReferentStep a = true := by
          rw [first.not_referent]
          decide
        refine Eq.trans ?_ (withBase_steps no).symm
        refine (withSteps_append (a :: mid) (s :: rest) (fuel + 1) _ k fun x mem => ?_).trans ?_
        · rcases List.mem_cons.1 mem with rfl | mem
          · exact first
          · exact each x mem
        · refine congrArg _ (funext fun q => ?_)
          have less : fuel + 1 - (a :: mid).length = fuel - mid.length := Nat.add_sub_add_right fuel 1 mid.length
          rw [less]
          exact withSteps_range range rest k _ q

theorem withPlace_steps {p : Tree} {x : Tok} {steps : List Tree} {r : String}
    (kids : p.kids = .node "pbase" [.leaf x] :: steps) (scope : List.lookup x.text names = some r) (fuel : Nat)
    (k : KeyedPlace → Row Q) : withPlace prm source act names (fuel + 1) p k =
      withSteps prm source act names fuel { place := Place.binding act r } steps k := by
  rw [withPlace, kids]
  show (match List.lookup x.text names with
    | some r => withSteps prm source act names fuel { place := Place.binding act r } steps k
    | none => .outside s!"the name {x.text} is not in scope") = _
  rw [scope]

theorem withPlace_zero (p : Tree) (k : KeyedPlace → Row Q) :
    withPlace prm source act names 0 p k = .outside "a place nested deeper than its tokens" := by
  rw [withPlace]

/-- What a row does with the base of a run it borrows. -/
def withEnds (prm : RowParams) (source : Source) (act : ActId) (names : List (String × String)) (fuel : Nat)
    (s lo hi : Tree) (k : Held → Row Q) (base : Held) : Row Q :=
  withAtom prm source act names fuel lo fun l => withAtom prm source act names fuel hi fun h =>
    withRun (prm.subscript source s) base l h k

/-- The row of a range step, by its endpoints. -/
theorem withRangeStep_ends {s lo hi : Tree} (range : RunStep s lo hi) (fuel : Nat) (base : Held) (rest : List Tree)
    (k : KeyedPlace → Row Q) : withRangeStep prm source act names (fuel + 1) base s rest k =
      withEnds prm source act names fuel s lo hi (fun run => withElement prm source act names fuel run rest k) base := by
  rw [withRangeStep, range.ends] <;> rfl

/-- A range followed by an element and ordinary steps can supply the
base of another range. The continuation receives that exact place and
its selector keys. If selection fails, the second endpoints are never read. -/
theorem withRangeStep_next {s lo hi t l u : Tree} (first : RunStep s lo hi) (second : RunStep t l u)
    (i : Tree) (mid rest : List Tree) (each : ∀ x ∈ i :: mid, TakenStep x)
    (fuel : Nat) (base : Held) (k : KeyedPlace → Row Q) :
    withRangeStep prm source act names fuel base s ((i :: mid) ++ t :: rest) k =
      withRangeStep prm source act names fuel base s (i :: mid) fun q =>
        withRangeStep prm source act names (fuel - 1 - mid.length - 1 - 1) q.borrowed t rest k := by
  cases fuel with
  | zero => rw [withRangeStep_zero, withRangeStep_zero]
  | succ fuel =>
    rw [withRangeStep_ends first, withRangeStep_ends first]
    refine congrArg (fun next => withEnds prm source act names fuel s lo hi next base) (funext fun run => ?_)
    refine (withElement_append i mid (t :: rest) fuel run k each).trans ?_
    refine congrArg _ (funext fun q => ?_)
    exact withSteps_range second rest k _ q

/-- The row of a borrowed run walks its base and then its endpoints. -/
theorem withRunOf_base {pr : String} {x : Tok} {above : List Tree} {s : Tree} {run : RunBorrow} {r : String}
    (borrows : runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [s])) = some run) (base : BaseSteps above)
    (scope : List.lookup x.text names = some r) (fuel : Nat) (k : Held → Row Q) :
    withRunOf prm source act names (fuel + 2) run k =
      withBase prm source act names (Place.binding act r) fuel above
        fun h => withEnds prm source act names (fuel + 1) run.step run.lo run.hi k h.1 := by
  obtain ⟨_, _, is, holds⟩ := run_borrow_parts borrows
  have front : (Tree.node pr ((.node "pbase" [.leaf x] :: above) ++ [s])).kids.dropLast =
      .node "pbase" [.leaf x] :: above := List.dropLast_concat
  rw [front] at is holds
  have is : run.base = .node pr (.node "pbase" [.leaf x] :: above) := is
  have holds : run.holder = if (above.getLast?.any isReferentStep) = true
      then some (Tree.node pr (Tree.node "pbase" [.leaf x] :: above).dropLast) else none := holds
  rw [withRunOf, is]
  have whole : run.holder = none → (withPlace prm source act names (fuel + 1)
      (run.holder.getD (.node pr (.node "pbase" [.leaf x] :: above))) fun q => withRunBase run.holder.isSome q fun base =>
        withEnds prm source act names (fuel + 1) run.step run.lo run.hi k base) =
      withSteps prm source act names fuel { place := Place.binding act r } above fun q =>
        withEnds prm source act names (fuel + 1) run.step run.lo run.hi k q.borrowed := by
    intro none_
    rw [none_]
    exact withPlace_steps rfl scope fuel _
  show (withPlace prm source act names (fuel + 1)
      (run.holder.getD (.node pr (.node "pbase" [.leaf x] :: above))) fun q => withRunBase run.holder.isSome q fun base =>
        withEnds prm source act names (fuel + 1) run.step run.lo run.hi k base) = _
  rcases base with rfl | ⟨a, mid, rfl, first, each⟩
  · rw [whole holds]
    cases fuel with
    | zero => rw [withSteps_zero]; rfl
    | succ fuel => rw [withSteps_nil]; rfl
  · rcases first with ⟨t, kids⟩ | first
    · have step : isReferentStep a = true := by
        unfold isReferentStep
        rw [kids]
      cases mid with
      | nil =>
        have some_ : run.holder = some (.node pr [.node "pbase" [.leaf x]]) := by
          rw [holds]
          exact ite_eq_left step
        rw [some_]
        refine (withPlace_steps (steps := []) rfl scope fuel _).trans ?_
        cases fuel with
        | zero => rw [withSteps_zero]; rfl
        | succ fuel =>
          rw [withSteps_nil]
          refine Eq.trans ?_ (withBase_referent step).symm
          rfl
      | cons m ms =>
        have none_ : run.holder = none := by
          rw [holds]
          refine ite_eq_right ?_
          rw [List.getLast?_cons_cons]
          cases last : (m :: ms).getLast? with
          | none => simp
          | some l =>
            rw [Option.any_some, (each l (List.mem_of_getLast? last)).not_referent]
            decide
        rw [whole none_]
        cases fuel with
        | zero => rw [withSteps_zero]; rfl
        | succ fuel =>
          rw [withSteps_referent kids]
          refine Eq.trans ?_ (withBase_referent step).symm
          rfl
    · have none_ : run.holder = none := by
        rw [holds]
        refine ite_eq_right ?_
        cases last : (a :: mid).getLast? with
        | none => simp
        | some l =>
          have taken : TakenStep l := by
            rcases List.mem_cons.1 (List.mem_of_getLast? last) with rfl | mem
            · exact first
            · exact each l mem
          rw [Option.any_some, taken.not_referent]
          decide
      rw [whole none_]
      cases fuel with
      | zero => rw [withSteps_zero]; rfl
      | succ fuel =>
        refine Eq.trans ?_ (withBase_steps (by rw [first.not_referent]; decide)).symm
        rfl

end Rows

end DescribeProof
end Kernel
