module

public import Whitefoot.DescribeProof.Expressions.PlaceRows
public import Whitefoot.DescribeProof.Forms.Walks

/-!
# How far below a reference a row's steps lead

The acts know the steps of a place by their kinds, and the row takes one part for a
field and two for a slot. So the place a row finds below what a reference holds
is as many parts below it as the acts' path says (`Reached`): through a run too, whose
range step adds none. Another walk that comes to the same place by the same steps passes the same
places above it.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace RowReach

open FormsProof

variable {σ : StateSetting} {Q α β : Type} {r : StrandReach} {prm : RowParams} {source : Source} {act : ActId}
  {names : List (String × String)}

/-- The parts of a place that a path's steps take. -/
def size : SPath → Nat
  | [] => 0
  | .index _ :: tail => 2 + size tail
  | .field _ :: tail => 1 + size tail
  | .payload _ _ :: tail => 1 + size tail

theorem size_append : ∀ xs ys : SPath, size (xs ++ ys) = size xs + size ys
  | [], ys => by simp [size]
  | .index _ :: xs, ys => by simp only [List.cons_append, size, size_append xs ys]; omega
  | .field _ :: xs, ys => by simp only [List.cons_append, size, size_append xs ys]; omega
  | .payload _ _ :: xs, ys => by simp only [List.cons_append, size, size_append xs ys]; omega

/-- The place is as many parts below what the reference holds as the path has. A
subscript first selects a slot of one place, or an element of a run. -/
def Reached (h : Held) (path : SPath) (a : Place) : Prop :=
  (∃ g ks rel, h = .ref g ks ∧ a = g.below rel ∧ rel.length = size path ∧
    ∀ i tail, path = .index i :: tail → ∃ k more, rel = Layout.slots :: k :: more) ∨
  ∃ b es ks i tail e rel, h = .range b es ks ∧ path = .index i :: tail ∧ e ∈ es ∧ a = e.below rel ∧
    rel.length = size tail

theorem below_below (g : Place) (x y : Path) : (g.below x).below y = g.below (x ++ y) := by
  simp only [Place.below, List.append_assoc]

theorem Reached.nil (g : Place) (ks : List Place) : Reached (.ref g ks) [] g :=
  .inl ⟨g, ks, [], rfl, by simp [Place.below], rfl, fun _ _ e => by cases e⟩

/-- The place a reference to one place reaches, and what is reached below it. -/
theorem Reached.append {h : Held} {p q : SPath} {a c : Place} {ks : List Place} (first : Reached h p a)
    (second : Reached (.ref a ks) q c) (some_ : (∃ g js, h = .ref g js) ∨ p ≠ []) : Reached h (p ++ q) c := by
  rcases second with ⟨g', ks', rel', same, rfl, long', slot'⟩ | ⟨_, _, _, _, _, _, _, no, _⟩
  case inr => cases no
  cases same
  rcases first with ⟨g, js, rel, rfl, rfl, long, slot⟩ | ⟨b, es, js, i, tail, e, rel, rfl, rfl, mem, rfl, long⟩
  · refine .inl ⟨g, js, rel ++ rel', rfl, below_below _ _ _, by rw [List.length_append, size_append, long, long'], ?_⟩
    intro i tail eq
    cases p with
    | nil =>
      have none_ : rel = [] := List.length_eq_zero_iff.1 (by rw [long]; rfl)
      subst none_
      exact slot' i tail eq
    | cons s more =>
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      obtain ⟨k, m, rfl⟩ := slot i more rfl
      exact ⟨k, m ++ rel', rfl⟩
  · exact .inr ⟨b, es, js, i, tail ++ q, e, rel ++ rel', rfl, rfl, mem, below_below _ _ _,
      by rw [List.length_append, size_append, long, long']⟩

/-! ## The parts of a walk that gives a value -/

theorem ends_steps (fuel : Nat) (base : KeyedPlace) (steps : List Tree) :
    Ends (P := Q) r (withSteps prm source act names fuel base steps) :=
  ends_of_upTo placeMark_names fun k =>
    (UpTo.operands.operands prm source act names fuel).2.2.1 base steps k (fun h => .finish (placeMark h))
      fun h => UpTo.here h

theorem ends_element (fuel : Nat) (run : Held) (steps : List Tree) :
    Ends (P := Q) r (withElement prm source act names fuel run steps) :=
  ends_of_upTo placeMark_names fun k =>
    (UpTo.operands.operands prm source act names fuel).2.2.2.2.2 run steps k (fun h => .finish (placeMark h))
      fun h => UpTo.here h

/-- A walk that goes on from another gives a value only where both do. -/
theorem walk_parts {W : (α → Row Q) → Row Q} {V : α → (β → Row Q) → Row Q} (first : Ends r W)
    (second : ∀ x, Ends r (V x)) {s t : Store} {es : List RowEvent} {y : β}
    (walk : Walks r s (fun k => W fun x => V x k) (.gives t es y)) :
    ∃ s' evs x evs', Walks r s W (.gives s' evs x) ∧ Walks r s' (V x) (.gives t evs' y) := by
  obtain ⟨fin, one, _⟩ := first s
  cases fin with
  | stops why => cases Walks.unique walk (Walks.bind_stops (V := V) one)
  | gives s' evs x =>
    obtain ⟨fin, two, _⟩ := second x s'
    have same := Walks.unique walk (Walks.bind (V := V) one two)
    cases fin with
    | stops why => cases same
    | gives t' evs' y' =>
      cases same
      exact ⟨s', evs, x, evs', one, two⟩

theorem no_stop {s t : Store} {es : List RowEvent} {y : α} {why : String} {W : (α → Row Q) → Row Q}
    (walk : Walks r s W (.gives t es y)) (stops : ∀ k, W k = .outside why) : False := by
  have other : Walks r s W (.stops why) := by
    intro k acc
    rw [stops k]
    simp only [execRow]
  cases Walks.unique walk other

/-- A walk that reads a place first goes on from what is there. -/
theorem read_parts {p : Place} {V : Held → (β → Row Q) → Row Q} (second : ∀ x, Ends r (V x)) {s t : Store}
    {es : List RowEvent} {y : β} (walk : Walks r s (fun k => .read p fun x => V x k) (.gives t es y)) :
    ∃ s' x evs', Walks r s' (V x) (.gives t evs' y) := by
  obtain ⟨s', _, x, evs', _, two⟩ := walk_parts (W := fun k => .read p k) (V := V) (Ends.read p) second walk
  exact ⟨s', x, evs', two⟩

/-- The slot a cell selects is a slot of the place. -/
theorem slot_parts {sub : Subscript} {p : Place} {i : Nat} {V : Place → (β → Row Q) → Row Q}
    (second : ∀ q, Ends r (V q)) {s t : Store} {es : List RowEvent} {y : β}
    (walk : Walks r s (fun k => withSlot sub p i fun q => V q k) (.gives t es y)) :
    ∃ s' n evs', Walks r s' (V (p.below (Layout.slotPath n))) (.gives t evs' y) := by
  cases reads : sub.reads with
  | false =>
    have form : (fun k => withSlot sub p i fun q => V q k) = V (p.below (Layout.slotPath (sub.slot 0 0 i))) := by
      funext k
      unfold withSlot
      rw [ite_eq_right (by rw [reads]; decide)] <;> rfl
    rw [form] at walk
    exact ⟨s, _, es, walk⟩
  | true =>
    let last : Int → Held → (β → Row Q) → Row Q := fun h w k =>
      match w with
      | .owned (.int 64 false c) => V (p.below (Layout.slotPath (sub.slot h.toNat c.toNat i))) k
      | _ => .outside "a capacity that is no u64"
    let first : Held → (β → Row Q) → Row Q := fun w k =>
      match w with
      | .owned (.int 64 false h) => .read ⟨p.root, p.path ++ [Layout.cap]⟩ fun w => last h w k
      | _ => .outside "a head that is no u64"
    have ends_last : ∀ h w, Ends r (last h w) := by
      intro h w
      by_cases word : ∃ c, w = .owned (.int 64 false c)
      · obtain ⟨c, rfl⟩ := word
        exact second _
      · have out : last h w = fun _ => .outside "a capacity that is no u64" := by
          funext k
          dsimp only [last]
          split
          · exact absurd ⟨_, rfl⟩ word
          · rfl
        rw [out]
        exact Ends.outside _
    have ends_first : ∀ w, Ends r (first w) := by
      intro w
      by_cases word : ∃ h, w = .owned (.int 64 false h)
      · obtain ⟨h, rfl⟩ := word
        exact Ends.andThen (V := last h) (Ends.read _) (ends_last h)
      · have out : first w = fun _ => .outside "a head that is no u64" := by
          funext k
          dsimp only [first]
          split
          · exact absurd ⟨_, rfl⟩ word
          · rfl
        rw [out]
        exact Ends.outside _
    have form : (fun k => withSlot sub p i fun q => V q k) =
        fun k => .read ⟨p.root, p.path ++ [Layout.head]⟩ fun w => first w k := by
      funext k
      unfold withSlot
      rw [ite_eq_left reads] <;> rfl
    rw [form] at walk
    obtain ⟨s₁, w, es₁, walk⟩ := read_parts (V := first) ends_first walk
    by_cases word : ∃ h, w = .owned (.int 64 false h)
    · obtain ⟨h, rfl⟩ := word
      obtain ⟨s₂, w, es₂, walk⟩ := read_parts (V := last h) (ends_last h) walk
      by_cases word : ∃ c, w = .owned (.int 64 false c)
      · obtain ⟨c, rfl⟩ := word
        exact ⟨s₂, _, es₂, walk⟩
      · refine (no_stop (why := "a capacity that is no u64") walk fun k => ?_).elim
        dsimp only [last]
        split
        · exact absurd ⟨_, rfl⟩ word
        · rfl
    · refine (no_stop (why := "a head that is no u64") walk fun k => ?_).elim
      dsimp only [first]
      split
      · exact absurd ⟨_, rfl⟩ word
      · rfl

/-! ## The steps -/

theorem ends_offset (fuel : Nat) (base : KeyedPlace) (s : Tree) (rest : List Tree) (h : Held) :
    Ends (P := Q) r (afterOffset prm source act names fuel base s rest h) := by
  by_cases word : ∃ z, h = .owned (.int 64 false z)
  · obtain ⟨z, rfl⟩ := word
    cases cell : prm.subscript source s with
    | none =>
      have out : (afterOffset prm source act names fuel base s rest (.owned (.int 64 false z)) :
          (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a subscript waits for part L4" := by
        funext k
        simp only [afterOffset, cell]
      rw [out]
      exact Ends.outside _
    | some sub =>
      have out : (afterOffset prm source act names fuel base s rest (.owned (.int 64 false z)) :
          (KeyedPlace → Row Q) → Row Q) = fun k => withSlot sub base.place z.toNat fun q =>
            withSteps prm source act names fuel { place := q, keys := base.keys } rest k := by
        funext k
        simp only [afterOffset, cell]
      rw [out]
      refine ends_of_upTo placeMark_names fun k => ?_
      have next : ∀ q : Place, FormsProof.UpTo r k placeMark
          (withSteps prm source act names fuel { place := q, keys := base.keys } rest k)
          (withSteps prm source act names fuel { place := q, keys := base.keys } rest fun h => .finish (placeMark h)) :=
        fun q => (UpTo.operands.operands prm source act names fuel).2.2.1 _ rest k _ fun h => UpTo.here h
      unfold withSlot
      dsimp only
      split
      · refine UpTo.andThen (Ends.read _) fun w => ?_
        split
        · refine UpTo.andThen (Ends.read _) fun w => ?_
          split
          · exact next _
          · exact UpTo.operands.outside _
        · exact UpTo.operands.outside _
      · exact next _
  · have out : (afterOffset prm source act names fuel base s rest h : (KeyedPlace → Row Q) → Row Q) =
        fun _ => .outside "a subscript offset that is no u64" := by
      funext k
      exact afterOffset_other word k
    rw [out]
    exact Ends.outside _

theorem size_other {step : SStep} (no : ∀ i, step ≠ .index i) (tail : SPath) : size (step :: tail) = 1 + size tail := by
  cases step with
  | index i => exact absurd rfl (no i)
  | field | payload => rfl

variable {rd : ActReads σ}

/-- The steps from one place, where they form no run. -/
theorem steps_reach (key : ∀ s, rd.key s = prm.key source s) {name : String} : ∀ (steps : List Tree) (fuel fuel' j : Nat)
    (base : KeyedPlace) (acts : List (Act σ)) (path : SPath) (s t : Store) (es : List RowEvent) (q : KeyedPlace),
    stepsActs rd name fuel' j steps = some (acts, path) →
    Walks (Q := Q) r s (withSteps prm source act names fuel base steps) (.gives t es q) →
    Reached base.borrowed path q.place := by
  intro steps
  induction steps with
  | nil =>
    intro fuel fuel' j base acts path s t es q gives walk
    have none_ : path = [] := by
      cases fuel' with
      | zero => simp [stepsActs] at gives
      | succ fuel' =>
        simp only [stepsActs, Option.some.injEq, Prod.mk.injEq] at gives
        exact gives.2.symm
    subst none_
    cases fuel with
    | zero => exact (no_stop walk fun k => withSteps_zero base [] k).elim
    | succ fuel =>
      have form : (withSteps prm source act names (fuel + 1) base [] : (KeyedPlace → Row Q) → Row Q) = fun k => k base := by
        funext k
        exact withSteps_nil fuel base k
      rw [form] at walk
      have here : Walks (Q := Q) r s (fun k => k base) (.gives s [] base) := fun k acc => by rw [List.append_nil]
      cases Walks.unique walk here
      exact Reached.nil _ _
  | cons x rest ih =>
    intro fuel fuel' j base acts path s t es q gives walk
    cases fuel' with
    | zero => simp [stepsActs] at gives
    | succ fuel' =>
    cases fuel with
    | zero => exact (no_stop walk fun k => withSteps_zero base (x :: rest) k).elim
    | succ fuel =>
    rcases steps_cons gives with ⟨o, ak, more, as, i, bs, tail, kids, _, plain, none_, _, two, rfl, rfl⟩ |
      ⟨step, tail, wild, no, two, rfl⟩
    · have form : (withSteps prm source act names (fuel + 1) base (x :: rest) : (KeyedPlace → Row Q) → Row Q) =
          fun k => withAtom prm source act names fuel (.node "atom" ak) fun h =>
            afterOffset prm source act names fuel base x rest h k := by
        funext k
        exact withSteps_offset kids plain ((key x).symm.trans none_) base k
      rw [form] at walk
      obtain ⟨s₁, _, h, es₁, _, walk⟩ := walk_parts (V := afterOffset prm source act names fuel base x rest)
        (ends_atom prm source act names fuel _) (ends_offset fuel base x rest) walk
      by_cases word : ∃ z, h = .owned (.int 64 false z)
      case neg => exact (no_stop walk fun k => afterOffset_other word k).elim
      obtain ⟨z, rfl⟩ := word
      cases cell : prm.subscript source x with
      | none =>
        exact (no_stop (why := "a subscript waits for part L4") walk fun k => by simp only [afterOffset, cell]).elim
      | some sub =>
        have form : (afterOffset prm source act names fuel base x rest (.owned (.int 64 false z)) :
            (KeyedPlace → Row Q) → Row Q) = fun k => withSlot sub base.place z.toNat fun q =>
              withSteps prm source act names fuel { place := q, keys := base.keys } rest k := by
          funext k
          simp only [afterOffset, cell]
        rw [form] at walk
        obtain ⟨s₂, n, es₂, walk⟩ := slot_parts
          (V := fun q => withSteps prm source act names fuel { place := q, keys := base.keys } rest)
          (fun q => ends_steps fuel _ rest) walk
        have next := ih fuel fuel' (j + 1) _ bs tail s₂ t es₂ q two walk
        have one : Reached base.borrowed [.index i] (base.place.below (Layout.slotPath n)) :=
          .inl ⟨base.place, base.keys, Layout.slotPath n, rfl, rfl, rfl, fun _ _ _ => ⟨n, [], rfl⟩⟩
        exact one.append next (.inl ⟨_, _, rfl⟩)
    · obtain ⟨why, form⟩ := withSteps_wild (Q := Q) (prm := prm) (source := source) (act := act) (names := names) wild no
      cases part : prm.step source x with
      | none => exact (no_stop (why := why) walk fun k => by rw [form, part]).elim
      | some i =>
        have form : (withSteps prm source act names (fuel + 1) base (x :: rest) : (KeyedPlace → Row Q) → Row Q) =
            withSteps prm source act names fuel (base.below [i]) rest := by
          funext k
          rw [form, part]
        rw [form] at walk
        have next := ih fuel fuel' (j + 1) _ acts tail s t es q two walk
        have one : Reached base.borrowed [step] (base.place.below [i]) :=
          .inl ⟨base.place, base.keys, [i], rfl, rfl, by rw [size_other no]; rfl, fun k tail eq =>
            absurd (List.cons.inj eq).1 (no k)⟩
        exact one.append next (.inl ⟨_, _, rfl⟩)

theorem ends_afterElement (fuel : Nat) (run : Held) (rest : List Tree) (h : Held) :
    Ends (P := Q) r (afterElement prm source act names fuel run rest h) := by
  by_cases word : ∃ z, h = .owned (.int 64 false z)
  · obtain ⟨z, rfl⟩ := word
    cases at_ : derefStep run (.index z.toNat) with
    | none =>
      have out : (afterElement prm source act names fuel run rest (.owned (.int 64 false z)) :
          (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a subscript past the elements of a range reference" := by
        funext k
        simp only [afterElement, at_]
      rw [out]
      exact Ends.outside _
    | some x =>
      cases x with
      | inl q =>
        have out : (afterElement prm source act names fuel run rest (.owned (.int 64 false z)) :
            (KeyedPlace → Row Q) → Row Q) =
              withSteps prm source act names fuel { place := q, keys := run.selectors } rest := by
          funext k
          simp only [afterElement, at_]
        rw [out]
        exact ends_steps fuel _ rest
      | inr n =>
        have out : (afterElement prm source act names fuel run rest (.owned (.int 64 false z)) :
            (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a subscript past the elements of a range reference" := by
          funext k
          simp only [afterElement, at_]
        rw [out]
        exact Ends.outside _
  · have out : (afterElement prm source act names fuel run rest h : (KeyedPlace → Row Q) → Row Q) =
        fun _ => .outside "a subscript offset that is no u64" := by
      funext k
      exact afterElement_other word k
    rw [out]
    exact Ends.outside _

/-- The steps after a run: the first selects an element. -/
theorem element_reach (key : ∀ s, rd.key s = prm.key source s) {name : String} {steps : List Tree} {fuel fuel' j : Nat}
    {run : Held} {acts : List (Act σ)} {path : SPath} {s t : Store} {es : List RowEvent} {q : KeyedPlace}
    (gives : stepsActs rd name fuel' j steps = some (acts, path))
    (walk : Walks (Q := Q) r s (withElement prm source act names fuel run steps) (.gives t es q)) :
    ∃ b ps ks i tail e, run = .range b ps ks ∧ path = .index i :: tail ∧ e ∈ ps ∧
      ∃ rel, q.place = e.below rel ∧ rel.length = size tail := by
  cases fuel with
  | zero => exact (no_stop walk fun k => withElement_zero run steps k).elim
  | succ fuel =>
  cases steps with
  | nil =>
    exact (no_stop (why := "a run of elements outside a borrow") walk fun k => by rw [withElement]).elim
  | cons x rest =>
  cases fuel' with
  | zero => simp [stepsActs] at gives
  | succ fuel' =>
  rcases steps_cons gives with ⟨o, ak, more, as, i, bs, tail, kids, _, plain, _, _, two, rfl, rfl⟩ |
    ⟨step, tail, wild, no, _, rfl⟩
  case inr => exact (no_stop walk fun k => withElement_other wild no run k).elim
  have form : (withElement prm source act names (fuel + 1) run (x :: rest) : (KeyedPlace → Row Q) → Row Q) =
      fun k => withAtom prm source act names fuel (.node "atom" ak) fun h =>
        afterElement prm source act names fuel run rest h k := by
    funext k
    exact withElement_offset kids plain run k
  rw [form] at walk
  obtain ⟨s₁, _, h, es₁, _, walk⟩ := walk_parts (V := afterElement prm source act names fuel run rest)
    (ends_atom prm source act names fuel _) (ends_afterElement fuel run rest) walk
  by_cases word : ∃ z, h = .owned (.int 64 false z)
  case neg => exact (no_stop walk fun k => afterElement_other word k).elim
  obtain ⟨z, rfl⟩ := word
  cases at_ : derefStep run (.index z.toNat) with
  | none =>
    exact (no_stop (why := "a subscript past the elements of a range reference") walk fun k => by
      simp only [afterElement, at_]).elim
  | some d =>
    cases d with
    | inr n =>
      exact (no_stop (why := "a subscript past the elements of a range reference") walk fun k => by
        simp only [afterElement, at_]).elim
    | inl e =>
      have form : (afterElement prm source act names fuel run rest (.owned (.int 64 false z)) :
          (KeyedPlace → Row Q) → Row Q) =
            withSteps prm source act names fuel { place := e, keys := run.selectors } rest := by
        funext k
        simp only [afterElement, at_]
      rw [form] at walk
      cases run with
      | owned _ => cases at_
      | ref _ _ => cases at_
      | range b ps ks =>
        have mem : e ∈ ps := by
          obtain ⟨e', hit, eq⟩ := Option.map_eq_some_iff.1 (show (ps[z.toNat]?).map Sum.inl = some (Sum.inl e) from at_)
          cases eq
          exact List.mem_of_getElem? hit
        rcases steps_reach key rest fuel fuel' (j + 1) _ bs tail s₁ t es₁ q two walk with
          ⟨g, js, rel, eq, is, long, _⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩
        · cases eq
          exact ⟨b, ps, ks, i, tail, e, rfl, rfl, mem, rel, is, long⟩
        · cases eq

/-! ## A range step -/

/-- The elements a range step forms a run of are slots of the one place it applies to, or
elements of the run it applies to. -/
def RunOf (base run : Held) : Prop :=
  ∃ b es ks, run = .range b es ks ∧ ((∃ g js, base = .ref g js ∧ ∀ e ∈ es, ∃ k, e = g.below (Layout.slotPath k)) ∨
    ∃ b' es' js, base = .range b' es' js ∧ ∀ e ∈ es, e ∈ es')

theorem run_parts {sub? : Option Subscript} {base lo hi : Held} {V : Held → (β → Row Q) → Row Q}
    (second : ∀ x, Ends r (V x)) {s t : Store} {es : List RowEvent} {y : β}
    (walk : Walks r s (fun k => withRun sub? base lo hi fun run => V run k) (.gives t es y)) :
    ∃ s' run evs', RunOf base run ∧ Walks r s' (V run) (.gives t evs' y) := by
  by_cases low : ∃ z, lo = .owned (.int 64 false z)
  case neg =>
    refine (no_stop (why := "a run endpoint that is no u64") walk fun k => ?_).elim
    unfold withRun
    split
    · exact absurd ⟨_, rfl⟩ low
    · rfl
  by_cases high : ∃ z, hi = .owned (.int 64 false z)
  case neg =>
    refine (no_stop (why := "a run endpoint that is no u64") walk fun k => ?_).elim
    unfold withRun
    split
    · exact absurd ⟨_, rfl⟩ high
    · rfl
  obtain ⟨l, rfl⟩ := low
  obtain ⟨u, rfl⟩ := high
  by_cases order : u.toNat < l.toNat
  · exact (no_stop (why := "a run whose lower endpoint is past its upper one") walk fun k => by
      simp only [withRun, order, ↓reduceIte]).elim
  cases base with
  | owned _ =>
    exact (no_stop (why := "a referent step of a value that is no reference") walk fun k => by
      simp only [withRun, order, ↓reduceIte]).elim
  | range b ps ks =>
    by_cases past : ps.length < u.toNat
    · exact (no_stop (why := "a run past the elements of the run it is taken of") walk fun k => by
        simp only [withRun, order, past, ↓reduceIte]).elim
    · have form : (fun k => withRun (Q := Q) sub? (.range b ps ks) (.owned (.int 64 false l)) (.owned (.int 64 false u))
          fun run => V run k) = V (.range (b.advance l.toNat) ((ps.drop l.toNat).take (u.toNat - l.toNat)) ks) := by
        funext k
        simp only [withRun, order, past, ↓reduceIte]
      rw [form] at walk
      exact ⟨s, _, es, ⟨b.advance l.toNat, _, ks, rfl, .inr ⟨b, ps, ks, rfl, fun e mem =>
        List.mem_of_mem_drop (List.mem_of_mem_take mem)⟩⟩, walk⟩
  | ref g ks =>
    cases sub? with
    | none =>
      exact (no_stop (why := "a run of a base with no subscript") walk fun k => by
        simp only [withRun, order, ↓reduceIte]).elim
    | some sub =>
      have made : ∀ h c, RunOf (.ref g ks)
          (.range (g.run.advance l.toNat) (slotPlaces sub g h c (offsets l.toNat u.toNat)) ks) := fun h c =>
        ⟨_, _, ks, rfl, .inl ⟨g, ks, rfl, fun e mem => by
          obtain ⟨n, _, rfl⟩ := List.mem_map.1 mem
          exact ⟨_, rfl⟩⟩⟩
      cases reads : sub.reads with
      | false =>
        have form : (fun k => withRun (Q := Q) (some sub) (.ref g ks) (.owned (.int 64 false l)) (.owned (.int 64 false u))
            fun run => V run k) = V (.range (g.run.advance l.toNat) (slotPlaces sub g 0 0 (offsets l.toNat u.toNat)) ks) := by
          funext k
          simp only [withRun, order, reads, Bool.false_eq_true, ↓reduceIte]
        rw [form] at walk
        exact ⟨s, _, es, made 0 0, walk⟩
      | true =>
        let last : Int → Held → (β → Row Q) → Row Q := fun h w k =>
          match w with
          | .owned (.int 64 false c) =>
            V (.range (g.run.advance l.toNat) (slotPlaces sub g h.toNat c.toNat (offsets l.toNat u.toNat)) ks) k
          | _ => .outside "a capacity that is no u64"
        let first : Held → (β → Row Q) → Row Q := fun w k =>
          match w with
          | .owned (.int 64 false h) => .read { g with path := g.path ++ [Layout.cap] } fun w => last h w k
          | _ => .outside "a head that is no u64"
        have ends_last : ∀ h w, Ends r (last h w) := by
          intro h w
          by_cases word : ∃ c, w = .owned (.int 64 false c)
          · obtain ⟨c, rfl⟩ := word
            exact second _
          · have out : last h w = fun _ => .outside "a capacity that is no u64" := by
              funext k
              dsimp only [last]
              split
              · exact absurd ⟨_, rfl⟩ word
              · rfl
            rw [out]
            exact Ends.outside _
        have ends_first : ∀ w, Ends r (first w) := by
          intro w
          by_cases word : ∃ h, w = .owned (.int 64 false h)
          · obtain ⟨h, rfl⟩ := word
            exact Ends.andThen (V := last h) (Ends.read _) (ends_last h)
          · have out : first w = fun _ => .outside "a head that is no u64" := by
              funext k
              dsimp only [first]
              split
              · exact absurd ⟨_, rfl⟩ word
              · rfl
            rw [out]
            exact Ends.outside _
        have form : (fun k => withRun (Q := Q) (some sub) (.ref g ks) (.owned (.int 64 false l)) (.owned (.int 64 false u))
            fun run => V run k) = fun k => .read { g with path := g.path ++ [Layout.head] } fun w => first w k := by
          funext k
          simp only [withRun, order, reads, ↓reduceIte]
          rfl
        rw [form] at walk
        obtain ⟨s₁, w, es₁, walk⟩ := read_parts (V := first) ends_first walk
        by_cases word : ∃ h, w = .owned (.int 64 false h)
        · obtain ⟨h, rfl⟩ := word
          obtain ⟨s₂, w, es₂, walk⟩ := read_parts (V := last h) (ends_last h) walk
          by_cases word : ∃ c, w = .owned (.int 64 false c)
          · obtain ⟨c, rfl⟩ := word
            exact ⟨s₂, _, es₂, made _ _, walk⟩
          · refine (no_stop (why := "a capacity that is no u64") walk fun k => ?_).elim
            dsimp only [last]
            split
            · exact absurd ⟨_, rfl⟩ word
            · rfl
        · refine (no_stop (why := "a head that is no u64") walk fun k => ?_).elim
          dsimp only [first]
          split
          · exact absurd ⟨_, rfl⟩ word
          · rfl

/-- What a run of a base reaches, the base reaches by the same path. -/
theorem RunOf.reached {base run : Held} (of : RunOf base run) {path : SPath} {a : Place} {b : RunBase} {ps ks : List Place}
    {i : String} {tail : SPath} {e : Place} {rel : Path} (is : run = .range b ps ks) (split : path = .index i :: tail)
    (mem : e ∈ ps) (at_ : a = e.below rel) (long : rel.length = size tail) : Reached base path a := by
  subst split at_
  obtain ⟨b', es, js, eq, from_⟩ := of
  rw [is] at eq
  cases eq
  rcases from_ with ⟨g, js, rfl, slots⟩ | ⟨b₁, es₁, js, rfl, sub⟩
  · obtain ⟨k, rfl⟩ := slots e mem
    refine .inl ⟨g, js, Layout.slotPath k ++ rel, rfl, below_below _ _ _, ?_, fun _ _ _ => ⟨k, rel, rfl⟩⟩
    rw [List.length_append, long]
    rfl
  · exact .inr ⟨b₁, es₁, js, i, tail, e, rel, rfl, rfl, sub e mem, rfl, long⟩

/-- What follows a range step of a place: ordinary steps, or steps to an element and then
another range step. The path is that of all the ordinary steps, one after the other. -/
inductive RunTail (rd : ActReads σ) : List Tree → SPath → Prop where
  | last {name : String} {fuel j : Nat} {steps : List Tree} {acts : List (Act σ)} {path : SPath}
      (gives : stepsActs rd name fuel j steps = some (acts, path)) : RunTail rd steps path
  | more {name nlo nhi l h : String} {fuel fl fu j : Nat} {i x lo hi : Tree} {mid rest : List Tree}
      {acts ls us : List (Act σ)} {path back : SPath}
      (gives : stepsActs rd name fuel j (i :: mid) = some (acts, path)) (range : RunStep x lo hi)
      (lower : atomActs rd nlo fl lo = some (ls, l)) (upper : atomActs rd nhi fu hi = some (us, h))
      (tail : RunTail rd rest back) : RunTail rd ((i :: mid) ++ x :: rest) (path ++ back)

/-- The ordinary steps after a range step over a base. -/
private theorem range_once (key : ∀ s, rd.key s = prm.key source s) {name : String} {x lo hi : Tree} (range : RunStep x lo hi)
    {steps : List Tree} {fuel fuel' j : Nat} {base : Held} {acts : List (Act σ)} {path : SPath} {s t : Store}
    {es : List RowEvent} {q : KeyedPlace} (gives : stepsActs rd name fuel' j steps = some (acts, path))
    (walk : Walks (Q := Q) r s (withRangeStep prm source act names fuel base x steps) (.gives t es q)) :
    path ≠ [] ∧ Reached base path q.place := by
  cases fuel with
  | zero => exact (no_stop walk fun k => withRangeStep_zero base x steps k).elim
  | succ fuel =>
  let run : Held → Held → (KeyedPlace → Row Q) → Row Q := fun l h k =>
    withRun (prm.subscript source x) base l h fun run => withElement prm source act names fuel run steps k
  have form : (withRangeStep prm source act names (fuel + 1) base x steps : (KeyedPlace → Row Q) → Row Q) =
      fun k => withAtom prm source act names fuel lo fun l => withAtom prm source act names fuel hi fun h => run l h k := by
    funext k
    exact withRangeStep_ends range fuel base steps k
  have ends_run : ∀ l h, Ends r (run l h) := fun l h => ends_of_upTo placeMark_names fun k => by
    have next : ∀ x : Held, FormsProof.UpTo r k placeMark (withElement prm source act names fuel x steps k)
        (withElement prm source act names fuel x steps fun h => .finish (placeMark h)) := fun x =>
      (UpTo.operands.operands prm source act names fuel).2.2.2.2.2 x steps k _ fun h => UpTo.here h
    dsimp only [run]
    unfold withRun
    repeat' first
      | exact UpTo.operands.outside _
      | exact next _
      | (refine UpTo.andThen (Ends.read _) ?_; intro)
      | split
  rw [form] at walk
  obtain ⟨s₁, _, l, es₁, _, walk⟩ := walk_parts
    (V := fun l k => withAtom prm source act names fuel hi fun h => run l h k)
    (ends_atom prm source act names fuel lo) (fun l => Ends.andThen (V := run l) (ends_atom prm source act names fuel hi) (ends_run l))
    walk
  obtain ⟨s₂, _, h, es₂, _, walk⟩ := walk_parts (V := run l) (ends_atom prm source act names fuel hi) (ends_run l) walk
  obtain ⟨s₃, made, es₃, of, walk⟩ := run_parts (V := fun run => withElement prm source act names fuel run steps)
    (fun run => ends_element fuel run steps) walk
  obtain ⟨b, ps, ks, i, tail, e, is, split, mem, rel, at_, long⟩ := element_reach key gives walk
  exact ⟨by rw [split]; exact List.cons_ne_nil _ _, of.reached is split mem at_ long⟩

/-- The steps after a range step over a base, with any number of range steps among them. -/
theorem range_reach (key : ∀ s, rd.key s = prm.key source s) {x lo hi : Tree} (range : RunStep x lo hi)
    {steps : List Tree} {fuel : Nat} {base : Held} {path : SPath} {s t : Store} {es : List RowEvent} {q : KeyedPlace}
    (tail : RunTail rd steps path)
    (walk : Walks (Q := Q) r s (withRangeStep prm source act names fuel base x steps) (.gives t es q)) :
    Reached base path q.place := by
  induction tail generalizing x lo hi fuel base s t es q with
  | last gives => exact (range_once key range gives walk).2
  | @more _ _ _ _ _ _ _ _ _ i x' _ _ mid rest _ _ _ path back gives range' _ _ _ ih =>
    have form : (withRangeStep prm source act names fuel base x ((i :: mid) ++ x' :: rest) :
        (KeyedPlace → Row Q) → Row Q) = fun k => withRangeStep prm source act names fuel base x (i :: mid) fun q =>
          withRangeStep prm source act names (fuel - 1 - mid.length - 1 - 1) q.borrowed x' rest k :=
      funext fun k => withRangeStep_next range range' i mid rest (steps_shapes gives) fuel base k
    rw [form] at walk
    have ends : ∀ n h y ys, Ends (P := Q) r (withRangeStep prm source act names n h y ys) := fun n h y ys =>
      ends_of_upTo placeMark_names fun k =>
        (UpTo.operands.operands prm source act names n).2.2.2.2.1 h y ys k _ fun h => UpTo.here h
    obtain ⟨_, _, m, _, one, two⟩ := walk_parts
      (V := fun q k => withRangeStep prm source act names (fuel - 1 - mid.length - 1 - 1) q.borrowed x' rest k)
      (ends _ _ _ _) (fun _ => ends _ _ _ _) walk
    obtain ⟨some_, first⟩ := range_once key range gives one
    exact first.append (ks := m.keys) (ih range' two) (.inr some_)

/-- The steps below what a binding's reference holds, with range steps among them. -/
theorem referent_reach (key : ∀ s, rd.key s = prm.key source s) {name : String} {x lo hi : Tree}
    (range : RunStep x lo hi) {above rest : List Tree} {fuel fuel₁ j : Nat} {h : Held} {as : List (Act σ)}
    {front back : SPath} {s t : Store} {es : List RowEvent} {q : KeyedPlace}
    (first : stepsActs rd name fuel₁ j above = some (as, front)) (second : RunTail rd rest back)
    (walk : Walks (Q := Q) r s (afterReferent prm source act names fuel (above ++ x :: rest) h) (.gives t es q)) :
    Reached h (front ++ back) q.place := by
  have each : ∀ s ∈ above, TakenStep s := steps_shapes first
  have ranged := range.ranged
  cases h with
  | owned w => exact (no_stop (why := "a referent step of a value that is no reference") walk fun _ => rfl).elim
  | ref g ks =>
    have form : (afterReferent prm source act names fuel (above ++ x :: rest) (.ref g ks) :
        (KeyedPlace → Row Q) → Row Q) = fun k => withSteps prm source act names fuel { place := g, keys := ks } above
          fun q => withRangeStep prm source act names (fuel - above.length - 1) q.borrowed x rest k := by
      funext k
      show withSteps prm source act names fuel { place := g, keys := ks } (above ++ x :: rest) k = _
      rw [withSteps_append above (x :: rest) fuel _ k each]
      refine congrArg _ (funext fun q => ?_)
      exact withSteps_range range rest k _ q
    rw [form] at walk
    obtain ⟨s₁, _, m, es₁, one, two⟩ := walk_parts
      (V := fun q k => withRangeStep prm source act names (fuel - above.length - 1) q.borrowed x rest k)
      (ends_steps fuel _ above) (fun q => ends_of_upTo placeMark_names fun k =>
        (UpTo.operands.operands prm source act names _).2.2.2.2.1 _ x rest k _ fun h => UpTo.here h) walk
    exact (steps_reach key above fuel fuel₁ j _ as front s s₁ _ m first one).append (ks := m.keys)
      (range_reach key range second two) (.inl ⟨_, _, rfl⟩)
  | range b ps ks =>
    cases above with
    | nil =>
      have none_ : front = [] := by
        cases fuel₁ with
        | zero => simp [stepsActs] at first
        | succ =>
          simp only [stepsActs, Option.some.injEq, Prod.mk.injEq] at first
          exact first.2.symm
      subst none_
      have form : (afterReferent prm source act names fuel ([] ++ x :: rest) (.range b ps ks) :
          (KeyedPlace → Row Q) → Row Q) = withRangeStep prm source act names fuel (.range b ps ks) x rest := by
        funext k
        exact ite_eq_left ranged
      rw [form] at walk
      exact range_reach key range second walk
    | cons y mid =>
      have plain : hasNode y.kids "range_tail" = false := (each y List.mem_cons_self).plain
      have form : (afterReferent prm source act names fuel (y :: mid ++ x :: rest) (.range b ps ks) :
          (KeyedPlace → Row Q) → Row Q) = fun k => withElement prm source act names fuel (.range b ps ks) (y :: mid)
            fun q => withRangeStep prm source act names (fuel - mid.length - 1 - 1) q.borrowed x rest k := by
        funext k
        have out : afterReferent prm source act names fuel (y :: mid ++ x :: rest) (.range b ps ks) k =
            withElement prm source act names fuel (.range b ps ks) (y :: mid ++ x :: rest) k :=
          ite_eq_right (by rw [plain]; decide)
        rw [out, withElement_append y mid (x :: rest) fuel _ k each]
        refine congrArg _ (funext fun q => ?_)
        exact withSteps_range range rest k _ q
      rw [form] at walk
      obtain ⟨s₁, _, m, es₁, one, two⟩ := walk_parts
        (V := fun q k => withRangeStep prm source act names (fuel - mid.length - 1 - 1) q.borrowed x rest k)
        (ends_element fuel _ (y :: mid)) (fun q => ends_of_upTo placeMark_names fun k =>
          (UpTo.operands.operands prm source act names _).2.2.2.2.1 _ x rest k _ fun h => UpTo.here h) walk
      obtain ⟨b', ps', ks', i, tail, e, is, split, mem, rel, at_, long⟩ := element_reach key first one
      subst split
      exact Reached.append (.inr ⟨b', ps', ks', i, tail, e, rel, is, rfl, mem, at_, long⟩) (ks := m.keys)
        (range_reach key range second two) (.inr (by simp))

end RowReach
end DescribeProof
end Kernel
