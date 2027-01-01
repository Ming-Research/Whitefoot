module

public import Whitefoot.DescribeProof.Expressions.ActParts
public import Whitefoot.DescribeProof.KnownReferents.Holds
public import Whitefoot.DescribeProof.RootTypes.Fuel
public import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# The acts of a place on the way to a run (part L8, #2272)

The source names a place by a binding and steps with no subscript (`PlaceFrom`). Where one
of the steps is a range, or the binding is of a run (`InRun`), the acts of the place give
the reference it is reached through a run whose start the source fixes (`RunMade`), by the
name `holder` says. The same holds of the run a range step forms, which may also divide
the run a parameter was passed. An atom that borrows such a place, or copies such a
binding, then gives a run or the number of its entries (`atom_run`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (StepAs StepsAs steps_as scopeReads)

variable {σ : StateSetting} {F : Fixes} {rd : ActReads σ}

/-! ## Steps with no subscript -/

/-- Each step but a range and a reference's referent is a field or a payload field. -/
def KnownSteps (steps : List Tree) : Prop :=
  ∀ s ∈ steps, hasNode s.kids "range_tail" = false → isReferentStep s = false →
    ∃ step, wildStep s = some step ∧ step ≠ .index "*"

theorem step_plain {s : Tree} {st : SStep} (h : StepAs s st) :
    hasNode s.kids "range_tail" = false ∧ isReferentStep s = false := by
  refine ⟨h.1, ?_⟩
  cases one : isReferentStep s with
  | false => rfl
  | true =>
    exfalso
    unfold isReferentStep at one
    split at one
    · next t kids =>
      cases st with
      | index i =>
        obtain ⟨_, _, _, _, _, _, eq, _⟩ := h
        rw [kids] at eq
        cases eq
      | field f =>
        have wild : wildStep s = some (.field f) := h.2.2
        simp only [wildStep, kids] at wild
        split at wild <;> cases wild
      | payload v f =>
        have wild : wildStep s = some (.payload v f) := h.2.2
        simp only [wildStep, kids] at wild
        split at wild <;> cases wild
    · cases one

/-- Known steps give the path of the acts that take them one by one. -/
theorem steps_wild : ∀ {steps : List Tree} {path : SPath}, StepsAs steps path → KnownSteps steps →
    wildPath steps = some path
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
  | s :: rest, st :: path, h, known => by
    obtain ⟨one, more⟩ := h
    have later := steps_wild more fun x mem => known x (List.mem_cons_of_mem _ mem)
    have plain := step_plain one
    have here : wildStep s = some st := by
      cases st with
      | field _ | payload _ _ => exact one.2.2
      | index i =>
        obtain ⟨step, wild, no⟩ := known s List.mem_cons_self plain.1 plain.2
        obtain ⟨_, _, star, _⟩ := one
        exact absurd (Option.some.inj (wild.symm.trans star)) no
    unfold wildPath at later ⊢
    have kept : (s :: rest).filter (fun s => !hasNode s.kids "range_tail") =
        s :: rest.filter fun s => !hasNode s.kids "range_tail" := by
      rw [List.filter_cons, plain.1] <;> rfl
    rw [kept, List.mapM_cons, here, later] <;> rfl

/-- The steps the acts take one by one are no range and no referent, and a path of known
steps has no offset. -/
theorem steps_plain {name : String} {fuel j : Nat} {steps : List Tree} {as : List (Act σ)} {path : SPath}
    (h : stepsActs rd name fuel j steps = some (as, path)) :
    (∀ s ∈ steps, hasNode s.kids "range_tail" = false ∧ isReferentStep s = false) ∧
      (KnownSteps steps → ∀ i, SStep.index i ∉ path) := by
  have each := steps_as _ _ _ _ _ h
  clear h
  induction steps generalizing path with
  | nil =>
    cases path with
    | nil => exact ⟨fun _ mem => (by cases mem), fun _ _ mem => (by cases mem)⟩
    | cons _ _ => exact False.elim each
  | cons s rest ih =>
    cases path with
    | nil => exact False.elim each
    | cons st path =>
      obtain ⟨one, more⟩ := each
      obtain ⟨below, named⟩ := ih more
      have plain := step_plain one
      refine ⟨fun x mem => ?_, fun known i mem => ?_⟩
      · rcases List.mem_cons.1 mem with rfl | mem
        · exact plain
        · exact below x mem
      · rcases List.mem_cons.1 mem with rfl | mem
        · obtain ⟨step, wild, no⟩ := known s List.mem_cons_self plain.1 plain.2
          obtain ⟨_, _, star, _⟩ := one
          exact no (Option.some.inj (wild.symm.trans star))
        · exact named (fun x inside => known x (List.mem_cons_of_mem _ inside)) i mem

/-! ## A place the source names -/

/-- The binding `b` refers to a fixed place that is no run, which the acts know. -/
def FromFixed (F : Fixes) (rd : ActReads σ) (b : String) : Prop :=
  ((∃ R, F.refers b R) ∨ F.part b) ∧
    ∃ rb, rd.place b = some rb ∧ rb.run = false ∧ rb.path.contains (.index "*") = false

/-- The binding `b` is of a run whose start the source fixes, so it refers to the whole of
no root. -/
def FromRun (F : Fixes) (rd : ActReads σ) (b : String) : Prop := F.run b ∧ rd.referent b = none

/-- The place `p` is the binding `b` and the known steps `steps`; a reference they start
through is one whose referent the source fixes. -/
structure PlaceFrom (F : Fixes) (rd : ActReads σ) (p : Tree) (b : String) (steps : List Tree) : Prop where
  kids : ∃ y, p.kids = .node "pbase" [.leaf y] :: steps ∧ List.lookup y.text rd.names = some b
  known : KnownSteps steps
  base : ∀ a rest, steps = a :: rest → isReferentStep a = true → FromRun F rd b ∨ FromFixed F rd b

/-- The steps lead into a run: one of them is a range, or they start through a binding of a
run. -/
def InRun (F : Fixes) (rd : ActReads σ) (b : String) (steps : List Tree) : Prop :=
  (∃ s ∈ steps, hasNode s.kids "range_tail" = true) ∨
    ∃ a rest, steps = a :: rest ∧ isReferentStep a = true ∧ FromRun F rd b

/-- The name the acts of a place give the reference it is reached through. -/
def holder (name : String) (steps : List Tree) : String :=
  if steps.any (fun s => hasNode s.kids "range_tail") = true then name ++ " run" else name ++ " reference"

/-- The acts read `parent` of a binding of a fixed place that is no run. -/
def ReadFixed (F : Fixes) (acts : List (Act σ)) (q : PlaceAt) (parent : String) : Prop :=
  ∃ pre post b, acts = pre ++ .read parent b [] :: post ∧ ((∃ R, F.refers b R) ∨ F.part b) ∧
    ∃ rb, q.referent = some rb ∧ rb.run = false ∧ rb.path.contains (.index "*") = false

/-- What the acts of such a place give. -/
structure PlaceMade (F : Fixes) (rd : ActReads σ) (name b : String) (steps : List Tree) (acts : List (Act σ))
    (at_ : PlaceAt) : Prop where
  offset : ∀ i, SStep.index i ∉ at_.path
  from_ : ∀ parent, at_.through = some parent → RunMade F acts parent ∨ ReadFixed F acts at_ parent
  within : InRun F rd b steps → at_.root = none ∧ at_.through = some (holder name steps) ∧
    RunMade F acts (holder name steps)

/-- A run is formed of a place the acts do not know only where the reference to its base is
to a run or to an unknown place. -/
theorem source_known {run : RunBorrow} {q : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (found : runSource rd run q ty = some made) (open_ : made.place = none) {rp : ReferentPlace}
    (referent : q.referent = some rp) (known : rp.path.contains (.index "*") = false) : rp.run = true := by
  cases off : rp.run with
  | true => rfl
  | false =>
    exfalso
    have keeps : (q.referent.filter fun r => !r.path.contains (.index "*")) = some rp :=
      Option.filter_eq_some_iff.2 ⟨referent, by simp only [known, Bool.not_false]⟩
    unfold runSource at found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    dsimp only at found
    split at found
    · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      cases found
      have open_ : ((q.referent.filter fun r => !r.path.contains (.index "*")).map fun r => (r.root, r.path)) = none := open_
      rw [keeps] at open_
      cases open_
    · split at found
      · cases found
        cases open_
      · split at found
        · cases found
          cases open_
        · next none_ =>
          have yes : ((q.referent.filter fun r => !r.path.contains (.index "*")).filter fun r => !r.run) = some rp :=
            Option.filter_eq_some_iff.2 ⟨keeps, by simp only [off, Bool.not_false]⟩
          cases yes.symm.trans none_

theorem places_made : ∀ n : Nat,
    (∀ name p b steps acts at_, PlaceFrom F rd p b steps → placeActs rd name n p = some (acts, at_) →
      PlaceMade F rd name b steps acts at_) ∧
    ∀ name run e b steps acts made, PlaceFrom F rd run.base b steps → runActs rd name n run e = some (acts, made) →
      RunMade F acts name
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ got => ?_, fun _ _ _ _ _ _ _ _ got => ?_⟩
    · unfold placeActs at got
      cases got
    · unfold runActs at got
      cases got
  | n + 1 => by
    obtain ⟨place, runs⟩ := places_made n
    refine ⟨fun name p b steps acts at_ from_ got => ?_, fun name run e b steps acts made from_ got => ?_⟩
    · obtain ⟨x, r, steps', kids, scope, how⟩ := place_cases got
      obtain ⟨y, kids', scope'⟩ := from_.kids
      obtain ⟨same, rfl⟩ := List.cons.inj (kids'.symm.trans kids)
      cases same
      obtain rfl := Option.some.inj (scope'.symm.trans scope)
      rcases how with ⟨_, more, root, through, _⟩ | ⟨t, s, rest, as, eq, one, more, rfl, root, through, referent⟩ |
        ⟨above, s, rest, run, as, made, bs, eq, _, ranged, borrows, formed, more, rfl, root, through, _⟩
      · obtain ⟨each, named⟩ := steps_plain more
        refine ⟨named from_.known, fun parent is => ?_, fun inside => ?_⟩
        · rw [through] at is
          cases is
        · exfalso
          rcases inside with ⟨s, mem, yes⟩ | ⟨a, rest, eq, ref, _⟩
          · rw [(each s mem).1] at yes
            cases yes
          · subst eq
            rw [(each a List.mem_cons_self).2] at ref
            cases ref
      · subst eq
        obtain ⟨each, named⟩ := steps_plain more
        have ref : isReferentStep s = true := by
          unfold isReferentStep
          rw [one]
        have none_ : ∀ x ∈ s :: rest, hasNode x.kids "range_tail" = false := fun x mem => by
          rcases List.mem_cons.1 mem with rfl | mem
          · rw [one]
            rfl
          · exact (each x mem).1
        have name_ : holder name (s :: rest) = name ++ " reference" := by
          unfold holder
          refine ite_eq_right fun yes => ?_
          obtain ⟨x, mem, yes⟩ := List.any_eq_true.1 yes
          rw [none_ x mem] at yes
          cases yes
        have copied : F.run b → RunMade F (.read (name ++ " reference") b [] :: as) (name ++ " reference") :=
          fun run => RunMade.later as (.copy (as := []) run)
        refine ⟨named fun x mem => from_.known x (List.mem_cons_of_mem _ mem), fun parent is => ?_, fun inside => ?_⟩
        · obtain rfl := Option.some.inj (through.symm.trans is)
          rcases from_.base s rest rfl ref with ⟨run, _⟩ | ⟨kind, rb, placed, off, star⟩
          · exact .inl (copied run)
          · exact .inr ⟨[], as, b, rfl, kind, rb, referent.trans placed, off, star⟩
        · rcases inside with ⟨x, mem, yes⟩ | ⟨_, _, _, _, run, known⟩
          · rw [none_ x mem] at yes
            cases yes
          · rw [name_]
            exact ⟨root.trans known, through, copied run⟩
      · subst eq
        have base := (run_borrow_parts borrows).2.2.1
        have sub : PlaceFrom F rd run.base b above := by
          refine ⟨⟨_, ?_, scope⟩, fun k mem => from_.known k (List.mem_append_left _ mem), fun a tail eq ref =>
            from_.base a (tail ++ s :: rest) (by rw [eq] <;> rfl) ref⟩
          rw [base]
          exact List.dropLast_concat
        have made_ := (runs _ _ _ _ _ _ _ sub formed).later bs
        have name_ : holder name (above ++ s :: rest) = name ++ " run" := by
          unfold holder
          exact ite_eq_left (List.any_eq_true.2 ⟨s, by simp, ranged⟩)
        obtain ⟨each, named⟩ := steps_plain more
        refine ⟨named fun x mem => from_.known x (by simp [mem]), fun parent is => .inl ?_, fun _ => ?_⟩
        · obtain rfl := Option.some.inj (through.symm.trans is)
          exact made_
        · rw [name_]
          exact ⟨root, through, made_⟩
    · obtain ⟨bs, q, ls, lo, us, hi, ty, form, parts, rfl⟩ := run_cases got
      have under := place _ _ _ _ _ _ from_ parts.base
      have dividing : ∀ parent, q.through = some parent → made.place = none → RunMade F (bs ++ ls ++ us) parent := by
        intro parent is none_
        rcases under.from_ parent is with done | ⟨_, _, _, _, _, rb, referent, off, star⟩
        · exact (done.later ls).later us
        · rw [source_known parts.source none_ referent star] at off
          cases off
      obtain ⟨_, _, _, _, _, _, _, how⟩ := source_cases parts.source
      have parented : ∀ parent, made.place = none → made.parent = some parent → q.through = some parent := by
        intro parent none_ is
        rcases how with ⟨_, _, _, ⟨_, through, eq⟩, _⟩ | ⟨_, ⟨_, _, placed, _⟩ | ⟨_, no, _⟩ | ⟨_, _, _, _, through, eq⟩⟩
        · exact through.trans (eq.symm.trans is)
        · rw [placed] at none_
          cases none_
        · rw [no] at is
          cases is
        · exact through.trans (eq.symm.trans is)
      cases parts.forms with
      | known root path place_ =>
        rcases how with ⟨_, _, _, ⟨parent, is, eq⟩, _⟩ | ⟨_, ⟨_, _, _, none_⟩ | ⟨_, none_, _⟩ | ⟨_, none_, _⟩⟩
        · rw [eq]
          rcases under.from_ parent is with done | ⟨pre, post, y, eq', kind, _⟩
          · exact .divided ((done.later ls).later us)
          · rw [eq', show pre ++ Act.read parent y [] :: post ++ ls ++ us = pre ++ Act.read parent y [] :: (post ++ ls ++ us) by
              simp]
            exact .passed kind
        · rw [none_]
          exact .storage fun _ _ _ _ bad => by cases bad
        · rw [none_]
          exact .storage fun _ _ _ _ bad => by cases bad
        · rw [place_] at none_
          cases none_
      | part parent none_ is empty => exact .slice (dividing parent (parented parent none_ is) none_)
      | below parent baseTy none_ is more typed =>
        have path : made.below = q.path := by
          rcases how with ⟨_, _, empty, _⟩ | ⟨_, ⟨_, _, placed, _⟩ | ⟨_, no, _⟩ | ⟨_, _, below, _⟩⟩
          · exact absurd empty more
          · rw [placed] at none_
            cases none_
          · rw [no] at is
            cases is
          · exact below
        rw [List.append_cons]
        exact .slice (.part (dividing parent (parented parent none_ is) none_) (by rw [path]; exact no_offset under.offset))

/-! ## The atoms that name such a place -/

theorem last_step (steps : List Tree) : steps = [] ∨ ∃ front l, steps = front ++ [l] := by
  rcases List.eq_nil_or_concat steps with none_ | ⟨front, l, eq⟩
  · exact .inl none_
  · exact .inr ⟨front, l, by rw [eq, List.concat_eq_append]⟩

/-- The steps of a place without its last one, where that is no range and no referent. -/
theorem InRun.front {b : String} {front : List Tree} {l : Tree} (inside : InRun F rd b (front ++ [l]))
    (range : hasNode l.kids "range_tail" = false) (referent : isReferentStep l = false) (name : String) :
    InRun F rd b front ∧ holder name (front ++ [l]) = holder name front := by
  constructor
  · rcases inside with ⟨s, mem, yes⟩ | ⟨a, rest, eq, ref, run⟩
    · rcases List.mem_append.1 mem with mem | mem
      · exact .inl ⟨s, mem, yes⟩
      · rw [List.mem_singleton.1 mem, range] at yes
        cases yes
    · cases front with
      | nil =>
        cases eq
        rw [referent] at ref
        cases ref
      | cons c front =>
        cases eq
        exact .inr ⟨_, _, rfl, ref, run⟩
  · unfold holder
    rw [List.any_append, List.any_cons, List.any_nil, range, Bool.or_false, Bool.or_false]

theorem PlaceFrom.front {p : Tree} {b pr : String} {front : List Tree} {l : Tree} (h : PlaceFrom F rd p b (front ++ [l])) :
    PlaceFrom F rd (.node pr p.kids.dropLast) b front := by
  obtain ⟨y, kids, scope⟩ := h.kids
  refine ⟨⟨y, ?_, scope⟩, fun k mem => h.known k (List.mem_append_left _ mem), fun a tail eq ref =>
    h.base a (tail ++ [l]) (by rw [eq] <;> rfl) ref⟩
  show p.kids.dropLast = _
  rw [kids]
  exact List.dropLast_concat (l₁ := .node "pbase" [.leaf y] :: front)

/-- A borrow that ends in a range is of no descriptor. -/
theorem run_no_descriptor {p : Tree} {run : RunBorrow} (borrows : runBorrow? p = some run)
    (cells : Tree → Option SelectorCells) : descriptorBorrow? cells p = none := by
  obtain ⟨last, ⟨o, tail, d, kids, ends⟩, _⟩ := run_borrow_parts borrows
  cases desc : descriptorBorrow? cells p with
  | none => rfl
  | some _ =>
    exfalso
    unfold descriptorBorrow? at desc
    rw [last] at desc
    obtain ⟨_, eq, desc⟩ := Option.bind_eq_some_iff.1 desc
    cases eq
    dsimp only at desc
    split at desc
    · next hk =>
      rw [(List.cons.inj (List.cons.inj (kids.symm.trans hk)).2).2] at ends
      cases ends
    · next hk =>
      rw [(List.cons.inj (List.cons.inj (kids.symm.trans hk)).2).2] at ends
      cases List.mem_singleton.1 (List.mem_of_find?_eq_some ends)
    · cases desc

/-- The run a place ends in, where the source names the place. -/
theorem PlaceFrom.run {p : Tree} {b : String} {steps : List Tree} {run : RunBorrow} (h : PlaceFrom F rd p b steps)
    (borrows : runBorrow? p = some run) : ∃ front, steps = front ++ [run.step] ∧
      hasNode run.step.kids "range_tail" = true ∧ PlaceFrom F rd run.base b front := by
  obtain ⟨last, step, base, _⟩ := run_borrow_parts borrows
  obtain ⟨y, kids, _⟩ := h.kids
  rw [kids] at last
  rcases last_step steps with rfl | ⟨front, l, rfl⟩
  · obtain ⟨_, _, _, shape, _⟩ := step
    have eq : Tree.node "pbase" [.leaf y] = run.step := Option.some.inj last
    rw [← eq] at shape
    cases shape
  · have same : l = run.step := by
      rw [← List.cons_append, List.getLast?_concat] at last
      exact Option.some.inj last
    subst same
    exact ⟨front, rfl, step.ranged, by rw [base]; exact h.front⟩

/-- The acts that read a measure of such a place take it through the same reference. -/
theorem measure_made {name b : String} {fuel : Nat} {p base : Tree} {how : MeasureRead} {steps : List Tree}
    {acts : List (Act σ)} (from_ : PlaceFrom F rd p b steps) (inside : InRun F rd b steps)
    (is : base = .node p.prod p.kids.dropLast) (last : ∀ s, p.kids.getLast? = some s →
      hasNode s.kids "range_tail" = false ∧ isReferentStep s = false)
    (got : measureActs rd name fuel p base how = some acts) :
    ∃ as x, acts = as ++ [x] ∧ RunMade F as (holder name steps) := by
  cases fuel with
  | zero =>
    unfold measureActs at got
    cases got
  | succ fuel =>
  rcases last_step steps with rfl | ⟨front, l, rfl⟩
  · rcases inside with ⟨_, mem, _⟩ | ⟨_, _, eq, _⟩
    · cases mem
    · cases eq
  obtain ⟨y, kids, _⟩ := from_.kids
  obtain ⟨plain, notRef⟩ := last l (by rw [kids, ← List.cons_append, List.getLast?_concat])
  obtain ⟨inFront, same⟩ := inside.front plain notRef name
  rw [same]
  have sub : PlaceFrom F rd base b front := by
    rw [is]
    exact from_.front
  have placed : ∀ {as : List (Act σ)} {q : PlaceAt}, placeActs rd name fuel base = some (as, q) →
      RunMade F as (holder name front) := fun h => (((places_made fuel).1 _ _ _ _ _ _ sub h).within inFront).2.2
  cases how with
  | elements | entries =>
    unfold measureActs at got
    split at got
    · next run borrows =>
      obtain ⟨⟨as, made⟩, h, eq⟩ := Option.map_eq_some_iff.1 got
      cases eq
      obtain ⟨above, rfl, ranged, under⟩ := sub.run borrows
      refine ⟨as, _, rfl, ?_⟩
      have name_ : holder name (above ++ [run.step]) = name ++ " run" := by
        unfold holder
        exact ite_eq_left (show ((above ++ [run.step]).any fun s => hasNode s.kids "range_tail") = true from
          List.any_eq_true.2 ⟨run.step, List.mem_append_right _ List.mem_cons_self, ranged⟩)
      rw [name_]
      exact (places_made fuel).2 _ _ _ _ _ _ _ under h
    · obtain ⟨⟨as, q⟩, h, got⟩ := Option.bind_eq_some_iff.1 got
      obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
      obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
      cases got
      exact ⟨as, _, rfl, placed h⟩
  | constant _ | word _ =>
    unfold measureActs at got
    obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
    obtain ⟨⟨as, q⟩, h, got⟩ := Option.bind_eq_some_iff.1 got
    dsimp only at got
    split at got
    · cases got
      exact ⟨as, _, rfl, placed h⟩
    · obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
      cases got
      exact ⟨as, _, rfl, placed h⟩

/-- What a measure is read of is the place without its last step, a name. -/
theorem measured_base {prm : RowParams} {src : Source} {p base : Tree} {how : MeasureRead}
    (h : measured? prm src p = some (base, how)) : base = .node p.prod p.kids.dropLast ∧
      ∀ s, p.kids.getLast? = some s → hasNode s.kids "range_tail" = false ∧ isReferentStep s = false := by
  obtain ⟨⟨m, s⟩, named, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  unfold namedLast? at named
  split at named
  · next s' last =>
    split at named
    · next a c kids =>
      cases named
      refine ⟨rfl, fun t at_ => ?_⟩
      cases last.symm.trans at_
      unfold isReferentStep
      rw [kids]
      exact ⟨rfl, rfl⟩
    · cases named
  · cases named

/-- The read of such a place as an atom, whose last act is the read. -/
theorem read_run {prm : RowParams} {src : Source} {name v b : String} {fuel : Nat} {pk steps : List Tree}
    {acts : List (Act σ)} (from_ : PlaceFrom F rd (.node "place" pk) b steps) (inside : InRun F rd b steps)
    (measures : rd.measure = measured? prm src)
    (got : atomActs rd name fuel (.node "atom" [.node "place" pk]) = some (acts, v)) :
    v = name ∧ ∃ as x, acts = as ++ [x] ∧ RunMade F as (holder name steps) := by
  cases fuel with
  | zero =>
    unfold atomActs at got
    cases got
  | succ fuel =>
    have got : (match rd.measure (.node "place" pk) with
        | some (b, how) => (measureActs rd name fuel (.node "place" pk) b how).map fun as => (as, name)
        | none => (placeActs rd name fuel (.node "place" pk)).bind fun (as, q) =>
            (q.reading name).bind fun act => some (as ++ [act], name)) = some (acts, v) := by
      unfold atomActs at got
      exact got
    split at got
    · next base how measure =>
      obtain ⟨as, h, eq⟩ := Option.map_eq_some_iff.1 got
      cases eq
      rw [measures] at measure
      obtain ⟨is, last⟩ := measured_base measure
      exact ⟨rfl, measure_made from_ inside is last h⟩
    · obtain ⟨⟨as, q⟩, h, got⟩ := Option.bind_eq_some_iff.1 got
      obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
      cases got
      exact ⟨rfl, as, _, rfl, (((places_made fuel).1 _ _ _ _ _ _ from_ h).within inside).2.2⟩

/-- The atom that gives a reference to a place in a run gives a run, or the number of its
entries: a borrow of the place, or a copy of the binding. A descriptor is a run of storage
itself. -/
theorem atom_run {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn} {q : SPos} {name v b : String}
    {fuel : Nat} {ak steps : List Tree} {p : Tree} {acts : List (Act σ)}
    (refers : referredPlace? (.node "atom" ak) = some p)
    (from_ : descriptorBorrow? (prm.storage src) p = none → PlaceFrom F (scopeReads prm sp src f q) p b steps)
    (inside : (descriptorBorrow? (prm.storage src) p).isSome = true ∨ InRun F (scopeReads prm sp src f q) b steps)
    (selector : ∀ amp d, ak = [.node "borrow_expr" [amp, p]] → runBorrow? p = none →
      descriptorBorrow? (prm.storage src) p = some d →
        ∀ s, p.kids.getLast? = some s → prm.key src s = none ∧ prm.measure src s = none)
    (made : atomActs (scopeReads prm sp src f q) name fuel (.node "atom" ak) = some (acts, v)) : RunMade F acts v := by
  unfold referredPlace? at refers
  split at refers
  · next amp _ hak =>
    cases refers
    have hak : ak = [.node "borrow_expr" [amp, p]] := hak
    have selector := selector amp
    subst ak
    cases fuel with
    | zero =>
      unfold atomActs at made
      cases made
    | succ fuel =>
      rw [atomActs] at made
      simp only [Tree.kids] at made
      cases borrows : runBorrow? p with
      | some run =>
        simp only [borrows] at made
        obtain ⟨⟨as, _⟩, got, eq⟩ := Option.map_eq_some_iff.1 made
        cases eq
        obtain ⟨_, _, _, under⟩ := (from_ (run_no_descriptor borrows _)).run borrows
        exact (places_made fuel).2 _ _ _ _ _ _ _ under got
      | none =>
        have entries : entriesBorrow? (scopeReads prm sp src f q).key p = none := by
          cases h : entriesBorrow? (scopeReads prm sp src f q).key p with
          | none => rfl
          | some _ =>
            exfalso
            obtain ⟨⟨m, t, k⟩, placed, h⟩ := Option.bind_eq_some_iff.1 h
            unfold placedLast? at placed
            split at placed
            · next l last =>
              split at placed
              · next o ks c hk =>
                cases placed
                dsimp only at h
                split at h
                · next key =>
                  cases desc : descriptorBorrow? (prm.storage src) p with
                  | some d =>
                    cases (selector d rfl borrows desc t last).1.symm.trans key
                  | none =>
                    have from_ := from_ desc
                    obtain ⟨y, kids, _⟩ := from_.kids
                    have mem : t ∈ p.kids := List.mem_of_getLast? last
                    rw [kids] at mem
                    rcases List.mem_cons.1 mem with rfl | mem
                    · cases hk
                    · obtain ⟨step, wild, no⟩ := from_.known t mem (by rw [hk]; rfl) (by unfold isReferentStep; rw [hk])
                      simp only [wildStep, hk] at wild
                      split at wild
                      · cases wild
                        exact no rfl
                      · cases wild
                · cases h
              · cases placed
            · cases placed
        simp only [borrows, entries] at made
        obtain ⟨⟨as, at_⟩, got, made⟩ := Option.bind_eq_some_iff.1 made
        obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.1 made
        cases desc : descriptorBorrow? (prm.storage src) p with
        | some d =>
          have measure : measured? prm src p = none := by
            cases h : measured? prm src p with
            | none => rfl
            | some _ =>
              obtain ⟨⟨m, s⟩, named, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨_, measure, _⟩ := Option.map_eq_some_iff.1 h
              unfold namedLast? at named
              split at named
              · next l last =>
                split at named
                · cases named
                  cases (selector d rfl borrows desc s last).2.symm.trans measure
                · cases named
              · cases named
          have descriptor : (scopeReads prm sp src f q).descriptorFor p = some d := by
            unfold ActReads.descriptorFor
            rw [show (scopeReads prm sp src f q).measure p = none from measure]
            exact desc
          simp only [descriptor] at made
          obtain ⟨⟨root, path⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨⟨base, i⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
          cases made
          unfold descriptorActs
          rw [List.append_cons]
          refine .storage fun _ _ _ _ bad => ?_
          cases h : d.selector <;> rw [h] at bad <;> cases bad
        | none =>
          have inside := inside.resolve_left (by rw [desc]; exact Bool.false_ne_true)
          have placed := (places_made fuel).1 _ _ _ _ _ _ (from_ desc) got
          obtain ⟨root, through, run⟩ := placed.within inside
          have descriptor : (scopeReads prm sp src f q).descriptorFor p = none := by
            unfold ActReads.descriptorFor
            split <;> first | rfl | exact desc
          simp only [descriptor] at made
          obtain ⟨form, formed, made⟩ := Option.bind_eq_some_iff.1 made
          cases made
          have direct : ∀ how, at_.formationRoot how = none := fun how => by
            unfold PlaceAt.formationRoot
            split <;> simp [root]
          unfold PlaceAt.forming at formed
          rw [direct, through] at formed
          cases formed
          exact .part run (no_offset placed.offset)
  · next base hak =>
    cases refers
    have hak : ak = [.node "place" [base]] := hak
    subst ak
    have desc : descriptorBorrow? (prm.storage src) (.node "place" [base, .node "psuffix" [wordLeaf "^"]]) = none := by
      simp [descriptorBorrow?, Tree.kids, wordLeaf]
    obtain ⟨⟨y, kids, scope⟩, _, _⟩ := from_ desc
    obtain ⟨eq, rest⟩ := List.cons.inj (show [base, .node "psuffix" [wordLeaf "^"]] = _ from kids)
    subst base
    have run : F.run b := by
      rcases inside.resolve_left (by rw [desc]; exact Bool.false_ne_true) with ⟨s, mem, yes⟩ | ⟨_, _, _, _, run, _⟩
      · rw [← rest] at mem
        rw [List.mem_singleton.1 mem] at yes
        cases yes
      · exact run
    let p := Tree.node "place" [.node "pbase" [.leaf y]]
    cases fuel with
    | zero =>
      unfold atomActs at made
      cases made
    | succ fuel =>
      change (do
        let (as, at_) ← placeActs (scopeReads prm sp src f q) name fuel p
        return (as ++ [← at_.reading name], name)) = some (acts, v) at made
      cases fuel with
      | zero =>
        unfold placeActs at made
        cases made
      | succ n =>
        have hk : p.kids = [.node "pbase" [.leaf y]] := rfl
        rw [placeActs, hk] at made
        simp only [show List.lookup y.text (scopeReads prm sp src f q).names = some b from scope, Option.bind_some] at made
        cases made
        exact .copy (as := []) run
  · cases refers

end Kernel.DescribeProof.KnownReferents
