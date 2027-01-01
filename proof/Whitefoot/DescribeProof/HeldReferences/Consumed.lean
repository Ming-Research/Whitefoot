module

public import Whitefoot.DescriptorShape
public import Whitefoot.RowWalks
public import Whitefoot.SourceRowsProof.Operands
public import Whitefoot.DescribeProof.Expressions.AtomForms
public import Whitefoot.DescribeProof.Forms.Evaluating

/-!
# The bindings an evaluation moves out, in the acts and in the row

The acts that evaluate an operand consume the root of each binding a `move`
takes. The row that evaluates the same operand consumes the binding's place
(`walks_take`), so a reference that is valid after the row was not ended by
one of these consumptions.

`Takes p Q row` says that the row consumes `p` on each way to a control that
satisfies `Q`. What precedes an operand passes it on (`Takes.operands`), so the
proof only finds the operand whose acts have the consumption. The fuel of the
row is any: a row without enough stops.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open _root_.Kernel.DescribeProof.Formed (Gives gives_none gives_some gives_any gives_bind gives_map gives_mapM)

variable {P : Type}

/-- The row consumes the place `p` before each control it can finish with that
satisfies `Q`. An in-place update takes its place with a mark, which ends no
reference to the place itself, so it does not count. -/
inductive Takes (p : Place) (Q : Control P → Prop) : Row P → Prop
  | outside (why : String) : Takes p Q (.outside why)
  | finish (c : Control P) : ¬ Q c → Takes p Q (.finish c)
  | here (k : Held → Row P) : Takes p Q (.consume p k false)
  | read (q : Place) (k : Held → Row P) : (∀ h, Takes p Q (k h)) → Takes p Q (.read q k)
  | consume (q : Place) {mark : Bool} (k : Held → Row P) : (∀ h, Takes p Q (k h)) → Takes p Q (.consume q k mark)
  | write (q : Place) (v : Held) (next : Row P) : Takes p Q next → Takes p Q (.write q v next)
  | claim (q : Place) (update : Held → Option Held) (k : Held → Row P) :
      (∀ h, Takes p Q (k h)) → Takes p Q (.claim q update k)

variable {p : Place} {Q : Control P → Prop}

theorem Takes.operands : OperandRelation (fun r (_ : Row P) => Takes p Q r) where
  outside := fun why => .outside why
  read := by
    intro q k l h
    exact .read q k h
  consume := by
    intro q k l mark h
    exact .consume q k h

/-- The records have the consumption of the place. -/
def Consumed (r : StrandReach) (p : Place) (events : List RowEvent) : Prop :=
  ∃ held, RowEvent.access { kind := .consume, place := p.redirectBy r.redirect } held ∈ events

/-- An execution that ends as `Q` says has the consumption in its records. -/
theorem Takes.taken {row : Row P} (h : Takes p Q row) {r : StrandReach} : ∀ {s : Store} {acc : List RowEvent}
    {s' : Store} {events : List RowEvent} {c : Control P}, execRow r row s acc = .ok s' events c → Q c →
      Consumed r p events := by
  induction h with
  | outside why =>
    intro s acc s' events c run _
    simp [execRow] at run
  | finish c no =>
    intro s acc s' events c' run is
    simp only [execRow, RowResult.ok.injEq] at run
    rw [← run.2.2] at is
    exact absurd is no
  | here k =>
    intro s acc s' events c run _
    simp only [execRow] at run
    split at run
    · obtain ⟨more, rfl⟩ := own_execRow_extends _ _ _ _ _ _ _ run
      exact ⟨_, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)⟩
    · cases run
  | read q k _ ih =>
    intro s acc s' events c run is
    simp only [execRow] at run
    split at run <;> first
      | exact ih _ run is
      | cases run
  | consume q k _ ih =>
    intro s acc s' events c run is
    simp only [execRow] at run
    split at run <;> first
      | exact ih _ run is
      | cases run
  | write q v next _ ih =>
    intro s acc s' events c run is
    simp only [execRow] at run
    split at run <;> first
      | exact ih run is
      | cases run
  | claim q u k _ ih =>
    intro s acc s' events c run is
    simp only [execRow] at run
    split at run <;> (try split at run) <;> (try split at run) <;> first
      | exact ih _ run is
      | cases run

/-- So does a walk that gives a value, for the records of the walk alone. -/
theorem Takes.walk {α : Type} {W : (α → Row P) → Row P} {c : Control P}
    (h : Takes p (fun _ => True) (W fun _ => .finish c)) {r : StrandReach} {s s' : Store} {own : List RowEvent} {x : α}
    (walk : Walks r s W (.gives s' own x)) : Consumed r p own := by
  have run := walk (fun _ => .finish c) []
  have ends : execRow r (.finish c : Row P) s' ([] ++ own) = .ok s' own c := by simp only [execRow, List.nil_append]
  exact h.taken (run.trans ends) trivial

/-- A row that never ends as `Q` says. -/
theorem Takes.of_finishes {row : Row P} (h : RowFinishes (fun c => ¬ Q c) row) : Takes p Q row := by
  induction h with
  | read q k _ ih => exact .read q k ih
  | consume q k _ ih => exact .consume q k ih
  | write q v next _ ih => exact .write q v next ih
  | claim q u k _ ih => exact .claim q u k ih
  | outside why => exact .outside why
  | finish c no => exact .finish c no

/-! ## Where a row evaluates -/

/-- What a row's evaluation is of, the place it is to consume and the controls
before which it must. -/
structure Taking (P : Type) where
  prm : RowParams
  src : Source
  act : ActId
  scope : List (String × String)
  place : Place
  ends : Control P → Prop

namespace Taking

variable (c : Taking P)

/-- The evaluation of the atom takes the place, whatever the row does after. -/
def Atom (a : Tree) : Prop := ∀ m (k : Held → Row P), Takes c.place c.ends (withAtom c.prm c.src c.act c.scope m a k)

/-- So does the walk along the steps, whatever steps follow them. -/
def Steps (ss : List Tree) : Prop :=
  ∀ m (tail : List Tree),
    (∀ q k, Takes c.place c.ends (withSteps c.prm c.src c.act c.scope m q (ss ++ tail) k)) ∧
    (∀ b k, Takes c.place c.ends (withElement c.prm c.src c.act c.scope m b (ss ++ tail) k)) ∧
    ∀ b s more k, ss ++ tail = s :: more → hasNode s.kids "range_tail" = true →
      Takes c.place c.ends (withRangeStep c.prm c.src c.act c.scope m b s more k)

end Taking

variable {c : Taking P} {prm : RowParams} {src : Source}

theorem pass_atom {m : Nat} {a : Tree} {k : Held → Row P} (h : ∀ x, Takes c.place c.ends (k x)) :
    Takes c.place c.ends (withAtom c.prm c.src c.act c.scope m a k) :=
  (Takes.operands.operands c.prm c.src c.act c.scope m).1 a k k h

theorem pass_place {m : Nat} {t : Tree} {k : KeyedPlace → Row P} (h : ∀ x, Takes c.place c.ends (k x)) :
    Takes c.place c.ends (withPlace c.prm c.src c.act c.scope m t k) :=
  (Takes.operands.operands c.prm c.src c.act c.scope m).2.1 t k k h

theorem pass_bytes {ps : List Place} {k : Prelude.MapKey → Row P}
    (h : ∀ key, Takes c.place c.ends (k key)) : Takes c.place c.ends (Row.readKeyBytes ps k) :=
  Takes.operands.keyBytes ps k k h

theorem pass_base {held : Bool} {q : KeyedPlace} {k : Held → Row P} (h : ∀ x, Takes c.place c.ends (k x)) :
    Takes c.place c.ends (withRunBase held q k) := Takes.operands.runBase held q k k h

theorem pass_run {sub : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (h : ∀ x, Takes c.place c.ends (k x)) : Takes c.place c.ends (withRun sub base lo hi k) :=
  Takes.operands.run sub base lo hi k k h

/-! ## Steps -/

/-- A field or payload step of two tokens. -/
def Named (s : Tree) : Prop := ∃ o f, s.kids = [.leaf o, .leaf f]

/-- A range step with its two endpoints. -/
def RangeStep (s lo hi : Tree) : Prop :=
  ∃ o rest d, s.kids = .leaf o :: lo :: rest ∧
    rest.find? (fun k => k.prod == "range_tail") = some (.node "range_tail" [d, hi])

theorem RangeStep.not_named {s lo hi : Tree} (h : RangeStep s lo hi) : ¬ Named s := by
  rintro ⟨o', f, two⟩
  obtain ⟨o, rest, d, kids, found⟩ := h
  cases kids.symm.trans two
  simp at found

theorem RangeStep.not_referent {s lo hi : Tree} (h : RangeStep s lo hi) : isReferentStep s ≠ true := by
  intro is
  obtain ⟨o, rest, d, kids, _⟩ := h
  unfold isReferentStep at is
  rw [kids] at is
  simp at is

/-- What a run's borrow is of the place it is written as. -/
theorem run_shape {t : Tree} {run : RunBorrow} (h : runBorrow? t = some run) :
    ∃ s, t.kids.getLast? = some s ∧ run.base = .node t.prod t.kids.dropLast ∧ run.holder = referentHolder? run.base ∧
      RangeStep s run.lo run.hi := by
  unfold runBorrow? at h
  obtain ⟨last, hl, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next o lo rest hk =>
    obtain ⟨tail, hf, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next d hi =>
      cases h
      exact ⟨last, hl, rfl, rfl, o, rest, d, hk, hf⟩
    · cases h
  · cases h

namespace Taking

theorem Steps.run {ss : List Tree} (h : c.Steps ss) (m : Nat) (q : KeyedPlace) (k : KeyedPlace → Row P) :
    Takes c.place c.ends (withSteps c.prm c.src c.act c.scope m q ss k) := by
  have := (h m []).1 q k
  rwa [List.append_nil] at this

/-- Any steps can follow. -/
theorem Steps.extend {ss : List Tree} (h : c.Steps ss) (more : List Tree) : c.Steps (ss ++ more) := by
  intro m tail
  rw [List.append_assoc]
  exact h m (more ++ tail)

theorem passes_range {s : Tree} {ys : List Tree}
    (element : ∀ m b k, Takes c.place c.ends (withElement c.prm c.src c.act c.scope m b ys k)) (m : Nat) (b : Held)
    (k : KeyedPlace → Row P) : Takes c.place c.ends (withRangeStep c.prm c.src c.act c.scope m b s ys k) := by
  cases m with
  | zero =>
    simp only [withRangeStep]
    exact .outside _
  | succ m =>
    simp only [withRangeStep]
    split
    · exact pass_atom fun _ => pass_atom fun _ => pass_run fun _ => element _ _ _
    · exact .outside _

/-- A step before those that take the place passes it on. -/
theorem Steps.later {s : Tree} {ss : List Tree} (h : c.Steps ss) : c.Steps (s :: ss) := by
  intro m tail
  have steps := fun m => (h m tail).1
  have element := fun m => (h m tail).2.1
  have range := fun m => (h m tail).2.2
  rw [List.cons_append]
  generalize ss ++ tail = ys at steps element range ⊢
  have again := passes_range (s := s) element
  refine ⟨fun q k => ?_, fun b k => ?_, fun b s0 more k eq _ => ?_⟩
  · cases m with
    | zero =>
      simp only [withSteps]
      exact .outside _
    | succ m =>
      cases ys with
      | nil =>
        simp only [withSteps, withSlot]
        repeat' first
          | with_reducible exact .outside _
          | with_reducible exact steps _ _ _
          | with_reducible exact again _ _ _
          | (with_reducible apply Takes.read; intro)
          | (with_reducible apply pass_atom; intro)
          | (with_reducible apply pass_bytes; intro)
          | (rename_i eq _; cases eq; done)
          | split
      | cons s' more =>
        simp only [withSteps, withSlot]
        repeat' first
          | with_reducible exact .outside _
          | with_reducible exact steps _ _ _
          | with_reducible exact element _ _ _
          | with_reducible exact again _ _ _
          | with_reducible exact range _ _ _ _ _ (by assumption) (by assumption)
          | (rename_i eq _; cases eq; with_reducible exact element _ _ _)
          | (with_reducible apply Takes.read; intro)
          | (with_reducible apply pass_atom; intro)
          | (with_reducible apply pass_bytes; intro)
          | split
  · cases m with
    | zero =>
      simp only [withElement]
      exact .outside _
    | succ m =>
      simp only [withElement]
      repeat' first
        | with_reducible exact .outside _
        | with_reducible exact steps _ _ _
        | (with_reducible apply pass_atom; intro)
        | split
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact again _ _ _

theorem Steps.below {ss : List Tree} (h : c.Steps ss) : ∀ above : List Tree, c.Steps (above ++ ss)
  | [] => h
  | _ :: above => (h.below above).later

/-- A subscript whose offset takes the place. -/
theorem Atom.head {s a : Tree} {o : Tok} {more ss : List Tree} (h : c.Atom a) (kids : s.kids = .leaf o :: a :: more)
    (atom : a.prod = "atom") (single : hasNode more "range_tail" = false)
    (unkeyed : c.prm.key c.src s = none) : c.Steps (s :: ss) := by
  cases a with
  | leaf t => simp [Tree.prod] at atom
  | node pr ak =>
    have atom : pr = "atom" := atom
    subst atom
    have whole : hasNode s.kids "range_tail" = false := by
      rw [kids]
      simpa [hasNode, Tree.prod] using single
    intro m tail
    rw [List.cons_append]
    refine ⟨fun q k => ?_, fun b k => ?_, fun b s0 more0 k eq has => ?_⟩
    · cases m with
      | zero =>
        simp only [withSteps]
        exact .outside _
      | succ m =>
        simp only [withSteps]
        split
        · exfalso; grind
        · exfalso; grind
        · exfalso; grind
        · rename_i eq
          cases kids.symm.trans eq
          simp only [single, Bool.false_eq_true, ite_false, unkeyed]
          exact h _ _
        · exfalso; grind
    · cases m with
      | zero =>
        simp only [withElement]
        exact .outside _
      | succ m =>
        simp only [withElement]
        split
        · rename_i eq
          cases kids.symm.trans eq
          simp only [Tree.prod, bne_self_eq_false, single, Bool.false_eq_true, ite_false]
          exact h _ _
        · exfalso; grind
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      rw [whole] at has
      cases has

/-- A range step one of whose endpoints takes the place. -/
theorem range_head {s lo hi : Tree} {ss : List Tree} (is : RangeStep s lo hi) (h : c.Atom lo ∨ c.Atom hi) :
    c.Steps (s :: ss) := by
  obtain ⟨o, rest, d, kids, found⟩ := is
  have has : hasNode rest "range_tail" = true :=
    List.any_eq_true.2 ⟨_, List.mem_of_find?_eq_some found, by simp [Tree.prod]⟩
  have ends : rangeEnds? s = some (lo, hi) := by
    unfold rangeEnds?
    rw [kids]
    simp only [found]
  have step : ∀ m b ys k, Takes c.place c.ends (withRangeStep c.prm c.src c.act c.scope m b s ys k) := by
    intro m b ys k
    cases m with
    | zero =>
      simp only [withRangeStep]
      exact .outside _
    | succ m =>
      simp only [withRangeStep, ends]
      rcases h with h | h
      · exact h _ _
      · exact pass_atom fun _ => h _ _
  intro m tail
  rw [List.cons_append]
  refine ⟨fun q k => ?_, fun b k => ?_, fun b s0 more k eq _ => ?_⟩
  · cases m with
    | zero =>
      simp only [withSteps]
      exact .outside _
    | succ m =>
      simp only [withSteps]
      split
      · rename_i eq
        cases kids.symm.trans eq
        simp at found
      · rename_i eq
        cases kids.symm.trans eq
        simp [Tree.prod] at found
      · exfalso; grind
      · rename_i eq
        cases kids.symm.trans eq
        rw [ite_eq_left has]
        exact step _ _ _ _
      · exact .outside _
  · cases m with
    | zero =>
      simp only [withElement]
      exact .outside _
    | succ m =>
      simp only [withElement]
      split
      · rename_i eq
        cases kids.symm.trans eq
        repeat' first
          | exact .outside _
          | split
      · exact .outside _
  · obtain ⟨rfl, _⟩ := List.cons.inj eq
    exact step _ _ _ _

/-! ## Places, runs and measures -/

/-- No referent step ends the steps, or comes before one named step alone. A
reference reached by a place whose acts consume something is of these. -/
def Late (steps : List Tree) : Prop :=
  ∀ hs s tail, steps = hs ++ s :: tail → isReferentStep s = true → (∀ t ∈ tail, Named t) → False

/- Keep the actual consuming step. A selector can take off one or two
steps before evaluating the base, so stopping at a suffix is insufficient. -/
variable (c) in
def HitStep (s : Tree) : Prop :=
  (∃ o a more, s.kids = .leaf o :: a :: more ∧ a.prod = "atom" ∧ hasNode more "range_tail" = false ∧
    c.prm.key c.src s = none ∧ c.Atom a) ∨
  ∃ lo hi, RangeStep s lo hi ∧ (c.Atom lo ∨ c.Atom hi)

variable (c) in
def Hit (ss : List Tree) : Prop := ∃ s ∈ ss, c.HitStep s

theorem Hit.steps {ss} (h : c.Hit ss) : c.Steps ss := by
  obtain ⟨s,mem,hit⟩ := h
  obtain ⟨above,tail,rfl⟩ := List.append_of_mem mem
  apply Steps.below
  rcases hit with ⟨_,_,_,kids,atom,single,key,takes⟩ | ⟨_,_,range,takes⟩
  · exact takes.head kids atom single key
  · exact range_head range takes

theorem Hit.later {ss s} (h : c.Hit ss) : c.Hit (s :: ss) := by
  obtain ⟨u,mem,how⟩ := h
  exact ⟨u,List.mem_cons_of_mem _ mem,how⟩

theorem Hit.extend {ss} (h : c.Hit ss) (tail : List Tree) : c.Hit (ss ++ tail) := by
  obtain ⟨u,mem,how⟩ := h
  exact ⟨u,List.mem_append_left _ mem,how⟩

theorem Hit.below {ss} (h : c.Hit ss) (above : List Tree) : c.Hit (above ++ ss) := by
  obtain ⟨u,mem,how⟩ := h
  exact ⟨u,List.mem_append_right _ mem,how⟩

variable (c) in
def HitPlace (t : Tree) : Prop :=
  ∃ x steps, t.kids = .node "pbase" [.leaf x] :: steps ∧ c.Hit steps

theorem HitPlace.last {t s} (h : c.HitPlace t) (last : t.kids.getLast? = some s) :
    c.HitPlace (.node t.prod t.kids.dropLast) ∨ c.HitStep s := by
  obtain ⟨x,steps,kids,hit⟩ := h
  rcases List.eq_nil_or_concat steps with rfl | ⟨before,u,rfl⟩
  · obtain ⟨_,mem,_⟩ := hit
    cases mem
  rw [List.concat_eq_append] at kids hit
  rw [kids, ← List.cons_append,List.getLast?_concat] at last
  cases last
  obtain ⟨v,mem,how⟩ := hit
  rcases List.mem_append.1 mem with pre | end_
  · exact .inl ⟨x,before,by rw [kids,← List.cons_append,List.dropLast_concat]; rfl,v,pre,how⟩
  · exact .inr (List.mem_singleton.1 end_ ▸ how)

theorem HitPlace.field {t s} (h : c.HitPlace t) (last : t.kids.getLast? = some s) {o f}
    (pair : s.kids = [.leaf o,.leaf f]) : c.HitPlace (.node t.prod t.kids.dropLast) := by
  refine (h.last last).resolve_right ?_
  rintro (⟨_,_,_,kids,atom,_⟩ | ⟨_,_,range,_⟩)
  · rw [pair] at kids
    cases kids
    exact absurd (show "" = "atom" from atom) (by decide)
  · exact range.not_named ⟨_,_,pair⟩

variable (c) in
/-- The walk to the place takes `c.place`. -/
def Way (t : Tree) : Prop :=
  ∃ x steps, t.kids = .node "pbase" [.leaf x] :: steps ∧ c.Hit steps ∧ Late steps

variable (c) in
/-- The evaluation of the run takes `c.place`. -/
def Run (run : RunBorrow) : Prop := c.Way run.base ∨ c.Atom run.lo ∨ c.Atom run.hi

variable (c) in
/-- The read of the measure, of the base `b`, takes `c.place`. -/
def Measure (b : Tree) (how : MeasureRead) : Prop :=
  (∃ run, runBorrow? b = some run ∧ c.Run run ∧ (how = .elements ∨ how = .entries)) ∨
    (c.Way (how.owner b) ∧ (how = .elements ∨ how = .entries → runBorrow? b = none ∧
      ∀ d, descriptorBorrow? (c.prm.storage c.src) b = some d → entriesBorrow? (c.prm.key c.src) b = none)) ∨
    c.Atom (borrowAtom b) ∧ runBorrow? b = none ∧ referentHolder? b = none ∧ (how = .elements ∨ how = .entries)

theorem HitPlace.takes {t : Tree} (h : c.HitPlace t) (m : Nat) (k : KeyedPlace → Row P) :
    Takes c.place c.ends (withPlace c.prm c.src c.act c.scope m t k) := by
  obtain ⟨x, steps, kids, takes⟩ := h
  cases m with
  | zero =>
    simp only [withPlace]
    exact .outside _
  | succ m =>
    simp only [withPlace]
    split
    · rename_i eq
      cases kids.symm.trans eq
      split
      · exact takes.steps.run _ _ _
      · exact .outside _
    · exact .outside _

theorem Way.hit {t} (h : c.Way t) : c.HitPlace t := by
  obtain ⟨x,ss,kids,hit,_⟩ := h
  exact ⟨x,ss,kids,hit⟩

theorem Way.takes {t : Tree} (h : c.Way t) (m : Nat) (k : KeyedPlace → Row P) :
    Takes c.place c.ends (withPlace c.prm c.src c.act c.scope m t k) := h.hit.takes m k

theorem last_referent {l : List Tree} (h : l.getLast?.any isReferentStep = true) :
    ∃ hs s, l = hs ++ [s] ∧ isReferentStep s = true := by
  cases last : l.getLast? with
  | none =>
    rw [last] at h
    simp at h
  | some s =>
    rw [last] at h
    obtain ⟨hs, eq⟩ := List.getLast?_eq_some_iff.1 last
    exact ⟨hs, s, eq, by simpa using h⟩

theorem holder_last {b holder : Tree} (h : referentHolder? b = some holder) :
    (b.kids.drop 1).getLast?.any isReferentStep = true := by
  unfold referentHolder? at h
  split at h
  · assumption
  · cases h

theorem Way.no_holder {b holder : Tree} (h : c.Way b) (held : referentHolder? b = some holder) : False := by
  obtain ⟨x, steps, kids, _, late⟩ := h
  have is := holder_last held
  rw [kids] at is
  obtain ⟨hs, s, eq, is⟩ := last_referent (l := steps) is
  exact late hs s [] eq is fun _ mem => by cases mem

/-- The measured base of a place whose walk takes something holds no reference
the measure is read through. -/
theorem Way.no_measured {t b holder : Tree} {how : MeasureRead} (h : c.Way t)
    (found : measured? c.prm c.src t = some (b, how)) (held : referentHolder? b = some holder) : False := by
  obtain ⟨x, steps, kids, _, late⟩ := h
  unfold measured? at found
  obtain ⟨⟨b', s'⟩, named, eq⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 eq
  cases eq
  unfold namedLast? at named
  split at named
  · next s last =>
    split at named
    · next o f two =>
      cases named
      have is := holder_last held
      have is : (t.kids.dropLast.drop 1).getLast?.any isReferentStep = true := is
      obtain ⟨init, shape⟩ := List.getLast?_eq_some_iff.1 last
      rw [shape, List.dropLast_concat] at is
      have eq := kids.symm.trans shape
      cases init with
      | nil => simp at is
      | cons i hs =>
        obtain ⟨_, eq⟩ := List.cons.inj eq
        obtain ⟨hs', r, eq', isRef⟩ := last_referent (l := hs) is
        subst eq'
        refine late hs' r [_] (eq.trans (List.append_assoc hs' [r] [_])) isRef fun u mem => ?_
        cases List.mem_singleton.1 mem
        exact ⟨o, f, two⟩
    · cases named
  · cases named

theorem run_no_holder {b holder : Tree} {run : RunBorrow} (formed : runBorrow? b = some run)
    (held : referentHolder? b = some holder) : False := by
  obtain ⟨s, last, _, _, range⟩ := run_shape formed
  obtain ⟨hs, r, eq, is⟩ := last_referent (holder_last held)
  cases kids : b.kids with
  | nil =>
    rw [kids] at eq
    simp at eq
  | cons i l =>
    rw [kids] at eq last
    have eq : l = hs ++ [r] := eq
    rw [eq, ← List.cons_append, List.getLast?_concat] at last
    cases last
    exact range.not_referent is

theorem Run.takes {run : RunBorrow} (h : c.Run run) (holder : run.holder = referentHolder? run.base) (m : Nat)
    (k : Held → Row P) : Takes c.place c.ends (withRunOf c.prm c.src c.act c.scope m run k) := by
  cases m with
  | zero =>
    simp only [withRunOf]
    exact .outside _
  | succ m =>
    simp only [withRunOf]
    rcases h with base | lo | hi
    · cases held : run.holder with
      | none => exact base.takes _ _
      | some x => exact (base.no_holder (holder.symm.trans held)).elim
    · exact pass_place fun _ => pass_base fun _ => lo _ _
    · exact pass_place fun _ => pass_base fun _ => pass_atom fun _ => hi _ _

/-! ## Atoms -/

variable {n t : Tree}

theorem atom_zero {k : Held → Row P} : Takes c.place c.ends (withAtom c.prm c.src c.act c.scope 0 n k) := by
  simp only [withAtom]
  exact .outside _

/-- A borrow of a run. -/
theorem borrowed_run {w : Tree} {run : RunBorrow} (kids : n.kids = [.node "borrow_expr" [w, t]])
    (formed : runBorrow? t = some run) (h : c.Run run) : c.Atom n := by
  intro m k
  cases m with
  | zero => exact atom_zero
  | succ m =>
    simp only [withAtom, kids, formed]
    obtain ⟨_, _, _, holder, _⟩ := run_shape formed
    exact h.takes holder _ _

/-- A borrow of a place. -/
theorem borrowed_place {w : Tree} (kids : n.kids = [.node "borrow_expr" [w, t]]) (formed : runBorrow? t = none)
    (ordinary : entriesBorrow? (c.prm.key c.src) t = none) (h : c.Way t) : c.Atom n := by
  intro m k
  cases m with
  | zero => exact atom_zero
  | succ m =>
    simp only [withAtom, kids, formed, ordinary]
    split
    · next b found =>
      split
      · next holder held => exact (h.no_measured found held).elim
      · exact .outside _
    · split
      · rename_i d desc
        obtain ⟨s,last,shape⟩ := descriptor_shape desc
        rcases shape with ⟨_,_,pair,_,b⟩ | ⟨_,a,_,step,e,b⟩
        · rw [b]; exact (h.hit.field last pair).takes _ _
        · rcases h.hit.last last with prior | hit
          · rcases b with b | ⟨u,_,_,prev,pair,b⟩
            · rw [b]; exact prior.takes _ _
            · rw [b]; exact (prior.field (s := u) prev pair).takes _ _
          · rcases hit with ⟨_,_,_,kids',_,_,_,takes⟩ | ⟨_,_,⟨_,_,_,kids',found⟩,_⟩
            · rw [step] at kids'
              cases kids'
              rw [e]
              exact pass_place fun _ => takes _ _
            · rw [step] at kids'
              cases kids'
              cases found
      · exact h.takes _ _

/-- An entry selection evaluates the map before the set. -/
theorem borrowed_selection {w : Tree} (kids : n.kids = [.node "borrow_expr" [w, t]]) (formed : runBorrow? t = none)
    {map set : Tree} (chosen : entriesBorrow? (c.prm.key c.src) t = some (map, set))
    (h : c.Way map ∨ c.Way set) : c.Atom n := by
  intro m k
  cases m with
  | zero => exact atom_zero
  | succ m =>
    simp only [withAtom, kids, formed, chosen]
    rcases h with first | second
    · exact first.takes _ _
    · exact pass_place fun _ => second.takes _ _

/-- A `move` of a place the walk to which takes `c.place`. -/
theorem moved_place {o : Tok} (kids : n.kids = [.leaf o, t]) (h : c.Way t) : c.Atom n := by
  intro m k
  cases m with
  | zero => exact atom_zero
  | succ m =>
    rw [withAtom_move kids]
    exact h.takes _ _

/-- A `move` of the binding at `c.place`. -/
theorem moved_binding {o x : Tok} {r : String} (kids : n.kids = [.leaf o, t])
    (named : t.kids = [.node "pbase" [.leaf x]]) (scope : List.lookup x.text c.scope = some r)
    (at_ : c.place = Place.binding c.act r) : c.Atom n := by
  intro m k
  cases m with
  | zero => exact atom_zero
  | succ m =>
    rw [withAtom_move kids]
    cases m with
    | zero =>
      simp only [withPlace]
      exact .outside _
    | succ m =>
      simp only [withPlace, named, scope]
      cases m with
      | zero =>
        simp only [withSteps]
        exact .outside _
      | succ m =>
        simp only [withSteps]
        rw [← at_]
        exact .here _

/-- A bare place, or a measure of one. -/
theorem bare (kids : n.kids = [t]) (leaf : ∀ x, t ≠ .leaf x) (borrow : ∀ w u, t ≠ .node "borrow_expr" [w, u])
    (plain : measured? c.prm c.src t = none → c.Way t)
    (measure : ∀ b how, measured? c.prm c.src t = some (b, how) → c.Measure b how) : c.Atom n := by
  intro m k
  cases m with
  | zero => exact atom_zero
  | succ m =>
    rw [withAtom, kids]
    split
    · exfalso; grind
    · exfalso; grind
    · exfalso; grind
    · rename_i q same
      simp only [List.cons.injEq, and_true] at same
      subst same
      have way : ∀ {b how}, measured? c.prm c.src t = some (b, how) → ¬ (how = .elements ∨ how = .entries) →
          c.Way (how.owner b) := fun found other =>
        (measure _ _ found).elim (fun ⟨_, _, _, is⟩ => absurd is other) fun h =>
          h.elim (fun h => h.1) fun ⟨_, _, _, is⟩ => absurd is other
      split
      · next b x found => exact (way found (by simp)).takes _ _
      · next b x found => exact (way found (by simp)).takes _ _
      · next b x size found =>
        have h := way found (by simp)
        split
        · next owner held =>
          simp only [MeasureRead.owner, held, Option.getD_some] at h
          exact h.takes _ _
        · exact .outside _
      · next b found =>
        have h := measure _ _ found
        split
        · next run formed =>
          rcases h with ⟨run', formed', takes, _⟩ | ⟨_, none_⟩ | ⟨_, none_, _⟩
          · cases formed.symm.trans formed'
            obtain ⟨_, _, _, holder, _⟩ := run_shape formed
            exact takes.takes holder _ _
          · cases formed.symm.trans (none_ (.inl rfl)).1
          · cases formed.symm.trans none_
        · next formed =>
          rcases h with ⟨_, formed', _⟩ | ⟨h, other⟩ | ⟨h, _, none_, _⟩
          · cases formed.symm.trans formed'
          · split
            · next holder held => exact (h.no_holder held).elim
            · split
              · next d selects =>
                exact borrowed_place (n := borrowAtom b) rfl formed ((other (.inl rfl)).2 d selects) h _ _
              · exact .outside _
          · split
            · next holder held => cases none_.symm.trans held
            · split
              · exact h _ _
              · exact .outside _
      · next b found =>
        have h := measure _ _ found
        split
        · next holder held =>
          rcases h with ⟨_, formed, _⟩ | ⟨h, _⟩ | ⟨_, _, none_, _⟩
          · exact (run_no_holder formed held).elim
          · exact (h.no_holder held).elim
          · cases none_.symm.trans held
        · exact .outside _
      · next found => exact (plain found).takes _ _
    · exfalso; grind

end Taking

/-! ## The acts of a walk -/

variable {σ : StateSetting}

/-- The acts consume the root whole. -/
def Consumes (r : String) (acts : List (Act σ)) : Prop := ∃ ver, Act.write r [] .consumed ver ∈ acts

variable {r : String} {xs ys : List (Act σ)}

theorem consumes_split (h : Consumes r (xs ++ ys)) : Consumes r xs ∨ Consumes r ys := by
  obtain ⟨ver, mem⟩ := h
  exact (List.mem_append.1 mem).imp (⟨ver, ·⟩) (⟨ver, ·⟩)

theorem consumes_first (h : Consumes r (xs ++ ys)) (still : ¬ Consumes r ys) : Consumes r xs :=
  (consumes_split h).resolve_right still

theorem still_nil : ¬ Consumes r ([] : List (Act σ)) := fun ⟨_, mem⟩ => by cases mem

theorem still_cons {a : Act σ} (one : ∀ ver, Act.write r [] .consumed ver ≠ a) (still : ¬ Consumes r xs) :
    ¬ Consumes r (a :: xs) := fun ⟨ver, mem⟩ => (List.mem_cons.1 mem).elim (one ver) fun mem => still ⟨ver, mem⟩

theorem still_one {a : Act σ} (one : ∀ ver, Act.write r [] .consumed ver ≠ a) : ¬ Consumes r [a] :=
  still_cons one still_nil

theorem forming_still (q : PlaceAt) (name : String) (ty : σ.Ty) :
    Gives (q.forming (σ := σ) name ty) fun a => ¬ Consumes r [a] := by
  unfold PlaceAt.forming
  split
  · exact gives_some (still_one fun _ e => by cases e)
  · exact gives_map (gives_any _) fun _ _ => still_one fun _ e => by cases e

theorem reading_still (q : PlaceAt) (name : String) : Gives (q.reading (σ := σ) name) fun a => ¬ Consumes r [a] := by
  unfold PlaceAt.reading
  split
  · exact gives_some (still_one fun _ e => by cases e)
  · exact gives_map (gives_any _) fun _ _ => still_one fun _ e => by cases e

variable {rd : ActReads σ} {name : String}

/-- A referent step below another step has no acts. -/
theorem steps_referent {s : Tree} (is : isReferentStep s = true) : ∀ (ss : List Tree) (n j : Nat)
    (v : List (Act σ) × SPath), s ∈ ss → stepsActs rd name n j ss ≠ some v
  | [], _, _, _, mem, _ => by cases mem
  | t :: rest, n, j, v, mem, h => by
    cases n with
    | zero =>
      unfold stepsActs at h
      cases h
    | succ n =>
      rcases List.mem_cons.1 mem with rfl | later
      · unfold isReferentStep at is
        split at is
        · next x kids =>
          unfold stepsActs at h
          rw [kids] at h
          simp at h
        · cases is
      · unfold stepsActs at h
        repeat' split at h
        all_goals first
          | (cases h; done)
          | exact steps_referent is rest _ _ _ later (by assumption)
          | (obtain ⟨_, found, _⟩ := Option.map_eq_some_iff.1 h
             exact steps_referent is rest _ _ _ later found)

/-- Named steps read nothing. -/
theorem steps_named : ∀ (ss : List Tree) (n j : Nat) (as : List (Act σ)) (path : SPath), (∀ s ∈ ss, Named s) →
    stepsActs rd name n j ss = some (as, path) → as = []
  | [], n, _, _, _, _, h => by
    cases n with
    | zero =>
      unfold stepsActs at h
      cases h
    | succ n =>
      unfold stepsActs at h
      cases h
      rfl
  | t :: rest, n, j, as, path, all, h => by
    obtain ⟨o, f, kids⟩ := all t List.mem_cons_self
    cases n with
    | zero =>
      unfold stepsActs at h
      cases h
    | succ n =>
      have no : (o.text == "[" && (Tree.leaf f).prod == "atom" && !hasNode [] "range_tail") = false := by
        simp [Tree.prod]
      unfold stepsActs at h
      rw [kids] at h
      simp only [no, Bool.false_eq_true, ite_false] at h
      split at h
      · cases h
      · cases h
      · obtain ⟨⟨as', _⟩, found, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        exact steps_named rest _ _ _ _ (fun s mem => all s (List.mem_cons_of_mem _ mem)) found

/-- A place whose acts name a root and no path below it is that root's name. -/
theorem whole_place {n : Nat} {t : Tree} {as : List (Act σ)} {q : PlaceAt}
    (found : placeActs rd name n t = some (as, q)) (rooted : q.root = some r) (direct : q.through = none)
    (whole : q.path = []) :
    ∃ x, t.kids = [.node "pbase" [.leaf x]] ∧ List.lookup x.text rd.names = some r := by
  cases n with
  | zero =>
    unfold placeActs at found
    cases found
  | succ n =>
    unfold placeActs at found
    split at found
    · next x steps kids =>
      obtain ⟨r', scope, found⟩ := Option.bind_eq_some_iff.1 found
      dsimp only at found
      split at found
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        cases found
        cases rooted
      · cases steps with
        | nil =>
          cases found
          cases rooted
          exact ⟨x, kids, scope⟩
        | cons s rest =>
          dsimp only at found
          split at found
          · obtain ⟨_, _, found⟩ := Option.map_eq_some_iff.1 found
            cases found
            cases direct
          · obtain ⟨⟨_, path⟩, steps, found⟩ := Option.map_eq_some_iff.1 found
            cases found
            exact absurd whole (steps_path steps)
    · cases found

theorem cut_steps (f : Tree → Bool) (l : List Tree) : l = l.takeWhile f ++ l.drop (l.takeWhile f).length := by
  obtain ⟨t, eq⟩ := List.takeWhile_prefix (l := l) f
  generalize l.takeWhile f = above at eq ⊢
  subst eq
  rw [List.drop_left]

namespace Taking

/-- A place that has a range step takes `c.place` where its run does, or a step
after the run. -/
theorem ranged {t s : Tree} {x : Tok} {steps rest : List Tree} {run : RunBorrow} {f : Tree → Bool}
    (kids : t.kids = .node "pbase" [.leaf x] :: steps) (dropped : steps.drop (steps.takeWhile f).length = s :: rest)
    (formed : runBorrow? (.node t.prod (t.kids.take ((steps.takeWhile f).length + 1) ++ [s])) = some run)
    (takes : c.Run run ∨ c.Hit rest) (quiet : ∀ u ∈ rest, isReferentStep u ≠ true) : c.Way t := by
  obtain ⟨s', last, base, _, range⟩ := run_shape formed
  have last : (t.kids.take ((steps.takeWhile f).length + 1) ++ [s]).getLast? = some s' := last
  rw [List.getLast?_concat] at last
  cases last
  have above : steps.take (steps.takeWhile f).length = steps.takeWhile f :=
    (List.prefix_iff_eq_take.1 (List.takeWhile_prefix f)).symm
  have base : run.base.kids = .node "pbase" [.leaf x] :: steps.takeWhile f := by
    rw [base]
    show (t.kids.take ((steps.takeWhile f).length + 1) ++ [s]).dropLast = _
    rw [List.dropLast_concat, kids, List.take_succ_cons, above]
  have whole := cut_steps f steps
  rw [dropped] at whole
  refine ⟨x, steps, kids, ?_, ?_⟩
  · rw [whole]
    rcases takes with (⟨x', steps', kids', takes, _⟩ | ends) | takes
    · obtain ⟨_, rfl⟩ := List.cons.inj (base.symm.trans kids')
      exact takes.extend _
    · exact Hit.below ⟨_,List.mem_cons_self,.inr ⟨_,_,range,ends⟩⟩ _
    · exact (takes.later).below _
  · intro hs u tail eq is named
    rcases List.append_eq_append_iff.1 (whole.symm.trans eq) with ⟨as, _, split⟩ | ⟨bs, _, split⟩
    · cases as with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj split
        exact range.not_referent is
      | cons a as =>
        obtain ⟨_, rfl⟩ := List.cons.inj split
        exact quiet u (List.mem_append_right _ List.mem_cons_self) is
    · cases bs with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj split
        exact range.not_referent is
      | cons b bs =>
        obtain ⟨_, rfl⟩ := List.cons.inj split
        exact range.not_named (named s (List.mem_append_right _ List.mem_cons_self))

end Taking

/-- The walks within `fuel` take `c.place` in the row where their acts consume
the root `r`. -/
structure WalksTake (c : Taking P) (rd : ActReads σ) (r : String) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => Consumes r x.1 → c.Atom a
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => Consumes r x.1 → c.Run run
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) fun x => Consumes r x → c.Measure b how
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => Consumes r x.1 → c.Way p
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => Consumes r x.1 → c.Hit ss

theorem walks_take (names : rd.names = c.scope) (measures : rd.measure = measured? c.prm c.src)
    (keys : rd.key = c.prm.key c.src) (stores : rd.storage = c.prm.storage c.src)
    (at_ : ∀ x, List.lookup x c.scope = some r → c.place = Place.binding c.act r) : ∀ fuel, WalksTake c rd r fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := walks_take names measures keys stores at_ fuel
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ cons => (still_one (fun _ e => by cases e) cons).elim
        · exact gives_none
      · next t kids =>
        split
        · next run formed =>
          exact gives_map (ih.run _ _ _) fun ⟨_, _⟩ h cons => Taking.borrowed_run kids formed (h cons)
        · next formed =>
          split
          · next map set chosen =>
            refine gives_bind (ih.place _ _) fun ⟨_, p⟩ first => ?_
            refine gives_bind (ih.place _ _) fun ⟨_, q⟩ second => ?_
            dsimp only
            unfold selectingActs
            rw [keys] at chosen
            intro result resultEq cons
            obtain ⟨all, made, eq⟩ := Option.bind_eq_some_iff.1 resultEq
            cases eq
            obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
            obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.1 made
            obtain ⟨_, hm, made⟩ := Option.bind_eq_some_iff.1 made
            obtain ⟨ty', _, made⟩ := Option.bind_eq_some_iff.1 made
            obtain ⟨_, hk, made⟩ := Option.bind_eq_some_iff.1 made
            obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
            cases made
            refine Taking.borrowed_selection kids formed chosen ?_
            rcases consumes_split cons with earlier | ⟨_, mem⟩
            · rcases consumes_split earlier with h | h
              · exact .inl (first (consumes_first h (forming_still p _ ty _ hm)))
              · exact .inr (second (consumes_first h (forming_still q _ ty' _ hk)))
            · rcases List.mem_cons.1 mem with impossible | last
              · cases impossible
              · cases List.mem_singleton.1 last
          · next ordinary =>
            rw [keys] at ordinary
            refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (gives_any _) fun _ _ => ?_
            dsimp only
            split
            · refine gives_bind (gives_any _) fun ⟨_,_⟩ _ => ?_
              refine gives_bind (gives_any _) fun ⟨_,_⟩ _ => ?_
              exact gives_some fun cons => Taking.borrowed_place kids formed ordinary
                (h (consumes_first cons (still_cons (fun _ e => by cases e) (still_one fun _ e => by cases e))))
            ·
              unfold PlaceAt.forming
              split
              · exact gives_bind (Q := fun a => ¬ Consumes r [a]) (gives_some (still_one fun _ e => by cases e))
                  fun _ still => gives_some fun cons => Taking.borrowed_place kids formed ordinary (h (consumes_first cons still))
              · exact gives_bind (Q := fun a => ¬ Consumes r [a])
                  (gives_map (gives_any _) fun _ _ => still_one fun _ e => by cases e)
                  fun _ still => gives_some fun cons => Taking.borrowed_place kids formed ordinary (h (consumes_first cons still))
      · exact gives_none
      · next p kids =>
        refine gives_bind (Q := fun x => (Consumes r x.1 → c.Way p) ∧ placeActs rd name fuel p = some x)
          (fun x e => ⟨ih.place _ _ x e, e⟩) fun ⟨_, _⟩ ⟨h, found⟩ => ?_
        dsimp only
        split
        · next root rooted direct =>
          split
          · next whole =>
            refine gives_some fun cons => ?_
            rcases consumes_split cons with first | ⟨ver, mem⟩
            · exact Taking.moved_place kids (h first)
            · rcases List.mem_cons.1 mem with no | mem
              · cases no
              · cases List.mem_singleton.1 mem
                obtain ⟨x, named, scope⟩ := whole_place found rooted direct (List.isEmpty_iff.1 whole)
                exact Taking.moved_binding kids named (names ▸ scope) (at_ _ (names ▸ scope))
          · exact gives_none
        · exact gives_none
      · rename_i leaf borrow _ kids
        split
        · next b how found =>
          rw [measures] at found
          refine gives_map (ih.measure _ _ _ _) fun _ h cons => Taking.bare kids leaf borrow (fun none_ => ?_)
            fun b' how' found' => ?_
          · cases none_.symm.trans found
          · cases found.symm.trans found'
            exact h cons
        · next found =>
          rw [measures] at found
          refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (reading_still (r := r) _ name) fun _ still => gives_some fun cons => ?_
          exact Taking.bare kids leaf borrow (fun _ => h (consumes_first cons still)) fun _ _ found' => by
            cases found.symm.trans found'
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place _ _) fun ⟨as, _⟩ ha => ?_
      refine gives_bind (ih.atom _ _) fun ⟨ls, _⟩ hl => ?_
      refine gives_bind (ih.atom _ _) fun ⟨us, _⟩ hu => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      have all : ∀ form : List (Act σ), ¬ Consumes r form → Consumes r (as ++ ls ++ us ++ form) → c.Run run :=
        fun form still cons => by
          rcases consumes_split (consumes_first cons still) with cons | cons
          · rcases consumes_split cons with cons | cons
            · exact .inl (ha cons)
            · exact .inr (.inl (hl cons))
          · exact .inr (.inr (hu cons))
      dsimp only
      split
      · exact gives_bind (Q := fun form => ¬ Consumes r form) (gives_some (still_one fun _ e => by cases e))
          fun form still => gives_some (all form still)
      · split
        · exact gives_bind (Q := fun form => ¬ Consumes r form) (gives_some (still_one fun _ e => by cases e))
            fun form still => gives_some (all form still)
        · exact gives_bind (Q := fun form => ¬ Consumes r form)
            (gives_map (gives_any _) fun _ _ => still_cons (fun _ e => by cases e) (still_one fun _ e => by cases e))
            fun form still => gives_some (all form still)
      · exact gives_bind (Q := fun form => ¬ Consumes r form) gives_none fun form still => gives_some (all form still)
    · cases how with
      | elements | entries =>
        unfold measureActs
        split
        · next run formed =>
          exact gives_map (ih.run _ _ _) fun ⟨_, _⟩ h cons =>
            .inl ⟨run, formed, h (consumes_first cons (still_one fun _ e => by cases e)), by simp⟩
        · next formed =>
          split
          · next d selects =>
            exact gives_map (ih.atom _ _) fun _ h cons =>
              .inr (.inr ⟨h (consumes_first cons (still_one fun _ e => by cases e)), formed,
                descriptor_unheld (ActReads.descriptorFor_borrow selects), by simp⟩)
          · next plain =>
            refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (gives_any _) fun _ _ => ?_
            refine gives_bind (gives_any _) fun _ _ => gives_some fun cons =>
              .inr (.inl ⟨h (consumes_first cons (still_one fun _ e => by cases e)), fun _ => ⟨formed, fun d selects => ?_⟩⟩)
            unfold ActReads.descriptorFor at plain
            split at plain
            · next found =>
              rw [measures] at found
              exact measured_unselected found
            · rw [stores] at plain
              cases plain.symm.trans selects
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some fun cons =>
            .inr (.inl ⟨h (consumes_first cons (still_one fun _ e => by cases e)), fun is => by simp at is⟩)
        · exact gives_bind (gives_any _) fun _ _ => gives_some fun cons =>
            .inr (.inl ⟨h (consumes_first cons (still_one fun _ e => by cases e)), fun is => by simp at is⟩)
    · unfold placeActs
      split
      · next x steps kids =>
        refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · next s rest dropped =>
          refine gives_bind (Q := fun run => runBorrow? _ = some run) (fun _ e => e) fun run formed => ?_
          refine gives_bind (ih.run _ _ _) fun ⟨_, _⟩ inRun => ?_
          refine gives_bind (Q := fun y => (Consumes r y.1 → c.Hit rest) ∧
            stepsActs rd name fuel steps.length rest = some y) (fun y e => ⟨ih.steps _ _ _ y e, e⟩)
            fun ⟨_, _⟩ ⟨inRest, after⟩ => ?_
          exact gives_some fun cons => Taking.ranged kids dropped formed ((consumes_split cons).imp inRun inRest)
            fun u mem is => steps_referent is rest _ _ _ mem after
        · cases steps with
          | nil => exact gives_some fun cons => (still_nil cons).elim
          | cons s rest =>
            dsimp only
            split
            · refine gives_map (Q := fun y => (Consumes r y.1 → c.Hit rest) ∧ stepsActs rd name fuel 0 rest = some y)
                (fun y e => ⟨ih.steps _ _ _ y e, e⟩) fun ⟨as, _⟩ ⟨h, after⟩ cons => ?_
              have cons : Consumes r as := (consumes_split (xs := [_]) cons).resolve_left
                (still_one fun _ e => by cases e)
              refine ⟨x, _, kids, (h cons).later, fun hs u tail eq is named => ?_⟩
              cases hs with
              | nil =>
                obtain ⟨_, rfl⟩ := List.cons.inj eq
                rw [steps_named _ _ _ _ _ named after] at cons
                exact still_nil cons
              | cons h' hs =>
                obtain ⟨_, rfl⟩ := List.cons.inj eq
                exact steps_referent is _ _ _ _ (List.mem_append_right _ List.mem_cons_self) after
            · refine gives_map (Q := fun y => (Consumes r y.1 → c.Hit (s :: rest)) ∧
                stepsActs rd name fuel 0 (s :: rest) = some y) (fun y e => ⟨ih.steps _ _ _ y e, e⟩)
                fun ⟨as, _⟩ ⟨h, after⟩ cons => ?_
              refine ⟨x, _, kids, h cons, fun hs u tail eq is _ => ?_⟩
              rw [eq] at after
              exact steps_referent is _ _ _ _ (List.mem_append_right _ List.mem_cons_self) after
      · exact gives_none
    · cases ss with
      | nil =>
        unfold stepsActs
        exact gives_some fun cons => (still_nil cons).elim
      | cons s rest =>
        unfold stepsActs
        split
        · next o a more kids =>
          split
          · next cond =>
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at cond
            split
            · exact gives_none
            · rename_i unkeyed
              rw [keys] at unkeyed
              split
              · rename_i one two
                exact gives_some fun cons => (consumes_split cons).elim
                  (fun first => ⟨_,List.mem_cons_self,.inl ⟨_,_,_,kids,cond.1.2,cond.2,unkeyed,ih.atom _ _ _ one first⟩⟩)
                  fun later => (ih.steps _ _ _ _ two later).later
              · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps _ _ _) fun ⟨_, _⟩ h cons => (h cons).later
        · exact gives_none

/-! ## The arguments of a call -/

section Calls

variable {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String} {result site ver : String} {acts : List (Act σ)}
  {info : CallInfo σ}

/-- An argument of a call takes the place whose root the acts that evaluate its
arguments consume. -/
theorem info_take (walks : WalksTake c rd r fuel) (h : callInfoOf rd fuel dc nm result site = some (acts, info))
    (cons : Consumes r acts) : ∃ x ∈ dc.args, c.Atom x.2 := by
  unfold callInfoOf callInfoBy at h
  obtain ⟨parts, made, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨_, mem⟩ := cons
  obtain ⟨y, hy, mem⟩ := List.mem_flatMap.1 mem
  exact gives_mapM (P := fun y : String × List (Act σ) × String × Bool => Consumes r y.2.1 → ∃ x ∈ dc.args, c.Atom x.2)
    dc.args (fun ⟨n, a⟩ hx => gives_bind (gives_any _) fun _ _ => gives_bind (walks.atom _ _) fun ⟨_, _⟩ h' =>
      gives_some fun cons => ⟨(n, a), hx, h' cons⟩) parts made y hy ⟨_, mem⟩

/-- In an in-place update the updated place does, or an argument other than the
one it is passed as. -/
theorem update_take (walks : WalksTake c rd r fuel) {param : String} {place : Tree} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) (cons : Consumes r acts) :
    c.Way place ∨ ∃ x ∈ dc.args, x.1 ≠ param ∧ c.Atom x.2 := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  have given : ∀ {take : Act σ}, ¬ Consumes r [take] → ∀ {acts' : List (Act σ)} {info' : CallInfo σ},
      callInfoBy (fun name a => if name == nm s!"argument {param}" then some (as ++ [take], nm s!"argument {param}")
        else atomActs rd name fuel a) dc nm result site = some (acts', info') → Consumes r acts' →
      c.Way place ∨ ∃ x ∈ dc.args, x.1 ≠ param ∧ c.Atom x.2 := by
    intro take still acts' info' h cons
    unfold callInfoBy at h
    obtain ⟨parts, made, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨_, mem⟩ := cons
    obtain ⟨y, hy, mem⟩ := List.mem_flatMap.1 mem
    refine gives_mapM (P := fun y : String × List (Act σ) × String × Bool => Consumes r y.2.1 →
      c.Way place ∨ ∃ x ∈ dc.args, x.1 ≠ param ∧ c.Atom x.2) dc.args (fun ⟨n, a⟩ hx => ?_) parts made y hy ⟨_, mem⟩
    refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind (Q := fun x => Consumes r x.1 → c.Way place ∨ ∃ x ∈ dc.args, x.1 ≠ param ∧ c.Atom x.2) ?_
      fun ⟨_, _⟩ h' => gives_some h'
    dsimp only
    split
    · exact gives_some fun cons => .inl (walks.place _ _ _ hp (consumes_first cons still))
    · next other =>
      refine fun y e cons => .inr ⟨(n, a), hx, fun same => ?_, walks.atom _ _ y e cons⟩
      have same : n = param := same
      subst same
      exact other (beq_self_eq_true _)
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨take, put'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases made
  all_goals
    obtain ⟨⟨acts', info'⟩, called, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact given (still_one fun _ e => by cases e) called cons

/-! ## The rows of a call -/

theorem atoms_take : ∀ {as : List Tree}, (∃ a ∈ as, c.Atom a) → ∀ (m : Nat) (k : List Held → Row P),
    Takes c.place c.ends (withAtoms c.prm c.src c.act c.scope m as k)
  | [], ⟨_, mem, _⟩, _, _ => by cases mem
  | _ :: _, ⟨a, mem, h⟩, m, k => by
    simp only [withAtoms]
    rcases List.mem_cons.1 mem with rfl | later
    · exact h _ _
    · exact pass_atom fun _ => atoms_take ⟨a, later, h⟩ m _

theorem args_take {as : List (String × Tree)} (h : ∃ x ∈ as, c.Atom x.2) (m : Nat)
    (k : List (String × Held) → Row P) : Takes c.place c.ends (withArgs c.prm c.src c.act c.scope m as k) := by
  unfold withArgs
  obtain ⟨x, mem, h⟩ := h
  exact atoms_take ⟨x.2, List.mem_map.2 ⟨x, mem, rfl⟩, h⟩ _ _

variable {mk : SourcePt → List Passed → P}

theorem callRow_take {g : SourceFn} {as : List (String × Tree)} {dests : List Place} {resume : Option P}
    (h : ∃ x ∈ as, c.Atom x.2) (m : Nat) :
    Takes c.place c.ends (callRow mk c.prm c.src c.act c.scope m g as dests resume) := args_take h _ _

theorem targetRow_take {t : CallTarget} {as : List Tree} {dest : Place} {resume : Option P}
    (h : ∃ a ∈ as, c.Atom a) (m : Nat) :
    Takes c.place c.ends (targetRow mk c.prm c.src c.act c.scope m t as dest resume) := atoms_take h _ _

/-- The updated place's walk, or what follows the take of its value. -/
theorem takeUpdated_take {place : Tree} {moves : Bool} {enter : Place → Held → Row P} (m : Nat)
    (h : c.Way place ∨ ∀ q v, Takes c.place c.ends (enter q v)) :
    Takes c.place c.ends (takeUpdated c.prm c.src c.act c.scope m place moves enter) := by
  unfold takeUpdated
  rcases h with h | h
  · exact h.takes _ _
  · refine pass_place fun q => ?_
    split
    · exact .consume _ _ (h _)
    · exact .read _ _ (h _)

theorem updateRow_take {u : UpdateCall} {resume : Option P} (m : Nat)
    (h : c.Way u.place ∨ ∃ x ∈ u.rest, c.Atom x.2) :
    Takes c.place c.ends (updateRow mk c.prm c.src c.act c.scope m u resume) :=
  takeUpdated_take m (h.imp id fun h _ _ => args_take h _ _)

theorem targetUpdateRow_take {u : TargetUpdate} {resume : Option P} (m : Nat)
    (h : c.Way u.place ∨ ∃ a ∈ u.rest, c.Atom a) :
    Takes c.place c.ends (targetUpdateRow mk c.prm c.src c.act c.scope m u resume) :=
  takeUpdated_take m (h.imp id fun h _ _ => atoms_take h _ _)

end Calls

end Kernel.DescribeProof.HeldReferences
