module

public import Whitefoot.CallProof.OwnEntries
public import Whitefoot.CallProof.ClosedStates
public import Whitefoot.CallProof.HomeContexts
public import Whitefoot.CallProof.Members
public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.MemberStands
public import Whitefoot.WalkTests

/-!
# The paths passed for an activation in use still select what was passed [EFF-5, REF-1]

`argumentsStillSelect` proves `ArgumentsStillSelect` by an induction over the
turns of an execution. `Given.step` is one step of it: where the paths of
every activation in use at turn `n` select what was passed, they do at turn
`n + 1`, and the premises are those of the machines up to that turn alone.

A step that does not keep a storage such a path steps through is one a write
names (`StorageChangesNamedAt`). A frame begun from the activation names it by
no write (`Setting.spared`), since the call compared the two arguments
[EFF-5]. A frame on a strand beside it (`standing`) is under another member of
an overlapped run, whose judgment kept the two members' accesses apart
(`Given.beside`), or a started context parts the two: then a binding the one names is of no activation of the other, a start
passing values alone [WAIT-3], and a state is held by one strand at a time
[SHARE-3].

What is said of `ArgumentPrefix` is said under the names of each frame's code
(`FrameNaming`), of which the premises give the owners (`NamesAlong`). `Given`
reads each frame's own activation.
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

open Lineage StrandOrder StrandTrace HeldLive

variable {T K C P Q : Type}

/-! ## The store with a caller's references -/

/-- The references of a store that recalls a frame's are well formed for it. -/
theorem recall_formed {before now : Store} {act : ActId} (nodup : (now.roots.map (·.1)).Nodup)
    (old : heldWellFormed before act = true) (ranges : rangesWellFormed now = true) :
    heldWellFormed (before.recall now act) act = true := by
  obtain ⟨outside, formed⟩ := Bool.and_eq_true_iff.mp old
  have parts : ∀ e ∈ (before.recall now act).roots, (e ∈ now.roots ∧ before.recalls now act e.1 = false) ∨
      e ∈ before.roots := by
    intro e mem
    have mem : e ∈ (now.roots.filter fun e => !before.recalls now act e.1) ++
        before.roots.filter fun e => before.recalls now act e.1 := mem
    rcases List.mem_append.mp mem with here | there
    · obtain ⟨here, kept⟩ := List.mem_filter.mp here
      exact .inl ⟨here, by simpa using kept⟩
    · exact .inr (List.mem_filter.mp there).1
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun e mem => ?_, List.all_eq_true.mpr fun e mem => ?_⟩
  · rcases parts e mem with ⟨here, kept⟩ | there
    · obtain ⟨R, h⟩ := e
      cases R with
      | binding a n =>
        by_cases mine : a = act
        · subst mine
          have free : now.holdsReference (.binding a n) = false := by
            simp only [Store.recalls, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at kept
            exact kept.2
          have none_ := not_reference free h (Store.root?_of_mem nodup here)
          cases h with
          | owned v => simp [passedOutside, Held.targets, Held.support, Held.base, Held.selectors, RefSupport.places]
          | ref p ks => simp [Held.targets] at none_
          | range b es ks => simp [Held.targets] at none_
        · simp [passedOutside, mine]
      | _ => rfl
    · exact List.all_eq_true.mp outside e there
  · rcases parts e mem with ⟨here, _⟩ | there
    · exact List.all_eq_true.mp ranges e here
    · exact List.all_eq_true.mp formed e there

/-- A store whose references are well formed with those of an activation
recalled from it has them so. -/
theorem recalled_formed {s : Store} {act : ActId} (h : heldWellFormed (s.recall s act) act = true) :
    heldWellFormed s act = true := by
  have mem : ∀ e ∈ s.roots, e ∈ (s.recall s act).roots := by
    intro e he
    show e ∈ (s.roots.filter fun e => !s.recalls s act e.1) ++ s.roots.filter fun e => s.recalls s act e.1
    cases k : s.recalls s act e.1 with
    | false => exact List.mem_append_left _ (List.mem_filter.mpr ⟨he, by rw [k]; rfl⟩)
    | true => exact List.mem_append_right _ (List.mem_filter.mpr ⟨he, k⟩)
  obtain ⟨outside, ranges⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun e he => List.all_eq_true.mp outside e (mem e he),
    List.all_eq_true.mpr fun e he => List.all_eq_true.mp ranges e (mem e he)⟩

section
variable [Code C P] {c : C} {env : Env} {m : Machine P} {ms : Nat → Machine P} {p : Nat} {act : ActId}

/-- The activation itself is among the descendants for which the passed
state stays outside any state opened by the running frame. -/
theorem missOpened {prog : Prog T K} {r : Realization T P} (held : PassedStatesHeldAt c env r ms p) :
    ParametersMissOpenedStatesAt c env prog r (ms p) := by
  intro s st fr fn i f x a u v run site _ _ opened hu hv
  obtain ⟨hs, hf⟩ := running_mem run
  exact (held p fr.act x u (Nat.le_refl _) (running_has run) hu st hs fr hf .self).2
    s fn i a v run site opened hv

/-- The entry's frame is there as an execution starts. -/
theorem start_has (run : RunTo c env ms p) : (ms 0).hasFrame (startFrame (P := P) c).act := by
  rw [run.1]
  exact ⟨{ id := [], frames := [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] },
    List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, rfl⟩

/-! ## Where an activation's strand and its storages stand -/

/-- A started context that contains a frame's activation contains those whose
bindings a parameter of the frame refers to, and no others [WAIT-3]. -/
theorem referent_context (run : RunTo c env ms p) (values : StartArgsAreValues (P := P) c)
    (rows : RowsStayLocalIn c env (ms p)) {q : Nat} (le : q ≤ p) {x : StrandId} (ne : x ≠ [])
    (context : IsContext (ms p) x) {y : Strand P} (hy : y ∈ (ms q).strands) {a : ActId} (ha : a ∈ framed y)
    {i : String} {v : Sel} (hv : rootSel (ms q).store a (.refParam i) = some v) :
    v.RootsIn fun R => ∀ d i', R = .binding d i' → (x <+: a.1 ↔ x <+: d.1) := by
  have reach := run.started le
  have rows' := MemberRestriction.localRows (run.reaches le (Nat.le_refl _)) rows
  obtain ⟨held, root, roots⟩ := referent_held hv
  refine roots _ fun t ht d i' eq => ?_
  by_cases there : IsContext (ms q) x
  · exact (referencesStayInContext C P c env (ms q) values reach rows' x ne there).1 a _ held root t ht d i' eq
  · refine ⟨fun pre => absurd (context_back run le context (frame_allocated reach hy ha) pre) there, fun pre =>
      absurd (context_back run le context (held_old reach rows' hy ha root ht eq) pre) there⟩

/-- The strand an activation ran on was its beginner's, or is one begun from
it. -/
theorem ran_split (run : RunTo c env ms p) {t : StrandId} {a b : ActId} (h : Ran c env ms p t a)
    (from_ : BegunFrom c env ms p b a) :
    Ran c env ms p t b ∨ BegunFrom c env ms p b (firstAct (P := P) c t) := by
  induction h with
  | first => exact .inr from_
  | step ran begins lt hy id ha ih =>
    rcases begun_pred run from_ begins lt with rfl | before
    · exact .inl (.step ran begins lt hy id ha)
    · exact ih before

/-! ## A call begins one activation on its strand -/

theorem same_head {f f' : Frame P} {l : List (Frame P)} (e : f'.act = f.act) :
    ∀ g ∈ f' :: l, ∃ h ∈ f :: l, h.act = g.act := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ⟨f, List.mem_cons_self, e.symm⟩
  · exact ⟨g, List.mem_cons_of_mem _ hg, rfl⟩

theorem none_new {fs gs : List (Frame P)} {a : ActId} (ha : ∃ g ∈ gs, g.act = a) (na : ∀ f ∈ fs, f.act ≠ a)
    (all : ∀ g ∈ gs, ∃ f ∈ fs, f.act = g.act) : False := by
  obtain ⟨g, hg, e⟩ := ha
  obtain ⟨f, hf, e'⟩ := all g hg
  exact na f hf (e'.trans e)

theorem top_new {fs l : List (Frame P)} {top : Frame P} {a : ActId} (ha : ∃ g ∈ top :: l, g.act = a)
    (na : ∀ f ∈ fs, f.act ≠ a) (all : ∀ g ∈ l, ∃ f ∈ fs, f.act = g.act) : top.act = a := by
  obtain ⟨g, hg, e⟩ := ha
  rcases List.mem_cons.mp hg with rfl | hg
  · exact e
  · exact absurd ⟨g, hg, e⟩ fun h => none_new h na all

/-- Only an overlapped run in order begins two activations on a strand in one
step [WAIT-2]. -/
theorem move_two {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P} {a b : ActId}
    (move : Move c new fs md gs md') (ne : a ≠ b) (ha : ∃ g ∈ gs, g.act = a) (hb : ∃ g ∈ gs, g.act = b)
    (na : ∀ f ∈ fs, f.act ≠ a) (nb : ∀ f ∈ fs, f.act ≠ b) :
    new a ∧ ∃ f rest members cells n q, fs = f :: rest ∧ Ends c f (.overlap members cells n) ∧
      q ∈ members.map (·.1) := by
  cases move with
  | still => exact (none_new ha na fun g hg => ⟨g, hg, rfl⟩).elim
  | leave => exact (none_new ha na (same_head rfl)).elim
  | leaveNone =>
    obtain ⟨_, hg, _⟩ := ha
    cases hg
  | next => exact (none_new ha na (same_head rfl)).elim
  | enter => exact (none_new ha na (same_head rfl)).elim
  | call =>
    exact absurd ((top_new ha na (same_head rfl)).symm.trans (top_new hb nb (same_head rfl))) ne
  | @inOrder f fs members cells n gs ends points =>
    obtain ⟨g, hg, rfl⟩ := ha
    rcases List.mem_append.mp hg with new_ | old
    · obtain ⟨mem, _, opened, _⟩ := points g new_
      exact ⟨opened, f, fs, members, cells, n, _, rfl, ends, mem⟩
    · exact (none_new ⟨g, old, rfl⟩ na (same_head rfl)).elim
  | ret => exact (none_new ha na fun g hg => ⟨g, List.mem_cons_of_mem _ hg, rfl⟩).elim
  | tail =>
    have below : ∀ {f : Frame P} {fs : List (Frame P)}, ∀ g ∈ fs, ∃ h ∈ f :: fs, h.act = g.act :=
      fun g hg => ⟨g, List.mem_cons_of_mem _ hg, rfl⟩
    exact absurd ((top_new ha na below).symm.trans (top_new hb nb below)) ne

end

/-! ## The premises, at a turn and at those before it -/

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {e : EntryCall T} {ms : Nat → Machine P} {p : Nat} [FrameNaming P]

/-- The call paths on the edge from turn j to its successor. -/
def PassedOn (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P)
    (j : Nat) : Prop :=
  ∀ s st g act gn k gf gb site callee, BeginsAt c env (ms j) s st g (ms (j + 1)) act →
    AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site →
    boundaryOf prog site.callee = some callee → PassedPathsStand r (ms j) g gn k callee site.args (ms (j + 1)) act

/-- The call paths on that edge when the selected strand takes it. -/
def PassedOnSelected (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P)
    (sources : Nat → StepSource) (j : Nat) : Prop :=
  ∀ s st g act gn k gf gb site callee, BeginsAt c env (ms j) s st g (ms (j + 1)) act → sources j = .strand s →
    AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site →
    boundaryOf prog site.callee = some callee → PassedPathsStand r (ms j) g gn k callee site.args (ms (j + 1)) act

omit [TypeSys T] [ContractReads K] in
theorem passedOn (run : RunTo c env ms p) (all : PassedPathsStandAt c env prog r (ms p))
    (j : Nat) (lt : j < p) : PassedOn c env prog r ms j :=
  fun s st g act gn k gf gb site callee begins =>
    all _ s st g _ act gn k gf gb site callee begins (run.reaches lt (Nat.le_refl _))

/-- Execution facts independent of the reading of parallel sites. -/
structure ArgumentPrefix (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (e : EntryCall T) (ms : Nat → Machine P) (p : Nat) : Prop where
  laid : Laid prog c r
  consts : ConstArgsUnwritten prog
  paths : PathsResolveByStep prog r
  cells : ∀ fn i, LawfulCells (r.states fn i).tc
  written : ∀ f ∈ prog, f.boundary.NamesNoSummary
  values : StartArgsAreValues (P := P) c
  made : EntryCallMade c prog r e
  run : RunTo c env ms p
  rows : RowsStayLocalIn c env (ms p)
  refs : ReferencesKept c env prog r ms p
  passed : ∀ j, j < p → PassedOn c env prog r ms j
  states : ∀ q, q ≤ p → PassedStatesHeldAt c env r ms q
  changes : ∀ q, q < p → StorageChangesNamedAt c env prog r e ms q
  formed : ∀ q, q ≤ p → FramesHoldReferencesAt (ms q)
  nodes : ∀ n, n ≤ p →
    PositionsOn c env prog r ms n ∧ ParametersMissOpenedStatesAt c env prog r (ms n) ∧ OpenedStatesApartAt c env r (ms n)
  answers : ∀ n, n < p → CallsJudgedTrulyAt c env prog r (ms n)
  names : NamesAlong prog r c env ms p

omit [DecidableEq T] [TypeSys T] [ContractReads K] [FrameNaming P] in
/-- A parameter whose argument is kept up to a turn has it kept up to an
earlier one, since a machine keeps the members the one before it had. -/
theorem _root_.Kernel.ParamKept.before {m n : Machine P} (start : Reaches c env (Machine.start c) m)
    (path : Reaches c env m n) {b : Boundary T K} {x : String} (h : ParamKept n b x) : ParamKept m b x :=
  h.imp_right fun inOrder => inOrder.before start path

/-- What the induction proves of a turn: the paths passed for each activation
in use select what was passed, those of the call that starts the execution
among them. -/
structure PathsKept (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (e : EntryCall T)
    (ms : Nat → Machine P) (n : Nat) : Prop where
  called : ∀ act, InUse c env ms n act → ActivationPathsKept c env prog r ms n act
  entry : EntryCallKeptAt c env prog r e ms n

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem _root_.Kernel.ReferencesKept.before (h : ReferencesKept c env prog r ms p) {q : Nat} (le : q ≤ p) :
    ReferencesKept c env prog r ms q where
  entries i i' act x less upto := h.entries i i' act x less (Nat.le_trans upto le)
  referents i i' act x u upto upto' := h.referents i i' act x u (Nat.le_trans upto le) (Nat.le_trans upto' le)
  members j s st g act gn k gf gb a x u begins lt :=
    h.members j s st g act gn k gf gb a x u begins (Nat.lt_of_lt_of_le lt le)

theorem ArgumentPrefix.before (G : ArgumentPrefix prog c r env e ms p) {q : Nat} (le : q ≤ p) : ArgumentPrefix prog c r env e ms q := by
  have path := G.run.reaches le (Nat.le_refl _)
  exact {
    laid := G.laid
    consts := G.consts
    paths := G.paths
    cells := G.cells
    written := G.written
    values := G.values
    made := G.made
    run := G.run.before le
    rows := MemberRestriction.localRows path G.rows
    refs := G.refs.before le
    passed := fun j lt => G.passed j (Nat.lt_of_lt_of_le lt le)
    states := fun i upto => G.states i (Nat.le_trans upto le)
    changes := fun i lt => G.changes i (Nat.lt_of_lt_of_le lt le)
    formed := fun i upto => G.formed i (Nat.le_trans upto le)
    nodes := fun n on => G.nodes n (Nat.le_trans on le)
    answers := fun n lt => G.answers n (Nat.lt_of_lt_of_le lt le)
    names := G.names.before le }

/-- The references a frame held as it ran, put back in the store of a later
turn at which its activation is in use, are well formed for it. -/
theorem ArgumentPrefix.formed_at (G : ArgumentPrefix prog c r env e ms p) {act : ActId} (used : InUse c env ms p act) {j : Nat}
    (le : j ≤ p) {s : StrandId} {st : Strand P} {g : Frame P} (run : RunningFrame c env (ms j) s st g) :
    heldWellFormed (g.recalled (ms j).store (ms p).store) g.act = true := by
  obtain ⟨y, hy, h, hh, _⟩ := used
  have ranges := (Bool.and_eq_true_iff.mp (G.formed p (Nat.le_refl _) y hy h hh)).2
  rw [h.view_eq, ranges_renamed h.naming] at ranges
  refine recall_formed ?_ (G.formed j le st (running_mem run).1 g (running_mem run).2) ?_
  · rw [g.view_eq]
    exact keys_renamed g.naming (FrameReads.roots_nodup (G.run.started (Nat.le_refl _)))
  · rw [g.view_eq, ranges_renamed g.naming]
    exact ranges

/-- What a parameter refers to holds no reference at any turn. -/
theorem ArgumentPrefix.unheld (G : ArgumentPrefix prog c r env e ms p) {q i j : Nat} {a : ActId} {x : String} {u : Sel}
    (saved : (ms q).hasSaved a) (hq : q ≤ p) (hi : i ≤ p) (hj : j ≤ p)
    (hu : rootSel (ms q).store a (.refParam x) = some u) :
    u.RootsIn fun R => (ms p).store.holdsReference R = false ∧ (ms i).store.holdsReference R = false ∧
      (ms j).store.holdsReference R = false :=
  roots_and (G.refs.referents q p a x u hq (Nat.le_refl _) saved hu)
    (roots_and (G.refs.referents q i a x u hq hi saved hu) (G.refs.referents q j a x u hq hj saved hu))

/-- What `ArgumentsStillSelectAt` says of a turn, where the paths of each
activation in use select what was passed. -/
theorem ArgumentPrefix.select (G : ArgumentPrefix prog c r env e ms p) (old : PathsKept prog c r env e ms p) :
    ArgumentsStillSelectAt c env prog r e ms p := by
  -- What a parameter refers to is what it did as the activation began.
  have was : ∀ {i q : Nat} {a : ActId} {x : String} {u : Sel}, i ≤ q → q ≤ p → (ms i).hasSaved a → (ms q).hasSaved a →
      rootSel (ms q).store a (.refParam x) = some u → rootSel (ms i).store a (.refParam x) = some u := by
    intro i q a x u after le has has' hu
    exact (referent_congr (G.refs.entries i q a x after le has has')).symm.trans hu
  refine ⟨fun act used q s st fr fn i f b le run same at' => ?_, old.entry⟩
  subst same
  obtain ⟨hst, hfr⟩ := running_mem run
  refine ⟨?_, ?_, ?_⟩
  · intro j s₀ st₀ g gn k gf gb site begins lt at₀ node eq
    subst eq
    have lt' := Nat.lt_of_lt_of_le lt le
    have own : (ms q).hasSaved fr.act :=
      ⟨st, hst, fr, hfr, Frame.saved_plain (G.names.called G.run le run begins lt at₀ node)⟩
    obtain ⟨ch, named, still⟩ := old.called fr.act used j s₀ st₀ g gn k gf gb site f b begins lt' at₀ node at'.fn at'.body
    refine ⟨G.formed_at used (Nat.le_of_lt lt') begins.running, ch, named, fun w cv x u mem root hu => ?_⟩
    have hu₁ := was lt le (G.names.called_saved G.run begins lt' at₀ node) own hu
    exact ⟨(G.passed j lt' s₀ st₀ g fr.act gn k gf gb site f.boundary begins at₀ node (boundary_of at'.fn)).2 x u hu₁,
      roots_imp (G.unheld own le le (Nat.le_of_lt lt') hu) fun R h =>
        ⟨recalls_none h.2.1 h.1, g.recalls_none h.2.2 h.1⟩, still w cv x u mem root hu₁⟩
  · intro j s₀ st₀ g k begins lt at₀ node w cv x u mem root hu
    have lt' := Nat.lt_of_lt_of_le lt le
    have own : (ms q).hasSaved fr.savedAct := ⟨st, hst, fr, hfr, rfl⟩
    obtain ⟨y, hy, h, hh, eq⟩ := begins.begun
    have one : h.savedAct = fr.savedAct := G.names.steady (j + 1) q lt' le y hy h hh st hst fr hfr eq
    have hu₁ := was lt le ⟨y, hy, h, hh, one⟩ own hu
    exact ⟨G.refs.members j s₀ st₀ g fr.act fn k f b fr.savedAct x u begins lt' at₀ node ⟨y, hy, h, hh, eq, one⟩ hu₁,
      roots_imp (G.unheld own le le (Nat.le_of_lt lt') hu) fun R h =>
        ⟨fr.recalls_none h.2.1 h.1, g.recalls_none h.2.2 h.1⟩⟩
  · intro first w cv x u _ _ hu
    have own : (ms q).hasSaved fr.act := ⟨st, hst, fr, hfr, Frame.saved_plain (G.names.first G.run le run first)⟩
    have has : (ms 0).hasSaved fr.act := by
      rw [first]
      exact G.names.start_saved G.run
    have hu₀ := was (Nat.zero_le _) le has own hu
    have roots := roots_imp (B := fun R => (ms q).store.recalls (ms p).store fr.act R = false ∧
        (ms 0).store.recalls (ms p).store fr.act R = false)
      (G.unheld own le le (Nat.zero_le p) hu) fun R h => ⟨recalls_none h.2.1 h.1, recalls_none h.2.2 h.1⟩
    rw [G.run.1] at hu₀ roots
    rw [← first]
    exact ⟨hu₀, roots⟩

theorem ArgumentPrefix.setting (G : ArgumentPrefix prog c r env e ms p) (old : PathsKept prog c r env e ms p) :
    Setting prog c r env e ms p where
  run := G.run
  laid := G.laid
  consts := G.consts
  paths := G.paths
  cells := G.cells
  kept := G.nodes
  answers := G.answers
  made := G.made
  passed := G.select old
  names := G.names

/-- An activation a call node began is the only one its step began on its
strand. -/
theorem ArgumentPrefix.alone (G : ArgumentPrefix prog c r env e ms p) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P}
    {act : ActId} {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} {site : CallSite}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (at₀ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = some site) : ∀ g', ¬ Twin c env ms p g' act := by
  rintro g' ⟨j', s', st', y, b, lt', one, two, hy, ha, hb, ne⟩
  obtain ⟨rfl, rfl, rfl⟩ := begins_once G.run begins lt one lt'
  have step : stepAt c env (ms j) (.strand s) = some (ms (j + 1)) := begins.step
  have ha := mem_framed.mp ha
  have hb := mem_framed.mp hb
  rcases step_moves step y hy with same | ⟨x, hx, ⟨move, _⟩ | ⟨_, _, _, _, _, frames, _⟩⟩
  · obtain ⟨h, hh, e'⟩ := ha
    exact one.fresh y same h hh e'
  · obtain ⟨opened, f, rest, members, cells, n, q, eq, ends, mem⟩ :=
      move_two move ne ha hb (one.fresh x hx) (two.fresh x hx)
    obtain ⟨_, _, _, _, _, e', here⟩ := opened
    cases e'
    obtain ⟨_, _, look, _, _, rest', frames'⟩ := begins.running
    obtain rfl := Option.some.inj (here.symm.trans look)
    rw [frames'] at eq
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    obtain ⟨fn, at_, _⟩ := (G.laid.frames_known G.paths.selfTail G.run j (Nat.le_of_lt lt) x hx).1 g
      (by rw [frames']; exact List.mem_cons_self)
    obtain ⟨k', _, _, at', _, none_, _⟩ := G.laid.overlaps at_ ends mem
    obtain ⟨_, rfl, _, rfl⟩ := at₀.same at'
    rw [node] at none_
    cases none_
  · obtain ⟨h, hh, e₁⟩ := ha
    obtain ⟨h', hh', e₂⟩ := hb
    rw [frames] at hh hh'
    obtain rfl := List.mem_singleton.mp hh
    obtain rfl := List.mem_singleton.mp hh'
    exact ne (e₁.symm.trans e₂)

/-- A started context that contains a frame contains the activations whose
bindings what a path of the frame starts at is of, by their machine names, and
no others. -/
theorem ArgumentPrefix.view_context (G : ArgumentPrefix prog c r env e ms p) {t : Nat} (le : t ≤ p) {s : StrandId}
    {st : Strand P} {g : Frame P} (run : RunningFrame c env (ms t) s st g) {x : StrandId} (ne : x ≠ [])
    (context : IsContext (ms p) x) {R : SRoot} {v : Sel} (hv : rootSel (g.view (ms t).store) g.act R = some v) :
    v.RootsIn fun R' => ∀ d i, g.rooted R' = .binding d i → (x <+: g.act.1 ↔ x <+: d.1) := by
  obtain ⟨hst, hg⟩ := running_mem run
  have home := fun z => ((G.names.homes t le st hst g hg z).mono le).context G.laid G.paths G.run context
  cases R with
  | binding z =>
    obtain rfl : Sel.one (Place.binding g.act z) = v := Option.some.inj hv
    refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, _⟩ := Root.binding.inj ((g.rooted_act z).symm.trans eq)
    exact home z
  | refParam z =>
    rw [g.view_param] at hv
    obtain ⟨v₀, was, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨t', le', y', hy', ha, was'⟩ := G.names.saved_before G.refs le hst hg was
    rw [g.seen_eq]
    refine roots_renamed (referent_context G.run G.values G.rows (Nat.le_trans le' le) ne context hy' ha was')
      fun R' old d i eq => ?_
    rw [g.naming.left] at eq
    have up := home (entryName z)
    rw [g.home_saved] at up
    exact up.trans (old d i eq)
  | constant k =>
    obtain rfl : Sel.one ⟨.constant k, []⟩ = v := Option.some.inj hv
    refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
    obtain rfl := List.mem_singleton.mp hq
    exact absurd ((g.rooted_constant k).symm.trans eq) fun h => by cases h
  | state z =>
    simp only [rootSel] at hv
    split at hv
    · rename_i o _ _
      obtain rfl := Option.some.inj hv
      refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
      obtain rfl := List.mem_singleton.mp hq
      exact absurd ((g.rooted_state o).symm.trans eq) fun h => by cases h
    · cases hv

/-- A started context that contains a strand contains the activations whose
bindings a frame the strand ran names by its paths, and no others. -/
theorem ArgumentPrefix.named_context (G : ArgumentPrefix prog c r env e ms p) {t : Nat} (le : t ≤ p) {s : StrandId} {st : Strand P}
    {g : Frame P} (run : RunningFrame c env (ms t) s st g) {fn : String} {i : Nat} {a : CodePath} {w : Place}
    {now : Store} (reaches : (r.states fn i).ReachesStorage (r.val (ms t) g) (g.recalled (ms t).store now) g.act
      (g.seenTargets (r.targets (ms t) g)) a (w.renamed g.rooted)) {x : StrandId} (ne : x ≠ [])
    (context : IsContext (ms p) x) {d : ActId} {y : String} (root : w.root = .binding d y) : x <+: s ↔ x <+: d.1 := by
  obtain ⟨reach, _, look, _, _, _, frames⟩ := id run
  have own := (StrandTrace.growth reach (G.run.reaches le (Nat.le_refl _))).owner
    (frame_owner reach look (head_framed frames))
  refine (owner_context own context).trans ?_
  obtain ⟨v, hv, roots⟩ := reaches_root ((g.rooted_isFrozen w.root).trans (by rw [root]; rfl)) (G.paths.rooted fn i a) reaches
  rw [rootSel_recall] at hv
  exact roots _ (G.view_context le run ne context hv) d y ((g.naming.left w.root).trans root)

omit [FrameNaming P] in
/-- A point of a supplied definition is of a function with no body. -/
theorem supplied_bodiless (laid : Laid prog c r) {pt : P} {fn fn' : String} (at_ : At prog r pt fn)
    (supplied : r.supplied pt = some fn') : ∃ f, prog.fn? fn = some f ∧ f.body = none := by
  cases at_ with
  | node _ _ site _ =>
    rw [laid.supplied.1 pt (by rw [supplied]; exact Option.some_ne_none _)] at site
    cases site
  | ended e' =>
    rw [(laid.members.1 pt _ e').2.1] at supplied
    cases supplied
  | supplied hf hb => exact ⟨_, hf, hb⟩

/-! ## One step -/

section
variable {n j : Nat} {act : ActId} {f : Fn T K} {x : String} {u : Sel} {w : Place}

/-- No write shown at a node of a frame begun from the callee names a storage
that an argument's path steps through. -/
theorem ArgumentPrefix.unwritten (G : ArgumentPrefix prog c r env e ms n) (old : PathsKept prog c r env e ms n)
    (P' : Passing prog r c env ms n j act f x u w) {t : Nat} (le : t ≤ n) {s : StrandId} {st : Strand P} {g : Frame P}
    (run : RunningFrame c env (ms t) s st g) (from_ : BegunFrom c env ms n act g.act) (used : InUse c env ms n g.act) :
    ¬ r.WriteNames prog (ms t) g (ms n).store w := by
  rintro ⟨fn, i, gf, gb, at₀, bound, a, mem, write, opened, reaches⟩
  have H := G.setting old
  exact H.unnamed G.states P' from_ (H.spared G.refs G.states G.written P' from_ used) le run at₀ bound mem write
    opened reaches

omit [FrameNaming P] in
/-- An activation of a frame there is, is in use. -/
theorem framed_used {s : StrandId} {y : Strand P} (look : (ms n).strand? s = some y) {a : ActId} (ha : a ∈ framed y) :
    InUse c env ms n a := by
  obtain ⟨h, hh, rfl⟩ := mem_framed.mp ha
  exact ⟨y, List.mem_of_find?_eq_some look, h, hh, .self⟩

/-- A step of a frame begun from the callee keeps each storage that an
argument's path steps through. -/
theorem ArgumentPrefix.own (G : ArgumentPrefix prog c r env e ms (n + 1)) (old : PathsKept prog c r env e ms n)
    (P' : Passing prog r c env ms n j act f x u w) (body : f.body ≠ none) (used : InUse c env ms (n + 1) act)
    (alone : ∀ g, ¬ Twin c env ms (n + 1) g act) {y : StrandId}
    {sty : Strand P} {fr : Frame P} {rest : List (Frame P)} (look : (ms n).strand? y = some sty)
    (frames : sty.frames = fr :: rest) (from_ : BegunFrom c env ms n act fr.act)
    (how : (∃ i, w.root = .binding fr.act i) ∨
      (∃ (q : Nat) (st₀ : Strand P) (g : Frame P), q ≤ n ∧ RunningFrame c env (ms q) y st₀ g ∧
        g.act = fr.act ∧ (∀ q' z h, q < q' → q' ≤ n → RunningFrame c env (ms q') y z h → h.act ≠ fr.act) ∧
          r.WriteNames prog (ms q) g (ms n).store w) ∨
      ∃ (i : Nat) (st₀ : Strand P) (g : Frame P) (next : ActId),
        i < n ∧ BeginsAt c env (ms i) y st₀ g (ms (i + 1)) next ∧
        ((next = fr.act ∧ ∃ fn, r.supplied fr.point = some fn) ∨
          ∃ below rest', rest = below :: rest' ∧ below.act = g.act ∧
            ∃ st', (ms (n + 1)).strand? y = some st' ∧ st'.frames = rest) ∧
        r.WriteNames prog (ms i) g (ms n).store w) : False := by
  have less : n ≤ n + 1 := Nat.le_succ _
  have G' := G.before less
  have reach := G'.run.started (Nat.le_refl _)
  have mem := List.mem_of_find?_eq_some look
  have top : fr.act ∈ framed sty := head_framed frames
  rcases how with ⟨i, root⟩ | ⟨q, st₀, g, le, run, same, _, names⟩ | ⟨i, st₀, g, next, lt, begins', which, names⟩
  · exact P'.old _ _ root from_
  · refine G'.unwritten old P' le run ?_ ?_ names <;> rw [same]
    · exact from_
    · exact framed_used look top
  · rcases which with ⟨rfl, fn, supplied⟩ | ⟨below, rest', eq, same, st', look', frames'⟩
    · rcases begun_pred G'.run from_ begins' lt with first | before
      · -- The callee has a body, and code of a supplied definition is at no node.
        obtain ⟨fn', at_, began⟩ := (G.laid.frames_known G.paths.selfTail G'.run n (Nat.le_refl _) sty mem).1 fr
          (by rw [frames]; exact List.mem_cons_self)
        rw [first] at began
        obtain ⟨f', hf, hb⟩ := supplied_bodiless G.laid at_ supplied
        obtain rfl := Option.some.inj (hf.symm.trans (P'.known n fn' (Nat.le_refl _) began))
        exact body hb
      · exact G'.unwritten old P' (Nat.le_of_lt lt) begins'.running before
          (InUse.before (framed_used look top) begins' lt) names
    · -- The frame below the one that returns is of the activation or begun from it.
      have hb : below.act ∈ framed sty := by
        refine mem_framed.mpr ⟨below, ?_, rfl⟩
        rw [frames, eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have ranOn : ∀ a ∈ framed sty, Ran c env ms n y a := by
        intro a ha
        have there := (placed G'.run n (Nat.le_refl _) sty mem).ran a ha
        rwa [foundId look] at there
      have up : BegunFrom c env ms n act below.act := by
        rcases ran_split G'.run (ranOn fr.act top) from_ with ran | whole
        · have reach' := G.run.started (Nat.le_refl _)
          have w' := FrameReach.struct_reaches reach'
          obtain ⟨z, hz, h, hh, from'⟩ := id used
          have hz' : h.act ∈ framed z := mem_framed.mpr ⟨h, hh, rfl⟩
          obtain ⟨t, ht, ran', b, hb', from''⟩ := home G.run from' z hz
            ((placed G.run (n + 1) (Nat.le_refl _) z hz).ran _ hz') ⟨_, hz', from'⟩
          have found := strand?_of_nodup w'.nd ht
          have one : y = t.id := ((ran.mono less).owner G.run ⟨st', look'⟩).unique
            (ran'.owner G.run ⟨t, found⟩) ⟨st', look'⟩ ⟨t, found⟩
          rw [← one] at found
          obtain rfl := Option.some.inj (look'.symm.trans found)
          exact begun_back G.run (head_begun G.run alone ht (frames'.trans eq) hb' from'')
            (frame_allocated reach mem hb)
        · exact whole.trans (ranOn below.act hb).begun
      rw [same] at up hb
      exact G'.unwritten old P' (Nat.le_of_lt lt) begins'.running up (framed_used look hb) names

/-- The remaining case of the prefix induction. The writing strand and
its step are retained independently of the node that named the write. -/
structure SiblingStep (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (e : EntryCall T)
    (ms : Nat → Machine P) (n : Nat) : Prop where
  exclude (old : PathsKept prog c r env e ms n) {j : Nat} {act : ActId} {f : Fn T K} {x : String} {u : Sel} {w : Place}
    (P' : Passing prog r c env ms n (j + 1) act f x u w) (used : InUse c env ms n act) {s : StrandId} {st : Strand P}
    {g : Frame P} {gn : String} {k : Nat} {gf : Fn T K} {gb b : BodyView T} {site : CallSite}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (at₀ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = some site) (hf : prog.fn? site.callee = some f) (hb : f.body = some b)
    {ch : String → CodePath} (chosen : ∀ y paths, f.boundary.argument site.args y = some (.ref paths) → ch y ∈ paths)
    {paths : List CodePath} (arg : f.boundary.argument site.args x = some (.ref paths)) {l : Loc T} {u' : Sel}
    (res : (r.states gn k).resolve (ch x) = some l)
    (held : l.heldAt (r.states gn k).tc (r.val (ms j) g) (g.recalled (ms j).store (ms n).store) g.act
      (g.seenTargets (r.targets (ms j) g)) = true)
    (target : l.targetHeld (r.states gn k).tc (r.val (ms j) g) (g.recalled (ms j).store (ms n).store) g.act
      (g.seenTargets (r.targets (ms j) g)) = true)
    (sel : l.select (r.states gn k).tc (r.val (ms j) g) (g.recalled (ms j).store (ms n).store) g.act
      (g.seenTargets (r.targets (ms j) g)) = some u') (plain : PlainSteps l.allSteps) (inside : Inside u' (w.renamed g.rooted))
    {y : StrandId} {sty : Strand P} {fr : Frame P} {rest : List (Frame P)} (look : (ms n).strand? y = some sty)
    (frames : sty.frames = fr :: rest) {v v' : StrandId} (ne : v ≠ v') (both : Siblings (ms n) v v')
    (under : v <+: y) {src : StepSource} (taken : stepAt c env (ms n) src = some (ms (n + 1)))
    (actor : src.concerns = y) (changed : ¬ Store.KeepsStorage (r.states gn k).tc (ms n).store (ms (n + 1)).store w)
    (all : ∀ a ∈ framed sty, BegunFrom c env ms n (firstAct (P := P) c v) a)
    (pre : BegunFrom c env ms n (firstAct (P := P) c v') act)
    (how : (∃ i, w.root = .binding fr.act i) ∨
      (∃ (q : Nat) (st₀ : Strand P) (g : Frame P), q ≤ n ∧ RunningFrame c env (ms q) y st₀ g ∧
        g.act = fr.act ∧ (∀ q' z h, q < q' → q' ≤ n → RunningFrame c env (ms q') y z h → h.act ≠ fr.act) ∧
          r.WriteNames prog (ms q) g (ms n).store w) ∨
      ∃ (i : Nat) (st₀ : Strand P) (g : Frame P) (next : ActId),
        i < n ∧ BeginsAt c env (ms i) y st₀ g (ms (i + 1)) next ∧
        ((next = fr.act ∧ ∃ fn, r.supplied fr.point = some fn) ∨
          ∃ below rest', rest = below :: rest' ∧ below.act = g.act ∧
            ∃ st', (ms (n + 1)).strand? y = some st' ∧ st'.frames = rest) ∧
        r.WriteNames prog (ms i) g (ms n).store w) : False

/-- A step of a frame under one member of an overlapped run names no storage
that the path of an argument passed under another steps through. The call shows
an access that touches the storage (`lent_touches`), and so does the member. -/
theorem ArgumentPrefix.beside (G : ArgumentPrefix prog c r env e ms n)
    (shut : DescendantStatesAt c env prog r ms n) (passes : MembersPassNoStateAt c env prog r ms n)
    (compare : Setting prog c r env e ms n → ∀ j st g members cells next v v' key key',
      MemberLaunch c env ms n j st g members cells next v key →
      MemberLaunch c env ms n j st g members cells next v' key' → v ≠ v' →
      heldWellFormed (g.recalled (ms j).store (ms n).store) g.act = true →
      InUse c env ms n (v, 0) → InUse c env ms n (v', 0) →
      ∀ (w : Place) (tc : TypeCells T) (src : StepSource) (actor : Strand P),
      (∀ q, q ≤ n → (ms q).store.holdsReference w.root = false) → w.root.isFrozen = false →
      (ms n).strand? src.concerns = some actor → v <+: src.concerns →
      stepAt c env (ms n) src = some (ms (n + 1)) →
      (¬ Store.KeepsStorage tc (ms n).store (ms (n + 1)).store w) →
      MemberTouches true prog r c env ms n v w → MemberTouches false prog r c env ms n v' w → False) :
    SiblingStep prog c r env e ms n := by
  constructor
  intro old j act f x u w P' used s st g gn k gf gb b site begins at₀ node hf hb ch chosen paths arg l u'
    res held target sel plain inside y sty fr rest look frames v v' ne both under src taken actor changed all pre how
  subst y
  have H := G.setting old
  have top : fr.act ∈ framed sty := head_framed frames
  have mem := List.mem_of_find?_eq_some look
  obtain ⟨key, key', hv, hv', tk, tk', origin, at_, _⟩ := both
  obtain ⟨j₁, st₁, g₁, members, cells, next, launch, launch'⟩ := common_launch G.run hv hv' tk tk' origin at_
  rw [firstAct_of_ne (started_ne_root launch.begins.begins)] at all
  rw [firstAct_of_ne (started_ne_root launch'.begins.begins)] at pre
  have lt₁ := launch.begins.lt
  have usedv : InUse c env ms n (v, 0) := by
    obtain ⟨h, hh, e'⟩ := mem_framed.mp top
    exact ⟨sty, mem, h, hh, all _ (mem_framed.mpr ⟨h, hh, rfl⟩)⟩
  have usedv' : InUse c env ms n (v', 0) := by
    obtain ⟨z, hz, h, hh, from_⟩ := id used
    exact ⟨z, hz, h, hh, pre.trans from_⟩
  obtain ⟨fn₁, k₁, gf₁, gb₁, at₁, _, node₁⟩ := launch.node G.laid G.paths G.run
  refine compare H _ _ _ _ _ _ _ _ _ _ launch launch' ne
    (G.formed_at usedv (Nat.le_of_lt lt₁) launch.begins.begins.running) usedv usedv'
    w _ src sty (fun q le => inside_root (ok := fun R => (ms q).store.holdsReference R = false) P'.inside
      (G.refs.referents (j + 1) q act x u P'.le le P'.saved P'.referent)) P'.inside.ordinary look under taken changed ?_ ?_
  · -- What the step takes is of a binding of the first member, or a write under it names it.
    have wrote : ∀ {q : Nat} {st₀ : Strand P} {g : Frame P}, q ≤ n → RunningFrame c env (ms q) src.concerns st₀ g →
        BegunFrom c env ms n (v, 0) g.act → InUse c env ms n g.act → r.WriteNames prog (ms q) g (ms n).store w →
        MemberTouches true prog r c env ms n v w := fun le run from_ used names =>
      H.wrote shut passes P'.inside.ordinary P'.const launch.begins from_ used le run names
    rcases how with ⟨i, root⟩ | ⟨q, st₀, g', le, run, same, _, names⟩ |
        ⟨i, st₀, g', next₀, lt, begins', which, names⟩
    · exact .inl ⟨fr.act, i, root, all _ top⟩
    · exact wrote le run (by rw [same]; exact all _ top) (by rw [same]; exact framed_used look top) names
    · rcases which with ⟨rfl, fn, supplied⟩ | ⟨below, rest', eq, same, _⟩
      · rcases begun_pred G.run (all _ top) begins' lt with first | before
        · -- The member's function has a body, and code of a supplied definition is at no node.
          exfalso
          obtain ⟨fn', at_, began⟩ := (G.laid.frames_known G.paths.selfTail G.run n (Nat.le_refl _) sty mem).1 fr
            (by rw [frames]; exact List.mem_cons_self)
          rw [first] at began
          obtain rfl := began.launched G.run launch.begins.begins lt₁ at₁ node₁ (Nat.le_refl _)
          obtain ⟨f', hf', hb'⟩ := supplied_bodiless G.laid at_ supplied
          obtain rfl := Option.some.inj (hf'.symm.trans at₁.fn)
          have none_ := hb'.symm.trans at₁.body
          cases none_
        · exact wrote (Nat.le_of_lt lt) begins'.running before
            (InUse.before (framed_used look top) begins' lt) names
      · have hb : below.act ∈ framed sty := by
          refine mem_framed.mpr ⟨below, ?_, rfl⟩
          rw [frames, eq]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        rw [same] at hb
        exact wrote (Nat.le_of_lt lt) begins'.running (all _ hb) (framed_used look hb) names
  · -- The call was made below the other member, and shows an access under the argument.
    have lt : j < n := P'.le
    have named : f.boundary.RowNames x := by
      refine P'.kept.resolve_right fun none_ => ?_
      have no : key.taken = false := none_ _ hv
      rw [tk] at no
      cases no
    have before : BegunFrom c env ms n (v', 0) g.act := by
      rcases begun_pred G.run pre begins lt with rfl | before
      · exfalso
        obtain ⟨_, _, rfl⟩ := begins_once G.run begins lt launch'.begins.begins lt₁
        obtain ⟨_, rfl, _, rfl⟩ := at₀.same at₁
        rw [node] at node₁
        cases node₁
      · exact before
    have reached := (H.known (Nat.le_of_lt lt) begins.running at₀).2
    have usedg := InUse.before used begins lt
    obtain ⟨a, ha, start, touches⟩ := lent_touches G.paths (G.written f (List.mem_of_find?_eq_some hf)) at₀ reached node
      hf hb chosen arg named res held target sel plain inside
    refine H.enter (k := false) shut passes P'.inside.ordinary P'.const launch'.begins before (Nat.le_of_lt lt)
      begins.running at₀ (call_bound node) ha (fun no => by cases no) (fun o root => ?_) usedg (fun no cover => ?_) touches
    · exact H.paths.opened gn gf gb k site paths (ch x) o at₀.fn at₀.body reached node (argument_mem arg)
        (chosen x paths arg) (start.symm.trans root)
    · exact H.climb shut passes P'.inside.ordinary P'.const launch'.begins before usedg no j s st g gn k gf gb
        (Nat.le_of_lt lt) begins.running rfl at₀ cover

/-- A step of a frame that a started context parts from the callee's strand
names no storage that an argument's path steps through. -/
theorem ArgumentPrefix.parted (G : ArgumentPrefix prog c r env e ms n) (P' : Passing prog r c env ms n j act f x u w) {y t : StrandId}
    {sty yt : Strand P} {fr h : Frame P} {rest : List (Frame P)} (look : (ms n).strand? y = some sty)
    (frames : sty.frames = fr :: rest) (active : sty.completed = false)
    (look' : (ms n).strand? t = some yt) (active' : yt.completed = false)
    (hh : h ∈ yt.frames) (from_ : BegunFrom c env ms n act h.act) (ran : Ran c env ms n t act) {z : StrandId}
    (ne : z ≠ []) (context : IsContext (ms n) z) (parts : ¬ (z <+: y ↔ z <+: t))
    (holds : (∃ d i, w.root = .binding d i) ∨ ∃ o, w.root = .state o ∧ o ∈ sty.reach.holding)
    (how : (∃ i, w.root = .binding fr.act i) ∨
      ∃ (q : Nat) (st₀ : Strand P) (g : Frame P), q ≤ n ∧ RunningFrame c env (ms q) y st₀ g ∧
        r.WriteNames prog (ms q) g (ms n).store w) : False := by
  have reach := G.run.started (Nat.le_refl _)
  have mine : Owner (ms n) t act.1 := ran.owner G.run ⟨yt, look'⟩
  rcases holds with ⟨d, i, root⟩ | ⟨o, root, held⟩
  · refine parts (Iff.trans ?_ (owner_context mine context).symm)
    obtain ⟨y₁, hy₁, h₁, hh₁, e₁⟩ := P'.has
    have theirs := inside_root P'.inside (referent_context G.run G.values G.rows P'.le ne context hy₁
      (mem_framed.mpr ⟨h₁, hh₁, e₁⟩) P'.referent)
    refine Iff.trans ?_ (theirs d i root).symm
    rcases how with ⟨i', root'⟩ | ⟨q, st₀, g, le, run, _, _, _, _, _, _, a, _, _, _, reaches⟩
    · obtain ⟨rfl, _⟩ := Root.binding.inj (root'.symm.trans root)
      exact owner_context (frame_owner reach look (head_framed frames)) context
    · exact G.named_context le run reaches ne context root
  · have above : ∀ z', z' ≠ [] → IsContext (ms n) z' → z' <+: yt.id → z' <+: act.1 := by
      intro z' _ _ pre
      rw [foundId look'] at pre
      exact Lineage.chain pre mine.under
    have states := inside_root P'.inside ((G.states n (Nat.le_refl _) j act x u P'.le P'.has P'.referent yt
      (List.mem_of_find?_eq_some look') h hh from_).1 above)
    have there : o ∈ yt.reach.holding := states o root
    have log := StrandTrace.logged reach
    obtain ⟨a, ha, oa, ua⟩ := MemberStands.holderUnder reach _ sty (Nat.lt_succ_self _) (List.mem_of_find?_eq_some look)
      active o held
    obtain ⟨b, hb, ob, ub⟩ := MemberStands.holderUnder reach _ yt (Nat.lt_succ_self _)
      (List.mem_of_find?_eq_some look') active' o there
    have one : a.id = b.id := Classical.byContradiction fun apart => heldApart reach a ha b hb apart o oa ob
    rw [foundId look] at ua
    rw [foundId look'] at ub
    exact parts ⟨fun pre => Lineage.chain (one ▸ ua.above log context pre) (ub.pre log),
      fun pre => Lineage.chain (one.symm ▸ ub.above log context pre) (ua.pre log)⟩

end

/-- One step of an execution: where the paths passed for each activation in
use select what was passed, those a call node passed do after it. -/
theorem ArgumentPrefix.step_called {n : Nat} (G : ArgumentPrefix prog c r env e ms (n + 1))
    (siblings : SiblingStep prog c r env e ms n) (old : PathsKept prog c r env e ms n) :
    ∀ act, InUse c env ms (n + 1) act → ActivationPathsKept c env prog r ms (n + 1) act := by
  intro act used
  have less : n ≤ n + 1 := Nat.le_succ _
  have G' := G.before less
  refine Classical.byContradiction fun lost => lost ?_
  intro j s st g gn k gf gb site f b begins lt at₀ node hf hb
  obtain ⟨⟨ch, named, stands⟩, args⟩ :=
    G.passed j lt s st g act gn k gf gb site f.boundary begins at₀ node (boundary_of hf)
  by_cases now : j = n
  · -- The step began the activation.
    subst now
    refine ⟨ch, named, fun w cv x u mem root hu kept => ?_⟩
    obtain ⟨paths, arg⟩ := args x u hu
    obtain ⟨u', hu', still⟩ := stands x paths arg
    obtain rfl := Option.some.inj (hu.symm.trans hu')
    exact still kept
  have lt' : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) now
  have al : FrameStep.Allocated (ms n) act := by
    obtain ⟨y, hy, h, hh, e'⟩ := begins.begun
    exact allocated_along (G.run.started lt) (G.run.reaches lt' less)
      (frame_allocated (G.run.started lt) hy (mem_framed.mpr ⟨h, hh, e'⟩))
  have usedn := used_back G.run used al
  obtain ⟨ch, named, still⟩ := old.called act usedn j s st g gn k gf gb site f b begins lt' at₀ node hf hb
  refine ⟨ch, named, fun w₀ cv x u cover root hu kept => ?_⟩
  have kept₀ : ParamKept (ms n) f.boundary x := kept.before (G'.run.started (Nat.le_refl _))
    (G.run.reaches less (Nat.le_refl _))
  obtain ⟨l, u', res, held, target, sel, pre⟩ := still w₀ cv x u cover root hu kept₀
  obtain ⟨paths, arg⟩ := args x u hu
  have reached : k ∈ reachableVertices gb := by
    obtain ⟨_, _, _, at', reached⟩ :=
      G.laid.began G.paths.selfTail (G.run.before (Nat.le_of_lt lt)) begins.running at₀.site
    obtain ⟨_, _, _, rfl⟩ := at₀.same at'
    exact reached
  have plain := G.paths.passed gn gf gb k site paths (ch x) l at₀.fn at₀.body reached node (argument_mem arg)
    (named x paths arg).1 res
  have formed := G'.formed_at usedn (Nat.le_of_lt lt') begins.running
  by_cases nf : u'.inFrozen = false
  case neg =>
    obtain ⟨held', target', x', sel', pre'⟩ := (G.changes n (Nat.lt_succ_self n)).2.1 act used j s st g gn k gf gb site
      paths (ch x) lt' begins at₀ node (argument_mem arg) (named x paths arg).1 l u' res held target sel
      (Bool.eq_true_of_ne_false nf)
    exact ⟨l, x', res, held', target', sel', prefix_trans pre pre'⟩
  suffices kept : ∀ (l' : Loc T) (step : StepR T) (ts : List (StepR T)) (w : Place),
      ((l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known) → step.readsStorage = true →
      l'.select (r.states gn k).tc (r.val (ms j) g) (g.recalled (ms j).store (ms n).store) g.act
        (g.seenTargets (r.targets (ms j) g)) = some (.one w) →
      Store.KeepsStorage (r.states gn k).tc (g.recalled (ms j).store (ms n).store)
        (g.recalled (ms j).store (ms (n + 1)).store) w by
    obtain ⟨held', target', x', sel', pre'⟩ :=
      location_keeps_ordinary (Bool.and_eq_true_iff.mp formed).2 plain (by rw [rootSel_recall, rootSel_recall]) kept
        held target sel nf
    exact ⟨l, x', res, held', target', sel', prefix_trans pre pre'⟩
  intro l' step ts w' through reads hw
  -- The machine's name for what the path steps through.
  obtain ⟨w, rfl⟩ : ∃ w : Place, w' = w.renamed g.rooted := ⟨w'.renamed g.rooted, (g.naming.place w').symm⟩
  -- What the path steps through holds what was passed, and is of no reference.
  have inside' : Inside u' (w.renamed g.rooted) :=
    inside_location (Bool.and_eq_true_iff.mp formed).2 held target sel through hw nf
  have inside : Inside u w := g.inside (inside'.begins pre)
  have saved := G.names.called_saved G.run begins lt at₀ node
  have free : ∀ q, q ≤ n + 1 → (ms q).store.holdsReference w.root = false := fun q le =>
    inside_root (ok := fun R => (ms q).store.holdsReference R = false) inside
      (G.refs.referents (j + 1) q act x u lt le saved hu)
  have stays : ∀ q, q ≤ n + 1 → (g.recalled (ms j).store (ms q).store).root? (g.rooted w.root) =
      (g.view (ms q).store).root? (g.rooted w.root) :=
    fun q le => recall_other (g.recalls_none (free j (Nat.le_of_lt lt)) (free q le))
  suffices keeps : Store.KeepsStorage (r.states gn k).tc (ms n).store (ms (n + 1)).store w by
    have seen := g.naming.keeps keeps
    rw [← g.view_eq, ← g.view_eq] at seen
    exact keeps_congr seen (stays n less) (stays (n + 1) (Nat.le_refl _))
  rcases (G.changes n (Nat.lt_succ_self n)).1 act w used (.inl ⟨j, s, st, g, gn, k, gf, gb, site, paths, ch x, lt', begins,
    at₀, node, argument_mem arg, (named x paths arg).1, l, l', step, ts, res, held, target, through, reads, hw⟩) with
    keeps | ⟨src, y, sty, fr, rest, taken, source, look, _, frames, holds, how⟩
  · exact keeps gn k
  apply Classical.byContradiction
  intro changed
  have P' : Passing prog r c env ms n (j + 1) act f x u w := by
    refine .called G'.run G'.names begins lt' at₀ node hf ⟨w₀, cv, cover, root⟩ kept₀ hu inside ?_ ?_
    · obtain ⟨v, hv, roots⟩ := select_roots held target sel
      rw [rootSel_recall] at hv
      have old_ := inside_root inside' (roots _ (G.names.view_old G.run G.refs G.rows (Nat.le_of_lt lt) begins.running hv))
      exact fun d i at_ => old_ inside'.ordinary d i ((g.naming.left w.root).trans at_)
    · intro k' root'
      rcases holds with ⟨_, _, other⟩ | ⟨_, other, _⟩ <;>
      · rw [root'] at other
        cases other
  have live : src ≠ .terminate := by
    rcases source with rfl | rfl <;> exact fun h => by cases h
  have concerns : src.concerns = y := by
    rcases source with rfl | rfl <;> rfl
  subst concerns
  have body : f.body ≠ none := by
    rw [hb]
    exact Option.some_ne_none _
  obtain ⟨_, _, mv⟩ := StrandTrace.moves (G'.run.started (Nat.le_refl _)) taken live
  rcases standing G'.run usedn (G'.alone begins lt' at₀ node) live taken look frames with
    from_ | ⟨t, yt, h, look', active', hh, from_, ran, ⟨v, v', apart, both, under, _, pre₁, pre₂⟩ | ⟨z, ne, context, parts⟩⟩
  · exact G.own old P' body used (G.alone begins lt at₀ node) look frames from_ how
  · exact siblings.exclude old P' usedn begins at₀ node hf hb (fun y paths arg => (named y paths arg).1) arg res held target sel
      plain inside' look frames apart both (under.pre (StrandTrace.logged (G'.run.started (Nat.le_refl _)))) taken rfl changed pre₁ pre₂ how
  · refine G'.parted P' look frames (mv.adds.active _ sty rfl look) look' active' hh from_ ran ne context parts holds ?_
    rcases how with own | ⟨q, st₀, g₀, le, run, _, _, names⟩ | ⟨i, st₀, g₀, _, lt₀, begins', _, names⟩
    · exact .inl own
    · exact .inr ⟨q, st₀, g₀, le, run, names⟩
    · exact .inr ⟨i, st₀, g₀, Nat.le_of_lt lt₀, begins'.running, names⟩

/-- The same step keeps what the call that starts the execution passed the
entry. Every activation was begun from the entry's, so no strand steps beside
it, and what the call passed is the caller's, whose activation no step began. -/
theorem ArgumentPrefix.step_entry {n : Nat} (G : ArgumentPrefix prog c r env e ms (n + 1)) (old : PathsKept prog c r env e ms n) :
    EntryCallKeptAt c env prog r e ms (n + 1) := by
  intro used fn f b j at₀
  have less : n ≤ n + 1 := Nat.le_succ _
  have G' := G.before less
  have usedn := used_back G.run used (start_allocated G.run less)
  have M := G.made fn f b at₀
  have start : ms 0 = Machine.start c := G.run.1
  have formedAt : ∀ q, q ≤ n + 1 → InUse c env ms q (startFrame (P := P) c).act →
      heldWellFormed ((Machine.start c : Machine P).store.recall (ms q).store e.act) e.act = true := by
    intro q le here
    obtain ⟨y, hy, h, hh, _⟩ := here
    have ranges := (Bool.and_eq_true_iff.mp (G.formed q le y hy h hh)).2
    rw [h.view_eq, ranges_renamed h.naming] at ranges
    exact recall_formed (FrameReads.roots_nodup (G.run.started le)) (recalled_formed M.selects.1) ranges
  have refers : ∀ x u, rootSel (Machine.start c : Machine P).store (startFrame (P := P) c).act (.refParam x) = some u →
      rootSel (ms 0).store (startFrame (P := P) c).act (.refParam x) = some u := by
    intro x u hu
    rw [start]
    exact hu
  have none_ : ∀ x u, rootSel (Machine.start c : Machine P).store (startFrame (P := P) c).act (.refParam x) = some u →
      ∀ q, q ≤ n + 1 → u.RootsIn fun R => (ms q).store.holdsReference R = false :=
    fun x u hu q le => G.refs.referents 0 q _ x u (Nat.zero_le _) le (G.names.start_saved G.run) (refers x u hu)
  refine ⟨formedAt (n + 1) (Nat.le_refl _) used, fun w₀ cv x u cover root hu => ?_⟩
  obtain ⟨⟨paths, arg⟩, _, still⟩ := (old.entry usedn fn f b at₀).2 w₀ cv x u cover root hu
  have first : u.RootsIn fun R => (Machine.start c : Machine P).store.holdsReference R = false := by
    have h := none_ x u hu 0 (Nat.zero_le _)
    rwa [start] at h
  refine ⟨⟨paths, arg⟩, roots_imp (roots_and first (none_ x u hu (n + 1) (Nat.le_refl _)))
    fun _ h => ⟨recalls_none h.1 h.2, recalls_none h.1 h.2⟩, fun kept => ?_⟩
  have kept₀ : ParamKept (ms n) f.boundary x := kept.before (G'.run.started (Nat.le_refl _))
    (G.run.reaches less (Nat.le_refl _))
  obtain ⟨l, u', res, held, target, sel, pre⟩ := still kept₀
  by_cases nf : u'.inFrozen = false
  case neg =>
    obtain ⟨held', target', x', sel', pre'⟩ := (G.changes n (Nat.lt_succ_self n)).2.2 used paths (e.passed x)
      (argument_mem arg) (M.chosen x paths arg) l u' res held target sel (Bool.eq_true_of_ne_false nf)
    exact ⟨l, x', res, held', target', sel', prefix_trans pre pre'⟩
  suffices kept : ∀ (l' : Loc T) (step : StepR T) (ts : List (StepR T)) (w : Place),
      ((l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known) → step.readsStorage = true →
      l'.select e.state.tc e.val ((Machine.start c : Machine P).store.recall (ms n).store e.act) e.act
        (fun _ => none) = some (.one w) →
      Store.KeepsStorage e.state.tc ((Machine.start c : Machine P).store.recall (ms n).store e.act)
        ((Machine.start c : Machine P).store.recall (ms (n + 1)).store e.act) w by
    obtain ⟨held', target', x', sel', pre'⟩ :=
      location_keeps_ordinary (Bool.and_eq_true_iff.mp (formedAt n less usedn)).2 (M.plain x l res)
        (by rw [rootSel_recall, rootSel_recall]) kept held target sel nf
    exact ⟨l, x', res, held', target', sel', prefix_trans pre pre'⟩
  intro l' step ts w through reads hw
  have inside : Inside u w := (inside_location (Bool.and_eq_true_iff.mp (formedAt n less usedn)).2 held target sel
    through hw nf).begins pre
  have free : ∀ q, q ≤ n + 1 → (ms q).store.holdsReference w.root = false := fun q le =>
    inside_root (ok := fun R => (ms q).store.holdsReference R = false) inside (none_ x u hu q le)
  have before : (Machine.start c : Machine P).store.holdsReference w.root = false :=
    inside_root (ok := fun R => (Machine.start c : Machine P).store.holdsReference R = false) inside first
  have stays : ∀ q, q ≤ n + 1 →
      ((Machine.start c : Machine P).store.recall (ms q).store e.act).root? w.root = (ms q).store.root? w.root :=
    fun q le => recall_other (recalls_none before (free q le))
  suffices keeps : Store.KeepsStorage e.state.tc (ms n).store (ms (n + 1)).store w from
    keeps_congr keeps (stays n less) (stays (n + 1) (Nat.le_refl _))
  rcases (G.changes n (Nat.lt_succ_self n)).1 _ w used (.inr ⟨rfl, paths, e.passed x, argument_mem arg,
    M.chosen x paths arg, l, l', step, ts, res, held, target, through, reads, hw⟩) with
    keeps | ⟨src, y, sty, fr, rest, taken, _, look, _, frames, holds, how⟩
  · rw [← M.cells]
    exact keeps fn j
  exfalso
  have P' : Passing prog r c env ms n 0 (startFrame (P := P) c).act f x u w :=
    { le := Nat.zero_le _
      has := start_has G.run
      known := fun _ _ le began => by
        obtain ⟨f', b', _, at'⟩ := began.entry G'.run rfl le
        obtain ⟨rfl, _⟩ := at₀.same at'
        exact at₀.fn
      after := fun _ _ _ _ _ => Nat.zero_le _
      cover := ⟨w₀, cv, cover, root⟩
      kept := kept₀
      referent := refers x u hu
      inside := inside
      old := fun d i at_ from_ => lends_not_begun (inside_root inside (start_lends hu) d i at_) from_
      const := by
        intro k' root'
        rcases holds with ⟨_, _, other⟩ | ⟨_, other, _⟩ <;>
        · rw [root'] at other
          cases other
      saved := G.names.start_saved G.run
      own := fun _ _ _ _ y le run same => G'.names.first G'.run le run same y
      within := fun t _ _ _ y le run _ => by
        obtain ⟨hst, hg⟩ := running_mem run
        obtain ⟨t', le', y', hy', o, ho, act, _⟩ := (G'.names.homes t le _ hst _ hg y).origin (Nat.le_refl t) hst hg
        obtain ⟨_, _, began⟩ := (G'.laid.frames_known G'.paths.selfTail G'.run t' (Nat.le_trans le' le) y' hy').1 o ho
        rw [← act]
        exact began.from_entry.mono (Nat.le_trans le' le) }
  have body : f.body ≠ none := by
    rw [at₀.body]
    exact Option.some_ne_none _
  obtain ⟨_, _, began⟩ := (G'.laid.frames_known G'.paths.selfTail G'.run n (Nat.le_refl _) sty
    (List.mem_of_find?_eq_some look)).1 fr (by rw [frames]; exact List.mem_cons_self)
  refine G.own old P' body used (fun _ twin => ?_) look frames began.from_entry how
  obtain ⟨_, _, _, _, _, lt, begins, _⟩ := twin
  exact begun_not_first G.run begins lt rfl

/-- One step of an execution: where the paths passed for each activation in
use select what was passed, they do after it. -/
theorem ArgumentPrefix.step {n : Nat} (G : ArgumentPrefix prog c r env e ms (n + 1))
    (siblings : SiblingStep prog c r env e ms n) (old : PathsKept prog c r env e ms n) :
    PathsKept prog c r env e ms (n + 1) :=
  ⟨G.step_called siblings old, G.step_entry old⟩

theorem ArgumentPrefix.kept (G : ArgumentPrefix prog c r env e ms p)
    (siblings : ∀ n, n < p → SiblingStep prog c r env e ms n) : PathsKept prog c r env e ms p := by
  induction p with
  | zero =>
    refine ⟨fun _ _ j _ _ _ _ _ _ _ _ _ _ _ lt => absurd lt (Nat.not_lt_zero j), fun _ fn f b _ at₀ => ?_⟩
    rw [G.run.1]
    obtain ⟨formed, selects⟩ := (G.made fn f b at₀).selects
    refine ⟨formed, fun w cv x u cover root hu => ?_⟩
    obtain ⟨arg, roots, still⟩ := selects w cv x u cover root hu
    exact ⟨arg, roots, fun _ => still trivial⟩
  | succ n ih =>
    exact G.step (siblings n (Nat.lt_succ_self _)) (ih (G.before (Nat.le_succ n))
      (fun i lt => siblings i (Nat.lt_succ_of_lt lt)))

theorem ArgumentPrefix.select_at (G : ArgumentPrefix prog c r env e ms p)
    (siblings : ∀ n, n < p → SiblingStep prog c r env e ms n) {q : Nat} (le : q ≤ p) :
    ArgumentsStillSelectAt c env prog r e ms q :=
  (G.before le).select ((G.before le).kept fun n lt => siblings n (Nat.lt_of_lt_of_le lt le))

#print axioms ArgumentPrefix.select_at

end

/-! ## Where each frame reads its own activation -/

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {e : EntryCall T} {ms : Nat → Machine P} {p n : Nat} {J : Judges Q} {R : RunReading P Q T}

/-- The premises of `ArgumentsStillSelect` at turn `p` of an execution. -/
structure Given (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (ms : Nat → Machine P) (p : Nat) : Prop extends ArgumentPrefix prog c r env e ms p where
  launched : ¬ NoneTaken (ms p) → ∀ j st g members cells next, j < p → AtSite c (ms j) st g members cells next →
    env.overlap g.origin ((ms j).counts g.origin).sites = true →
    stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) → (R.views g.point).permits J = true
  runs : ¬ NoneTaken (ms p) → RunsRead c env prog r J R ms p

theorem _root_.Kernel.RunsRead.before (h : RunsRead c env prog r J R ms p) {q : Nat} (le : q ≤ p) :
    RunsRead c env prog r J R ms q where
  viewed j lt := h.viewed j (Nat.lt_of_lt_of_le lt le)
  separates j s st g members cells next lt := h.separates j s st g members cells next (Nat.lt_of_lt_of_le lt le)
  judged j lt := h.judged j (Nat.lt_of_lt_of_le lt le)
  listed j t s₀ s st₀ st g fr y key fn i f b x z l begins less upto :=
    h.listed j t s₀ s st₀ st g fr y key fn i f b x z l { begins with lt := Nat.lt_of_lt_of_le begins.lt le } less
      (Nat.le_trans upto le)
  calls j t s₀ s st₀ st g fr y key act fn i f b begins lt :=
    h.calls j t s₀ s st₀ st g fr y key act fn i f b { begins with lt := Nat.lt_of_lt_of_le begins.lt le }
      (Nat.lt_of_lt_of_le lt le)
  waits j t s₀ s st₀ st g fr y key act fn i f callee b site begins lt :=
    h.waits j t s₀ s st₀ st g fr y key act fn i f callee b site
      { begins with lt := Nat.lt_of_lt_of_le begins.lt le } (Nat.lt_of_lt_of_le lt le)
  opens := h.opens
  passes j t s₀ s st₀ st g fr y key fn i f b x a begins upto :=
    h.passes j t s₀ s st₀ st g fr y key fn i f b x a { begins with lt := Nat.lt_of_lt_of_le begins.lt le }
      (Nat.le_trans upto le)

/-- A member of a run whose permission was taken is still listed at a later
turn, so none began before one that lists none. -/
theorem none_began {n : Nat} (run : RunTo c env ms n) (ordered : NoneTaken (ms n)) {j : Nat} {s : StrandId} {st : Strand P}
    {g : Frame P} {y : StrandId} {key : MemberKey} (h : MemberBegins c env ms n j s st g y key) : False := by
  have no := ordered _ (members_of_reaches (run.started h.lt) (run.reaches h.lt (Nat.le_refl _)) h.listed)
  exact Bool.noConfusion (no.symm.trans h.taken)

/-- What a member calls has no state open. -/
theorem Given.shut (G : Given prog c r J R env e ms p) : CalleesOpenNoStateAt c env r ms p := by
  by_cases ordered : NoneTaken (ms p)
  · intro j t s₀ s st₀ st g fr y key fn i a began
    exact (none_began G.run ordered began).elim
  exact calleesOpenNoState G.laid G.paths.selfTail G.run (G.launched ordered) (G.runs ordered)

theorem Given.before (G : Given prog c r J R env e ms p) {q : Nat} (le : q ≤ p) : Given prog c r J R env e ms q := by
  have persist : ¬ NoneTaken (ms q) → ¬ NoneTaken (ms p) := fun taken ordered => taken fun x hx =>
    ordered x (members_of_reaches (G.run.started le) (G.run.reaches le (Nat.le_refl _)) hx)
  exact {
    toArgumentPrefix := G.toArgumentPrefix.before le
    launched := fun taken j st g members cells next lt => G.launched (persist taken) j st g members cells next (Nat.lt_of_lt_of_le lt le)
    runs := fun taken => (G.runs (persist taken)).before le }

theorem Given.beside (G : Given prog c r J R env e ms n) : SiblingStep prog c r env e ms n := by
  have shut : DescendantStatesAt c env prog r ms n := by
    intro j t s₀ s st₀ st g₀ g y key fn i f b x o begins le run below ne node _ _
    exact G.shut j t s₀ s st₀ st g₀ g y key fn i o begins le run below ne node.site
  have passes : MembersPassNoStateAt c env prog r ms n := by
    by_cases ordered : NoneTaken (ms n)
    · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins => (none_began G.run ordered begins).elim
    · exact (G.runs ordered).passes
  apply G.toArgumentPrefix.beside shut passes
  intro H j st g members cells next v v' key key' L R' ne held left right w _ _ _ _ nf _ _ _ _ writes steps
  have taken : ¬ NoneTaken (ms n) := fun ordered => none_began G.run ordered L.begins
  exact H.members_apart G.rows (G.runs taken) L R' ne
    (G.launched taken _ _ _ _ _ _ L.begins.lt L.site L.choice L.begins.begins.step) held left right nf writes steps

theorem Given.step {n : Nat} (G : Given prog c r J R env e ms (n + 1)) (old : PathsKept prog c r env e ms n) :
    PathsKept prog c r env e ms (n + 1) :=
  G.toArgumentPrefix.step (G.before (Nat.le_succ n)).beside old

theorem Given.kept (G : Given prog c r J R env e ms p) : PathsKept prog c r env e ms p :=
  G.toArgumentPrefix.kept fun _ lt => (G.before (Nat.le_of_lt lt)).beside

/-- What a step makes of what `ArgumentsStillSelect` concludes: where the
paths of each activation in use select what was passed at a turn, they do at
the next, and so does all of `ArgumentsStillSelectAt`. -/
theorem Given.next {n : Nat} (G : Given prog c r J R env e ms (n + 1)) (old : PathsKept prog c r env e ms n) :
    PathsKept prog c r env e ms (n + 1) ∧ ArgumentsStillSelectAt c env prog r e ms (n + 1) :=
  ⟨G.step old, G.select (G.step old)⟩

/-- Row conclusions at a single turn before any overlap has been taken. -/
structure RowsAt (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (m : Machine P) : Prop where
  apart : RowApartHoldsAt c env prog r m
  ranges : RowRangesApartHoldsAt c env prog r m
  own : OwnEntriesApartHoldsAt c env prog r m

theorem RowsAt.answer {m : Machine P} (h : RowsAt c env prog r m) {s : StrandId} {st : Strand P}
    {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {a b : RPlace T}
    (run : RunningFrame c env m s st fr) (site : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f)
    (yes : rowApart f.boundary (r.states fn i) a b = true) :
    (Query.apart a b).answerHolds (r.states fn i).tc (r.val m fr) m.store fr.act = true :=
  rowAnswer (h.apart s st fr fn i f run site hf) (fun _ _ _ _ => ⟨trivial, trivial⟩) yes

theorem Given.rowsAt (G : Given prog c r J R env e ms p) (selected : ArgumentsStillSelectAt c env prog r e ms p)
    (ordered : NoneTaken (ms p)) : RowsAt c env prog r (ms p) := by
  have H : Setting prog c r env e ms p :=
    ⟨G.run, G.laid, G.consts, G.paths, G.cells, G.nodes, G.answers, G.made, selected, G.names⟩
  exact ⟨H.rows.all ordered, H.ranges ordered, ownEntriesApart H⟩

theorem Given.initialRows (G : Given prog c r J R env e ms 0) (ordered : NoneTaken (ms 0)) :
    PathsKept prog c r env e ms 0 ∧ RowsAt c env prog r (ms 0) :=
  ⟨G.kept, G.rowsAt (G.select G.kept) ordered⟩

theorem Given.nextRows {n : Nat} (G : Given prog c r J R env e ms (n + 1)) (old : PathsKept prog c r env e ms n)
    (ordered : NoneTaken (ms (n + 1))) :
    PathsKept prog c r env e ms (n + 1) ∧ RowsAt c env prog r (ms (n + 1)) :=
  let ⟨kept, selected⟩ := G.next old
  ⟨kept, G.rowsAt selected ordered⟩

/-- A step under one member of an overlapped run keeps the paths passed for an
activation under another, at any depth: `SiblingsKeepArguments` holds of an
execution whose runs the judges permitted (`Given.launched`) and whose views
list what their members do (`Given.runs`). -/
theorem siblingsKeepArguments (G : Given prog c r J R env e ms p) : SiblingsKeepArguments c env prog r ms p :=
  fun _ _ _ _ _ _ act lt _ _ _ _ _ _ _ _ _ _ used _ => (G.before lt).kept.called act used

end

theorem argumentsStillSelect : ArgumentsStillSelect := by
  intro T K C P Q _ _ _ _ prog c r env e J R ms p accepted realized structural members supplied consts paths cells
    written values made run rows refs permitted runs passed states changes formed nodes answers
  have launched : ∀ j st g members cells next, j < p → AtSite c (ms j) st g members cells next →
      env.overlap g.origin ((ms j).counts g.origin).sites = true →
      stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) → (R.views g.point).permits J = true := by
    intro j st g members cells next lt site choice step
    have ok := permitted g.origin _ choice
    rwa [launch_view run site step lt] at ok
  have G : Given prog c r J R env e ms p :=
    { laid := ⟨accepted, realized.1, structural, members, supplied⟩, consts, paths, cells, written, values, made,
      run, rows, refs, launched := fun _ => launched, runs := fun _ => runs, passed := passedOn run passed, states, changes, formed,
      nodes := fun i le =>
        let h := nodes _ (run.reaches le (Nat.le_refl _))
        ⟨positionsOn run le h.1, h.2⟩
      answers := judgmentsOn run answers
      names := .own }
  exact G.select G.kept

end CallProof
end Kernel
