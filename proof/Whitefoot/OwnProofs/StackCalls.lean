module

public import Whitefoot.OwnProofs.CallEntry
public import Whitefoot.OwnProofs.ExitFrames
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.Narrowing
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.StartStore
public import Whitefoot.OwnProofs.StateRuns
public import Whitefoot.OwnProofs.Waiting

/-!
# The call each frame of a stack remembers

Each frame of each strand of a reached machine remembers the row that called it
(`StackBelow`). A place a strand's first frame may write through a reference
lies in the storage of the entry's caller or at a constant or frozen root, and
in either case under a place the start gives the entry's row to write
(`StartOrigin`). A place any other frame may write has such an origin or lies
in a binding or an open state of a frame below (`writesOrigin`). This says what
a row covers and nothing of what the machine admits.

Where the entry's arguments permit each write of its row (`EntryArguments`),
the first frame writes only in the caller's storage (`StackBelow.first`), so no
frame writes a place rooted at a named constant (`writesNotConstant`) or in a
frozen value (`writesNotFrozen`). None of this asks the program to be
sequential.
-/

@[expose] public section


namespace Kernel

variable {C P Ty : Type}

/-! ## The call saved below each frame

Several nodes may have the same successor. Remember the actual calling
row, its destination and its resume point. Execution can change the
callee's current point while preserving its function. No agreement hypothesis about that earlier row is needed.
The fact is an instance of the induction over a run in `FrameSteps.lean`, so
it holds of the frames of every strand. -/

section
variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m N : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {u v : Store} {t t' : History} {es : List RowEvent}

/-- The row that called a frame saves the frame's destinations and the point
where the frame below it waits. Each reference an entry binding of that
caller holds is as `entries` says, from the store where that row started. A
strand's first frame saves nothing, and of what its function may write
through a reference `first` holds. -/
def CalledBy (R : SeqRun C P Ty) (entries : Store → ActId → Prop) (first : Prop) (fn : Option Nat)
    (dests : List Place) : List (Frame P) → Prop
  | [] => dests = [] ∧ first
  | g :: _ =>
    ∃ m s st f store evs entry args,
      R.Reached m ∧ R.Running m s st f ∧ f.act = g.act ∧
      R.result m st f = .ok store evs (.call entry args dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = fn ∧ entries m.store g.act

/-- Each reference an entry binding of `a` holds, with its last record, is one
the binding held in `s`. -/
def EntriesRecorded (u : Store) (t : History) (s : Store) (a : ActId) : Prop :=
  ∀ x k ts support r, lastBind t (.binding a (entryName x)) = some (k, ts, support) →
    ExitHistory.RootPoints u a (entryName x) r →
    ∃ w, s.root? (.binding a (entryName x)) = some w ∧ w.targets = some ts ∧ w.support = support

theorem CalledBy.mono {p q : Store → ActId → Prop} {k l : Prop} {fn : Option Nat} {dests : List Place}
    {rest : List (Frame P)} (h : CalledBy R p k fn dests rest) (weaken : ∀ g ∈ rest, ∀ s, p s g.act → q s g.act)
    (first : rest = [] → k → l) : CalledBy R q l fn dests rest := by
  cases rest with
  | nil => exact ⟨h.1, first rfl h.2⟩
  | cons g gs =>
    obtain ⟨m, s, st, f, store, evs, entry, args, reach, run, act, res, callee, entries⟩ := h
    exact ⟨m, s, st, f, store, evs, entry, args, reach, run, act, res, callee,
      weaken g List.mem_cons_self _ entries⟩

theorem EntriesRecorded.keep {s : Store} {a : ActId} (h : EntriesRecorded u t s a)
    (hk : FrameSteps.Holds u t v t' a) : EntriesRecorded v t' s a := by
  intro x k ts support r last points
  obtain ⟨selects, quiet⟩ := hk
  exact h x k ts support r ((quiet _).symm.trans last) (selects _ _ points)

omit [Code C P] [DecidableEq Ty] in
private theorem held_eq {v w : Held} {ts : List Place} (hv : v.targets = some ts) (hw : w.targets = some ts)
    (same : v.support = w.support) : v = w := by
  cases v <;> cases w <;> simp_all [Held.targets, Held.support, Held.base, Held.selectors]
  exact List.singleton_inj.mp (hv.trans hw.symm)

/-! ### What a strand's first frame may write

A function a start names takes only values, so its row has no entry. The
entry's function may write through a reference, and what it is passed reaches
its caller's bindings, named constants and frozen values: no reference of a
start reaches a state (`EntryStart.admits`). A self transfer passes the next
activation nothing wider. -/

omit [DecidableEq Ty] in
private theorem writeEntry_held {b : Body Ty} {a : ActId} {q : Place} (hq : q ∈ writeEntryPlaces u b a) :
    ∃ e ∈ b.row, e.cat = .writes ∧ ∃ w, u.root? (.binding a (entryName e.path.param)) = some w ∧
      q ∈ heldRowPlaces e.path (some w) := by
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hq
  by_cases hw : e.cat = .writes
  · simp only [hw, beq_self_eq_true, ↓reduceIte] at hm
    cases get : u.root? (.binding a (entryName e.path.param)) with
    | none =>
      rw [get] at hm
      simp [heldRowPlaces, rowSels_none] at hm
    | some w =>
      rw [get] at hm
      exact ⟨e, he, hw, w, get, hm⟩
  · simp [hw] at hm

/-- The place lies in a binding of the entry's caller, and `a` is an
activation of the root context. -/
def Lent (R : SeqRun C P Ty) (a : ActId) (q : Place) : Prop :=
  R.order.home a.1 = [] ∧ ∃ x, q.root = .binding ([], 0) x ∧ CallerAct R ([], 0)

omit [Code C P] [DecidableEq Ty] in
private theorem original_lookup {name : String} {h : Held} :
    ∀ {args : List (String × Held)}, (args.map Prod.fst).Nodup → (name, h) ∈ args →
      args.lookup name = some h
  | [], _, mem => by cases mem
  | (y, v) :: rest, names, mem => by
    rw [List.map_cons, List.nodup_cons] at names
    rcases List.mem_cons.mp mem with same | tail
    · cases same
      simp [List.lookup]
    have ne : name ≠ y := by
      intro eq
      subst y
      exact names.1 (List.mem_map.mpr ⟨_, tail, rfl⟩)
    simp only [List.lookup, beq_eq_false_iff_ne.mpr ne]
    exact original_lookup names.2 tail

omit [Code C P] [DecidableEq Ty] in
/-- A physical member of the original argument's write is listed even
when the argument has other, empty projections. -/
theorem entryWrite_of_arg {start : EntryStart} {b : Body Ty} {e : RowEntry} {v : Held} {q : Place}
    (formed : start.Formed) (mem : e ∈ b.row) (writes : e.cat = .writes)
    (arg : (e.path.param, v) ∈ start.args) (selected : q ∈ heldRowPlaces e.path (some v)) :
    q ∈ startWrites b start := by
  unfold startWrites
  refine List.mem_flatMap.mpr ⟨e, mem, ?_⟩
  simp only [writes, beq_self_eq_true, ↓reduceIte, original_lookup formed.args arg]
  exact selected

/-- The physical write keeps its original covering member through a
self-tail transfer, even when the new activation's selection is narrower. -/
def LentPart (R : SeqRun C P Ty) (a : ActId) (p : Place) : Prop :=
  Lent R a p ∧ ∀ b, R.prog[0]? = some b →
    ∃ w ∈ startWrites b (Code.entryStart R.code), w.covers p = true

/-- Where a place the function of a strand's first frame may write through a
reference comes from: the entry's caller, or a constant or frozen root. It
keeps its covering member of the places the start gives the entry's row to
write (`startWrites`). -/
def StartOrigin (R : SeqRun C P Ty) (a : ActId) (p : Place) : Prop :=
  (Lent R a p ∨ (∃ x, p.root = .constant x) ∨ ∃ o, p.root = .frozen o) ∧
    ∀ b, R.prog[0]? = some b → ∃ w ∈ startWrites b (Code.entryStart R.code), w.covers p = true

omit [DecidableEq Ty] in
theorem StartOrigin.below {a a' : ActId} {p q : Place} (h : StartOrigin R a p)
    (home : R.order.home a'.1 = R.order.home a.1) (cover : p.covers q = true) :
    StartOrigin R a' q := by
  obtain ⟨origin, part⟩ := h
  have same := (ov_covers_iff.mp cover).1
  refine ⟨?_, ?_⟩
  · rcases origin with ⟨id, x, root, lent⟩ | ⟨x, root⟩ | ⟨o, root⟩
    · exact .inl ⟨home.trans id, x, same.trans root, lent⟩
    · exact .inr (.inl ⟨x, same.trans root⟩)
    · exact .inr (.inr ⟨o, same.trans root⟩)
  · intro b body
    obtain ⟨w, mem, over⟩ := part b body
    exact ⟨w, mem, ov_covers_trans over cover⟩

omit [Code C P] [DecidableEq Ty] in
/-- A place the start gives the entry's row to write is selected by an entry of
the row from one argument, which the start passes for the formal parameter and
again for its saved copy. -/
theorem startWrite_source {prog : OwnProgram Ty} {start : EntryStart} {b : Body Ty} {w : Place}
    (formed : start.Formed) (names : start.args.map Prod.fst = b.boundNames)
    (copies : entriesPaired b start.args = true) (rows : rowsOnRefParams prog = true) (body : b ∈ prog)
    (mem : w ∈ startWrites b start) :
    ∃ e ∈ b.row, e.cat = .writes ∧ ∃ t v, (e.path.param, t, BindMode.ref) ∈ b.params ∧
      (e.path.param, v) ∈ start.args ∧ (entryName e.path.param, v) ∈ start.args ∧
      w ∈ heldRowPlaces e.path (some v) := by
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp mem
  by_cases hw : e.cat = .writes
  · simp only [hw, beq_self_eq_true, ↓reduceIte] at hm
    obtain ⟨t, param⟩ := rowParameter rows body he
    obtain ⟨v, arg, copy, _⟩ := entry_pair names copies param
    rw [original_lookup formed.args arg] at hm
    exact ⟨e, he, hw, t, v, param, arg, copy, hm⟩
  · simp [hw] at hm

omit [DecidableEq Ty] in
/-- The machine starts with each such place among those the entry's row writes. -/
theorem startWrite_held {prog : OwnProgram Ty} {c : C} {b : Body Ty} {w : Place}
    (names : (Code.entryStart (P := P) c).args.map Prod.fst = b.boundNames)
    (copies : entriesPaired b (Code.entryStart (P := P) c).args = true) (rows : rowsOnRefParams prog = true)
    (body : b ∈ prog) (mem : w ∈ startWrites b (Code.entryStart (P := P) c)) :
    w ∈ writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart (P := P) c).act := by
  obtain ⟨e, he, hw, _, v, _, _, copy, places⟩ :=
    startWrite_source (Code.entryStart_formed c) names copies rows body mem
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  simp only [hw, beq_self_eq_true, ↓reduceIte]
  rw [Machine.start_root?_of_holds (P := P) (c := c) (record := true) (.arg copy)]
  exact places

/-- Where the entry's arguments permit each write of its row, the origin is
the caller's storage: the covering member lies at the same root. -/
theorem StartOrigin.lent {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (real : R.RealizesOn on over) {i : Nat} {b' : Body Ty} (some_ : R.prog[i]? = some b') {a : ActId} {p : Place}
    (h : StartOrigin R a p) : LentPart R a p := by
  refine ⟨?_, h.2⟩
  rcases h.1 with lent | fixed
  · exact lent
  exfalso
  have lt : 0 < R.prog.length := Nat.lt_of_le_of_lt (Nat.zero_le i) (List.getElem?_eq_some_iff.mp some_).1
  have body : R.prog[0]? = some R.prog[0] := List.getElem?_eq_getElem lt
  obtain ⟨w, mem, cover⟩ := h.2 _ body
  have args := (StartState.realized real).args _ body
  have rows : rowsOnRefParams R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp real.2.1).2).1
  have held := startWrite_held (P := P) args.names args.copies rows (List.mem_of_getElem? body) mem
  have same := (ov_covers_iff.mp cover).1
  rcases fixed with ⟨x, root⟩ | ⟨o, root⟩
  · exact args.constants w held x (same.symm.trans root)
  · exact args.unfrozen w held o (same.symm.trans root)

/-- Binding `n` of activation `a` holds a reference, and `w` is the one its
last record names. -/
def LastRef (u : Store) (t : History) (a : ActId) (n : String) (w : Held) : Prop :=
  (∃ k ts, lastBind t (.binding a n) = some (k, ts, w.support) ∧ w.targets = some ts) ∧
    ∃ r, ExitHistory.RootPoints u a n r

theorem LastRef.back {a : ActId} {n : String} {w : Held} (hk : FrameSteps.Holds u t v t' a)
    (h : LastRef v t' a n w) : LastRef u t a n w := by
  obtain ⟨⟨k, ts, last, targets⟩, r, points⟩ := h
  exact ⟨⟨k, ts, (hk.2 n).symm.trans last, targets⟩, r, hk.1 n r points⟩

theorem LastRef.held (logged : ExitHistory.Logged u t) {a : ActId} {n : String} {w : Held}
    (h : LastRef u t a n w) : u.root? (.binding a n) = some w := by
  obtain ⟨⟨k, ts, last, targets⟩, r, w', ts', get, targets', _⟩ := h
  obtain ⟨_, _, last', _⟩ := logged _ w' ts' get targets'
  rw [last] at last'
  simp only [Option.some.injEq, Prod.mk.injEq] at last'
  obtain ⟨_, rfl, support⟩ := last'
  rw [held_eq targets targets' support]
  exact get

private theorem lastRef_of (logged : ExitHistory.Logged u t) {a : ActId} {n : String} {w : Held} {path : RowPath}
    {q : Place} (get : u.root? (.binding a n) = some w) (hq : q ∈ heldRowPlaces path (some w)) :
    LastRef u t a n w := by
  obtain ⟨x, hx, _⟩ := heldRowPlaces_target hq
  cases targets : w.targets with
  | none => simp [targets] at hx
  | some ts =>
    obtain ⟨k, _, last, _⟩ := logged _ w ts get targets
    exact ⟨⟨k, ts, last, targets⟩, x.root, w, ts, get, targets, .inl (.inl ⟨x, by simpa [targets] using hx, rfl⟩)⟩

/-- Each place the row of function `fn` may write in activation `a` has an
origin at the start. -/
def WritesFrom (R : SeqRun C P Ty) (u : Store) (a : ActId) (fn : Option Nat) : Prop :=
  ∀ i b, fn = some i → R.prog[i]? = some b → ∀ q ∈ writeEntryPlaces u b a, StartOrigin R a q

/-- Each such place is one of the entry's caller. -/
def WritesLent (R : SeqRun C P Ty) (u : Store) (a : ActId) (fn : Option Nat) : Prop :=
  ∀ i b, fn = some i → R.prog[i]? = some b → ∀ q ∈ writeEntryPlaces u b a, LentPart R a q

/-- The same, read from the records of the references. -/
def WritesRecorded (R : SeqRun C P Ty) (u : Store) (t : History) (a : ActId) (fn : Option Nat) : Prop :=
  ∀ i b, fn = some i → R.prog[i]? = some b → ∀ e ∈ b.row, e.cat = .writes →
    ∀ w, LastRef u t a (entryName e.path.param) w → ∀ q ∈ heldRowPlaces e.path (some w), StartOrigin R a q

omit [DecidableEq Ty] in
theorem WritesRecorded.keep {a : ActId} {fn : Option Nat} (h : WritesRecorded R u t a fn)
    (hk : FrameSteps.Holds u t v t' a) : WritesRecorded R v t' a fn :=
  fun i b eq body e he hw w bound => h i b eq body e he hw w (bound.back hk)

omit [DecidableEq Ty] in
theorem WritesRecorded.origin (logged : ExitHistory.Logged u t) {a : ActId} {fn : Option Nat}
    (h : WritesRecorded R u t a fn) : WritesFrom R u a fn := by
  intro i b eq body q hq
  obtain ⟨e, he, hw, w, get, places⟩ := writeEntry_held hq
  exact h i b eq body e he hw w (lastRef_of logged get places) q places

omit [DecidableEq Ty] in
theorem WritesFrom.recorded (logged : ExitHistory.Logged u t) {a : ActId} {fn : Option Nat}
    (h : WritesFrom R u a fn) : WritesRecorded R u t a fn := by
  intro i b eq body e he hw w bound q hq
  refine h i b eq body q (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
  simp only [hw, beq_self_eq_true, ↓reduceIte]
  rw [bound.held logged]
  exact hq

/-- What the calls of a run keep of a frame in activation `a`, of function
`fn`, over the frames `rest`. -/
def Saved (R : SeqRun C P Ty) (u : Store) (t : History) (a : ActId) (fn : Option Nat)
    (dests : List Place) (rest : List (Frame P)) : Prop :=
  CalledBy R (EntriesRecorded u t) (WritesRecorded R u t a fn) fn dests rest

theorem Saved.keep {a : ActId} {fn : Option Nat} {dests : List Place} {rest : List (Frame P)}
    (h : Saved R u t a fn dests rest) (own : FrameSteps.Holds u t v t' a)
    (hk : ∀ g ∈ rest, FrameSteps.Holds u t v t' g.act) : Saved R v t' a fn dests rest :=
  CalledBy.mono h (fun g hg _ old => old.keep (hk g hg)) fun _ old => old.keep own

/-- The last record of a binding that holds a reference is that reference's. -/
theorem EntriesRecorded.held (logged : ExitHistory.Logged u t) {s : Store} {a : ActId}
    (h : EntriesRecorded u t s a) : CallScope.EntriesFrom s u a := by
  intro x w ts hr ht
  obtain ⟨k, _, last, _⟩ := logged _ w ts hr ht
  obtain ⟨r, selects⟩ : ∃ r, ExitHistory.Selects ts w.base r := by
    cases w with
    | owned => cases ht
    | ref q =>
      cases ht
      exact ⟨q.root, .inl ⟨q, List.mem_singleton_self q, rfl⟩⟩
    | range b => exact ⟨b.root, .inr ⟨b, rfl, rfl⟩⟩
  obtain ⟨w', hw', targets, support⟩ := h x k ts w.support r last ⟨w, ts, hr, ht, .inl selects⟩
  rw [held_eq ht targets support.symm]
  exact hw'

/-- A row of a source node goes on in its function. -/
private theorem row_stays {ctl : Control P} (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) :
    (∃ fn j, ∃ node : Node Ty, R.nodeOf f.point = some (fn, j) ∧ Strands.ControlStays R.nodeOf fn node ctl) ∨
      R.SuppliedRow m st f := by
  rcases running_cases reach.1 run with ⟨fn, j, point, hz⟩ | library
  rotate_left
  · exact .inr library
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, _, hn, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  exact .inl ⟨fn, j, node, point,
    Strands.controlMatches_stays (cx := ctxAt R.tc (R.pr fn) b j) hn acts.2⟩

private theorem called_lands {h : List ObjId} {callers : List (Frame P)} {ctl : Control P} {fn j : Nat}
    {node : Node Ty} (point : R.nodeOf f.point = some (fn, j))
    (stays : Strands.ControlStays R.nodeOf fn node ctl)
    (base : Saved R u t f.act ((R.nodeOf f.point).map Prod.fst) f.dests callers) :
    FrameSteps.Lands
      (fun u t _ g rest => Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest)
      (fun u t _ g rest => Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest)
      u t h f callers ctl := by
  have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) →
      Saved R u t f.act ((R.nodeOf n).map Prod.fst) f.dests callers := by
    rintro n ⟨k, hk⟩
    rw [point] at base
    rw [hk]
    exact base
  cases ctl
  case goto n => exact go n stays
  case scopeExit n => exact go n stays
  case call n => exact go n stays.2
  case ret => exact True.intro
  case tail => exact True.intro
  case create kind walk value dest n => exact go n stays
  case start n _ => exact go n stays
  case join n =>
    obtain ⟨k, hk, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case joinOne n =>
    obtain ⟨k, hk, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case share n => exact go n stays
  case close n => exact go n stays
  case atomicBegin n =>
    obtain ⟨⟨k, hk, _⟩, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case atomicEnd n => exact go n stays
  case input n => exact go n stays
  case host n => exact go n stays
  case endExecution => exact True.intro
  all_goals exact stays.elim

/-- A call leaves the caller's entry bindings with the references its row
started with. -/
private theorem call_entries_recorded {entry n : P} {args : List (String × Held)} {dests : List Place}
    (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.call entry args dests n)) (after : R.ReachedOver False R.SourceFacts N)
    (store : N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args) :
    EntriesRecorded N.store N.trace m.store f.act := by
  rintro x k ts support r last ⟨w, us, get, ht, _⟩
  obtain ⟨_, _, last', _⟩ := ExitHistory.recordedAt after _ w us get ht
  rw [last] at last'
  simp only [Option.some.injEq, Prod.mk.injEq] at last'
  obtain ⟨_, rfl, rfl⟩ := last'
  have ne : f.act ≠ (f.origin, (m.counts f.origin).acts) := by
    intro eq
    have lt := (StateRuns.top_frame reach run).2.1
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  refine ⟨w, ?_, ht, rfl⟩
  rw [store] at get
  exact CallScope.EntriesFrom.row reach run res _ x w _ (CallScope.EntriesFrom.bind ne args x w _ get ht) ht

/-- The function a start names takes only values [WAIT-2]. -/
private theorem start_values {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.start entry args dest n walk)) :
    ∀ i b, (R.nodeOf entry).map Prod.fst = some i → R.prog[i]? = some b →
      ∀ x ty, (x, ty, BindMode.ref) ∉ b.params := by
  obtain ⟨fn, j, _, hz⟩ := source_of_control reach.1 run res rfl
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b₀, body, _, hn, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  unfold controlMatches at control
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b₀ j) a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  simp only [Bool.and_eq_true] at control
  have last := control.2
  split at last
  · rename_i callee _ _ he
    simp only [Bool.and_eq_true] at last
    intro i b eq found x ty mem
    rw [beq_iff_eq.mp last.1.1.1] at eq
    obtain rfl : callee = i := Option.some.inj eq
    have typed := typed_last_event reach.1.2.2.2.1 body hn he
    simp only [evTyped, found, Bool.and_eq_true] at typed
    have own := List.all_eq_true.mp typed.1.2 _ mem
    have ne : (BindMode.ref == BindMode.own) = false := by decide
    exact Bool.false_ne_true (ne.symm.trans own)
  · cases last

/-- What the entry is passed reaches, of what its row may write, bindings of
its caller, named constants and frozen values. No permission of the entry is
asked. -/
private theorem start_origin {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K (Machine.start R.code)) :
    WritesFrom R (Machine.start R.code : Machine P).store (Code.entryStart (P := P) R.code).act
      ((R.nodeOf (Code.entry R.code)).map Prod.fst) := by
  intro i b eq body q hq
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
  rw [point] at eq
  obtain rfl : 0 = i := Option.some.inj eq
  have real := StartState.realized reach.1
  obtain ⟨e, he, hw, w, get, places⟩ := writeEntry_held hq
  have listed : q ∈ startWrites b (Code.entryStart R.code) := by
    have rows : rowsOnRefParams R.prog = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reach.1.2.1).2).1
    obtain ⟨ty, param⟩ := rowParameter rows (List.mem_of_getElem? body) he
    have args := real.args b body
    obtain ⟨v, arg, copy, _⟩ := entry_pair args.names args.copies param
    have bound := Machine.start_root?_of_holds (P := P) (c := R.code) (record := true) (.arg copy)
    obtain rfl := Option.some.inj (bound.symm.trans get)
    exact entryWrite_of_arg (Code.entryStart_formed R.code) he hw arg places
  have original : ∀ b', R.prog[0]? = some b' → q ∈ startWrites b' (Code.entryStart R.code) := by
    intro b' body'
    rw [← Option.some.inj (body.symm.trans body')]
    exact listed
  refine ⟨?_, fun b' body' => ⟨q, original b' body', ov_covers_refl q⟩⟩
  obtain ⟨x, hx, rfl⟩ := heldRowPlaces_target places
  cases targets : w.targets with
  | none => simp [targets] at hx
  | some ts =>
    have hx : x ∈ ts := by simpa [targets] using hx
    have admits := (StartState.reference get targets).2.2 x (.inl hx)
    cases root : x.root with
    | binding a y =>
      rw [root] at admits
      obtain ⟨rfl, mem⟩ : a = ([], 0) ∧
          y ∈ (Code.entryStart (P := P) R.code).caller.map (fun z : String × Owned => z.1) := admits
      refine .inl ⟨(congrArg R.order.home (EntryStart.act_fst _)).trans reach.2.2.1.root, y, root, rfl, fun none_ => ?_⟩
      rw [none_] at mem
      simp at mem
    | constant c => exact .inr (.inl ⟨c, root⟩)
    | frozen o => exact .inr (.inr ⟨o, root⟩)
    | state o =>
      rw [root] at admits
      exact False.elim admits
    | word o =>
      rw [root] at admits
      exact False.elim admits

/-- A row writes, through the references its frame is left with, no more than
it might before (`row_narrow`). -/
private theorem row_origin {ctl : Control P} (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl)
    (h : WritesFrom R m.store f.act ((R.nodeOf f.point).map Prod.fst)) :
    WritesFrom R u f.act ((R.nodeOf f.point).map Prod.fst) := by
  intro i b eq body q hq
  cases point : R.nodeOf f.point with
  | none => simp [point] at eq
  | some place =>
    obtain ⟨fn, j⟩ := place
    have same : fn = i := by simpa [point] using eq
    subst same
    obtain ⟨p, hp, cover⟩ := row_narrow b f.act reach run res q hq
    exact (h fn b eq body p hp).below rfl cover

/-- The activation a self-tail transfer begins may write, through what it is
passed, no more than the one it replaces (`CallScope.Within.tail`). -/
private theorem tail_origin {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.tail entry args rel))
    (h : WritesFrom R m.store f.act ((R.nodeOf f.point).map Prod.fst)) :
    WritesFrom R (bindArgs u (f.origin, (m.counts f.origin).acts) args) (f.origin, (m.counts f.origin).acts)
      ((R.nodeOf f.point).map Prod.fst) := by
  obtain ⟨fn, j, point, hz⟩ := source_of_control reach.1 run res rfl
  have ok := res
  unfold Realized.result at ok
  rw [ok] at hz
  obtain ⟨c, input, node, hat, _, _⟩ := stepRealizes_ok hz
  obtain ⟨body, hb, hi, hnd, rfl⟩ := nodeAt?_some hat
  intro i b eq here q hq
  rw [point] at eq
  obtain rfl : fn = i := Option.some.inj eq
  obtain rfl : body = b := Option.some.inj (hb.symm.trans here)
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 hb
  have before : CallScope.Within (StartOrigin R f.act) body f.act m.store := fun e he hw v root p mem =>
    ⟨p, h fn body (by rw [point]; rfl) hb p (writeEntry_iff.mpr ⟨e, he, hw, v, root, mem⟩), ov_covers_refl p⟩
  have passed := CallScope.Within.tail (StepRow.whole
    { R := R, m := m, strand := s, st := st, f := f, fn := fn, j := j, b := body
      node := node, input := input, output := _, store := u, events := es, ctl := .tail entry args rel
      runs := reach.bare, running := run, point := point, body := hb, atNode := hnd
      state := Realized.stateAt_of hb hi
      out := SeqRun.outAt_of (R := R) hb (pass.atNode (List.getElem?_eq_some_iff.mp hnd).1).after
      result := res }) rfl before (f.origin, (m.counts f.origin).acts)
  obtain ⟨e, he, hw, v, root, mem⟩ := writeEntry_iff.mp hq
  obtain ⟨p, part, cover⟩ := passed e he hw v root q mem
  obtain ⟨rest, frames⟩ := run.2.2.2.2.2
  have same := StackOrder.frameOrigin reach (List.mem_of_find?_eq_some run.2.2.1) f
    (by rw [frames]; exact List.mem_cons_self)
  exact part.below same cover

/-- The saved call as a fact of the induction over a run. -/
def callTracking (R : SeqRun C P Ty) : FrameSteps.Tracking R R.SourceFacts where
  At u t _ g rest := Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest
  Wait u t _ g rest := Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest
  Closed _ := True
  keep hk k := Saved.keep k (hk _ List.mem_cons_self) fun x hx => hk x (List.mem_cons_of_mem _ hx)
  keepWait hk k := Saved.keep k (hk _ List.mem_cons_self) fun x hx => hk x (List.mem_cons_of_mem _ hx)
  children _ k := k
  childrenWait _ k := k
  move {u t _ g rest _ _} p _ at_ here k := by
    have k : Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest := k
    show Saved R u t g.act ((R.nodeOf p).map Prod.fst) g.dests rest
    rw [here, ← at_]
    exact k
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := by exact ⟨rfl, (start_origin reach).recorded (ExitHistory.recordedAt reach)⟩
  landing := @fun m s st f callers u es ctl reach run stack res _ input => by
    suffices saved : Saved R u (m.afterRow s u es).trace f.act ((R.nodeOf f.point).map Prod.fst) f.dests callers by
      rcases row_stays reach run res with ⟨_, _, _, point, stays⟩ | library
      · exact called_lands point stays saved
      · refine FrameSteps.Lands.library (library.control res) fun n mem => ?_
        have same : (R.nodeOf n).map Prod.fst = (R.nodeOf f.point).map Prod.fst := by
          rw [(library.stays _ _ _ res n mem).1, library.absent]
        change Saved R u (m.afterRow s u es).trace f.act ((R.nodeOf n).map Prod.fst) f.dests callers
        rw [same]
        exact saved
    refine CalledBy.mono input (fun g hg _ old => old.keep
      (FrameSteps.row_holds reach run res _ ?_)) fun _ old => ?_
    · have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
      rw [stack] at order
      have lt := ((List.pairwise_cons.mp order).1 g hg).2
      exact fun eq => Nat.ne_of_lt lt (congrArg R.order.rank eq)
    · exact (row_origin reach run res (old.origin (ExitHistory.recordedAt reach))).recorded
        (ExitHistory.recordedAfter reach run res)
  call := @fun m s st f _ u es entry _ args _ _ reach run _ res _ after store _ _ => by
    have kept := call_entries_recorded reach run res after store
    exact ⟨m, s, st, f, u, es, entry, args, reach, run, rfl, res, rfl, kept⟩
  tail {m s st f callers u es entry args rel N} reach run _ res input reachN store _ kept := by
    rcases row_stays reach run res with ⟨fn, _, node, point, stays⟩ | library
    rotate_left
    · exact (Bool.false_ne_true (library.control res)).elim
    have same : (R.nodeOf entry).map Prod.fst = (R.nodeOf f.point).map Prod.fst := by
      rw [point, show R.nodeOf entry = some (fn, 0) from stays]
      rfl
    change Saved R N.store N.trace (f.origin, (m.counts f.origin).acts) ((R.nodeOf entry).map Prod.fst) f.dests callers
    rw [same]
    refine CalledBy.mono input (fun g hg _ old => old.keep (kept g hg)) fun _ old => ?_
    refine WritesFrom.recorded (ExitHistory.recordedAt reachN) ?_
    rw [store]
    exact tail_origin reach run res (old.origin (ExitHistory.recordedAt reach))
  start := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ reach run _ res _ _ _ _ => by
    refine ⟨rfl, fun i b eq body e he _ => ?_⟩
    have rows : rowsOnRefParams R.prog = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reach.1.2.1).2).1
    obtain ⟨t, ht⟩ := rowParameter rows (List.mem_of_getElem? body) he
    exact (start_values reach run res i b eq body _ t ht).elim

/-- The saved call of each frame, with the caller's entry references read in
the store `now`, and `first` of the activation and the function of a first
frame. -/
def Calls (R : SeqRun C P Ty) (first : ActId → Option Nat → Prop) (now : Store) : List (Frame P) → Prop
  | [] => True
  | f :: fs => CalledBy R (fun s a => CallScope.EntriesFrom s now a)
        (first f.act ((R.nodeOf f.point).map Prod.fst)) ((R.nodeOf f.point).map Prod.fst) f.dests fs ∧
      Calls R first now fs

private theorem calls_running (logged : ExitHistory.Logged u t) {h : List ObjId} {fs : List (Frame P)}
    {first : ActId → Option Nat → Prop} (weaken : ∀ a fn, WritesFrom R u a fn → first a fn)
    (k : FrameSteps.Stack (callTracking R) u t h s fs) : Calls R first u fs := by
  induction fs with
  | nil => exact True.intro
  | cons g rest ih =>
    simp only [FrameSteps.Stack] at k
    have saved : Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest := k.1.2.2
    exact ⟨CalledBy.mono saved (fun _ _ _ old => old.held logged) fun _ old => weaken _ _ (old.origin logged), ih k.2⟩

private theorem calls_waiting (logged : ExitHistory.Logged u t) {h h' : List ObjId} {p : P}
    {fs : List (Frame P)} {first : ActId → Option Nat → Prop} (weaken : ∀ a fn, WritesFrom R u a fn → first a fn)
    (k : FrameSteps.Stack (callTracking R) u t h s (FrameSteps.resume p fs))
    (top : FrameSteps.WaitTop (callTracking R) u t h' fs) : Calls R first u fs := by
  cases fs with
  | nil => exact True.intro
  | cons g rest =>
    simp only [FrameSteps.resume, FrameSteps.Stack] at k
    have saved : Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest := top
    exact ⟨CalledBy.mono saved (fun _ _ _ old => old.held logged) fun _ old => weaken _ _ (old.origin logged),
      calls_running logged weaken k.2⟩

private theorem reached_calls (h : R.Reached m) (live : m.ended = none) (mem : st ∈ m.strands)
    {first : ActId → Option Nat → Prop} (weaken : ∀ a fn, WritesFrom R m.store a fn → first a fn) :
    Calls R first m.store st.frames := by
  have logged := ExitHistory.recordedAt h
  have ready := FrameSteps.ready (callTracking R) h live mem
  unfold FrameSteps.Ready at ready
  cases mode : st.mode with
  | run =>
    simp only [mode] at ready
    exact calls_running logged weaken ready
  | joining ids cells p =>
    simp only [mode] at ready
    exact calls_waiting logged weaken ready.2.1 ready.2.2
  | atomic o hd seen p =>
    simp only [mode] at ready
    exact calls_waiting logged weaken ready.2.1 ready.2.2
  | host k' dest writes p produced =>
    simp only [mode] at ready
    exact calls_running logged weaken ready.2

/-- What holds of a stack's first frame. -/
private theorem Calls.last {first : ActId → Option Nat → Prop} {now : Store} {f : Frame P} :
    ∀ {fs : List (Frame P)}, Calls R first now fs → fs.getLast? = some f →
      first f.act ((R.nodeOf f.point).map Prod.fst)
  | [], _, last => by cases last
  | [g], calls, last => by
    obtain rfl : g = f := Option.some.inj last
    exact calls.1.2
  | _ :: g :: rest, calls, last => Calls.last (fs := g :: rest) calls.2 (by rw [List.getLast?_cons_cons] at last; exact last)

/-- The frames of a strand, each of a greater rank than every caller, with the call that
began it: its destinations and the point where its caller waits come from one
execution of the caller's row, and each reference an entry binding of the
caller holds in `now` was there when that row started. What the function of
its first frame may write through a reference lies in the storage of the
entry's caller. -/
def StackBelow (R : SeqRun C P Ty) (now : Store) : Nat → List (Frame P) → Prop
  | _, [] => True
  | n, f :: fs => R.order.home f.origin = R.order.home f.act.1 ∧ R.order.rank f.act < n ∧
    CalledBy R (fun s a => CallScope.EntriesFrom s now a)
      (WritesLent R now f.act ((R.nodeOf f.point).map Prod.fst)) ((R.nodeOf f.point).map Prod.fst) f.dests fs ∧
    StackBelow R now (R.order.rank f.act) fs

theorem StackBelow.lt {now : Store} {n : Nat} {fs : List (Frame P)} (h : StackBelow R now n fs) :
    ∀ f ∈ fs, R.order.rank f.act < n := by
  induction fs generalizing n with
  | nil => simp
  | cons g gs ih =>
    rw [StackBelow] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.2.1
    · exact Nat.lt_trans (ih h.2.2.2 f hf) h.2.1

private theorem stackBelow {now : Store} {fs : List (Frame P)} : ∀ {n : Nat},
    fs.Pairwise (fun f g => R.order.home g.act.1 = R.order.home f.act.1 ∧ R.order.rank g.act < R.order.rank f.act) →
    (∀ g ∈ fs, R.order.home g.origin = R.order.home g.act.1) →
    (∀ g ∈ fs, R.order.rank g.act < n) → Calls R (WritesLent R now) now fs → StackBelow R now n fs := by
  induction fs with
  | nil => exact fun _ _ _ _ => True.intro
  | cons f fs ih =>
    intro n order origins bound calls
    obtain ⟨below, order⟩ := List.pairwise_cons.mp order
    rw [StackBelow]
    exact ⟨origins f List.mem_cons_self, bound f List.mem_cons_self, calls.1,
      ih order (fun g hg => origins g (List.mem_cons_of_mem _ hg)) (fun g hg => (below g hg).2) calls.2⟩

/-- Each strand of a machine a realized run reaches keeps the calls that began
its frames, in every program. -/
theorem SeqRun.ReachedWith.stack (h : R.ReachedWith R.SourceFacts m) (live : m.ended = none) (hs : m.strand? s = some st) :
    StackBelow R m.store ((st.frames.head?.map fun f => R.order.rank f.act).getD 0 + 1) st.frames := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have order := StackOrder.activationOrder h mem
  refine stackBelow order (StackOrder.frameOrigin h mem) (fun g hg => ?_)
    (reached_calls h live mem fun _ _ from_ i b eq body q hq => (from_ i b eq body q hq).lent h.1 body)
  cases frames : st.frames with
  | nil => simp [frames] at hg
  | cons f fs =>
    rw [frames] at hg order
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt ((List.pairwise_cons.mp order).1 g hg).2

/-- What the first frame of a strand may write through references has an
origin at the start. No permission of the entry is asked. -/
theorem SeqRun.ReachedWith.first_origin (h : R.ReachedWith R.SourceFacts m) (live : m.ended = none)
    (hs : m.strand? s = some st) (last : st.frames.getLast? = some f) :
    WritesFrom R m.store f.act ((R.nodeOf f.point).map Prod.fst) :=
  (reached_calls h live (List.mem_of_find?_eq_some hs) (first := WritesFrom R m.store) fun _ _ from_ => from_).last last

end

section
variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-- A strand's first frame returns to no place, and each place its row may
write lies in the storage of the entry's caller. -/
theorem StackBelow.first {n : Nat} {above : Frame P} (stack : StackBelow R m.store n [above])
    {fa ja : Nat} {ba : Body Ty} (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    above.dests = [] ∧ ∀ q ∈ writeEntryPlaces m.store ba above.act, Lent R above.act q := by
  rw [StackBelow] at stack
  obtain ⟨_, _, saved, _⟩ := stack
  obtain ⟨none_, lent⟩ := saved
  exact ⟨none_, fun q mem => (lent fa ba (by rw [point]; rfl) body q mem).1⟩

theorem StackBelow.first_write {n : Nat} {above : Frame P} (stack : StackBelow R m.store n [above])
    {fa ja : Nat} {ba b : Body Ty} (point : R.nodeOf above.point = some (fa, ja))
    (body : R.prog[fa]? = some ba) (entry : R.prog[0]? = some b)
    {q : Place} (mem : q ∈ writeEntryPlaces m.store ba above.act) :
    ∃ w ∈ startWrites b (Code.entryStart R.code), w.covers q = true := by
  rw [StackBelow] at stack
  obtain ⟨_, _, ⟨_, lent⟩, _⟩ := stack
  exact (lent fa ba (by rw [point]; rfl) body q mem).2 b entry

/-- Where a place comes from that the row of frame `above` over the frames
`callers` may write through a reference. No reference selects a word, so the
last case is of no place a frame of a typed stack names. -/
inductive StaticWrite (R : SeqRun C P Ty) (above : Frame P) (callers : List (Frame P)) (q : Place) : Prop
  | origin (last : Frame P) (first : (above :: callers).getLast? = some last) (from_ : StartOrigin R last.act q) :
      StaticWrite R above callers q
  | binding (g : Frame P) (mem : g ∈ callers) (x : String) (root : q.root = .binding g.act x) :
      StaticWrite R above callers q
  | state (g : Frame P) (mem : g ∈ callers) (o : ObjId) (root : q.root = .state o) (fn r : Nat) (b : Body Ty)
      (point : R.nodeOf g.point = some (fn, r)) (body : R.prog[fn]? = some b)
      (opened : (b.openBinder r).isSome = true) : StaticWrite R above callers q
  | word (o : ObjId) (root : q.root = .word o) : StaticWrite R above callers q

/-- Down the waiting frames each such place is covered by a write of the frame
below or lies in that frame's own storage (`coverHeld`). -/
private theorem writes_origin {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P),
      R.SuspendedAgree m frames holes above callers →
      (∀ last, (above :: callers).getLast? = some last →
        WritesFrom R m.store last.act ((R.nodeOf last.point).map Prod.fst)) →
      ∀ fa ja ba, R.nodeOf above.point = some (fa, ja) → R.prog[fa]? = some ba →
      ∀ q ∈ writeEntryPlaces m.store ba above.act, StaticWrite R above callers q := by
  intro callers
  induction callers with
  | nil =>
    intro _ above _ first fa ja ba point body q hq
    exact .origin above rfl (first above rfl fa ba (by rw [point]; rfl) body q hq)
  | cons g rest ih =>
    intro holes above agree first fa ja ba point body q hq
    obtain ⟨_, waits, _, tail⟩ := agree
    obtain ⟨fn, r, fa', gpoint, apoint, held⟩ := waits
    simp only [NodeMap.functionAt, point] at apoint
    obtain rfl := Option.some.inj apoint
    cases gb : R.prog[fn]? with
    | none => simp [waitsHeld, gb, body] at held
    | some bg =>
      simp only [waitsHeld, gb, body, Bool.and_eq_true] at held
      obtain ⟨_, allows⟩ := held
      split at allows
      · have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allows).1 q hq
        simp only [WaitingView.allows, Bool.and_eq_true] at hv
        rcases Bool.or_eq_true_iff.mp hv.1.1 with own | under
        · cases root : q.root with
          | binding a x =>
            rw [root] at own
            exact .binding g List.mem_cons_self x (by rw [root, eq_of_beq own])
          | state o =>
            rw [root] at own
            exact .state g List.mem_cons_self o root fn r bg gpoint gb own
          | word o => exact .word o root
          | constant => rw [root] at own; cases own
          | frozen => rw [root] at own; cases own
        · obtain ⟨p, hp, cover⟩ := List.any_eq_true.mp under
          have same := (ov_covers_iff.mp cover).1
          have last_ : ∀ last, (g :: rest).getLast? = some last → (above :: g :: rest).getLast? = some last :=
            fun last eq => by rw [List.getLast?_cons_cons]; exact eq
          cases ih (holes ++ above.dests) g tail (fun last eq => first last (last_ last eq)) fn r bg gpoint gb p hp with
          | origin last eq from_ => exact .origin last (last_ last eq) (from_.below rfl cover)
          | binding k mem x root => exact .binding k (List.mem_cons_of_mem _ mem) x (same.trans root)
          | state k mem o root fn' r' b' point' body' opened =>
            exact .state k (List.mem_cons_of_mem _ mem) o (same.trans root) fn' r' b' point' body' opened
          | word o root => exact .word o (same.trans root)
      · cases allows

/-- Each place a frame of a reached, agreed stack may write through a reference
has an origin at the start, or lies in a binding of a frame below or in a state
such a frame has open. The frame is any one of its strand. No permission of
the entry is asked. -/
theorem writesOrigin {s : StrandId} {st : Strand P} {frames upper callers : List (Frame P)} {holes : List Place}
    {above : Frame P} (h : R.ReachedWith R.SourceFacts m) (live : m.ended = none) (hs : m.strand? s = some st)
    (stack : st.frames = upper ++ above :: callers) (agree : R.SuspendedAgree m frames holes above callers)
    {fa ja : Nat} {ba : Body Ty} (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    ∀ q ∈ writeEntryPlaces m.store ba above.act, StaticWrite R above callers q :=
  writes_origin callers holes above agree
    (fun last eq => h.first_origin live hs (by rw [stack, List.getLast?_append, eq]; rfl)) fa ja ba point body

/-- No frame of a reached stack writes a place of a kind of root `bad` that a
waiting frame's row covers by writes alone: down the waiting frames, such a
write would be covered by a write of the frame below (`coverHeld`), and the
first frame writes only in the caller's storage (`StackBelow.first`). -/
private theorem writesExcludedRoot (bad : Root → Prop)
    (uncovered : ∀ act opened (writes : List Place) (q : Place), bad q.root →
      coverHeld act opened writes q = writes.any (·.covers q))
    (binding : ∀ a x, ¬ bad (.binding a x)) {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat),
      R.SuspendedAgree m frames holes above callers → StackBelow R m.store k (above :: callers) →
      ∀ fa ja ba, R.nodeOf above.point = some (fa, ja) → R.prog[fa]? = some ba →
      ∀ q ∈ writeEntryPlaces m.store ba above.act, ¬ bad q.root := by
  intro callers
  induction callers with
  | nil =>
    intro holes above k _ stack fa ja ba point body q hq root
    obtain ⟨_, x, qroot, _⟩ := (stack.first point body).2 q hq
    rw [qroot] at root
    exact binding _ x root
  | cons g rest ih =>
    intro holes above k agree stack fa ja ba point body q hq root
    obtain ⟨_, waits, _, tail⟩ := agree
    obtain ⟨fn, r, fa', gpoint, apoint, held⟩ := waits
    simp only [NodeMap.functionAt, point] at apoint
    obtain rfl := Option.some.inj apoint
    cases gb : R.prog[fn]? with
    | none => simp [waitsHeld, gb, body] at held
    | some bg =>
      simp only [waitsHeld, gb, body, Bool.and_eq_true] at held
      obtain ⟨_, allows⟩ := held
      split at allows
      · have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allows).1 q hq
        simp only [WaitingView.allows, Bool.and_eq_true] at hv
        rw [uncovered _ _ _ q root] at hv
        obtain ⟨q', hq', cq⟩ := List.any_eq_true.mp hv.1.1
        rw [StackBelow] at stack
        rw [(ov_covers_iff.mp cq).1] at root
        exact ih (holes ++ above.dests) g (R.order.rank above.act) tail stack.2.2.2 fn r bg gpoint gb q' hq' root
      · cases allows

/-- No frame of a reached stack writes a place rooted at a named constant
[CONST-2]. -/
theorem writesNotConstant {frames : List (Frame P)}
    (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat)
    (agree : R.SuspendedAgree m frames holes above callers) (stack : StackBelow R m.store k (above :: callers))
    (fa ja : Nat) (ba : Body Ty) (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    ∀ q ∈ writeEntryPlaces m.store ba above.act, ∀ c, q.root ≠ .constant c := by
  intro q hq c root
  refine writesExcludedRoot (fun r => ∃ c, r = .constant c) ?_ (by simp) callers holes above k agree stack fa ja ba
    point body q hq ⟨c, root⟩
  rintro act opened writes q ⟨c, root⟩
  simp [coverHeld, root]

/-- No frame of a reached stack writes a place of a frozen value [SHARE-1]. -/
theorem writesNotFrozen {frames : List (Frame P)}
    (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat)
    (agree : R.SuspendedAgree m frames holes above callers) (stack : StackBelow R m.store k (above :: callers))
    (fa ja : Nat) (ba : Body Ty) (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    ∀ q ∈ writeEntryPlaces m.store ba above.act, q.root.isFrozen = false := by
  intro q hq
  refine Bool.eq_false_iff.mpr (writesExcludedRoot (fun r => r.isFrozen = true) ?_ (by simp [Root.isFrozen]) callers holes above k agree
    stack fa ja ba point body q hq)
  intro act opened writes q root
  cases e : q.root with
  | frozen o => simp [coverHeld, e]
  | _ => rw [e] at root; cases root

end
end Kernel
