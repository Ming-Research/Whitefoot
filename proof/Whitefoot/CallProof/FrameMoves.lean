module

public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.Realize
public import Whitefoot.ConcurrencyProof.StepQueue

/-!
# What one step does to a strand's frames and mode

Each step of an execution leaves every strand as it was, changes the frames
and the mode of one strand in one of a few ways (`Move`), or begins strands
of one frame (`Born`), each new activation one no step before numbered
(`Opens`): `step_moves`. The case split over the machine's
controls is here alone; an invariant of each strand's frames is an induction
over these moves. The lemma names no program, layout or body.
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {C P : Type}

/-- The point a strand goes on at when it leaves a mode that runs no row. -/
def next? : Mode P → Option P
  | .run => none
  | .joining _ _ next => some next
  | .host _ _ _ next _ => some next
  | .atomic _ _ _ next => some next

/-- Whether a mode is a host call that waits. -/
def hosting : Mode P → Bool
  | .host .. => true
  | _ => false

/-- The header of the atomic statement a mode is at. -/
def header? : Mode P → Option Atomic
  | .atomic _ h _ _ => some h
  | _ => none

/-- The row at the frame's point ended, in some store, with the control. -/
def Ends [Code C P] (c : C) (f : Frame P) (ctl : Control P) : Prop :=
  ∃ reach store store' events, execRow reach (Code.rowAt c f.point f.act) store [] = .ok store' events ctl

/-- The step `src` takes at machine `a` is one of strand `x`'s rows, and
activation `act` is one no step before numbered. -/
def Opens (a : Machine P) (src : StepSource) (x : Strand P) (act : ActId) : Prop :=
  ¬ FrameStep.Allocated a act ∧ a.ended = none ∧ x.pending = [] ∧ x.mode = .run ∧
    ∃ s, src = .strand s ∧ a.strand? s = some x

/-- What a step does to the frames and the mode of the strand it is of, `new`
holding of each activation it begins. -/
inductive Move [Code C P] (c : C) (new : ActId → Prop) :
    List (Frame P) → Mode P → List (Frame P) → Mode P → Prop where
  /-- The frames stay, and so do where the mode goes on and the header it
  judges. -/
  | still {fs : List (Frame P)} {md md' : Mode P} :
      next? md' = next? md → hosting md' = hosting md → header? md' = header? md → Move c new fs md fs md'
  /-- The strand leaves its mode for the point the mode names. -/
  | leave {f : Frame P} {fs : List (Frame P)} {md : Mode P} {n : P} :
      next? md = some n → Move c new (f :: fs) md ({ f with point := n } :: fs) .run
  | leaveNone {md : Mode P} : Move c new [] md [] .run
  /-- The head goes on in its activation. -/
  | next {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {n : P} {kids : List StrandId} :
      Ends c f ctl → n ∈ ctl.continuations →
      Move c new (f :: fs) .run ({ f with point := n, children := kids } :: fs) .run
  /-- The head enters a mode that names where it goes on, and stays at its
  point or, at a host call that waits, stands there already. A host call that
  waits is entered at one, and an atomic statement at its begin. -/
  | enter {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {md : Mode P} {n p : P} {kids : List StrandId} :
      Ends c f ctl → n ∈ ctl.continuations → next? md = some n →
      (hosting md = true → ∃ fn args dest writes next, ctl = .host fn args true dest writes next) →
      (∀ h, header? md = some h → ∃ o next, ctl = .atomicBegin o h next) →
      (p = f.point ∨ p = n) → Move c new (f :: fs) .run ({ f with point := p, children := kids } :: fs) md
  | call {f : Frame P} {fs : List (Frame P)} {entry resume : P} {args : List (String × Held)}
      {dests : List Place} {act : ActId} :
      Ends c f (.call entry args dests resume) → new act →
      Move c new (f :: fs) .run
        ({ point := entry, act, dests, origin := f.origin } :: { f with point := resume } :: fs) .run
  /-- The members of an overlap site run in order, each in the first activation
  of an origin of its own. -/
  | inOrder {f : Frame P} {fs : List (Frame P)} {members : List (P × List (String × Held))} {cells : List Cell}
      {n : P} {gs : List (Frame P)} :
      Ends c f (.overlap members cells n) → (∀ g ∈ gs, g.point ∈ members.map (·.1) ∧ g.dests = [] ∧ new g.act ∧ g.children = [] ∧
        ∃ j, g.act = (f.origin ++ [j], 0)) →
      Move c new (f :: fs) .run (gs ++ { f with point := n } :: fs) .run
  | ret {f : Frame P} {fs : List (Frame P)} {results : List Owned} :
      Ends c f (.ret results) → Move c new (f :: fs) .run fs .run
  | tail {f : Frame P} {fs : List (Frame P)} {entry : P} {args : List (String × Held)}
      {rel : List (Place × (Owned → List ObjId))} {act : ActId} :
      Ends c f (.tail entry args rel) → new act →
      Move c new (f :: fs) .run ({ point := entry, act, dests := f.dests, origin := f.origin } :: fs) .run

/-- A strand a step of a strand with the frames `fs` begins: a context a
start begins, or a member of an overlap site. It has taken no step. -/
def Born [Code C P] (c : C) (new : ActId → Prop) (fs : List (Frame P)) (y : Strand P) : Prop :=
  y.mode = .run ∧ ∃ f rest g, fs = f :: rest ∧ y.frames = [g] ∧
    (g.dests = [] ∧ g.children = [] ∧ y.steps = 0) ∧ new g.act ∧
    ((∃ entry args dest next walk, Ends c f (.start entry args dest next walk) ∧ g.point = entry ∧
        y.resultTo = dest) ∨
      ∃ members cells next, Ends c f (.overlap members cells next) ∧ g.point ∈ members.map (·.1) ∧
        y.resultTo = none)

/-- The contexts `kids` the frame `f` holds after its row ended with the control
`ctl`: those it held, or fewer, and one more after a start. -/
def KidsAfter (ctl : Control P) (f : Frame P) (kids : List StrandId) : Prop :=
  ∀ i ∈ kids, i ∈ f.children ∨ ∃ entry args dest next walk, ctl = .start entry args dest next walk

/-- What a row that ended with the control `ctl` does to the frames `f :: fs` of
its strand and to the mode it ran in: the moves of a `Move` that a row makes. -/
inductive RowMove (new : ActId → Prop) (ctl : Control P) (f : Frame P) (fs : List (Frame P)) :
    List (Frame P) → Mode P → Prop where
  | next {n : P} {kids : List StrandId} :
      n ∈ ctl.continuations → KidsAfter ctl f kids →
      RowMove new ctl f fs ({ f with point := n, children := kids } :: fs) .run
  | enter {md : Mode P} {n p : P} {kids : List StrandId} :
      n ∈ ctl.continuations → next? md = some n →
      (hosting md = true → ∃ fn args dest writes next, ctl = .host fn args true dest writes next) →
      (∀ h, header? md = some h → ∃ o next, ctl = .atomicBegin o h next) →
      (p = f.point ∨ p = n) → KidsAfter ctl f kids →
      RowMove new ctl f fs ({ f with point := p, children := kids } :: fs) md
  | call {entry resume : P} {args : List (String × Held)} {dests : List Place} {act : ActId} :
      ctl = .call entry args dests resume → new act →
      RowMove new ctl f fs
        ({ point := entry, act, dests, origin := f.origin } :: { f with point := resume } :: fs) .run
  | inOrder {members : List (P × List (String × Held))} {cells : List Cell} {n : P} {gs : List (Frame P)} :
      ctl = .overlap members cells n → (∀ g ∈ gs, g.point ∈ members.map (·.1) ∧ g.dests = [] ∧ new g.act ∧ g.children = [] ∧
        ∃ j, g.act = (f.origin ++ [j], 0)) →
      RowMove new ctl f fs (gs ++ { f with point := n } :: fs) .run
  | ret {results : List Owned} : ctl = .ret results → RowMove new ctl f fs fs .run
  | tail {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} {act : ActId} :
      ctl = .tail entry args rel → new act →
      RowMove new ctl f fs ({ point := entry, act, dests := f.dests, origin := f.origin } :: fs) .run

theorem RowMove.move [Code C P] {c : C} {new : ActId → Prop} {ctl : Control P} {f : Frame P} {fs gs : List (Frame P)}
    {md : Mode P} (h : RowMove new ctl f fs gs md) (ends : Ends c f ctl) : Move c new (f :: fs) .run gs md := by
  cases h with
  | next mem _ => exact .next ends mem
  | enter mem goes waits begins place _ => exact .enter ends mem goes waits begins place
  | call eq opened => exact .call (eq ▸ ends) opened
  | inOrder eq all => exact .inOrder (eq ▸ ends) all
  | ret eq => exact .ret (eq ▸ ends)
  | tail eq opened => exact .tail (eq ▸ ends) opened

/-- A strand after a step of the strand `x`: a strand there was, `x` moved,
or one the step began. -/
def Moved [Code C P] (c : C) (new : ActId → Prop) (x y : Strand P) : Prop :=
  (Move c new x.frames x.mode y.frames y.mode ∧ y.resultTo = x.resultTo ∧ y.id = x.id) ∨ Born c new x.frames y

variable {a m n : Machine P} {s : StrandId}

section
variable [Code C P] {c : C} {env : Env} {new : ActId → Prop}

theorem out_set {xs : List (Strand P)} {X t : Strand P} (h : t ∈ Strands.setL xs X) : t = X ∨ t ∈ xs := by
  obtain ⟨z, hz, e⟩ := List.mem_map.mp h
  split at e
  · exact .inl e.symm
  · exact .inr (e ▸ hz)

/-- The strands `startMembers` begins. -/
theorem members_born (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ t ∈ (startMembers m y o site cells r i entries).1.strands, t ∈ m.strands ∨
        (t.mode = .run ∧ t.resultTo = none ∧ ∃ g, t.frames = [g] ∧ (g.dests = [] ∧ g.children = [] ∧ t.steps = 0) ∧
          g.point ∈ entries.map (·.1) ∧
          ¬ Lineage.Reserved m g.act.1)
  | [], _, _ => fun _ h => .inl h
  | (entry, args) :: rest, m, i => by
    intro t ht
    rw [startMembers_cons] at ht
    rcases members_born y o site cells r rest _ _ t ht with old | ⟨mode, to, g, e, d, mem, fresh⟩
    · have old : t ∈ (startNext m y o site cells r i entry args).strands := old
      unfold startNext at old
      rw [Machine.emit_strands] at old
      rcases List.mem_append.mp old with old | new
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp new
        exact .inr ⟨rfl, rfl, _, rfl, ⟨rfl, rfl, rfl⟩, List.mem_cons_self, FrameReach.notReserved m o⟩
    · exact .inr ⟨mode, to, g, e, d, List.mem_cons_of_mem _ mem, fun h =>
        fresh (FrameReach.grown (FrameReach.startNext_counts m y o site cells r i entry args) h)⟩

/-- The frames `inOrderMembers` gives. -/
theorem inOrder_points (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ g ∈ (inOrderMembers m o site i entries).2, g.point ∈ entries.map (·.1) ∧ g.dests = [] ∧
        ¬ Lineage.Reserved m g.act.1 ∧ g.children = [] ∧ ∃ j, g.act = (o ++ [j], 0)
  | [], _, _ => by simp [inOrderMembers]
  | (entry, args) :: rest, m, i => by
    intro g hg
    rw [inOrderMembers_cons] at hg
    rcases List.mem_cons.mp hg with rfl | later
    · exact ⟨List.mem_cons_self, rfl, FrameReach.notReserved m o, rfl, _, rfl⟩
    · obtain ⟨mem, d, fresh, kids⟩ := inOrder_points o site rest _ _ g later
      exact ⟨List.mem_cons_of_mem _ mem, d, fun h =>
        fresh (FrameReach.grown (FrameReach.inOrderNext_counts m o site i args) h), kids⟩

/-- The strand a start begins. -/
theorem start_begins {st : Strand P} {f : Frame P} {fs : List (Frame P)} {entry p : P} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)} {accs : List Access} {eff es : List Effect}
    (ok : applyControl env m st f fs (.start entry args dest p walk) accs eff = .next n es) :
    ∃ S : Strand P, n.strands = Strands.setL (m.strands ++ [S])
        { st with frames := { f with point := p, children := f.children ++ [S.id] } :: fs } ∧
      S.id = f.origin ++ [(m.counts f.origin).started] ∧
      S.frames = [{ point := entry, act := (S.id, 0), origin := S.id }] ∧ S.resultTo = dest ∧
      S.mode = .run ∧ S.steps = 0 := by
  simp only [applyControl] at ok
  cases ok
  refine ⟨{ id := f.origin ++ [(m.counts f.origin).started],
            frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
                         origin := f.origin ++ [(m.counts f.origin).started] }],
            resultTo := dest, resultRelease := walk }, ?_, rfl, rfl, rfl, rfl, rfl⟩
  (rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]) <;> rfl

/-- The strand `y` is one the control `ctl` began: the context of a start, which
runs its callee's entry in the first activation of its own, or, where the
members of a site are overlapped (`took`), one of them. -/
def Begun (took : Prop) (ctl : Control P) (y : Strand P) : Prop :=
  (took ∧ ∃ members cells next, ctl = .overlap members cells next) ∨
    ∃ entry args dest next walk, ctl = .start entry args dest next walk ∧
      y.frames = [{ point := entry, act := (y.id, 0), origin := y.id }]

/-- A strand after the control `ctl` of a row of the strand `st`, whose frames are
`f :: fs`: `st` moved as the control says, or one the control began, `took` being
that the control overlapped its members. -/
def RowMoved [Code C P] (c : C) (new : ActId → Prop) (took : Prop) (ctl : Control P) (st : Strand P) (f : Frame P)
    (fs : List (Frame P)) (y : Strand P) : Prop :=
  (RowMove new ctl f fs y.frames y.mode ∧ y.resultTo = st.resultTo ∧ y.id = st.id) ∨
    (Born c new st.frames y ∧ Begun took ctl y)

/-- A control's step: every strand after it is one there was, the strand
`st` moved, or one the control began. -/
theorem control_ran {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff es : List Effect} (frames : st.frames = f :: fs) (run : st.mode = .run) (ends : Ends c f ctl)
    (fresh : ∀ act, ¬ FrameStep.Allocated m act → new act)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    ∀ t ∈ n.strands, t ∈ m.strands ∨
      RowMoved c new (env.overlap f.origin (m.counts f.origin).sites = true) ctl st f fs t := by
  have next : new (f.origin, (m.counts f.origin).acts) := fresh _ fun al => Nat.lt_irrefl _ al.1
  generalize decided : (env.overlap f.origin (m.counts f.origin).sites = true) = took
  -- The site's own count reserves no strand.
  have site : ∀ {g : ActId}, ¬ Lineage.Reserved (m.setCounts f.origin
      { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) g.1 → new g := by
    intro g no
    refine fresh g fun al => no (FrameStep.reservedGrow al.2 fun y => ?_)
    rw [FrameStep.counts_ite]
    split
    · rename_i e
      rw [e]
      exact Nat.le_refl _
    · exact Nat.le_refl _
  have keeps : KidsAfter ctl f f.children := fun _ mem => .inl mem
  have goes : ∀ {X : Strand P} {p : P} {kids : List StrandId}, p ∈ ctl.continuations → KidsAfter ctl f kids →
      X.frames = { f with point := p, children := kids } :: fs → X.mode = st.mode → X.resultTo = st.resultTo ∧ X.id = st.id →
      RowMoved c new took ctl st f fs X := by
    intro X p kids mem held hf hm hr
    refine .inl ⟨?_, hr⟩
    rw [hf, hm, run]
    exact .next mem held
  have enters : ∀ {X : Strand P} {p q : P} {kids : List StrandId}, p ∈ ctl.continuations → KidsAfter ctl f kids →
      X.frames = { f with point := q, children := kids } :: fs → next? X.mode = some p →
      (hosting X.mode = true → ∃ fn args dest writes next, ctl = .host fn args true dest writes next) →
      (∀ h, header? X.mode = some h → ∃ o next, ctl = .atomicBegin o h next) →
      X.resultTo = st.resultTo ∧ X.id = st.id → (q = f.point ∨ q = p) → RowMoved c new took ctl st f fs X := by
    intro X p q kids mem held hf hm hh hg hr place
    refine .inl ⟨?_, hr⟩
    rw [hf]
    exact .enter mem hm hh hg place held
  have one : ∀ {X : Strand P}, n.strands = Strands.setL m.strands X → RowMoved c new took ctl st f fs X →
      ∀ t ∈ n.strands, t ∈ m.strands ∨ RowMoved c new took ctl st f fs t := by
    intro X e h t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr h
    · exact .inl old
  cases ctl with
  | goto p => exact one (Strands.goto_strands ok) (goes List.mem_cons_self keeps rfl rfl ⟨rfl, rfl⟩)
  | call entry args dests resume =>
    refine one (Strands.call_strands ok) (.inl ⟨?_, rfl, rfl⟩)
    show RowMove new _ f fs _ st.mode
    rw [run]
    exact .call rfl next
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨rfl, _, _, e⟩ | ⟨rfl, _, _, e⟩ | ⟨g, rest, rfl, e⟩
    · intro t ht
      rw [same] at ht
      exact .inl ht
    all_goals
      refine one e (.inl ⟨?_, rfl, rfl⟩)
      show RowMove new _ f _ _ st.mode
      rw [run]
      exact .ret rfl
  | tail entry args rel =>
    refine one (Strands.tail_strands ok) (.inl ⟨?_, rfl, rfl⟩)
    show RowMove new _ f fs _ st.mode
    rw [run]
    exact .tail rfl next
  | start entry args dest next walk =>
    obtain ⟨S, e, id, hf, to, mode, none_⟩ := start_begins ok
    intro t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr (goes List.mem_cons_self (fun _ _ => .inr ⟨_, _, _, _, _, rfl⟩) rfl rfl ⟨rfl, rfl⟩)
    · rcases List.mem_append.mp old with old | born
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp born
        have opened : new (t.id, 0) := fresh _ fun al =>
          FrameReach.notReserved m f.origin (id ▸ al.2)
        exact .inr (.inr ⟨⟨mode, f, fs, _, frames, hf, ⟨rfl, rfl, none_⟩, opened,
          .inl ⟨entry, args, dest, next, walk, ends, rfl, to⟩⟩, .inr ⟨_, _, _, _, _, rfl, hf⟩⟩)
  | join next =>
    exact one (Strands.join_strands ok) (enters (q := f.point) List.mem_cons_self
      (fun _ mem => absurd mem List.not_mem_nil) rfl rfl (by simp [hosting]) (by simp [header?]) ⟨rfl, rfl⟩ (.inl rfl))
  | joinOne dest next =>
    obtain ⟨_, _, _, _, _, e⟩ := Strands.joinOne_strands ok
    exact one e (enters (q := f.point) List.mem_cons_self (fun _ mem => .inl (List.mem_filter.mp mem).1) rfl rfl
      (by simp [hosting]) (by simp [header?]) ⟨rfl, rfl⟩ (.inl rfl))
  | overlap members cells next =>
    cases choice : env.overlap f.origin (m.counts f.origin).sites with
    | false =>
      refine one (ReplaySteps.inOrder_strands choice ok) (.inl ⟨?_, rfl, rfl⟩)
      show RowMove new _ f fs _ st.mode
      rw [run]
      refine .inOrder rfl fun g hg => ?_
      obtain ⟨mem, d, no, kids⟩ := inOrder_points _ _ _ _ _ g hg
      exact ⟨mem, d, site no, kids⟩
    | true =>
      simp only [applyControl, choice, ↓reduceIte] at ok
      cases ok
      intro t ht
      rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
      · refine .inr (enters (p := next) (q := f.point) (kids := f.children) List.mem_cons_self keeps frames rfl ?_ ?_
          ⟨rfl, rfl⟩ (.inl rfl))
        · simp [hosting]
        · simp [header?]
      · rcases members_born _ _ _ _ _ _ _ _ t old with old | ⟨mode, to, g, hf, d, mem, no⟩
        · exact .inl old
        · exact .inr (.inr ⟨⟨mode, f, fs, g, frames, hf, d, site no, .inr ⟨members, cells, next, ends, mem, to⟩⟩,
            .inl ⟨cast decided choice, _, _, _, rfl⟩⟩)
  | create kind walk value dest next =>
    exact one (Strands.ctlCreate_strands ok) (goes List.mem_cons_self keeps rfl rfl ⟨rfl, rfl⟩)
  | share o dest next => exact one (Strands.ctlShare_strands ok) (goes List.mem_cons_self keeps rfl rfl ⟨rfl, rfl⟩)
  | close handle dest next =>
    obtain ⟨_, _, _, e⟩ := ReplaySteps.close_strands ok
    exact one e (goes List.mem_cons_self keeps rfl rfl ⟨rfl, rfl⟩)
  | scopeExit ends' rel next =>
    obtain ⟨_, e⟩ := Strands.scopeExit_strands ok
    exact one e (goes List.mem_cons_self keeps rfl rfl ⟨rfl, rfl⟩)
  | atomicBegin target header next =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicBegin_strands ok
    exact one e (enters (q := f.point) (kids := f.children) List.mem_cons_self keeps frames rfl (by simp [hosting])
      (fun h same => by
        obtain rfl : header = h := Option.some.inj same
        exact ⟨_, _, rfl⟩) ⟨rfl, rfl⟩ (.inl rfl))
  | atomicEnd next =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicEnd_strands ok
    exact one e (goes List.mem_cons_self keeps rfl rfl ⟨rfl, rfl⟩)
  | host fn args waits dest writes next =>
    cases waits with
    | false => exact one (ReplaySteps.hostNow_strands rfl ok) (goes List.mem_cons_self keeps rfl rfl ⟨rfl, rfl⟩)
    | true =>
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        intro t ht
        rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
        · exact .inr (enters (q := next) (kids := f.children) List.mem_cons_self keeps rfl rfl
            (fun _ => ⟨_, _, _, _, _, rfl⟩) (by simp [header?]) ⟨rfl, rfl⟩ (.inr rfl))
        · rw [Machine.emit_strands, Strands.setCounts_strands] at old
          exact .inl old
  | input dest next => exact one (ReplaySteps.input_strands ok) (goes List.mem_cons_self keeps rfl rfl ⟨rfl, rfl⟩)
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      intro t ht
      rw [Strands.setCounts_strands, Machine.emit_strands] at ht
      exact .inl ht

theorem control_moves {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff es : List Effect} (frames : st.frames = f :: fs) (run : st.mode = .run) (ends : Ends c f ctl)
    (fresh : ∀ act, ¬ FrameStep.Allocated m act → new act)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    ∀ t ∈ n.strands, t ∈ m.strands ∨ Moved c new st t := by
  intro t ht
  rcases control_ran frames run ends fresh ok t ht with old | ⟨moved, to⟩ | ⟨born, _⟩
  · exact .inl old
  · refine .inr (.inl ⟨?_, to⟩)
    rw [frames, run]
    exact moved.move ends
  · exact .inr (.inr born)

/-- A step of a strand moves it and begins strands, and leaves the others. -/
theorem strand_moves {x : Strand P} {es : List Effect} (here : a.strand? s = some x)
    (fresh : ∀ act, ¬ FrameStep.Allocated a act → a.ended = none → x.pending = [] → x.mode = .run → new act)
    (ok : stepStrand c env a s = .next n es) : ∀ t ∈ n.strands, t ∈ a.strands ∨ Moved c new x t := by
  obtain ⟨going, ⟨x', here', live⟩, room⟩ := stepStrand_next_shape ok
  obtain rfl := Option.some.inj (here.symm.trans here')
  have running : a.ended = none := by
    cases e : a.ended with
    | none => rfl
    | some _ => rw [e] at going; cases going
  have one : ∀ {m : Machine P} {X : Strand P}, m.strands = a.strands → Moved c new x X →
      ∀ t ∈ (m.setStrand X).strands, t ∈ a.strands ∨ Moved c new x t := by
    intro m X e h t ht
    rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
    · exact .inr h
    · rw [e] at old
      exact .inl old
  have stays : ∀ {X : Strand P}, X.frames = x.frames → next? X.mode = next? x.mode →
      hosting X.mode = hosting x.mode → header? X.mode = header? x.mode →
      X.resultTo = x.resultTo ∧ X.id = x.id →
      Moved c new x X := by
    intro X hf hn hh hg hr
    refine .inl ⟨?_, hr⟩
    rw [hf]
    exact .still hn hh hg
  have leaves : ∀ {st : Strand P} {p : P}, st.frames = x.frames → st.mode = .run →
      st.resultTo = x.resultTo ∧ st.id = x.id →
      next? x.mode = some p → Moved c new x (st.goto p) := by
    intro st p hf hm hr hp
    unfold Strand.goto
    split
    · rename_i g rest e
      refine .inl ⟨?_, hr⟩
      show Move c new x.frames x.mode ({ g with point := p } :: rest) st.mode
      rw [← hf, e, hm]
      exact .leave hp
    · rename_i e
      refine .inl ⟨?_, hr⟩
      rw [← hf, e, hm]
      exact .leaveNone
  by_cases owes : x.pending = []
  · cases mode : x.mode with
    | run =>
      unfold stepStrand at ok
      simp only [going, here, room, live, owes, mode, Bool.false_eq_true, ↓reduceIte] at ok
      unfold rowStep at ok
      split at ok
      · cases ok
      · rename_i f fs frames
        have frames : x.frames = f :: fs := frames
        split at ok
        · cases ok
        · rename_i store evs ctl ran
          obtain ⟨stamp, windows, ok⟩ := Machine.stamped ok
          have base := control_moves (c := c)
            (st := { x with steps := x.steps + 1, completed := false, pending := [], mode := .run, windows }) frames rfl
            ⟨_, _, _, _, ran⟩ (new := new) ?_ ok
          rotate_left
          · intro act no
            refine fresh act (fun al => no ?_) running owes mode
            have same : ∀ o, (a.afterStampedRow x.id store evs stamp).counts o = a.counts o := fun o => by
              (rw [Machine.afterStampedRow_eq, Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl
            refine ⟨?_, FrameStep.reservedGrow al.2 fun y => Nat.le_of_eq (by rw [same])⟩
            rw [same]
            exact al.1
          intro t ht
          rcases base t ht with old | moved
          · rw [Machine.afterStampedRow_eq, Machine.noteClaims_strands, Machine.emit_strands] at old
            exact .inl old
          · refine .inr ?_
            unfold Moved at moved ⊢
            rw [mode]
            exact moved
    | joining ids cells next =>
      have e := ReplaySteps.joining_strands going here live room owes mode ok
      intro t ht
      rw [e] at ht
      rcases out_set ht with rfl | old
      · exact .inr (leaves rfl rfl ⟨rfl, rfl⟩ (by simp [mode, next?]))
      · exact .inl old
    | host k dest writes next produced =>
      have e := ReplaySteps.resume_strands going here live room owes mode ok
      intro t ht
      rw [e] at ht
      rcases out_set ht with rfl | old
      · exact .inr (leaves rfl rfl ⟨rfl, rfl⟩ (by simp [mode, next?]))
      · exact .inl old
    | atomic o h seen next =>
      unfold stepStrand at ok
      simp only [going, here, room, live, owes, mode, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [atomicStep] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok
           refine one ?_ (stays rfl ?_ ?_ ?_ ⟨rfl, rfl⟩)
           · first | rfl | exact Machine.emit_strands _ _ _
           · simp [mode, next?]
           · simp [mode, hosting]
           · simp [mode, header?])
        | (cases ok
           refine one ?_ (leaves rfl rfl ⟨rfl, rfl⟩ ?_)
           · first | rfl | exact Machine.emit_strands _ _ _
           · simp [mode, next?])
  · cases p : x.pending with
    | nil => exact absurd p owes
    | cons job rest =>
      rw [stepStrand_pending going here live room p] at ok
      intro t ht
      rcases ReplaySteps.pending_strands ok with ⟨_, _, _, e⟩ | ⟨_, _, e⟩
      all_goals
        rw [e] at ht
        rcases out_set ht with rfl | old
        · exact .inr (stays rfl rfl rfl rfl ⟨rfl, rfl⟩)
        · exact .inl old

/-- Every step of an execution: each strand after it is one there was, or the
step moved or began it from one there was. -/
theorem step_moves {src : StepSource} (step : stepAt c env a src = some n) :
    ∀ t ∈ n.strands, t ∈ a.strands ∨ ∃ x ∈ a.strands, Moved c (Opens a src x) x t := by
  cases src with
  | strand s =>
    obtain ⟨u, es, raw⟩ := stepBy_next step
    have eqn : n = commit u es := ReplaySteps.commitOf step raw
    obtain ⟨_, ⟨x, here, _⟩, _⟩ := stepStrand_next_shape raw
    intro t ht
    rw [eqn] at ht
    have fresh : ∀ act, ¬ FrameStep.Allocated a act → a.ended = none → x.pending = [] → x.mode = .run →
        Opens a (.strand s) x act := fun _ no going owes mode => ⟨no, going, owes, mode, s, rfl, here⟩
    rcases strand_moves here fresh raw t ht with old | moved
    · exact .inl old
    · exact .inr ⟨x, List.mem_of_find?_eq_some here, moved⟩
  | host s =>
    obtain ⟨x, _, _, _, _, _, _, _, here, _⟩ := StepQueue.host_shape step
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    rw [here] at step
    dsimp only at step
    split at step <;> try contradiction
    rename_i mode'
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i u made
    cases step
    have same : u.strands = a.strands := by
      simp only [produce] at made
      generalize hpairs : writePairs _ _ _ _ = result at made
      cases result with
      | error => cases made
      | ok u' =>
        cases made
        show u'.strands = a.strands
        rw [writePairs_strands hpairs, Machine.emit_strands]
    intro t ht
    rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
    · refine .inr ⟨x, List.mem_of_find?_eq_some here, .inl ⟨.still ?_ ?_ ?_, rfl, rfl⟩⟩
      · simp only [mode', next?]
      · simp only [mode', hosting]
      · simp only [mode', header?]
    · rw [same] at old
      exact .inl old
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact fun t ht => .inl ht

end

end CallProof
end Kernel
