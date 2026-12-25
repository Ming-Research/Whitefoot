import Whitefoot.ConcurrencyProof.HostWaits
import Whitefoot.ConcurrencyProof.ReplaySteps
import Whitefoot.Realize

/-!
# What one step does to a strand's frames and mode

Each step of an execution leaves every strand as it was, changes the frames
and the mode of one strand in one of a few ways (`Move`), or begins strands
of one frame (`Born`): `step_moves`. The case split over the machine's
controls is here alone; an invariant of each strand's frames is an induction
over these moves. The lemma names no program, layout or body.
-/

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

/-- What a step does to the frames and the mode of the strand it is of. -/
inductive Move [Code C P] (c : C) : List (Frame P) → Mode P → List (Frame P) → Mode P → Prop where
  /-- The frames stay, and so do where the mode goes on and the header it
  judges. -/
  | still {fs : List (Frame P)} {md md' : Mode P} :
      next? md' = next? md → hosting md' = hosting md → header? md' = header? md → Move c fs md fs md'
  /-- The strand leaves its mode for the point the mode names. -/
  | leave {f : Frame P} {fs : List (Frame P)} {md : Mode P} {n : P} :
      next? md = some n → Move c (f :: fs) md ({ f with point := n } :: fs) .run
  | leaveNone {md : Mode P} : Move c [] md [] .run
  /-- The head goes on in its activation. -/
  | next {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {n : P} {kids : List StrandId} :
      Ends c f ctl → n ∈ ctl.continuations →
      Move c (f :: fs) .run ({ f with point := n, children := kids } :: fs) .run
  /-- The head enters a mode that names where it goes on; a host call that
  waits is entered at one, and an atomic statement at its begin. -/
  | enter {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {md : Mode P} {n : P} {kids : List StrandId} :
      Ends c f ctl → n ∈ ctl.continuations → next? md = some n →
      (hosting md = true → ∃ fn args dest writes next, ctl = .host fn args true dest writes next) →
      (∀ h, header? md = some h → ∃ o next, ctl = .atomicBegin o h next) →
      Move c (f :: fs) .run ({ f with children := kids } :: fs) md
  | call {f : Frame P} {fs : List (Frame P)} {entry resume : P} {args : List (String × Held)}
      {dests : List Place} {act : ActId} :
      Ends c f (.call entry args dests resume) →
      Move c (f :: fs) .run
        ({ point := entry, act, dests, origin := f.origin } :: { f with point := resume } :: fs) .run
  /-- The members of an overlap site run in order. -/
  | inOrder {f : Frame P} {fs : List (Frame P)} {members : List (P × List (String × Held))} {cells : List Cell}
      {n : P} {gs : List (Frame P)} :
      Ends c f (.overlap members cells n) → (∀ g ∈ gs, g.point ∈ members.map (·.1) ∧ g.dests = []) →
      Move c (f :: fs) .run (gs ++ { f with point := n } :: fs) .run
  | ret {f : Frame P} {fs : List (Frame P)} {results : List Owned} :
      Ends c f (.ret results) → Move c (f :: fs) .run fs .run
  | tail {f : Frame P} {fs : List (Frame P)} {entry : P} {args : List (String × Held)}
      {rel : List (Place × (Owned → List ObjId))} {act : ActId} :
      Ends c f (.tail entry args rel) →
      Move c (f :: fs) .run ({ point := entry, act, dests := f.dests, origin := f.origin } :: fs) .run

/-- A strand a step of a strand with the frames `fs` begins: a context a
start begins, or a member of an overlap site. -/
def Born [Code C P] (c : C) (fs : List (Frame P)) (y : Strand P) : Prop :=
  y.mode = .run ∧ ∃ f rest g, fs = f :: rest ∧ y.frames = [g] ∧ g.dests = [] ∧
    ((∃ entry args dest next walk, Ends c f (.start entry args dest next walk) ∧ g.point = entry ∧
        y.resultTo = dest) ∨
      ∃ members cells next, Ends c f (.overlap members cells next) ∧ g.point ∈ members.map (·.1) ∧
        y.resultTo = none)

/-- A strand after a step of the strand `x`: a strand there was, `x` moved,
or one the step began. -/
def Moved [Code C P] (c : C) (x y : Strand P) : Prop :=
  (Move c x.frames x.mode y.frames y.mode ∧ y.resultTo = x.resultTo) ∨ Born c x.frames y

variable {a m n : Machine P} {s : StrandId}

section
variable [Code C P] {c : C} {env : Env}

theorem out_set {xs : List (Strand P)} {X t : Strand P} (h : t ∈ Strands.setL xs X) : t = X ∨ t ∈ xs := by
  obtain ⟨z, hz, e⟩ := List.mem_map.mp h
  split at e
  · exact .inl e.symm
  · exact .inr (e ▸ hz)

/-- The strands `startMembers` begins. -/
theorem members_born (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ t ∈ (startMembers m y o site cells r i entries).1.strands, t ∈ m.strands ∨
        (t.mode = .run ∧ t.resultTo = none ∧ ∃ g, t.frames = [g] ∧ g.dests = [] ∧ g.point ∈ entries.map (·.1))
  | [], _, _ => fun _ h => .inl h
  | (entry, args) :: rest, m, i => by
    intro t ht
    rw [startMembers_cons] at ht
    rcases members_born y o site cells r rest _ _ t ht with old | ⟨mode, to, g, e, d, mem⟩
    · have old : t ∈ (startNext m y o site cells r i entry args).strands := old
      unfold startNext at old
      rw [Machine.emit_strands] at old
      rcases List.mem_append.mp old with old | new
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp new
        exact .inr ⟨rfl, rfl, _, rfl, rfl, List.mem_cons_self⟩
    · exact .inr ⟨mode, to, g, e, d, List.mem_cons_of_mem _ mem⟩

/-- The frames `inOrderMembers` gives. -/
theorem inOrder_points (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ g ∈ (inOrderMembers m o site i entries).2, g.point ∈ entries.map (·.1) ∧ g.dests = []
  | [], _, _ => by simp [inOrderMembers]
  | (entry, args) :: rest, m, i => by
    intro g hg
    rw [inOrderMembers_cons] at hg
    rcases List.mem_cons.mp hg with rfl | later
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨mem, d⟩ := inOrder_points o site rest _ _ g later
      exact ⟨List.mem_cons_of_mem _ mem, d⟩

/-- A control's step: every strand after it is one there was, the strand
`st` moved, or one the control began. -/
theorem control_moves {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff es : List Effect} (frames : st.frames = f :: fs) (run : st.mode = .run) (ends : Ends c f ctl)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    ∀ t ∈ n.strands, t ∈ m.strands ∨ Moved c st t := by
  have goes : ∀ {X : Strand P} {p : P} {kids : List StrandId}, p ∈ ctl.continuations →
      X.frames = { f with point := p, children := kids } :: fs → X.mode = st.mode → X.resultTo = st.resultTo →
      Moved c st X := by
    intro X p kids mem hf hm hr
    refine .inl ⟨?_, hr⟩
    rw [frames, hf, hm, run]
    exact .next ends mem
  have enters : ∀ {X : Strand P} {p : P} {kids : List StrandId}, p ∈ ctl.continuations →
      X.frames = { f with children := kids } :: fs → next? X.mode = some p →
      (hosting X.mode = true → ∃ fn args dest writes next, ctl = .host fn args true dest writes next) →
      (∀ h, header? X.mode = some h → ∃ o next, ctl = .atomicBegin o h next) →
      X.resultTo = st.resultTo → Moved c st X := by
    intro X p kids mem hf hm hh hg hr
    refine .inl ⟨?_, hr⟩
    rw [frames, hf, run]
    exact .enter ends mem hm hh hg
  have one : ∀ {X : Strand P}, n.strands = Strands.setL m.strands X → Moved c st X →
      ∀ t ∈ n.strands, t ∈ m.strands ∨ Moved c st t := by
    intro X e h t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr h
    · exact .inl old
  cases ctl with
  | goto p => exact one (Strands.goto_strands ok) (goes List.mem_cons_self rfl rfl rfl)
  | call entry args dests resume =>
    refine one (Strands.call_strands ok) (.inl ⟨?_, rfl⟩)
    rw [frames]
    show Move c (f :: fs) st.mode _ st.mode
    rw [run]
    exact .call ends
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨rfl, _, _, e⟩ | ⟨rfl, _, _, e⟩ | ⟨g, rest, rfl, e⟩
    · intro t ht
      rw [same] at ht
      exact .inl ht
    all_goals
      refine one e (.inl ⟨?_, rfl⟩)
      rw [frames]
      show Move c (f :: _) st.mode _ st.mode
      rw [run]
      exact .ret ends
  | tail entry args rel =>
    refine one (ReplaySteps.tail_strands ok) (.inl ⟨?_, rfl⟩)
    rw [frames]
    show Move c (f :: fs) st.mode _ st.mode
    rw [run]
    exact .tail ends
  | start entry args dest next walk =>
    obtain ⟨S, e, _, hf, to, mode, _⟩ := Strands.start_strands ok
    intro t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr (goes List.mem_cons_self rfl rfl rfl)
    · rcases List.mem_append.mp old with old | new
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp new
        exact .inr (.inr ⟨mode, f, fs, _, frames, hf, rfl, .inl ⟨entry, args, dest, next, walk, ends, rfl, to⟩⟩)
  | join next =>
    exact one (Strands.join_strands ok) (enters List.mem_cons_self rfl rfl (by simp [hosting]) (by simp [header?]) rfl)
  | joinOne dest next =>
    obtain ⟨_, _, _, _, _, e⟩ := Strands.joinOne_strands ok
    exact one e (enters List.mem_cons_self rfl rfl (by simp [hosting]) (by simp [header?]) rfl)
  | overlap members cells next =>
    cases choice : env.overlap f.origin (m.counts f.origin).sites with
    | false =>
      refine one (ReplaySteps.inOrder_strands choice ok) (.inl ⟨?_, rfl⟩)
      rw [frames]
      show Move c (f :: fs) st.mode _ st.mode
      rw [run]
      exact .inOrder ends (inOrder_points _ _ _ _ _)
    | true =>
      simp only [applyControl, choice, ↓reduceIte] at ok
      cases ok
      intro t ht
      rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
      · refine .inr (enters (p := next) (kids := f.children) List.mem_cons_self frames rfl ?_ ?_ rfl)
        · simp [hosting]
        · simp [header?]
      · rcases members_born _ _ _ _ _ _ _ _ t old with old | ⟨mode, to, g, hf, d, mem⟩
        · exact .inl old
        · exact .inr (.inr ⟨mode, f, fs, g, frames, hf, d, .inr ⟨members, cells, next, ends, mem, to⟩⟩)
  | create kind walk value dest next =>
    exact one (Strands.ctlCreate_strands ok) (goes List.mem_cons_self rfl rfl rfl)
  | share o dest next => exact one (Strands.ctlShare_strands ok) (goes List.mem_cons_self rfl rfl rfl)
  | close handle dest next =>
    obtain ⟨_, _, _, e⟩ := ReplaySteps.close_strands ok
    exact one e (goes List.mem_cons_self rfl rfl rfl)
  | scopeExit ends' rel next =>
    obtain ⟨_, e⟩ := Strands.scopeExit_strands ok
    exact one e (goes List.mem_cons_self rfl rfl rfl)
  | atomicBegin target header next =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicBegin_strands ok
    exact one e (enters (kids := f.children) List.mem_cons_self frames rfl (by simp [hosting])
      (fun h same => by
        obtain rfl : header = h := Option.some.inj same
        exact ⟨_, _, rfl⟩) rfl)
  | atomicEnd next =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicEnd_strands ok
    exact one e (goes List.mem_cons_self rfl rfl rfl)
  | host fn args waits dest writes next =>
    cases waits with
    | false => exact one (ReplaySteps.hostNow_strands rfl ok) (goes List.mem_cons_self rfl rfl rfl)
    | true =>
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        intro t ht
        rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
        · exact .inr (enters (kids := f.children) List.mem_cons_self frames rfl
            (fun _ => ⟨_, _, _, _, _, rfl⟩) (by simp [header?]) rfl)
        · rw [Machine.emit_strands, Strands.setCounts_strands] at old
          exact .inl old
  | input dest next => exact one (ReplaySteps.input_strands ok) (goes List.mem_cons_self rfl rfl rfl)
  | endExecution fn args status =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      intro t ht
      rw [Strands.setCounts_strands, Machine.emit_strands] at ht
      exact .inl ht

/-- A step of a strand moves it and begins strands, and leaves the others. -/
theorem strand_moves {x : Strand P} {es : List Effect} (here : a.strand? s = some x)
    (ok : stepStrand c env a s = .next n es) : ∀ t ∈ n.strands, t ∈ a.strands ∨ Moved c x t := by
  obtain ⟨going, ⟨x', here', live⟩, room⟩ := stepStrand_next_shape ok
  obtain rfl := Option.some.inj (here.symm.trans here')
  have one : ∀ {m : Machine P} {X : Strand P}, m.strands = a.strands → Moved c x X →
      ∀ t ∈ (m.setStrand X).strands, t ∈ a.strands ∨ Moved c x t := by
    intro m X e h t ht
    rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
    · exact .inr h
    · rw [e] at old
      exact .inl old
  have stays : ∀ {X : Strand P}, X.frames = x.frames → next? X.mode = next? x.mode →
      hosting X.mode = hosting x.mode → header? X.mode = header? x.mode → X.resultTo = x.resultTo →
      Moved c x X := by
    intro X hf hn hh hg hr
    refine .inl ⟨?_, hr⟩
    rw [hf]
    exact .still hn hh hg
  have leaves : ∀ {st : Strand P} {p : P}, st.frames = x.frames → st.mode = .run → st.resultTo = x.resultTo →
      next? x.mode = some p → Moved c x (st.goto p) := by
    intro st p hf hm hr hp
    unfold Strand.goto
    split
    · rename_i g rest e
      refine .inl ⟨?_, hr⟩
      show Move c x.frames x.mode ({ g with point := p } :: rest) st.mode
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
          have base := control_moves (c := c)
            (st := { x with steps := x.steps + 1, completed := false, pending := [], mode := .run }) frames rfl
            ⟨_, _, _, _, ran⟩ ok
          intro t ht
          rcases base t ht with old | moved
          · rw [Machine.noteClaims_strands, Machine.emit_strands] at old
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
      · exact .inr (leaves rfl rfl rfl (by simp [mode, next?]))
      · exact .inl old
    | host k dest writes next produced =>
      have e := ReplaySteps.resume_strands going here live room owes mode ok
      intro t ht
      rw [e] at ht
      rcases out_set ht with rfl | old
      · exact .inr (leaves rfl rfl rfl (by simp [mode, next?]))
      · exact .inl old
    | atomic o h seen next =>
      unfold stepStrand at ok
      simp only [going, here, room, live, owes, mode, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [atomicStep] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok
           refine one ?_ (stays rfl ?_ ?_ ?_ rfl)
           · first | rfl | exact Machine.emit_strands _ _ _
           · simp [mode, next?]
           · simp [mode, hosting]
           · simp [mode, header?])
        | (cases ok
           refine one ?_ (leaves rfl rfl rfl ?_)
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
        · exact .inr (stays rfl rfl rfl rfl rfl)
        · exact .inl old

/-- Every step of an execution: each strand after it is one there was, or the
step moved or began it from one there was. -/
theorem step_moves {src : StepSource} (step : stepAt c env a src = some n) :
    ∀ t ∈ n.strands, t ∈ a.strands ∨ ∃ x ∈ a.strands, Moved c x t := by
  cases src with
  | strand s =>
    obtain ⟨u, es, raw⟩ := stepBy_next step
    have eqn : n = commit u es := ReplaySteps.commitOf step raw
    obtain ⟨_, ⟨x, here, _⟩, _⟩ := stepStrand_next_shape raw
    intro t ht
    rw [eqn] at ht
    rcases strand_moves here raw t ht with old | moved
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
    · refine .inr ⟨x, List.mem_of_find?_eq_some here, .inl ⟨.still ?_ ?_ ?_, rfl⟩⟩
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
