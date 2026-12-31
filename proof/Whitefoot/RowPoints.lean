module

public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.RowStops

/-!
# The points an execution's rows are at, and what stops at them

Two facts of the machine alone, for a judgment of a code's rows to be one of
its executions. Each row an execution runs is at a point the code's own rows
lead to from its entry (`Arrives`), and a strand that waits at an atomic
statement waits at the header a row at its frame's point begins it with
(`placed_reaches`). A strand stuck for a reason of chapter 6's or of the
grammar's is stuck at such a row, or at such a header's guard (`stops_at`):
no step the machine makes of its own gives one of those reasons.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-! ## The points rows lead to -/

/-- A row can finish with a control, for some values of its reads: whatever
is true of each of its finishes is true of that control. -/
def Row.MayFinish (ctl : Control P) (row : Row P) : Prop :=
  ∀ Q : Control P → Prop, RowFinishes Q row → Q ctl

/-- The entry of the function a control enters. -/
def Control.entries : Control P → List P
  | .call e _ _ _ => [e]
  | .tail e _ _ => [e]
  | .start e _ _ _ _ => [e]
  | _ => []

/-- The points control reaches directly from a control: the entries of the
function, strand or members it enters, and where its activation goes on. A
return goes to the point its call gave. -/
def Control.reaches (ctl : Control P) : List P :=
  ctl.entries ++ ctl.memberEntries ++ ctl.continuations

/-- The points of a code its rows lead to from its entry, for some values of
their reads. -/
inductive Arrives [Code C P] (c : C) : P → Prop where
  | entry : Arrives c (Code.entry c)
  | next (pt : P) (act : ActId) (ctl : Control P) (n : P) :
      Arrives c pt → (Code.rowAt c pt act).MayFinish ctl → n ∈ ctl.reaches → Arrives c n

namespace RowPoints

theorem mem_entry {ctl : Control P} {n : P} (h : n ∈ ctl.entries) : n ∈ ctl.reaches :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_member {ctl : Control P} {n : P} (h : n ∈ ctl.memberEntries) : n ∈ ctl.reaches :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_next {ctl : Control P} {n : P} (h : n ∈ ctl.continuations) : n ∈ ctl.reaches :=
  List.mem_append_right _ h

variable [Code C P]

/-- What a strand waits for is of a row at its frame's point: the point it
goes on at is one the rows lead to, and the header of an atomic statement is
one that row begins. -/
def ModeOn (c : C) (frames : List (Frame P)) : Mode P → Prop
  | .run => True
  | .joining _ _ next => Arrives c next
  | .host _ _ _ next _ => Arrives c next
  | .atomic o h _ next => Arrives c next ∧
      ∃ f rest, frames = f :: rest ∧ (Code.rowAt c f.point f.act).MayFinish (.atomicBegin o h next)

/-- A strand whose frames are at points the rows lead to. -/
def Placed (c : C) (x : Strand P) : Prop :=
  (∀ g ∈ x.frames, Arrives c g.point) ∧ ModeOn c x.frames x.mode

/-- A machine each of whose strands is placed. -/
def On (c : C) (m : Machine P) : Prop := ∀ y ∈ m.strands, Placed c y

variable {c : C} {env : Env} {m n : Machine P} {st : Strand P} {e : List Effect}

theorem Placed.run {x : Strand P} (mode : x.mode = .run) (frames : ∀ g ∈ x.frames, Arrives c g.point) :
    Placed c x :=
  ⟨frames, by rw [mode]; exact True.intro⟩

theorem Placed.goto {x : Strand P} {p : P} (mode : x.mode = .run) (frames : ∀ g ∈ x.frames, Arrives c g.point)
    (at_ : Arrives c p) : Placed c (x.goto p) := by
  unfold Strand.goto
  split
  · rename_i f rest eq
    refine .run mode fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | old
    · exact at_
    · exact frames g (by rw [eq]; exact List.mem_cons_of_mem _ old)
  · exact .run mode frames

theorem On.keep (on : On c m) (same : n.strands = m.strands) : On c n := by
  unfold On
  rw [same]
  exact on

theorem On.set (on : On c m) {x : Strand P} (px : Placed c x) : On c (m.setStrand x) := by
  intro y hy
  rcases FrameStep.setStrand_mem hy with rfl | old
  · exact px
  · exact on y old

theorem On.append (on : On c m) {z : Strand P} (pz : Placed c z) (more : n.strands = m.strands ++ [z]) :
    On c n := by
  intro y hy
  rw [more] at hy
  rcases List.mem_append.mp hy with old | new
  · exact on y old
  · rw [List.mem_singleton.mp new]
    exact pz

theorem one {p : P} {act : ActId} {o : StrandId} (at_ : Arrives c p) :
    ∀ g ∈ ([{ point := p, act, origin := o }] : List (Frame P)), Arrives c g.point := by
  intro g hg
  rw [List.mem_singleton.mp hg]
  exact at_

theorem On.launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (∀ x ∈ entries, Arrives c x.1) → On c m → On c (startMembers m s o site cells r i entries).1
  | [], _, _, _, on => on
  | (entry, given) :: rest, m, i, at_, on => by
    rw [startMembers_cons]
    refine On.launch s o site cells r rest _ (i + 1) (fun x hx => at_ x (List.mem_cons_of_mem _ hx)) ?_
    unfold startNext
    refine On.keep ?_ (Machine.emit_strands _ _ _)
    exact on.append (.run rfl (one (at_ _ List.mem_cons_self))) rfl

theorem inOrder_frames (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (∀ x ∈ entries, Arrives c x.1) → ∀ g ∈ (inOrderMembers m o site i entries).2, Arrives c g.point
  | [], _, _, _, g, hg => by cases hg
  | (entry, given) :: rest, m, i, at_, g, hg => by
    rw [inOrderMembers_cons] at hg
    rcases List.mem_cons.mp hg with rfl | later
    · exact at_ _ List.mem_cons_self
    · exact inOrder_frames o site rest _ (i + 1) (fun x hx => at_ x (List.mem_cons_of_mem _ hx)) g later

/-- A strand that goes on after the control its row finished with is placed. -/
theorem controlOn {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (on : On c m) (run : st.mode = .run) (here : Arrives c f.point) (callers : ∀ g ∈ fs, Arrives c g.point)
    (may : (Code.rowAt c f.point f.act).MayFinish ctl) (frames : st.frames = f :: fs)
    (h : applyControl env m st f fs ctl accs eff = .next n e) : On c n := by
  have goes : ∀ p ∈ ctl.reaches, Arrives c p := fun p hp => .next _ _ _ p here may hp
  have above : ∀ {g : Frame P}, Arrives c g.point → ∀ x ∈ g :: fs, Arrives c x.point := by
    intro g hg x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact hg
    · exact callers x old
  cases ctl <;> simp only [applyControl] at h
  case goto next =>
    cases h
    exact on.set (.run run (above (goes next (mem_next List.mem_cons_self))))
  case call entry args dests resume =>
    cases h
    refine On.set (on.keep (by simp only [OwnStep.setCounts_strands, Machine.emit_strands])) (.run run ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact goes entry (mem_entry List.mem_cons_self)
    · exact above (goes resume (mem_next List.mem_cons_self)) x old
  case ret results =>
    split at h
    · cases h
    split at h
    · cases h
      exact on.keep (Machine.emit_strands _ _ _)
    cases fs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · split at h
        · cases h
        · split at h
          · split at h
            · split at h
              · rename_i hw
                cases h
                exact On.set (on.keep (lifecycleWrite_strands hw)) (.run run (fun _ hx => by cases hx))
              · cases h
            · cases h
          · cases h
      · cases h
        exact On.set (on.keep (Machine.lastReturn_strands _ _ _)) (.run run (fun _ hx => by cases hx))
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · rename_i hw
        cases h
        exact On.set (on.keep ((writePairs_strands hw).trans (Machine.emit_strands _ _ _))) (.run run callers)
      · cases h
  case tail entry args rel =>
    split at h
    · cases h
    split at h
    · cases h
    cases h
    exact On.set (on.keep (by simp only [OwnStep.setCounts_strands, Machine.emit_strands]))
      (.run run (above (goes entry (mem_entry List.mem_cons_self))))
  case start entry args dest next walk =>
    cases h
    refine On.set (On.keep ?_ (Machine.emit_strands _ _ _))
      (.run run (above (goes next (mem_next List.mem_cons_self))))
    exact on.append (.run rfl (one (goes entry (mem_entry List.mem_cons_self)))) rfl
  case join next =>
    cases h
    exact on.set ⟨above here, goes next (mem_next List.mem_cons_self)⟩
  case joinOne dest next =>
    split at h
    · cases h
      exact on.set ⟨above here, goes next (mem_next List.mem_cons_self)⟩
    · cases h
  case overlap members cells next =>
    have entries : ∀ x ∈ members, Arrives c x.1 := fun x hx =>
      goes x.1 (mem_member (List.mem_map.mpr ⟨x, hx, rfl⟩))
    have at_ : Arrives c next := goes next (mem_next List.mem_cons_self)
    split at h
    · cases h
      refine On.set ?_ ?_
      · exact On.launch _ _ _ _ _ members (m.setCounts _ _) _ entries (On.keep on rfl)
      refine ⟨?_, at_⟩
      show ∀ g ∈ st.frames, Arrives c g.point
      rw [frames]
      exact above here
    · cases h
      refine On.set (On.keep on ?_) ?_
      · exact (Machine.emit_strands _ _ _).trans
          ((OwnStep.inOrderMembers_strands _ _ _ (m.setCounts _ _) _).trans rfl)
      refine .run run fun g hg => ?_
      rcases List.mem_append.mp hg with member | old
      · exact inOrder_frames _ _ _ _ _ entries g member
      · exact above at_ g old
  case create kind walk value dest next =>
    split at h
    · rename_i hc
      cases h
      exact On.set (on.keep (create_strands hc)) (.run run (above (goes next (mem_next List.mem_cons_self))))
    · cases h
  case share o dest next =>
    split at h
    · rename_i hc
      cases h
      exact On.set (on.keep (OwnStep.share_strands hc)) (.run run (above (goes next (mem_next List.mem_cons_self))))
    · cases h
  case close handle dest next =>
    split at h
    · rename_i hc
      cases h
      exact On.set (on.keep (OwnStep.close_strands hc)) (.run run (above (goes next (mem_next List.mem_cons_self))))
    · cases h
  case scopeExit ends rel next =>
    split at h
    · cases h
      refine On.set (on.keep ?_) (.run run (above (goes next (mem_next List.mem_cons_self))))
      split
      · rfl
      · exact Machine.emit_strands _ _ _
    · cases h
  case atomicBegin target header next =>
    split at h
    · cases h
    · split at h
      · rename_i hb
        cases h
        refine On.set (on.keep (OwnStep.begins_strands hb))
          ⟨?_, goes next (mem_next List.mem_cons_self), f, fs, frames, may⟩
        show ∀ g ∈ st.frames, Arrives c g.point
        rw [frames]
        exact above here
      · cases h
  case atomicEnd next =>
    split at h
    · rename_i hc
      cases h
      exact On.set (on.keep (OwnStep.complete_strands _ hc))
        (.run run (above (goes next (mem_next List.mem_cons_self))))
    · cases h
  case host fn args waits dest writes next =>
    split at h
    · split at h
      · cases h
      · cases h
        refine On.set ?_ ?_
        · exact On.keep on ((Machine.emit_strands (m.setCounts _ _) _ _).trans rfl)
        have at_ := goes next (mem_next List.mem_cons_self)
        exact ⟨above at_, at_⟩
    · split at h
      · cases h
      · rename_i hp
        split at h
        · rename_i hw
          cases h
          exact On.set (on.keep ((lifecycleWrite_strands hw).trans
            ((writePairs_strands hp).trans (Machine.emit_strands _ _ _))))
            (.run run (above (goes next (mem_next List.mem_cons_self))))
        · cases h
  case input dest next =>
    split at h
    · rename_i hw
      cases h
      exact On.set (on.keep (lifecycleWrite_strands hw)) (.run run (above (goes next (mem_next List.mem_cons_self))))
    · cases h
  case endExecution fn args status =>
    split at h
    · cases h
    · cases h
      exact on.keep (Machine.emit_strands _ _ _)

theorem pendingOn {p : Pending} (on : On c m) (ps : Placed c st) (h : pendingStep m st p = .next n e) :
    On c n := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i hr
      cases h
      exact On.set (on.keep (release_strands hr)) ⟨ps.1, ps.2⟩
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i hr
      cases h
      exact On.set (on.keep (endOfLife_strands hr)) ⟨ps.1, ps.2⟩
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact On.set (on.keep (Machine.emit_strands _ _ _)) ⟨ps.1, ps.2⟩

theorem strandOn {s : StrandId} (on : On c m) (h : stepStrand c env m s = .next n e) : On c n := by
  obtain ⟨hend, ⟨x, look, live⟩, room⟩ := stepStrand_next_shape h
  have px : Placed c x := on x (List.mem_of_find?_eq_some look)
  simp only [stepStrand, hend, look, live, room, Bool.false_eq_true, ↓reduceIte] at h
  cases hp : x.pending with
  | cons p ps =>
    rw [hp] at h
    dsimp only at h
    refine pendingOn on ?_ h
    exact ⟨px.1, px.2⟩
  | nil =>
    rw [hp] at h
    have mode := px.2
    cases hm : x.mode with
    | run =>
      rw [hm] at h
      dsimp only at h
      unfold rowStep at h
      split at h
      · cases h
      · rename_i f fs frames
        have placed : ∀ g ∈ f :: fs, Arrives c g.point := by
          have fr : x.frames = f :: fs := frames
          rw [← fr]
          exact px.1
        split at h
        · cases h
        · rename_i t evs ctl run
          refine controlOn (on.keep ?_) (by first | exact hm | rfl) (placed f List.mem_cons_self)
            (fun g hg => placed g (List.mem_cons_of_mem _ hg)) (fun Q fin => own_execRow_finishes _ fin run)
            (by exact frames) h
          rw [Machine.noteClaims_strands, Machine.emit_strands]
    | joining ids cells next =>
      rw [hm] at h mode
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hr
          split at h
          · rename_i hj
            cases h
            refine On.set (on.keep ?_) (.goto rfl px.1 mode)
            exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ hj).trans
              ((OwnStep.reduceCells_strands _ hr).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    | host k dest writes next produced =>
      rw [hm] at h mode
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hw
          cases h
          exact On.set (on.keep ((lifecycleWrite_strands hw).trans (Machine.emit_strands _ _ _)))
            (.goto rfl px.1 mode)
        · cases h
    | atomic o a seen next =>
      rw [hm] at h mode
      dsimp only at h
      simp only [atomicStep] at h
      split at h
      · split at h
        · cases h
          exact On.set (on.keep (Machine.emit_strands _ _ _)) ⟨px.1, mode⟩
        · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact On.set (on.keep (Machine.emit_strands _ _ _)) (.goto rfl px.1 mode.1)
          · split at h
            · cases h
              exact on.set ⟨px.1, mode⟩
            · cases h

theorem stepOn (on : On c m) {src : StepSource} (step : stepAt c env m src = some n) : On c n := by
  cases src with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨n', e, raw⟩ := stepBy_next step
    rw [ReplaySteps.commitOf step raw]
    exact (strandOn on raw).keep rfl
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i st look
    have px : Placed c st := on st (List.mem_of_find?_eq_some look)
    split at step <;> try contradiction
    rename_i k dest writes next waits
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i b made
    cases step
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok u =>
      change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      have mode := px.2
      rw [waits] at mode
      refine On.keep (m := (u.markHost m.trace.size).setStrand _) (On.set (on.keep ?_) ?_) rfl
      · exact (writePairs_strands hpairs).trans (Machine.emit_strands _ _ _)
      · exact ⟨px.1, mode⟩
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact on.keep rfl

/-- Every strand of a machine an execution reaches is at points the code's
rows lead to, and waits at what a row there finished with. -/
theorem placed_reaches (reach : Reaches c env (Machine.start c) m) : On c m := by
  suffices ∀ {a b : Machine P}, Reaches c env a b → On c a → On c b from this reach (by
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact .run rfl (one .entry))
  intro a b path
  induction path with
  | refl => exact id
  | step _ _ _ _ step _ ih => exact fun on => ih (stepOn on step)

end RowPoints

/-! ## Where a stop of the rows' own is -/

/-- A reason that is neither chapter 6's nor the grammar's. -/
def OthersReason (why : String) : Prop :=
  stuckOwner why ≠ some .typing ∧ stuckOwner why ≠ some .form

instance (why : String) : Decidable (OthersReason why) := by unfold OthersReason; infer_instance

theorem OthersReason.of_owner {why : String} {o : StopOwner} (h : stuckOwner why = some o)
    (typing : o ≠ .typing) (form : o ≠ .form) : OthersReason why :=
  ⟨fun e => typing (Option.some.inj (h.symm.trans e)), fun e => form (Option.some.inj (h.symm.trans e))⟩

namespace RowPoints

section
variable {m : Machine P} {s : StrandId} {why : String}

theorem write_other {hs : List ObjId} {d : Place} {v : Held} (h : lifecycleWrite m s hs d v = .error why) :
    OthersReason why := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
  · cases h
    decide +kernel

theorem pairs_other {hs : List ObjId} : ∀ {ws : List (Place × Held)} {m : Machine P},
    writePairs m s hs ws = .error why → OthersReason why
  | [], m, h => by cases h
  | (p, v) :: ws, m, h => by
    rw [writePairs] at h
    split at h
    · exact pairs_other h
    · rename_i hw
      cases h
      exact write_other hw

theorem create_other {hs : List ObjId} {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {d : Place}
    (h : create m s hs o k w v d = .error why) : OthersReason why := by
  simp only [create] at h
  exact write_other h

theorem share_other {hs : List ObjId} {o : ObjId} {d : Place} (h : share m s hs o d = .error why) :
    OthersReason why := by
  simp only [share] at h
  split at h
  · split at h
    · exact write_other h
    · cases h
      decide +kernel
  · cases h
    decide +kernel

theorem end_other {o : ObjId} {r : Option Place} (h : endHandle m s o r = .error why) : OthersReason why := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

theorem ends_other : ∀ {os : List ObjId} {m : Machine P}, endHandles m s os = .error why → OthersReason why
  | [], m, h => by cases h
  | o :: os, m, h => by
    rw [endHandles] at h
    split at h
    · rename_i he
      cases h
      exact end_other he
    · split at h
      · rename_i he
        cases h
        exact ends_other he
      · cases h

theorem complete_other : ∀ {os : List ObjId} {m : Machine P},
    completeStatement m s os = .error why → OthersReason why
  | [], m, h => by cases h
  | o :: os, m, h => by
    rw [completeStatement] at h
    split at h
    · rename_i he
      cases h
      exact end_other he
    · split at h
      · rename_i he
        cases h
        exact complete_other he
      · cases h

theorem close_other {hs : List ObjId} {x d : Place} (h : close m s hs x d = .error why) : OthersReason why := by
  simp only [close] at h
  repeat' split at h
  all_goals first
    | exact end_other h
    | (cases h; decide +kernel)

theorem begin_other {o : ObjId} (h : beginStatement m s o = .error why) : OthersReason why := by
  simp only [beginStatement] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

theorem begins_other : ∀ {os : List ObjId} {m : Machine P}, beginStatements m s os = .error why → OthersReason why
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [beginStatements] at h
    split at h
    · rename_i he
      cases h
      exact begin_other he
    · exact begins_other h

theorem release_other {w : Owned → List ObjId} {p : Place} (h : release w m s p = .error why) :
    OthersReason why := by
  simp only [release] at h
  split at h
  · split at h
    · cases h
    · cases h
    · exact ends_other h
  · cases h
    decide +kernel

theorem life_other {o : ObjId} {r : Option Place} (h : endOfLife m s o r = .error why) : OthersReason why := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

theorem cell_other {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (h : reduceCell m s r acts cl = .error why) : OthersReason why := by
  simp only [reduceCell] at h
  repeat' split at h
  all_goals first
    | exact write_other h
    | (cases h; done)
    | (cases h; decide +kernel)

theorem parts_other {r : StrandReach} {acts : List ActId} : ∀ {parts : List CellPart} {m : Machine P},
    reduceParts m s r acts parts = .error why → OthersReason why
  | [], m, h => by cases h
  | cl :: cs, m, h => by
    rw [reduceParts] at h
    split at h
    · exact parts_other h
    · rename_i he
      cases h
      exact cell_other he

theorem cells_other {r : StrandReach} {acts : List ActId} {cells : List Cell} {m : Machine P} {i : Nat}
    (h : reduceCells m s r acts i cells = .error why) : OthersReason why :=
  parts_other h

theorem results_other {r : StrandReach} : ∀ {ids : List StrandId} {m : Machine P},
    joinResults m s r ids = .error why → OthersReason why
  | [], m, h => by cases h
  | i :: is, m, h => by
    rw [joinResults] at h
    split at h
    · split at h
      · split at h
        · exact results_other h
        · rename_i he
          cases h
          exact write_other he
      · cases h
        decide +kernel
      · exact results_other h
    · exact results_other h

/-- No control the machine carries out gives a reason of the rows' own. -/
theorem control_other {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .stop (.stuck why)) : OthersReason why := by
  cases ctl <;> simp only [applyControl] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)
    | (cases h
       first
         | exact write_other (by assumption)
         | exact pairs_other (by assumption)
         | exact create_other (by assumption)
         | exact share_other (by assumption)
         | exact close_other (by assumption)
         | exact begins_other (by assumption)
         | exact complete_other (by assumption))

theorem pending_other {st : Strand P} {p : Pending} (h : pendingStep m st p = .stop (.stuck why)) :
    OthersReason why := by
  cases p <;> simp only [pendingStep] at h <;> split at h
  · cases h
  · rename_i he
    cases h
    exact release_other he
  · cases h
  · rename_i he
    cases h
    exact life_other he
  · cases h
    decide +kernel
  · cases h

end

variable [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId} {why : String}

/-- A strand stuck for a reason of the rows' own is stuck at the row of its
running frame, or at the test of the atomic statement it waits at. -/
theorem stop_source (h : stepStrand c env m s = .stop (.stuck why)) (own : ¬ OthersReason why) :
    ∃ x, m.ended = none ∧ m.strand? s = some x ∧ x.completed = false ∧ x.pending = [] ∧
      ((x.mode = .run ∧ ∃ f fs, x.frames = f :: fs ∧
          execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) ∨
        ∃ o hd seen next, x.mode = .atomic o hd seen next ∧ hd.words.length ≤ seen.length ∧
          (hd.held o).any (fun i => m.strands.any fun y => y.id != x.id && y.holding.contains i) = false ∧
          evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .error why) := by
  cases live : m.ended with
  | some v => simp [stepStrand, live] at h
  | none =>
  cases hs : m.strand? s with
  | none => simp [stepStrand, live, hs] at h
  | some x =>
  cases hc : x.completed with
  | true => simp [stepStrand, live, hs, hc] at h
  | false =>
  cases hx : m.exhausted env with
  | true => simp [stepStrand, live, hs, hc, hx] at h
  | false =>
  simp only [stepStrand, live, hs, hc, hx, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨x, rfl, rfl, hc, ?_⟩
  cases hp : x.pending with
  | cons p ps =>
    rw [hp] at h
    exact absurd (pending_other h) own
  | nil =>
    refine ⟨rfl, ?_⟩
    rw [hp] at h
    cases hm : x.mode with
    | run =>
      rw [hm] at h
      dsimp only at h
      unfold rowStep at h
      split at h
      · cases h
        exact absurd (by decide +kernel) own
      · rename_i f fs frames
        split at h
        · rename_i stuck
          cases h
          exact .inl ⟨rfl, f, fs, frames, stuck⟩
        · exact absurd (control_other h) own
    | joining ids cells next =>
      rw [hm] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · rename_i he
            cases h
            exact absurd (results_other he) own
        · rename_i he
          cases h
          exact absurd (cells_other he) own
    | host k dest writes next produced =>
      rw [hm] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i he
          cases h
          exact absurd (write_other he) own
    | atomic o a seen next =>
      rw [hm] at h
      dsimp only at h
      simp only [atomicStep] at h
      split at h
      · split at h
        · cases h
        · cases h
          exact absurd (by decide +kernel) own
      · rename_i none'
        split at h
        · cases h
        · rename_i others
          split at h
          · rename_i he
            cases h
            exact .inr ⟨o, a, seen, next, rfl, List.getElem?_eq_none_iff.mp none', Bool.eq_false_iff.mpr others, he⟩
          · cases h
          · split at h <;> cases h

end RowPoints

/-- A strand of an execution stuck for a reason of the rows' own is stuck at
the row of a point the code's rows lead to, or at the test of a header such a
row begins an atomic statement with. -/
theorem stops_at [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId} {why : String}
    (reach : Reaches c env (Machine.start c) m) (h : stepStrand c env m s = .stop (.stuck why))
    (own : ¬ OthersReason why) :
    ∃ x f fs, m.ended = none ∧ m.strand? s = some x ∧ x.completed = false ∧ x.pending = [] ∧ x.frames = f :: fs ∧
      Arrives c f.point ∧
      ((x.mode = .run ∧ execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) ∨
        ∃ o hd seen next, x.mode = .atomic o hd seen next ∧ hd.words.length ≤ seen.length ∧
          (hd.held o).any (fun i => m.strands.any fun y => y.id != x.id && y.holding.contains i) = false ∧
          (Code.rowAt c f.point f.act).MayFinish (.atomicBegin o hd next) ∧
          evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .error why) := by
  obtain ⟨x, running, look, live, none', stuck⟩ := RowPoints.stop_source h own
  obtain ⟨placed, mode⟩ := RowPoints.placed_reaches reach x (List.mem_of_find?_eq_some look)
  rcases stuck with ⟨run, f, fs, frames, row⟩ | ⟨o, hd, seen, next, waits, all, others, test⟩
  · exact ⟨x, f, fs, running, look, live, none', frames, placed f (by rw [frames]; exact List.mem_cons_self), .inl ⟨run, row⟩⟩
  · rw [waits] at mode
    obtain ⟨_, f, fs, frames, may⟩ := mode
    exact ⟨x, f, fs, running, look, live, none', frames, placed f (by rw [frames]; exact List.mem_cons_self),
      .inr ⟨o, hd, seen, next, waits, all, others, may, test⟩⟩

end Kernel
