module

public import Whitefoot.RowReasons.Defs
public import Whitefoot.ConcurrencyProof.FirstFrames
public import Whitefoot.ConcurrencyProof.MembersNeverWait
public import Whitefoot.ConcurrencyProof.RunningFrames
public import Whitefoot.OwnProofs.Stops
public import Whitefoot.Realizes

/-!
# Why a strand of a source's code is stuck

In an execution of a source's code each point a strand goes on at is of the
source, or a member's entry or return at its site, and each begun statement's guard is one the rows give (`Strand.Settled`).
So each reason a strand is stuck for has an owner, and is none of those the code
excludes, where no member's next step waits (`SourceStops.fine`); and it is one
a row may give, or one the machine gives at a start's join, at a site's join, at an atomic
statement's beginning, at its guard or where a member waits
(`SourceStops.stopped`). `SourceJoins.lean` gives both of the code of an
accepted source.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- What a mode of a source's code goes on at, and with. -/
def Mode.Settled (G : P → Prop) : Mode P → Prop
  | .run => True
  | .joining _ _ n => G n
  | .host _ _ _ n _ => G n
  | .atomic _ h _ n => h.Settled ∧ G n

/-- Each point of a strand satisfies `G`, and its mode is one a source's code
gives. -/
def Strand.Settled (G : P → Prop) (st : Strand P) : Prop := (∀ f ∈ st.frames, G f.point) ∧ st.mode.Settled G

def Machine.SettledIn (G : P → Prop) (m : Machine P) : Prop := ∀ st ∈ m.strands, st.Settled G

/-- The code gives only settled controls and `RowFine` reasons at the points of
`G`, and starts at one. -/
structure RowsSettle [Code C P] (c : C) (G : P → Prop) : Prop where
  entry : G (Code.entry c)
  rows : ∀ pt act, G pt → RowEnds (Control.Settled G) RowFine (Code.rowAt c pt act)

namespace SourceStops

open FrameStep StepWalk ReadyArrivalsProof

variable {G : P → Prop} {m n : Machine P}

/-! ## The invariant through a step -/

private theorem keep (h : m.SettledIn G) (same : n.strands = m.strands) : n.SettledIn G := by
  intro st hst
  rw [same] at hst
  exact h st hst

private theorem left (m : Machine P) (s : StrandId) (ks : List EvKind) (act : ActId) :
    ((m.emit s ks).dropActivation act).strands = m.strands := Machine.emit_strands m s ks

private theorem set (h : m.SettledIn G) {y : Strand P} (hy : y.Settled G) : (m.setStrand y).SettledIn G := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  split
  · exact hy
  · exact h z hz

private theorem append (h : m.SettledIn G) {y : Strand P} (same : n.strands = m.strands ++ [y])
    (hy : y.Settled G) : n.SettledIn G := by
  intro x hx
  rw [same] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · obtain rfl := List.mem_singleton.mp hx
    exact hy

private theorem cons {f : Frame P} {fs : List (Frame P)} (hf : G f.point) (hfs : ∀ g ∈ fs, G g.point) :
    ∀ g ∈ f :: fs, G g.point :=
  List.forall_mem_cons.mpr ⟨hf, hfs⟩

private theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), m.SettledIn G →
      (∀ e ∈ entries, G e.1) → (startMembers m s o site cells r i entries).1.SettledIn G
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    rw [startMembers_cons]
    refine launch s o site cells r rest (i + 1) _ ?_ fun e he => good e (List.mem_cons_of_mem _ he)
    unfold startNext
    refine keep ?_ (Machine.emit_strands _ _ _)
    exact append h rfl ⟨cons (good _ List.mem_cons_self) (fun _ mem => by cases mem), True.intro⟩

private theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), m.SettledIn G →
      (∀ e ∈ entries, G e.1) → (inOrderMembers m o site i entries).1.SettledIn G ∧
        ∀ g ∈ (inOrderMembers m o site i entries).2, G g.point
  | [], _, _, h, _ => ⟨h, fun _ mem => by cases mem⟩
  | (entry, args) :: rest, i, m, h, good => by
    rw [inOrderMembers_cons]
    obtain ⟨settled, frames⟩ := inOrder o site rest (i + 1) (inOrderNext m o site i args) (keep h rfl)
      fun e he => good e (List.mem_cons_of_mem _ he)
    exact ⟨settled, cons (good _ List.mem_cons_self) frames⟩

private theorem goto {st : Strand P} {next : P} (frames : ∀ f ∈ st.frames, G f.point) (hn : G next)
    (mode : st.mode.Settled G) : (Strand.goto st next).Settled G := by
  unfold Strand.goto
  split
  · rename_i f rest eq
    rw [eq] at frames
    exact ⟨cons hn fun g hg => frames g (List.mem_cons_of_mem _ hg), mode⟩
  · exact ⟨frames, mode⟩

private theorem control {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} (h : applyControl env m st f callers ctl accs eff = .next n e)
    (hm : m.SettledIn G) (hst : st.Settled G) (hf : G f.point) (hc : ∀ g ∈ callers, G g.point)
    (hk : ctl.Settled G) : n.SettledIn G := by
  obtain ⟨hs, mode⟩ := hst
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm ⟨cons hk hc, mode⟩
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    refine set (keep hm ?_) ⟨cons hk.1 (cons hk.2 hc), mode⟩
    exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _)
  | ret results =>
    cases callers <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact keep hm (Machine.emit_strands _ _ _))
      | (cases h
         exact set (keep hm (lifecycleWrite_strands (by assumption))) ⟨fun _ mem => (by cases mem), mode⟩)
      | (cases h
         exact set (keep hm ((writePairs_strands (by assumption)).trans (left _ _ _ _)))
           ⟨hc, mode⟩)
      | (cases h
         exact set (keep hm (Machine.lastReturn_strands _ _ _)) ⟨fun _ mem => (by cases mem), mode⟩)
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (keep hm ?_) ⟨cons hk hc, mode⟩
         exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _))
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    refine set ?_ ⟨cons hk.2 hc, mode⟩
    refine append (y := { id := f.origin ++ [(m.counts f.origin).started],
                          frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
                                       origin := f.origin ++ [(m.counts f.origin).started] }],
                          resultTo := dest, resultRelease := walk }) hm ?_ ⟨cons hk.1 (fun _ mem => by cases mem), True.intro⟩
    exact Machine.emit_strands _ _ _
  | join next =>
    simp only [applyControl] at h
    cases h
    exact set hm ⟨cons hf hc, hk⟩
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set hm ⟨cons hf hc, hk⟩
    · cases h
  | overlap members cells next =>
    obtain ⟨entries, hn⟩ := hk
    simp only [applyControl] at h
    have counted : (m.setCounts f.origin
        { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }).SettledIn G := keep hm rfl
    split at h
    · cases h
      exact set (keep (launch _ _ _ _ _ members 0 _ counted entries) rfl) ⟨hs, hn⟩
    · cases h
      obtain ⟨settled, frames⟩ := inOrder f.origin (m.counts f.origin).sites members 0 _ counted entries
      refine set (keep settled (Machine.emit_strands _ _ _)) ⟨?_, mode⟩
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact frames g hg
      · exact cons (f := { f with point := next }) hn hc g hg
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm ((OwnStep.setCounts_strands _ _ _).trans (create_strands (by assumption)))) ⟨cons hk hc, mode⟩
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.share_strands (by assumption))) ⟨cons hk hc, mode⟩
    · cases h
  | close handle dest next => exact hk.elim
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set (keep hm ?_) ⟨cons hk hc, mode⟩
      split
      · rfl
      · exact Machine.emit_strands _ _ _
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact set (keep hm (OwnStep.begins_strands (by assumption))) ⟨hs, hk⟩)
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.complete_strands _ (by assumption))) ⟨cons hk hc, mode⟩
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine set (keep hm ?_) ⟨cons hk hc, hk⟩
        exact (Machine.emit_strands _ _ _).trans rfl
    · split at h
      · cases h
      · rename_i wrote
        split at h
        · rename_i stored
          cases h
          exact set (keep hm ((lifecycleWrite_strands stored).trans ((writePairs_strands wrote).trans
            ((Machine.emit_strands _ _ _).trans rfl)))) ⟨cons hk hc, mode⟩
        · cases h
  | input => exact hk.elim
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact keep hm ((OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans rfl))

private theorem owed {st : Strand P} {p : Pending} {e : List Effect} (h : pendingStep m st p = .next n e)
    (hm : m.SettledIn G) (hst : st.Settled G) : n.SettledIn G := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · cases h
      exact set (keep hm (release_strands (by assumption))) hst
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · cases h
      exact set (keep hm (endOfLife_strands (by assumption))) hst
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact set (keep hm (Machine.emit_strands _ _ _)) hst

variable [Code C P] {c : C} {env : Env}

/-- Each row that a strand of machine `m` runs at a point of `G` ends in a
settled control. -/
def RowsSettledAt (c : C) (env : Env) (G : P → Prop) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (events : List RowEvent)
    (k : Control P), RunningFrame c env m s st f → G f.point →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events k → k.Settled G

/-- Each row that a strand of a reached machine runs at a point of `G` ends in
a settled control. -/
def RowsRunSettled (c : C) (env : Env) (G : P → Prop) : Prop :=
  ∀ m : Machine P, RowsSettledAt c env G m

private theorem own (rows : RowsSettledAt c env G m) (reach : Reaches c env (Machine.start c) m) {s : StrandId}
    {e : List Effect} (h : stepStrand c env m s = .next n e) (hm : m.SettledIn G) : n.SettledIn G := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have hst : st.Settled G := hm st (List.mem_of_find?_eq_some hs)
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact owed h hm hst
  · rename_i owes
    split at h
    · rename_i mode
      simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers eq
        have eq : st.frames = f :: callers := eq
        have frames : ∀ g ∈ f :: callers, G g.point := by
          rw [← eq]
          exact hst.1
        split at h
        · cases h
        · rename_i row
          refine control h (keep hm ?_) hst (frames f List.mem_cons_self)
            (fun g hg => frames g (List.mem_cons_of_mem _ hg))
            (rows s st f _ _ _ ⟨reach, live, hs, owes, mode, callers, eq⟩ (frames f List.mem_cons_self) row)
          rw [Machine.noteClaims_strands, Machine.emit_strands]
    · rename_i ids cells next eq
      have mode : G next := by
        have mode := hst.2
        have eq : st.mode = .joining ids cells next := eq
        rw [eq] at mode
        exact mode
      split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i joined
            cases h
            refine set (keep hm ?_) (goto hst.1 mode True.intro)
            exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ joined).trans
              ((OwnStep.reduceCells_strands _ reduced).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    · rename_i k dest writes next made eq
      have mode : G next := by
        have mode := hst.2
        have eq : st.mode = .host k dest writes next made := eq
        rw [eq] at mode
        exact mode
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (keep hm ((lifecycleWrite_strands (by assumption)).trans (Machine.emit_strands _ _ _)))
             (goto hst.1 mode True.intro))
    · rename_i o hd seen next eq
      have mode : hd.Settled ∧ G next := by
        have mode := hst.2
        have eq : st.mode = .atomic o hd seen next := eq
        rw [eq] at mode
        exact mode
      simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (keep hm (Machine.emit_strands _ _ _)) ⟨hst.1, mode⟩)
        | (cases h
           exact set (keep hm (Machine.emit_strands _ _ _)) (goto hst.1 mode.2 True.intro))
        | (cases h
           exact set hm ⟨hst.1, mode⟩)

private theorem produced {s : StrandId} (h : produceStep env m s = some n) (hm : m.SettledIn G) : n.SettledIn G := by
  unfold produceStep at h
  split at h
  · cases h
  · rename_i st hs
    have hst : st.Settled G := hm st (List.mem_of_find?_eq_some hs)
    split at h
    · rename_i k dest writes next eq
      have mode := hst.2
      rw [eq] at mode
      split at h
      · dsimp only at h
        split at h
        · rename_i made
          cases h
          obtain ⟨u, wrote, rfl⟩ := produce_writes made
          have wide : (u.markHost m.trace.size).SettledIn G :=
            keep hm ((writePairs_strands wrote).trans (Machine.emit_strands _ _ _))
          refine keep (m := (u.markHost m.trace.size).setStrand
            { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) })
            (set wide ?_) rfl
          exact ⟨hst.1, mode⟩
        · cases h
      · cases h
    · cases h

/-- Every strand of a reached machine is settled, where the rows of the steps
that led there are. Nothing is asked of a row it would run next. -/
theorem settled_of_past (entry : G (Code.entry c)) (reach : Reaches c env (Machine.start c) m)
    (rows : ∀ u, StrictlyBefore c env m u → RowsSettledAt c env G u) : m.SettledIn G := by
  refine reaches_invariant (fun u => Reaches c env u m → u.SettledIn G) ?_ ?_ reach (.refl _)
  · intro _ st hst
    obtain rfl := List.mem_singleton.mp hst
    exact ⟨cons entry (fun _ mem => by cases mem), True.intro⟩
  intro m n src reached earlier step rest
  have hm := earlier (.step _ _ _ src step rest)
  have here := rows m ⟨reached, n, src, step, rest⟩
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact keep hm rfl)
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact produced step hm
    · cases step
  | strand s =>
    have step : stepBy c env m s = some n := step
    obtain ⟨n', e, next⟩ := stepBy_next step
    simp only [stepBy, next] at step
    split at step
    · cases step
      exact keep (own here reached next hm) rfl
    · cases step

/-- Every strand of a reached machine is settled, where the rows its strands
ran are. -/
theorem settled_of_run (entry : G (Code.entry c)) (rows : RowsRunSettled c env G)
    (reach : Reaches c env (Machine.start c) m) : m.SettledIn G :=
  settled_of_past entry reach fun u _ => rows u

/-- Every strand of a reached machine is settled. -/
theorem settled (rows : RowsSettle c G) (reach : Reaches c env (Machine.start c) m) : m.SettledIn G :=
  settled_of_run rows.entry (fun _ _ _ _ _ _ _ _ point row => (rows.rows _ _ point).exec row) reach

/-! ## The reasons of the machine's own steps -/

section Reasons

omit [Code C P]

variable {s : StrandId} {why : String}

private theorem write_fine {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .error why) : RowFine why := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
  · cases h
    decide +kernel

private theorem writes_fine {hs : List ObjId} :
    ∀ {ps : List (Place × Held)} {m : Machine P}, writePairs m s hs ps = .error why → RowFine why
  | [], m, h => by simp [writePairs] at h
  | (p, v) :: ps, m, h => by
    simp only [writePairs] at h
    split at h
    · exact writes_fine h
    · cases h
      exact write_fine (by assumption)

private theorem create_fine {hs : List ObjId} {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned}
    {p : Place} (h : create m s hs o k w v p = .error why) : RowFine why := by
  simp only [create] at h
  exact write_fine h

private theorem share_fine {hs : List ObjId} {o : ObjId} {p : Place}
    (h : share m s hs o p = .error why) : RowFine why := by
  simp only [share] at h
  repeat' split at h
  all_goals first
    | exact write_fine h
    | (cases h; decide +kernel)

private theorem endHandle_fine {o : ObjId} {r : Option Place} (h : endHandle m s o r = .error why) : RowFine why := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

private theorem endHandles_fine : ∀ {os : List ObjId} {m : Machine P}, endHandles m s os = .error why → RowFine why
  | [], m, h => by simp [endHandles] at h
  | o :: os, m, h => by
    simp only [endHandles] at h
    split at h
    · cases h
      exact endHandle_fine (by assumption)
    · split at h
      · cases h
        exact endHandles_fine (by assumption)
      · cases h

private theorem complete_fine : ∀ {os : List ObjId} {m : Machine P}, completeStatement m s os = .error why → RowFine why
  | [], m, h => by simp [completeStatement] at h
  | o :: os, m, h => by
    simp only [completeStatement] at h
    split at h
    · cases h
      exact endHandle_fine (by assumption)
    · split at h
      · cases h
        exact complete_fine (by assumption)
      · cases h

private theorem release_fine {w : Owned → List ObjId} {p : Place} (h : release w m s p = .error why) :
    RowFine why := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact endHandles_fine h
    | (cases h; decide +kernel)

private theorem life_fine {o : ObjId} {r : Option Place} (h : endOfLife m s o r = .error why) : RowFine why := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

private theorem begin_reason {o : ObjId} (h : beginStatement m s o = .error why) : why ∈ statementStops := by
  simp only [beginStatement] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

private theorem begins_reason : ∀ {os : List ObjId} {m : Machine P}, beginStatements m s os = .error why →
    why ∈ statementStops
  | [], m, h => by simp [beginStatements] at h
  | o :: os, m, h => by
    simp only [beginStatements] at h
    split at h
    · cases h
      exact begin_reason (by assumption)
    · exact begins_reason h

private theorem parts_reason {s : StrandId} {r : StrandReach} {acts : List ActId} {why : String} :
    ∀ (cells : List CellPart) (m : Machine P), reduceParts m s r acts cells = .error why →
      RowFine why ∨ why ∈ reduceStops
  | [], _, h => by cases h
  | cl :: cells, m, h => by
    unfold reduceParts at h
    split at h
    · exact parts_reason cells _ h
    · rename_i failed
      cases h
      unfold reduceCell at failed
      dsimp only at failed
      split at failed
      · split at failed
        · split at failed
          · cases failed
            exact .inr (by decide +kernel)
          · exact .inl (write_fine failed)
        · cases failed
          exact .inr (by decide +kernel)
      · split at failed
        · exact .inl (write_fine failed)
        · cases failed

/-- A join is stuck for a write, or for a joined strand that has a place for
its result and left none. -/
private theorem results_reason {r : StrandReach} :
    ∀ {ids : List StrandId} {m : Machine P}, joinResults m s r ids = .error why → RowFine why ∨
      why = whyNoResult ∧ ∃ i ∈ ids, ∃ x, m.strand? i = some x ∧ x.resultTo.isSome = true ∧ x.result = none
  | [], m, h => by simp [joinResults] at h
  | i :: is, m, h => by
    simp only [joinResults] at h
    have more {n : Machine P} (same : n.strands = m.strands) (h : joinResults n s r is = .error why) :
        RowFine why ∨ why = whyNoResult ∧
          ∃ i' ∈ i :: is, ∃ x, m.strand? i' = some x ∧ x.resultTo.isSome = true ∧ x.result = none := by
      refine (results_reason h).imp id fun ⟨eq, i', mem, x, found, rest⟩ =>
        ⟨eq, i', List.mem_cons_of_mem _ mem, x, ?_, rest⟩
      simpa only [Machine.strand?, same] using found
    split at h
    · rename_i x found
      split at h
      · split at h
        · exact more (lifecycleWrite_strands (by assumption)) h
        · cases h
          exact .inl (write_fine (by assumption))
      · rename_i d to none_
        cases h
        exact .inr ⟨rfl, i, List.mem_cons_self, x, found, by rw [to]; rfl, none_⟩
      · exact more rfl h
    · exact more rfl h

private theorem test_reason {holding : List ObjId} {t : Store} :
    ∀ {test : Test} {acc : List Access}, test.Fine → evalTest holding test t acc = .error why →
      RowFine why ∨ why ∈ guardStops
  | .read p k, acc, fine, h => by
    simp only [evalTest] at h
    split at h
    · cases h
      exact .inr (by decide +kernel)
    · exact test_reason (fine _) h
    · cases h
      exact .inl (by decide +kernel)
  | .result b, acc, _, h => by simp [evalTest] at h
  | .outside w, acc, fine, h => by
    simp only [evalTest] at h
    cases h
    exact fine

private theorem row_fine {K : Control P → Prop} {r : StrandReach} {row : Row P} (ends : RowEnds K RowFine row) :
    ∀ {t : Store} {acc : List RowEvent}, execRow r row t acc = .stuck why → RowFine why := by
  induction ends with
  | read p k _ ih =>
    intro t acc h
    simp only [execRow] at h
    split at h
    · exact ih _ h
    · cases h
      decide +kernel
  | consume p k _ ih =>
    intro t acc h
    simp only [execRow] at h
    split at h
    · exact ih _ h
    · cases h
      decide +kernel
  | write p v next _ ih =>
    intro t acc h
    simp only [execRow] at h
    split at h
    · exact ih h
    · cases h
      decide +kernel
  | claim p u k _ ih =>
    intro t acc h
    simp only [execRow] at h
    repeat' split at h
    all_goals first
      | exact ih _ h
      | (cases h; decide +kernel)
  | outside w fine =>
    intro t acc h
    simp only [execRow] at h
    cases h
    exact fine
  | finish ctl _ =>
    intro t acc h
    simp [execRow] at h

private theorem afterRow_strand (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent)
    (i : StrandId) : (m.afterRow s store evs).strand? i = m.strand? i := by
  simp only [Machine.strand?, Machine.afterRow, Machine.noteClaims_strands, Machine.emit_strands]

private theorem not_empty {l : List StrandId} (some_ : l ≠ []) : l.isEmpty = false := by
  cases l with
  | nil => exact absurd rfl some_
  | cons => rfl

/-- What a completed row's control is stuck for: a reason a row may give, a
member's waiting step, or one of the four controls that have reasons of their
own. -/
private theorem control_reason {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .stop (.stuck why)) (hk : ctl.Settled G) :
    RowFine why ∨ (why = whyMemberHost ∧ st.member = true ∧ ctl.waits = true) ∨
      (why ∈ statementStops ∧ ∃ o hd n, ctl = .atomicBegin o hd n ∧
        (st.reach.holding ≠ [] ∨ beginStatements m st.id (hd.held o) = .error why)) ∨
      (f.children ≠ [] ∧ ((why = whyReturnUnjoined ∧ ∃ rs, ctl = .ret rs) ∨
        (why = whyTailUnjoined ∧ ∃ e args rel, ctl = .tail e args rel))) ∨
      (why = whyNoContext ∧ ∃ d n, ctl = .joinOne d n ∧
        ∀ i ∈ f.children, ∀ x, m.strand? i = some x → x.resultTo ≠ some d) := by
  cases ctl
  case close => exact hk.elim
  case input => exact hk.elim
  case atomicBegin o hd n =>
    simp only [applyControl] at h
    split at h
    · rename_i held
      cases h
      exact .inr (.inr (.inl ⟨by decide +kernel, o, hd, n, rfl, .inl fun none_ => by simp [none_] at held⟩))
    · split at h
      · cases h
      · rename_i failed
        cases h
        exact .inr (.inr (.inl ⟨begins_reason failed, o, hd, n, rfl, .inr failed⟩))
  case joinOne d n =>
    simp only [applyControl] at h
    split at h
    · cases h
    · rename_i none_
      cases h
      refine .inr (.inr (.inr (.inr ⟨rfl, d, n, rfl, fun i mem x found to => ?_⟩)))
      have no := List.find?_eq_none.mp none_ i mem
      simp [found, to] at no
  case ret rs =>
    by_cases children : f.children = []
    · simp only [applyControl, children, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      left
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact write_fine (by assumption))
        | (cases h; exact writes_fine (by assumption))
        | (cases h; decide +kernel)
    · simp only [applyControl, not_empty children, Bool.not_false, ↓reduceIte] at h
      cases h
      exact .inr (.inr (.inr (.inl ⟨children, .inl ⟨rfl, rs, rfl⟩⟩)))
  case tail e args rel =>
    by_cases children : f.children = []
    · simp only [applyControl, children, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      left
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; decide +kernel)
    · simp only [applyControl, not_empty children, Bool.not_false, ↓reduceIte] at h
      cases h
      exact .inr (.inr (.inr (.inl ⟨children, .inr ⟨rfl, e, args, rel, rfl⟩⟩)))
  case host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · rename_i on
      split at h
      · rename_i member
        cases h
        exact .inr (.inl ⟨rfl, member, on⟩)
      · cases h
    · left
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact write_fine (by assumption))
        | (cases h; exact writes_fine (by assumption))
  case endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · rename_i member
      cases h
      exact .inr (.inl ⟨rfl, member, rfl⟩)
    · cases h
  all_goals simp only [applyControl] at h
  all_goals left
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact write_fine (by assumption))
    | (cases h; exact writes_fine (by assumption))
    | (cases h; exact create_fine (by assumption))
    | (cases h; exact share_fine (by assumption))
    | (cases h; exact complete_fine (by assumption))
    | (cases h; decide +kernel)

private theorem owed_fine {st : Strand P} {p : Pending} (h : pendingStep m st p = .stop (.stuck why)) :
    RowFine why := by
  cases p <;> simp only [pendingStep] at h <;> split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact release_fine (by assumption))
    | (cases h; exact life_fine (by assumption))
    | (cases h; decide +kernel)

end Reasons

/-- Where a strand of a source's code is stuck for a reason of a member's wait,
of an atomic statement's beginning, of a start's join or of a guard that no
row gives itself: at the control of a row it completed, at a join, or at the
test of a guard. -/
inductive MachineStop (c : C) (env : Env) (m : Machine P) (s : StrandId) (why : String) : Prop where
  | member : MemberWaits c m s → why = whyMemberHost → MachineStop c env m s why
  | beginning {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
      {o : ObjId} {hd : Atomic} {n : P} : RunningFrame c env m s st f → st.frames = f :: callers →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.atomicBegin o hd n) →
      st.reach.holding ≠ [] ∨ beginStatements (m.afterRow st.id store evs) st.id (hd.held o) = .error why →
      why ∈ statementStops → MachineStop c env m s why
  | leaving {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
      {ctl : Control P} : RunningFrame c env m s st f → st.frames = f :: callers →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl → f.children ≠ [] →
      (why = whyReturnUnjoined ∧ ∃ rs, ctl = .ret rs) ∨ (why = whyTailUnjoined ∧ ∃ e args rel, ctl = .tail e args rel) →
      MachineStop c env m s why
  | joining {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
      {d : Place} {n : P} : RunningFrame c env m s st f → st.frames = f :: callers →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.joinOne d n) →
      (∀ i ∈ f.children, ∀ x, m.strand? i = some x → x.resultTo ≠ some d) → why = whyNoContext →
      MachineStop c env m s why
  | received {st x : Strand P} {ids : List StrandId} {cells : List Cell} {next : P} {i : StrandId} :
      m.strand? s = some st → st.mode = .joining ids cells next → i ∈ ids → m.strand? i = some x →
      x.completed = true → x.resultTo.isSome = true → x.result = none → why = whyNoResult →
      MachineStop c env m s why
  | reducing {st : Strand P} {ids : List StrandId} {cells : List Cell} {next : P} : m.strand? s = some st →
      st.mode = .joining ids cells next → st.pending = [] → waitingAtJoin m ids = none →
      reduceCells (m.emit s (ids.map EvKind.join)) s st.reach (ids.map fun z => (z, 0)) 0 cells = .error why →
      why ∈ reduceStops → MachineStop c env m s why
  | guard {st : Strand P} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} : m.ended = none →
      m.strand? s = some st → st.pending = [] → st.mode = .atomic o hd seen next → hd.words = [] →
      (hd.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
      evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .error why → why ∈ guardStops → MachineStop c env m s why

/-- What a strand of a reached machine is stuck for: a reason a row may give,
or one the machine gives where `MachineStop` says. -/
theorem stopped (rows : RowsSettle c G) (reach : Reaches c env (Machine.start c) m) {s : StrandId} {why : String}
    (h : stepStrand c env m s = .stop (.stuck why)) : RowFine why ∨ MachineStop c env m s why := by
  obtain ⟨live, st, hs, active, room⟩ := Stops.stuck_at h
  have hst : st.Settled G := settled rows reach st (List.mem_of_find?_eq_some hs)
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact .inl (owed_fine h)
  · rename_i owes
    split at h
    · rename_i mode
      simp only [rowStep] at h
      split at h
      · rename_i none
        exact absurd none (runningFrames reach hs active owes)
      · rename_i f callers eq
        have eq : st.frames = f :: callers := eq
        have point : G f.point := hst.1 f (by rw [eq]; exact List.mem_cons_self)
        have ends := rows.rows f.point f.act point
        split at h
        · rename_i row
          cases h
          exact .inl (row_fine ends row)
        · rename_i row
          have running : RunningFrame c env m s st f := ⟨reach, live, hs, owes, mode, callers, eq⟩
          rcases control_reason h (ends.exec row) with fine | ⟨rfl, member, waits⟩ | ⟨mem, o, hd, n, rfl, at_⟩ |
            ⟨some_, left_⟩ | ⟨rfl, d, n, rfl, no⟩
          · exact .inl fine
          · exact .inr (.member ⟨by simpa using live, st, f, callers, _, _, _, hs, member, by simpa using active,
              mode, owes, eq, row, waits⟩ rfl)
          · exact .inr (.beginning running eq row at_ mem)
          · exact .inr (.leaving running eq row some_ left_)
          · exact .inr (.joining running eq row
              (fun i mem x found => no i mem x ((afterRow_strand m st.id _ _ i).trans found)) rfl)
    · rename_i ids cells next eq
      have eq : st.mode = .joining ids cells next := eq
      split at h
      · cases h
      · rename_i waits
        split at h
        rotate_left
        · rename_i failed
          cases h
          unfold reduceCells at failed
          exact (parts_reason _ _ failed).imp id (.reducing hs eq owes waits failed)
        rename_i reduced
        split at h
        · cases h
        · rename_i failed
          cases h
          rcases results_reason failed with fine | ⟨rfl, i, mem, x, found, to, no⟩
          · exact .inl fine
          · have found : m.strand? i = some x := by
              simpa only [Machine.strand?, OwnStep.reduceCells_strands _ reduced, Machine.emit_strands] using found
            have done : x.completed = true := by
              have no := List.find?_eq_none.mp waits i mem
              simpa [found] using no
            exact .inr (.received hs eq mem found done to no rfl)
    · repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact .inl (write_fine (by assumption)))
    · rename_i o hd seen next eq
      have eq : st.mode = .atomic o hd seen next := eq
      have mode : hd.Settled := by
        have mode := hst.2
        rw [eq] at mode
        exact mode.1
      simp only [atomicStep, mode.1, List.getElem?_nil] at h
      split at h
      · cases h
      · rename_i alone
        split at h
        · rename_i failed
          cases h
          exact (test_reason (mode.2 _) failed).imp id fun mem =>
            .guard live hs owes eq mode.1 (Bool.eq_false_iff.mpr alone) failed mem
        · cases h
        · split at h <;> cases h

/-- A missing operation copy can only be reported by a ready join,
before dropping the child activations. -/
theorem missingCopy (rows : RowsSettle c G) (reach : Reaches c env (Machine.start c) m) {s : StrandId}
    (h : stepStrand c env m s = .stop (.stuck "a member's copy holds no value")) :
    ∃ st : Strand P, ∃ ids cells next, m.strand? s = some st ∧ st.mode = .joining ids cells next ∧
      st.pending = [] ∧ waitingAtJoin m ids = none ∧
      reduceCells (m.emit s (ids.map EvKind.join)) s st.reach (ids.map fun z => (z, 0)) 0 cells =
        .error "a member's copy holds no value" := by
  rcases stopped rows reach h with fine | stop
  · exact (fine.2 (by decide +kernel)).elim
  · cases stop with
    | reducing get mode pending ready failed _ => exact ⟨_, _, _, _, get, mode, pending, ready, failed⟩
    | beginning _ _ _ _ mem => exact absurd mem (by decide +kernel)
    | guard _ _ _ _ _ _ _ mem => exact absurd mem (by decide +kernel)
    | leaving _ _ _ _ left_ =>
      rcases left_ with ⟨eq, _⟩ | ⟨eq, _⟩ <;> exact absurd eq (by decide +kernel)
    | member _ eq | joining _ _ _ _ eq | received _ _ _ _ _ _ _ eq => exact absurd eq (by decide +kernel)

/-- Each reason a strand of a reached machine is stuck for is `Fine`, where it
is no member whose next step waits. -/
theorem fine (rows : RowsSettle c G) (reach : Reaches c env (Machine.start c) m) {s : StrandId} {why : String}
    (free : ¬ MemberWaits c m s) (h : stepStrand c env m s = .stop (.stuck why)) : Fine why := by
  rcases stopped rows reach h with fine | stop
  · exact fine.1
  · cases stop with
    | member waits _ => exact absurd waits free
    | beginning _ _ _ _ mem =>
      have all : ∀ r ∈ statementStops, Fine r := by decide +kernel
      exact all why mem
    | guard _ _ _ _ _ _ _ mem =>
      have all : ∀ r ∈ guardStops, Fine r := by decide +kernel
      exact all why mem
    | reducing _ _ _ _ _ mem =>
      have all : ∀ r ∈ reduceStops, Fine r := by decide +kernel
      exact all why mem
    | leaving _ _ _ _ left_ => rcases left_ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel
    | joining _ _ _ _ eq | received _ _ _ _ _ _ _ eq =>
      subst eq
      decide +kernel

end SourceStops

end Kernel
