module

public import Whitefoot.ReadProgram.SuppliedHistory
public import Whitefoot.DescribeProof.SuppliedClose
public import Whitefoot.StateProof.Basics
public import Whitefoot.ConcurrencyProof.SerialMemberShared

/-! # The close step before a supplied return on the specified history -/

@[expose] public section

namespace Kernel.SuppliedRunsFor
open FrameSlot Prelude

/-- A successful return rules out the unscheduled branch. The close
itself wrote None before consuming the handle. The final row reads the
private result after the intervening work on this very history. -/
theorem closeTurn {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {c : LinkedSites} {m₀ m : Machine SourcePt} {s₀ s : StrandId} {st₀ st : Strand SourcePt}
    {f₀ f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {before later : List (Machine SourcePt)} {i : Nat} {app : Application}
    {sel : Specialization} {param : BoundaryParam Ty}
    {store : Store} {evs : List RowEvent} {rs : List Owned}
    (h : SuppliedRunsFor (R := R) src env start c (c.layout (R.layout src))
      m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    (formed : start.Formed) (prepared : R.codeFor src env.inputs = some c)
    (history : Execution (⟨c, start, formed⟩ : Started LinkedSites) env (m :: later))
    (same : FrameSlot.Same (m₀ :: before) (m :: later) s₀ s st₀ st f₀ f)
    (point : f₀.point = suppliedPt i)
    (index : (R.library src).applications[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts (R.library src).inventory = some sel)
    (name : sel.fn.name = "shared_close") (params : sel.fn.boundary.params = [param])
    (returned : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.ret rs)) :
    ∃ a b earlier fs out events z value,
      (m₀ :: before) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (m :: later) ∧
      BeforeDispatch c env s₀ st₀ m₀ before a earlier ∧ RowTurn c env a b s₀ st₀ f₀ fs ∧
      execRow st₀.reach (Code.rowAt c f₀.point f₀.act) a.store [] = .ok out events
        (.close (Place.binding f₀.act param.name) (resultPlace f₀.act) (resumePt i)) ∧
      out.get? ((resultPlace f₀.act).redirectBy st₀.reach.redirect) = some (.owned (.agg false 0 .nil)) ∧
      b.strand? s₀ = some z ∧ ToRow c env s₀ f fs m later b (a :: earlier) z ∧
      f = { f₀ with point := resumePt i } ∧ rs = [value] ∧
      m.store.get? ((resultPlace f.act).redirectBy st.reach.redirect) = some (.owned value) ∧
      execRow st.reach (takeResult f.act) m.store [] = .ok store evs (Control.ret (P := SourcePt) rs) := by
  have ex := (executionFrom_started (c := (⟨c, start, formed⟩ : Started LinkedSites)) _).mpr history
  obtain ⟨enter, resume⟩ := LinkedSites.close_rows (c := c)
    (Reader.execution_parts prepared).1 index chosen name params
  rcases h.phasesOfRun formed prepared ex same with ⟨_, _, frame⟩ |
    ⟨a, b, earlier, fs, j, _, out, events, ctl, z, left, right, prior, turn,
      entry, _, ran, _, found, frame, scan, _⟩
  · rw [frame, point, enter] at returned
    simp only [execRow] at returned
    split at returned <;> cases returned
  have indices : i = j := by
    have eq := congrArg SourcePt.pos (point.symm.trans entry)
    exact (List.cons.inj (show [i] = [j] from eq)).1
  subst j
  rw [show f.point = resumePt i from congrArg Frame.point frame, resume] at returned
  obtain ⟨value, eq, got, _⟩ := takeResult_ran returned
  have read := ran
  rw [point, enter] at read
  simp only [execRow] at read
  split at read
  · rename_i u _ put
    cases read
    exact ⟨a, b, earlier, fs, _, _, z, value, left, right, prior, turn, ran,
      StateProof.get?_put_self put, found, scan, frame, Control.ret.inj eq, got, returned⟩
  · cases read

#print axioms closeTurn

end Kernel.SuppliedRunsFor

namespace Kernel.FrameSlot
open Strands

private theorem closeFacts {m u : Machine SourcePt} {s : StrandId} {hs : List ObjId}
    {handle dest : Place} {ps : List Pending}
    (closed : Kernel.close m s hs handle dest = .ok (u, ps)) :
    ∃ o ob, m.store.get? handle = some (.owned (.handle o)) ∧
      m.store.put handle none = some u.store ∧ m.obj? o = some ob ∧
      ob.handles ≠ 0 ∧ ps = if ob.handles - 1 == 0 then
        [.endOfLife o (if ob.kind == .shared then some dest else none)] else [] := by
  simp only [Kernel.close] at closed
  split at closed
  · rename_i o t _ _ get put
    have stored : u.store = t := by rw [endHandle_store closed, Machine.emit_store]
    simp only [endHandle, HeldLive.obj?_emit] at closed
    split at closed
    · cases closed
    rename_i ob hit
    split at closed
    · cases closed
    rename_i nonzero
    refine ⟨o, ob, get, by rw [stored]; exact put, hit, by simpa using nonzero, ?_⟩
    split at closed
    · rename_i last
      cases closed
      rw [ite_eq_left last]
    · rename_i more
      cases closed
      rw [ite_eq_right more]
  · cases closed
  · cases closed

/-- Count handles before the operation and identify the exact queue
installed by this close. No equality of stores across strands is used. -/
theorem RowTurn.closeQueue {c : Prelude.LinkedSites} {env : Env} {a b : Machine SourcePt}
    {s : StrandId} {st z : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {handle dest : Place} {next : SourcePt} {out : Store} {events : List RowEvent}
    (turn : RowTurn c env a b s st f fs)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) a.store [] =
      .ok out events (.close handle dest next))
    (found : b.strand? s = some z) :
    ∃ o ob, out.get? (st.reached handle) = some (.owned (.handle o)) ∧
      out.put (st.reached handle) none = some b.store ∧ a.obj? o = some ob ∧
      z.frames = { f with point := next } :: fs ∧ z.mode = .run ∧ z.reach = st.reach ∧
      ob.handles ≠ 0 ∧ z.pending = if ob.handles - 1 == 0 then
        [.endOfLife o (if ob.kind == .shared then some (st.reached dest) else none)] else [] := by
  obtain ⟨look, empty, mode, stack, step, _⟩ := turn
  obtain ⟨_, _, n, _, control, rfl⟩ := ReplaySteps.rowNextOfWith step look empty mode stack ran
  obtain ⟨u, ps, closed, stored, strands⟩ := ctlClose_strands control
  rw [ReplaySteps.stamped_strands] at strands
  rw [ExitOthers.commit_strand?] at found
  change strandAt n.strands s = some z at found
  rw [strands] at found
  have eq := Option.some.inj (found.symm.trans (strandAt_setL_self (y := st) look rfl))
  obtain ⟨o, ob, get, put, hit, pos, queue⟩ := closeFacts closed
  rw [ReplaySteps.stamped_store] at get put
  rw [SerialMemberShared.stamped_obj] at hit
  obtain ⟨old, original, rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨o, old, get, ?_, original, ?_, ?_, ?_, pos, ?_⟩
  · rw [← stored] at put
    exact put
  · rw [eq]
  · rw [eq]
    exact mode
  · have same := congrArg Strand.reach eq
    exact same
  · rw [eq]
    change ps ++ st.pending = _
    rw [empty, List.append_nil]
    exact queue

/-- A running endpoint has an empty queue. A pending receiver on this
strand therefore has a real scheduling edge on the given suffix. -/
theorem ToRow.receiver {c : Prelude.LinkedSites} {env : Env} {s : StrandId}
    {b m : Machine SourcePt} {past later : List (Machine SourcePt)}
    {z st : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {o : ObjId} {dest : Place} {ps : List Pending}
    (scan : ToRow c env s f fs m later b past z)
    (due : z.pending = .endOfLife o (some dest) :: ps)
    (now : m.strand? s = some st) (empty : st.pending = []) :
    ∃ x y earlier, (b :: past) <:+ (x :: earlier) ∧ (y :: x :: earlier) <:+ (m :: later) ∧
      BeforeDispatch c env s z b past x earlier ∧ x.strand? s = some z ∧
      stepBy c env x s = some y ∧
      ∃ u pend, endOfLife x z.id o (some dest) = .ok (u, pend) ∧ y.store = u.store := by
  cases scan with
  | idle _ look =>
    rw [Option.some.inj (look.symm.trans now), empty] at due
    cases due
  | row _ _ _ turn =>
    rw [turn.2.1] at due
    cases due
  | pending before left right found step _ _ _ _ _ _ =>
    exact ⟨_, _, _, left, right, before, found, step,
      DescribeProof.SuppliedClose.receiver_step (c := c) (env := env) found due step⟩

#print axioms RowTurn.closeQueue
#print axioms ToRow.receiver

end Kernel.FrameSlot

namespace Kernel.FrameSlot

/-- Use the caller's history to choose the machine witnessing handback.
The isolation obligation concerns the result after the receiver step,
not the value at entry or the whole store. -/
theorem ToRow.handback {c : Started Prelude.LinkedSites} {env : Env} {s : StrandId}
    {b m : Machine SourcePt} {first past later : List (Machine SourcePt)}
    {z st : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {o : ObjId} {dest : Place} {ps : List Pending}
    {σ : RelSetting} {args : List (RootEntry σ)} {ty state : σ.Ty}
    {vs : List String} {out : Store} {events : List RowEvent} {rs : List Owned}
    (scan : ToRow c.code env s f fs m later b past z)
    (history : Execution c env (m :: later)) (since : first <:+ (b :: past))
    (due : z.pending = .endOfLife o (some dest) :: ps)
    (now : m.strand? s = some st) (empty : st.pending = [])
    (handle : ∃ e ∈ args, e.held = .owned (.handle o))
    (counted : ∀ x : Machine SourcePt, Reaches c env (Machine.start c) x → HandlesCountedIn x)
    (shared : ∀ x : Machine SourcePt, Reaches c env (Machine.start c) x →
      ∀ ob, x.obj? o = some ob → ob.kind = .shared)
    (kept : ∀ x y earlier, (b :: past) <:+ (x :: earlier) →
      (y :: x :: earlier) <:+ (m :: later) → BeforeDispatch c.code env s z b past x earlier →
      x.strand? s = some z → stepBy c.code env x s = some y →
      m.store.get? ((Prelude.resultPlace f.act).redirectBy st.reach.redirect) = y.store.get? dest)
    (ran : execRow st.reach (Prelude.takeResult f.act) m.store [] =
      .ok out events (Control.ret (P := SourcePt) rs))
    (variants : σ.variants ty = some vs) (index : indexIn "Some" vs = some 1)
    (field : σ.payloadField ty "Some" "value" = some (0, state)) :
    ∃ x prior, HandedBack σ args first (m :: later) (packResults rs) ty o x prior := by
  obtain ⟨x, y, earlier, left, right, before, found, step, _⟩ :=
    scan.receiver due now empty
  have sub := (List.suffix_cons y (x :: earlier)).trans right
  have reach := DescribeProof.newest_reached (DescribeProof.execution_suffix _ _ _ history sub)
  have actual : stepAt c env x (.strand s) = some y := by
    rw [stepAt_started]
    exact step
  exact ⟨x, earlier, DescribeProof.SuppliedClose.handback history (since.trans left) right
    handle found due actual (counted x reach) (shared x reach)
    (kept x y earlier left right before found step) ran variants index field⟩

#print axioms ToRow.handback

end Kernel.FrameSlot

namespace Kernel.FrameSlot
open Prelude StrandLocal

/-- Delivering the state to a receiver adds no work to the tail. -/
theorem receiverDone {c : LinkedSites} {env : Env} {s : StrandId}
    {x y : Machine SourcePt} {z : Strand SourcePt} {o : ObjId} {dest : Place}
    (look : x.strand? s = some z) (due : z.pending = [.endOfLife o (some dest)])
    (step : stepBy c env x s = some y) :
    y.strand? s = some { z with steps := z.steps + 1, pending := [] } := by
  obtain ⟨n, e, ran, rfl⟩ := ReplaySteps.pendingNext step look due
  simp only [pendingStep] at ran
  split at ran
  · rename_i u ps life
    obtain ⟨_, _, _, _, _, rfl⟩ := endOfLife_receiver life
    cases ran
    rw [ExitOthers.commit_strand?]
    change Strands.strandAt _ s = _
    rw [Strands.setStrand_strands, endOfLife_strands life]
    exact Strands.strandAt_setL_self (y := z) look rfl
  · cases ran

/-- Once the private result is ready, a surviving frame has no
further work before its return. This applies both to the initial None
and to the Some written when the lifetime ends. -/
theorem resultKept {c : LinkedSites} {env : Env} {s : StrandId}
    {start y m : Machine SourcePt} {z st : Strand SourcePt} {dest : Place}
    {earlier later : List (Machine SourcePt)} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {Z : Root → Prop}
    (ready : y.strand? s = some z) (empty : z.pending = [])
    (mode : z.mode = .run) (stack : z.frames = f :: fs)
    (result : Code.rowAt c f.point f.act = takeResult f.act)
    (place : (resultPlace f.act).redirectBy z.reach.redirect = dest)
    (history : ExecutionFrom c env start (m :: later)) (inv : FrameStep.Inv y)
    (path : (FrameSlot.mk s fs.length f.act).Through (y :: earlier) (m :: later))
    (going : m.ended = none) (now : m.strand? s = some st)
    (root : Z dest.root)
    (keep : ∀ a b past src,
      (y :: earlier) <:+ (a :: past) → (b :: a :: past) <:+ (m :: later) →
      stepAt c env a src = some b → a.strand? s = some z →
      src ≠ .strand s → src ≠ .host s → SameOn Z a.store b.store) :
    m.store.get? ((resultPlace f.act).redirectBy st.reach.redirect) = y.store.get? dest := by
  obtain ⟨final, idle⟩ := returnIdle inv ready empty mode stack history going path (by
    intro store out events ctl ran
    rw [result] at ran
    obtain ⟨v, eq, _⟩ := takeResult_ran ran
    exact ⟨[v], eq⟩)
  have same := idle.sameOn (List.suffix_refl _) keep
  rw [Option.some.inj (now.symm.trans final)]
  rw [place]
  exact same.get? dest.path root

/-- After the receiver ran, only steps of other sources can separate
the written result from its read. Check isolation on these steps alone. -/
theorem receiverKept {c : LinkedSites} {env : Env} {s : StrandId}
    {start x y m : Machine SourcePt} {z st : Strand SourcePt} {o : ObjId} {dest : Place}
    {earlier later : List (Machine SourcePt)} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {Z : Root → Prop}
    (look : x.strand? s = some z) (due : z.pending = [.endOfLife o (some dest)])
    (step : stepBy c env x s = some y) (mode : z.mode = .run) (stack : z.frames = f :: fs)
    (result : Code.rowAt c f.point f.act = takeResult f.act)
    (place : (resultPlace f.act).redirectBy z.reach.redirect = dest)
    (history : ExecutionFrom c env start (m :: later)) (initial : FrameStep.Inv x)
    (path : (FrameSlot.mk s fs.length f.act).Through (y :: x :: earlier) (m :: later))
    (going : m.ended = none) (now : m.strand? s = some st)
    (root : Z dest.root)
    (keep : ∀ a b past src,
      (y :: x :: earlier) <:+ (a :: past) → (b :: a :: past) <:+ (m :: later) →
      stepAt c env a src = some b →
      a.strand? s = some { z with steps := z.steps + 1, pending := [] } →
      src ≠ .strand s → src ≠ .host s → SameOn Z a.store b.store) :
    m.store.get? ((resultPlace f.act).redirectBy st.reach.redirect) = y.store.get? dest := by
  have ready := receiverDone look due step
  have inv := (FrameStep.stepAt_rel initial (env := env) (c := c) (src := .strand s) step).now
  exact resultKept ready rfl mode stack result place history inv path going now root keep

#print axioms receiverDone
#print axioms receiverKept

end Kernel.FrameSlot

namespace Kernel.FrameSlot
open Prelude StrandLocal

/-- The pre-close object had exactly one handle if the private result
changed from None. A non-last close has no pending receiver, so only
intervening sources could have changed the result. -/
theorem RowTurn.lastClose {c : LinkedSites} {env : Env} {s : StrandId}
    {start a b m : Machine SourcePt} {x z st : Strand SourcePt}
    {f : Frame SourcePt} {fs : List (Frame SourcePt)} {handle : Place} {next : SourcePt}
    {out : Store} {events : List RowEvent} {earlier later : List (Machine SourcePt)}
    {Z : Root → Prop}
    (turn : RowTurn c env a b s x f fs)
    (ran : execRow x.reach (Code.rowAt c f.point f.act) a.store [] =
      .ok out events (.close handle (resultPlace f.act) next))
    (init : out.get? (x.reached (resultPlace f.act)) = some (.owned (.agg false 0 .nil)))
    (apart : (x.reached handle).overlaps (x.reached (resultPlace f.act)) = false)
    (found : b.strand? s = some z)
    (result : Code.rowAt c next f.act = takeResult f.act)
    (history : ExecutionFrom c env start (m :: later)) (inv : FrameStep.Inv b)
    (path : (FrameSlot.mk s fs.length f.act).Through (b :: earlier) (m :: later))
    (going : m.ended = none) (now : m.strand? s = some st)
    (changed : m.store.get? (st.reached (resultPlace f.act)) ≠ some (.owned (.agg false 0 .nil)))
    (root : Z (x.reached (resultPlace f.act)).root)
    (keep : z.pending = [] → ∀ u v past src,
      (b :: earlier) <:+ (u :: past) → (v :: u :: past) <:+ (m :: later) →
      stepAt c env u src = some v → u.strand? s = some z →
      src ≠ .strand s → src ≠ .host s → SameOn Z u.store v.store) :
    ∃ o ob, out.get? (x.reached handle) = some (.owned (.handle o)) ∧
      a.obj? o = some ob ∧ ob.handles = 1 ∧
      z.pending = [.endOfLife o (if ob.kind == .shared then some (x.reached (resultPlace f.act)) else none)] := by
  obtain ⟨o, ob, get, put, hit, stack, mode, reach, pos, queue⟩ := turn.closeQueue ran found
  split at queue
  · rename_i last
    have zero := beq_iff_eq.mp last
    exact ⟨o, ob, get, hit, by omega, queue⟩
  · have place : (resultPlace f.act).redirectBy z.reach.redirect = x.reached (resultPlace f.act) := by
      unfold Strand.reached
      rw [reach]
    have same := resultKept found queue mode stack result place history inv path going now root (keep queue)
    exact (changed (same.trans ((StateProof.get?_put_apart put apart).trans init))).elim

#print axioms RowTurn.lastClose

end Kernel.FrameSlot
