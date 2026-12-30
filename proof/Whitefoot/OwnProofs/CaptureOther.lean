import Whitefoot.OwnProofs.CaptureHistory
import Whitefoot.OwnProofs.Arrivals
import Whitefoot.OwnProofs.OtherRoots

/-! # Selections on strands other than the one taking the turn -/

namespace Kernel.CaptureArrival

open SharesKept

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {m n : Machine P} {src : StepSource} {y : Strand P} {g : Frame P}
  {prior : Holder Ty → Loc Ty → Prop} {rs : List (Nat × Nat)} {v : Valuation}

omit [PointReading P] in
/-- Obtain liveness after this turn from the count at the source.
In particular, ending a pending object on another strand cannot
remove an object this strand still holds. -/
private theorem other_roots (reach : R.Reached m) (start : R.Arrival m)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (member : y ∈ m.strands) (busy : y.frames ≠ []) (other : y.id ≠ src.concerns)
    (r : Root) (read : StrandLocal.Readable R.order.home y.id y.holding r) :
    n.store.root? r = m.store.root? r := by
  have here := reach.2.2.1
  have next := here.tail goes
  by_cases constant : ∃ c, r = .constant c
  · obtain ⟨c, rfl⟩ := constant
    exact (next.constants c).trans (here.constants c).symm
  have plain : ∀ c, r ≠ .constant c := fun c eq => constant ⟨c, eq⟩
  cases src with
  | strand s =>
    have live : n.statementsLive := HeldLive.All.step start.live here.owes start.counted step
    obtain ⟨u, effects, taken, eq⟩ := ConsumeKeeps.stepBy_commit (c := R.code) (env := R.env)
      (m := m) (s := s) step
    rw [eq] at next live ⊢
    have kept := OtherRoots.step_root (m₂ := u) reach start.agreed taken live
      (fun _ hx => next.home hx) member other busy read plain
    exact kept
  | host s => exact OtherRoots.production_root reach step member other read plain
  | terminate =>
    obtain ⟨_, _, _, _, _, _, store, _⟩ := stepAt_terminate step
    rw [store]

/-- Transfer the chosen witnesses, including the selectors of every
valid holder. The source agreement gives the frame's actual site.
No sharing or capture judgment at the destination is needed. -/
theorem Landing.other (account : Account R.toRealized m g.act prior rs v)
    (free : R.toRealized.MemberFree)
    (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (member : y ∈ m.strands) (mem : g ∈ y.frames) (other : y.id ≠ src.concerns) :
    Landing R.toRealized m n src g.act v prior rs v prior := by
  have look := OtherRoots.strand_of reach member
  have found : n.strand? y.id = some y := by
    refine Classical.byContradiction fun changed => ?_
    have missing := ((frameRecords C P R.code R.env m n src before step).1 y.id other
      (by rw [look]; exact changed)).1
    rw [look] at missing
    contradiction
  have busy : y.frames ≠ [] := by intro empty; rw [empty] at mem; cases mem
  have same := other_roots reach start step goes member busy other
  have names := ExitHistory.frame_ids reach live member
  have bindings : ∀ f ∈ y.frames, ∀ x, n.store.root? (.binding f.act x) = m.store.root? (.binding f.act x) :=
    fun f hf _ => same _ (names f hf)
  have types : R.rootTy y.frames n.store = R.rootTy y.frames m.store := rootTy_same bindings
  obtain ⟨fn, j, b, a, _, point, body, state, _⟩ := start.agreed.share live y.id y look g mem
  obtain ⟨G, paths⟩ := account.at_frame (R := R) free before look mem point body state
  have held : Paths prior R.tc v n.store (R.rootTy y.frames n.store) g.act G b a := by
    refine paths.kept (ranges_at live start.agreed.agree look mem)
      (.of_same (bindings g mem)) ?_ (fun _ _ _ r _ _ => congrFun types r)
    intro h hx valid r hit
    obtain ⟨value, ts, root, targets, sel⟩ := hit
    have named : Named R m.store g r :=
      ⟨h.name, value, ts, root, targets, sel, fn, j, b, a, point, body, state, h, hx, valid, rfl⟩
    obtain ⟨accessible, owned⟩ := named_at reach live look mem named
    exact same r (StrandLocal.readable_of_accessible (names g mem) r accessible owned)
  have both := Paths.account (R := R) (m := m) (old := v) held free (before.tail step)
    found mem point body state account.operands (.inl rfl)
  exact ⟨both.1, both.2, fun _ _ => rfl, .kept⟩

/-- When a previously idle frame can run its row, install the
ordinary operands of that row. All identities inherited from its
earlier arrival keep their readings, including at a loop head. -/
theorem Landing.resume {rest : List (Frame P)} {nextReads : List (Nat × Nat)}
    {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (kept : Landing R.toRealized m n src g.act v prior rs v prior)
    (free : R.toRealized.MemberFree) (after : Reaches R.code R.env (Machine.start R.code) n)
    (found : n.strand? y.id = some y) (frames : y.frames = g :: rest) (running : y.mode = .run)
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a)
    (shape : CaptureFresh.sourceShape b = true)
    (fresh : ∀ i z, (i, z) ∈ nextReads → CaptureFresh.freshAt b j i = true)
    (same : ∀ i z w, (i, z) ∈ nextReads → (i, w) ∈ nextReads → z = w) :
    ∃ next, Landing R.toRealized m n src g.act v prior nextReads next prior := by
  have member : g ∈ y.frames := by rw [frames]; exact List.mem_cons_self
  obtain ⟨_, paths⟩ := kept.account.at_frame (R := R) free after found member point body state
  obtain ⟨frame, operands, updated⟩ := paths.resume (Realized.ins_of_stateAt body state) shape fresh same
  have both := Paths.account (R := R) (m := m) updated free after found member point body state operands frame.update
  have active := running_active (R := R) free after found running frames
  exact ⟨_, both.1, both.2, fun _ wait => (active wait).elim, .kept⟩

end Kernel.CaptureArrival
