module

public import Whitefoot.OwnProofs.CaptureHostEdits
public import Whitefoot.OwnProofs.CaptureOther

/-! # The two turns of a waiting host call -/

@[expose] public section


namespace Kernel.CaptureArrival

open HostSites SharesKept Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {m n : Machine P} {src : StepSource}

/-- Identify the source stack and all its edits without using agreement
or a capture premise at the destination. -/
private theorem host_stack (reach : R.Reached m) (run : R.AgreedRun m)
    (step : stepAt R.code R.env m src = some n)
    (kind : (∃ s, src = .host s) ∨ ∃ s x, src = .strand s ∧ m.strand? s = some x ∧
      x.pending = [] ∧ x.atHost) :
    ∃ x y f rest b a, m.strand? src.concerns = some x ∧
      n.strands = setL m.strands y ∧ y.id = src.concerns ∧ y.frames = x.frames ∧
      Stands R x f rest b a ∧ HostEdits R (framesAt R m x f rest b a) m.store n.store := by
  rcases kind with ⟨s, rfl⟩ | ⟨s, x, rfl, look, empty, k, dest, writes, p, produced, mode⟩
  · obtain ⟨x, k, dest, writes, p, live, look, mem, id, _, mode, strands⟩ :=
      HostCalls.produced_strands step
    subst s
    obtain ⟨f, rest, b, a, stands, _⟩ := stands_waiting reach run live mem mode
    exact ⟨x, HostSites.answered R x k dest writes p, f, rest, b, a, look, strands, rfl, rfl, stands,
      host_production reach run mem mode stands step⟩
  · change stepBy R.code R.env m s = some n at step
    obtain ⟨u, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨live, ⟨y, found, going⟩, more⟩ := stepStrand_next_shape taken
    have same := Option.some.inj (look.symm.trans found)
    subst y
    have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
    obtain ⟨f, rest, b, a, stands, rfl⟩ := stands_waiting reach run live mem mode
    have strands := resumed_strands live look going more empty stands.frames mode taken
    exact ⟨x, took x, f, rest, b, a, look, strands, (show x.id = s from ExitOthers.strand_id look), rfl, stands,
      host_resume reach run look empty mode stands step⟩

variable [PointReading P]

theorem host_landings {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account R.toRealized m act (origins act) (past act) (old act))
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (kind : (∃ s, src = .host s) ∨ ∃ s x, src = .strand s ∧ m.strand? s = some x ∧
      x.pending = [] ∧ x.atHost)
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (present : ∀ act, future act ≠ [] → ∃ t ∈ n.strands, ∃ h ∈ t.frames, h.act = act)
    (reading : ∀ t ∈ n.strands, ∀ h ∈ t.frames, future h.act ≠ [] →
      (∃ rest, t.frames = h :: rest) ∧ t.mode = .run ∧
      ∀ fn j b, R.nodeOf h.point = some (fn, j) → R.prog[fn]? = some b →
        ∀ i z, (i, z) ∈ future h.act → CaptureFresh.freshAt b j i = true) :
    ∀ act, ∃ next origin, Landing R.toRealized m n src act (old act)
      (origins act) (future act) next origin := by
  obtain ⟨x, y, f, rest, b, a, look, strands, id, frames, stands, edits⟩ :=
    host_stack reach start.agreed step kind
  have after := before.tail step
  have idle (a : ActId) : Idle m n src a := by
    intro s st g tail turn hit _ _ run _ _ _ _
    rcases kind with ⟨t, eq⟩ | ⟨t, z, eq, hz, _, _, _, _, _, _, mode⟩
    · rw [turn] at eq
      cases eq
    · rw [turn] at eq
      cases eq
      obtain rfl := Option.some.inj (hit.symm.trans hz)
      rcases run with run | ⟨run⟩ | ⟨run⟩ <;> rw [run] at mode <;> cases mode
  refine turn_landings accounts free before reach start live step goes shape same present reading ?_ ?_
  · intro t found h mem
    have equal : t = y := (strand_after strands id found).elim And.right (fun h => (h.1 rfl).elim)
    subst t
    have was : h ∈ x.frames := frames ▸ mem
    obtain ⟨fn, j, c, state, _, point, body, settled, _⟩ :=
      start.agreed.share live src.concerns x look h was
    have here : (framesAt R m x f rest b a).At R h c state := by
      rw [stands.frames] at was
      rcases List.mem_cons.mp was with rfl | below
      · obtain ⟨i, k, pos, decl, input⟩ := stands.node
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans pos))
        exact .inl ⟨rfl, Option.some.inj (body.symm.trans decl), Option.some.inj (settled.symm.trans input)⟩
      · exact .inr ⟨below, fn, j, point, body, settled⟩
    obtain ⟨G, prior⟩ := (accounts h.act).at_frame (R := R) free before look was point body settled
    rw [stands.frames] at prior
    have paths := edits.paths reach (stands.static reach (List.mem_of_find?_eq_some look)) here prior
    have current : Paths (origins h.act) R.tc (old h.act) n.store (R.rootTy y.frames n.store)
        h.act G c state := by rw [frames, stands.frames]; exact paths
    have both := Paths.account (R := R) (m := m) (old := old h.act) current free after found mem
      point body settled (accounts h.act).operands (.inl rfl)
    have kept : Landing R.toRealized m n src h.act (old h.act) (origins h.act) (past h.act)
        (old h.act) (origins h.act) := ⟨both.1, both.2, fun _ _ => rfl, .kept (.inl rfl) (idle _), .same _ _⟩
    by_cases empty : future h.act = []
    · rw [empty]
      exact ⟨_, _, ⟨by simp, kept.account.paths⟩, kept.update, kept.waiting, kept.history, .same _ _⟩
    obtain ⟨⟨tail, stack⟩, run, fresh⟩ := reading _ (List.mem_of_find?_eq_some found) h mem empty
    rw [← id] at found
    obtain ⟨next, land⟩ := Landing.resume (R := R) kept (idle _) free after found stack run point body settled
      (shape fn c body) (fresh fn j c point body) (same h.act)
    exact ⟨next, _, land⟩
  · intro t ht missing
    have now := strand?_of_nodup (strandIds_nodup after) ht
    rcases strand_after strands id now with ⟨eq, _⟩ | ⟨_, prior⟩
    · rw [eq, look] at missing
      contradiction
    · rw [prior] at missing
      contradiction

end Kernel.CaptureArrival
