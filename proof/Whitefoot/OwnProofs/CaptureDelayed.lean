module

public import Whitefoot.OwnProofs.CaptureWaitTurns
public import Whitefoot.OwnProofs.CapturePending

/-! # Ordinary and delayed conversions in a single prefix extension -/

@[expose] public section


namespace Kernel.CaptureArrival

open CapturePrefix

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {own : Realized C P Ty} {ms : Nat → Machine P} {ss : Nat → StepSource}
  {i : Nat} {act : ActId} {old next : Valuation} {prior origin : Holder Ty → Loc Ty → Prop}
  {rs : List (Nat × Nat)}

/-- A delayed conversion names both turns. Its provenance refers to
the actual source row even though the update starts at the last wait. -/
inductive TurnOrigin (own : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (i : Nat) (act : ActId) (old next : Valuation) (prior : Holder Ty → Loc Ty → Prop) :
    (Holder Ty → Loc Ty → Prop) → Prop where
  | ordinary {origin : Holder Ty → Loc Ty → Prop} (source : OriginStep own (ms i) (ms (i+1)) (ss i) act old next prior origin) :
      TurnOrigin own ms ss i act old next prior origin
  | delayed {d : RowDone C P Ty} {p : P} {y z : Strand P} {start k : Nat}
      {G : TargetMap} {chosen : Holder Ty → Option (RowSelection Ty)}
      (program : d.R.toRealized = { own with val := d.R.val })
      (same : d.f.act = act) (value : d.R.val d.m d.f = old)
      (wait : WaitingOn d p ms ss start i y) (turn : ss i = .strand d.strand)
      (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
      (saved : Delivery d prior G chosen (ms (i+1)).store (d.R.rootTy z.frames (ms (i+1)).store))
      (point : d.R.nodeOf p = some (d.fn, k)) (renews : Renews d.b k old next) :
      TurnOrigin own ms ss i act old next prior (Arrived d k G prior next)

structure TurnLanding (own : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (i : Nat) (act : ActId) (old : Valuation) (prior : Holder Ty → Loc Ty → Prop)
    (rs : List (Nat × Nat)) (next : Valuation) (origin : Holder Ty → Loc Ty → Prop) : Prop where
  account : Account own (ms (i+1)) act origin rs next
  update : Advances own (ms i) (ms (i+1)) act old next
  waiting : act ∈ waitingActs (ms i) → act ∈ waitingActs (ms (i+1)) → next = old
  history : TurnOrigin own ms ss i act old next prior origin
  draws : CaptureFresh.Draws rs old next

theorem Landing.at_turn
    (land : Landing own (ms i) (ms (i+1)) (ss i) act old prior rs next origin) :
    TurnLanding own ms ss i act old prior rs next origin :=
  ⟨land.account, land.update, land.waiting, .ordinary land.history, land.draws⟩

theorem WaitingOn.land {d : RowDone C P Ty} {p : P} {y z : Strand P} {start : Nat}
    {G : TargetMap} {chosen : Holder Ty → Option (RowSelection Ty)}
    (wait : WaitingOn d p ms ss start i y)
    (value : d.R.val d.m d.f = old)
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (saved : Delivery d prior G chosen (ms (i+1)).store (d.R.rootTy z.frames (ms (i+1)).store))
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (wf : rangesWellFormed (ms (i+1)).store = true)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ a v, (a, v) ∈ rs →
      CaptureFresh.freshAt d.b k a = true)
    (same : ∀ a v w, (a, v) ∈ rs → (a, w) ∈ rs → v = w) :
    ∃ v tr, TurnLanding d.R.toRealized ms ss i d.f.act old prior rs v tr := by
  obtain ⟨k, v, point, account, update, active, renews⟩ :=
    wait.resume turn step found run saved free before wf shape fresh same
  subst old
  exact ⟨v, Arrived d k G prior v, account, update, fun _ h => (active h).elim,
    .delayed rfl rfl rfl wait turn found run saved point ⟨rs, renews⟩, renews.draws⟩

variable {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop}
  {reads : Nat → ActId → List (Nat × Nat)} {vs : Nat → ActId → Valuation}

/-- One turn of an activation: where its paths come from, and which integers
its values are made of. -/
structure TurnTaken (own : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (reads : Nat → ActId → List (Nat × Nat)) (i : Nat) (act : ActId) (old next : Valuation)
    (prior origin : Holder Ty → Loc Ty → Prop) : Prop where
  origin : TurnOrigin own ms ss i act old next prior origin
  draws : CaptureFresh.Draws (reads (i+1) act) old next

/-- Older turns remain indexed by the same machines, values and histories.
Ordinary landings, including pending deliveries, need no waiting record. -/
theorem Chosen.extend_with {keep : ActId → Prop} (prefixRun : Chosen own ms ss tracks reads i vs)
    (history : ∀ j < i, ∀ a, TurnTaken own ms ss reads j a (vs j a) (vs (j+1) a)
      (tracks j a) (tracks (j+1) a))
    (step : stepAt own.code own.env (ms i) (ss i) = some (ms (i+1)))
    (land : ∀ a, ∃ v tr, TurnLanding own ms ss i a (vs i a) (tracks i a) (reads (i+1) a) v tr ∧
      (keep a → v = vs i a ∧ tr = tracks i a)) :
    ∃ origins ws, Chosen own ms ss origins reads (i+1) ws ∧
      (∀ j ≤ i, origins j = tracks j ∧ ws j = vs j) ∧
      (∀ a, keep a → ws (i+1) a = vs i a ∧ origins (i+1) a = tracks i a) ∧
      ∀ j < i+1, ∀ a, TurnTaken own ms ss reads j a (ws j a) (ws (j+1) a)
        (origins j a) (origins (j+1) a) := by
  let new := fun a => (land a).choose
  let picked := fun a => (land a).choose_spec.choose
  have both (a) : TurnLanding own ms ss i a (vs i a) (tracks i a) (reads (i+1) a)
      (new a) (picked a) := (land a).choose_spec.choose_spec.1
  let origins := fun j => if j ≤ i then tracks j else picked
  have oldTrack (j) (le : j ≤ i) : origins j = tracks j := ite_eq_left le
  have last : origins (i+1) = picked := ite_eq_right (Nat.not_succ_le_self _)
  have saved : Chosen own ms ss origins reads i vs := by
    refine ⟨?_, prefixRun.edges⟩
    intro j le
    rw [oldTrack j le]
    exact prefixRun.accounts j le
  obtain ⟨ws, result, now, earlier⟩ := saved.install (new := new) step (by
    rw [last]
    exact fun a => ⟨(both a).account, (both a).update, (both a).waiting⟩)
  refine ⟨origins, ws, result, fun j le => ⟨oldTrack j le, earlier j le⟩, ?_, ?_⟩
  · rw [now, last]
    exact fun a => (land a).choose_spec.choose_spec.2
  intro j lt
  have le := Nat.le_of_lt_succ lt
  rw [oldTrack j le, earlier j le]
  rcases Nat.eq_or_lt_of_le le with rfl | h
  · rw [last, now]
    exact fun a => ⟨(both a).history, (both a).draws⟩
  · rw [oldTrack (j+1) h, earlier (j+1) h]
    exact history j h

theorem Chosen.extend_turn {keep : ActId → Prop} (prefixRun : Chosen own ms ss tracks reads i vs)
    (history : ∀ j < i, ∀ a, TurnTaken own ms ss reads j a (vs j a) (vs (j+1) a)
      (tracks j a) (tracks (j+1) a))
    (step : stepAt own.code own.env (ms i) (ss i) = some (ms (i+1)))
    (fixed : ∀ a, keep a →
      TurnLanding own ms ss i a (vs i a) (tracks i a) (reads (i+1) a) (vs i a) (tracks i a))
    (land : ∀ a, ¬keep a → ∃ v tr,
      TurnLanding own ms ss i a (vs i a) (tracks i a) (reads (i+1) a) v tr) :
    ∃ origins ws, Chosen own ms ss origins reads (i+1) ws ∧
      (∀ j ≤ i, origins j = tracks j ∧ ws j = vs j) ∧
      (∀ a, keep a → ws (i+1) a = vs i a ∧ origins (i+1) a = tracks i a) ∧
      ∀ j < i+1, ∀ a, TurnTaken own ms ss reads j a (ws j a) (ws (j+1) a)
        (origins j a) (origins (j+1) a) := by
  apply prefixRun.extend_with history step
  intro a
  by_cases h : keep a
  · exact ⟨_, _, fixed a h, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨v, tr, result⟩ := land a h
    exact ⟨v, tr, result, fun yes => (h yes).elim⟩

end Kernel.CaptureArrival
