module

public import Whitefoot.CallProof.Standing
public import Whitefoot.ConcurrencyProof.StrandTrace
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.MemberFrames
public import Whitefoot.DescribeProof.MemberRunSelf
public import Whitefoot.DescribeProof.ObjectsMade
public import Whitefoot.SafetyProof.EdgeTransfers
public import Whitefoot.SafetyProof.Ordered
public import Whitefoot.SafetyProof.RunCovered

/-! # One choice of formal parameters along an execution

Compare the first readings recorded by the traces themselves. A member
can read for a frame below it. Transport ownership of that frame's
origin to the newest machine before comparing the strands. -/

@[expose] public section


namespace Kernel.StateProof

open DescribeProof DescribeProof.FormalsApart ReferentVersions

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {xs : List (Machine SourcePt)}
  {s : StrandId} {act : ActId}

/-- An activation read on this history has one strand, its owner, and an
allocated number at every later machine. A call member reads for its starter. -/
theorem reading_owner (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    {n : Machine SourcePt} {ys : List (Machine SourcePt)} (sub : n :: ys <:+ m :: xs)
    {f : Frame SourcePt} (ready : Ready n s f) (same : f.readAct = act) :
    Lineage.Present m s ∧ Lineage.Owner m s act.1 ∧ FrameStep.Allocated m act := by
  have reach := newest_reached (execution_suffix _ n ys ex sub)
  have growth := StrandTrace.growth reach (ObjectsMade.reaches_between xs m ex sub)
  have members := memberFrames_reached (b := R.started src start received) accepts.contexts formed texts once reach
    (noneTaken_suffix xs m n ys ex none_ sub)
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
  have mem := List.mem_of_find?_eq_some found
  have base : ∃ h ∈ st.frames, h.act = act := by
    rw [frames]
    cases member : f.point.memberOf with
    | none => exact ⟨f, List.mem_cons_self, (MemberStacks.readAct_of_none member).symm.trans same⟩
    | some point =>
      obtain ⟨fn, p, root⟩ := point
      obtain ⟨h, below, eq⟩ := members.waits st mem [] f rest frames fn p root member
      exact ⟨h, List.mem_cons_of_mem _ below, eq.trans ((MemberStacks.readAct_of_some member).symm.trans same)⟩
  obtain ⟨h, here, eq⟩ := base
  have alloc := CallProof.frame_allocated reach mem (CallProof.mem_framed.mpr ⟨h, here, eq⟩)
  refine ⟨growth.present s ⟨st, found⟩, growth.owner ?_,
    CallProof.allocated_along reach (ObjectsMade.reaches_between xs m ex sub) alloc⟩
  rw [← eq, (FrameReach.struct_reaches reach).org st mem h here]
  exact StrandOrigins.frameOwner reach found here

/-- A trace already has an allocated activation, even when the
machine currently waits and the first reading was by a member. -/
theorem traced_allocated (know : RunsKnown R src)
    (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (trace : R.Traced src s act (m :: xs) p a inputs) :
    FrameStep.Allocated m act := by
  obtain ⟨_, _, _, _, began⟩ := (traced_places know accepts ex trace (List.suffix_refl _)).1
  exact (reading_owner ex none_ accepts formed texts once began.sub began.ready began.act_).2.2

private theorem first_suffix {n k : Machine SourcePt} {ys zs : List (Machine SourcePt)}
    {f g : Frame SourcePt} (ex : Execution (R.started src start received) env (m :: xs))
    (left : n :: ys <:+ m :: xs) (right : k :: zs <:+ m :: xs)
    (ready : Ready n s f) (same : f.readAct = g.readAct) (first : R.lastPoint src zs s g = none)
    (le : (n :: ys).length ≤ (k :: zs).length) : n :: ys = k :: zs := by
  rcases List.suffix_cons_iff.mp (List.suffix_of_suffix_length_le left right le) with eq | sub
  · exact eq
  · exact False.elim (arrived_before (execution_suffix _ k zs ex right) sub ready same first)

/-- Equality of the first reading includes its position in history.
A repeated machine or activation number alone would not identify it. -/
theorem same_first_reading (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    {t : StrandId} {n k : Machine SourcePt} {ys zs : List (Machine SourcePt)}
    {f g : Frame SourcePt} {p q e d : SPt} {a b : ArrivalAt (R.setting src)}
    (left : BeganWith R src s act (m :: xs) p a n ys f e)
    (right : BeganWith R src t act (m :: xs) q b k zs g d) :
    s = t ∧ n = k ∧ ys = zs ∧ f = g ∧ p.fn = q.fn ∧ a.entry = b.entry := by
  obtain ⟨hs, own, _⟩ := reading_owner ex none_ accepts formed texts once left.sub left.ready left.act_
  obtain ⟨ht, other, _⟩ := reading_owner ex none_ accepts formed texts once right.sub right.ready right.act_
  obtain rfl := own.unique other hs ht
  have same := left.act_.trans right.act_.symm
  have eq : n :: ys = k :: zs := by
    rcases Nat.le_total (n :: ys).length (k :: zs).length with le | le
    · exact first_suffix ex left.sub right.sub left.ready same right.first le
    · exact (first_suffix ex right.sub left.sub right.ready same.symm left.first le).symm
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  obtain rfl := ready_frame left.ready right.ready
  exact ⟨rfl, rfl, rfl, rfl, left.fn.trans right.fn.symm, left.entry.trans right.entry.symm⟩

/-- Only the step into the first reading needs row locality. At the
initial machine, admission of the entry arguments suffices. The test
includes range bases and selectors even for an empty target list. -/
theorem first_outside (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (earlier : ∀ u ys, u :: ys <:+ xs → ¬ Race u.trace)
    {n : Machine SourcePt} {ys : List (Machine SourcePt)} {f : Frame SourcePt}
    {p e : SPt} {a : ArrivalAt (R.setting src)}
    (began : BeganWith R src s act (m :: xs) p a n ys f e) :
    f.point.memberOf = none ∧ f.act = act ∧ EntryRecords.OutsideRefs n.store act := by
  have path := execution_suffix _ n ys ex began.sub
  cases ys with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := first_start path began.ready
    have role : (R.entryFrame src start).point.memberOf = none := by
      change (Code.entry (R.code src) : SourcePt).memberOf = none
      simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, (R.code src).entry_caller]
    have own := (MemberStacks.readAct_of_none (f := R.entryFrame src start) role).symm.trans began.act_
    refine ⟨role, own, ?_⟩
    rw [← own]
    intro x v ts get refs
    obtain ⟨_, _, admits⟩ := StartState.reference get refs
    exact ⟨List.all_eq_true.mpr fun q h => EntryRecords.admitted_outside (admits q (.inl h)),
      List.all_eq_true.mpr fun q h => EntryRecords.admitted_outside (admits q (.inr h))⟩
  | cons u rest =>
    obtain ⟨⟨srcStep, step⟩, prev⟩ := execution_tail path
    have sub : u :: rest <:+ xs := by
      rcases List.suffix_cons_iff.mp began.sub with eq | shorter
      · rw [(List.cons.inj eq).2]
        exact List.suffix_refl _
      exact (List.suffix_cons _ _).trans shorter
    have rows := places u n srcStep (newest_reached prev) (earlier u rest sub) step
    have first : MemberStacks.FirstArrival R src start received env n (u :: rest) s act :=
      ⟨⟨R.typing src, accepts.contexts, texts, once⟩, formed, path, rows,
        noneTaken_suffix xs m n _ ex none_ began.sub, began.ready.1,
        fun {_ _ _} before ready _ same => arrived_before path before ready (same.trans began.act_.symm) began.first⟩
    have role := first.plainFrame began.ready began.act_
    have own := (MemberStacks.readAct_of_none role).symm.trans began.act_
    refine ⟨role, own, ?_⟩
    rw [← own]
    intro x v ts get refs
    have outside : ∀ q : Place, q ∈ ts ∨ q ∈ v.support.places → outsideAct f.act q = true := by
      intro q mem
      unfold outsideAct
      cases root : q.root with
      | binding id name =>
        apply bne_iff_ne.mpr
        intro eq
        subst id
        exact first.noSelfSupport began.ready began.act_ (name := x) (q := q) ⟨v, ts, get, refs, mem⟩ root
      | _ => rfl
    exact ⟨List.all_eq_true.mpr fun q h => outside q (.inl h),
      List.all_eq_true.mpr fun q h => outside q (.inr h)⟩

#print axioms first_outside

/-- One installation supplies the starting row at every traced point
of its activation, including points before the current argument prefix.
The saved copies are compared only at that installation. -/
theorem starts_at_installation {w : Witness R} (know : RunsKnown R src)
    (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    {n : Machine SourcePt} {ys : List (Machine SourcePt)} {f : Frame SourcePt}
    {p e : SPt} {a : ArrivalAt (R.setting src)} {fn : SourceFn} {body : Body R.BodyTy}
    (began : BeganWith R src s act (m :: xs) p a n ys f e)
    (mem : fn ∈ (R.source src).fns) (name : p.fn = fn.name) (point : f.point = entryOf fn)
    (row : FnRow R w src fn body)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (earlier : ∀ u ys, u :: ys <:+ xs → ¬ Race u.trace)
    (apart : ParameterWritesApart n.store body act) (elements : ElementsKept n.store body act)
    (copies : ∀ x t, (x, t, BindMode.ref) ∈ body.params →
      n.store.root? (.binding act (entryName x)) = n.store.root? (.binding act x)) :
    ∀ ms q b inputs, ms <:+ m :: xs → R.Traced src s act ms q b inputs → q.fn = fn.name →
      ∀ st, R.stateAt src q = some st → RowStart (knownOf R src fn) body act st b := by
  have outside := (first_outside ex none_ accepts formed texts once places earlier began).2.2
  obtain ⟨i, j, g, view, k, o, node, code, atNode, _⟩ := id row
  have saved := began.saved accepts know.reads know.laws ends entries mem name point node code atNode copies
  intro ms q b inputs sub trace named
  have installed := traced_start_of_entry (w := w) know accepts ex trace sub mem named
  obtain ⟨other, listed, starts⟩ := installed (by
    intro u later h d first
    have eq := (same_first_reading ex none_ accepts formed texts once began first).2.1
    subst u
    exact ⟨body, row, outside, apart, elements, saved⟩)
  obtain rfl := row.unique listed
  exact starts

#print axioms starts_at_installation

/-- All the traces of a history, including the source of a pending
call, can use the same function of activation identifiers. -/
def TracksHistory (R : Reader) (w : Witness R) (src : SourceProgram)
    (history : List (Machine SourcePt)) (track : ActId → FormalTracking) : Prop :=
  ∀ s act ms p a inputs, ms <:+ history → R.Traced src s act ms p a inputs →
    ∀ fn ∈ (R.source src).fns, p.fn = fn.name → ∀ body, FnRow R w src fn body →
      track act = ⟨body.row, knownOf R src fn, UsedIn R src fn.name⟩

theorem tracks_history (w : Witness R) (know : RunsKnown R src)
    (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source) :
    ∃ track, TracksHistory R w src (m :: xs) track := by
  classical
  let names := fun (id : ActId) (fn : SourceFn) (body : Body R.BodyTy) =>
    fn ∈ (R.source src).fns ∧ FnRow R w src fn body ∧
    ∃ s ms p a inputs, ms <:+ m :: xs ∧ R.Traced src s id ms p a inputs ∧ p.fn = fn.name
  have pick : ∀ id, ∃ t : FormalTracking, ∀ fn body, names id fn body →
      t = ⟨body.row, knownOf R src fn, UsedIn R src fn.name⟩ := by
    intro id
    by_cases exists_ : ∃ fn body, names id fn body
    · obtain ⟨fn, body, mem, row, s, ms, p, a, inputs, sub, trace, name⟩ := exists_
      refine ⟨⟨body.row, knownOf R src fn, UsedIn R src fn.name⟩, ?_⟩
      rintro other code ⟨inside, listed, t, ns, q, b, out, part, traced, eq⟩
      obtain ⟨_, _, _, _, left⟩ := (traced_places know accepts ex trace sub).1
      obtain ⟨_, _, _, _, right⟩ := (traced_places know accepts ex traced part).1
      have same := (same_first_reading ex none_ accepts formed texts once left right).2.2.2.2.1
      obtain rfl := Formed.function_same know.reads mem inside (name.symm.trans (same.trans eq))
      obtain rfl := row.unique listed
      rfl
    · exact ⟨⟨[], [], fun _ => False⟩, fun fn body h => False.elim (exists_ ⟨fn, body, h⟩)⟩
  exact ⟨fun id => Classical.choose (pick id), fun s id ms p a inputs sub trace fn mem name body row =>
    Classical.choose_spec (pick id) fn body ⟨mem, row, s, ms, p, a, inputs, sub, trace, name⟩⟩

/-- Specialize the local trace proof to the common choice, retaining
the original function and body at the caller. -/
theorem TracksHistory.casesAt {w : Witness R} {history ms : List (Machine SourcePt)}
    {track : ActId → FormalTracking} (tracks : TracksHistory R w src history track)
    {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (sub : ms <:+ history) (trace : R.Traced src s act ms p a inputs)
    {fn : SourceFn} (mem : fn ∈ (R.source src).fns) (name : p.fn = fn.name)
    {body : Body R.BodyTy} (row : FnRow R w src fn body)
    (steps : TraceCases R src s act fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) history) :
    TraceCases R src s act p.fn (track act).row (track act).known (track act).used history := by
  rw [tracks s act ms p a inputs sub trace fn mem name body row, name]
  exact steps

#print axioms TracksHistory.casesAt

end Kernel.StateProof

namespace Kernel.SafetyAssembly.Input

open StateProof DescribeProof.FormalsApart

/-- The site formation projection of Static and the independent
reading rules suffice even before the newest machine has Seen. -/
theorem tracking {R : Reader} (i : Input R) (d : Reading R)
    (formed : SitesFormed (R.code i.src))
    (texts : ReaderTexts (R.code i.src).base.params (R.code i.src).base.source)
    (once : (R.typing i.src).SettlesAsRows (R.code i.src).base.params (R.code i.src).base.source)
    (reads : R.Reads i.src) (laws : StateLaws (R.setting i.src))
    (sound : DerivesSound (R.setting i.src) (R.derives i.src))
    {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution i.code i.env (m :: xs)) (none_ : NoneTaken m) :
    ∃ track, TracksHistory R d.witness i.src (m :: xs) track :=
  tracks_history d.witness (runsKnown_of_rules runsCovered acceptedCodeFormed i.accepts reads laws sound)
    ex none_ i.accepts formed texts once

/-- Only strict predecessors are queried for the row locality proof. -/
theorem Past.earlier_race_free {R : Reader} {i : Input R} {d : Reading R}
    {read : Event → Store} {m : Event} {xs : Path}
    (past : i.Past d read m) (ex : Execution i.code i.env (m :: xs)) :
    ∀ u ys, u :: ys <:+ xs → ¬ Race u.trace :=
  DescribeProof.earlier_history (X := fun u _ => ¬ Race u.trace) ex
    (fun u v src reach step path ys run => (past u v src reach step path ys run).2.ordered.1)

#print axioms Past.earlier_race_free
#print axioms tracking

end Kernel.SafetyAssembly.Input
