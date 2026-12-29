import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
import Whitefoot.CallProof.OutsideKept
import Whitefoot.DescribeProof.BodyKept
import Whitefoot.DescribeProof.Returns.Supplied

/-!
# What the return reads through a parameter

Formation identifies the reference parameter even without choosing a
valuation of the caller's state. The entry copy leads to a root the
caller can read. The comparison that protects the contract read also
excludes each destination the caller left empty.
-/

namespace Kernel.DescribeProof.Returns

open ClauseReads

/-- The source comparison protects the entry selection across the actual
suffix independently of the final holder and the return obligations. -/
theorem original_read {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {rs : List Owned} {atEnd : Machine SourcePt}
    (h : DescribePremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) :
    ∀ e ∈ parameters k.act info passed, info.readsThrough e.name →
      ∃ i, OriginalRead prior s made earlier g atEnd.trace e.name e.held i := by
  have shape := returnShape_of (continuation_formed code into state)
  have plain : ∀ x ty z, (R.setting src).constant x = some (ty, z) → (R.setting src).referent ty = none :=
    fun x ty z hz => (h.reads.constants x ty z hz).1
  rintro e he ⟨cl, tag, hc, u, hu, name, sel⟩
  obtain ⟨ty, param, refers⟩ := (ClauseRoots.stated_uses (return_rooted h.laws plain shape hc) u hu).2 sel
  obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.mp refers
  have mem : (u.root, e.held) ∈ passed := by
    rw [name]
    exact (at_entry (info := info) (passed := passed) k.act).2 e he
  have lands := h.lands free ex
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ts, at_, caller, atNode, last, called, callee,
    inBody, two, targets, _, read⟩ := read_compared lands code ex row into
      (fun _ => CalleeNames.source_of_node h) state hc hu sel param referent mem
  obtain ⟨first, f, sub, ready, act₁, bound, _, selection⟩ :=
    passed_selection lands ex row ends at_ caller atNode last called callee inBody two targets read
  have eq : heldPlaces e.held = ts := by
    cases held : e.held <;> rw [held] at targets <;> cases targets <;> rfl
  rw [name, ← eq] at selection
  rw [name] at bound
  obtain ⟨i, _, recorded, _⟩ := selection.recorded
  exact ⟨i, first, f, sub, ready, act₁, bound, recorded, selection⟩

theorem read_places {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {rs : List Owned} {atEnd : Machine SourcePt}
    (h : DescribePremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    (running : atEnd.strand? s = some under) :
    ∀ e ∈ parameters k.act info passed, info.readsThrough e.name →
      (∀ p ∈ heldPlaces e.held ++ e.held.support.places, KeptRoot s under.holding k.act p.root) ∧
      (∀ p ∈ heldPlaces e.held, ∀ d ∈ (Control.call entry passed dests resume).vacated store, d.overlaps p = false) ∧
      WaysKept.HeadsKept store atEnd.store e.held ∧
      refValid atEnd.trace (.binding k.act (entryName e.name)) = true ∧
      ∃ i, lastBind atEnd.trace (.binding k.act (entryName e.name)) =
        some (i, heldPlaces e.held, e.held.support) := by
  have shape := returnShape_of (continuation_formed code into state)
  have plain : ∀ x ty z, (R.setting src).constant x = some (ty, z) → (R.setting src).referent ty = none :=
    fun x ty z hz => (h.reads.constants x ty z hz).1
  rintro e he ⟨cl, tag, hc, u, hu, name, sel⟩
  obtain ⟨ty, param, refers⟩ := (ClauseRoots.stated_uses (return_rooted h.laws plain shape hc) u hu).2 sel
  obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.mp refers
  have mem : (u.root, e.held) ∈ passed := by
    rw [name]
    exact (at_entry (info := info) (passed := passed) k.act).2 e he
  obtain ⟨valid, _, _, ts, _, targets, fits, bound, roots⟩ :=
    read_passed (h.lands free ex) code ex direct row into (fun _ => CalleeNames.source_of_node h) state ends hc hu sel param
      referent mem
  have eq : heldPlaces e.held = ts := by
    cases held : e.held <;> rw [held] at targets <;> cases targets <;> rfl
  rw [eq]
  obtain ⟨kept, heads⟩ := roots under running
  rw [name] at valid bound
  refine ⟨kept, ?_, heads, valid, bound⟩
  intro p hp d hd
  change d ∈ dests.filter (fun x => (store.get? x).isNone) at hd
  obtain ⟨dest, empty⟩ := List.mem_filter.mp hd
  exact fits.taken d dest (Option.isNone_iff_eq_none.mp empty) p hp

namespace Supplied

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {b : BodyReturn R src m prior}
  {run : Run b env start received}

/-- Only a read selected by a return clause needs the binding and
support evidence. Use the parameter list built from the incoming row. -/
def CheckedReads (run : Run b env start received) : Prop :=
  ∀ e ∈ b.params, b.info.readsThrough e.name →
    ∃ ty, (R.setting src).referent e.ty = some ty ∧ ∃ c : Capture run e.name e.held ty, Read c

theorem read_places (h : StaticPremises w permits src env start received) (check : CheckedReads run) :
    ∀ e ∈ b.params, b.info.readsThrough e.name →
      (∀ p ∈ heldPlaces e.held ++ e.held.support.places, KeptRoot b.s b.under.holding b.k.act p.root) ∧
      (∀ p ∈ heldPlaces e.held, ∀ d ∈ b.control.vacated b.store, d.overlaps p = false) ∧
      WaysKept.HeadsKept b.store b.atEnd.store e.held ∧
      refValid b.atEnd.trace (.binding b.k.act (entryName e.name)) = true ∧
      ∃ i, lastBind b.atEnd.trace (.binding b.k.act (entryName e.name)) =
        some (i, heldPlaces e.held, e.held.support) := by
  intro e he read
  obtain ⟨_, _, c, ok⟩ := check e he read
  obtain ⟨_, valid, _, fit, bound, roots, kept⟩ := read_passed h c read (fun _ => ok)
  refine ⟨roots, ?_, kept, valid, bound⟩
  intro p hp d hd
  change d ∈ b.dests.filter (fun x => (b.store.get? x).isNone) at hd
  obtain ⟨dest, empty⟩ := List.mem_filter.mp hd
  exact fit.taken d dest (Option.isNone_iff_eq_none.mp empty) p hp

/-- Entry reads come from the store before evaluation vacated destinations.
Exit reads use the store after the last row, restored to the caller. -/
theorem available (h : StaticPremises w permits src env start received) (check : CheckedReads run)
    {a2 : ArrivalAt (R.setting src)} {D : Place → Prop} (restored : b.Restores D a2)
    {v : SValuation} (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    (formed : b.info.formedIn b.state = true)
    (stand : ∀ x, ((R.setting src).constant x).isSome = true → (a2.store.get? ⟨.constant x, []⟩).isSome = true) :
    ∀ cl tag, (cl, tag) ∈ b.info.returnClauses → ∀ u ∈ cl.readUses,
      u.available (R.setting src) (returnFrame (R.setting src) b.params (bodyResult b.info b.k.act b.rs)
        b.a1.store a2.store a2.history) := by
  have args : ReturnArgs (R.setting src) b.state b.info v b.params :=
    return_args b.k.act run.bound.distinct (b.given.2.2.2.2.2 v hv cov)
  have plain : ∀ x ty z, (R.setting src).constant x = some (ty, z) → (R.setting src).referent ty = none :=
    fun x ty z hz => (h.reads.constants x ty z hz).1
  refine return_available h.laws plain (returnShape_of formed) args.1 args.2.1 rfl
    ⟨_, rfl⟩ stand (fun e he none_ => (parameter_held formed args he).1 none_) ?_
  intro cl tag hc u hu early sel e he name refers
  have read : b.info.readsThrough e.name := ⟨cl, tag, hc, u, hu, name.symm, by rw [sel]; rfl⟩
  obtain ⟨ty, ref, c, ok⟩ := check e he read
  obtain ⟨_, valid, counted, fit, _, _, _⟩ := read_passed h c read (fun _ => ok)
  refine ⟨?_, ty, ref, ?_⟩
  · have saved := (at_entry (info := b.info) (passed := b.passed) b.k.act).1 e he
      ((parameter_held formed args he).2 refers)
    rw [restored.history, saved]
    exact (h.validity _ _).1.trans valid
  · cases early with
    | true =>
      exact named_there h c.own (fun p hp => b.given.2.2.2.2.1.1 p fun d hd gone =>
        fit.taken d hd gone p hp) fit.atCall fit.whole counted
    | false =>
      obtain ⟨roots, away, _⟩ := read_places h check e he read
      exact named_there h c.own (fun p hp => place_of_emptied (restored.kept b.under b.running)
        (roots p (List.mem_append_left _ hp)) (away p hp)) fit.atEnd fit.whole counted

end Supplied

/-- Compare heads in the caller's stores. Outside a covering edit use
the replay. Below one, the destination cannot have been vacated, so both
arrivals agree there with their respective machine stores. -/
theorem heads_after {a b first last : Store} {Z : Root → Prop} {D : Place → Prop}
    {empty : List Place} {v : Held}
    (replayed : CallProof.KeptOutside (fun _ => True) D a b)
    (away : ∀ w, D w → ∀ x ∈ empty, x.overlaps w = false)
    (before : ∀ q, (∀ x ∈ empty, x.overlaps q = false) → a.get? q = first.get? q)
    (after : StrandLocal.SameOn Z last (b.emptied empty))
    (roots : ∀ p ∈ heldPlaces v ++ v.support.places, Z p.root)
    (heads : WaysKept.HeadsKept first last v) : WaysKept.HeadsKept a b v := by
  intro z d above part
  by_cases hit : ∃ w, D w ∧ w.covers d = true
  · obtain ⟨w, written, over⟩ := hit
    have off : ∀ x ∈ empty, x.overlaps d = false := fun x hx =>
      ov_apart_of_covers (away w written x hx) (ov_covers_refl x) over
    have root : Z d.root := by
      rw [← (ov_covers_iff.mp above).1]
      exact roots z (List.mem_append.mpr (part.imp_left And.left))
    rw [before d off, place_of_emptied after root off]
    exact heads z d above part
  · exact replayed.head (q := d) trivial fun w hw =>
      Bool.eq_false_iff.mpr fun cover => hit ⟨w, hw, cover⟩

end Kernel.DescribeProof.Returns
