import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
import Whitefoot.CallProof.OutsideKept
import Whitefoot.DescribeProof.BodyKept
import Whitefoot.DescribeProof.Returns.Parameters

/-!
# What the return reads through a parameter

Formation identifies the reference parameter even without choosing a
valuation of the caller's state. The entry copy leads to a root the
caller can read. The comparison that protects the contract read also
excludes each destination the caller left empty.
-/

namespace Kernel.DescribeProof.Returns

open ClauseReads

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
