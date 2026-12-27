import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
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

theorem reads {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {rs : List Owned} {atEnd : Machine SourcePt} {b : Store}
    (h : DescribePremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    (running : atEnd.strand? s = some under)
    (kept : StrandLocal.SameOn (KeptRoot s under.holding k.act) atEnd.store
      (b.emptied ((Control.call entry passed dests resume).vacated store))) :
    ∀ e ∈ parameters k.act info passed, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held,
      b.get? p = atEnd.store.get? p := by
  have shape := returnShape_of (continuation_formed code into state)
  have plain : ∀ x ty z, (R.setting src).constant x = some (ty, z) → (R.setting src).referent ty = none :=
    fun x ty z hz => (h.reads.constants x ty z hz).1
  refine reads_of_emptied (info := info) (params := parameters k.act info passed) kept ?_
  rintro e he ⟨cl, tag, hc, u, hu, name, sel⟩
  obtain ⟨ty, param, refers⟩ := (ClauseRoots.stated_uses (return_rooted h.laws plain shape hc) u hu).2 sel
  obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.mp refers
  have mem : (u.root, e.held) ∈ passed := by
    rw [name]
    exact (at_entry (info := info) (passed := passed) k.act).2 e he
  obtain ⟨_, _, _, ts, _, targets, fits, roots⟩ :=
    read_passed h code free ex row into state ends hc hu sel param referent mem
  have eq : heldPlaces e.held = ts := by
    cases held : e.held <;> rw [held] at targets <;> cases targets <;> rfl
  intro p hp
  rw [eq] at hp
  refine ⟨roots under running p hp, fun d hd => ?_⟩
  obtain ⟨dest, empty⟩ := List.mem_filter.mp hd
  exact fits.taken d dest (Option.isNone_iff_eq_none.mp empty) p hp

end Kernel.DescribeProof.Returns
