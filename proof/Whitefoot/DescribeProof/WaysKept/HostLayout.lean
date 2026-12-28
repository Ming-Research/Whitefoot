import Whitefoot.DescribeProof.WaysKept.HostTargets

/-!
# Host outcomes and ancestors of a surviving reference [HOST-2]

The declaration lists whole parameters. A surviving reference rules
out production at a strict ancestor. Every other produced place is
apart from that parameter, so even the words below it stay unchanged.
-/

namespace Kernel.WaysKept

open SerialMemberCalls DescribeProof Others ReadyArrivalsProof

private theorem puts_unchanged {pairs : List (Place × Held)} {a b : Store} {p : Place}
    (puts : Puts a pairs b) (off : ∀ x ∈ pairs, x.1.overlaps p = false) :
    b.get? p = a.get? p := by
  induction pairs generalizing a with
  | nil =>
    obtain rfl := puts
    rfl
  | cons x xs ih =>
    obtain ⟨u, _, put, rest⟩ := puts
    exact (ih rest fun y hy => off y (List.mem_cons_of_mem _ hy)).trans
      (StateProof.get?_put_apart put (off x List.mem_cons_self))

private theorem listed_apart {ps : List Place} {p q : Place}
    (apart : ps.Pairwise fun a b => a.overlaps b = false)
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q) : p.overlaps q = false := by
  induction ps with
  | nil => cases hp
  | cons a ps ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp hp with rfl | pTail
    · exact first q ((List.mem_cons.mp hq).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp hq with rfl | qTail
    · unfold Place.overlaps
      rw [Bool.or_comm]
      exact first p pTail
    exact ih rest pTail qTail

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

theorem host_ancestor (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {s : StrandId} {act : ActId} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (given : HostGives R src made g strand store fn args writes params v values)
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last)
    {x : String} {held : Held} (root : made.store.root? (.binding act x) = some held)
    (valid : refValid last.trace (.binding act x) = true)
    {p q : Place} (listed : p ∈ writes) (along : LiesAlong held q)
    (above : p.covers q = true) (ne : p ≠ q) : last.store.get? p = store.get? p := by
  have protectedPlace : ∃ z, p.covers z = true ∧
      ((z ∈ heldPlaces held ∧ p ≠ z) ∨ z ∈ held.support.places) := by
    rcases along with ⟨z, mem, over⟩ | ⟨b, es, ks, rfl, over⟩
    · refine ⟨z, ov_covers_trans above over, .inl ⟨mem, ?_⟩⟩
      rintro rfl
      exact ne (covers_antisymm above over)
    · exact ⟨b.toPlace, ov_covers_trans above over, .inr (List.mem_append_left _ List.mem_cons_self)⟩
  obtain ⟨z, over, hz⟩ := protectedPlace
  have targets := held_targets (h := held) (z := z)
    (List.mem_append.mpr (hz.imp_left fun h => h.1))
  obtain ⟨before, same, wrote, spares⟩ := host_production h free ex within row given ok root valid targets
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨owned, run⟩ := owned_reached h free reach
  have red : strand.redirect = [] :=
    ((reached_strands owned.1 owned.2.2.1).2.2 strand (List.mem_of_find?_eq_some row.running)).redirect
  have apart : writes.Pairwise fun a b => a.overlaps b = false := by
    obtain ⟨going, y, found, _, idle, mode, rest, stack⟩ := id row.ready
    have equal : y = strand := Option.some.inj (found.symm.trans row.running)
    subst y
    exact HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := args)
      (waits := waits) (n := next) (evs := events) (store := store)
      (Q := fun _ _ _ _ _ => writes.Pairwise fun a b => a.overlaps b = false)
      (fun _ _ call => call.apart) owned run ⟨reach, going, found, idle, mode, rest, stack⟩ stack row.row
  refine (puts_unchanged wrote.puts ?_).trans (same p listed)
  intro pair hx
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).1
  rw [Strand.reached_nil red] at eq
  refine listed_apart apart (eq ▸ hd) listed fun samePlace => spares z p over hz pair hx ?_
  rw [samePlace]
  exact ov_covers_refl _

end Kernel.WaysKept
