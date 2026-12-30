import Whitefoot.DescribeProof.HostDelivery
import Whitefoot.DescribeProof.Returns.Ancestors

/-!
# The arrival after the host writes its parameters

The host may stop partway through the target list. Replay just the
actual writes, but compare every target with the machine at delivery.
-/

namespace Kernel.DescribeProof.HostCalls

open CallProof StrandLocal
open SerialMemberCalls (Puts)

variable {ws : List (String × Place)}

private theorem prefix_edits : ∀ (ps : List Place) (vs : List Held) {a b : Store},
    Puts a (ps.zip vs) b → (∀ p ∈ ps, Returns.Listed ws p) →
    KeptOutside (fun _ => True) (Returns.Listed ws) a b
  | [], _, _, _, puts, _ => by
    obtain rfl := puts
    exact fun _ _ => .refl
  | _ :: _, [], _, _, puts, _ => by
    obtain rfl := puts
    exact fun _ _ => .refl
  | p :: ps, _ :: vs, _, _, ⟨_, _, put, rest⟩, listed => by
    intro r _
    refine FrameStep.Edits.trans (FrameStep.Edits.of_put put ?_ r)
      (prefix_edits ps vs rest (fun q hq => listed q (List.mem_cons_of_mem _ hq)) r trivial)
    exact ⟨p, listed p List.mem_cons_self, ov_covers_refl p⟩

private theorem separate_targets
    (apart : (ws.map Prod.snd).Pairwise (fun p q => p.overlaps q = false)) :
    ∀ w ∈ ws, ∀ v ∈ ws, v.2.covers w.2 = true → v.1 = w.1 := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at apart
    intro w hw v hv cover
    rcases List.mem_cons.mp hw with rfl | hw <;> rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · have away := apart.1 v.2 (List.mem_map_of_mem hv)
      simp [Place.overlaps, cover] at away
    · have away := apart.1 w.2 (List.mem_map_of_mem hw)
      simp [Place.overlaps, cover] at away
    · exact ih apart.2 w hw v hv cover

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {prior earlier : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {made atEnd : Machine SourcePt} {g : Frame SourcePt}
  {strand : Strand SourcePt} {store before : Store} {events : List RowEvent}
  {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}

private theorem targets_mutable (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next)) :
    ∀ p ∈ writes, ∀ c, p.root ≠ .constant c := by
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨going, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  have equal : x = strand := Option.some.inj (found.symm.trans row.running)
  subst x
  refine HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := args)
    (waits := waits) (n := next) (evs := events) (store := store)
    (Q := fun _ _ _ _ _ => ∀ p ∈ writes, ∀ c, p.root ≠ .constant c)
    ?_ owned run ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩ stack row.row
  intro d frames call p mem
  have all := d.history.agree.2 d.running.2.1 _ _ d.running.2.2.1
  rw [Strand.awaited_run d.running.2.2.2.2.1, d.running.2.2.2.1, frames] at all
  exact HostSites.fixed frames (by rw [frames]; exact all.2) (call.source (List.mem_cons_of_mem _ mem))

/-- This precedes the use of the post-call half of call separation. -/
theorem taken_after_writes (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {a1 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    (initially : ArgumentStoresAgree a1.store store events (.host fn args waits dest writes next))
    {m : Machine SourcePt} (ended : CallEnds R src (m :: prior) s made earlier g store events params atEnd (.host fn args waits dest writes next))
    (ordered : ws.map Prod.snd = writes)
    {values : List Held} (kept : SameOn (Readable id s strand.holding) store before)
    (actual : Puts before (writes.zip values) atEnd.store) :
    let a2 := { a1 with store := hostWritten a1.store (writes.zip values), history := R.history src atEnd.trace }
    TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      ws a1 a2 params atEnd := by
  obtain ⟨apart, filled⟩ := before_writes h free reach row initially kept
  obtain ⟨puts, readback, _, outside⟩ := replay_writes h free reach row initially kept actual
  have listed : ∀ p ∈ writes, Returns.Listed ws p := by
    rw [← ordered]
    intro p hp
    obtain ⟨⟨x, q⟩, hq, eq⟩ := List.mem_map.mp hp
    exact ⟨x, by change q = p at eq; subst q; exact hq⟩
  have member : ∀ z ∈ ws, z.2 ∈ writes := by
    rw [← ordered]
    exact fun _ hz => List.mem_map_of_mem hz
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ended, ?_, ?_, fun z hz => readback _ (member z hz)⟩
  · intro x ty k _
    exact (outside ⟨.constant x, []⟩ fun p hp =>
      ov_overlaps_of_root (targets_mutable h free reach row p hp x)).symm
  · intro p away
    apply outside
    intro q hq
    obtain ⟨x, hx⟩ := listed q hq
    exact Bool.eq_false_iff.mpr (away (x, q) hx)
  · refine Returns.ancestors (prefix_edits writes values puts listed)
      (separate_targets (by rw [ordered]; exact apart)) ?_
    intro z hz i hi
    obtain ⟨v, value⟩ := (filled _ (member z hz)).2.2
    exact Returns.above_present (p := z.2) (s := a1.store) (a := v) (by simp [ownedAt, value]) i hi

end Kernel.DescribeProof.HostCalls
