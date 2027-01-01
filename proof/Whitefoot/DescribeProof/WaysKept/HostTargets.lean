module

public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.ConcurrencyProof.SerialApart
public import Whitefoot.DescribeProof.WaysKept.HostPresence
public import Whitefoot.DescribeProof.WaysKept.Occupancy
public import Whitefoot.OwnProofs.HostSites
public import Whitefoot.SourceSitesFormed
public import Whitefoot.StateProof.Entry

/-!
# Host write targets and the caller's store [HOST-2, OP-12]

The host lists every place of each written parameter, including all
the elements of a range. Only the places listed need to be compared
with the machine, even when the result destination is empty.
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof Others

/-- Each place of a parameter the host writes is listed at the type the parameter
gives it. -/
theorem host_listed_typed {σ : StateSetting} {names : List String}
    {params : List (RootEntry σ.toRelSetting)} {targets : List (Place × σ.Ty)}
    (groups : hostTargets? σ params names = some targets) (distinct : (params.map (·.name)).Nodup)
    {e : RootEntry σ.toRelSetting} (he : e ∈ params) (written : e.name ∈ names)
    {p : Place} (hp : p ∈ heldPlaces e.held) :
    ∃ rty el, σ.referent e.ty = some rty ∧ (p, el) ∈ e.held.typedPlaces rty ∧ (p, el) ∈ targets := by
  have find : params.find? (·.name == e.name) = some e :=
    StateProof.find_name_of_unique RootEntry.name params he
      (fun b hb same => SerialSites.nodup_inj distinct b hb e he same) rfl
  unfold hostTargets? at groups
  obtain ⟨xs, all, flat⟩ := Option.bind_eq_some_iff.mp groups
  change some xs.flatten = some targets at flat
  cases flat
  obtain ⟨ys, mem, made⟩ := (mapM_some_each all).2 e.name written
  obtain ⟨b, hb, made⟩ := Option.bind_eq_some_iff.mp made
  have equal : b = e := Option.some.inj (hb.symm.trans find)
  subst b
  obtain ⟨ty, refers, made⟩ := Option.bind_eq_some_iff.mp made
  refine ⟨ty, ?_⟩
  generalize e.held = held at hp made ⊢
  cases held with
  | owned => cases hp
  | ref q keys =>
    change some [(q, ty)] = some ys at made
    cases made
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨ty, refers, List.mem_cons_self, List.mem_flatten.mpr ⟨_, mem, List.mem_cons_self⟩⟩
  | range base es keys =>
    obtain ⟨el, element, eq⟩ := Option.bind_eq_some_iff.mp made
    change some (es.map (·, el)) = some ys at eq
    cases eq
    exact ⟨el, refers,
      List.mem_flatMap.mpr ⟨el, Option.mem_toList.mpr element, List.mem_map.mpr ⟨p, hp, rfl⟩⟩,
      List.mem_flatten.mpr ⟨_, mem, List.mem_map.mpr ⟨p, hp, rfl⟩⟩⟩

theorem host_listed {σ : StateSetting} {sig : EntrySig σ} {inputs : List Owned}
    {writes : List Place} {params : List (RootEntry σ.toRelSetting)} {targets : List (Place × σ.Ty)}
    (passed : HostPassed σ sig inputs writes params targets)
    (distinct : (params.map (·.name)).Nodup)
    {e : RootEntry σ.toRelSetting} (he : e ∈ params)
    (written : e.name ∈ (σ.rowWrites sig.fn).map (·.1))
    {p : Place} (hp : p ∈ heldPlaces e.held) : p ∈ writes := by
  obtain ⟨_, _, _, groups, rfl⟩ := passed
  obtain ⟨_, el, _, _, listed⟩ := host_listed_typed groups distinct he written hp
  exact List.mem_map.mpr ⟨(p, el), listed, rfl⟩

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

theorem host_off_hole (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {made : Machine SourcePt}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {p : Place} (listed : p ∈ writes) (hole : store.get? dest = none) : dest.overlaps p = false := by
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨going, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  have equal : x = strand := Option.some.inj (found.symm.trans row.running)
  subst x
  refine HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := args)
    (waits := waits) (n := next) (evs := events) (store := store)
    (Q := fun _ _ _ _ u => u.get? dest = none → dest.overlaps p = false)
    ?_ owned run ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩ stack row.row hole
  intro d _ call empty
  rw [call.written] at listed
  obtain ⟨y, mem, eq⟩ := List.mem_map.mp listed
  obtain ⟨t, v, ty, value, _⟩ := call.holds y mem
  rw [← eq]
  rcases HostSites.beside call mem ty with apart | ⟨same, _⟩
  · unfold Place.overlaps at apart ⊢
    rw [Bool.or_comm]
    exact apart
  · rw [same, value] at empty
    cases empty

/-- Each place the host writes holds a value in the store its row left. -/
theorem host_filled (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {made : Machine SourcePt}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {p : Place} (listed : p ∈ writes) : ∃ v, store.get? p = some (.owned v) := by
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨going, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  have equal : x = strand := Option.some.inj (found.symm.trans row.running)
  subst x
  refine HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := args)
    (waits := waits) (n := next) (evs := events) (store := store)
    (Q := fun _ _ _ _ u => ∃ v, u.get? p = some (.owned v))
    ?_ owned run ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩ stack row.row
  intro d _ call
  rw [call.written] at listed
  obtain ⟨y, mem, eq⟩ := List.mem_map.mp listed
  obtain ⟨_, v, _, value, _⟩ := call.holds y mem
  exact ⟨v, by rw [← eq]; exact value⟩

/-- The places the host writes are apart from one another. -/
theorem host_apart (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {made : Machine SourcePt}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next)) :
    writes.Pairwise fun a b => a.overlaps b = false := by
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨going, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  have equal : x = strand := Option.some.inj (found.symm.trans row.running)
  subst x
  exact HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := args)
    (waits := waits) (n := next) (evs := events) (store := store)
    (Q := fun _ _ _ _ _ => writes.Pairwise fun a b => a.overlaps b = false)
    (fun _ _ call => call.apart) owned run ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩ stack row.row

theorem host_signature (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {made : Machine SourcePt}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of g.point) = some st)
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (declared : R.declaration src fn = some (sig, ty, written)) :
    sig.fn = fn ∧ ∀ x ∈ (R.setting src).rowWrites fn, x.2 = { path := [] } := by
  have plain := ready_plain (h.runsAt free reach) row.ready
  have ran := EntryRows.source_begins (R := R) (src := src) (ph := 0) plain (by exact fun no => no) row.row
  obtain ⟨f, _, _, _, _, fired⟩ := EntryCalls.row_fired h.accepts h.reads plain state ran
  obtain ⟨_, ⟨_, _, target, ws, ends, _, _, _, instance_, kind⟩, _⟩ := fired
  unfold instanceAt at instance_
  obtain ⟨token, _, resolved⟩ := Option.bind_eq_some_iff.mp instance_
  obtain ⟨sig', ty', written', d, found, _, agrees⟩ := h.declarations f.name token.start target resolved
  obtain ⟨name, _, _, whole, _⟩ := agrees.host fn ws ends kind
  rw [← name, declared] at found
  cases found
  rw [name]
  exact ⟨agrees.name, whole⟩

open DescribeProof.Formed StateProof.Extend

/-- Every written row place comes from a parameter of this very host
call. Its declared target is disjoint from any empty destination, so
we can start the occupancy proof in the store left by the row. -/
theorem host_present (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (host : HostReturn R src ms s act p q a a1 a2 args (st.applyAll before) info v)
    (z : Place) (hz : z ∈ heldPlaces held) (present : (ownedAt a1.store z).isSome = true) :
    (ownedAt a2.store z).isSome = true := by
  obtain ⟨now, prior, made, earlier, g, strand, store, events, fn, actual, waits, dest, writes, next,
    sent, value, values, last, within, row, rfl, rfl, given, wrote, arguments, leaves, same, name⟩ := host
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨_, acts, well, _⟩ := call_continues know h.accepts into state
  have atRoot : made.store.root? (.binding act root) = some held :=
    (binding_before h.laws taken (wellFormed_iff.mp (know.states _ _ state)) acts
      (call_operands h.reads into) ⟨v, admits, covers⟩ mem place holds
      (held_targets (h := held) (List.mem_append_left _ hz)) valid1).1
  have still : refValid last.trace (.binding act root) = true := by
    rw [← (h.validity last.trace _).1, ← leaves.1.1]
    exact valid2
  refine returned_present (wellFormed_iff.mp well) (ClauseReads.continuation_formed know.formed into state)
    returned arguments (leaves.2 _ _ _ _ into state v admits covers) ?_ present
  intro e he written p hp over _
  have listed : p ∈ writes := by
    obtain ⟨sig, _, _, _, declared, passed, _⟩ := given
    refine host_listed passed (List.nodup_cons.mp arguments.2.1).2 he ?_ hp
    rw [(host_signature h free reach row state declared).1, name]
    exact written
  have initial : (ownedAt store z).isSome = true := by
    unfold ownedAt
    rw [← get_below (same p (host_off_hole h free reach row listed)) over]
    exact present
  have final := host_write_present h free ex within row given wrote atRoot still hz initial listed over
  cases get : last.store.get? z with
  | none => simp [ownedAt, get] at final
  | some val =>
    cases val with
    | owned u => exact ⟨u, rfl⟩
    | _ => simp [ownedAt, get] at final

end Kernel.WaysKept
