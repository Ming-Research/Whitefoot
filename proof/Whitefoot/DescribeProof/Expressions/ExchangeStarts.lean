module

public import Whitefoot.DescribeProof.Expressions.ExchangeDestination
public import Whitefoot.DescribeProof.Expressions.ExchangeSpots
public import Whitefoot.DescribeProof.Expressions.ExchangeTemporarySlots

/-!
# A start of the second operand's path below a parameter [OP-11, REF-2]

The path of a reference no binding holds starts at a place that a valid binding refers to,
where it goes below a parameter's referent. The first write of the exchange may end such a
binding, but only through a key set it depends on: the write is at or beside each element
the second operand could select, and the binding's places are above one of them. So a start
whose binding's key sets are apart from the write is still a start after it
(`exchange_start_kept`). No other binding has to outlive the write.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend HeldReferences

section Starts

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}

/-- The binding `r` is valid and refers to the place `x` by `h`, through a target in
`root`, so a path into `root` may start at `x`. -/
def HeldStart (S : State σ) (v : SValuation) (a : ArrivalAt σ) (root : RefTarget) (r : String) (h : Held)
    (x : Place × σ.Ty) : Prop :=
  ∃ ver pos el t, (r, ver) ∈ S.roots ∧ a.place r = some pos ∧ σ.refValid a.history pos.root = true ∧
    contentIn (evalAll σ v S) ver = some h ∧ (S.tyOf ver).bind σ.referent = some el ∧ S.placesKnown ver = true ∧
    (S.targetsOf S.nodes.length ver).filter (RefTarget.selected v (evalAll σ v S)) = [t] ∧ t.root = root.root ∧
    (!t.entriesLength && (t.writable || !root.writable)) = true ∧
    x ∈ h.typedPlaces el

/-- Every start below a parameter's referent is one that a valid binding gives. -/
theorem HeldStart.of_spot {root : RefTarget} (formal : S.formal? root.root ≠ none) {x : Place × σ.Ty}
    (spot : x ∈ rootSpots σ S v a root) : ∃ r h, HeldStart S v a root r h x := by
  unfold rootSpots at spot
  rcases List.mem_append.1 spot with own | binding
  · cases is : S.formal? root.root with
    | none => exact (formal is).elim
    | some d => simp [is] at own
  · obtain ⟨⟨r, ver⟩, mem, atRoot⟩ := List.mem_flatMap.1 binding
    dsimp only at atRoot
    split at atRoot
    · next h el t content typed one =>
      split at atRoot
      · next ok =>
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
        obtain ⟨pos, loc, live⟩ := (Option.any_eq_true _ _).1 ok.1.1.1
        exact ⟨r, h, ver, pos, el, t, mem, loc, live, content, typed, ok.1.1.2, one, eq_of_beq ok.1.2, ok.2, atRoot⟩
      · cases atRoot
    · cases atRoot

theorem HeldStart.spot {root : RefTarget} {r : String} {h : Held} {x : Place × σ.Ty} (start : HeldStart S v a root r h x) :
    x ∈ rootSpots σ S v a root := by
  obtain ⟨ver, pos, el, t, mem, loc, live, content, typed, known, one, same, usable, here⟩ := start
  unfold rootSpots
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(r, ver), mem, ?_⟩)
  dsimp only
  rw [content, typed, one]
  dsimp only
  rw [ite_eq_left (by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨(Option.any_eq_true _ _).2 ⟨pos, loc, live⟩, known⟩, beq_iff_eq.2 same⟩, usable⟩)]
  exact here

/-- The binding that gives a start holds the reference in the store, and is no parameter's
referent. -/
theorem HeldStart.stored (cv : CoversUnder σ S a v) {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A)
    {root : RefTarget} {r : String} {h : Held} {x : Place × σ.Ty} (start : HeldStart S v a root r h x) :
    S.formal? r = none ∧ h.targets.isNone = false ∧
      ∃ pos, a.place r = some pos ∧ a.store.get? pos = some h := by
  obtain ⟨ver, pos, el, _, mem, loc, _, content, typed, known, _, _, _, here⟩ := start
  obtain ⟨tr, typed, refers⟩ := Option.bind_eq_some_iff.1 typed
  have own : S.formal? r = none := by
    cases formal : S.formal? r with
    | none => rfl
    | some d =>
      rw [al.clean r ver tr mem (.inl (by rw [formal]; rfl)) typed (by rw [refers]; rfl)] at known
      cases known
  refine ⟨own, ?_, pos, loc, (ordinary_held cv mem own loc).1.trans content⟩
  cases h with
  | owned _ => cases here
  | ref | range => rfl

theorem StoredSlots.emptied {s t : Store} (slots : StoredSlots s) (less : Emptied s t) : StoredSlots t := by
  intro r run es ks got
  rcases less.roots r with same | gone
  · exact slots r run es ks (same.symm.trans got)
  · rw [gone] at got
    cases got

/-- The first write of an exchange leaves a start of a path to the element `slot`, where it
is at no key set the binding depends on. -/
theorem exchange_start_kept {l : PlaceAt} {right fresh root old : String} {into : RefTarget} {op : Act σ}
    {prior out : SValuation → Prop} {A : Place → σ.Ty → Prop} {x y : Owned} {p base : Place} {steps : Path}
    {bt : σ.Ty}
    (wf : S.WellFormed = true) (once : RootsMade.OneEach S) (al : AliveNumbers S v a A)
    (made : l.writing right fresh = some op) (taken : ActsTaken σ S [op] a b prior out) (given : prior v)
    (cv : CoversUnder σ S a v) (dest : l.Is S a v p)
    (saved : contentIn (evalAll σ v S) (S.canon right) = some (.owned y))
    (first : a.store.get? p = some (.owned x))
    (write : Writes.Wrote S (S.perform op) a w root old bt base p steps (some (.owned y)))
    (memo : evalAll σ w S = evalAll σ v S) (places : w.place = v.place) (took : w.took = v.took)
    {r : String} {h : Held} {start slot : Place × σ.Ty} (at_ : HeldStart S v a into r h start)
    (way : LedFrom σ a.store start.1 start.2 slot.1 slot.2) (slots : StoredSlots a.store)
    (misses : ∀ name, l.through = some name → ∀ t ∈ S.targetsOf S.nodes.length name, r ≠ t.root)
    (safe : p.covers slot.1 = true → p = slot.1) (keys : ∀ key ∈ h.selectors, p.covers key = false) :
    start ∈ rootSpots σ (S.perform op) w b into := by
  obtain ⟨own, refers, pos', loc', stored⟩ := at_.stored cv al
  obtain ⟨ver, pos, el, t, mem, loc, live, content, typed, known, one, same, usable, here⟩ := at_
  cases Option.some.inj (loc.symm.trans loc')
  have below : ∃ e, ((∃ ks, h = .ref e ks) ∨ ∃ b es ks, h = .range b es ks ∧ e ∈ es) ∧
      e.covers slot.1 = true := by
    have inside := places_held here
    refine ⟨start.1, ?_, ledFrom_covers way⟩
    cases h with
    | owned _ => cases here
    | ref e ks => exact .inl ⟨ks, by rw [List.mem_singleton.1 (show start.1 ∈ [e] from inside)]⟩
    | range b es ks => exact .inr ⟨b, es, ks, rfl, inside⟩
  have each : ∀ b es ks, h = .range b es ks → ExchangeSlots b.toPlace es := by
    rintro b es ks rfl
    exact slots pos'.root b es ks (OwnWriteHistory.holds_whole stored rfl).2
  obtain ⟨now, _, valid⟩ := exchange_history_at made taken given cv dest saved first mem loc live stored
    below each safe
  have stays : (S.perform op).rootVer r = S.rootVer r := exchange_other_version made
    (fun _ is => exchange_direct_misses cv own (dest.1 r is).1 first loc stored refers) misses
  have has_ := has_of_isVer (wf_rootVer wf _ mem)
  have carry : Carried S (S.perform op) v w :=
    ⟨wf, write.wf.wellFormed, write.rooted.adds, write.rooted.known, fun _ _ => by rw [write.rooted.canon],
      fun _ _ => by rw [memo], took, places⟩
  have canon : S.has (S.canon ver) = true := by rw [canon_of_has wf has_]; exact has_
  exact HeldStart.spot (r := r) (h := h) ⟨ver, pos', el, t, mem_of_lookup _ (stays.trans (once.listed_ver mem)), now,
    valid.2 keys, (carry.content has_).trans content, by rw [carry.type has_]; exact typed,
    (known_in wf write.wf.wellFormed write.rooted.adds.nodes has_).trans known,
    (filter_carried carry (.inl has_) canon).trans one, same, usable, here⟩

end Starts

namespace ExchangeSite

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The call that began the activation compared the key sets of its arguments with every
write of the row, so the first write of an exchange is at none of them. -/
theorem entry_missed (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) {key : Place}
    (entry : ∀ fn j body, w.nodeOf u.f.point = some (fn, j) → (R.bodies src)[fn]? = some body →
      EntryKey m.store body u.f.act key) : u.p.covers key = false := by
  obtain ⟨_, prefix_, _, _⟩ := u.located.stands.stands
  obtain ⟨good, run⟩ := row_runs (h.runsAt free (newest_reached so.execution)) u.ready u.found
  obtain ⟨fn, j, body, _, _, point, bodyAt, nodeAt, state⟩ := RowPart.node_of good run
  let part := RowPart.ofPrefix good (h.tries free).attempts run point bodyAt nodeAt state prefix_
  obtain ⟨_, _, _, _, ⟨I⟩, count, _, _, gx, gy, _⟩ := EventCut.exchange_boundary part
    (h.tries free).headers h.ownership.named h.ownership.states
    (fun a b more path => h.ownership.exchanges free _ _ _ _ _ _ _ _ _
      (Realized.run_running.mp run) point part.nodeAtRow a b more _ _ path) u.plain rfl
  exact EventCut.exchange_entry_at_reads I count u.plain rfl gx gy key (entry fn j body point bodyAt)

end ExchangeSite

end Kernel.DescribeProof
