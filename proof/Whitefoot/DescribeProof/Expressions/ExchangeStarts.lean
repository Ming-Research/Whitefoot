module

public import Whitefoot.DescribeProof.Expressions.ExchangeDestination
public import Whitefoot.DescribeProof.Expressions.ExchangeMark
public import Whitefoot.DescribeProof.Expressions.ExchangeSpots
public import Whitefoot.DescribeProof.Expressions.ExchangeTemporarySlots
public import Whitefoot.DescribeProof.HeldReferences.WriteTyped

/-!
# A start of the second operand's path below a parameter [OP-11, REF-2]

The path of a reference no binding holds starts at a place that a valid binding refers to,
where it goes below a parameter's referent. The first write of the exchange may end such a
binding, through a key set it depends on. The arrival after the write saves the binding's
version, so the place is one the second write may start from (`exchange_start_saved`): the
write is at or beside each element the second operand could select, and leaves a value of
its type at the binding's places. No binding has to outlive the write.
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
  unfold rootSpots versionSpots at spot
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
  unfold rootSpots versionSpots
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

/-- A write that the second place admits is at or beside each element of a run above that
place, and is not above the run. -/
theorem slots_spare {p q : Place} {g : Held}
    (below : ∃ e, ((∃ ks, g = .ref e ks) ∨ ∃ b es ks, g = .range b es ks ∧ e ∈ es) ∧ e.covers q = true)
    (slots : ∀ b es ks, g = .range b es ks → ExchangeSlots b.toPlace es)
    (safe : p.covers q = true → p = q) (y : Held) : Spares p (some y) (some g) := by
  obtain ⟨e, shape, above⟩ := below
  rcases shape with ⟨ks, rfl⟩ | ⟨b, es, ks, rfl, mem⟩
  · refine ⟨?_, (by intro _ _ _ eq; cases eq), ?_, by intro h; cases h⟩
    all_goals
      intro h eq x hx
      cases eq
      rw [List.mem_singleton.1 (show x ∈ [e] from hx)]
      exact spared_above safe above
  have held := (slots b es ks rfl).spares mem above safe
  have off : p.covers b.toPlace = false := by
    refine Bool.eq_false_iff.2 fun over => ?_
    obtain ⟨stem, each⟩ := slots b es ks rfl
    obtain ⟨i, rfl⟩ := each e mem
    have below : b.toPlace.covers (b.toPlace.below (stem ++ [i])) = true :=
      covers_iff.2 ⟨rfl, List.prefix_append ..⟩
    have eq := held _ mem (covers_through over below)
    have len := (covers_iff.1 over).2.length_le
    rw [eq] at len
    simp [Place.below] at len
    omega
  refine ⟨?_, ?_, ?_, by intro h; cases h⟩
  · intro h eq x hx over
    cases eq
    rw [List.mem_singleton.1 (show x ∈ [b.toPlace] from hx), off] at over
    cases over
  · rintro _ _ _ eq
    cases eq
    exact off
  · intro h eq x hx over
    cases eq
    exact held x hx over

/-- The arrival after the first write saves a start of a path to the element `slot`, whether
or not the write ended the binding that gives it. -/
theorem exchange_start_saved (laws : StateLaws σ) {root old : String} {into : RefTarget}
    {A : Place → σ.Ty → Prop} {x y : Owned} {p base : Place} {steps : Path} {bt tp : σ.Ty}
    (wf : S.WellFormed = true) (al : AliveNumbers S v a A) (was : HeldReferences.TypedAt S v a)
    (cv : CoversUnder σ S a v) (first : a.store.get? p = some (.owned x))
    (put : a.store.put p (some (.owned y)) = some b.store)
    (led : HeldReferences.Reached σ a.store A p tp) (ok : typedHeld σ (.owned y) tp = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (memo : evalAll σ w S = evalAll σ v S) (places : w.place = v.place) (took : w.took = v.took)
    {r : String} {h : Held} {start slot : Place × σ.Ty} (at_ : HeldStart S v a into r h start)
    (way : LedFrom σ a.store start.1 start.2 slot.1 slot.2) (slots : StoredSlots a.store)
    (safe : p.covers slot.1 = true → p = slot.1) :
    start ∈ savedSpots σ T w (markedAt S a p b) into := by
  obtain ⟨own, _, pos', loc', stored⟩ := at_.stored cv al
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
  have spare := slots_spare below each safe (.owned y)
  obtain ⟨tr, type, refers⟩ := Option.bind_eq_some_iff.1 typed
  have has_ := has_of_isVer (wf_rootVer wf _ mem)
  have carry : Carried S T v w :=
    ⟨wf, write.wf.wellFormed, write.rooted.adds, write.rooted.known, fun _ _ => by rw [write.rooted.canon],
      fun _ _ => by rw [memo], took, places⟩
  have canon : S.has (S.canon ver) = true := by rw [canon_of_has wf has_]; exact has_
  have tracked := (al.held r ver pos' mem loc live).ordinary fun tg eq => by
    cases (List.cons.inj (one.symm.trans eq)).1
    have marks := (Bool.and_eq_true_iff.1 usable).1
    cases long : t.entriesLength with
    | false => rfl
    | true => rw [long] at marks; cases marks
  obtain ⟨_, _, settled⟩ := tracked h tr el content type refers known
  have there := referent_put laws al.aligned settled.places
    (was r ver pos' h tr el mem loc live content type refers known) led put spare
    fun _ _ _ => ⟨by rw [ownedAt_some first]; rfl, y, rfl, ok⟩
  refine mem_savedSpots.2 ⟨_, _, ver, h, tr, el, t, rfl, ?_,
    mem_sparedVersions mem own loc live stored (spared_of_spares spare), (carry.content has_).trans content,
    (carry.type has_).trans type, refers,
    (known_in wf write.wf.wellFormed write.rooted.adds.nodes has_).trans known,
    (filter_carried carry (.inl has_) canon).trans one, same, usable, here, there_value there start here⟩
  intro name listed
  obtain ⟨⟨z, k⟩, at_, rfl⟩ := List.mem_map.1 listed
  exact write.keeps z (ExitProof.lookup_isSome_of_mem (k := z) (b := k) at_)

end Starts

end Kernel.DescribeProof
