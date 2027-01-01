module

public import Whitefoot.DescribeProof.ReferentVersions.UseTraces

/-! # Local edits beside a fixed parameter's capture (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.FormalsApart StateProof

variable {σ : StateSetting} {S : State σ} {c : ArrivalAt σ} {v : SValuation}
  {base : Place} {h : Held} {ty : σ.Ty} {mode : Option RangeMode}

/-- All targets and the range base share the formal's physical root.
A selecting key set can instead come from another argument. -/
theorem capture_root (held : captureTyped σ ty mode c.entry base h = true)
    {q : Place} (mem : q ∈ h.targets.getD [] ∨ q ∈ h.support.places) :
    q.root = base.root ∨ q ∈ h.selectors := by
  rcases mem with target | support
  · have inside : q ∈ heldPlaces h := by cases h <;> exact target
    exact .inl (ov_covers_iff.mp (held_covered held q inside)).1
  rcases List.mem_append.mp support with parent | key
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp parent
    cases h with
    | owned => cases held
    | ref => simp [Held.support, Held.base] at hb
    | range run es ks =>
      have eq : b = run := List.mem_singleton.mp hb
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at held
      left
      rw [eq, held.1.1.1.2]
  exact .inr key

/-- Supplying fresh node values never changes the location of a root.
Below a non-projected binding a subscript can only extend its path. -/
theorem local_place {root : String} {path : SPath} {p : Place}
    (plain : S.formal? root = none) (places : v.place = c.place)
    (under : placeAtPath σ S v root path = some p) :
    ∃ ver q, (root, ver) ∈ S.roots ∧ c.place root = some q ∧ p.root = q.root := by
  have proj : S.projectionOf root = none := by simp [State.projectionOf, plain]
  unfold placeAtPath at under
  rw [places] at under
  cases hp : c.place root with
  | none => simp [hp] at under
  | some q =>
    cases hv : S.rootVer root with
    | none => simp [hp, hv] at under
    | some ver =>
      refine ⟨ver, q, mem_of_lookup _ hv, rfl, ?_⟩
      rw [hp, hv] at under
      dsimp only at under
      rw [proj] at under
      dsimp only at under
      split at under
      · cases under
        rfl
      split at under
      · obtain ⟨⟨tail, _⟩, _, found⟩ := Option.bind_eq_some_iff.mp under
        dsimp only at found
        split at found
        · cases found
          rfl
        · cases found
      · cases under

theorem capture_local_edit (held : captureTyped σ ty mode c.entry base h = true)
    {p : Place} (off : p.root ≠ base.root) {wk : WriteKind}
    (keys : ∀ q ∈ h.selectors, rangePathEnds (wk.event p) q = false) :
    h.endedBy (wk.event p) = false := by
  have away : ∀ q : Place, q.root = base.root → invalidates machineRel (wk.event p) q = false ∧
      rangePathEnds (wk.event p) q = false := by
    intro q same
    have ne : p.root ≠ q.root := by rw [same]; exact off
    cases wk <;> first | exact FormsProof.write_apart ne | exact FormsProof.consume_apart ne
  unfold Held.endedBy
  apply Bool.or_eq_false_iff.mpr
  constructor
  · apply List.any_eq_false.mpr
    intro q mem
    have inside : q ∈ heldPlaces h := by cases h <;> exact mem
    exact Bool.eq_false_iff.mp (away q (ov_covers_iff.mp (held_covered held q inside)).1).1
  · have spare : h.support.places.any (rangePathEnds (wk.event p)) = false := by
      apply List.any_eq_false.mpr
      intro q mem
      apply Bool.eq_false_iff.mp
      rcases capture_root held (.inr mem) with same | key
      · exact (away q same).2
      exact keys q key
    cases wk <;> exact spare

/-- The remaining comparisons at direct writes and scope exits are
only with selectors. The same applies to a selected plain path under
a local binding. Other targets need the full comparison. -/
def SelectorEdits (S : State σ) (a b : ArrivalAt σ) (v : SValuation) (h : Held) : Act σ → Prop
  | .write root path wk _ => ∀ p, placeUnder σ S v root path = some p →
      ∀ q ∈ h.selectors, rangePathEnds (wk.event p) q = false
  | .through ref path wk _ => ∀ t ∈ S.targetsOf S.nodes.length ref,
      t.selected v (evalAll σ v S) = true → ∀ p, throughPlace σ S v a.store ref t path = some p →
        (S.formal? t.root = none ∧ (t.capture == .plain) = true ∧
          ∀ q ∈ h.selectors, rangePathEnds (wk.event p) q = false) ∨
        h.endedBy (wk.event p) = false
  | .leave root => ∀ q ∈ h.selectors, q.root ∉ a.leaving root
  | act => CaptureSpared S a b v h act

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {inputs : SValuation → Prop} {pre post : List (Act (R.setting src))}
  {r : String} {d : FormalReads}

/-- Derive the separation at the current prefix from the activation,
including after an in-place operation. No occupancy result is used. -/
theorem FixedUse.local_edits (use : FixedUse (R := R) (src := src) st pre r d)
    (prem : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (edge : EdgeFrom R src m prior s f st a inputs)
    (listed : (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (safe : ∀ before act after, pre = before ++ act :: after →
      ∀ c e out, ActsTaken (R.setting src) st before a c inputs out →
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll before) c u →
      ∀ batch : List (String × Option Held), (∀ n ∈ (st.applyAll before).nodes, batch.lookup n.name = none) →
      ActTaken (R.setting src) (st.applyAll before) (u.supply batch) c e act →
      ∀ h, a.capture d = some h →
      BindingAt (st.applyAll before) c d.parameter (Place.binding f.readAct d.parameter) h →
      SelectorEdits (st.applyAll before) c e (u.supply batch) h act) :
    CaptureEvents (R := R) (src := src) f st a inputs pre d := by
  intro before act after split c e out taken u given cover batch fresh one ref cap binding
  have spare := safe before act after split c e out taken u given cover batch fresh one ref cap binding
  obtain ⟨_, ver, base, ty, mem, loc, held⟩ :=
    use.prefix_binding prem.accepts prem.reads prem.laws edge listed split taken given cover cap
  have origin : Origin R src m prior s f.readAct (SPt.of f.point) st a inputs :=
    .inr ⟨f, rfl, rfl, edge⟩
  obtain ⟨fn, member, name, _⟩ := origin_row prem covered free so origin
  obtain ⟨v, hv, _⟩ := (FormsProof.acts_back taken ⟨u, given, cover⟩).1
  obtain ⟨_, _, initial⟩ := origin_start prem covered free so origin ⟨v, hv⟩ member name
  have formal := (use.roots before _ split).1
  rw [split, List.append_assoc] at listed
  have formed := transfers_formed R src prem.accepts prem.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have now := initial.acts prem.laws formed.1 (known_along prem member listed name).2 taken ⟨u, given⟩
  rw [KnownReferents.formal_known now.wf] at formal
  have away : ∀ x old, (x, old) ∈ (st.applyAll before).roots →
      (st.applyAll before).known.lookup x = none → constantOfRoot x = none →
      ∀ q, c.place x = some q → q.root ≠ base.root := by
    intro x old root plain own q atQ
    exact now.separate.roots x ⟨old, root⟩ plain own q atQ r ⟨ver, mem⟩ (by rw [formal]; rfl) base loc
  have localOff : ∀ x path p, (st.applyAll before).formal? x = none → constantOfRoot x = none →
      placeAtPath (R.setting src) (st.applyAll before) (u.supply batch) x path = some p →
      p.root ≠ base.root := by
    intro x path p plain own under
    obtain ⟨old, q, rootMem, atQ, same⟩ := local_place plain
      (show (u.supply batch).place = c.place from cover.2.1) under
    rw [KnownReferents.formal_known now.wf] at plain
    rw [same]
    exact away x old rootMem plain own q atQ
  have acts : (st.applyAll before).actsFormed (act :: (after ++ post)) = true := formed.2
  rw [State.actsFormed, Bool.and_eq_true] at acts
  have one_ := acts.1
  have walk := KnownReferents.transfer_walks (G := KnownReferents.sourceFixes (R.stateParams src))
    prem.reads (KnownReferents.source_walks R src prem.accepts prem.reads prem.laws) member listed name
  have inside : act ∈ before ++ ((act :: after) ++ post) :=
    List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
  cases act with
  | write root path wk new =>
    have plain := write_beside prem.accepts prem.reads prem.laws member name listed
      (root := root) (show _ ∧ _ from walks_names walk _ inside).1
    intro p under
    exact capture_local_edit (wk := wk) held (localOff root (path.canonical (st.applyAll before).canon) p plain
      (OwnWriteApart.into_plain (v := u) (r := root) one_ rfl) under)
      (spare p under)
  | through refName path wk new =>
    intro t ht sel p under
    have own : constantOfRoot t.root = none := by
      simp only [Act.formedIn, Bool.and_eq_true] at one_
      obtain ⟨⟨⟨⟨_, each⟩, _⟩, _⟩, _⟩ := one_
      exact Writes.written_target each ht
    rcases spare t ht sel p under with ⟨plain, direct, keys⟩ | kept
    · rcases Writes.throughPlace_at under with ⟨_, found⟩ | ⟨other, _⟩
      · exact capture_local_edit (wk := wk) held (localOff t.root _ p plain own found) keys
      · cases direct.symm.trans other
    exact kept
  | leave root =>
    have own : (st.applyAll before).known.lookup root = none := by
      rw [now.knows]
      cases found : (knownOf R src fn).lookup root with
      | none => rfl
      | some desc =>
        exact False.elim (walk.spares _ inside root
          (.inr ⟨(root, desc), mem_of_lookup _ found, rfl⟩) rfl)
    obtain ⟨has, own_⟩ := Bool.and_eq_true_iff.1 one_
    obtain ⟨old, hv⟩ := Option.isSome_iff_exists.mp has
    intro z hz
    rcases capture_root held hz with same | key
    · unfold ArrivalAt.leaving
      cases atRoot : c.place root with
      | none => simp
      | some p =>
        obtain ⟨owner, path⟩ := p
        cases path with
        | cons => simp
        | nil =>
          intro gone
          exact away root old (mem_of_lookup _ hv) own (writableRoot_iff.1 own_) _ atRoot
            ((List.mem_singleton.mp gone).symm.trans same)
    exact spare z key
  | _ => exact spare

end Kernel.ReferentVersions
