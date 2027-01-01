module

public import Whitefoot.DescribeProof.HeldReferences.NumberWrites
public import Whitefoot.DescribeProof.WaysKept.Enters

/-! # The table of an incoming selection is outside the writable places -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Writes ReferencesSelect

variable {σ : StateSetting}

/-- In particular, the empty selection supplies this separation. No
argument about the address of a first element is needed. -/
def EntryTables (sig : EntrySig σ) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop) : Prop :=
  ∀ x tx p base es ks ty, (x, tx, true) ∈ sig.params → a.place x = some p →
    a.store.get? p = some (.range base es ks) → σ.referent tx = some ty →
    Wordlike σ a.store A (base.below [Layout.lengths])

theorem entry_tables {sig : EntrySig σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (unmarked : a.saved = none) (beside : WordsApart σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (stateAtEntry σ sig).readMeasures a v)
    (located : WaysKept.ArgumentsLocated σ sig a)
    (own : ∀ p ∈ sig.params, referentBinding p.1 = none) (separate : FormalsApart.Separate (entryRoots σ sig) a) :
    ∃ A, AliveNumbers (stateAtEntry σ sig).readMeasures v a A ∧ EntryTables sig a A := by
  have args := located.led
  obtain ⟨⟨T, roots, given, ranges⟩, _⟩ := located
  have like := entry_state laws ha.1
  have initial := entry_cover laws ha.1 like cover
  have al := entry_alive_at laws unmarked beside ha initial args own separate T roots given
  have selected : AliveNumbers (entryRoots σ sig) v a (EntryPlaces σ sig a v T) := by
    refine { al with held := fun r ver p mem hp valid => .inl ⟨al.held r ver p mem hp valid, ?_⟩ }
    intro m es ks t ty value typed ref known tg among
    obtain ⟨tx, param⟩ := entry_known ha.1 mem known
    obtain ⟨q, g, at_, held, _, _, isRef⟩ := ha.2.2.2.1 r tx true param
    obtain ⟨_, d, el, place, refers, captured⟩ := isRef rfl
    rw [(entryRoots_root_mem ha.1 mem).1] at value among
    obtain rfl := Option.some.inj ((entryRoots_root_content ha v initial param at_ held).symm.trans value)
    rw [entry_ref_targets ha.1 param refers] at among
    obtain rfl := List.mem_singleton.mp (List.mem_filter.mp among).1
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
    obtain ⟨⟨⟨⟨mode, rfl⟩, _⟩, _⟩, _⟩ := captured
    obtain ⟨u, led, shape, slots⟩ := ranges r tx q _ es ks el param at_ held refers
    refine ⟨.inl ⟨rfl, initial.2.1 ▸ place, "&" ++ r, es, ks, ?_, ?_, shape⟩,
      u, slots, fun x t hx => ⟨?_, aligned_led laws T a.store _ _ _ _ hx.2 led⟩⟩
    · change (entryRoots σ sig).projectionOf (referentName r) = _
      unfold State.projectionOf
      rw [(entry_formal ha.1 param).2]
      change (guard ((sig.ranges.lookup r).isSome = true) >>= fun _ => some ("&" ++ r)) = _
      simp [mode, guard]
    · have node : (⟨entryVerName r, .ver (.value ("&" ++ r)), tx⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
        entryRoots_node_of ha.1 param (by simp [paramNodes, refers])
      exact (node_content (entryRoots_wellFormed laws ha.1) v node).symm.trans value
    · refine component_wordlike laws (T := T) (A := EntryPlaces σ sig a v T) (fun _ _ one => one.2)
        led ?_ x t ⟨x, t, hx, ledFrom_self _ _ _⟩
      intro tag path el step
      obtain ⟨k, rfl⟩ := slots tag path el step
      rfl
  have wf := entryRoots_wellFormed laws ha.1
  refine ⟨_, aliveWith_same wf like.2.wellFormed like.1.adds.nodes like.1.roots like.1.formal?
    (fun _ _ => rfl) rfl rfl initial selected (fun _ => Inactive.either) ?_, ?_⟩
  · intro x has was
    refine was.extend wf like.2.wellFormed like.1.adds.nodes like.1.formal? (fun _ _ => rfl) rfl
      (fun _ _ => rfl) has ?_
    intro tg _ _ _ _ k ty hk ht
    refine ⟨k, ?_, ?_⟩
    · unfold State.rootVer
      rw [like.1.roots]
      exact hk
    · rw [tyOf_cases wf like.2.wellFormed like.1.adds.nodes (.inl (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ hk))))]
      exact ht
  intro x tx p base es ks ty mem place held ref
  obtain ⟨u, baseLed, _, slots⟩ := ranges x tx p base es ks ty mem place held ref
  refine component_wordlike laws (T := T) (fun _ _ one => one.2) baseLed ?_
  intro tag path el step
  obtain ⟨k, rfl⟩ := slots tag path el step
  rfl

/-- The entry obligation of `RunKeeps`. Take the machine at which this
activation arrived, even if it now stands in a much later machine. -/
theorem numberEntry_holds {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (noTail : EntryRecords.NoTransfer R src start received prior)
    (ex : Execution (R.started src start received) env (m :: prior))
    (know : FormalsApart.RunsKnown R src)
    {s : StrandId} {act : ActId} {p : SPt} {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) (arrival : EntryArrival (R.setting src) sig a)
    (begins : R.BeginsAt src s act (m :: prior) p a) :
    HoldsInState R src (fun st v a => ∃ A, AliveNumbers st v a A ∧ EntryTables sig a A) p a (fun _ => True) := by
  intro st state v _ cover
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  rw [into] at made
  simp only [transferRule, Option.some.injEq] at made
  subst made
  subst eq
  obtain ⟨g, hg, found⟩ := HeaderCounters.entry_own know.reads into
  obtain ⟨_, found', _, names, _⟩ := know.reads.entry g hg
  rw [found] at found'
  cases found'
  have own : ∀ x ∈ sig.params, referentBinding x.1 = none := fun x mem =>
    (FormsProof.params_own know.reads hg x.1 (by rw [← names]; exact List.mem_map_of_mem mem)).1
  obtain ⟨_, types⟩ := h.places
  have unmarked : a.saved = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := begins
    rfl
  refine entry_tables know.laws unmarked types.apart arrival cover (WaysKept.enters_located h free ex noTail into arrival begins) own ?_
  obtain ⟨place, outside⟩ := begins_outside h free noTail ex begins
  exact FormalsApart.entry_separate arrival place outside own

end Kernel.DescribeProof.HeldReferences
