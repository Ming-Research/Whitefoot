module

public import Whitefoot.DescribeProof.ClauseReads.AtHeader

/-!
# What a visit of a loop's header reads (part L8)

`visit_entering` and `visit_again` say that the invariants of a loop find what
they read at an arrival, on entering the loop and for a further iteration. They
ask nothing of the code or of the run: the header is formed
(`FormedHeader`), the roots its invariants and endpoints read are live at the
arrival, and each reference there selects its target in the state the edge
leads from. `Invariants.lean` takes them for a walk of an activation and
`SafetyProof/MemberReads.lean` for the execution of a site's member.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open ClauseReads
open StateProof.HeaderInvariants (clauseNames binder_cases withBinder_name withBinder_names base_covers
  withBinder_covers)
open StateProof.HeaderBinder (CountedOk)

variable {σ : StateSetting}

/-- The counter's place holds an owned value where it holds what a live root of
no reference's type does. -/
theorem counter_held {st : State σ} {a : ArrivalAt σ} {r k : String} {ty : σ.Ty}
    (live : RootLive σ st a r false) (hk : st.rootVer r = some k) (ht : st.tyOf k = some ty)
    (noRef : σ.referent ty = none) {p q : Place} (hq : a.place r = some q)
    (same : a.store.get? p = a.store.get? q) : ∃ o, a.store.get? p = some (.owned o) := by
  obtain ⟨q', hd, hq', hg, owned, _⟩ := live
  have e : q = q' := Option.some.inj (hq.symm.trans hq')
  subst e
  obtain ⟨o, ho⟩ := owned k ty hk ht noRef
  exact ⟨o, by rw [same, hg, ho]⟩

/-- What the judgment of a header says of the state on entering the loop and of
those that go on with it, each relation of its invariants being formed where the
header gives the names. -/
structure FormedHeader (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ)
    (h : HeaderInfo) (nexts : List (State σ)) : Prop where
  wf : entering.WellFormed = true
  formed : h.formedIn entering nexts = true
  known : ∀ s ∈ headerValues σ derives entering h :: entering :: nexts,
    s.namedPlacesKnown (h.stated.flatMap Stated.readNames) = true
  own : h.binderOwn entering (clauseNames h) = true
  keptBy : ∀ s ∈ nexts, h.keptBy entering s = true
  stay : h.keptByNexts entering nexts = true
  stated : ∀ s ∈ h.stated, ∃ ctx k, statedFailure σ.toRelSetting ctx k s = none
  uses : UsesIn (headerValues σ derives entering h) h.stated

section Visits

variable {derives : State σ → Obligation → Bool} {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a' : ArrivalAt σ} {out : SValuation → Prop} (laws : StateLaws σ)
  (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
  (H : FormedHeader σ derives entering h nexts)
include laws counts H

/-- What the invariants of a loop read is there on entering it. -/
theorem visit_entering (stand : ∀ x, (σ.constant x).isSome = true → (a'.store.get? ⟨.constant x, []⟩).isSome = true)
    (kept : ConstantsKept σ.toRelSetting a'.entry a'.store)
    (selecting : ∀ v, out v → CoversUnder σ entering a' v → Selecting entering a' v)
    (uses : UsesLive σ entering a' h.stated (h.counted.map (·.name))) (ends : EndpointsLive σ entering a' h)
    (binder : BinderHolds σ h entering a' false) :
    ReadsAvailable σ (headerValues σ derives entering h) a' h.stated (FromHeader entering entering h a' out) ∧
      ReadsHeld σ entering a' (entering.valueReads h.endpoints) ∧
      ReadsHeld σ (baseBatchState entering h) a' ((baseBatchState entering h).readsFor h.stated) ∧
      ∀ v, out v → CoversUnder σ entering a' v →
        ReadSources σ (baseBatchState entering h) v a' (h.stated.flatMap Stated.readUses) := by
  have wf := H.wf
  have formed := H.formed
  have own := H.own
  have usesH := H.uses
  have knownE := H.known _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have S := headerReads laws derives wf formed
  have A := Arrived.self wf h
  have lower : ∀ b, h.counted = some b → b.lower ∈ h.endpoints := by
    intro b hc
    unfold HeaderInfo.endpoints
    rw [hc]
    show b.lower ∈ [b.lower, b.upper]
    exact List.mem_cons_self
  have root : ∀ b, h.counted = some b → ∀ rl ru vl vu tl, CountedOk entering nexts h b rl ru vl vu tl →
      (h.counted.bind fun b => entering.names.lookup b.lower) = some rl := by
    intro b hc rl ru vl vu tl cok
    rw [hc]
    exact cok.nameLower
  have counter : CounterRoot entering a' h (h.counted.bind fun b => entering.names.lookup b.lower) := by
    intro b hc
    obtain ⟨tl, _, rl, ru, vl, vu, cok⟩ := S.counter b hc
    exact ⟨rl, vl, tl, root b hc rl ru vl vu tl cok, cok.verLower, cok.tyLower, counter_plain wf own hc cok,
      ends b.lower (lower b hc) rl cok.nameLower⟩
  have usesB := batch_uses laws A formed S own usesH
    (root := h.counted.bind fun b => entering.names.lookup b.lower)
    fun b hc rl ru vl vu tl cok => ⟨rl, vl, root b hc rl ru vl vu tl cok, cok.verLower, cok.tyLower⟩
  have formal : ∀ r, (h.counted.bind fun b => entering.names.lookup b.lower) = some r →
      entering.formal? r = none := by
    intro r hr
    obtain ⟨b, _, hx⟩ := Option.bind_eq_some_iff.1 hr
    exact StateProof.formal?_of_name hx
  have wB := withBinder_wf wf h formal
  refine ⟨⟨H.stated, fun w hw hcw => ?_⟩,
    fun v hc => names_held wf hc fun x hx r hr => ends x hx r hr,
    fun v hc => reads_held laws counts wB hc stand usesB (batch_live uses usesB counter), fun v hv hc => ?_⟩
  · obtain ⟨v, hv, hc, keeps, summary, _⟩ := hw
    refine (sources_at laws counts S.wf hcw stand kept usesH (header_ready laws A formed S own
      (selecting v hv hc) knownE uses usesH (fun b hb => ?_) hc hcw keeps summary.1)).1
    obtain ⟨x, y, hx, hy, same⟩ := binder b hb
    obtain ⟨tl, _, rl, ru, vl, vu, cok⟩ := S.counter b hb
    have hy' : a'.place rl = some y := by simpa [cok.nameLower] using hy
    obtain ⟨o, ho⟩ := counter_held (ends b.lower (lower b hb) rl cok.nameLower) cok.verLower cok.tyLower
      (counter_plain wf own hb cok) hy' same
    exact ⟨x, o, hx, ho⟩
  · exact (sources_at laws counts wB (base_covers wf h hc) stand kept usesB
      (batch_ready wf formal (selecting v hv hc) knownE uses usesB counter)).1

/-- What the invariants of a loop read is there for a further iteration. -/
theorem visit_again (here : input ∈ nexts) (wf : input.WellFormed = true)
    (stand : ∀ x, (σ.constant x).isSome = true → (a'.store.get? ⟨.constant x, []⟩).isSome = true)
    (kept : ConstantsKept σ.toRelSetting a'.entry a'.store)
    (selecting : ∀ v, out v → CoversUnder σ input a' v → Selecting input a' v)
    (uses : UsesLive σ input a' h.stated (h.counted.map (·.name))) (ends : EndpointsLive σ input a' h)
    (counterLive : ∀ b, h.counted = some b → RootLive σ input a' b.next false)
    (binder : BinderHolds σ h entering a' true) :
    ReadsAvailable σ (headerValues σ derives entering h) a' h.stated (FromHeader entering input h a' out) ∧
      ReadsHeld σ (nextBatchState input h) a' ((nextBatchState input h).readsFor h.stated ++
        (nextBatchState input h).valueReads h.endpoints) ∧
      ∀ v, out v → CoversUnder σ input a' v →
        ReadSources σ (nextBatchState input h) v a' (h.stated.flatMap Stated.readUses) := by
  have wfE := H.wf
  have formed := H.formed
  have own := H.own
  have usesH := H.uses
  have knownI := H.known _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here))
  have S := headerReads laws derives wfE formed
  have A := Arrived.next laws wfE wf formed here (H.keptBy _ here) H.stay
  have root : ∀ b, h.counted = some b → h.counted.map (·.next) = some b.next := by
    intro b hc
    rw [hc]
    rfl
  have counter : CounterRoot input a' h (h.counted.map (·.next)) := by
    intro b hc
    obtain ⟨tl, _, rl, ru, vl, vu, cok⟩ := S.counter b hc
    obtain ⟨_, k, hk, ht⟩ := cok.next input here
    exact ⟨b.next, k, tl, root b hc, hk, ht, counter_plain wfE own hc cok, counterLive b hc⟩
  have usesB := batch_uses laws A formed S own usesH (root := h.counted.map (·.next))
    fun b hc rl ru vl vu tl cok => by
      obtain ⟨_, k, hk, ht⟩ := cok.next input here
      exact ⟨b.next, k, root b hc, hk, ht⟩
  have formal : ∀ r, h.counted.map (·.next) = some r → input.formal? r = none := by
    intro r hr
    obtain ⟨b, hc, hx⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨_, _, _, _, _, _, cok⟩ := S.counter b hc
    rw [← hx]
    exact (cok.next input here).1
  have wB := withBinder_wf wf h formal
  refine ⟨⟨H.stated, fun w hw hcw => ?_⟩, fun v hc => ?_,
    fun v hv hc => ?_⟩
  · obtain ⟨v, hv, hc, keeps, summary, _⟩ := hw
    refine (sources_at laws counts S.wf hcw stand kept usesH (header_ready laws A formed S own
      (selecting v hv hc) knownI uses usesH (fun b hb => ?_) hc hcw keeps summary.1)).1
    obtain ⟨x, y, hx, hy, same⟩ := binder b hb
    obtain ⟨tl, _, rl, ru, vl, vu, cok⟩ := S.counter b hb
    obtain ⟨_, k, hk, ht⟩ := cok.next input here
    have hy' : a'.place b.next = some y := by simpa using hy
    obtain ⟨o, ho⟩ := counter_held (counterLive b hb) hk ht (counter_plain wfE own hb cok) hy' same
    exact ⟨x, o, hx, ho⟩
  · have first : frameReads σ (pointFrame σ (nextBatchState input h) v a')
        ((nextBatchState input h).readsFor h.stated) = true :=
      reads_held laws counts wB hc stand usesB (batch_live uses usesB counter)
    have second : frameReads σ (pointFrame σ (nextBatchState input h) v a')
        ((nextBatchState input h).valueReads h.endpoints) = true := by
      refine names_held wB hc fun x hx r hr => ?_
      rcases binder_cases h x with hb | ⟨b, hb, e⟩
      · have hr' := (withBinder_names input (h.counted.map (·.next)) hb).symm.trans hr
        exact withBinder_live _ (ends x hx r hr')
      · subst e
        have hr' : (input.withBinder h (h.counted.map (·.next))).names.lookup b.name = some r := hr
        rw [root b hb, withBinder_name input hb] at hr'
        rw [← Option.some.inj hr']
        exact withBinder_live _ (counterLive b hb)
    unfold frameReads at first second ⊢
    rw [List.all_append, first, second]
    rfl
  · exact (sources_at laws counts wB (withBinder_covers wf hc h formal) stand kept usesB
      (batch_ready wf formal (selecting v hv hc) knownI uses usesB counter)).1

end Visits

end DescribeProof
end Kernel
