module

public import Whitefoot.DescribeProof.HeldReferences.HeaderRoots
public import Whitefoot.DescribeProof.HeldReferences.NumberHeader
public import Whitefoot.DescribeProof.HeldReferences.NumberTracking

/-! # The selected target before and after a header summary -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ClauseReads

variable {σ : StateSetting} {S : State σ} {v : SValuation} {s : Store} {P : Place → σ.Ty → Prop}
  {x : String} {g : Held} {t ty : σ.Ty} {tg : RefTarget}

/-- The information attached to the one selected target. At a header we
change both the version and the target, keeping the actual held value. -/
def AtTarget (S : State σ) (v : SValuation) (s : Store) (P : Place → σ.Ty → Prop)
    (tg : RefTarget) (g : Held) (ty : σ.Ty) : Prop :=
  (Settled σ S v s P tg g ty ∧
    ∀ m es ks, g = .range ⟨m, none⟩ es ks → RunRoot σ S v tg m ∧ MapSafe σ s P m) ∨
  (∃ q ks, g = .ref q ks ∧ tg.entriesLength = true ∧ tg.capture ≠ .plain ∧
    targetAt σ S v s tg g ty = true ∧ NumberRoot S v tg q ∧
    ∀ z : EntriesWord, z.held = .ref q ks → Wordlike σ s P (z.map.below [Layout.lengths])) ∨
  LocalLength σ S v s P tg g ty

theorem AtTarget.hit (here : AtTarget S v s P tg g ty) : targetAt σ S v s tg g ty = true := by
  rcases here with ⟨old, _⟩ | ⟨_, _, _, _, _, hit, _⟩ | own
  · exact old.at_
  · exact hit
  · exact own.hit

theorem AtTarget.move {T : State σ} {w : SValuation} (here : AtTarget S v s P tg g ty)
    (alike : TargetAlike S T v w tg) : AtTarget T w s P tg g ty := by
  rcases here with ⟨old, runs⟩ | ⟨q, ks, eq, mark, other, hit, root, safe⟩ | own
  · refine .inl ⟨settled_move alike old, fun m es ks eq => ?_⟩
    obtain ⟨key, safe⟩ := runs m es ks eq
    exact ⟨key.move alike, safe⟩
  · exact .inr (.inl ⟨q, ks, eq, mark, other, (alike.at_ _ _ _).trans hit, root.move alike, safe⟩)
  · exact .inr (.inr (own.move alike))

theorem TracksEither.atTarget (old : TracksEither S v s P x)
    (content : contentIn (evalAll σ v S) x = some g) (typed : S.tyOf x = some t)
    (ref : σ.referent t = some ty) (known : S.placesKnown x = true) :
    ∃ tg, (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [tg] ∧
      AtTarget S v s P tg g ty := by
  rcases old with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
  · obtain ⟨tg, one, settled⟩ := ordinary _ _ _ content typed ref known
    exact ⟨tg, one, .inl ⟨settled, fun _ _ _ eq => runs _ _ _ _ _ (content.trans (congrArg some eq))
      typed ref known tg (by rw [one]; exact List.mem_cons_self)⟩⟩
  · obtain rfl := Option.some.inj (content.symm.trans value)
    obtain ⟨⟨tg, one, mark, other, hit⟩, info⟩ := number t ty typed ref known
    exact ⟨tg, one, .inr (.inl ⟨q, ks, rfl, mark, other, hit, info tg (by rw [one]; exact List.mem_cons_self)⟩)⟩
  · obtain ⟨tg, one, was⟩ := here _ _ _ content typed ref known
    exact ⟨tg, one, .inr (.inr was)⟩

theorem tracks_of_target (all : ∀ g t ty, contentIn (evalAll σ v S) x = some g → S.tyOf x = some t →
    σ.referent t = some ty → S.placesKnown x = true →
    ∃ tg, (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [tg] ∧
      AtTarget S v s P tg g ty) : TracksEither S v s P x := by
  by_cases live : ∃ g t ty, contentIn (evalAll σ v S) x = some g ∧ S.tyOf x = some t ∧
      σ.referent t = some ty ∧ S.placesKnown x = true
  · obtain ⟨g, t, ty, val, ht, hr, hk⟩ := live
    obtain ⟨tg, one, old⟩ := all g t ty val ht hr hk
    rcases old with ⟨settled, runs⟩ | ⟨q, ks, rfl, mark, other, hit, root, safe⟩ | own
    · refine .inl ⟨fun h u el hc hu he _ => ?_, fun m es ks u el hc hu he _ y mem => ?_⟩
      · obtain rfl := Option.some.inj (hc.symm.trans val)
        obtain rfl := Option.some.inj (hu.symm.trans ht)
        obtain rfl := Option.some.inj (he.symm.trans hr)
        exact ⟨tg, one, settled⟩
      · rw [one, List.mem_singleton] at mem
        subst y
        exact runs m es ks (Option.some.inj (val.symm.trans hc))
    rotate_left
    · refine .inr (.inr fun h u el hc hu he _ => ?_)
      obtain rfl := Option.some.inj (hc.symm.trans val)
      obtain rfl := Option.some.inj (hu.symm.trans ht)
      obtain rfl := Option.some.inj (he.symm.trans hr)
      exact ⟨tg, one, own⟩
    refine .inr (.inl ⟨q, ks, val, fun u el hu he _ => ?_⟩)
    obtain rfl := Option.some.inj (hu.symm.trans ht)
    obtain rfl := Option.some.inj (he.symm.trans hr)
    refine ⟨⟨tg, one, mark, other, hit⟩, fun y mem => ?_⟩
    rw [one, List.mem_singleton] at mem
    subst y
    exact ⟨root, safe⟩
  exact Inactive.either fun g t ty val ht hr hk => live ⟨g, t, ty, val, ht, hr, hk⟩

namespace WithNumbers

variable {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}

theorem tracked_unchanged (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (keeps : KeepsInputs E v w) (took : w.took = v.took) (place : w.place = v.place)
    (al : AliveNumbers I v a P) {r x : String} {p : Place}
    (mem : (r, x) ∈ (headerSummaries E h).roots) (hs : h.summaries.any (·.1 == r) = false)
    (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true) :
    TracksEither (headerSummaries E h) w a.store P x := by
  apply tracks_of_target
  intro g t ty content typed ref known
  obtain ⟨has, old, roots⟩ := unchanged_version laws A formed retained mem hs typed ref known
  have made := headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  have sub := made.rooted.adds.nodes
  rw [content_shared A.wE A.wI wf A.sub sub keeps has] at content
  rw [tyOf_cases A.wE wf sub (.inl has), ← tyOf_cases A.wE A.wI A.sub (.inl has)] at typed
  rw [known_in A.wE wf sub has, ← known_in A.wE A.wI A.sub has] at known
  obtain ⟨tg, one, settled⟩ := al.held r x p old at_ valid |>.atTarget content typed ref known
  have among : tg ∈ E.targetsOf E.nodes.length x := by
    rw [← targets_in A.wE A.wI A.sub has]
    exact (List.mem_filter.1 (show tg ∈ (I.targetsOf I.nodes.length x).filter
      (RefTarget.selected v (evalAll σ v I)) by rw [one]; exact List.mem_cons_self)).1
  have same : ∀ k b, I.rootVer tg.root = some k → I.tyOf k = some b →
      ∃ z, (headerSummaries E h).rootVer tg.root = some z ∧ (headerSummaries E h).tyOf z = some b := by
    intro k b hk hb
    obtain ⟨e, he⟩ := roots tg among k hk
    obtain ⟨u, hu⟩ := HeaderInvariants.root_typed (wellFormed_iff.1 A.wE) he
    obtain ⟨i, hi, hit⟩ := A.typed _ _ _ he hu
    obtain rfl := Option.some.inj (hk.symm.trans hi)
    obtain rfl := Option.some.inj (hb.symm.trans hit)
    exact HeaderBinder.summaries_typed laws A.wE formed he hu
  obtain ⟨selected, alike⟩ := target_move A.wE A.wI wf A.sub sub
    (JoinCovered.formal_same A.wE A.wI A.known) (JoinCovered.formal_same A.wE wf made.rooted.known)
    keeps took (fun _ => by rw [place]) has same one settled.hit
  exact ⟨tg, selected, settled.move alike⟩

theorem summary_pair (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (described : h.describesInput I = true) {a : ArrivalAt σ} {v w : SValuation}
    (from_ : SummaryFrom σ E I h v w a) (cover : CoversUnder σ I a v)
    {P : Place → σ.Ty → Prop} (al : AliveNumbers I v a P)
    {r x : String} {ls : List HeaderLoc} (hr : (r, ls) ∈ h.summaries)
    (mem : (r, x) ∈ (headerSummaries E h).roots)
    {p : Place} (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    {g : Held} (held : a.store.get? p = some g)
    {t ty : σ.Ty} (typed : (headerSummaries E h).tyOf x = some t) (ref : σ.referent t = some ty) :
    ∃ l ∈ ls, ∃ tg, incomingTargets I v r = [tg] ∧ l.describes tg = true ∧ AtTarget I v a.store P tg g ty ∧
      (l.plain = false → tg.entriesLength = true → tg.path = [] →
        (I.projectionOf tg.root).isSome = true → l.entriesLength = true ∧ l.path = []) ∧
      ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x).filter
        (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [h.target (headerBases E h) r l] ∧
      targetAt σ (headerSummaries E h) w a.store (h.target (headerBases E h) r l) g ty = true ∧
      CountedPath σ (headerSummaries E h) w (h.target (headerBases E h) r l).path := by
  have ok := HeaderSummary.headerFormed_of formed
  have wf := (headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)).wf.wellFormed
  obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape ok).done r ls hr
  have existsVer : (headerSummaries E h).rootVer r ≠ none := lookup_ne_none (x := r) (b := x) _ mem
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 existsVer
  have same : z = x := (D.root (r, z) (mem_of_lookup _ hz) rfl).trans (D.root (r, x) mem rfl).symm
  subst z
  obtain ⟨e, u, he, hu, ht⟩ := summary_root laws A.wE formed hz
  obtain rfl := Option.some.inj (typed.symm.trans ht)
  obtain ⟨y, hy, yt⟩ := A.typed _ _ _ he hu
  have old : (r, y) ∈ I.roots := mem_of_lookup _ hy
  have ordinary := (JoinCovered.formal_same A.wE A.wI A.known r).trans (ok.typed r ls hr).2
  have content := (ordinary_held cover old ordinary at_).1.symm.trans held
  unfold HeaderInfo.describesInput at described
  have input := List.all_eq_true.1 described (r, ls) hr
  dsimp only at input
  simp only [hy, Option.any_some, Bool.and_eq_true] at input
  obtain ⟨tg, one, settled⟩ := al.held r y p old at_ valid |>.atTarget content yt ref input.1.1.1
  have member : tg ∈ I.targetsOf I.nodes.length y :=
    (List.mem_filter.1 (show tg ∈ (I.targetsOf I.nodes.length y).filter (RefTarget.selected v (evalAll σ v I))
      by rw [one]; exact List.mem_cons_self)).1
  obtain ⟨l, hl, both⟩ := List.any_eq_true.1 (List.all_eq_true.1 input.1.2 tg member)
  have fits : l.describes tg = true := (Bool.and_eq_true_iff.1 both).1
  have number : l.numbered = tg.numbered := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 both).2).2
  have root : l.root = tg.root := by
    unfold HeaderLoc.describes at fits
    exact beq_iff_eq.1 ((Bool.and_eq_true _ _).mp fits).1
  have summed : h.summaries.any (·.1 == r) = true := List.any_eq_true.2 ⟨(r, ls), hr, by simp⟩
  obtain ⟨target, selected, good⟩ := summary_selected wf formed from_.1 hz summed typed ref at_ held valid
  have shared : (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x =
      (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName r) := by
    have name : x = HeaderSummary.versionName h r := D.root (r, x) mem rfl
    rw [name]
    exact ReadKey.targetsOf_node wf (node?_mem D.version).1
  have targets : (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x =
      ls.map (h.target (headerBases E h) r) :=
    shared.trans (ReadKey.targetsOf_node wf (node?_mem D.value).1)
  have counts := summary_counts from_.1 hr at_ valid (shared ▸ selected)
  have hit : target ∈ ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x).filter
      (RefTarget.selected w (evalAll σ w (headerSummaries E h))) := by rw [selected]; exact List.mem_cons_self
  rw [targets] at hit
  obtain ⟨listed, chosen⟩ := List.mem_filter.1 hit
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 listed
  have root' := choice_root formed wf hr hl' from_ at_ valid (HeaderArrived.incoming_one hy one) chosen
  have equal := SavedPaths.one_location ok hr hl' hl (root'.1.trans root.symm) (root'.2.trans number.symm)
  subst l'
  exact ⟨l, hl, tg, HeaderArrived.incoming_one hy one, fits, settled, fun plain =>
    projected_exact formed described hr hl plain hy (HeaderArrived.incoming_one hy one) root.symm number.symm,
    selected, good, counts⟩

end WithNumbers
end Kernel.DescribeProof.HeldReferences
