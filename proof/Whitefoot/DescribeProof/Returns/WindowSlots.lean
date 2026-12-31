module

public import Whitefoot.DescribeProof.HeldReferences.ArgumentsHeld
public import Whitefoot.DescribeProof.Returns.EntryWords
public import Whitefoot.DescribeProof.WaysKept.BodyTarget

/-! # Slots above a selection made by an entry copy

An actual listed write accounts for any changed word. Comparing the
argument it went through with the path that the clause reads gives
the storage's type. Only strict ancestors and the held endpoint need
to remain occupied.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open Kernel.WaysKept HeldReferences

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {D : Place → Prop} {a2 : ArrivalAt (R.setting src)} {v : SValuation}

private theorem actual_arguments (b : BodyReturn R src m prior) :
    R.BodyArguments src (SPt.of b.g.point) b.q b.a1 b.args b.store b.passed b.dests := by
  refine ⟨b.given.2.2.2.2.1, ?_⟩
  intro before info after st into state
  rw [b.at_.into] at into
  cases into
  obtain rfl := Option.some.inj (b.at_.state.symm.trans state)
  exact b.given.2.2.2.2.2

open StateProof StateProof.Extend in
/-- Entry checks spare the reference even if argument evaluation moved
another binding. This applies also to parameters with no written region. -/
theorem argument_source (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {name r : String} (listed : (name, r) ∈ b.info.refs) :
    ∃ u t ty, contentIn (evalAll (R.setting src) v b.state) (b.state.canon r) = some u ∧
      b.state.tyOf (b.state.canon r) = some t ∧ (R.setting src).referent t = some ty ∧
      HeldReferences.ArgumentSource b.st b.before b.a1 v (b.state.canon r) u := by
  obtain ⟨_, owed, _⟩ := continuation_arguments h covered free so passes b.row b.at_ b.given
  have named := (callFormed_of (ClauseReads.continuation_formed
    (acceptedCodeFormed R src h.accepts h.reads) b.at_.into b.at_.state)).formed
  obtain ⟨_, sent, _⟩ := b.given.2.2.2.2.2 v hv cov
  obtain ⟨e, _, _, there, type, isRef, ty, referent⟩ := sent_reference named sent listed
  have ex := execution_suffix _ b.made b.earlier so.execution (b.row.before.trans (List.suffix_cons m prior))
  obtain ⟨targets, selectors, _, _, based, _, _, _, _, _, ⟨_, fit⟩, _⟩ :=
    EntryRows.passed_store (h.runsAt free (newest_reached ex)) b.row.ready b.row.running b.at_.state owed
      b.row.row (.inl ⟨b.dests, b.resume, rfl⟩) b.given hv cov
      (CallReads.lookup_of_mem (CallReads.nodup_right named.keys) listed) there type referent
  exact ⟨e.held, e.ty, ty, there, type, referent,
    row_argument h covered formed free ex b.row.ready b.row.running b.row.row trivial b.at_.into b.at_.state
      b.at_.taken hv cov listed there isRef type referent fun _ none_ => empty_spares fit targets selectors based none_⟩

theorem walk_slots (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (restored : b.Restores D a2) (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {e : RootEntry (R.setting src).toRelSetting} (he : e ∈ b.params) (read : b.info.readsThrough e.name)
    (heads : HeadsKept b.a1.store a2.store e.held)
    (present : ∀ p ∈ heldPlaces e.held, (ownedAt a2.store p).isSome = true)
    {A : Place → (R.setting src).Ty → Prop} (aligned : Aligned (R.setting src) b.a1.store A)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) b.state b.info v b.a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp)
    {tg : RefTarget} {ty : (R.setting src).Ty}
    (settled : WalkPlaced b.state v b.a1.store A tg e.held)
    (target : targetAt (R.setting src) b.state v b.a1.store tg e.held ty = true)
    {p : Place} {a c : Owned} {el tp : (R.setting src).Ty} {path : SPath} {r : Path}
    (origin : WalkOrigin b.state v tg p el path)
    (here : ownedAt b.a1.store p = some a) (there : ownedAt a2.store p = some c)
    (along : LiesAlong e.held (p.below r))
    (walk : walkPath (R.setting src) (contentIndex (evalAll (R.setting src) v b.state)) a el path = some (r, tp)) :
    SlotsAbove (R.setting src) el a c r ∧
    ∀ (u : Path) (t : (R.setting src).Ty) (x y : Owned) (z : Int) (n : Nat),
      TypeLeads (R.setting src) (tagsIn a) el u t → a.at? u = some x → c.at? u = some y →
      ((R.setting src).element t).isSome = true → (R.setting src).slot t x z = some n →
      (u ++ (R.setting src).toRelSetting.slotPath t n) <+: r →
      ∀ word ∈ (R.setting src).layoutSupport t x (.slot z), x.at? word = y.at? word := by
  obtain ⟨placeTy, places⟩ := h.places
  have lands := h.lands free so.execution
  have runs := lands.earlier so.execution b.row.before
  have law : LawfulCells (R.cells src) := CountRows.cells_lawful runs.owned.1
  have direct := ClauseReads.direct_before lands covered so
  obtain ⟨_, _, _, valid, copy, refers, _⟩ :=
    read_places h (acceptedCodeFormed R src h.accepts h.reads) free so.execution direct
      b.row b.at_.into b.at_.state b.ends b.running e he read
  have ends : CalleeEnds R src prior b.s b.f.readAct b.earlier b.k b.rs b.atEnd := by
    rw [← b.row.own, Others.read_ready runs.toLandsAt b.row.ready]
    exact b.ends
  have words : ∀ (u : Path) (t : (R.setting src).Ty) (x y : Owned) (z : Int) (n : Nat),
      TypeLeads (R.setting src) (tagsIn a) el u t → a.at? u = some x → c.at? u = some y →
      ((R.setting src).element t).isSome = true → (R.setting src).slot t x z = some n →
      (u ++ (R.setting src).toRelSetting.slotPath t n) <+: r →
      (∀ word ∈ (R.setting src).layoutSupport t x (.slot z), x.at? word = y.at? word) ∧
      ((∀ word ∈ layoutPaths (R.setting src) t x (.slot z), x.at? word = y.at? word) ∨
        WindowStands (σ := R.setting src) (R.cells src) placeTy t x y) := by
    intro u t x y z n leads left right element slot pre
    by_cases same : ∀ word ∈ layoutPaths (R.setting src) t x (.slot z), x.at? word = y.at? word
    · exact ⟨fun word mem => same word (List.mem_append_right _ mem), .inl same⟩
    obtain ⟨word, no⟩ := Classical.not_forall.mp same
    obtain ⟨hw, diff⟩ := Classical.not_imp.mp no
    have ne : path ≠ [] := by
      intro eq
      rw [eq, walkPath] at walk
      have empty := (Prod.mk.inj (Option.some.inj walk)).1
      have size := pre.length_le
      rw [← empty] at size
      simp [RelSetting.slotPath] at size
    have anchor : AboveAnchor e.held (p.below r) := by
      cases val : e.held with
      | owned => rw [val, StateProof.HeaderBinder.targetAt_owned] at target; cases target
      | ref q ks =>
        rw [val] at along
        rcases along with hq | ⟨_, _, _, bad, _⟩
        · exact hq
        · cases bad
      | range base es ks =>
        rw [val] at target
        exact ⟨_, List.mem_cons_self, range_walk_base target origin ne here walk⟩
    have reached := settled_container settled origin ne anchor here leads element
    have old : ownedAt b.a1.store (p.below u) = some x := by rw [owned_below, here, Option.bind_some, left]
    have now : ownedAt a2.store (p.below u) = some y := by rw [owned_below, there, Option.bind_some, right]
    obtain ⟨arg, mem, hit⟩ := changed_word restored hv cov old now diff
    obtain ⟨_, _, _, _, _, over, at_⟩ :=
      argument_place h know free so.execution direct b.row ends (actual_arguments b)
        ⟨b.k, b.rs, b.ends, restored.kept⟩ b.at_.into b.at_.state hv cov places written mem
    refine argument_layout h places law heads aligned along here there reached left right element slot pre hw diff
      hit over at_ ?_
    intro name val us given targets q loc dest hq root holds V storage above among
    exact entry_word h free so.execution direct b.row b.ends copy refers valid given targets hq root holds storage
      above among (by decide) (by decide)
  refine ⟨slots_standing h.laws law places.windows (heads.above along here there) ?_
    (fun u t x y z n l a₀ b₀ elt sel pre => (words u t x y z n l a₀ b₀ elt sel pre).2),
    fun u t x y z n l a₀ b₀ elt sel pre => (words u t x y z n l a₀ b₀ elt sel pre).1⟩
  intro old
  have full := heads.holds (fun q hq _ => present q hq) (p.below r) along
    (by rw [owned_below, here, Option.bind_some]; exact old)
  rwa [owned_below, there, Option.bind_some] at full

end Kernel.DescribeProof.Returns
