module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.PremiseForms
public import Whitefoot.OpenOrders

/-!
# The forms of part L12's premises are sound

Each form of `PremiseForms.lean` that is true at a machine gives its
proposition there, for any code and any views:

- `coveredIn_of_coveredInB`: `CoveredIn`, through `accessCovered_of_accessCoveredB`;
- `SitesOf.positionsApart`: `PositionReadsApart`, of any views, with no form:
  the forms' places have no position words;
- `siteChecks_site` and `siteChecks_waits`: the two clauses of
  `SitesFaithfulIn` at one machine; a view accumulates no cell its uses do
  not name (`SiteView.acc_none`);
- `readHandles_sound`, `handleSource_of_handleSourceB`
  and `rowSources_of_rowSourcesB`: `LocalTo`, the handles' sources and
  `RowSources`; `rowsStayLocalAt_row`, `rowsStayLocalAt_host`,
  `rowsStayLocalAt_word` and `rowsStayLocalAt_test`: the four clauses of
  `RowsStayLocalIn` at one machine;
- `handlesCounted_of_handlesCountedAt`: `HandlesCountedIn`;
- `frozenHoldsNoShared_of_frozenHoldsNoSharedAt`: `FrozenHoldsNoShared`;
  `membersEndNoOutsideShared_of_at`: `MembersEndNoOutsideShared`, from its
  form at every step;
- `storedHandlesLive_of_storedHandlesLiveB`: `StoredHandlesLive`;
  `memberResources_of_pendingOwnedB`: `MemberResources` of a strand;
  `cleanupOwned_of_cleanupOwnedAt`: `CleanupOwned`;
- `cellsHoldAt_op` and `cells_nil_of_noCellsAt`: an operation's cell holds a
  value, and no site lists a cell;
- `execRow_of_checkCopyNames` and `copyNamesApart_of_copyNamesAt`:
  `CopyNamesApart`; `soloRow_of_soloLocations`: `SoloRow`;
  `not_stuck_of_stuckB`;
- `membersReturned_of_test`, `finals_of_doneOrInnerStepB`,
  `memberResources_of_resourcesB` and `ordersCover_of_ordersWithin`;
- `rootChoosesAt_site`, `rootChoosesAt_member` and `rootChoosesAt_key`: the
  root strand alone reads the choice, at the one key.

Nothing here formalizes a sentence of the specification: it is proof
machinery for part L14's first case of automatic overlap.
-/

@[expose] public section


namespace Kernel

variable {C P Q : Type} [Code C P]

/-! ## Lists and strands -/

theorem mem_zipIdx_of_getElem? {α : Type} :
    ∀ (l : List α) (n i : Nat) (x : α), l[i]? = some x → (x, n + i) ∈ l.zipIdx n
  | [], _, _, _, h => by simp at h
  | a :: l, n, 0, x, h => by
    have hx : a = x := by simpa using h
    subst hx
    show (a, n + 0) ∈ (a, n) :: l.zipIdx (n + 1)
    simp
  | a :: l, n, i + 1, x, h => by
    have hl : l[i]? = some x := by simpa using h
    have hm := mem_zipIdx_of_getElem? l (n + 1) i x hl
    show (x, n + (i + 1)) ∈ (a, n) :: l.zipIdx (n + 1)
    rw [show n + (i + 1) = n + 1 + i by omega]
    exact List.mem_cons_of_mem _ hm

/-- The entry at index `i` of a list is in its list of entries with their
indices. -/
theorem mem_zipIdx_zero {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    (x, i) ∈ l.zipIdx := by
  have hm := mem_zipIdx_of_getElem? l 0 i x h
  rwa [Nat.zero_add] at hm

theorem prefix_trans {a b d : StrandId} (h₁ : a <+: b) (h₂ : b <+: d) : a <+: d := by
  obtain ⟨t₁, e₁⟩ := h₁
  obtain ⟨t₂, e₂⟩ := h₂
  exact ⟨t₁ ++ t₂, by rw [← List.append_assoc, e₁, e₂]⟩

/-- A strand a machine finds by its id has that id. -/
theorem id_of_strand? {m : Machine P} {s : StrandId} {st : Strand P} (h : m.strand? s = some st) :
    st.id = s := by
  have hf : m.strands.find? (·.id == s) = some st := h
  simpa using List.find?_some hf

theorem foldl_of_fixed {α β : Type} {f : β → α → β} {b : β} :
    ∀ {l : List α}, (∀ a ∈ l, f b a = b) → l.foldl f b = b
  | [], _ => rfl
  | a :: l, h => by
    rw [List.foldl_cons, h a List.mem_cons_self]
    exact foldl_of_fixed fun x hx => h x (List.mem_cons_of_mem a hx)

/-! ## The effect cover -/

theorem accessCovered_of_accessCoveredB {S : SitesOf Q} {m : Machine P} {y : StrandId} {k : MemberKey}
    {a : Access} (h : accessCoveredB S m y k a = true) : AccessCovered S.view S.denotes m y k a := by
  unfold accessCoveredB at h
  unfold AccessCovered
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with hown | ⟨hall, cover⟩
  · exact Or.inl hown
  · refine Or.inr ⟨fun y' k' hmem ho hs hy' => ?_, ?_⟩
    · have hx := hall (y', k') hmem
      have hy'' : ownRootB y' a.place.root = true := hy'
      simp [ho, hs, hy''] at hx
    by_cases imm : a.place.root.immutableB = true
    · rw [ite_eq_left imm] at cover ⊢
      simpa using cover
    rw [ite_eq_right imm] at cover ⊢
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at cover
    obtain ⟨u, hu, ⟨hnown, hw⟩, hcov⟩ := cover
    refine ⟨u, hu, ?_, ?_, ?_⟩
    · simpa using hnown
    · intro hwr
      rcases hw with hw | hw
      · simp [hwr] at hw
      · exact hw
    · unfold pathCoversB at hcov
      cases hq : u.place with
      | none => exact Or.inl rfl
      | some q =>
        simp only [hq] at hcov
        cases hx : S.place k.origin k.site k.index q with
        | none => simp [hx] at hcov
        | some x =>
          simp only [hx, Option.any_some] at hcov
          exact Or.inr (Or.inl ⟨q, x, rfl, hx, by simpa using hcov⟩)

theorem coveredIn_of_coveredInB {S : SitesOf Q} {m : Machine P} (h : coveredInB S m = true) :
    CoveredIn S.view S.denotes m := by
  intro i e a y k he hk hrel hmem htaken hpre
  unfold coveredInB at h
  have hm : memberCoveredB S m y k = true := by
    simpa [htaken] using List.all_eq_true.mp h (y, k) hmem
  unfold memberCoveredB at hm
  have hz : (e, i) ∈ m.trace.toList.zipIdx :=
    mem_zipIdx_zero (by rw [Array.getElem?_toList]; exact he)
  have hx := List.all_eq_true.mp hm (e, i) hz
  have hp : y.isPrefixOf e.origin = true := List.isPrefixOf_iff_prefix.mpr hpre
  simp only [hk, hp, hrel, Bool.not_true, Bool.false_or, Bool.or_false] at hx
  exact accessCovered_of_accessCoveredB hx

/-- The forms' places have no position words, so what the views write
touches none. -/
theorem SitesOf.positionsApart (S : SitesOf Q) (J : Judges Q) : PositionReadsApart J S.view S.denotes :=
  ⟨fun _ _ _ _ _ _ _ _ _ word => word.elim, fun _ _ _ _ _ _ word => word.elim⟩

/-! ## The sites -/

theorem cellAcc_none {J : Judges Q} {serves : Serves} {uses : List Use} {cell : Nat}
    (h : ∀ u ∈ uses, u.cell? ≠ some cell) : J.cellAcc serves uses cell = none := by
  unfold Judges.cellAcc
  dsimp only
  rw [foldl_of_fixed (b := (some [] : Option (List AccBy))) ?hfix]
  case hfix =>
    intro u hu
    simp [h u hu]
  all_goals rfl

theorem uses_cell_ne {ms : List (Member Q)} {i : Nat}
    (h : i ∉ ms.flatMap fun x => x.accesses.filterMap (·.use.cell?)) :
    ∀ u ∈ ms.flatMap (fun x => x.accesses.map (·.use)), u.cell? ≠ some i := by
  intro u hu hc
  obtain ⟨x, hx, hux⟩ := List.mem_flatMap.mp hu
  obtain ⟨fa, hfa, rfl⟩ := List.mem_map.mp hux
  exact h (List.mem_flatMap.mpr ⟨x, hx, List.mem_filterMap.mpr ⟨fa, hfa, hc⟩⟩)

/-- A view accumulates no cell that no use of its members names. -/
theorem SiteView.acc_none {J : Judges Q} {sv : SiteView Q} {i : Nat} (h : i ∉ sv.cellsNamed) :
    sv.acc J i = none := by
  cases sv with
  | run ms => exact cellAcc_none (uses_cell_ne h)
  | loop it => exact cellAcc_none (uses_cell_ne h)
  | certified l => exact cellAcc_none (uses_cell_ne h)

/-- What `siteChecks` says of the site of a strand that runs a row ending
with it: the first clause of `SitesFaithfulIn` at the machine, with the
choice the form's `fits` reads. -/
theorem siteChecks_site {fits : StrandId → Nat → SiteView Q → Nat → Bool} {J : Judges Q} {S : SitesOf Q}
    {c : C} {m : Machine P} (h : siteChecks fits J S c m = true) {st : Strand P} (hst : st ∈ m.strands)
    {f : Frame P} {callers : List (Frame P)} (hmode : st.mode = .run) (hp : st.pending = [])
    (hf : st.frames = f :: callers) {s' : Store} {accs : List RowEvent}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' accs (.overlap members cells next)) :
    fits f.origin (m.counts f.origin).sites (S.view f.origin (m.counts f.origin).sites) members.length = true ∧
    (∀ i, ((S.view f.origin (m.counts f.origin).sites).acc J i).isSome = decide (i < cells.length)) ∧
    ∀ (i : Nat) (cl : Cell), cells[i]? = some cl →
      (match (S.view f.origin (m.counts f.origin).sites).acc J i, cl.family with
       | some (.op _), .op _ _ => True
       | some (.mark _), .mark _ => True
       | _, _ => False) ∧
      ∀ (k : Nat) (u : FootAccess Q), u ∈ ((S.view f.origin (m.counts f.origin).sites).member k).accesses →
        u.use.cell? = some i →
        ∃ q, u.place = some q ∧ cl.NamedBy (S.denotes f.origin (m.counts f.origin).sites) k q := by
  have hx := List.all_eq_true.mp h st hst
  simp only [hmode, hp, hf, hrow, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨hfit, hsome⟩, hnamed⟩, hcells⟩, _⟩ := hx
  refine ⟨hfit, fun i => ?_, fun i cl hcl => ?_⟩
  · by_cases hi : i < cells.length
    · rw [decide_eq_true hi]
      exact List.all_eq_true.mp hsome i (List.mem_range.mpr hi)
    · rw [decide_eq_false hi]
      by_cases hn : i ∈ (S.view f.origin (m.counts f.origin).sites).cellsNamed
      · have hy := List.all_eq_true.mp hnamed i hn
        simp only [decide_eq_false hi, Bool.false_or] at hy
        cases hacc : (S.view f.origin (m.counts f.origin).sites).acc J i with
        | none => rfl
        | some _ =>
          rw [hacc] at hy
          simp at hy
      · simp only [SiteView.acc_none hn, Option.isSome_none]
  · have hi : i < cells.length := (List.getElem?_eq_some_iff.mp hcl).1
    have hc := List.all_eq_true.mp hcells i (List.mem_range.mpr hi)
    simp only [hcl, Bool.and_eq_true] at hc
    obtain ⟨hfam, hplaced⟩ := hc
    refine ⟨?_, fun k u hu hui => ?_⟩
    · revert hfam
      generalize (S.view f.origin (m.counts f.origin).sites).acc J i = w
      generalize cl.family = fam
      intro hfam
      rcases w with _ | w
      · cases fam <;> exact absurd hfam Bool.false_ne_true
      · cases w <;> cases fam <;> first | exact True.intro | exact absurd hfam Bool.false_ne_true
    · cases hsv : S.view f.origin (m.counts f.origin).sites with
      | run ms =>
        simp only [hsv] at hplaced hu
        by_cases hk : k < ms.length
        · have hk' := List.all_eq_true.mp hplaced k (List.mem_range.mpr hk)
          unfold memberCellPlaced at hk'
          have hu' : u ∈ (ms.getD k { accesses := [] }).accesses := hu
          have hy := List.all_eq_true.mp hk' u hu'
          rw [hui] at hy
          have hne : (some i != some i) = false := by simp
          rw [hne, Bool.false_or] at hy
          cases hq : u.place with
          | none => simp [hq] at hy
          | some q =>
            refine ⟨q, rfl, fun x hden => ?_, fun _ _ _ word => word.elim⟩
            have hden' : S.place f.origin (m.counts f.origin).sites k q = some x := hden
            simp only [hq, hden'] at hy
            exact CellPlaces.isPart_part hy
        · have hnone : ms[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
          have hu' : u ∈ (ms.getD k { accesses := [] }).accesses := hu
          rw [List.getD_eq_getElem?_getD, hnone] at hu'
          simp at hu'
      | loop it => simp [hsv] at hplaced
      | certified l => simp [hsv] at hplaced

/-- What `siteChecks` says of a waiting step: every member its strand
executes for has a view that contains a waiting step. -/
theorem siteChecks_waits {fits : StrandId → Nat → SiteView Q → Nat → Bool} {J : Judges Q} {S : SitesOf Q}
    {c : C} {m : Machine P} (h : siteChecks fits J S c m = true) {st : Strand P} (hst : st ∈ m.strands)
    {f : Frame P} {callers : List (Frame P)} (hmode : st.mode = .run) (hp : st.pending = [])
    (hf : st.frames = f :: callers) {s' : Store} {accs : List RowEvent} {ctl : Control P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' accs ctl)
    (hw : ctl.waits = true) {y : StrandId} {k : MemberKey} (hmem : (y, k) ∈ m.members)
    (hpre : y <+: f.origin) : ((S.view k.origin k.site).member k.index).mayWait = true := by
  have hx := List.all_eq_true.mp h st hst
  simp only [hmode, hp, hf, hrow, hw, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hx
  have hy := List.all_eq_true.mp hx.2 (y, k) hmem
  have hp' : y.isPrefixOf f.origin = true := List.isPrefixOf_iff_prefix.mpr hpre
  simpa [hp'] using hy

/-- What `firstFrameChecks` says of a self-tail transfer at a member's first
frame: the member's view has a row that leaves it. -/
theorem firstFrameChecks_tail {S : SitesOf Q} {c : C} {m : Machine P} (h : firstFrameChecks S c m = true)
    {st : Strand P} (hst : st ∈ m.strands) {f : Frame P} {callers : List (Frame P)}
    (hmode : st.mode = .run) (hp : st.pending = []) (hf : st.frames = f :: callers)
    {s' : Store} {accs : List RowEvent} {ctl : Control P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' accs ctl)
    (htail : ctl.isTail = true) {y : StrandId} {k : MemberKey} (hmem : (y, k) ∈ m.members)
    (hact : f.act = (y, 0)) :
    ((S.view k.origin k.site).member k.index).leaves = true := by
  have hx := List.all_eq_true.mp h st hst
  have hany : (m.members.any fun (y', _) => f.act == (y', 0)) = true :=
    List.any_eq_true.mpr ⟨(y, k), hmem, by simp [hact]⟩
  simp only [hmode, hp, hf, hany, hrow, htail, Bool.not_true, Bool.false_or] at hx
  have hk := List.all_eq_true.mp hx (y, k) hmem
  simpa [hact] using hk

/-! ## The places a step names -/

theorem handleSource_of_handleSourceB {kept : ObjId → Prop} {m : Machine P} {st : Strand P} {f : Frame P} {prior : List Access}
    {seen : List ObjId} {p : Place} (hseen : ∀ o ∈ seen, SelectsHandle kept m.store st f (ReadIn prior) o)
    (h : handleSourceB m seen p = true) : HandleSource kept m st f prior p := by
  unfold handleSourceB at h
  unfold HandleSource
  cases hr : p.root with
  | frozen o =>
    simp only [hr, Bool.and_eq_true, List.contains_iff_mem] at h
    exact And.intro (.inl (hseen o h.1)) h.2
  | word o =>
    simp only [hr, Bool.and_eq_true, List.contains_iff_mem] at h
    exact And.intro (hseen o h.1) h.2
  | binding _ _ => trivial
  | state _ => trivial
  | constant _ => trivial

/-- The handles a read gives are selected through the frame, the read made
the source. -/
theorem readFound_selects {kept : ObjId → Prop} {m : Machine P} {st : Strand P} {f : Frame P} {a : Access} {prior : List Access}
    {seen : List ObjId} (hloc : LocalTo [m.store] f.act st.reach.redirect a.place)
    (hseen : ∀ o ∈ seen, SelectsHandle kept m.store st f (ReadIn prior) o)
    (hsb : handleSourceB m seen a.place = true) :
    ∀ o ∈ readFound m st.reach.holding a, SelectsHandle kept m.store st f (ReadIn (prior ++ [a])) o := by
  intro o ho
  unfold readFound at ho
  by_cases hcond : (readSourceB st.reach.holding a.place.root && a == { kind := .read, place := a.place }) = true
  · rw [ite_eq_left hcond] at ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨hsrc, ha⟩ := hcond
    have hread : ReadIn (prior ++ [a]) a.place := by
      unfold ReadIn
      rw [← ha]
      exact List.mem_append_right _ List.mem_cons_self
    cases hget : m.store.get? a.place with
    | none => simp [hget] at ho
    | some v =>
      have hov : o ∈ v.handleList := by simpa [hget] using ho
      cases hr : a.place.root with
      | binding b n => exact .selected hread hloc hget hov (Or.inl ⟨b, n, hr⟩)
      | state t =>
        simp only [hr, readSourceB] at hsrc
        exact .selected hread hloc hget hov (Or.inr ⟨t, hr, List.contains_iff_mem.mp hsrc⟩)
      | frozen t =>
        unfold handleSourceB at hsb
        simp only [hr, Bool.and_eq_true, List.contains_iff_mem] at hsb
        exact .frozen (SelectsHandle.mono (fun _ => id) (fun _ hq => List.mem_append_left _ hq) (hseen t hsb.1))
          hread hr hget hov
      | constant _ => simp [hr, readSourceB] at hsrc
      | word _ => simp [hr, readSourceB] at hsrc
  · rw [ite_eq_right hcond] at ho
    simp at ho

theorem readHandles_sound {kept : ObjId → Prop} {m : Machine P} {st : Strand P} {f : Frame P} :
    ∀ (accs prior : List Access) (seen out : List ObjId),
      (∀ a ∈ accs, LocalTo [m.store] f.act st.reach.redirect a.place) →
      readHandles? m st.reach.holding accs seen = some out →
      (∀ o ∈ seen, SelectsHandle kept m.store st f (ReadIn prior) o) →
      (∀ pre a rest, accs = pre ++ a :: rest → HandleSource kept m st f (prior ++ pre) a.place) ∧
        ∀ o ∈ out, SelectsHandle kept m.store st f (ReadIn (prior ++ accs)) o
  | [], prior, seen, out, _, h, hseen => by
    have e : out = seen := by simpa [readHandles?] using h.symm
    subst e
    refine ⟨fun pre a rest e => ?_, fun o ho => ?_⟩
    · cases pre <;> simp at e
    · rw [List.append_nil]
      exact hseen o ho
  | a :: rest, prior, seen, out, hloc, h, hseen => by
    simp only [readHandles?] at h
    split at h
    · rename_i hsb
      have hfound := readFound_selects (prior := prior) (hloc a List.mem_cons_self) hseen hsb
      obtain ⟨hrest, hout⟩ := readHandles_sound rest (prior ++ [a]) _ out
        (fun x hx => hloc x (List.mem_cons_of_mem a hx)) h (fun o ho => by
          rcases List.mem_append.mp ho with ho | ho
          · exact hfound o ho
          · exact SelectsHandle.mono (fun _ => id) (fun _ hq => List.mem_append_left _ hq) (hseen o ho))
      refine ⟨fun pre b rest' e => ?_, fun o ho => ?_⟩
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rw [List.append_nil]
          exact handleSource_of_handleSourceB hseen hsb
        | cons x pre' =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, e'⟩ := e
          have hs := hrest pre' b rest' e'
          rwa [List.append_assoc, List.singleton_append] at hs
      · have hs := hout o ho
        rwa [List.append_assoc, List.singleton_append] at hs
    · cases h

theorem receivesValue_env {env env' : Env} {m : Machine P} {o : StrandId} {ctl : Control P}
    (h : ctl.readsInputs = false) : ctl.receivesValue env m o = ctl.receivesValue env' m o := by
  cases ctl with
  | input _ _ => simp [Control.readsInputs] at h
  | host _ _ _ _ _ _ => simp [Control.readsInputs] at h
  | create kind _ _ _ _ => cases kind <;> rfl
  | _ => rfl

theorem places_of_accesses {evs : List RowEvent} {a : Access} (h : a ∈ RowEvent.accesses evs) :
    a.place ∈ RowEvent.places evs := by
  unfold RowEvent.accesses at h
  obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp h
  unfold RowEvent.places
  apply List.mem_flatMap.mpr
  refine ⟨e, he, ?_⟩
  cases e with
  | access a' v =>
    simp only [Option.some.injEq] at hea
    subst hea
    simp
  | refBind _ _ _ => simp at hea

/-- A row that passes the check reads the handle of every object it uses, so
its sources do not depend on what is kept by a route. -/
theorem rowHandles_of_rowSourcesB (kept : ObjId → Prop) {env' : Env} {m : Machine P} {st : Strand P} {f : Frame P}
    {evs : List RowEvent} {ctl : Control P} (h : rowSourcesB env' m st f evs ctl = true) :
    RowHandles kept m st f evs ctl := by
  unfold rowSourcesB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨_, hhandles⟩, hlocal⟩ := h
  have hloc : ∀ p ∈ RowEvent.places evs, LocalTo [m.store] f.act st.reach.redirect p :=
    fun p hp => localTo_of_localB (List.all_eq_true.mp hlocal p (List.mem_append_left _ (List.mem_append_left _ hp)))
  unfold RowHandles
  cases hr : readHandles? m st.reach.holding (RowEvent.accesses evs) [] with
  | none => simp [hr] at hhandles
  | some seen =>
    simp only [hr, Option.any, Bool.and_eq_true, List.all_eq_true] at hhandles
    obtain ⟨hwords, hsel⟩ := hhandles
    obtain ⟨hsrc, hout⟩ := readHandles_sound (kept := kept) (m := m) (st := st) (f := f)
      (RowEvent.accesses evs) [] [] seen
      (fun a ha => hloc a.place (places_of_accesses ha)) hr (fun o ho => by cases ho)
    simp only [List.nil_append] at hsrc hout
    refine ⟨And.intro (fun pre a rest e => hsrc pre a rest e)
      (fun p hp => handleSource_of_handleSourceB hout (hwords p hp)), ?_⟩
    cases ctl with
    | share o _ _ =>
      simp only [List.contains_iff_mem] at hsel
      exact hout o hsel
    | atomicBegin o _ _ =>
      simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hsel
      exact fun i mem => And.intro (hout i (hsel i mem).1) (hsel i mem).2
    | _ => trivial

theorem rowSources_of_rowSourcesB {env env' : Env} {m : Machine P} {st : Strand P} {f : Frame P}
    {evs : List RowEvent} {ctl : Control P} (h : rowSourcesB env' m st f evs ctl = true)
    (hin : ctl.readsInputs = false) : RowSources env m st f evs ctl := by
  obtain ⟨sources, selected⟩ := rowHandles_of_rowSourcesB (FrozenBorrow.Order.Keeps m st.id) h
  unfold rowSourcesB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hrecv, hvalid⟩, _⟩, hlocal⟩ := h
  refine ⟨?_, hvalid, sources, selected, fun p hp => localTo_of_localB (List.all_eq_true.mp hlocal p hp)⟩
  rw [receivesValue_env (env' := env') hin]
  exact hrecv

theorem Strand.reach_redirect (st : Strand P) : st.reach.redirect = st.redirect := by
  unfold Strand.reach
  split <;> rfl

theorem Strand.reach_holding_held (st : Strand P) (h : Atomic) (o : ObjId) :
    ({ st with holding := h.held o } : Strand P).reach.holding = h.held o := by
  simp [Strand.reach, Atomic.held]

/-- What `rowsStayLocalAt` says of a strand that runs a row and takes its
step under the form's environment: the row's sources (`rowSourcesB`). -/
theorem rowsStayLocalAt_row {c : C} {e : Env} {m : Machine P} (h : rowsStayLocalAt c e m = true)
    {st : Strand P} (hst : st ∈ m.strands) {f : Frame P} {callers : List (Frame P)}
    (hmode : st.mode = .run) (hp : st.pending = []) (hf : st.frames = f :: callers)
    {s' : Store} {evs : List RowEvent} {ctl : Control P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl)
    (hstep : (stepBy c e m st.id).isSome = true) : rowSourcesB e m st f evs ctl = true := by
  have hx := List.all_eq_true.mp h st hst
  simp only [hmode, hp, hf, rowLocalB, hrow] at hx
  cases hs : stepBy c e m st.id with
  | none =>
    simp [hs] at hstep
  | some _ =>
    rw [hs] at hx
    simpa using hx

/-- What `rowsStayLocalAt` says of a strand at a waiting host call whose
outcome the host produces under the form's environment: the values the host
supplies, and those it writes through the call's arguments, select no place
(`Inputs.hostValues`). -/
theorem rowsStayLocalAt_host {c : C} {e : Env} {m m' : Machine P} (h : rowsStayLocalAt c e m = true)
    {st : Strand P} (hst : st ∈ m.strands) {k : Nat} {dest : Place} {writes : List Place} {next : P}
    (hmode : st.mode = .host k dest writes next none) (hstep : stepAt c e m (.host st.id) = some m') :
    e.inputs.hostValues st.origin k writes = true := by
  have hx := List.all_eq_true.mp h st hst
  simp only [hmode, rowLocalB, hstep, Option.isNone_some, Bool.false_or] at hx
  exact hx

/-- What `rowsStayLocalAt` says of a guard's next word read that its strand
takes under the form's environment. -/
theorem rowsStayLocalAt_word {c : C} {e : Env} {m : Machine P} (h : rowsStayLocalAt c e m = true)
    {st : Strand P} (hst : st ∈ m.strands) {f : Frame P} {callers : List (Frame P)} {o : ObjId}
    {hd : Atomic} {seen : List (Held × Nat)} {next : P} {p : Place}
    (hmode : st.mode = .atomic o hd seen next) (hp : st.pending = []) (hf : st.frames = f :: callers)
    (hw : hd.words[seen.length]? = some p) (hstep : (stepBy c e m st.id).isSome = true) :
    m.guardWordSource f.act p = true := by
  have hx := List.all_eq_true.mp h st hst
  have hlt : seen.length ≠ hd.words.length := by
    intro heq
    rw [heq] at hw
    simp at hw
  have hb : (seen.length == hd.words.length) = false := by simp [hlt]
  simp only [hmode, hp, hf, hb, Bool.false_eq_true, ite_false, hw, List.isEmpty_nil, Bool.not_true,
    Bool.false_or] at hx
  cases hs : stepBy c e m st.id with
  | none =>
    simp [hs] at hstep
  | some _ =>
    rw [hs] at hx
    simpa using hx

/-- What `rowsStayLocalAt` says of a guard's test: its reads name places
the frame may name, and, where its strand takes its step under the form's
environment, they read the handles they select from their sources, whatever is
kept by a route. -/
theorem rowsStayLocalAt_test (kept : ObjId → Prop) {c : C} {e : Env} {m : Machine P} (h : rowsStayLocalAt c e m = true)
    {st : Strand P} (hst : st ∈ m.strands) {f : Frame P} {callers : List (Frame P)} {o : ObjId}
    {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (hmode : st.mode = .atomic o hd seen next) (hf : st.frames = f :: callers)
    (hlen : seen.length = hd.words.length) {b : Bool} {reads : List Access}
    (htest : evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .ok (b, reads)) :
    ((stepBy c e m st.id).isSome = true → HandleSources kept m { st with holding := hd.held o } f reads) ∧
      ∀ r ∈ reads, LocalTo [m.store] f.act st.reach.redirect r.place := by
  have hx := List.all_eq_true.mp h st hst
  have hb : (seen.length == hd.words.length) = true := by simp [hlen]
  simp only [hmode, hf, hb, ite_true, htest, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨hhand, hloc⟩ := hx
  have hloc' : ∀ r ∈ reads, LocalTo [m.store] f.act st.reach.redirect r.place :=
    fun r hr => localTo_of_localB (hloc r hr)
  refine ⟨fun hstep => ?_, hloc'⟩
  cases hs : stepBy c e m st.id with
  | none =>
    simp [hs] at hstep
  | some _ =>
    rw [hs] at hhand
    simp only [Option.isNone, Bool.false_or] at hhand
    cases hr : readHandles? m (hd.held o) reads [] with
    | none => simp [hr] at hhand
    | some out =>
      have hredir : ({ st with holding := hd.held o } : Strand P).reach.redirect = st.reach.redirect := by
        simp only [Strand.reach_redirect]
      obtain ⟨hsrc, _⟩ := readHandles_sound (kept := kept) (m := m) (st := { st with holding := hd.held o }) (f := f) reads [] [] out
        (fun a ha => by rw [hredir]; exact hloc' a ha) (by rw [Strand.reach_holding_held]; exact hr)
        (fun o ho => by cases ho)
      simp only [List.nil_append] at hsrc
      exact And.intro hsrc (fun p hp => by cases hp)

/-! ## Handles and cells -/

theorem handlesCounted_of_handlesCountedAt {m : Machine P} (h : handlesCountedAt m = true) :
    HandlesCountedIn m := by
  intro o ob hob hlive
  unfold Machine.obj? at hob
  cases hf : m.objects.find? (·.1 == o) with
  | none =>
    rw [hf] at hob
    simp at hob
  | some x =>
    rw [hf] at hob
    have hx : x.2 = ob := by simpa using hob
    have hid : x.1 = o := by simpa using List.find?_some hf
    have hc := List.all_eq_true.mp h x (List.mem_of_find?_eq_some hf)
    obtain ⟨o', ob'⟩ := x
    simp only at hx hid
    subst hx hid
    simpa [hlive] using hc

theorem frozenHoldsNoShared_of_frozenHoldsNoSharedAt {m : Machine P}
    (h : frozenHoldsNoSharedAt m = true) : FrozenHoldsNoShared m := by
  intro r v hr ⟨o, ho⟩
  have hx := List.all_eq_true.mp h (r, v) (mem_roots_of_root? hr)
  rcases ho with rfl | rfl <;> simpa using hx

theorem membersEndNoOutsideShared_of_at {c : C} {env : Env} {m : Machine P}
    (h : ∀ (m₀ m₁ : Machine P) (s : StepSource), Reaches c env (Machine.start c) m₀ →
      stepAt c env m₀ s = some m₁ → Reaches c env m₁ m → membersEndNoOutsideSharedAt m₀ m₁ s = true) :
    MembersEndNoOutsideShared c env m := by
  intro m₀ m₁ s r₀ hs r₁
  have ht := h m₀ m₁ s r₀ hs r₁
  unfold membersEndNoOutsideSharedAt at ht
  rw [Bool.and_eq_true] at ht
  constructor
  · intro y k hmem hnew htaken name v hv
    have hy := List.all_eq_true.mp ht.1 (y, k) hmem
    simp only [htaken, hnew, decide_false, Bool.not_true, Bool.false_or] at hy
    have hb := List.all_eq_true.mp hy _ (mem_roots_of_root? hv)
    simpa using hb
  · intro y k hmem htaken hpre e he a hk hw hown v hv
    have hy := List.all_eq_true.mp ht.2 (y, k) hmem
    have hp : y.isPrefixOf (m₀.originOf s.concerns) = true := List.isPrefixOf_iff_prefix.mpr hpre
    simp only [htaken, hp, Bool.not_true, Bool.false_or] at hy
    have hx := List.all_eq_true.mp hy e he
    have hown' : ownRootB y a.place.root = false := by
      cases hq : ownRootB y a.place.root with
      | false => rfl
      | true => exact absurd hq hown
    simpa [hk, hw, hown', hv] using hx

theorem storedHandlesLive_of_storedHandlesLiveB {m : Machine P} (live : storedHandlesLiveB m = true) :
    StoredHandlesLive m := by
  simp only [storedHandlesLiveB, List.all_eq_true] at live
  intro x hx o ho
  have found := live x hx o ho
  cases e : m.obj? o with
  | none => rw [e] at found; cases found
  | some ob => rw [e] at found; exact ⟨ob, rfl, found⟩

/-- What a strand owes next is its own where the forms say so. -/
theorem memberResources_of_pendingOwnedB {m : Machine P} {st : Strand P} (live : storedHandlesLiveB m = true)
    (hs : pendingOwnedB m st = true) : MemberResources m st := by
  refine ⟨storedHandlesLive_of_storedHandlesLiveB live, ?_⟩
  · unfold pendingOwnedB at hs
    revert hs
    cases hp : st.pending with
    | nil => intro _; trivial
    | cons x rest =>
      cases x with
      | release p walk =>
        intro hs
        simp only [Bool.and_eq_true, List.all_eq_true] at hs
        obtain ⟨hv, hobj⟩ := hs
        refine ⟨fun w hw => ?_, fun o ob ho dead root => ?_⟩
        · simp only [hw, beq_iff_eq] at hv
          exact (congrArg (fun l => List.Perm l w.handles) hv).mpr (List.Perm.refl _)
        · unfold Machine.obj? at ho
          obtain ⟨⟨q, x⟩, found, rfl⟩ := Option.map_eq_some_iff.mp ho
          have id : q = o := by simpa using List.find?_some found
          have hm : (x.live || p.root != x.kind.root q || (m.store.root? p.root).isSome) = true :=
            hobj (q, x) (List.mem_of_find?_eq_some found)
          change x.live = false at dead
          change p.root = x.kind.root o at root
          rw [← id] at root
          intro e
          rw [dead, ← root, bne_self_eq_false, e] at hm
          simp at hm
      | endOfLife o r =>
        intro hs
        simp only [Bool.and_eq_true] at hs
        obtain ⟨hr, hob⟩ := hs
        refine ⟨Option.isNone_iff_eq_none.mp hr, ?_⟩
        cases e : m.obj? o with
        | none => rw [e] at hob; cases hob
        | some ob =>
          rw [e] at hob
          simp only [Option.any, Bool.and_eq_true, beq_iff_eq] at hob
          obtain ⟨⟨⟨hl, hh⟩, hw⟩, hroot⟩ := hob
          cases ew : m.walk? o with
          | none => rw [ew] at hw; cases hw
          | some walk =>
            refine ⟨ob, walk, rfl, hl, hh, rfl, ?_⟩
            intro en
            rw [en] at hroot
            cases hroot
      | drop _ => intro _; trivial

theorem objectOwned_of_objectOwnedB {m : Machine P} {o : ObjId} {ob : Obj} (h : objectOwnedB m o ob = true)
    (kind : ob.kind ≠ .shared) (alive : ob.live = true) :
    ∃ walk v, m.walk? o = some walk ∧ m.store.root? (ob.kind.root o) = some (.owned v) ∧
      (walk v).Perm v.handles := by
  unfold objectOwnedB at h
  simp only [decide_eq_false kind, alive, Bool.not_true, Bool.false_or] at h
  split at h
  · rename_i walk v ew er
    exact ⟨walk, v, ew, er,
      (congrArg (fun l => List.Perm l v.handles) (beq_iff_eq.mp h)).mpr (List.Perm.refl _)⟩
  · cases h

theorem cleanupOwned_of_cleanupOwnedAt {m : Machine P} (h : cleanupOwnedAt m = true) : CleanupOwned m := by
  simp only [cleanupOwnedAt, Bool.and_eq_true] at h
  obtain ⟨⟨live, objects⟩, queued⟩ := h
  refine ⟨storedHandlesLive_of_storedHandlesLiveB live, ?_, ?_⟩
  · intro o ob look kind alive
    unfold Machine.obj? at look
    obtain ⟨⟨q, x⟩, found, rfl⟩ := Option.map_eq_some_iff.mp look
    have id : q = o := by simpa using List.find?_some found
    subst id
    have owned : objectOwnedB m q x = true :=
      List.all_eq_true.mp objects (q, x) (List.mem_of_find?_eq_some found)
    exact objectOwned_of_objectOwnedB owned kind alive
  · intro st hst x hx entry
    have own := List.all_eq_true.mp (List.all_eq_true.mp queued st hst) x hx
    simp only [entry, Bool.not_true, Bool.false_or] at own
    exact memberResources_of_pendingOwnedB live own

/-- At a site of a strand that runs a row ending with it, `cellsHoldAt`
gives each cell of an operation a value as the strand reaches it. -/
theorem cellsHoldAt_op {c : C} {m : Machine P} (h : cellsHoldAt c m = true) {st : Strand P}
    (hst : st ∈ m.strands) {f : Frame P} {callers : List (Frame P)} (hmode : st.mode = .run)
    (hp : st.pending = []) (hf : st.frames = f :: callers) {s' : Store} {accs : List RowEvent}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' accs (.overlap members cells next))
    {cl : Cell} (hcl : cl ∈ cells) (one : cl.elements = none) {identity : Owned} {combine : Owned → Owned → Owned}
    (hfam : cl.family = .op identity combine) :
    ∃ v, s'.get? (st.reached cl.cell) = some (.owned v) := by
  have hx := List.all_eq_true.mp h st hst
  simp only [hmode, hp, hf, hrow, List.all_eq_true] at hx
  have hc := hx cl hcl
  rw [hfam, one, Option.isSome_none, Bool.false_or] at hc
  cases hg : s'.get? (st.reached cl.cell) with
  | none =>
    rw [hg] at hc
    simp at hc
  | some v =>
    cases v with
    | owned w => exact ⟨w, rfl⟩
    | ref _ =>
      rw [hg] at hc
      simp at hc
    | range _ _ =>
      rw [hg] at hc
      simp at hc

/-- At a site of a strand that runs a row ending with it, `noCellsAt` gives
that the site lists no cell. -/
theorem cells_nil_of_noCellsAt {c : C} {m : Machine P} (h : noCellsAt c m = true) {st : Strand P}
    (hst : st ∈ m.strands) {f : Frame P} {callers : List (Frame P)} (hmode : st.mode = .run)
    (hp : st.pending = []) (hf : st.frames = f :: callers) {s' : Store} {accs : List RowEvent}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' accs (.overlap members cells next)) :
    cells = [] := by
  have hx := List.all_eq_true.mp h st hst
  simp only [hmode, hp, hf, hrow] at hx
  exact List.isEmpty_iff.mp hx

/-! ## A member run alone -/

theorem not_stuck_of_stuckB {c : C} {env : Env} {m : Machine P} {y : StrandId}
    (h : stuckB c env m y = false) (why : String) : stepStrand c env m y ≠ .stop (.stuck why) := by
  intro hs
  unfold stuckB at h
  rw [hs] at h
  simp at h

/-- A row checked against the copies' names that is defined is the row's own
execution. -/
theorem execRow_of_checkCopyNames {r : StrandReach} (row : Row P) :
    ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent} {ctl : Control P},
      execRow r row.checkCopyNames s acc = .ok s' evs ctl → execRow r row s acc = .ok s' evs ctl := by
  induction row with
  | read p k ih =>
    intro s acc s' evs ctl h
    simp only [Row.checkCopyNames] at h
    split at h
    · revert h
      simp only [execRow]
      split
      · intro h
        exact ih _ h
      · intro h
        cases h
    · simp [execRow] at h
  | consume p k mark ih =>
    intro s acc s' evs ctl h
    simp only [Row.checkCopyNames] at h
    split at h
    · revert h
      simp only [execRow]
      split
      · intro h
        exact ih _ h
      · intro h
        cases h
    · simp [execRow] at h
  | write p v next ih =>
    intro s acc s' evs ctl h
    simp only [Row.checkCopyNames] at h
    split at h
    · revert h
      simp only [execRow]
      split
      · intro h
        exact ih h
      · intro h
        cases h
    · simp [execRow] at h
  | claim p update k ih =>
    intro s acc s' evs ctl h
    simp only [Row.checkCopyNames] at h
    split at h
    · revert h
      simp only [execRow]
      split
      · split
        · intro h
          exact ih _ h
        · split
          · intro h
            exact ih _ h
          · intro h
            cases h
      · intro h
        cases h
    · simp [execRow] at h
  | outside why =>
    intro s acc s' evs ctl h
    simp [Row.checkCopyNames, execRow] at h
  | finish ctl =>
    intro s acc s' evs ctl' h
    simp only [Row.checkCopyNames] at h
    split at h
    · exact h
    · simp [execRow] at h

theorem copyNamesApart_of_copyNamesAt {c : C} {m : Machine P} (h : copyNamesAt c m = true) (y : StrandId) :
    CopyNamesApart c m y := by
  intro st f fs store evs ctl hst hmode hp hf hrow
  have hx := List.all_eq_true.mp h st (mem_of_strand? hst)
  simp only [hmode, hp, hf, hrow] at hx
  cases hc : execRow st.reach (Code.rowAt c f.point f.act).checkCopyNames m.store [] with
  | stuck _ =>
    rw [hc] at hx
    simp at hx
  | ok s₁ e₁ c₁ =>
    have he := execRow_of_checkCopyNames _ hc
    rw [hrow] at he
    cases he
    rfl

/-- `soloLocations` with the copies' names apart gives `SoloRow` of the
strand, under every environment where its row reads no input. -/
theorem soloRow_of_soloLocations {c : C} {env env' : Env} {m : Machine P} {st : Strand P}
    (h : soloLocations c env' m st = true) (hnames : CopyNamesApart c m st.id)
    (hst : m.strand? st.id = some st) (hin : rowReadsInputs c m st = false) : SoloRow c env m st.id := by
  intro st' f fs store evs ctl hst' hmode hp hf hrow
  rw [hst] at hst'
  cases hst'
  have hcheck := hnames st f fs store evs ctl hst hmode hp hf hrow
  unfold soloLocations at h
  simp only [hmode, hp, hf, hcheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hwait, hsrc⟩, hacc⟩, hend⟩ := h
  have hctl : ctl.readsInputs = false := by
    unfold rowReadsInputs at hin
    simp only [hf, hrow] at hin
    exact hin
  refine ⟨by simpa using hwait, rowSources_of_rowSourcesB hsrc hctl, fun a ha hsh => ?_, fun nx he => ?_⟩
  · have hx := hacc a ha
    unfold Access.shared at hsh
    cases hr : a.place.root with
    | word w =>
      simp only [hr] at hx
      exact hx
    | binding _ _ => simp [hr] at hsh
    | state _ => simp [hr] at hsh
    | constant _ => simp [hr] at hsh
    | frozen _ => simp [hr] at hsh
  · subst he
    simp at hend

/-- The row of a strand that passes `soloLocations` passes the check of its
sources. -/
theorem rowSourcesB_of_soloLocations {c : C} {env' : Env} {m : Machine P} {st : Strand P}
    (h : soloLocations c env' m st = true) (hnames : CopyNamesApart c m st.id)
    (hst : m.strand? st.id = some st) {f : Frame P} {fs : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (hmode : st.mode = .run) (hp : st.pending = [])
    (hf : st.frames = f :: fs)
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) :
    rowSourcesB env' m st f evs ctl = true := by
  have hcheck := hnames st f fs store evs ctl hst hmode hp hf hrow
  unfold soloLocations at h
  simp only [hmode, hp, hf, hcheck, Bool.and_eq_true] at h
  exact h.1.1.2

/-! ## Finals, resources and orders -/

theorem membersReturned_of_test {m : Machine P} (h : membersReturnedB m = true) : MembersReturned m := by
  intro st hst f hf y k hmem hpre
  have h1 := List.all_eq_true.mp h st hst
  have h2 := List.all_eq_true.mp h1 f hf
  have h3 := List.all_eq_true.mp h2 (y, k) hmem
  have hp : y.isPrefixOf f.origin = true := List.isPrefixOf_iff_prefix.mpr hpre
  simp [hp] at h3

/-- Where the trusted base reports no exhaustion and the form's environment
steps as `env` does with every order open, a final machine that passes
`doneOrInnerStepB` has its members done. -/
theorem finals_of_doneOrInnerStepB {c : C} {e env : Env} {m : Machine P}
    (h : doneOrInnerStepB c e.unordered m = true) (hno : NoExhaustion env)
    (hstep : ∀ s, stepStrand c env.unordered m s = stepStrand c e.unordered m s) (hf : Final c env m) :
    MembersComplete m ∧ MembersReturned m ∧
      (∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
        ∀ st ∈ m.strands, st.mode.joins y = false) ∧ m.OwesNothing := by
  unfold doneOrInnerStepB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hc, hr⟩, hj⟩, hp⟩ | hin
  · refine ⟨membersComplete_of_test hc, membersReturned_of_test hr, fun y k hmem hk st hst => ?_,
      fun st hst => List.isEmpty_iff.mp (List.all_eq_true.mp hp st hst)⟩
    have hx := List.all_eq_true.mp (List.all_eq_true.mp hj st hst) (y, k) hmem
    simpa [hk] using hx
  · exfalso
    unfold innerStepB at hin
    obtain ⟨st, _, hst⟩ := List.any_eq_true.mp hin
    cases hs : stepStrand c e.unordered m st.id with
    | next m' effs =>
      simp only [hs] at hst
      exact not_final_of_inner hno (by rw [hstep, hs]) hst hf
    | stop _ => simp [hs] at hst
    | completed => simp [hs] at hst
    | absent => simp [hs] at hst

theorem memberResources_of_resourcesB {m : Machine P} (h : resourcesB m = true) {st : Strand P}
    (hst : st ∈ m.strands) : MemberResources m st := by
  unfold resourcesB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hroots, hpend⟩ := h
  refine memberResources_of_pendingOwnedB ?_ (hpend st hst)
  simp only [storedHandlesLiveB, List.all_eq_true]
  intro x hx o ho
  rw [List.isEmpty_iff.mp (hroots x hx)] at ho
  cases ho

theorem ordersCover_of_ordersWithin {env : Env} {m : Machine P} {a b d : Nat} (h : ordersWithin a b d m = true)
    (ha : a ≤ env.inputs.sharedOrder.length) (hb : b ≤ env.inputs.hostOrder.length)
    (hd : d ≤ env.inputs.firstEnd.length) : OrdersCover env m := by
  unfold ordersWithin at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hobj := List.isEmpty_iff.mp h4
  unfold OrdersCover
  refine ⟨by omega, by omega, by omega, fun o ob hmem => ?_⟩
  rw [hobj] at hmem
  cases hmem

/-! ## The root's choice -/

theorem rootChoosesAt_site {c : C} {k : StrandId × Nat} {m : Machine P} (h : rootChoosesAt c k m = true)
    {st : Strand P} (hst : st ∈ m.strands) {f : Frame P} {callers : List (Frame P)} (hmode : st.mode = .run)
    (hp : st.pending = []) (hf : st.frames = f :: callers) {s' : Store} {accs : List RowEvent}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' accs (.overlap members cells next)) :
    st.id = [] ∧ (f.origin, (m.counts f.origin).sites) = k := by
  unfold rootChoosesAt at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hx := h.1 st hst
  simp only [hmode, hp, hf, hrow, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ⟨List.isEmpty_iff.mp hx.1, hx.2⟩

theorem rootChoosesAt_member {c : C} {k : StrandId × Nat} {m : Machine P} (h : rootChoosesAt c k m = true)
    {y : StrandId} {key : MemberKey} (hmem : (y, key) ∈ m.members) : y ≠ [] := by
  unfold rootChoosesAt at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hx := h.2 (y, key) hmem
  intro hy
  subst hy
  simp at hx

/-- A strand whose next step reads the implementation's choice runs a row
that ends with an overlap site. -/
theorem choiceKey_some {c : C} {m : Machine P} {st : Strand P} {k : StrandId × Nat}
    (h : choiceKey c m st = some k) :
    st.mode = .run ∧ st.pending = [] ∧ ∃ (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (accs : List RowEvent) (members : List (P × List (String × Held))) (cells : List Cell) (next : P),
      st.frames = f :: callers ∧
        execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' accs (.overlap members cells next) := by
  unfold choiceKey at h
  cases hmode : st.mode with
  | run =>
    simp only [hmode, Bool.and_true] at h
    by_cases hc : (m.ended.isNone && !st.completed && st.pending.isEmpty) = true
    · rw [ite_eq_left hc] at h
      simp only [Bool.and_eq_true] at hc
      refine ⟨rfl, List.isEmpty_iff.mp hc.2, ?_⟩
      unfold rowChoiceKey at h
      cases hf : st.frames with
      | nil => simp [hf] at h
      | cons f callers =>
        simp only [hf] at h
        cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | stuck _ => simp [hr] at h
        | ok s' accs ctl =>
          cases ctl with
          | overlap members cells next => exact ⟨f, callers, s', accs, members, cells, next, rfl, hr⟩
          | _ => simp [hr] at h
    · rw [ite_eq_right hc] at h
      cases h
  | _ => simp [hmode] at h

/-- Under `rootChoosesAt`, only the root strand reads the choice. -/
theorem rootChoosesAt_key {c : C} {k : StrandId × Nat} {m : Machine P} (h : rootChoosesAt c k m = true)
    {st : Strand P} (hst : st ∈ m.strands) {k' : StrandId × Nat} (hk : choiceKey c m st = some k') :
    st.id = [] := by
  obtain ⟨hmode, hp, f, callers, s', accs, members, cells, next, hf, hrow⟩ := choiceKey_some hk
  exact (rootChoosesAt_site h hst hmode hp hf hrow).1

end Kernel
