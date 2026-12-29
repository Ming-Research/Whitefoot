import Whitefoot.CoverCheck
import Whitefoot.StateProof.Entry
import Whitefoot.StateProof.Header.Observed
import Whitefoot.StateProof.Header.Summaries

/-!
# What a loop leaves unwritten stays as it was (piece 8b, #1743)

`HeaderIterationsKept`: at every arrival at a loop's header, each root that no
summary gives agrees with the version the header's state gives it. The
theorem `headerIterationsKept_of` takes `HeaderExtends` and
`HeaderOverlayObserved` as premises, and `headerIterationsKept` gives it their
proofs.

`UnwrittenKept` compares an arrival with the one before it, against every
earlier content. That comparison composes (`OwnedKept.trans`,
`ObservedKept.trans`), so it holds between the arrival on entering the loop
and each later one (`fromFirst`), for written and unwritten roots alike. The
two differ only in the version the header's state gives them (`root_cases`): an
unwritten root keeps the entering version, and a written one has a version
whose content is the entering content overlaid by the arrival's
(`header_over`), the arrival's content itself where the loop writes the whole
root (`header_own`), or the entering content where one of the two is no owned
value (`header_entering`).

A formal's referent is compared by its observations, whose positions come
from the arguments at entry. `frozenIndex_typed` shows that the entering
state, the header's, the input's and the arrival's own arguments give the same
positions.
-/

namespace Kernel
namespace StateProof
namespace Iterations

open Growing
open HeaderSummary (versionName versionName_inj)

variable {σ : StateSetting}

/-! ## The versions the header gives -/

/-- The places of a root the loop may change. -/
abbrev patterns (h : HeaderInfo) (r : String) : List ChangedPlace :=
  (h.writes.filter (·.1 == r)).map (·.2)

/-- `T` has the nodes of `st`, and the name `y` only if `st` has it. -/
structure Grows (y : String) (st T : State σ) : Prop where
  nodes : ∀ n ∈ st.nodes, n ∈ T.nodes
  has : T.has y = st.has y

theorem Grows.refl (y : String) (st : State σ) : Grows y st st := ⟨fun _ h => h, rfl⟩

theorem Grows.trans {y : String} {a b c : State σ} (h : Grows y a b) (h' : Grows y b c) : Grows y a c :=
  ⟨fun n hn => h'.nodes n (h.nodes n hn), h'.has.trans h.has⟩

theorem Grows.addNode {y name : String} (st : State σ) (k : NodeKind) (ty : σ.Ty) (hn : name ≠ y) :
    Grows y st (st.addNode name k ty) := by
  refine ⟨addNode_keeps st name k ty, ?_⟩
  unfold State.has
  rw [addNode_node?_ne st name k ty hn.symm]

theorem Grows.addValue {y name : String} (st : State σ) (v : SVal) (ty : σ.Ty) (hn : name ≠ y) :
    Grows y st (st.addValue name v ty) := by
  refine ⟨fun n h => ?_, ?_⟩
  · rw [addValue_nodes]
    exact addNode_keeps st name _ ty n h
  · unfold State.has
    rw [addValue_node?_ne st name v ty hn.symm]

theorem Grows.setRoot (y : String) (st : State σ) (r ver : String) : Grows y st (st.setRoot r ver) :=
  ⟨fun _ h => h, rfl⟩

theorem Grows.fold {α : Type} {y : String} {g : State σ → α → State σ} :
    ∀ (l : List α), (∀ st, ∀ a ∈ l, Grows y st (g st a)) → ∀ st, Grows y st (l.foldl g st)
  | [], _, st => Grows.refl y st
  | a :: l, hg, st => by
    rw [List.foldl_cons]
    exact (hg st a List.mem_cons_self).trans (Grows.fold l (fun s b hb => hg s b (List.mem_cons_of_mem _ hb)) _)

theorem Grows.ownsEach {y : String} (ty : String → σ.Ty) (l : List String) (hl : ∀ k ∈ l, k ≠ y) (st : State σ) :
    Grows y st (l.foldl (fun s k => s.addNode k (.val .own) (ty k)) st) :=
  Grows.fold l (fun s k hk => Grows.addNode s _ (ty k) (hl k hk)) st

theorem Grows.owns {y : String} {ty : σ.Ty} (l : List String) (hl : ∀ k ∈ l, k ≠ y) (st : State σ) :
    Grows y st (l.foldl (fun s k => s.addNode k (.val .own) ty) st) :=
  Grows.ownsEach (fun _ => ty) l hl st

theorem Grows.version {y : String} (entering : State σ) (h : HeaderInfo) (st : State σ) {r : String}
    (hn : versionName h r ≠ y) : Grows y st (versionStep entering h st r) := by
  unfold versionStep
  split
  · split
    · exact (Grows.addNode st _ _ hn).trans (Grows.setRoot y _ _ _)
    · exact Grows.refl y st
  · exact Grows.refl y st

/-- A name is none of those the header gives its versions, inputs and
summaries. -/
structure Avoids (entering : State σ) (h : HeaderInfo) (y : String) : Prop where
  version : ∀ r, (r ∈ h.overlayRoots ∨ r ∈ h.summaries.map (·.1)) → versionName h r ≠ y
  index : ∀ k ∈ h.indices, k ≠ y
  input : ∀ r ts, (r, ts) ∈ h.summaries → ∀ k ∈ h.choiceNames r ts, k ≠ y
  summary : ∀ r ts, (r, ts) ∈ h.summaries → h.summaryName r ≠ y

theorem headerBases_grows {entering : State σ} {h : HeaderInfo} {y : String} (av : Avoids entering h y) :
    Grows y (h.overlayRoots.foldl (versionStep entering h) entering) (headerBases entering h) := by
  unfold headerBases
  dsimp only
  exact Grows.owns (ty := σ.int 64 false) h.indices av.index _

theorem headerSummaries_grows {entering : State σ} {h : HeaderInfo} {y : String} (av : Avoids entering h y) :
    Grows y (headerBases entering h) (headerSummaries entering h) := by
  unfold headerSummaries
  dsimp only
  refine Grows.fold _ ?_ _
  intro st x hx
  obtain ⟨r, ts⟩ := x
  dsimp only
  have hin := av.input r ts hx
  split
  · refine Grows.trans (Grows.trans (Grows.trans (Grows.owns _ ?_ _) (Grows.addValue _ _ _ (av.summary r ts hx)))
      (Grows.addNode _ _ _ (av.version r (Or.inr (List.mem_map.2 ⟨(r, ts), hx, rfl⟩))))) (Grows.setRoot y _ _ _)
    exact hin
  · exact Grows.refl y st

theorem header_grows {entering : State σ} {h : HeaderInfo} {y : String} (av : Avoids entering h y) :
    Grows y entering (headerSummaries entering h) :=
  ((Grows.fold h.overlayRoots (fun st r hr => Grows.version entering h st (av.version r (Or.inl hr))) entering).trans
    (headerBases_grows av)).trans (headerSummaries_grows av)

theorem setRoot_mem {st : State σ} {r ver : String} {rv : String × String} (h : rv ∈ (st.setRoot r ver).roots) :
    rv = (r, ver) ∨ (rv ∈ st.roots ∧ rv.1 ≠ r) := by
  have h' : rv ∈ (r, ver) :: st.roots.filter (·.1 != r) := h
  rcases List.mem_cons.1 h' with h1 | h1
  · exact Or.inl h1
  · obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
    exact Or.inr ⟨h2, bne_iff_ne.1 h3⟩

/-- Each root after the versions are given: one not in the list keeps its
version, and one in it has the header's version of its entering one. -/
theorem versions_roots (entering : State σ) (h : HeaderInfo) : ∀ (l : List String) (st : State σ), l.Nodup →
    (∀ r ∈ l, st.has (versionName h r) = false) → (∀ rv ∈ st.roots, st.has rv.2 = true) →
    ∀ rv ∈ (l.foldl (versionStep entering h) st).roots,
      (rv.1 ∉ l ∧ rv ∈ st.roots) ∨
      (rv.1 ∈ l ∧ ∃ ev ty, st.rootVer rv.1 = some ev ∧ st.tyOf ev = some ty ∧ rv.2 = versionName h rv.1 ∧
        (⟨versionName h rv.1, .ver (.header ev (patterns h rv.1) (entering.projectionOf rv.1).isSome), ty⟩ : SNode σ) ∈
          (l.foldl (versionStep entering h) st).nodes)
  | [], _, _, _, _, rv, hrv => Or.inl ⟨List.not_mem_nil, hrv⟩
  | r :: l, st, hnd, hfresh, hroots, rv, hrv => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons] at hrv ⊢
    cases hr : st.rootVer r with
    | none =>
      have hs : versionStep entering h st r = st := by
        unfold versionStep
        rw [hr]
      rw [hs] at hrv ⊢
      rcases versions_roots entering h l st hnd.2 (fun x hx => hfresh x (List.mem_cons_of_mem _ hx)) hroots rv hrv with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨fun hm => ?_, h2⟩
        rcases List.mem_cons.1 hm with he | hm
        · obtain ⟨x, ver⟩ := rv
          have he' : x = r := he
          subst he'
          exact lookup_ne_none _ h2 hr
        · exact h1 hm
      · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
    | some ev =>
      have hhas : st.has ev = true := hroots (r, ev) (mem_of_lookup _ hr)
      obtain ⟨ty, hty⟩ := tyOf_of_has hhas
      have hnew : st.has (versionName h r) = false := hfresh r List.mem_cons_self
      have hs : versionStep entering h st r =
          (st.addNode (versionName h r)
            (.ver (.header ev (patterns h r) (entering.projectionOf r).isSome)) ty).setRoot r (versionName h r) := by
        unfold versionStep
        rw [hr]
        dsimp only
        rw [hty]
      have hold : ∀ x, st.has x = true → x ≠ versionName h r := by
        intro x hx he
        rw [he, hnew] at hx
        cases hx
      have hkeep : ∀ x, st.has x = true → (versionStep entering h st r).has x = true := by
        intro x hx
        rw [(Grows.version (y := x) entering h st (hold x hx).symm).has]
        exact hx
      have hself : (versionStep entering h st r).has (versionName h r) = true := by
        rw [hs]
        exact Extend.addNode_has st _ _ ty
      have hnode : (⟨versionName h r, .ver (.header ev (patterns h r) (entering.projectionOf r).isSome), ty⟩ : SNode σ) ∈
          (versionStep entering h st r).nodes := by
        rw [hs]
        show _ ∈ (st.addNode (versionName h r) _ ty).nodes
        rw [addNode_nodes st _ _ ty hnew]
        exact List.mem_cons_self
      have hfresh' : ∀ x ∈ l, (versionStep entering h st r).has (versionName h x) = false := by
        intro x hx
        have hne : versionName h r ≠ versionName h x := fun he => hnd.1 (by rw [versionName_inj h he]; exact hx)
        rw [(Grows.version entering h st hne).has]
        exact hfresh x (List.mem_cons_of_mem _ hx)
      have hmem : ∀ x ∈ (versionStep entering h st r).roots,
          x = (r, versionName h r) ∨ (x ∈ st.roots ∧ x.1 ≠ r) := by
        intro x hx
        rw [hs] at hx
        rcases setRoot_mem hx with h1 | h1
        · exact Or.inl h1
        · rw [addNode_roots] at h1
          exact Or.inr h1
      have hroots' : ∀ x ∈ (versionStep entering h st r).roots, (versionStep entering h st r).has x.2 = true := by
        intro x hx
        rcases hmem x hx with h1 | h1
        · rw [h1]
          exact hself
        · exact hkeep _ (hroots x h1.1)
      rcases versions_roots entering h l _ hnd.2 hfresh' hroots' rv hrv with ⟨h1, h2⟩ | ⟨h1, ev', ty', h2, h3, h4, h5⟩
      · rcases hmem rv h2 with h3 | h3
        · subst h3
          refine Or.inr ⟨List.mem_cons_self, ev, ty, hr, hty, rfl, ?_⟩
          refine (Grows.fold (y := "") l (fun s x _ => ?_) _).nodes _ hnode
          refine Grows.version entering h s fun he => ?_
          have h' := congrArg String.toList he
          simp [versionName] at h'
        · refine Or.inl ⟨fun hm => ?_, h3.1⟩
          rcases List.mem_cons.1 hm with he | hm
          · exact h3.2 he
          · exact h1 hm
      · have hne : rv.1 ≠ r := fun he => hnd.1 (by rw [← he]; exact h1)
        have h2' : st.rootVer rv.1 = some ev' := by
          rw [hs, setRoot_rootVer_ne _ _ hne, addNode_rootVer] at h2
          exact h2
        have h3' : st.tyOf ev' = some ty' := by
          rw [hs, setRoot_tyOf, addNode_tyOf_ne _ _ _ _ (hold ev' (hroots _ (mem_of_lookup _ h2')))] at h3
          exact h3
        exact Or.inr ⟨List.mem_cons_of_mem _ h1, ev', ty', h2', h3', h4, h5⟩

theorem headerBases_roots (entering : State σ) (h : HeaderInfo) :
    (headerBases entering h).roots = (h.overlayRoots.foldl (versionStep entering h) entering).roots := by
  have hnodes : ∀ (l : List String) (k : NodeKind) (ty : String → σ.Ty) (st : State σ),
      (l.foldl (fun s key => s.addNode key k (ty key)) st).roots = st.roots :=
    fun l k ty st => foldl_preserves State.roots (fun s key => addNode_roots s key k (ty key)) l st
  unfold headerBases
  dsimp only
  exact hnodes _ _ _ _

theorem foldl_roots {α : Type} {g : State σ → String × α → State σ}
    (hg : ∀ st x, ∀ rv ∈ (g st x).roots, x.1 = rv.1 ∨ rv ∈ st.roots) :
    ∀ (l : List (String × α)) (st : State σ), ∀ rv ∈ (l.foldl g st).roots, (∃ x ∈ l, x.1 = rv.1) ∨ rv ∈ st.roots
  | [], _, _, h => Or.inr h
  | x :: l, st, rv, h => by
    rw [List.foldl_cons] at h
    rcases foldl_roots hg l _ rv h with ⟨y, hy, he⟩ | h1
    · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, he⟩
    · rcases hg st x rv h1 with h2 | h2
      · exact Or.inl ⟨x, List.mem_cons_self, h2⟩
      · exact Or.inr h2

theorem headerSummaries_roots (entering : State σ) (h : HeaderInfo) :
    ∀ rv ∈ (headerSummaries entering h).roots,
      (∃ x ∈ h.summaries, x.1 = rv.1) ∨ rv ∈ (headerBases entering h).roots := by
  unfold headerSummaries
  dsimp only
  refine foldl_roots ?_ _ _
  intro st x rv hrv
  obtain ⟨r, ts⟩ := x
  dsimp only at hrv ⊢
  split at hrv
  · rcases setRoot_mem hrv with h1 | h1
    · exact Or.inl (by rw [h1])
    · refine Or.inr ?_
      have h2 := h1.1
      rw [addNode_roots, addValue_roots,
        foldl_preserves State.roots (fun s key => addNode_roots s key _ _)] at h2
      exact h2
  · exact Or.inr hrv

/-! ## What the formation check gives -/

/-- What this part reads of `HeaderInfo.formedIn`. -/
structure HeaderParts (entering : State σ) (h : HeaderInfo) (nexts : List (State σ)) : Prop where
  avoids : ∀ y, Avoids entering h (entryVerName y)
  nodup : h.overlayRoots.Nodup
  fresh : ∀ r ∈ h.overlayRoots, entering.has (versionName h r) = false
  known : ∀ s ∈ nexts, s.known = entering.known
  roots : ∀ s ∈ nexts, ∀ rv ∈ entering.roots, ∃ ver, (rv.1, ver) ∈ s.roots ∧ s.tyOf ver = entering.tyOf rv.2
  params : ∀ e ∈ entering.known, ∀ x ∈ e.2.parameter :: e.2.params,
    (∃ ver, (x, ver) ∈ entering.roots) ∧ entering.formal? x = none ∧
      ∀ s ∈ nexts, s.tyOf (entryVerName x) = entering.tyOf (entryVerName x)

theorem headerParts_of (hl : StateLaws σ) {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (hf : h.formedIn entering nexts = true) : HeaderParts entering h nexts := by
  unfold HeaderInfo.formedIn at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, _⟩, _⟩, _⟩, c6⟩, _⟩, _⟩, _⟩, _⟩, _⟩, c12⟩, _⟩, c14⟩ := hf
  have hver : ∀ r, (r ∈ h.overlayRoots ∨ r ∈ h.summaries.map (·.1)) → entering.fresh (versionName h r) = true := by
    intro r hr
    refine List.all_eq_true.1 c2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_append.2 hr, rfl⟩)))))
  have hne : ∀ {x : String}, entering.fresh x = true → ∀ y, x ≠ entryVerName y :=
    fun hx y => ne_entry_of_made (fresh_parts hx).2.2.1 y
  have hnd : h.overlayRoots.Nodup := by
    have h1 := (List.nodup_append.1 (Extend.noRepeat_iff.1 c1)).1
    have h2 := (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 h1).1).1).1
    have h3 := List.pairwise_map.1 h2
    exact (List.nodup_append.1 (h3.imp fun hn he => hn (congrArg _ he))).1
  refine ⟨fun y => ⟨fun r hr => hne (hver r hr) y, fun k hk => hne ?_ y, fun r ts hm k hk => hne ?_ y,
    fun r ts hm => hne ?_ y⟩, hnd, fun r hr => (fresh_parts (hver r (Or.inl hr))).1, fun s hs => ?_, fun s hs rv hrv => ?_,
    fun e he x hx => ?_⟩
  · exact List.all_eq_true.1 c2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hk))))
  · exact List.all_eq_true.1 c2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨(r, ts), hm, hk⟩))))
  · exact List.all_eq_true.1 c2 _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨(r, ts), hm, rfl⟩)))
  · have h1 := List.all_eq_true.1 c6 s hs
    simp only [Bool.and_eq_true] at h1
    exact JoinStages.sameFormals_eq h1.1.1
  · have h1 := List.all_eq_true.1 (List.all_eq_true.1 c12 s hs) rv hrv
    obtain ⟨r, ver⟩ := rv
    dsimp only at h1 ⊢
    cases h2 : s.rootVer r with
    | none => rw [h2] at h1; cases h1
    | some ver' =>
      cases h3 : entering.tyOf ver with
      | none => rw [h2, h3] at h1; cases h1
      | some ty =>
        rw [h2, h3] at h1
        simp only [Bool.and_eq_true] at h1
        refine ⟨ver', mem_of_lookup _ h2, ?_⟩
        cases h4 : s.tyOf ver' with
        | none => rw [h4] at h1; cases h1.2
        | some ty' =>
          rw [h4] at h1
          have h5 : σ.sameTy ty ty' = true := h1.2
          rw [hl.same_ty _ _ h5]
  · have h1 := List.all_eq_true.1 c14 e he
    obtain ⟨r, d⟩ := e
    have h2 := List.all_eq_true.1 h1 x hx
    simp only [Bool.and_eq_true] at h2
    obtain ⟨ver, h3⟩ := Option.isSome_iff_exists.1 h2.1.1
    refine ⟨⟨ver, mem_of_lookup _ h3⟩, Option.isNone_iff_eq_none.1 h2.1.2, fun s hs => ?_⟩
    have h4 := List.all_eq_true.1 h2.2 s hs
    cases h5 : entering.tyOf (entryVerName x) with
    | none =>
      cases h6 : s.tyOf (entryVerName x) with
      | none => rfl
      | some b => rw [h5, h6] at h4; cases h4
    | some a =>
      cases h6 : s.tyOf (entryVerName x) with
      | none => rw [h5, h6] at h4; cases h4
      | some b =>
        rw [h5, h6] at h4
        have h7 : σ.sameTy a b = true := h4
        rw [hl.same_ty _ _ h7]

/-- A root of the header's state that no summary gives has the entering
version where the loop does not write it, and otherwise the header's version
of its entering one. -/
theorem root_cases {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} (hw : entering.WellFormed = true)
    (hp : HeaderParts entering h nexts) {rv : String × String} (hrv : rv ∈ (headerSummaries entering h).roots)
    (hs : h.summaries.any (·.1 == rv.1) = false) :
    (rv ∈ entering.roots ∧ patterns h rv.1 = []) ∨
    (rv.1 ∈ h.overlayRoots ∧ ∃ ev ty, entering.rootVer rv.1 = some ev ∧ entering.tyOf ev = some ty ∧
      rv.2 = versionName h rv.1 ∧
      (⟨versionName h rv.1, .ver (.header ev (patterns h rv.1) (entering.projectionOf rv.1).isSome), ty⟩ : SNode σ) ∈
        (headerSummaries entering h).nodes) := by
  have h1 : rv ∈ (headerBases entering h).roots := by
    rcases headerSummaries_roots entering h rv hrv with ⟨x, hx, he⟩ | h1
    · have h2 := List.any_eq_false.1 hs x hx
      exact absurd (beq_iff_eq.2 he) h2
    · exact h1
  rw [headerBases_roots] at h1
  rcases versions_roots entering h h.overlayRoots entering hp.nodup hp.fresh
    (fun x hx => has_of_isVer ((Extend.wellFormed_iff.1 hw).rootsVer x hx)) rv h1 with
    ⟨h2, h3⟩ | ⟨h2, ev, ty, h3, h4, h5, h6⟩
  · refine Or.inl ⟨h3, ?_⟩
    unfold patterns
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro x hx he
    apply h2
    unfold HeaderInfo.overlayRoots
    refine List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map.2 ⟨x, hx, beq_iff_eq.1 he⟩), ?_⟩
    rw [hs]
    rfl
  · have hgrow := (headerBases_grows (hp.avoids "")).trans (headerSummaries_grows (hp.avoids ""))
    exact Or.inr ⟨h2, ev, ty, h3, h4, h5, hgrow.nodes _ h6⟩

/-! ## From the first arrival to each -/

/-- `UnwrittenKept` for the contents of one ordinary root: they are the same,
or the loop replaces the root, or both are owned, and in the last case the
later agrees by the overlay with every content the earlier agrees with. -/
def OwnedKept (over : Owned → Owned → Owned) (replaced : Bool) (x y : Option Held) : Prop :=
  (x = y ∨ replaced = true ∨ ∃ o o', x = some (.owned o) ∧ y = some (.owned o')) ∧
  ∀ o o', x = some (.owned o) → y = some (.owned o') → ∀ o0, over o0 o = o → over o0 o' = o'

theorem OwnedKept.refl (over : Owned → Owned → Owned) (replaced : Bool) (x : Option Held) :
    OwnedKept over replaced x x := by
  refine ⟨Or.inl rfl, fun o o' h h' o0 ho => ?_⟩
  rw [h] at h'
  cases h'
  exact ho

theorem OwnedKept.trans {over : Owned → Owned → Owned} {replaced : Bool} {x y z : Option Held}
    (hr : replaced = true → ∀ o o', over o o' = o') (h : OwnedKept over replaced x y)
    (h' : OwnedKept over replaced y z) : OwnedKept over replaced x z := by
  constructor
  · rcases h.1 with h1 | h1 | ⟨o, o1, h1, h2⟩
    · rw [h1]
      exact h'.1
    · exact Or.inr (Or.inl h1)
    · rcases h'.1 with h3 | h3 | ⟨_, o', _, h4⟩
      · exact Or.inr (Or.inr ⟨o, o1, h1, h3.symm.trans h2⟩)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr ⟨o, o', h1, h4⟩)
  · intro o o' hx hz o0 ho
    rcases h.1 with h1 | h1 | ⟨_, o1, _, h2⟩
    · exact h'.2 o o' (h1.symm.trans hx) hz o0 ho
    · exact hr h1 o0 o'
    · exact h'.2 o1 o' h2 hz o0 (h.2 o o1 hx h2 o0 ho)

/-- Where the overlay takes nothing from the later content and the loop does
not replace the root, the contents are the same. -/
theorem OwnedKept.eq {over : Owned → Owned → Owned} {replaced : Bool} {x y : Option Held}
    (hr : replaced = false) (ho : ∀ o o', over o o' = o) (h : OwnedKept over replaced x y) : x = y := by
  rcases h.1 with h1 | h1 | ⟨o, o', h1, h2⟩
  · exact h1
  · rw [hr] at h1
    cases h1
  · have h3 := h.2 o o' h1 h2 o (ho o o)
    rw [ho] at h3
    rw [h1, h2, h3]

/-- `UnwrittenKept` for the contents of one formal's referent, compared by
the observations `see` makes of them. Where it makes none, their presence is
not compared. -/
def ObservedKept (see : Option Owned → List (List ObservedPart)) (over : Owned → Owned → Owned) (replaced : Bool)
    (x y : Option Owned) : Prop :=
  (x.isSome = y.isSome ∨ replaced = true ∨ see y = []) ∧
  ∀ o o', x = some o → y = some o' → ∀ o0, see (some (over o0 o)) = see (some o) →
    see (some (over o0 o')) = see (some o')

theorem ObservedKept.refl (see : Option Owned → List (List ObservedPart)) (over : Owned → Owned → Owned)
    (replaced : Bool) (x : Option Owned) : ObservedKept see over replaced x x := by
  refine ⟨Or.inl rfl, fun o o' h h' o0 ho => ?_⟩
  rw [h] at h'
  cases h'
  exact ho

theorem ObservedKept.trans {see : Option Owned → List (List ObservedPart)} {over : Owned → Owned → Owned}
    {replaced : Bool} {x y z : Option Owned} (hr : replaced = true → ∀ o o', over o o' = o')
    (hn : ∀ x y, see x = [] → see y = []) (h : ObservedKept see over replaced x y)
    (h' : ObservedKept see over replaced y z) : ObservedKept see over replaced x z := by
  have nothing : ∀ w, see w = [] → ObservedKept see over replaced x z := fun w hw =>
    ⟨Or.inr (Or.inr (hn w z hw)), fun o o' _ _ o0 _ => (hn w _ hw).trans (hn w _ hw).symm⟩
  cases hc : replaced with
  | true => exact ⟨Or.inr (Or.inl rfl), fun o o' _ _ o0 _ => by rw [hr hc]⟩
  | false =>
    subst hc
    rcases h.1 with h1 | h1 | h1
    · rcases h'.1 with h2 | h2 | h2
      · refine ⟨Or.inl (h1.trans h2), fun o o' hx hz o0 ho => ?_⟩
        rw [hx] at h1
        obtain ⟨o1, hy⟩ := Option.isSome_iff_exists.1 h1.symm
        exact h'.2 o1 o' hy hz o0 (h.2 o o1 hx hy o0 ho)
      · cases h2
      · exact nothing z h2
    · cases h1
    · exact nothing y h1

theorem ObservedKept.eq {see : Option Owned → List (List ObservedPart)} {over : Owned → Owned → Owned}
    {replaced : Bool} {x y : Option Owned} (hr : replaced = false) (ho : ∀ o o', over o o' = o)
    (hn : ∀ x y, see x = [] → see y = []) (h : ObservedKept see over replaced x y) : see x = see y := by
  rcases h.1 with h1 | h1 | h1
  · cases hx : x with
    | none =>
      cases hy : y with
      | none => rfl
      | some _ => rw [hx, hy] at h1; cases h1
    | some o =>
      cases hy : y with
      | none => rw [hx, hy] at h1; cases h1
      | some o' =>
        have h2 := h.2 o o' hx hy o (by rw [ho])
        rw [ho] at h2
        exact h2
  · rw [hr] at h1
    cases h1
  · exact (hn y x h1).trans h1.symm

/-- The overlay of a root's changed places. -/
def over (entering : State σ) (h : HeaderInfo) (r : String) (ty : σ.Ty) (o o' : Owned) : Owned :=
  headerOverlay σ (entering.projectionOf r).isSome o o' ty (patterns h r)

theorem nil_mem_of_replaced {h : HeaderInfo} {r : String} (hs : h.summaries.any (·.1 == r) = false)
    (hr : h.replacesBinding r = true) : { path := [] } ∈ patterns h r := by
  unfold HeaderInfo.replacesBinding at hr
  rw [hs, Bool.or_false] at hr
  obtain ⟨x, hx, he⟩ := List.any_eq_true.1 hr
  rw [Bool.and_eq_true] at he
  exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, he.1⟩, ChangedPlace.eq_of_whole he.2⟩

theorem over_replaced (entering : State σ) {h : HeaderInfo} {r : String} (ty : σ.Ty)
    (hs : h.summaries.any (·.1 == r) = false) (hr : h.replacesBinding r = true) (o o' : Owned) :
    over entering h r ty o o' = o' :=
  headerOverlay_of_nil_mem _ o o' ty _ (nil_mem_of_replaced hs hr)

/-- The observations of a formal's referent at the positions the arrival's
arguments give. -/
def seen (entering : State σ) (a0 : ArrivalAt σ) (d : FormalReads) (ty : σ.Ty) (w : Option Owned) :
    List (List ObservedPart) :=
  observedEach entering d (a0.inputs d) a0.entry ty w

/-- What makes no observation of one content makes none of another. -/
theorem seen_nil (entering : State σ) (a0 : ArrivalAt σ) (d : FormalReads) (ty : σ.Ty) (w w' : Option Owned)
    (h : seen entering a0 d ty w = []) : seen entering a0 d ty w' = [] := observedEach_nil h

/-- What an arrival keeps of the arrival on entering the loop. -/
structure FromFirst (entering : State σ) (h : HeaderInfo) (a0 : ArrivalAt σ) (v0 : SValuation) (a : ArrivalAt σ)
    (v : SValuation) : Prop where
  covers : CoversUnder σ entering a0 v0
  inputs : KeepsInputs entering v0 v
  place : ∀ r, (∃ ver, (r, ver) ∈ entering.roots) → a.place r = a0.place r
  entry : a.entry = a0.entry
  owned : ∀ r ∈ entering.roots, h.summaries.any (·.1 == r.1) = false → entering.formal? r.1 = none →
    ∀ p ty, a0.place r.1 = some p → entering.tyOf r.2 = some ty →
      OwnedKept (over entering h r.1 ty) (h.replacesBinding r.1) (a0.store.get? p) (a.store.get? p)
  formal : ∀ r ∈ entering.roots, h.summaries.any (·.1 == r.1) = false → ∀ d, entering.formal? r.1 = some d →
    ∀ p ty c, a0.place r.1 = some p → entering.tyOf r.2 = some ty → a0.capture d = some c →
      ObservedKept (seen entering a0 d ty) (over entering h r.1 ty) (h.replacesBinding r.1)
        (captureContents a0.store c) (captureContents a.store c)

/-- A formal takes its capture from the root of its parameter. -/
theorem capture_of_places {a b : ArrivalAt σ} {d : FormalReads} (hp : a.place d.parameter = b.place d.parameter)
    (he : a.entry = b.entry) : a.capture d = b.capture d := by
  unfold ArrivalAt.capture
  rw [hp, he]

/-- And its positions from the roots of the parameters they name. -/
theorem inputs_of_places {a b : ArrivalAt σ} {d : FormalReads} (hp : ∀ x ∈ d.params, a.place x = b.place x)
    (he : a.entry = b.entry) : a.inputs d = b.inputs d := by
  unfold ArrivalAt.inputs
  refine List.map_congr_left fun x hx => ?_
  rw [hp x hx, he]

/-- One more iteration keeps what the ones before it kept. -/
theorem FromFirst.next {entering : State σ} {h : HeaderInfo} {a0 prev a : ArrivalAt σ} {v0 u v : SValuation}
    (rooted : ∀ e ∈ entering.known, ∀ x ∈ e.2.parameter :: e.2.params, ∃ ver, (x, ver) ∈ entering.roots)
    (F : FromFirst entering h a0 v0 prev u) (hk : KeepsInputs entering u v) (hun : UnwrittenKept σ entering h prev a) :
    FromFirst entering h a0 v0 a v := by
  refine ⟨F.covers, fun n hn => (F.inputs n hn).trans (hk n hn),
    fun r hr => (hun.1 r (Or.inl hr)).trans (F.place r hr),
    hun.2.1.trans F.entry, fun r hr hs hf p ty hp ht => ?_, fun r hr hs d hf p ty c hp ht hc => ?_⟩
  · refine (F.owned r hr hs hf p ty hp ht).trans (over_replaced entering ty hs) ?_
    have h2 := hun.2.2.2 r hr p ((F.place r.1 ⟨r.2, hr⟩).trans hp)
    simp only [hf, ht] at h2
    revert h2
    generalize prev.store.get? p = x
    generalize a.store.get? p = y
    intro h2
    rcases x with _ | (_ | _ | _) <;> rcases y with _ | (_ | _ | _) <;> try dsimp only at h2
    all_goals first
      | exact ⟨Or.inr (Or.inr ⟨_, _, rfl, rfl⟩), fun o o' e e' => by cases e; cases e'; exact h2.2⟩
      | exact ⟨Or.elim h2 Or.inl fun k => Or.inr (Or.inl k), fun o o' e e' => by
          first
            | (cases e; done)
            | (cases e'; done)⟩
  · refine (F.formal r hr hs d hf p ty c hp ht hc).trans (over_replaced entering ty hs) (seen_nil entering a0 d ty) ?_
    have h2 := hun.2.2.2 r hr p ((F.place r.1 ⟨r.2, hr⟩).trans hp)
    simp only [hf] at h2
    obtain ⟨ref, ty', hcap, hty, h3⟩ := h2
    have hroots := rooted _ (known_of_formal hf)
    have hcp : prev.capture d = a0.capture d :=
      capture_of_places (F.place _ (hroots _ List.mem_cons_self)) F.entry
    have hip : prev.inputs d = a0.inputs d :=
      inputs_of_places (fun x hx => F.place x (hroots x (List.mem_cons_of_mem _ hx))) F.entry
    rw [hcp, hc] at hcap
    cases hcap
    rw [ht] at hty
    cases hty
    rw [hip, F.entry] at h3
    exact ⟨h3.1, fun o o' e e' o0 => h3.2.2 o o' o0 e e'⟩

/-- The arrival on entering the loop keeps itself. -/
theorem FromFirst.first {entering : State σ} (h : HeaderInfo) {a : ArrivalAt σ} {v : SValuation}
    (hc : CoversUnder σ entering a v) : FromFirst entering h a v a v :=
  ⟨hc, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ _ _ _ _ _ => OwnedKept.refl _ _ _,
    fun _ _ _ _ _ _ _ _ _ _ _ => ObservedKept.refl _ _ _ _⟩

/-- What an arrival keeps does not depend on the valuation, but for the values
of the entering state. -/
theorem FromFirst.under {entering : State σ} {h : HeaderInfo} {a0 a : ArrivalAt σ} {v0 v w : SValuation}
    (F : FromFirst entering h a0 v0 a v) (hk : KeepsInputs entering v w) : FromFirst entering h a0 v0 a w :=
  ⟨F.covers, fun n hn => (F.inputs n hn).trans (hk n hn), F.place, F.entry, F.owned, F.formal⟩

theorem fromFirst {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    (rooted : ∀ e ∈ entering.known, ∀ x ∈ e.2.parameter :: e.2.params, ∃ ver, (x, ver) ∈ entering.roots)
    {a : ArrivalAt σ} {v : SValuation} (ha : HeaderArrival σ entering h nexts input a v) :
    ∃ a0 v0, FromFirst entering h a0 v0 a v := by
  induction ha with
  | base a v hc _ _ _ _ _ _ _ => exact ⟨a, v, .first h hc⟩
  | next previous prev a st u v _ _ _ hk hun _ _ _ _ _ _ _ ih =>
    obtain ⟨a0, v0, F⟩ := ih
    exact ⟨a0, v0, F.next rooted hk hun⟩

/-! ## The content of a header version -/

theorem header_content {S : State σ} (hw : S.WellFormed = true) (w : SValuation) {name ev : String}
    {pats : List ChangedPlace} {pj : Bool} {ty : σ.Ty}
    (hn : (⟨name, .ver (.header ev pats pj), ty⟩ : SNode σ) ∈ S.nodes) :
    contentIn (evalAll σ w S) name =
      if pats.any (·.whole) then w.own name
      else match contentValue (evalAll σ w S) ev, S.tyOf ev, w.own name with
        | some o, some ty, some (.owned x) => some (.owned (headerOverlay σ pj o x ty pats))
        | _, _, _ => contentIn (evalAll σ w S) ev :=
  fold_content w S.tyOf S.nodes (wf_parts hw).1 (wf_parts hw).2.1 _ hn

/-- The version is the header's own value where a pattern names the whole
root. -/
theorem header_own {S : State σ} (hw : S.WellFormed = true) (w : SValuation) {name ev : String}
    {pats : List ChangedPlace} {pj : Bool} {ty : σ.Ty}
    (hn : (⟨name, .ver (.header ev pats pj), ty⟩ : SNode σ) ∈ S.nodes)
    (h : pats.any (·.whole) = true) :
    contentIn (evalAll σ w S) name = w.own name := by
  rw [header_content hw w hn, ite_eq_left h]

/-- The version is the entering one where no pattern names the whole root and
the entering content or the own value is not an owned one: such a content has
no parts to take. -/
theorem header_entering {S : State σ} (hw : S.WellFormed = true) (w : SValuation) {name ev : String}
    {pats : List ChangedPlace} {pj : Bool} {ty : σ.Ty}
    (hn : (⟨name, .ver (.header ev pats pj), ty⟩ : SNode σ) ∈ S.nodes) (hp : ¬ pats.any (·.whole) = true)
    (h : contentValue (evalAll σ w S) ev = none ∨ ∀ x, w.own name ≠ some (.owned x)) :
    contentIn (evalAll σ w S) name = contentIn (evalAll σ w S) ev := by
  rw [header_content hw w hn, ite_eq_right hp]
  revert h
  generalize contentValue (evalAll σ w S) ev = c
  generalize S.tyOf ev = t
  generalize w.own name = own
  intro h
  rcases c with _ | c <;> rcases t with _ | t <;> rcases own with _ | (_ | _ | _)
  all_goals first
    | rfl
    | (rcases h with h | h
       · cases h
       · exact absurd rfl (h _))

theorem header_over {S : State σ} (hw : S.WellFormed = true) (w : SValuation) {name ev : String}
    {pats : List ChangedPlace} {pj : Bool} {ty t : σ.Ty} {o x : Owned}
    (hn : (⟨name, .ver (.header ev pats pj), ty⟩ : SNode σ) ∈ S.nodes) (hp : ¬ pats.any (·.whole) = true)
    (hc : contentValue (evalAll σ w S) ev = some o) (ht : S.tyOf ev = some t) (ho : w.own name = some (.owned x)) :
    contentIn (evalAll σ w S) name = some (.owned (headerOverlay σ pj o x t pats)) := by
  rw [header_content hw w hn, ite_eq_right hp, hc, ht, ho]

/-! ## The number of parts of an overlay -/

theorem headerOverlay_count {n : Nat} (projected : Bool) (x : Owned) (ty : σ.Ty) (hx : x.partCount = n) :
    ∀ (pats : List ChangedPlace) (o : Owned), o.partCount = n → (headerOverlay σ projected o x ty pats).partCount = n
  | [], _, ho => ho
  | p :: ps, o, ho => headerOverlay_count projected x ty hx ps (overlayPlace σ projected o x ty p) (by
      rcases (overlayPlace_mix projected o x ty p).header with h | h
      · exact h.2.symm.trans ho
      · exact h.2.symm.trans hx)

/-! ## The range of the type an overlay lies in -/

/-- What mixes two contents lies in the range of each type both lie in the
range of: it holds the variant of one of them. -/
theorem mix_inRange {o x z : Owned} (h : Mix o x z) (t : σ.Ty) (ho : inTypeRange σ (.owned o) t = true)
    (hx : inTypeRange σ (.owned x) t = true) : inTypeRange σ (.owned z) t = true := by
  have of : ∀ {a : Owned}, SameParts a z → inTypeRange σ (.owned a) t = true → inTypeRange σ (.owned z) t = true := by
    intro a hs ha
    refine (inRange_tag t ?_).symm.trans ha
    cases hs with
    | agg _ _ tg ps qs _ => exact Or.inl ⟨tg, rfl, rfl⟩
    | keyed m n => exact Or.inr ⟨m, n, rfl, rfl⟩
  cases h with
  | left => exact ho
  | right => exact hx
  | parts _ _ _ head _ _ _ _ => exact head.elim (fun h => of h ho) (fun h => of h hx)

/-- An overlay lies in the range of each type both its contents lie in the
range of. -/
theorem headerOverlay_inRange {t : σ.Ty} (projected : Bool) (x : Owned) (ty : σ.Ty)
    (hx : inTypeRange σ (.owned x) t = true) :
    ∀ (pats : List ChangedPlace) (o : Owned), inTypeRange σ (.owned o) t = true →
      inTypeRange σ (.owned (headerOverlay σ projected o x ty pats)) t = true
  | [], _, ho => ho
  | p :: ps, _, ho => headerOverlay_inRange projected x ty hx ps _ (mix_inRange (overlayPlace_mix projected _ x ty p) t ho hx)

/-! ## The formals of a state, and what their agreement holds -/

/-- In a well-formed state no name reads a formal's root, so the formals
alone say which roots are formals'. -/
theorem formal?_known {st : State σ} (hw : st.WellFormed = true) (r : String) :
    st.formal? r = st.known.lookup r := by
  unfold State.formal?
  split
  · next hc =>
    cases hl : st.known.lookup r with
    | none => rfl
    | some d =>
      have hm := mem_of_lookup _ hl
      have hu : st.names.any (·.2 == r) = false := ((Extend.wellFormed_iff.1 hw).known _ hm).unnamed
      rw [hu, Bool.or_false, List.isEmpty_iff] at hc
      rw [hc] at hm
      cases hm
  · rfl

/-- `formalAgreement`, taken apart. -/
structure FormalParts (st : State σ) (d : FormalReads) (memo : List (String × Option Held)) (entry now : Store)
    (root ver : String) (p : Place) (c : Held) (ty : σ.Ty) : Prop where
  capture : contentIn memo d.capture = some c
  entryTy : st.tyOf (entryVerName root) = some ty
  verTy : st.tyOf ver = some ty
  isEntry : st.isVer (entryVerName root) = true
  isVer : st.isVer ver = true
  parameter : contentIn memo (entryVerName d.parameter) = some c
  held : captureTyped σ ty d.mode entry p c = true
  snapshot : contentValue memo (entryVerName root) = captureContents entry c
  count : ∀ b es ks, c = .range b es ks → ∃ w, contentValue memo ver = some w ∧ w.partCount = es.length
  plain : (∀ b es ks, c ≠ .range b es ks) → observedEach st d memo entry ty (captureContents now c) ≠ [] →
    (contentValue memo ver).isSome = (captureContents now c).isSome ∧
    (contentValue memo ver).all (fun w => inTypeRange σ (.owned w) ty) = true ∧
    (captureContents now c).all (fun w => inTypeRange σ (.owned w) ty) = true
  typed : ∀ ps ∈ observedEach st d memo entry ty (captureContents now c), ∀ part ∈ ps, part.typed = true
  agree : observedEach st d memo entry ty (captureContents now c) =
    observedEach st d memo entry ty (contentValue memo ver)

theorem formalParts_of (hl : StateLaws σ) {st : State σ} {d : FormalReads} {memo : List (String × Option Held)}
    {entry now : Store} {root ver : String} {p : Place}
    (h : formalAgreement st d memo entry now root ver p = true) :
    ∃ c ty, FormalParts st d memo entry now root ver p c ty := by
  unfold formalAgreement at h
  dsimp only at h
  split at h
  · next c ty cur hh hty hcur =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hie, hiv⟩, hsame⟩, hpar⟩, hcap⟩, hsnap⟩, hlen⟩, htyped⟩, hobs⟩ := h
    have hct : ty = cur := hl.same_ty _ _ hsame
    subst hct
    refine ⟨c, ty, hh, hty, hcur, hie, hiv, (sameHeld_eq hpar).symm, hcap, hsnap, ?_, ?_, htyped, hobs⟩
    · rintro b es ks rfl
      dsimp only at hlen
      cases hv : contentValue memo ver with
      | none => rw [hv] at hlen; cases hlen
      | some w =>
        rw [hv] at hlen
        have h1 : (w.partCount == es.length) = true := hlen
        exact ⟨w, rfl, beq_iff_eq.1 h1⟩
    · intro hnr
      cases c with
      | range b es ks => exact absurd rfl (hnr b es ks)
      | ref _ => exact plainClause_iff.1 hlen
      | owned _ => exact plainClause_iff.1 hlen
  · cases h

theorem FormalParts.agreement (hl : StateLaws σ) {st : State σ} {d : FormalReads}
    {memo : List (String × Option Held)} {entry now : Store} {root ver : String} {p : Place} {c : Held} {ty : σ.Ty}
    (F : FormalParts st d memo entry now root ver p c ty) :
    formalAgreement st d memo entry now root ver p = true := by
  unfold formalAgreement
  dsimp only
  rw [F.capture, F.entryTy, F.verTy]
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨F.isEntry, F.isVer⟩, hl.same_ty_refl ty⟩, ?_⟩, F.held⟩, F.snapshot⟩, ?_⟩, F.typed⟩, F.agree⟩
  · rw [F.parameter]
    exact held_same_refl c
  · have hplain := F.plain
    cases hc : c with
    | owned _ =>
      rw [hc] at hplain
      exact plainClause_iff.2 (hplain fun _ _ _ h => nomatch h)
    | ref _ =>
      rw [hc] at hplain
      exact plainClause_iff.2 (hplain fun _ _ _ h => nomatch h)
    | range b es ks =>
      obtain ⟨w, h1, h2⟩ := F.count b es ks hc
      dsimp only
      rw [h1]
      exact beq_iff_eq.2 h2

/-- A captured range has a type with elements. -/
theorem range_of_mode {ty : σ.Ty} {mode : Option RangeMode} {s : Store} {p : Place} {c : Held}
    (h : captureTyped σ ty mode s p c = true) (hm : mode.isSome = true) :
    ∃ b es ks, c = .range b es ks ∧ (σ.element ty).isSome = true := by
  cases c with
  | owned _ => simp [captureTyped] at h
  | ref q =>
    cases mode with
    | none => cases hm
    | some _ => simp [captureTyped] at h
  | range b es ks =>
    refine ⟨b, es, ks, rfl, ?_⟩
    simp only [captureTyped, Bool.and_eq_true] at h
    cases he : σ.element ty with
    | none => rw [he] at h; cases h.2
    | some _ => rfl

theorem projection_mode {st : State σ} {r : String} {d : FormalReads} (h : st.formal? r = some d) :
    (st.projectionOf r).isSome = d.mode.isSome := by
  unfold State.projectionOf
  rw [h]
  cases hm : d.mode <;> simp [hm, guard]

/-! ## The positions of a formal's observations -/

/-- The positions are the same where the parameters' types at entry are, and
their contents wherever they have a type. -/
theorem frozenIndex_typed {st st' : State σ} {memo memo' : List (String × Option Held)} {d : FormalReads}
    (entry : Store) (hp : ∀ x ∈ d.params, st.tyOf (entryVerName x) = st'.tyOf (entryVerName x) ∧
      ∀ ty, st.tyOf (entryVerName x) = some ty → contentIn memo (entryVerName x) = contentIn memo' (entryVerName x)) :
    frozenIndex st entry memo d = frozenIndex st' entry memo' d := by
  let τ : RelSetting := { σ.toRelSetting with History := Unit, refValid := fun _ _ => true }
  let arg := fun (t : State σ) (m : List (String × Option Held)) (x : String) =>
    match t.tyOf (entryVerName x), contentIn m (entryVerName x) with
    | some ty, some h => some ({ name := x, root := .binding ([], 0) x, held := h, ty } : RootEntry τ)
    | _, _ => none
  have he : ∀ xs : List String, xs ⊆ d.params → xs.filterMap (arg st memo) = xs.filterMap (arg st' memo') := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro sub
      obtain ⟨ht, hv⟩ := hp x (sub List.mem_cons_self)
      have hx : arg st memo x = arg st' memo' x := by
        cases hc : st.tyOf (entryVerName x) with
        | none => simp only [arg, ← ht, hc]
        | some ty => simp only [arg, ← ht, hc, hv ty hc]
      rw [List.filterMap_cons, List.filterMap_cons, hx, ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))]
  let evaluate := fun (roots : List (RootEntry τ)) (t : Term) =>
    evalInt τ { entry, now := entry, history := (), roots } t
  exact congrArg evaluate (he d.params (fun _ hx => hx))

theorem observedEach_of_index {st st' : State σ} {memo memo' : List (String × Option Held)} {d : FormalReads}
    {entry : Store} (h : frozenIndex st entry memo d = frozenIndex st' entry memo' d) (ty : σ.Ty) (w : Option Owned) :
    observedEach st d memo entry ty w = observedEach st' d memo' entry ty w := by
  simp only [observedEach, h]

theorem inputs_content (a : ArrivalAt σ) (d : FormalReads) {x : String} (hx : x ∈ d.params) :
    contentIn (a.inputs d) (entryVerName x) = (a.place x).bind a.entry.get? := by
  unfold ArrivalAt.inputs
  revert hx
  induction d.params with
  | nil => intro hx; cases hx
  | cons y ys ih =>
    intro hx
    rw [List.map_cons]
    by_cases he : x = y
    · subst he
      exact contentIn_cons_self _ _ _
    · rw [contentIn_cons_ne _ _ fun hn => he (entryVerName_inj hn)]
      exact ih ((List.mem_cons.1 hx).resolve_left he)

theorem has_of_content {v : SValuation} {st : State σ} {x : String} {c : Held}
    (h : contentIn (evalAll σ v st) x = some c) : st.has x = true := by
  cases hh : st.has x with
  | true => rfl
  | false => rw [contentIn_of_not_has hh] at h; cases h

/-- The version at entry of an ordinary root holds what the entry store holds
at the root's place. -/
theorem entry_held {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v) {x ver : String}
    (hm : (x, ver) ∈ st.roots) (hf : st.formal? x = none) (hh : st.has (entryVerName x) = true) :
    contentIn (evalAll σ v st) (entryVerName x) = (a.place x).bind a.entry.get? := by
  obtain ⟨p, hp, hag⟩ := hc.2.2.2.1 (x, ver) hm
  unfold RootAgreement at hag
  rw [hf] at hag
  have hp' : a.place x = some p := hp
  rw [hp']
  exact (hag.2.2 hh).1.symm

/-! ## What the input's state gives of an arrival -/

/-- What the state an arrival came from shares with the entering one: it is
well formed, has the same formals, and gives each root of the entering state a
version of the same type. -/
structure SharesRoots (entering input : State σ) : Prop where
  wf : input.WellFormed = true
  known : input.known = entering.known
  roots : ∀ rv ∈ entering.roots, ∃ ver, (rv.1, ver) ∈ input.roots ∧ input.tyOf ver = entering.tyOf rv.2
  params : ∀ e ∈ entering.known, ∀ x ∈ e.2.parameter :: e.2.params,
    input.tyOf (entryVerName x) = entering.tyOf (entryVerName x)

theorem sharesRoots_of {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v : SValuation} (hw : entering.WellFormed = true) (hn : ∀ s ∈ nexts, s.WellFormed = true)
    (hp : HeaderParts entering h nexts) (ha : HeaderArrival σ entering h nexts input a v) :
    SharesRoots entering input := by
  cases ha with
  | base _ _ _ _ _ _ _ _ _ _ => exact ⟨hw, rfl, fun rv hrv => ⟨rv.2, hrv, rfl⟩, fun _ _ _ _ => rfl⟩
  | next _ _ _ _ _ _ _ hm _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨hn _ hm, hp.known _ hm, hp.roots _ hm, fun e he x hx => (hp.params e he x hx).2.2 _ hm⟩

/-! ## The theorem -/

theorem contentValue_map {memo : List (String × Option Held)} {x : String} {o : Option Owned}
    (h : contentIn memo x = o.map Held.owned) : contentValue memo x = o := by
  unfold contentValue
  rw [h]
  cases o <;> rfl

/-- What the header's own value of a written root is. -/
theorem own_value {entering : State σ} {h : HeaderInfo} {a : ArrivalAt σ} {w : SValuation}
    (hin : ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2) {r ev : String} (hr : r ∈ h.overlayRoots)
    (hev : entering.rootVer r = some ev) :
    w.own (versionName h r) = match entering.formal? r with
      | some d => ((a.capture d).bind (captureContents a.store)).map Held.owned
      | none => (a.place r).bind a.store.get? := by
  refine hin (versionName h r, _) (List.mem_filterMap.2 ⟨r, hr, ?_⟩)
  show (if (entering.rootVer r).isNone = true then none else _) = _
  rw [hev]
  rfl

end Iterations
end StateProof

open StateProof StateProof.Growing StateProof.Iterations
open StateProof.HeaderSummary (versionName)

/-- The versions of a header's state follow an arrival that keeps what the loop
leaves unwritten (`FromFirst`), where its input's state covers it and each
overlaid root's own value is what the store holds. -/
theorem StateProof.Iterations.kept_from (hextends : HeaderExtends) (hobserved : HeaderOverlayObserved)
    {σ : StateSetting} {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a0 a : ArrivalAt σ} {v0 v w : SValuation} (hl : StateLaws σ) (hw : entering.WellFormed = true)
    (hformed : h.formedIn entering nexts = true) (hshare : SharesRoots entering input)
    (hcover : CoversUnder σ input a v) (F : FromFirst entering h a0 v0 a v) (hkeeps : KeepsInputs entering v w)
    (hin : ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2) {r : String × String}
    (hr : r ∈ (headerSummaries entering h).roots) (hs : h.summaries.any (·.1 == r.1) = false) :
    ∃ p, a.place r.1 = some p ∧
      RootAgreement (headerSummaries entering h) (evalAll σ w (headerSummaries entering h))
        a.entry a.store r.1 r.2 p := by
  obtain ⟨_, hwS, _⟩ := hextends σ (fun _ _ => false) hl entering h nexts hw hformed
  have hparts := headerParts_of hl hformed
  have hsub := (header_grows (hparts.avoids "")).nodes
  have hent : ∀ x, entering.has (entryVerName x) = true ∨
      (headerSummaries entering h).has (entryVerName x) = false := by
    intro x
    rw [(header_grows (hparts.avoids x)).has]
    cases entering.has (entryVerName x)
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcont : ∀ y, (entering.has y = true ∨ (headerSummaries entering h).has y = false) →
      contentIn (evalAll σ w (headerSummaries entering h)) y = contentIn (evalAll σ v0 entering) y := by
    intro y hy
    rw [content_cases w hw hwS hsub hy]
    cases hh : entering.has y with
    | false => rw [contentIn_of_not_has hh, contentIn_of_not_has hh]
    | true =>
      obtain ⟨n, hn, rfl⟩ := node_of_has hh
      exact ((F.inputs n hn).trans (hkeeps n hn)).symm
  have hvalue : ∀ y, (entering.has y = true ∨ (headerSummaries entering h).has y = false) →
      contentValue (evalAll σ w (headerSummaries entering h)) y = contentValue (evalAll σ v0 entering) y := by
    intro y hy
    unfold contentValue
    rw [hcont y hy]
  have hknown : (headerSummaries entering h).known = entering.known :=
    headerSummaries_keeps State.known Extend.addNode_known
      (fun st id c s src => addFact_known st id c s src) (fun _ _ _ => rfl) entering h
  have hformalS : (headerSummaries entering h).formal? r.1 = entering.formal? r.1 := by
    rw [formal?_known hwS, formal?_known hw, hknown]
  have hformalI : ∀ x, input.formal? x = entering.formal? x := by
    intro x
    rw [formal?_known hshare.wf, formal?_known hw, hshare.known]
  -- The version the entering state gives the root, and how the header's reads it.
  obtain ⟨ev, hev, hcase⟩ : ∃ ev, (r.1, ev) ∈ entering.roots ∧
      ((r.2 = ev ∧ patterns h r.1 = []) ∨ (r.2 = versionName h r.1 ∧ r.1 ∈ h.overlayRoots ∧
        entering.rootVer r.1 = some ev ∧ ∃ ty, entering.tyOf ev = some ty ∧
        (⟨versionName h r.1, .ver (.header ev (patterns h r.1) (entering.projectionOf r.1).isSome), ty⟩ : SNode σ) ∈
          (headerSummaries entering h).nodes)) := by
    rcases root_cases hw hparts hr hs with ⟨h1, h2⟩ | ⟨h1, ev, ty, h2, h3, h4, h5⟩
    · exact ⟨r.2, h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨ev, mem_of_lookup _ h2, Or.inr ⟨h4, h1, h2, ty, h3, h5⟩⟩
  have hevHas : entering.has ev = true := has_of_isVer ((Extend.wellFormed_iff.1 hw).rootsVer _ hev)
  obtain ⟨ty, hty⟩ := tyOf_of_has hevHas
  obtain ⟨p, hp, hag⟩ := F.covers.2.2.2.1 (r.1, ev) hev
  have hp0 : a0.place r.1 = some p := hp
  have hpa : a.place r.1 = some p := (F.place r.1 ⟨ev, hev⟩).trans hp0
  obtain ⟨ver', hver', htyI⟩ := hshare.roots _ hev
  obtain ⟨p', hp', hagI⟩ := hcover.2.2.2.1 _ hver'
  have hpp : p' = p := Option.some.inj (hp'.symm.trans hpa)
  subst hpp
  dsimp only at hag hagI
  have hrTy : (headerSummaries entering h).tyOf r.2 = some ty := by
    rcases hcase with ⟨he, _⟩ | ⟨he, _, _, ty', ht', hn⟩
    · rw [he, tyOf_cases hw hwS hsub (Or.inl hevHas)]
      exact hty
    · rw [he]
      exact ((tyOf_of_mem (wf_parts hwS).1 hn).trans ht'.symm).trans hty
  have hempty : patterns h r.1 = [] → h.replacesBinding r.1 = false := by
    intro he
    cases hb : h.replacesBinding r.1 with
    | false => rfl
    | true =>
      have h1 := nil_mem_of_replaced hs hb
      rw [he] at h1
      cases h1
  have hplain : ¬ (patterns h r.1).any (·.whole) = true → h.replacesBinding r.1 = false := by
    intro he
    cases hb : h.replacesBinding r.1 with
    | false => rfl
    | true => exact absurd (List.any_eq_true.2 ⟨{ path := [] }, nil_mem_of_replaced hs hb, rfl⟩) he
  have hfst : patterns h r.1 = [] → ∀ o o', over entering h r.1 ty o o' = o := by
    intro he o o'
    unfold over
    rw [he]
    rfl
  refine ⟨p', hpa, ?_⟩
  cases hfm : entering.formal? r.1 with
  | none =>
    unfold RootAgreement at hag hagI ⊢
    rw [hfm] at hag
    rw [hformalI, hfm] at hagI
    rw [hformalS, hfm]
    dsimp only at hag hagI ⊢
    have hkept := F.owned _ hev hs hfm p' ty hp0 hty
    have hnow : a.store.get? p' = contentIn (evalAll σ w (headerSummaries entering h)) r.2 := by
      rcases hcase with ⟨he, hpat⟩ | ⟨he, hover, hrv, ty', ht', hn⟩
      · rw [he, hcont ev (Or.inl hevHas), ← hag.1]
        exact (hkept.eq (hempty hpat) (hfst hpat)).symm
      · have hown : w.own (versionName h r.1) = a.store.get? p' := by
          rw [own_value hin hover hrv, hfm]
          simp only [hpa, Option.bind_some]
        rw [he]
        by_cases hany : (patterns h r.1).any (·.whole) = true
        · rw [header_own hwS w hn hany, hown]
        · have h0c : contentIn (evalAll σ w (headerSummaries entering h)) ev = a0.store.get? p' := by
            rw [hcont ev (Or.inl hevHas), hag.1]
          -- Where a content is no owned one, the loop kept it.
          have hsame : (∀ o, a0.store.get? p' ≠ some (.owned o)) ∨ (∀ x, a.store.get? p' ≠ some (.owned x)) →
              a0.store.get? p' = a.store.get? p' := by
            intro hno
            rcases hkept.1 with h1 | h1 | ⟨o, x, h1, h2⟩
            · exact h1
            · rw [hplain hany] at h1
              cases h1
            · rcases hno with hno | hno
              · exact absurd h1 (hno o)
              · exact absurd h2 (hno x)
          cases hc : contentValue (evalAll σ w (headerSummaries entering h)) ev with
          | none =>
            rw [header_entering hwS w hn hany (Or.inl hc), h0c]
            refine (hsame (Or.inl fun o h1 => ?_)).symm
            rw [contentValue_of (h0c.trans h1)] at hc
            cases hc
          | some o =>
            by_cases hx : ∃ x, a.store.get? p' = some (.owned x)
            · obtain ⟨x, hx⟩ := hx
              have h0 : a0.store.get? p' = some (.owned o) := by
                rw [hag.1]
                rw [hvalue ev (Or.inl hevHas)] at hc
                exact contentValue_some hc
              have h1 := hkept.2 o x h0 hx o (headerOverlay_self _ o ty _)
              rw [header_over hwS w hn hany hc
                ((tyOf_cases hw hwS hsub (Or.inl hevHas)).trans hty) (hown.trans hx), hx]
              exact congrArg (fun z => some (Held.owned z)) h1.symm
            · rw [header_entering hwS w hn hany (Or.inr fun x hx' => hx ⟨x, hown.symm.trans hx'⟩), h0c]
              exact (hsame (Or.inr fun x hx' => hx ⟨x, hx'⟩)).symm
    refine ⟨hnow, fun g ty' hg hty' => ?_, fun hh => ?_⟩
    · rw [hrTy] at hty'
      exact hagI.2.1 g ty' hg (htyI.trans (hty.trans hty'))
    · have hhe : entering.has (entryVerName r.1) = true := by
        rcases hent r.1 with h1 | h1
        · exact h1
        · rw [h1] at hh; cases hh
      obtain ⟨h1, h2⟩ := hag.2.2 hhe
      rw [F.entry, hcont _ (Or.inl hhe), tyOf_cases hw hwS hsub (Or.inl hhe)]
      exact ⟨h1, h2⟩
  | some d =>
    unfold RootAgreement at hag hagI ⊢
    rw [hfm] at hag
    rw [hformalI, hfm] at hagI
    rw [hformalS, hfm]
    dsimp only at hag hagI ⊢
    have hmem := known_of_formal hfm
    have hpar := hparts.params _ hmem
    obtain ⟨c, ty0, FE⟩ := formalParts_of hl hag
    have hty0 : ty0 = ty := Option.some.inj (FE.verTy.symm.trans hty)
    subst hty0
    obtain ⟨c', tyI, FI⟩ := formalParts_of hl hagI
    have htyI' : tyI = ty0 := Option.some.inj (FI.verTy.symm.trans (htyI.trans hty))
    subst htyI'
    -- The capture is the parameter's at entry, in both states and in the arrival.
    have hentE : ∀ x ∈ d.parameter :: d.params, entering.has (entryVerName x) = true →
        contentIn (evalAll σ v0 entering) (entryVerName x) = (a0.place x).bind a0.entry.get? := by
      intro x hx hh
      obtain ⟨⟨ver, hm⟩, hf, _⟩ := hpar x hx
      exact entry_held F.covers hm hf hh
    have hentI : ∀ x ∈ d.parameter :: d.params, input.has (entryVerName x) = true →
        contentIn (evalAll σ v input) (entryVerName x) = (a0.place x).bind a0.entry.get? := by
      intro x hx hh
      obtain ⟨⟨ver, hm⟩, hf, _⟩ := hpar x hx
      obtain ⟨ver'', hm', _⟩ := hshare.roots _ hm
      rw [entry_held hcover hm' ((hformalI x).trans hf) hh, F.place x ⟨ver, hm⟩, F.entry]
    have hcap0 : a0.capture d = some c :=
      (hentE _ List.mem_cons_self (has_of_content FE.parameter)).symm.trans FE.parameter
    have hcc : c' = c := by
      have h1 := (hentI _ List.mem_cons_self (has_of_content FI.parameter)).symm.trans FI.parameter
      exact Option.some.inj (h1.symm.trans hcap0)
    subst hcc
    have hiE : frozenIndex entering a0.entry (evalAll σ v0 entering) d =
        frozenIndex entering a0.entry (a0.inputs d) d :=
      frozenIndex_typed _ fun x hx => ⟨rfl, fun _ ht =>
        (hentE x (List.mem_cons_of_mem _ hx) (has_of_tyOf ht)).trans (inputs_content a0 d hx).symm⟩
    have hiS : frozenIndex (headerSummaries entering h) a0.entry (evalAll σ w (headerSummaries entering h)) d =
        frozenIndex entering a0.entry (a0.inputs d) d :=
      (frozenIndex_typed _ fun x _ => ⟨tyOf_cases hw hwS hsub (hent x), fun _ _ => hcont _ (hent x)⟩).trans hiE
    have hiI : frozenIndex input a0.entry (evalAll σ v input) d = frozenIndex entering a0.entry (a0.inputs d) d :=
      frozenIndex_typed _ fun x hx => ⟨hshare.params _ hmem x (List.mem_cons_of_mem _ hx), fun _ ht =>
        (hentI x (List.mem_cons_of_mem _ hx) (has_of_tyOf ht)).trans (inputs_content a0 d hx).symm⟩
    have hagree0 : seen entering a0 d tyI (captureContents a0.store c') =
        seen entering a0 d tyI (contentValue (evalAll σ v0 entering) ev) := by
      have h1 := FE.agree
      rw [observedEach_of_index hiE, observedEach_of_index hiE] at h1
      exact h1
    have hkept := F.formal _ hev hs d hfm p' tyI c' hp0 hty hcap0
    have hver : (headerSummaries entering h).isVer r.2 = true := by
      rcases hcase with ⟨he, _⟩ | ⟨he, _, _, _, _, hn⟩
      · rw [he, isVer_cases hw hwS hsub (Or.inl hevHas)]
        exact FE.isVer
      · rw [he]
        exact Extend.isVer_iff.2 ⟨_, _, node?_of_mem (wf_parts hwS).1 hn, rfl⟩
    have hentHas : entering.has (entryVerName r.1) = true := has_of_tyOf FE.entryTy
    have hcapHas : entering.has d.capture = true := has_of_content FE.capture
    rw [F.entry] at FI
    have hactual : (∀ b es ks, c' ≠ .range b es ks) → seen entering a0 d tyI (captureContents a.store c') ≠ [] →
        (captureContents a.store c').all (fun w => inTypeRange σ (.owned w) tyI) = true := fun hnr hne =>
      (FI.plain hnr fun h0 => hne ((observedEach_of_index hiI _ _).symm.trans h0)).2.2
    have hfirst := fun (hnr : ∀ b es ks, c' ≠ .range b es ks)
        (hne : seen entering a0 d tyI (captureContents a.store c') ≠ []) =>
      FE.plain hnr fun h0 => hne (observedEach_nil ((observedEach_of_index hiE _ _).symm.trans h0))
    have hcurrent : seen entering a0 d tyI (captureContents a.store c') =
          seen entering a0 d tyI (contentValue (evalAll σ w (headerSummaries entering h)) r.2) ∧
        (∀ b es ks, c' = .range b es ks → ∃ x, contentValue (evalAll σ w (headerSummaries entering h)) r.2 = some x ∧
          x.partCount = es.length) ∧
        ((∀ b es ks, c' ≠ .range b es ks) → seen entering a0 d tyI (captureContents a.store c') ≠ [] →
          (contentValue (evalAll σ w (headerSummaries entering h)) r.2).isSome =
            (captureContents a.store c').isSome ∧
          (contentValue (evalAll σ w (headerSummaries entering h)) r.2).all
            (fun w => inTypeRange σ (.owned w) tyI) = true ∧
          (captureContents a.store c').all (fun w => inTypeRange σ (.owned w) tyI) = true) := by
      have hnowCount : ∀ b es ks, c' = .range b es ks → ∃ x, captureContents a.store c' = some x ∧
          x.partCount = es.length := by
        rintro b es ks rfl
        exact ⟨_, rfl, projectSlots_length a.store es⟩
      rcases hcase with ⟨he, hpat⟩ | ⟨he, hover, hrv, ty', ht', hn⟩
      · rw [he, hvalue ev (Or.inl hevHas)]
        refine ⟨(hkept.eq (hempty hpat) (hfst hpat) (seen_nil entering a0 d tyI)).symm.trans hagree0, FE.count, fun hnr hne => ?_⟩
        have hpresent : (captureContents a0.store c').isSome = (captureContents a.store c').isSome := by
          rcases hkept.1 with h1 | h1 | h1
          · exact h1
          · rw [hempty hpat] at h1; cases h1
          · exact absurd h1 hne
        obtain ⟨h1, h2, _⟩ := hfirst hnr hne
        exact ⟨h1.trans hpresent, h2, hactual hnr hne⟩
      · have hown : w.own (versionName h r.1) = (captureContents a.store c').map Held.owned := by
          have hcapA : a.capture d = some c' := by
            rw [← hcap0]
            exact capture_of_places (F.place _ (hpar _ List.mem_cons_self).1) F.entry
          rw [own_value hin hover hrv, hfm]
          simp only [hcapA, Option.bind_some]
        rw [he]
        by_cases hany : (patterns h r.1).any (·.whole) = true
        · rw [contentValue_map ((header_own hwS w hn hany).trans hown)]
          exact ⟨rfl, hnowCount, fun hnr hne => ⟨rfl, hactual hnr hne, hactual hnr hne⟩⟩
        · by_cases hsee : seen entering a0 d tyI (captureContents a.store c') = [] ∧ ∀ b es ks, c' ≠ .range b es ks
          · exact ⟨hsee.1.trans (seen_nil entering a0 d tyI _ _ hsee.1).symm,
              fun b es ks he' => absurd he' (hsee.2 b es ks), fun _ hne => absurd hsee.1 hne⟩
          have hpresent : (captureContents a0.store c').isSome = (captureContents a.store c').isSome := by
            rcases hkept.1 with h1 | h1 | h1
            · exact h1
            · rw [hplain hany] at h1; cases h1
            · refine Classical.byContradiction fun hdiffers => hsee ⟨h1, fun b es ks he' => hdiffers ?_⟩
              rw [he']
              rfl
          cases hc : contentValue (evalAll σ w (headerSummaries entering h)) ev with
          | none =>
            have hc0 : contentValue (evalAll σ v0 entering) ev = none := by
              rw [← hvalue ev (Or.inl hevHas)]
              exact hc
            have hval : contentValue (evalAll σ w (headerSummaries entering h)) (versionName h r.1) = none := by
              have h1 := header_entering hwS w hn hany (Or.inl hc)
              unfold contentValue at hc ⊢
              rw [h1]
              exact hc
            have hnr : ∀ b es ks, c' ≠ .range b es ks := by
              intro b es ks he'
              obtain ⟨o1, h1, _⟩ := FE.count b es ks he'
              rw [hc0] at h1
              cases h1
            rw [hval]
            cases hx : captureContents a.store c' with
            | none => exact ⟨rfl, fun b es ks he' => absurd he' (hnr b es ks), fun _ _ => ⟨rfl, rfl, rfl⟩⟩
            | some x =>
              -- The entering state observes nothing of a content it does not have.
              have hnil : seen entering a0 d tyI (some x) = [] := by
                refine Classical.byContradiction fun hne => ?_
                obtain ⟨h1, _⟩ := hfirst hnr (by rw [hx]; exact hne)
                rw [hc0, hpresent, hx] at h1
                cases h1
              refine ⟨?_, fun b es ks he' => absurd he' (hnr b es ks), fun _ hne => absurd hnil hne⟩
              rw [hnil]
              exact (observedEach_nil hnil).symm
          | some o =>
            have hc0 : contentValue (evalAll σ v0 entering) ev = some o := by
              rw [← hvalue ev (Or.inl hevHas)]
              exact hc
            cases hx : captureContents a.store c' with
            | none =>
              have hno : ∀ x, w.own (versionName h r.1) ≠ some (.owned x) := by
                intro x hx'
                simp [hown, hx] at hx'
              have hval : contentValue (evalAll σ w (headerSummaries entering h)) (versionName h r.1) = some o := by
                have h1 := header_entering hwS w hn hany (Or.inr hno)
                unfold contentValue at hc ⊢
                rw [h1]
                exact hc
              have h0 : captureContents a0.store c' = none := by
                rw [hx] at hpresent
                exact Option.not_isSome_iff_eq_none.1 (by rw [hpresent]; exact Bool.false_ne_true)
              rw [h0, hc0] at hagree0
              rw [hval]
              refine ⟨hagree0, fun b es ks he' => ?_, fun hnr hne => ?_⟩
              · obtain ⟨x, h1, _⟩ := hnowCount b es ks he'
                rw [hx] at h1
                cases h1
              · obtain ⟨h1, _⟩ := hfirst hnr (by rw [hx]; exact hne)
                rw [hc0, h0] at h1
                cases h1
            | some x =>
              rw [hx] at hpresent
              obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.1 hpresent
              have hmode : d.mode.isSome = true → (σ.element tyI).isSome = true ∧ o.partCount = x0.partCount := by
                intro hm
                obtain ⟨b, es, ks, hr', hel⟩ := range_of_mode FE.held hm
                obtain ⟨o1, h1, h2⟩ := FE.count b es ks hr'
                rw [hc0] at h1
                cases h1
                refine ⟨hel, h2.trans ?_⟩
                rw [hr'] at hx0
                have h3 : projectRange a0.store es = x0 := Option.some.inj hx0
                rw [← h3]
                exact (projectSlots_length a0.store es).symm
              rw [hx0, hc0] at hagree0
              have hbase : seen entering a0 d tyI (some (over entering h r.1 tyI o x0)) =
                  seen entering a0 d tyI (some x0) := by
                unfold over
                rw [projection_mode hfm]
                exact hobserved σ entering d (a0.inputs d) a0.entry tyI o x0 (patterns h r.1) hl hmode hagree0.symm
              have hstep := hkept.2 x0 x hx0 hx o hbase
              have hval : contentValue (evalAll σ w (headerSummaries entering h)) (versionName h r.1) =
                  some (over entering h r.1 tyI o x) :=
                contentValue_of (header_over hwS w hn hany hc
                  ((tyOf_cases hw hwS hsub (Or.inl hevHas)).trans hty) (hown.trans (by simp only [hx, Option.map_some])))
              rw [hval]
              refine ⟨hstep.symm, fun b es ks he' => ⟨_, rfl, ?_⟩, fun hnr hne => ?_⟩
              case refine_2 =>
                have h1 := hactual hnr (by rw [hx]; exact hne)
                obtain ⟨_, h2, _⟩ := hfirst hnr (by rw [hx]; exact hne)
                rw [hx] at h1
                rw [hc0] at h2
                exact ⟨rfl, headerOverlay_inRange _ x tyI h1 _ o h2, h1⟩
              obtain ⟨o1, h1, h2⟩ := FE.count b es ks he'
              rw [hc0] at h1
              cases h1
              obtain ⟨x1, h3, h4⟩ := hnowCount b es ks he'
              rw [hx] at h3
              cases h3
              exact headerOverlay_count _ x tyI h4 _ o h2
    rw [F.entry]
    refine FormalParts.agreement hl (c := c') (ty := tyI) ⟨?_, ?_, hrTy, ?_, hver, ?_, FE.held, ?_, hcurrent.2.1,
      fun hnr hne => hcurrent.2.2 hnr fun h0 => hne ((observedEach_of_index hiS _ _).trans h0), ?_, ?_⟩
    · rw [hcont _ (Or.inl hcapHas)]
      exact FE.capture
    · rw [tyOf_cases hw hwS hsub (Or.inl hentHas)]
      exact FE.entryTy
    · rw [isVer_cases hw hwS hsub (Or.inl hentHas)]
      exact FE.isEntry
    · rw [hcont _ (hent _)]
      exact FE.parameter
    · rw [hvalue _ (Or.inl hentHas)]
      exact FE.snapshot
    · have h1 := FI.typed
      rw [observedEach_of_index hiI] at h1
      rw [observedEach_of_index hiS]
      exact h1
    · rw [observedEach_of_index hiS, observedEach_of_index hiS]
      exact hcurrent.1

/-- STATE-5's header versions agree with every arrival at the header. -/
theorem headerIterationsKept_of (hextends : HeaderExtends) (hobserved : HeaderOverlayObserved) :
    HeaderIterationsKept := by
  intro σ entering h nexts input a v w ha hin r hr hs
  obtain ⟨hl, hw, hnexts, hformed, harr⟩ := ha
  have hparts := headerParts_of hl hformed
  obtain ⟨a0, v0, F⟩ := fromFirst (fun e he x hx => (hparts.params e he x hx).1) harr
  exact kept_from hextends hobserved hl hw hformed (sharesRoots_of hw hnexts hparts harr) (headerArrival_covers harr) F
    hin.1 hin.2.2.2 hr hs

theorem headerIterationsKept : HeaderIterationsKept := headerIterationsKept_of headerExtends headerOverlayObserved

end Kernel
