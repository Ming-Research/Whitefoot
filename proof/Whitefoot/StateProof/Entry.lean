import Whitefoot.StateProof.Basics

/-!
# Piece 5 of part L8's proofs: a function's entry (#898)

`entryCovered_of` proves `EntryCovered` from `TransfersExtend`,
`ReadMapMeans` and `ValuesForCovered`, as the premises of an implication.
It reads the lemmas of `StateProof/Basics.lean` directly.
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what it proves and what it may take.

- The entry state is its roots (`entryRoots`), the reads `valuesFor` makes of
  the names its clauses read, and then a fact for each clause: each
  requirement, and each type invariant REL-3 gives the entry as a
  requirement, its binder replaced by the parameter (`stateAtEntry_eq`).
- Each fact the clauses add holds in the frame of the state's values: the
  clause holds in the entry frame (`EntryArrival`), so in the point frame of
  the roots, which has the same root at each name (`holds_point_of_entry`),
  and `ReadMapMeans` carries it to the rewritten clause under the agreement
  `ValuesForCovered` gives. Adding such a fact keeps the state covering
  (`addMapped_covers`, `foldl_covers`).
- The inputs `valuesFor` allocates are fresh (`TransfersExtend`), so the
  valuation can supply them (`prepare_inputs`).
-/

namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## The entry state's parts -/

/-- The type invariants the entry state adds, as `stateAtEntry` gives them. -/
def entryInvariants (σ : StateSetting) (sig : EntrySig σ) : List Stated :=
  let ctx := { sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) }
  let invs := (invariantPositions σ.toRelSetting sig.ctx).filter (·.2.2 == .requirement)
  invs.filterMap fun (x, c, _) =>
    let (binder, s) := σ.carriedClause c
    let isRef := sig.params.any fun (y, _, r) => y == x && r
    let s := s.substMany [(binder, if isRef then Term.deref (.name x) else .name x)]
    if (statedFailure σ.toRelSetting ctx .requirement s).isNone then some s else none

/-- The clauses the entry state adds as facts. -/
def entryClauses (σ : StateSetting) (sig : EntrySig σ) : List Stated :=
  sig.contract.requires ++ entryInvariants σ sig

/-- The reads the entry state requests. -/
def entryUses (σ : StateSetting) (sig : EntrySig σ) : List ReadUse :=
  (entryClauses σ sig).flatMap Stated.readUses

/-- The names the entry state maps. -/
def entryNames (σ : StateSetting) (sig : EntrySig σ) : List String :=
  ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups

theorem stateAtEntry_eq (sig : EntrySig σ) :
    stateAtEntry σ sig =
      (entryInvariants σ sig).zipIdx.foldl (fun st (s, i) =>
        st.addMapped s!"entry invariant {i}" s
          ((entryRoots σ sig).valuesFor (entryNames σ sig) (entryRoots σ sig).rootVer
            (some (entryUses σ sig))).2 .entry)
        (sig.contract.requires.zipIdx.foldl (fun st (s, i) =>
          st.addMapped s!"entry requirement {i}" s
            ((entryRoots σ sig).valuesFor (entryNames σ sig) (entryRoots σ sig).rootVer
              (some (entryUses σ sig))).2 .entry)
          ((entryRoots σ sig).valuesFor (entryNames σ sig) (entryRoots σ sig).rootVer
            (some (entryUses σ sig))).1) := rfl

/-! ## Lists -/

theorem fst_mem_of_zipIdx {α : Type} : ∀ (l : List α) (k : Nat) (x : α × Nat), x ∈ l.zipIdx k → x.1 ∈ l
  | [], _, _, h => by simp at h
  | a :: l, k, x, h => by
    rw [List.zipIdx_cons] at h
    rcases List.mem_cons.1 h with h | h
    · subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fst_mem_of_zipIdx l (k + 1) x h)

/-- A parameter's flag is the one `any` finds by its name, where the names
are distinct. -/
theorem any_ref_eq {σ' : StateSetting} (ps : List (String × σ'.Ty × Bool)) (x : String) (ty : σ'.Ty)
    (r : Bool) (hn : (ps.map (·.1)).Nodup) (h : (x, ty, r) ∈ ps) (f : String × σ'.Ty × Bool → Bool)
    (hf : ∀ y t r', f (y, t, r') = (y == x && r')) : ps.any f = r := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨y, ty', r'⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.any_cons, hf]
    rcases List.mem_cons.1 h with h | h
    · have hyx : y = x := (Prod.mk.inj h).1
      have hr : r' = r := (Prod.mk.inj (Prod.mk.inj h).2).2
      have hrest : ps.any f = false := by
        rw [List.any_eq_false]
        intro p hp hx
        obtain ⟨z, tz, rz⟩ := p
        rw [hf] at hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        exact hn.1 (List.mem_map.2 ⟨(z, tz, rz), hp, hx.1.trans hyx.symm⟩)
      rw [hrest, hyx, hr]
      simp
    · have hne : (y == x) = false := by
        rw [beq_eq_false_iff_ne]
        intro hyx
        apply hn.1
        rw [hyx]
        exact List.mem_map.2 ⟨(x, ty, r), h, rfl⟩
      rw [hne, Bool.false_and, Bool.false_or]
      exact ih hn.2 h

/-! ## Coverage as facts are added -/

/-- A rewritten clause comes from a scoped one. -/
theorem scoped_of_checked {m : ReadMap} {s body : Stated} {avoid : List String}
    (h : s.checkedValues σ m avoid = some body) : s.scoped = true := by
  unfold Stated.checkedValues at h
  cases hs : s.scoped
  · simp [hs, guard] at h
  · rfl

/-- Adding a fact that holds in the frame of a state's values keeps the state
covering the arrival; only its facts change. -/
theorem addFact_covers {t : State σ} {a : ArrivalAt σ} {v : SValuation} (F : List Fact)
    (id : String) (s : Stated) (src : FactSource) (hsrc : src ≠ .type)
    (hs : Holds σ.toRelSetting (frameOf σ t (evalAll σ v t) a.entry a.store a.history) s)
    (hc : CoversUnder σ { t with facts := F } a v) :
    ∃ F', ({ t with facts := F } : State σ).addFact id [] s src = { t with facts := F' } ∧
      CoversUnder σ { t with facts := F' } a v := by
  unfold State.addFact
  split
  · exact ⟨F, rfl, hc⟩
  · refine ⟨F ++ [{ id, cond := [], stated := s, source := src, route := none }], rfl, ?_⟩
    obtain ⟨ht, hp, hch, hr, hf⟩ := hc
    refine ⟨ht, hp, hch, hr, ?_⟩
    intro fact hm hcond
    rcases List.mem_append.1 hm with h | h
    · exact hf fact h hcond
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨fun _ => hs, fun h => absurd h hsrc⟩

/-- A clause added through the read map keeps the state covering where each
rewriting of it holds in the frame of the state's values. -/
theorem addMapped_covers {t : State σ} {a : ArrivalAt σ} {v : SValuation} {m : ReadMap}
    (F : List Fact) (id : String) (s : Stated)
    (hs : ∀ body, s.checkedValues σ m [] = some body →
      Holds σ.toRelSetting (frameOf σ t (evalAll σ v t) a.entry a.store a.history) body)
    (hc : CoversUnder σ { t with facts := F } a v) :
    (∃ F', ({ t with facts := F } : State σ).addMapped id s m .entry = { t with facts := F' }) ∧
      CoversUnder σ (({ t with facts := F } : State σ).addMapped id s m .entry) a v := by
  have key : ∃ F', ({ t with facts := F } : State σ).addMapped id s m .entry = { t with facts := F' } ∧
      CoversUnder σ { t with facts := F' } a v := by
    unfold State.addMapped
    split
    · rename_i body hb
      unfold State.addRead
      split
      · exact addFact_covers F id body .entry (fun h => by cases h) (hs body hb) hc
      · exact ⟨F, rfl, hc⟩
    · exact ⟨F, rfl, hc⟩
  obtain ⟨F', he, hc'⟩ := key
  refine ⟨⟨F', he⟩, ?_⟩
  rw [he]
  exact hc'

/-- A fold of steps that each keep a state covering, changing only its
facts, keeps it covering. -/
theorem foldl_covers {t : State σ} {a : ArrivalAt σ} {v : SValuation} {α : Type}
    (g : State σ → α → State σ) (P : α → Prop)
    (hg : ∀ st x, P x → (∃ F, st = { t with facts := F }) → CoversUnder σ st a v →
      (∃ F, g st x = { t with facts := F }) ∧ CoversUnder σ (g st x) a v) :
    ∀ (l : List α) (st : State σ), (∀ x ∈ l, P x) → (∃ F, st = { t with facts := F }) →
      CoversUnder σ st a v →
      (∃ F, l.foldl g st = { t with facts := F }) ∧ CoversUnder σ (l.foldl g st) a v
  | [], _, _, hF, hc => ⟨hF, hc⟩
  | x :: l, st, hP, hF, hc => by
    obtain ⟨hF', hc'⟩ := hg st x (hP x List.mem_cons_self) hF hc
    rw [List.foldl_cons]
    exact foldl_covers g P hg l (g st x) (fun y hy => hP y (List.mem_cons_of_mem _ hy)) hF' hc'

/-- The inputs `valuesFor` allocates name no node of the state they are
allocated in. -/
theorem batch_fresh {st : State σ} {m : ReadMap} (f : RelFrame σ.toRelSetting)
    (h : ∀ i ∈ m.inputs, st.has i.name = false) :
    ∀ n ∈ st.nodes, (m.batch σ f).lookup n.name = none := by
  intro n hn
  cases hl : (m.batch σ f).lookup n.name with
  | none => rfl
  | some b =>
    obtain ⟨i, hi, he⟩ := List.mem_map.1 (mem_of_lookup _ hl)
    have hname : i.name = n.name := (Prod.mk.inj he).1
    have hhas : st.has n.name = true := by
      unfold State.has State.node?
      cases hf : st.nodes.find? (·.name == n.name) with
      | none =>
        have hno := List.find?_eq_none.1 hf n hn
        simp at hno
      | some _ => rfl
    have hi' := h i hi
    rw [hname, hhas] at hi'
    cases hi'

/-! ## The clauses -/

/-- A clause that holds in the entry frame holds in the point frame of a
state that has the same root at each name. -/
theorem holds_point_of_entry {sig : EntrySig σ} {a : ArrivalAt σ} {st : State σ} {w : SValuation}
    (hfr : ∀ y, (entryFrame σ sig a).lookup y = (pointFrame σ st w a).lookup y)
    (s : Stated) (hsc : s.scoped = true) (h : Holds σ.toRelSetting (entryFrame σ sig a) s) :
    Holds σ.toRelSetting (pointFrame σ st w a) s := by
  have hag := statedAgree_of_names (pointFrame σ st w a).roots (entryFrame σ sig a) s hsc
    (fun y _ => hfr y)
  exact (holds_roots _ _ s hag).1 h

/-- Each clause the entry state adds is formed as a requirement and holds in
the entry frame. -/
theorem entryClauses_hold {sig : EntrySig σ} {a : ArrivalAt σ} (ha : EntryArrival σ sig a) :
    ∀ s ∈ entryClauses σ sig, (∃ ctx, MapSource σ.toRelSetting ctx .requirement s) ∧
      Holds σ.toRelSetting (entryFrame σ sig a) s := by
  obtain ⟨hf, -, -, -, -, hreq, hinv⟩ := ha
  unfold EntrySig.formed at hf
  simp only [Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, -⟩, hD⟩, -⟩, -⟩, -⟩, -⟩ := hf
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · refine ⟨⟨_, Or.inl ?_⟩, hreq s hs⟩
    exact Option.isNone_iff_eq_none.1 (hA s hs)
  · unfold entryInvariants at hs
    dsimp only at hs
    obtain ⟨⟨x, c, k⟩, hm, he⟩ := List.mem_filterMap.1 hs
    obtain ⟨hm, hk⟩ := List.mem_filter.1 hm
    have hk' : k = .requirement := beq_iff_eq.1 hk
    subst hk'
    dsimp only at he
    split at he
    · rename_i hform
      cases he
      refine ⟨⟨_, Or.inl (Option.isNone_iff_eq_none.1 hform)⟩, ?_⟩
      have hc := hB (x, c, .requirement) hm
      simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true] at hc
      obtain ⟨⟨y, ty, r⟩, hy, hyx⟩ := hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hyx
      obtain ⟨hyx, -⟩ := hyx
      rw [hyx] at hy
      have hnd : (sig.params.map (·.1)).Nodup := by
        have h' := hD
        try simp only [decide_eq_true_eq] at h'
        exact (List.nodup_append.1 h').1
      rw [any_ref_eq sig.params x ty r hnd hy]
      · exact hinv x c hm ty r hy
      · intro _ _ _
        rfl
    · cases he

/-! ## The entry state covers the arrival -/

/-- The entry state covers an entry arrival, given what its roots give the
reads of its clauses. -/
theorem entryCovered_of_roots (hT : TransfersExtend) (hR : ReadMapMeans) (hV : ValuesForCovered)
    {sig : EntrySig σ} {a : ArrivalAt σ} (hl : StateLaws σ) (ha : EntryArrival σ sig a)
    (hwf : (entryRoots σ sig).WellFormed = true)
    (hev : ∀ r ver, (entryRoots σ sig).rootVer r = some ver →
      ver = entryVerName r ∧ (entryRoots σ sig).isVer ver = true)
    (hap : (entryRoots σ sig).bindingsApart (entryNames σ sig) = true)
    (hh : HeldAt σ (entryRoots σ sig) a (entryNames σ sig))
    (hcov : ∃ v, CoversUnder σ (entryRoots σ sig) a v)
    (hsrc : ∀ w, CoversUnder σ (entryRoots σ sig) a w →
      ReadSources σ (entryRoots σ sig) w a (entryUses σ sig))
    (hfr : ∀ w, CoversUnder σ (entryRoots σ sig) a w → ∀ y,
      (entryFrame σ sig a).lookup y = (pointFrame σ (entryRoots σ sig) w a).lookup y) :
    Covers σ (stateAtEntry σ sig) a := by
  obtain ⟨v, hc⟩ := hcov
  have hTv := (hT σ (fun _ _ => false) hl).2.2.1 (entryRoots σ sig) (entryNames σ sig)
    (entryRoots σ sig).rootVer (some (entryUses σ sig)) hwf (fun r ver h => (hev r ver h).2)
  have hVc := hV σ (entryRoots σ sig) (entryNames σ sig) (entryRoots σ sig).rootVer (entryUses σ sig) a
  rw [stateAtEntry_eq]
  generalize hp : (entryRoots σ sig).valuesFor (entryNames σ sig) (entryRoots σ sig).rootVer
    (some (entryUses σ sig)) = p at hTv hVc ⊢
  obtain ⟨t, m⟩ := p
  dsimp only at hTv hVc ⊢
  obtain ⟨-, -, -, -, hin⟩ := hTv
  have hfresh := batch_fresh (st := entryRoots σ sig) (pointFrame σ (entryRoots σ sig) v a) hin
  obtain ⟨hc1, hown⟩ := prepare_inputs (st := entryRoots σ sig) m hc hfresh
  have hroots : ∀ u ∈ entryUses σ sig, u.root ∈ entryNames σ sig := fun u hu =>
    List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩))
  obtain ⟨hct, -, -, hagree⟩ := hVc _ hl hwf hap hev hroots hc1 hh (hsrc _ hc1) hown
  have hstep : ∀ s ∈ entryClauses σ sig, ∀ body, s.checkedValues σ m [] = some body →
      Holds σ.toRelSetting (frameOf σ t (evalAll σ (v.supply (m.batch σ
        (pointFrame σ (entryRoots σ sig) v a))) t) a.entry a.store a.history) body := by
    intro s hs body hb
    obtain ⟨⟨ctx, hms⟩, hhold⟩ := entryClauses_hold ha s hs
    have hsub : s.readUses ⊆ entryUses σ sig := fun u hu => List.mem_flatMap.2 ⟨s, hs, hu⟩
    exact (hR σ ctx .requirement m s body [] _ _ hl hms hb (hagree s body [] hsub hb)).1
      (holds_point_of_entry (hfr _ hc1) s (scoped_of_checked hb) hhold)
  have hreq := foldl_covers (t := t) (a := a)
    (fun (st : State σ) ((s, i) : Stated × Nat) => st.addMapped s!"entry requirement {i}" s m .entry)
    (fun p : Stated × Nat => p.1 ∈ entryClauses σ sig)
    (fun st x hx hF hc => by
      obtain ⟨s, i⟩ := x
      obtain ⟨F, rfl⟩ := hF
      exact addMapped_covers F _ s (hstep s hx) hc)
    sig.contract.requires.zipIdx t
    (fun x hx => List.mem_append_left _ (fst_mem_of_zipIdx _ _ x hx)) ⟨t.facts, rfl⟩ hct
  obtain ⟨hF, hc2⟩ := hreq
  refine ⟨_, (foldl_covers (t := t) (a := a)
    (fun (st : State σ) ((s, i) : Stated × Nat) => st.addMapped s!"entry invariant {i}" s m .entry)
    (fun p : Stated × Nat => p.1 ∈ entryClauses σ sig)
    (fun st x hx hF hc => by
      obtain ⟨s, i⟩ := x
      obtain ⟨F, rfl⟩ := hF
      exact addMapped_covers F _ s (hstep s hx) hc)
    (entryInvariants σ sig).zipIdx _
    (fun x hx => List.mem_append_right _ (fst_mem_of_zipIdx _ _ x hx)) hF hc2).2⟩

/-! ## The entry's roots -/

theorem entryRoots_wellFormed (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) :
    (entryRoots σ sig).WellFormed = true := by
  sorry

theorem entryRoots_rootVer {sig : EntrySig σ} (hf : sig.formed = true) :
    ∀ r ver, (entryRoots σ sig).rootVer r = some ver →
      ver = entryVerName r ∧ (entryRoots σ sig).isVer ver = true := by
  sorry

theorem entryRoots_apart {sig : EntrySig σ} (hf : sig.formed = true) (xs : List String) :
    (entryRoots σ sig).bindingsApart xs = true := by
  sorry

theorem entryRoots_heldAt (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryArrival σ sig a) (xs : List String) :
    HeldAt σ (entryRoots σ sig) a xs := by
  sorry

theorem entryRoots_covered (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryArrival σ sig a) : ∃ v, CoversUnder σ (entryRoots σ sig) a v := by
  sorry

theorem entryRoots_sources (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryArrival σ sig a) (w : SValuation) (hw : CoversUnder σ (entryRoots σ sig) a w) :
    ReadSources σ (entryRoots σ sig) w a (entryUses σ sig) := by
  sorry

theorem entryRoots_frame (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryArrival σ sig a) (w : SValuation) (hw : CoversUnder σ (entryRoots σ sig) a w) (y : String) :
    (entryFrame σ sig a).lookup y = (pointFrame σ (entryRoots σ sig) w a).lookup y := by
  sorry

/-- Piece 5: the entry state covers every entry arrival. -/
theorem entryCovered_of (hT : TransfersExtend) (hR : ReadMapMeans) (hV : ValuesForCovered) :
    EntryCovered := by
  intro σ sig a hl ha
  exact entryCovered_of_roots hT hR hV hl ha (entryRoots_wellFormed hl ha.1) (entryRoots_rootVer ha.1)
    (entryRoots_apart ha.1 _) (entryRoots_heldAt hl ha _) (entryRoots_covered hl ha)
    (entryRoots_sources hl ha) (entryRoots_frame hl ha)

end StateProof
end Kernel
