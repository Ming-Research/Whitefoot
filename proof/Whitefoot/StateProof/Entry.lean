module

public import Whitefoot.StateProof.Call

/-!
# Piece 5 of part L8's proofs: a function's entry (#898)

`entryCovered_of` proves `EntryCovered` from `TransfersExtend`,
`ReadMapMeans` and `ValuesForCovered`, as the premises of an implication.
It reads the lemmas of `StateProof/Basics.lean`, those on adding facts among
them, directly.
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
  (`addClauses_covers`).
- The inputs `valuesFor` allocates are fresh (`TransfersExtend`), so the
  valuation can supply them (`prepare_inputs`).
- The roots cover the arrival under the valuation that gives each parameter
  what its place holds and each referent root what the parameter's capture
  holds (`entryRoots_covered`); the caller's argument comparison types the
  observations of a referent the signature names (`compared_typed`). The
  reads of the clauses are available by `EntryArrival`, and each reaches its
  referent by the parameter's one path (`entryRoots_sources`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

variable {σ : StateSetting} {check : List ComparedPart → Bool}

/-! ## The entry state's parts -/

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
    · have hyx : y = x := (Prod.mk.inj h).1.symm
      have hr : r' = r := (Prod.mk.inj (Prod.mk.inj h).2).2.symm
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

/-- Where a map over a list succeeds, it does at each element. -/
theorem some_of_mapM {α β : Type} {f : α → Option β} : ∀ (l : List α) {r : List β}, l.mapM f = some r →
    ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, _, h => by simp at h
  | c :: l, r, hr, a, h => by
    rw [List.mapM_cons] at hr
    cases hc : f c with
    | none => simp [hc] at hr
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hc, hl] at hr
      | some bs =>
        rcases List.mem_cons.1 h with h | h
        · exact ⟨b, by rw [h]; exact hc⟩
        · exact some_of_mapM l hl a h

/-- What a computation that succeeds guards holds. -/
theorem of_guard {p : Prop} [Decidable p] {β : Type} {g : Unit → Option β} {b : β}
    (h : (guard p >>= g : Option β) = some b) : p := by
  by_cases hp : p
  · exact hp
  · unfold guard at h
    rw [ite_eq_right hp] at h
    have h' : (none : Option β) = some b := h
    cases h'

theorem two_le_length {α : Type} {a b : α} : ∀ {l : List α}, a ∈ l → b ∈ l → a ≠ b → 2 ≤ l.length
  | [], h, _, _ => by simp at h
  | [c], ha, hb, hne => absurd ((List.mem_singleton.1 ha).trans (List.mem_singleton.1 hb).symm) hne
  | _ :: _ :: _, _, _, _ => by simp

theorem lookup_of_unique {β : Type} {k : String} {b : β} :
    ∀ (l : List (String × β)), (k, b) ∈ l → (∀ e ∈ l, e.1 = k → e.2 = b) → l.lookup k = some b
  | [], h, _ => by simp at h
  | (k', b') :: l, h, hu => by
    rw [List.lookup_cons]
    cases hk : k == k' with
    | true =>
      have hb : b' = b := hu (k', b') List.mem_cons_self (beq_iff_eq.1 hk).symm
      rw [hb]
    | false =>
      rcases List.mem_cons.1 h with h | h
      · rw [(Prod.mk.inj h).1] at hk
        simp at hk
      · exact lookup_of_unique l h (fun e he => hu e (List.mem_cons_of_mem _ he))

/-! ## Coverage as facts are added -/

/-- A rewritten clause comes from a scoped one. -/
theorem scoped_of_checked {m : ReadMap} {s body : Stated} {avoid : List String}
    (h : s.checkedValues σ m avoid = some body) : s.scoped = true := by
  cases hs : s.scoped
  · unfold Stated.checkedValues at h
    rw [hs] at h
    cases h
  · rfl

/-- Clauses added through one read map keep a state covering the arrival
where each rewriting of each holds in the frame of the state's values: only
the state's facts change, by facts of no value's type. -/
theorem addClauses_covers {t : State σ} {a : ArrivalAt σ} {v : SValuation} {m : ReadMap} {src : FactSource}
    (hsrc : src ≠ .type) (name : Nat → String) (l : List Stated)
    (hs : ∀ s ∈ l, ∀ body, s.checkedValues σ m [] = some body →
      Holds σ.toRelSetting (frameOf σ t (evalAll σ v t) a.entry a.store a.history) body)
    (st : State σ) (h : st.nodes = t.nodes ∧ CoversUnder σ st a v) :
    (l.zipIdx.foldl (fun (st : State σ) ((s, i) : Stated × Nat) => st.addMapped (name i) s m src) st).nodes =
        t.nodes ∧
      CoversUnder σ
        (l.zipIdx.foldl (fun (st : State σ) ((s, i) : Stated × Nat) => st.addMapped (name i) s m src) st) a v := by
  refine coversUnder_foldl t _ _ ?_ st h
  intro st x hx h
  obtain ⟨s, i⟩ := x
  obtain ⟨hn, hc⟩ := h
  dsimp only
  refine ⟨(addMapped_nodes_eq _ _ _ _ _ _).trans hn, coversUnder_addMapped hc ?_⟩
  intro body hb _
  rw [frameOf_of_nodes v hn a.entry a.store a.history]
  exact ⟨fun _ => hs s (mem_of_mem_zipIdx hx) body hb, fun h => absurd h hsrc⟩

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

/-- Each clause the entry state adds is formed, a requirement as one and a type
invariant where its type declares it, and holds in the entry frame. -/
theorem entryClauses_hold {sig : EntrySig σ} {a : ArrivalAt σ} (ha : EntryWith σ sig a check) :
    ∀ s ∈ entryClauses σ sig, (∃ ctx, MapSource σ.toRelSetting ctx .requirement s) ∧
      Holds σ.toRelSetting (entryFrame σ sig a) s := by
  obtain ⟨hf, -, -, -, -, hreq, hinv, -⟩ := ha
  unfold EntrySig.formed at hf
  simp only [Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, -⟩, hD⟩, -⟩, -⟩, -⟩, -⟩ := hf
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact ⟨⟨{ sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) },
      Or.inl (Option.isNone_iff_eq_none.1 (hA s hs))⟩, hreq s hs⟩
  · unfold entryInvariants at hs
    obtain ⟨⟨x, c, k⟩, hm, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hm, hk⟩ := List.mem_filter.1 hm
    have hk' : k = .requirement := beq_iff_eq.1 hk
    subst hk'
    have hc := hB (x, c, .requirement) hm
    simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true] at hc
    obtain ⟨⟨y, ty, r⟩, hy, hyx⟩ := hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hyx
    obtain ⟨hyx, hform⟩ := hyx
    rw [hyx] at hy
    have hnd : (sig.params.map (·.1)).Nodup := by
      have h' := hD
      try simp only [decide_eq_true_eq] at h'
      exact (List.nodup_append.1 h').1
    have hlk : (sig.params.map fun (x, ty, _) => (x, ty)).lookup x = some ty := by
      refine lookup_of_unique _ (List.mem_map.2 ⟨(x, ty, r), hy, rfl⟩) ?_
      intro e he hex
      obtain ⟨⟨z, tz, rz⟩, hz, rfl⟩ := List.mem_map.1 he
      exact congrArg (fun q : String × σ.Ty × Bool => q.2.1)
        (eq_of_name (·.1) hnd (a := (z, tz, rz)) (b := (x, ty, r)) hz hy hex)
    dsimp only
    rw [any_ref_eq sig.params x ty r hnd hy]
    · refine ⟨⟨{ sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) }, Or.inr (Or.inr ?_)⟩,
        hinv x c hm ty r hy⟩
      cases r with
      | false =>
        have hform' : carriedFormed σ
            { sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) } ty c = true := hform
        exact ⟨(σ.carriedClause c).1, ty, (σ.carriedClause c).2, .name x,
          Option.isNone_iff_eq_none.1 hform', Or.inl ⟨x, rfl, Or.inl hlk⟩, rfl⟩
      | true =>
        have hform' : (σ.referent ty).any (fun bt => carriedFormed σ
            { sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) } bt c) = true := hform
        cases ht : σ.referent ty with
        | none =>
          rw [ht] at hform'
          cases hform'
        | some bt =>
          rw [ht] at hform'
          have hform'' : carriedFormed σ
              { sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) } bt c = true := hform'
          exact ⟨(σ.carriedClause c).1, bt, (σ.carriedClause c).2, .deref (.name x),
            Option.isNone_iff_eq_none.1 hform'', Or.inr ⟨x, ty, rfl, hlk, ht⟩, rfl⟩
    · intro _ _ _
      rfl

/-! ## The entry state covers the arrival -/

/-- The entry state covers an entry arrival, given what its roots give the
reads of its clauses. -/
theorem entryCovered_at_roots (hT : TransfersExtend) (hR : ReadMapMeans) (hV : ValuesForCovered)
    {sig : EntrySig σ} {a : ArrivalAt σ} (hl : StateLaws σ) (ha : EntryWith σ sig a check)
    (hwf : (entryRoots σ sig).WellFormed = true)
    (hev : ∀ r ver, (entryRoots σ sig).rootVer r = some ver →
      ver = entryVerName r ∧ (entryRoots σ sig).isVer ver = true)
    (hap : (entryRoots σ sig).bindingsApart (entryNames σ sig) = true)
    (hh : HeldAt σ (entryRoots σ sig) a (entryNames σ sig))
    {v : SValuation} (hc : CoversUnder σ (entryRoots σ sig) a v)
    (hsrc : ∀ w, CoversUnder σ (entryRoots σ sig) a w →
      ReadSources σ (entryRoots σ sig) w a (entryUses σ sig))
    (hfr : ∀ w, CoversUnder σ (entryRoots σ sig) a w → ∀ y,
      (entryFrame σ sig a).lookup y = (pointFrame σ (entryRoots σ sig) w a).lookup y) :
    let st := entryRoots σ sig
    let m := (st.valuesFor (entryNames σ sig) st.rootVer (some (entryUses σ sig))).2
    let w := v.supply (m.batch σ (pointFrame σ st v a))
    KeepsInputs st v w ∧ CoversUnder σ st a w ∧
      (∀ x y, (m.batch σ (pointFrame σ st w a)).lookup x = some y → w.own x = y) ∧
      CoversUnder σ (stateAtEntry σ sig) a w := by
  dsimp only
  have hTv := (hT σ (fun _ _ => false) hl).2.2.1 (entryRoots σ sig) (entryNames σ sig)
    (entryRoots σ sig).rootVer (some (entryUses σ sig)) hwf (fun r ver h => (hev r ver h).2)
  have hVc := hV σ (entryRoots σ sig) (entryNames σ sig) (entryRoots σ sig).rootVer (entryUses σ sig) a
  rw [stateAtEntry_eq]
  generalize hp : (entryRoots σ sig).valuesFor (entryNames σ sig) (entryRoots σ sig).rootVer
    (some (entryUses σ sig)) = p at hTv hVc ⊢
  obtain ⟨t, m⟩ := p
  dsimp only at hTv hVc ⊢
  obtain ⟨-, -, -, -, hin⟩ := hTv
  have hfresh := fun n (hn : n ∈ (entryRoots σ sig).nodes) =>
    batch_fresh (pointFrame σ (entryRoots σ sig) v a) hin (has_of_mem hn)
  obtain ⟨hc1, hown⟩ := prepare_inputs (st := entryRoots σ sig) m hc hfresh
  have hroots : ∀ u ∈ entryUses σ sig, u.root ∈ entryNames σ sig := fun u hu =>
    List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩))
  obtain ⟨hct, -, -, hagree⟩ := hVc _ hl hwf hap
    (fun r ver h => ⟨(hev r ver h).1, (hev r ver h).2, fun cur hr => by
      rw [Option.some.inj (h.symm.trans hr)]⟩) hroots hc1 hh (hsrc _ hc1) hown
  have hstep : ∀ s ∈ entryClauses σ sig, ∀ body, s.checkedValues σ m [] = some body →
      Holds σ.toRelSetting (frameOf σ t (evalAll σ (v.supply (m.batch σ
        (pointFrame σ (entryRoots σ sig) v a))) t) a.entry a.store a.history) body := by
    intro s hs body hb
    obtain ⟨⟨ctx, hms⟩, hhold⟩ := entryClauses_hold ha s hs
    have hsub : s.readUses ⊆ entryUses σ sig := fun u hu => List.mem_flatMap.2 ⟨s, hs, hu⟩
    exact (hR σ ctx .requirement m s body [] _ _ hl hms hb (hagree s body [] hsub hb)).1
      (holds_point_of_entry (hfr _ hc1) s (scoped_of_checked hb) hhold)
  have hreq := addClauses_covers (src := .entry) (by decide) (fun i => s!"entry requirement {i}") sig.contract.requires
    (fun s hs => hstep s (List.mem_append_left _ hs)) t ⟨rfl, hct⟩
  refine ⟨?_, hc1, hown, ?_⟩
  · intro n _
    rw [evalAll_supply v _ _ hfresh]
  exact (addClauses_covers (src := .entry) (by decide) (fun i => s!"entry invariant {i}") (entryInvariants σ sig)
    (fun s hs => hstep s (List.mem_append_right _ hs)) _ hreq).2

theorem entryCovered_of_roots (hT : TransfersExtend) (hR : ReadMapMeans) (hV : ValuesForCovered)
    {sig : EntrySig σ} {a : ArrivalAt σ} (hl : StateLaws σ) (ha : EntryWith σ sig a check)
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
  exact ⟨_, (entryCovered_at_roots hT hR hV hl ha hwf hev hap hh hc hsrc hfr).2.2.2⟩

/-! ## Names of the entry's nodes -/

theorem entryVerName_inj {a b : String} (h : entryVerName a = entryVerName b) : a = b := by
  apply String.toList_injective
  have h' := congrArg String.toList h
  simp only [entryVerName, String.toList_append] at h'
  exact List.append_cancel_left h'

theorem amp_inj {a b : String} (h : "&" ++ a = "&" ++ b) : a = b := by
  apply String.toList_injective
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  exact List.append_cancel_left h'

theorem referentName_inj {a b : String} (h : referentName a = referentName b) : a = b := by
  apply String.toList_injective
  have h' := congrArg String.toList h
  simp only [referentName, String.toList_append] at h'
  exact List.append_cancel_right h'

theorem amp_ne_entry (a b : String) : "&" ++ a ≠ entryVerName b := by
  intro h
  have h' := congrArg String.toList h
  simp only [entryVerName, String.toList_append, show "&".toList = ['&'] by decide,
    show "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] by decide, List.cons_append,
    List.nil_append, List.cons.injEq] at h'
  exact absurd h'.1 (by decide)

theorem ne_referentName (a : String) : a ≠ referentName a := by
  intro h
  have h' := congrArg String.length h
  simp [referentName, String.length_append] at h'

/-! ## The entry's roots, one parameter at a time -/

/-- One parameter's step of `entryRoots`. -/
def entryStep (σ : StateSetting) (sig : EntrySig σ) (st : State σ) : String × σ.Ty × Bool → State σ
  | (x, ty, isRef) =>
    if isRef then
      match σ.referent ty with
      | some rty =>
        let r := referentName x
        let st := (st.addNode (entryVerName r) (.ver .base) rty).setRoot r (entryVerName r)
        let d := formalReads σ sig x
        let capture := (d.mode.map Capture.formal).getD .plain
        let st := st.addValue d.capture (.ref [{ cond := [], root := r, ver := entryVerName r, path := [], capture }]) ty
        let st := (st.addNode (entryVerName x) (.ver (.value ("&" ++ x))) ty).setRoot x (entryVerName x)
        { st with names := (x, x) :: st.names, known := (r, d) :: st.known }
      | none => st
    else
      let st := (st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x)
      { st with names := (x, x) :: st.names }

theorem entryRoots_eq (sig : EntrySig σ) : entryRoots σ sig = sig.params.foldl (entryStep σ sig) {} := rfl

/-- The value a reference parameter's reference is. -/
def paramRef (σ : StateSetting) (sig : EntrySig σ) (x : String) : SVal :=
  .ref [{
    cond := [], root := referentName x, ver := entryVerName (referentName x), path := [],
    capture := ((formalReads σ sig x).mode.map Capture.formal).getD .plain }]

/-- The nodes a parameter's step adds, newest first. -/
def paramNodes (σ : StateSetting) (sig : EntrySig σ) : String × σ.Ty × Bool → List (SNode σ)
  | (x, ty, false) => [⟨entryVerName x, .ver .base, ty⟩]
  | (x, ty, true) =>
    match σ.referent ty with
    | some rty => [⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩, ⟨"&" ++ x, .val (paramRef σ sig x), ty⟩,
        ⟨entryVerName (referentName x), .ver .base, rty⟩]
    | none => []

/-- The roots a parameter's step sets, newest first. -/
def paramRoots {σ : StateSetting} : String × σ.Ty × Bool → List (String × String)
  | (x, _, false) => [(x, entryVerName x)]
  | (x, _, true) => [(x, entryVerName x), (referentName x, entryVerName (referentName x))]

/-- The type facts of a value. -/
def TypeFactOf (σ : StateSetting) (value : String) (ty : σ.Ty) (f : Fact) : Prop :=
  f.source = .type ∧ f.cond = [] ∧ f.route = none ∧ f.stated ∈ typeFacts σ value ty

theorem addNode_fresh (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : st.has name = false) :
    st.addNode name k ty = { st with nodes := ⟨name, k, ty⟩ :: st.nodes } := by
  simp [State.addNode, h]

theorem has_cons_node (st rest : State σ) (n : SNode σ) (y : String) (hn : rest.nodes = n :: st.nodes) :
    rest.has y = (n.name == y || st.has y) := by
  simp only [State.has, State.node?, hn, List.find?_cons]
  cases (n.name == y) <;> rfl

/-- Adding a fact changes only the facts. -/
theorem addFact_shape (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) :
    ∃ F, st.addFact id c s src route = { st with facts := F } ∧
      ∀ f ∈ F, f ∈ st.facts ∨ f = { id, cond := c, stated := s, source := src, route } := by
  unfold State.addFact
  split
  · exact ⟨st.facts, rfl, fun f hf => Or.inl hf⟩
  · refine ⟨_, rfl, fun f hf => ?_⟩
    rcases List.mem_append.1 hf with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.1 h)

theorem addTypeFacts_shape (st : State σ) (site value : String) (ty : σ.Ty) :
    ∃ F, st.addTypeFacts site value ty = { st with facts := F } ∧
      ∀ f ∈ F, f ∈ st.facts ∨ TypeFactOf σ value ty f := by
  have key : ∀ (l : List (Stated × Nat)), (∀ p ∈ l, p.1 ∈ typeFacts σ value ty) → ∀ (t : State σ),
      ∃ F, l.foldl (fun (st : State σ) ((s, i) : Stated × Nat) =>
        st.addFact s!"{site}:type{i}" [] s .type) t = { t with facts := F } ∧
        ∀ f ∈ F, f ∈ t.facts ∨ TypeFactOf σ value ty f := by
    intro l
    induction l with
    | nil => intro _ t; exact ⟨t.facts, rfl, fun f hf => Or.inl hf⟩
    | cons p l ih =>
      intro hl t
      obtain ⟨s, i⟩ := p
      obtain ⟨F1, h1, hF1⟩ := addFact_shape t s!"{site}:type{i}" [] s .type none
      obtain ⟨F2, h2, hF2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) { t with facts := F1 }
      refine ⟨F2, ?_, fun f hf => ?_⟩
      · rw [List.foldl_cons]
        show l.foldl _ (t.addFact s!"{site}:type{i}" [] s .type) = _
        rw [h1, h2]
      · rcases hF2 f hf with h | h
        · rcases hF1 f h with h | h
          · exact Or.inl h
          · subst h
            exact Or.inr ⟨rfl, rfl, rfl, hl _ List.mem_cons_self⟩
        · exact Or.inr h
  exact key _ (fun (_, _) hp => mem_of_mem_zipIdx hp) st

theorem addValue_shape (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) (h : st.has name = false) :
    ∃ F, st.addValue name v ty = { st with nodes := ⟨name, .val v, ty⟩ :: st.nodes, facts := F } ∧
      ∀ f ∈ F, f ∈ st.facts ∨ TypeFactOf σ name ty f := by
  unfold State.addValue
  rw [ite_eq_right (by rw [h]; decide), addNode_fresh st name _ ty h]
  exact addTypeFacts_shape _ name name ty

theorem entryStep_val (sig : EntrySig σ) (st : State σ) (x : String) (ty : σ.Ty)
    (h : st.has (entryVerName x) = false) :
    entryStep σ sig st (x, ty, false) = { st with
      nodes := ⟨entryVerName x, .ver .base, ty⟩ :: st.nodes,
      roots := (x, entryVerName x) :: st.roots.filter (·.1 != x),
      names := (x, x) :: st.names } := by
  show { (st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x) with
    names := (x, x) :: ((st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x)).names } = _
  rw [addNode_fresh st _ _ _ h]
  rfl

/-- The tail of a reference parameter's step, after its referent's value. -/
def refTail (st : State σ) (x : String) (ty : σ.Ty) (d : FormalReads) : State σ :=
  let st := (st.addNode (entryVerName x) (.ver (.value ("&" ++ x))) ty).setRoot x (entryVerName x)
  { st with names := (x, x) :: st.names, known := (referentName x, d) :: st.known }

theorem entryStep_ref (sig : EntrySig σ) (st : State σ) (x : String) (ty rty : σ.Ty)
    (hr : σ.referent ty = some rty)
    (h1 : st.has (entryVerName (referentName x)) = false) (h2 : st.has ("&" ++ x) = false)
    (h3 : st.has (entryVerName x) = false) :
    ∃ F, entryStep σ sig st (x, ty, true) = { st with
      nodes := ⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩ :: ⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ ::
        ⟨entryVerName (referentName x), .ver .base, rty⟩ :: st.nodes,
      roots := (x, entryVerName x) :: ((referentName x, entryVerName (referentName x)) ::
        st.roots.filter (·.1 != referentName x)).filter (·.1 != x),
      names := (x, x) :: st.names,
      known := (referentName x, formalReads σ sig x) :: st.known,
      facts := F } ∧ ∀ f ∈ F, f ∈ st.facts ∨ TypeFactOf σ ("&" ++ x) ty f := by
  have e : entryStep σ sig st (x, ty, true) =
      refTail (((st.addNode (entryVerName (referentName x)) (.ver .base) rty).setRoot (referentName x)
        (entryVerName (referentName x))).addValue ("&" ++ x) (paramRef σ sig x) ty) x ty (formalReads σ sig x) := by
    simp only [entryStep, hr, ↓reduceIte]
    try rfl
  let S1 : State σ := { st with
    nodes := ⟨entryVerName (referentName x), .ver .base, rty⟩ :: st.nodes,
    roots := (referentName x, entryVerName (referentName x)) :: st.roots.filter (·.1 != referentName x) }
  have hS1 : (({ st with nodes := ⟨entryVerName (referentName x), .ver .base, rty⟩ :: st.nodes } : State σ).setRoot
      (referentName x) (entryVerName (referentName x))) = S1 := rfl
  have hne1 : (entryVerName (referentName x) == "&" ++ x) = false :=
    beq_eq_false_iff_ne.2 (fun h => amp_ne_entry x _ h.symm)
  have h2' : S1.has ("&" ++ x) = false := by
    rw [has_cons_node st S1 _ _ rfl, hne1, h2]
    rfl
  obtain ⟨F, hv, hF⟩ := addValue_shape S1 ("&" ++ x) (paramRef σ sig x) ty h2'
  have hne2 : ("&" ++ x == entryVerName x) = false := beq_eq_false_iff_ne.2 (amp_ne_entry x x)
  have hne3 : (entryVerName (referentName x) == entryVerName x) = false :=
    beq_eq_false_iff_ne.2 (fun h => ne_referentName x (entryVerName_inj h).symm)
  have h3' : ({ S1 with nodes := ⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ :: S1.nodes, facts := F } : State σ).has
      (entryVerName x) = false := by
    rw [has_cons_node S1 _ _ _ rfl, has_cons_node st S1 _ _ rfl, hne2, hne3, h3]
    rfl
  refine ⟨F, ?_, hF⟩
  rw [e, addNode_fresh st _ _ _ h1, hS1, hv]
  unfold refTail
  rw [addNode_fresh _ _ _ _ h3']
  rfl

/-! ## The shape of the entry's roots -/

/-- What `EntrySig.formed` says of the parameters. -/
theorem params_apart {sig : EntrySig σ} (hf : sig.formed = true) :
    sig.params.Pairwise (fun p q => p.1 ≠ q.1) ∧
    (∀ p ∈ sig.params, ∀ q ∈ sig.params, q.2.2 = true → p.1 ≠ referentName q.1) ∧
    (∀ p ∈ sig.params, (σ.constant p.1).isNone = true ∧ (σ.referent p.2.1).isSome = p.2.2) := by
  unfold EntrySig.formed at hf
  simp only [Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hD⟩, -⟩, hF⟩, -⟩, -⟩ := hf
  have hn := hD
  try simp only [decide_eq_true_eq] at hn
  obtain ⟨h1, -, h3⟩ := List.nodup_append.1 hn
  refine ⟨List.pairwise_map.1 h1, fun p hp q hq hr => ?_, fun p hp => ?_⟩
  · exact h3 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hq, hr⟩))
  · have h := hF p hp
    obtain ⟨x, ty, r⟩ := p
    simp only [beq_iff_eq] at h
    exact h

theorem name_of_paramNodes {sig : EntrySig σ} {q : String × σ.Ty × Bool} {n : SNode σ}
    (h : n ∈ paramNodes σ sig q) :
    n.name = entryVerName q.1 ∨ (q.2.2 = true ∧ (n.name = "&" ++ q.1 ∨ n.name = entryVerName (referentName q.1))) := by
  obtain ⟨x, ty, r⟩ := q
  cases r with
  | false =>
    simp only [paramNodes, List.mem_singleton] at h
    subst h
    exact Or.inl rfl
  | true =>
    simp only [paramNodes] at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> subst h
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
    · simp at h

theorem has_false_of {st : State σ} {y : String} (h : ∀ n ∈ st.nodes, n.name ≠ y) : st.has y = false := by
  unfold State.has State.node?
  rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.find?_eq_none]
  intro n hn
  simpa using h n hn

/-- The entry's roots after some of the parameters. -/
structure EntryShape (σ : StateSetting) (sig : EntrySig σ) (ps : List (String × σ.Ty × Bool)) (st : State σ) : Prop where
  nodes : st.nodes = ps.reverse.flatMap (paramNodes σ sig)
  roots : st.roots = ps.reverse.flatMap paramRoots
  names : st.names = ps.reverse.map fun p => (p.1, p.1)
  known : st.known = (ps.reverse.filter (·.2.2)).map fun p => (referentName p.1, formalReads σ sig p.1)
  aliases : st.aliases = []
  joins : st.joins = []
  carried : st.carried = []
  facts : ∀ f ∈ st.facts, ∃ p ∈ ps, p.2.2 = true ∧ TypeFactOf σ ("&" ++ p.1) p.2.1 f

/-- One parameter's step keeps the shape. -/
theorem entryShape_step (sig : EntrySig σ) (qs : List (String × σ.Ty × Bool)) (p : String × σ.Ty × Bool)
    (st : State σ) (hpw : (qs ++ [p]).Pairwise (fun p q => p.1 ≠ q.1))
    (hx : ∀ a ∈ qs ++ [p], ∀ b ∈ qs ++ [p], b.2.2 = true → a.1 ≠ referentName b.1)
    (hrf : ∀ a ∈ qs ++ [p], (σ.referent a.2.1).isSome = a.2.2) (sh : EntryShape σ sig qs st) :
    EntryShape σ sig (qs ++ [p]) (entryStep σ sig st p) := by
    have hpw' := List.pairwise_append.1 hpw
    have hpq : ∀ q ∈ qs, q.1 ≠ p.1 := fun q hq => hpw'.2.2 q hq p (List.mem_singleton_self _)
    have hpin : p ∈ qs ++ [p] := List.mem_append_right _ (List.mem_singleton_self _)
    have hqin : ∀ q ∈ qs, q ∈ qs ++ [p] := fun q hq => List.mem_append_left _ hq
    have hrev : (qs ++ [p]).reverse = p :: qs.reverse := by simp
    -- every node of `st` comes from a parameter of `qs`
    have hnode : ∀ n ∈ st.nodes, ∃ q ∈ qs, n ∈ paramNodes σ sig q := by
      intro n hn
      rw [sh.nodes] at hn
      obtain ⟨q, hq, hnq⟩ := List.mem_flatMap.1 hn
      exact ⟨q, List.mem_reverse.1 hq, hnq⟩
    have hrootkey : ∀ e ∈ st.roots, ∃ q ∈ qs, e.1 = q.1 ∨ (q.2.2 = true ∧ e.1 = referentName q.1) := by
      intro e he
      rw [sh.roots] at he
      obtain ⟨q, hq, heq⟩ := List.mem_flatMap.1 he
      obtain ⟨x, ty, r⟩ := q
      cases r <;> simp only [paramRoots, List.mem_cons, List.not_mem_nil, or_false] at heq
      · subst heq
        exact ⟨_, List.mem_reverse.1 hq, Or.inl rfl⟩
      · rcases heq with heq | heq <;> subst heq
        · exact ⟨_, List.mem_reverse.1 hq, Or.inl rfl⟩
        · exact ⟨_, List.mem_reverse.1 hq, Or.inr ⟨rfl, rfl⟩⟩
    -- the parameter's own entry version is fresh
    have hfresh_x : st.has (entryVerName p.1) = false := by
      apply has_false_of
      intro n hn heq
      obtain ⟨q, hq, hnq⟩ := hnode n hn
      rcases name_of_paramNodes hnq with h | ⟨hr, h | h⟩ <;> rw [h] at heq
      · exact hpq q hq (entryVerName_inj heq)
      · exact amp_ne_entry _ _ heq
      · exact hx p hpin q (hqin q hq) hr (entryVerName_inj heq).symm
    have hkey_x : ∀ e ∈ st.roots, (e.1 != p.1) = true := by
      intro e he
      obtain ⟨q, hq, h | ⟨hr, h⟩⟩ := hrootkey e he <;> rw [h, bne_iff_ne]
      · exact hpq q hq
      · exact fun h' => hx p hpin q (hqin q hq) hr h'.symm
    obtain ⟨x, ty, r⟩ := p
    dsimp only at hfresh_x hkey_x
    cases r with
    | false =>
      rw [entryStep_val sig st x ty hfresh_x]
      refine ⟨?_, ?_, ?_, ?_, sh.aliases, sh.joins, sh.carried, ?_⟩
      · show _ :: st.nodes = _
        rw [hrev, List.flatMap_cons, sh.nodes]
        try rfl
      · show (x, entryVerName x) :: st.roots.filter (·.1 != x) = _
        rw [List.filter_eq_self.2 hkey_x, hrev, List.flatMap_cons, sh.roots]
        try rfl
      · show (x, x) :: st.names = _
        rw [hrev, List.map_cons, sh.names]
      · show st.known = _
        simp [hrev, sh.known]
      · intro f hf
        obtain ⟨q, hq, hrq, hfq⟩ := sh.facts f hf
        exact ⟨q, hqin q hq, hrq, hfq⟩
    | true =>
      obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 (hrf _ hpin)
      have hrty' : σ.referent ty = some rty := hrty
      have hfresh_r : st.has (entryVerName (referentName x)) = false := by
        apply has_false_of
        intro n hn heq
        obtain ⟨q, hq, hnq⟩ := hnode n hn
        rcases name_of_paramNodes hnq with h | ⟨hr, h | h⟩ <;> rw [h] at heq
        · exact hx q (hqin q hq) _ hpin rfl (entryVerName_inj heq)
        · exact amp_ne_entry _ _ heq
        · exact hpq q hq (referentName_inj (entryVerName_inj heq))
      have hfresh_a : st.has ("&" ++ x) = false := by
        apply has_false_of
        intro n hn heq
        obtain ⟨q, hq, hnq⟩ := hnode n hn
        rcases name_of_paramNodes hnq with h | ⟨hr, h | h⟩ <;> rw [h] at heq
        · exact amp_ne_entry _ _ heq.symm
        · exact hpq q hq (amp_inj heq)
        · exact amp_ne_entry _ _ heq.symm
      obtain ⟨F, he, hF⟩ := entryStep_ref sig st x ty rty hrty' hfresh_r hfresh_a hfresh_x
      have hkey_r : ∀ e ∈ st.roots, (e.1 != referentName x) = true := by
        intro e he
        obtain ⟨q, hq, h | ⟨hr, h⟩⟩ := hrootkey e he <;> rw [h, bne_iff_ne]
        · exact hx q (hqin q hq) _ hpin rfl
        · exact fun h' => hpq q hq (referentName_inj h')
      have hkey_x' : ∀ e ∈ (referentName x, entryVerName (referentName x)) :: st.roots,
          (e.1 != x) = true := by
        intro e he
        rcases List.mem_cons.1 he with he | he
        · rw [he, bne_iff_ne]
          exact (ne_referentName x).symm
        · exact hkey_x e he
      rw [he]
      refine ⟨?_, ?_, ?_, ?_, sh.aliases, sh.joins, sh.carried, ?_⟩
      · show _ :: _ :: _ :: st.nodes = _
        rw [hrev, List.flatMap_cons, sh.nodes]
        simp only [paramNodes, hrty']
        try rfl
      · show (x, entryVerName x) :: ((referentName x, entryVerName (referentName x)) ::
          st.roots.filter (·.1 != referentName x)).filter (·.1 != x) = _
        rw [List.filter_eq_self.2 hkey_r, List.filter_eq_self.2 hkey_x', hrev, List.flatMap_cons, sh.roots]
        try rfl
      · show (x, x) :: st.names = _
        rw [hrev, List.map_cons, sh.names]
      · show (referentName x, formalReads σ sig x) :: st.known = _
        simp [hrev, sh.known]
      · intro f hf
        rcases hF f hf with h | h
        · obtain ⟨q, hq, hrq, hfq⟩ := sh.facts f h
          exact ⟨q, hqin q hq, hrq, hfq⟩
        · exact ⟨_, hpin, rfl, h⟩

theorem entryShape (sig : EntrySig σ) : ∀ (ps qs : List (String × σ.Ty × Bool)) (st : State σ),
    (qs ++ ps).Pairwise (fun p q => p.1 ≠ q.1) →
    (∀ p ∈ qs ++ ps, ∀ q ∈ qs ++ ps, q.2.2 = true → p.1 ≠ referentName q.1) →
    (∀ p ∈ qs ++ ps, (σ.referent p.2.1).isSome = p.2.2) →
    EntryShape σ sig qs st → EntryShape σ sig (qs ++ ps) (ps.foldl (entryStep σ sig) st)
  | [], qs, st, _, _, _, sh => by
    rw [List.append_nil]
    exact sh
  | p :: ps, qs, st, hpw, hx, hrf, sh => by
    have he : qs ++ p :: ps = (qs ++ [p]) ++ ps := by simp
    rw [he] at hpw hx hrf ⊢
    rw [List.foldl_cons]
    have hpw1 : (qs ++ [p]).Pairwise (fun p q => p.1 ≠ q.1) := (List.pairwise_append.1 hpw).1
    have hsub : ∀ a ∈ qs ++ [p], a ∈ (qs ++ [p]) ++ ps := fun a ha => List.mem_append_left _ ha
    refine entryShape sig ps (qs ++ [p]) _ hpw hx hrf ?_
    exact entryShape_step sig qs p st hpw1 (fun a ha b hb => hx a (hsub a ha) b (hsub b hb))
      (fun a ha => hrf a (hsub a ha)) sh

theorem entryRoots_shape {sig : EntrySig σ} (hf : sig.formed = true) :
    EntryShape σ sig sig.params (entryRoots σ sig) := by
  obtain ⟨h1, h2, h3⟩ := params_apart hf
  rw [entryRoots_eq]
  have := entryShape sig sig.params [] {} h1 h2 (fun p hp => (h3 p hp).2)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun f hf => by simp at hf⟩
  simpa using this

/-! ## What the entry's roots give -/

theorem find_name_of_unique {α : Type} (name : α → String) {y : String} {a : α} :
    ∀ (l : List α), a ∈ l → (∀ b ∈ l, name b = y → b = a) → name a = y →
      l.find? (fun b => name b == y) = some a
  | [], h, _, _ => by simp at h
  | b :: l, h, hu, ha => by
    rw [List.find?_cons]
    cases hb : (name b == y) with
    | true => rw [hu b List.mem_cons_self (beq_iff_eq.1 hb)]
    | false =>
      rcases List.mem_cons.1 h with h | h
      · subst h
        rw [ha] at hb
        simp at hb
      · exact find_name_of_unique name l h (fun c hc => hu c (List.mem_cons_of_mem _ hc)) ha

theorem find_name_none {α : Type} (name : α → String) {y : String} (l : List α)
    (h : ∀ b ∈ l, name b ≠ y) : l.find? (fun b => name b == y) = none := by
  rw [List.find?_eq_none]
  intro b hb
  simpa using h b hb

/-- Each root of the entry's roots is at its entry version, a version. -/
theorem entryRoots_root_mem {sig : EntrySig σ} (hf : sig.formed = true) {r ver : String}
    (hm : (r, ver) ∈ (entryRoots σ sig).roots) :
    ver = entryVerName r ∧ (entryRoots σ sig).isVer ver = true := by
  have sh := entryRoots_shape hf
  rw [sh.roots] at hm
  obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.1 hm
  have hver : ver = entryVerName r := by
    obtain ⟨x, ty, b⟩ := q
    cases b <;> simp only [paramRoots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrq
    · rw [hrq.1, hrq.2]
    · rcases hrq with h | h <;> rw [h.1, h.2]
  refine ⟨hver, ?_⟩
  -- every node named by an entry version is a version
  unfold State.isVer State.node?
  have hnode : ∃ n ∈ (entryRoots σ sig).nodes, n.name = ver := by
    rw [sh.nodes]
    obtain ⟨x, ty, b⟩ := q
    have hq' := List.mem_reverse.1 hq
    cases b with
    | false =>
      simp only [paramRoots, List.mem_singleton, Prod.mk.injEq] at hrq
      exact ⟨⟨entryVerName x, .ver .base, ty⟩, List.mem_flatMap.2 ⟨_, hq, List.mem_singleton_self _⟩,
        by rw [hrq.2]⟩
    | true =>
      obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 (((params_apart hf).2.2 _ hq').2)
      simp only [paramRoots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrq
      rcases hrq with h | h
      · refine ⟨⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩, List.mem_flatMap.2 ⟨_, hq, ?_⟩, by rw [h.2]⟩
        simp [paramNodes, hrty]
      · refine ⟨⟨entryVerName (referentName x), .ver .base, rty⟩, List.mem_flatMap.2 ⟨_, hq, ?_⟩, by rw [h.2]⟩
        simp [paramNodes, hrty]
  obtain ⟨n, hn, hname⟩ := hnode
  cases hfind : (entryRoots σ sig).nodes.find? (·.name == ver) with
  | none =>
    have := List.find?_eq_none.1 hfind n hn
    simp [hname] at this
  | some m =>
    have hm := List.mem_of_find?_eq_some hfind
    have hmn : m.name = ver := by simpa using List.find?_some hfind
    rw [sh.nodes] at hm
    obtain ⟨q', _, hmq⟩ := List.mem_flatMap.1 hm
    obtain ⟨x', ty', b'⟩ := q'
    cases b' with
    | false =>
      simp only [paramNodes, List.mem_singleton] at hmq
      subst hmq
      rfl
    | true =>
      simp only [paramNodes] at hmq
      split at hmq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmq
        rcases hmq with hmq | hmq | hmq <;> subst hmq
        · rfl
        · exfalso
          rw [hver] at hmn
          exact amp_ne_entry _ _ hmn
        · rfl
      · simp at hmq

theorem entryRoots_apart {sig : EntrySig σ} (hf : sig.formed = true) (xs : List String) :
    (entryRoots σ sig).bindingsApart xs = true := by
  have sh := entryRoots_shape hf
  unfold State.bindingsApart
  rw [List.all_eq_true]
  intro t ht
  unfold State.valueReads at ht
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 ht
  cases hl : (entryRoots σ sig).names.lookup x with
  | none =>
    rw [hl] at hx
    simp at hx
  | some r =>
    have hm := mem_of_lookup _ hl
    rw [sh.names] at hm
    obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hm
    have hxp : p.1 = x := (Prod.mk.inj hpx).1
    have hc := ((params_apart hf).2.2 p (List.mem_reverse.1 hp)).1
    rw [hxp] at hc
    rw [hl] at hx
    simp only at hx
    split at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact hc
    · simp at hx

theorem entryRoots_root_mem_ref {sig : EntrySig σ} (hf : sig.formed = true) {x : String} {ty : σ.Ty}
    (hp : (x, ty, true) ∈ sig.params) :
    (referentName x, entryVerName (referentName x)) ∈ (entryRoots σ sig).roots := by
  rw [(entryRoots_shape hf).roots]
  exact List.mem_flatMap.2 ⟨(x, ty, true), List.mem_reverse.2 hp, by simp [paramRoots]⟩

theorem entryRoots_rootVer {sig : EntrySig σ} (hf : sig.formed = true) :
    ∀ r ver, (entryRoots σ sig).rootVer r = some ver →
      ver = entryVerName r ∧ (entryRoots σ sig).isVer ver = true :=
  fun _ _ h => entryRoots_root_mem hf (mem_of_lookup _ h)

theorem entryRoots_names_param {sig : EntrySig σ} (hf : sig.formed = true) {x : String} {ty : σ.Ty}
    {r : Bool} (hp : (x, ty, r) ∈ sig.params) : (entryRoots σ sig).names.lookup x = some x := by
  have sh := entryRoots_shape hf
  rw [sh.names]
  refine lookup_of_unique _ (List.mem_map.2 ⟨(x, ty, r), List.mem_reverse.2 hp, rfl⟩) ?_
  intro e he hex
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
  exact hex

theorem entryRoots_root_param {sig : EntrySig σ} (hf : sig.formed = true) {x : String} {ty : σ.Ty}
    {r : Bool} (hp : (x, ty, r) ∈ sig.params) : (x, entryVerName x) ∈ (entryRoots σ sig).roots := by
  have sh := entryRoots_shape hf
  rw [sh.roots]
  refine List.mem_flatMap.2 ⟨(x, ty, r), List.mem_reverse.2 hp, ?_⟩
  cases r <;> simp [paramRoots]

theorem entryRoots_rootVer_param {sig : EntrySig σ} (hf : sig.formed = true) {x : String} {ty : σ.Ty}
    {r : Bool} (hp : (x, ty, r) ∈ sig.params) : (entryRoots σ sig).rootVer x = some (entryVerName x) := by
  have sh := entryRoots_shape hf
  have h2 := (params_apart hf).2.1
  unfold State.rootVer
  refine lookup_of_unique _ (entryRoots_root_param hf hp) ?_
  intro e he hex
  rw [sh.roots] at he
  obtain ⟨⟨x', ty', r'⟩, hq, he⟩ := List.mem_flatMap.1 he
  cases r' <;> simp only [paramRoots, List.mem_cons, List.not_mem_nil, or_false] at he
  · subst he
    simp only at hex ⊢
    rw [hex]
  · rcases he with he | he <;> subst he <;> simp only at hex ⊢
    · rw [hex]
    · exact absurd hex.symm (h2 _ hp _ (List.mem_reverse.1 hq) rfl)

/-- A reference parameter's referent root is at its entry version. -/
theorem entryRoots_rootVer_ref {sig : EntrySig σ} (hf : sig.formed = true) {x : String} {ty : σ.Ty}
    (hp : (x, ty, true) ∈ sig.params) :
    (entryRoots σ sig).rootVer (referentName x) = some (entryVerName (referentName x)) := by
  unfold State.rootVer
  refine lookup_of_unique _ (entryRoots_root_mem_ref hf hp) ?_
  intro e he hex
  obtain ⟨r, ver⟩ := e
  have hv := (entryRoots_root_mem hf he).1
  have hr : r = referentName x := hex
  rw [hr] at hv
  exact hv

/-- A referent root is a formal, known by the reads the signature names. -/
theorem entry_formal {sig : EntrySig σ} (hf : sig.formed = true) {x : String} {ty : σ.Ty}
    (hp : (x, ty, true) ∈ sig.params) :
    (referentName x, formalReads σ sig x) ∈ (entryRoots σ sig).known ∧
      (entryRoots σ sig).formal? (referentName x) = some (formalReads σ sig x) := by
  have sh := entryRoots_shape hf
  obtain ⟨-, h2, -⟩ := params_apart hf
  have hmem : (referentName x, formalReads σ sig x) ∈ (entryRoots σ sig).known := by
    rw [sh.known]
    exact List.mem_map.2 ⟨(x, ty, true), List.mem_filter.2 ⟨List.mem_reverse.2 hp, rfl⟩, rfl⟩
  have hne : (entryRoots σ sig).known.isEmpty = false := by
    cases hk : (entryRoots σ sig).known with
    | nil =>
      rw [hk] at hmem
      simp at hmem
    | cons _ _ => rfl
  have hnames : (entryRoots σ sig).names.any (·.2 == referentName x) = false := by
    rw [sh.names, List.any_eq_false]
    intro e he heq
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    exact h2 q (List.mem_reverse.1 hq) _ hp rfl (beq_iff_eq.1 heq)
  refine ⟨hmem, ?_⟩
  unfold State.formal?
  rw [hne, hnames]
  show (entryRoots σ sig).known.lookup (referentName x) = _
  refine lookup_of_unique _ hmem ?_
  intro e he hex
  rw [sh.known] at he
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
  have hq : q.1 = x := referentName_inj hex
  show formalReads σ sig q.1 = _
  rw [hq]

/-! ## The entry's roots are well formed -/

theorem entry_ne_amp (a b : String) : entryVerName b ≠ "&" ++ a := fun h => amp_ne_entry a b h.symm

theorem entry_ne_entry_ref (x : String) : entryVerName x ≠ entryVerName (referentName x) :=
  fun h => ne_referentName x (entryVerName_inj h)

theorem entry_not_v (y : String) : (entryVerName y).startsWith "v " = false := by
  cases h : (entryVerName y).startsWith "v " with
  | false => rfl
  | true =>
    rw [String.startsWith_string_iff] at h
    obtain ⟨rest, h⟩ := h
    simp [entryVerName, String.toList_append, show "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] by decide,
      show "v ".toList = ['v', ' '] by decide] at h

theorem amp_not_v (y : String) : ("&" ++ y).startsWith "v " = false := by
  cases h : ("&" ++ y).startsWith "v " with
  | false => rfl
  | true =>
    rw [String.startsWith_string_iff] at h
    obtain ⟨rest, h⟩ := h
    simp [String.toList_append, show "&".toList = ['&'] by decide,
      show "v ".toList = ['v', ' '] by decide] at h

theorem constant_none_of_mem (hl : StateLaws σ) {x : String} {c : Char} (hc : c ∈ x.toList)
    (hb : c ∈ [' ', '#', '?', '^', '&']) : (σ.constant x).isNone = true := by
  cases h : σ.constant x with
  | none => rfl
  | some _ => exact absurd hb (hl.const_names x (by rw [h]; rfl) c hc)

theorem constant_entry (hl : StateLaws σ) (x : String) : (σ.constant (entryVerName x)).isNone = true :=
  constant_none_of_mem hl (c := ' ')
    (by simp [entryVerName, String.toList_append, show "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] by decide])
    (by decide)

theorem constant_amp (hl : StateLaws σ) (x : String) : (σ.constant ("&" ++ x)).isNone = true :=
  constant_none_of_mem hl (c := '&') (by simp [String.toList_append, show "&".toList = ['&'] by decide])
    (by decide)

theorem noRepeat_of_nodup : ∀ (l : List String), l.Nodup → noRepeat l = true
  | [], _ => rfl
  | x :: l, h => by
    rw [List.nodup_cons] at h
    rw [noRepeat, noRepeat_of_nodup l h.2, Bool.and_true]
    simpa using h.1

theorem paramNodes_nodup {sig : EntrySig σ} (q : String × σ.Ty × Bool) :
    ((paramNodes σ sig q).map (·.name)).Nodup := by
  obtain ⟨x, ty, r⟩ := q
  cases r with
  | false => simp [paramNodes]
  | true =>
    simp only [paramNodes]
    split
    · simp [amp_ne_entry, entry_ne_amp, entry_ne_entry_ref]
    · simp

theorem paramNodes_apart {sig : EntrySig σ} (hf : sig.formed = true) {a b : String × σ.Ty × Bool}
    (ha : a ∈ sig.params) (hb : b ∈ sig.params) (hab : a.1 ≠ b.1) :
    ∀ n ∈ paramNodes σ sig a, ∀ m ∈ paramNodes σ sig b, n.name ≠ m.name := by
  have h2 := (params_apart hf).2.1
  intro n hn m hm he
  rcases name_of_paramNodes hn with h | ⟨hra, h | h⟩ <;>
    rcases name_of_paramNodes hm with h' | ⟨hrb, h' | h'⟩ <;> rw [h, h'] at he
  · exact hab (entryVerName_inj he)
  · exact entry_ne_amp _ _ he
  · exact h2 a ha b hb hrb (entryVerName_inj he)
  · exact amp_ne_entry _ _ he
  · exact hab (amp_inj he)
  · exact amp_ne_entry _ _ he
  · exact h2 b hb a ha hra (entryVerName_inj he).symm
  · exact entry_ne_amp _ _ he
  · exact hab (referentName_inj (entryVerName_inj he))

theorem nodup_flatMap_names {sig : EntrySig σ} : ∀ (L : List (String × σ.Ty × Bool)),
    L.Pairwise (fun a b => ∀ n ∈ paramNodes σ sig a, ∀ m ∈ paramNodes σ sig b, n.name ≠ m.name) →
    ((L.flatMap (paramNodes σ sig)).map (·.name)).Nodup
  | [], _ => List.nodup_nil
  | q :: L, h => by
    rw [List.pairwise_cons] at h
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨paramNodes_nodup q, nodup_flatMap_names L h.2, ?_⟩
    intro x hx y hy hxy
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
    obtain ⟨q', hq', hmq⟩ := List.mem_flatMap.1 hm
    exact h.1 q' hq' n hn m hmq hxy

theorem entryRoots_noRepeat {sig : EntrySig σ} (hf : sig.formed = true) :
    noRepeat ((entryRoots σ sig).nodes.map (·.name)) = true := by
  apply noRepeat_of_nodup
  rw [(entryRoots_shape hf).nodes]
  apply nodup_flatMap_names
  rw [List.pairwise_reverse]
  exact (params_apart hf).1.imp_of_mem (fun ha hb hab => paramNodes_apart hf hb ha hab.symm)

theorem readsOlder_param {sig : EntrySig σ} (q : String × σ.Ty × Bool) (rest : List (SNode σ))
    (h : readsOlder rest = true) : readsOlder (paramNodes σ sig q ++ rest) = true := by
  obtain ⟨x, ty, r⟩ := q
  cases r with
  | false => simp [paramNodes, readsOlder, SNode.reads, h]
  | true =>
    simp only [paramNodes]
    split
    · simp only [paramRef]
      generalize hcap : (Option.map Capture.formal (formalReads σ sig x).mode).getD Capture.plain = c
      have hc : c.operands = [] := by
        rw [← hcap]
        cases (formalReads σ sig x).mode <;> rfl
      simp [readsOlder, SNode.reads, RefTarget.operands, hc, SPath.subscripts, choiceReads, h]
    · simpa using h

theorem readsOlder_flatMap {sig : EntrySig σ} : ∀ (L : List (String × σ.Ty × Bool)),
    readsOlder (L.flatMap (paramNodes σ sig)) = true
  | [] => rfl
  | q :: L => by
    rw [List.flatMap_cons]
    exact readsOlder_param q _ (readsOlder_flatMap L)

/-- A node of the entry's roots is one of a parameter's. -/
theorem entryRoots_node {sig : EntrySig σ} (hf : sig.formed = true) {n : SNode σ}
    (hn : n ∈ (entryRoots σ sig).nodes) : ∃ q ∈ sig.params, n ∈ paramNodes σ sig q := by
  rw [(entryRoots_shape hf).nodes] at hn
  obtain ⟨q, hq, hnq⟩ := List.mem_flatMap.1 hn
  exact ⟨q, List.mem_reverse.1 hq, hnq⟩

/-- A parameter's node is a node of the entry's roots. -/
theorem entryRoots_node_of {sig : EntrySig σ} (hf : sig.formed = true) {q : String × σ.Ty × Bool}
    (hq : q ∈ sig.params) {n : SNode σ} (hn : n ∈ paramNodes σ sig q) : n ∈ (entryRoots σ sig).nodes := by
  rw [(entryRoots_shape hf).nodes]
  exact List.mem_flatMap.2 ⟨q, List.mem_reverse.2 hq, hn⟩

theorem foldl_isV_form (x : String) : ∀ (vs : List String) (r : Rel), r.stable = true →
    (∀ t ∈ r.reads, t = .name x) →
    (vs.foldl (fun r w => .truth2 .bor r (.isV (.name x) false w)) r).stable = true ∧
      ∀ t ∈ (vs.foldl (fun r w => .truth2 .bor r (.isV (.name x) false w)) r).reads, t = .name x
  | [], _, h1, h2 => ⟨h1, h2⟩
  | w :: vs, r, h1, h2 => by
    rw [List.foldl_cons]
    refine foldl_isV_form x vs _ (by simp [Rel.stable, Term.stable, h1]) ?_
    intro t ht
    simp only [Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact h2 t ht
    · have hr : (Term.name x).reads = [.name x] := rfl
      rw [hr] at ht
      exact List.mem_singleton.1 ht

/-- A type fact of a value is a relation over that value alone. -/
theorem typeFacts_form {x : String} {ty : σ.Ty} {s : Stated} (hs : s ∈ typeFacts σ x ty) :
    s.scoped = true ∧ s.stable = true ∧ ∀ y ∈ s.names, y = x := by
  have key : ∃ r : Rel, s = .rel r ∧ r.stable = true ∧ ∀ t ∈ r.reads, t = .name x := by
    unfold typeFacts at hs
    cases hr : σ.range ty with
    | some p =>
      obtain ⟨lo, hi⟩ := p
      simp only [hr, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · refine ⟨_, rfl, rfl, fun t ht => ?_⟩
        have h' : (Rel.cmp .le (.lit 128 true lo) (.name x)).reads = [.name x] := rfl
        rw [h'] at ht
        exact List.mem_singleton.1 ht
      · refine ⟨_, rfl, rfl, fun t ht => ?_⟩
        have h' : (Rel.cmp .le (.name x) (.lit 128 true hi)).reads = [.name x] := rfl
        rw [h'] at ht
        exact List.mem_singleton.1 ht
    | none =>
      cases hv : σ.variants ty with
      | none => simp [hr, hv] at hs
      | some vs =>
        cases vs with
        | nil => simp [hr, hv] at hs
        | cons v vs =>
          simp only [hr, hv, List.mem_singleton] at hs
          subst hs
          obtain ⟨h1, h2⟩ := foldl_isV_form x vs (.isV (.name x) false v) rfl (fun t ht => by
            have h' : (Rel.isV (.name x) false v).reads = [.name x] := rfl
            rw [h'] at ht
            exact List.mem_singleton.1 ht)
          exact ⟨_, rfl, h1, h2⟩
  obtain ⟨r, rfl, h1, h2⟩ := key
  refine ⟨rfl, h1, fun y hy => ?_⟩
  simp only [Stated.names, Rel.names, List.mem_eraseDups, List.mem_filterMap] at hy
  obtain ⟨t, ht, hty⟩ := hy
  rw [h2 t ht] at hty
  exact (Option.some.inj hty).symm

theorem entryRoots_wellFormed (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) :
    (entryRoots σ sig).WellFormed = true := by
  have sh := entryRoots_shape hf
  have hnr := entryRoots_noRepeat hf
  -- the node of `&x` is a value of the parameter's type
  have hamp : ∀ x ty, (x, ty, true) ∈ sig.params → ∀ rty, σ.referent ty = some rty →
      (entryRoots σ sig).node? ("&" ++ x) = some ⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ := by
    intro x ty hp rty hrty
    exact node?_of_mem hnr (n := ⟨"&" ++ x, .val (paramRef σ sig x), ty⟩)
      (entryRoots_node_of hf hp (by simp [paramNodes, hrty]))
  have hrefOf : ∀ x ty, (x, ty, true) ∈ sig.params → ∃ rty, σ.referent ty = some rty := by
    intro x ty hp
    exact Option.isSome_iff_exists.1 (((params_apart hf).2.2 _ hp).2)
  unfold State.WellFormed
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨hnr, ?_⟩, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sh.nodes]
    exact readsOlder_flatMap _
  · intro n hn
    obtain ⟨q, _, hnq⟩ := entryRoots_node hf hn
    rcases name_of_paramNodes hnq with h | ⟨_, h | h⟩ <;> rw [h]
    · exact constant_entry hl _
    · exact constant_amp hl _
    · exact constant_entry hl _
  · intro f hfm
    obtain ⟨q, hq, hr, hsrc, -, -, hst⟩ := sh.facts f hfm
    obtain ⟨hsc, -, hnames⟩ := typeFacts_form hst
    refine ⟨?_, hsc⟩
    unfold State.readsValues
    rw [List.all_eq_true]
    intro y hy
    rw [hnames y hy]
    obtain ⟨x, ty, b⟩ := q
    simp only at hr
    subst hr
    obtain ⟨rty, hrty⟩ := hrefOf x ty hq
    simp [State.isVal, hamp x ty hq rty hrty]
  · unfold State.nodeKinds
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun rv hrv => (entryRoots_root_mem hf hrv).2, fun n hn => ?_⟩
    obtain ⟨⟨x, ty, b⟩, hq, hnq⟩ := entryRoots_node hf hn
    cases b with
    | false =>
      simp only [paramNodes, List.mem_singleton] at hnq
      subst hnq
      rfl
    | true =>
      simp only [paramNodes] at hnq
      split at hnq
      · rename_i rty hrty
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnq
        rcases hnq with hnq | hnq | hnq <;> subst hnq
        · simp [State.isVal, State.tyOf, hamp x ty hq rty hrty, hl.same_ty_refl]
        · rfl
        · rfl
      · simp at hnq
  · intro n hn
    obtain ⟨q, _, hnq⟩ := entryRoots_node hf hn
    unfold readNamed
    rcases name_of_paramNodes hnq with h | ⟨_, h | h⟩ <;> rw [h]
    · simp [entry_not_v]
    · simp [amp_not_v]
    · simp [entry_not_v]
  · intro f hfm
    obtain ⟨q, -, -, hsrc, -, hroute, hst⟩ := sh.facts f hfm
    obtain ⟨-, hstab, -⟩ := typeFacts_form hst
    simp [State.routeReads, hroute, hstab]
  · intro c hc
    rw [sh.carried] at hc
    simp at hc
  · rw [sh.known]
    apply noRepeat_of_nodup
    rw [List.map_map]
    have h1 := (params_apart hf).1
    have hnd : (sig.params.reverse.filter (·.2.2)).Pairwise (fun a b => a.1 ≠ b.1) :=
      ((List.pairwise_reverse.2 (h1.imp fun h => fun h' => h h'.symm)).sublist (List.filter_sublist ..))
    exact List.pairwise_map.2 (hnd.imp fun h h' => h (referentName_inj h'))
  · intro a ha
    rw [sh.aliases] at ha
    simp at ha
  · intro rd hrd
    rw [sh.known] at hrd
    obtain ⟨⟨x, ty, b⟩, hq, rfl⟩ := List.mem_map.1 hrd
    obtain ⟨hq, hb⟩ := List.mem_filter.1 hq
    have hq' := List.mem_reverse.1 hq
    simp only at hb
    subst hb
    obtain ⟨rty, hrty⟩ := hrefOf x ty hq'
    simp only
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [sh.names]
      simp only [Bool.not_eq_true', List.any_eq_false]
      intro e he heq
      obtain ⟨q, hq2, rfl⟩ := List.mem_map.1 he
      exact (params_apart hf).2.1 q (List.mem_reverse.1 hq2) _ hq' rfl (beq_iff_eq.1 heq)
    · exact (entryRoots_root_mem hf (entryRoots_root_mem_ref hf hq')).2
    · show (entryRoots σ sig).isVal ("&" ++ x) = true
      simp [State.isVal, hamp x ty hq' rty hrty]
    · have h1 : (entryRoots σ sig).tyOf ("&" ++ x) = some ty := by
        simp [State.tyOf, hamp x ty hq' rty hrty]
      have h2 : (entryRoots σ sig).tyOf (entryVerName (referentName x)) = some rty :=
        tyOf_of_mem hnr (n := ⟨entryVerName (referentName x), .ver .base, rty⟩)
          (entryRoots_node_of hf hq' (by simp [paramNodes, hrty]))
      show (((entryRoots σ sig).tyOf ("&" ++ x)).bind σ.referent).any (fun ty' =>
        ((entryRoots σ sig).tyOf (entryVerName (referentName x))).any (σ.sameTy ty')) = true
      rw [h1, h2]
      show (σ.referent ty).any (fun ty' => σ.sameTy ty' rty) = true
      rw [hrty]
      exact hl.same_ty_refl rty

/-! ## The valuation of an entry arrival -/

theorem findSome?_eq_some {α β : Type} (f : α → Option β) {b : β} : ∀ (l : List α),
    (∃ y ∈ l, f y = some b) → (∀ y ∈ l, f y = none ∨ f y = some b) → l.findSome? f = some b
  | [], ⟨_, h, _⟩, _ => by simp at h
  | y :: l, ⟨z, hz, hfz⟩, hall => by
    rcases hall y List.mem_cons_self with h | h
    · simp only [List.findSome?_cons, h]
      rcases List.mem_cons.1 hz with hz | hz
      · rw [hz, h] at hfz
        cases hfz
      · exact findSome?_eq_some f l ⟨z, hz, hfz⟩ (fun w hw => hall w (List.mem_cons_of_mem _ hw))
    · simp only [List.findSome?_cons, h]

/-- The base of an entry version: a by-value parameter's value, or what a
reference parameter's capture holds at entry. -/
def entryBase (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) (n : String) : Option Owned :=
  sig.params.findSome? fun (x, _, isRef) =>
    if isRef then
      if n == entryVerName (referentName x) then
        ((a.place x).bind a.store.get?).bind (captureContents a.entry)
      else none
    else if n == entryVerName x then
      match (a.place x).bind a.store.get? with
      | some (.owned w) => some w
      | _ => none
    else none

/-- The value of a reference parameter's reference: what its place holds. -/
def entryOwn (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) (n : String) : Option Held :=
  sig.params.findSome? fun (x, _, isRef) =>
    if isRef && n == "&" ++ x then (a.place x).bind a.store.get? else none

/-- The valuation of an entry arrival. -/
def entryValuation (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : SValuation :=
  { base := entryBase σ sig a, own := entryOwn σ sig a, took := a.took, place := a.place }

theorem entryBase_val {sig : EntrySig σ} {a : ArrivalAt σ} (hf : sig.formed = true) {x : String}
    {ty : σ.Ty} {w : Owned} {p : Place} (hp : (x, ty, false) ∈ sig.params)
    (hpl : a.place x = some p) (hh : a.store.get? p = some (.owned w)) :
    entryBase σ sig a (entryVerName x) = some w := by
  obtain ⟨h1, h2, -⟩ := params_apart hf
  apply findSome?_eq_some _ _ ⟨_, hp, by simp [hpl, hh]⟩
  intro ⟨y, ty', r⟩ hy
  by_cases hyx : y = x
  · subst hyx
    have he := eq_of_name (·.1) (List.pairwise_map.2 h1) hy hp rfl
    cases he
    right
    simp [hpl, hh]
  · left
    cases r
    · have hne : (entryVerName x == entryVerName y) = false :=
        beq_eq_false_iff_ne.2 (fun h => hyx (entryVerName_inj h).symm)
      simp [hne]
    · have hne : (entryVerName x == entryVerName (referentName y)) = false :=
        beq_eq_false_iff_ne.2 (fun h => h2 _ hp _ hy rfl (entryVerName_inj h))
      simp [hne]

theorem entryBase_ref {sig : EntrySig σ} {a : ArrivalAt σ} (hf : sig.formed = true) {x : String}
    {ty : σ.Ty} {p : Place} {h : Held} {w : Owned} (hp : (x, ty, true) ∈ sig.params)
    (hpl : a.place x = some p) (hh : a.store.get? p = some h) (hw : captureContents a.entry h = some w) :
    entryBase σ sig a (entryVerName (referentName x)) = some w := by
  obtain ⟨h1, h2, -⟩ := params_apart hf
  apply findSome?_eq_some _ _ ⟨_, hp, by simp [hpl, hh, hw]⟩
  intro ⟨y, ty', r⟩ hy
  by_cases hyx : y = x
  · subst hyx
    have he := eq_of_name (·.1) (List.pairwise_map.2 h1) hy hp rfl
    cases he
    right
    simp [hpl, hh, hw]
  · left
    cases r
    · have hne : (entryVerName (referentName x) == entryVerName y) = false :=
        beq_eq_false_iff_ne.2 (fun h => h2 _ hy _ hp rfl (entryVerName_inj h).symm)
      simp [hne]
    · have hne : (entryVerName (referentName x) == entryVerName (referentName y)) = false :=
        beq_eq_false_iff_ne.2 (fun h => hyx (referentName_inj (entryVerName_inj h)).symm)
      simp [hne]

theorem entryOwn_ref {sig : EntrySig σ} {a : ArrivalAt σ} (hf : sig.formed = true) {x : String}
    {ty : σ.Ty} {p : Place} {h : Held} (hp : (x, ty, true) ∈ sig.params)
    (hpl : a.place x = some p) (hh : a.store.get? p = some h) :
    entryOwn σ sig a ("&" ++ x) = some h := by
  obtain ⟨h1, -, -⟩ := params_apart hf
  apply findSome?_eq_some _ _ ⟨_, hp, by simp [hpl, hh]⟩
  intro ⟨y, ty', r⟩ hy
  by_cases hyx : y = x
  · subst hyx
    have he := eq_of_name (·.1) (List.pairwise_map.2 h1) hy hp rfl
    cases he
    right
    simp [hpl, hh]
  · left
    have hne : ("&" ++ x == "&" ++ y) = false := beq_eq_false_iff_ne.2 (fun h => hyx (amp_inj h).symm)
    simp [hne]

/-! ## The contents of the entry's roots -/

theorem entry_content (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) (v : SValuation)
    {n : SNode σ} (hn : n ∈ (entryRoots σ sig).nodes) :
    contentIn (evalAll σ v (entryRoots σ sig)) n.name =
      evalNode σ v (evalAll σ v (entryRoots σ sig)) (entryRoots σ sig).tyOf n := by
  obtain ⟨hnr, hro, -, -⟩ := wf_parts (entryRoots_wellFormed hl hf)
  rw [evalAll_eq]
  exact fold_content v _ _ hnr hro n hn

theorem entry_tyOf (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) {n : SNode σ}
    (hn : n ∈ (entryRoots σ sig).nodes) : (entryRoots σ sig).tyOf n.name = some n.ty :=
  tyOf_of_mem (wf_parts (entryRoots_wellFormed hl hf)).1 hn

/-- A reference parameter's referent version holds what its capture holds at entry. -/
theorem entry_ref_content (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ} (hf : sig.formed = true)
    {x : String} {ty rty : σ.Ty} {p : Place} {h : Held} {w : Owned} (hp : (x, ty, true) ∈ sig.params)
    (hrty : σ.referent ty = some rty) (hpl : a.place x = some p) (hh : a.store.get? p = some h)
    (hw : captureContents a.entry h = some w) :
    contentIn (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) (entryVerName (referentName x)) =
      some (.owned w) := by
  have hn : (⟨entryVerName (referentName x), .ver .base, rty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of hf hp (by simp [paramNodes, hrty])
  rw [show entryVerName (referentName x) = (⟨entryVerName (referentName x), .ver .base, rty⟩ : SNode σ).name
    from rfl, entry_content hl hf _ hn]
  show (entryBase σ sig a (entryVerName (referentName x))).map Held.owned = _
  rw [entryBase_ref hf hp hpl hh hw]
  rfl

/-- A reference parameter's reference value holds what its place holds. -/
theorem entry_amp_content (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ} (hf : sig.formed = true)
    {x : String} {ty rty : σ.Ty} {p q : Place} {h : Held} (hp : (x, ty, true) ∈ sig.params)
    (hrty : σ.referent ty = some rty) (hpl : a.place x = some p) (hh : a.store.get? p = some h)
    (hq : a.place (referentName x) = some q)
    (hct : captureTyped σ rty (sig.ranges.lookup x) a.entry q h = true) (hty : typedHeld σ h ty = true) :
    contentIn (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) ("&" ++ x) = some h := by
  have hn : (⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of hf hp (by simp [paramNodes, hrty])
  have hn1 : (⟨entryVerName (referentName x), .ver .base, rty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of hf hp (by simp [paramNodes, hrty])
  have hty1 := entry_tyOf hl hf hn1
  rw [show "&" ++ x = (⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ : SNode σ).name from rfl,
    entry_content hl hf _ hn, evalNode_val rfl]
  have hnc : nodeContent σ (entryValuation σ sig a) (evalAll σ (entryValuation σ sig a) (entryRoots σ sig))
      (entryRoots σ sig).tyOf ⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ = some h := by
    have hmode : (formalReads σ sig x).mode = sig.ranges.lookup x := rfl
    simp only [nodeContent, RefTarget.given, paramRef, hmode, List.find?_cons, RefTarget.selected, SValuation.holds,
      List.all_nil, choiceHolds, Bool.and_self]
    cases hm : sig.ranges.lookup x with
    | none =>
      cases h with
      | ref q' ks =>
        simp only [captureTyped, hm, Option.isNone_none, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hct
        obtain ⟨hqq, hany⟩ := hct
        subst hqq
        obtain ⟨w, hw⟩ : ∃ w, ownedAt a.entry q = some w := by
          cases hw : ownedAt a.entry q with
          | none => rw [hw] at hany; cases hany
          | some w => exact ⟨w, rfl⟩
        have hc1 := entry_ref_content hl hf hp hrty hpl hh hw
        have hv1 : contentValue (evalAll σ (entryValuation σ sig a) (entryRoots σ sig))
            (entryVerName (referentName x)) = some w := by
          simp [contentValue, hc1]
        have hpq : (entryValuation σ sig a).place (referentName x) = some q := hq
        have own : (entryValuation σ sig a).own ("&" ++ x) = some (.ref q ks) := entryOwn_ref hf hp hpl hh
        simp [hpq, hv1, hty1, walkPath, own, Held.selectors, Capture.isRun, Capture.mode?, Capture.isSaved]
      | owned w => simp [captureTyped] at hct
      | range b es => simp [captureTyped, hm] at hct
    | some m =>
      cases h with
      | range b es =>
        simp [entryValuation, entryOwn_ref hf hp hpl hh, Capture.isRun, Capture.mode?, RefTarget.fits]
      | owned w => simp [captureTyped] at hct
      | ref q' => simp [captureTyped, hm] at hct
  rw [hnc]
  simp [Option.filter, inTypeRange_of_typedHeld hty]

/-- A parameter's entry version holds what its place holds. -/
theorem entry_param_content (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryWith σ sig a check) {x : String} {ty : σ.Ty} {b : Bool} {p : Place} {h : Held}
    (hp : (x, ty, b) ∈ sig.params) (hpl : a.place x = some p) (hh : a.store.get? p = some h) :
    contentIn (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) (entryVerName x) = some h ∧
      (entryRoots σ sig).tyOf (entryVerName x) = some ty := by
  have hf := ha.1
  obtain ⟨-, hes, -, hplaced, -, -, -⟩ := ha
  obtain ⟨p', h', hpl', hh', hty, hown, href⟩ := hplaced x ty b hp
  rw [hpl] at hpl'
  cases hpl'
  rw [hh] at hh'
  cases hh'
  cases b with
  | false =>
    obtain ⟨w, rfl⟩ := hown rfl
    have hn : (⟨entryVerName x, .ver .base, ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of hf hp (by simp [paramNodes])
    refine ⟨?_, entry_tyOf hl hf hn⟩
    rw [show entryVerName x = (⟨entryVerName x, .ver .base, ty⟩ : SNode σ).name from rfl, entry_content hl hf _ hn]
    show (entryBase σ sig a (entryVerName x)).map Held.owned = _
    rw [entryBase_val hf hp hpl hh]
    rfl
  | true =>
    obtain ⟨-, q, rty, hq, hrty, hct⟩ := href rfl
    have hn : (⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of hf hp (by simp [paramNodes, hrty])
    refine ⟨?_, entry_tyOf hl hf hn⟩
    rw [show entryVerName x = (⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩ : SNode σ).name from rfl,
      entry_content hl hf _ hn]
    show contentIn _ ("&" ++ x) = _
    exact entry_amp_content hl hf hp hrty hpl hh hq hct hty

/-- The name of the entry frame's root a parameter gives. -/
theorem entryFrame_name {sig : EntrySig σ} {a : ArrivalAt σ} {b : RootEntry σ.toRelSetting}
    (hb : b ∈ (entryFrame σ sig a).roots) : ∃ q ∈ sig.params, b.name = q.1 ∧
      ∃ p, a.place q.1 = some p ∧ a.store.get? p = some b.held ∧ b.root = p.root ∧ b.ty = q.2.1 := by
  obtain ⟨⟨x, ty, r⟩, hq, hF⟩ := List.mem_filterMap.1 hb
  simp only at hF
  split at hF
  · rename_i p hp
    obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.1 hF
    exact ⟨_, hq, rfl, p, hp, hh, rfl, rfl⟩
  · cases hF

/-- A parameter's root in the entry frame holds what its place holds. -/
theorem entryFrame_lookup {sig : EntrySig σ} {a : ArrivalAt σ} (hf : sig.formed = true) {x : String}
    {ty : σ.Ty} {r : Bool} {pl : Place} {h : Held} (hp : (x, ty, r) ∈ sig.params) (hpl : a.place x = some pl)
    (hh : a.store.get? pl = some h) :
    (entryFrame σ sig a).lookup x = some { name := x, root := pl.root, held := h, ty } := by
  have h1 := (params_apart hf).1
  unfold RelFrame.lookup
  refine find_name_of_unique RootEntry.name _ ?_ ?_ rfl
  · refine List.mem_filterMap.2 ⟨(x, ty, r), hp, ?_⟩
    simp [hpl, hh]
  · intro b hb hbn
    obtain ⟨q, hq, hbq, p', hp', hh', hroot, hty⟩ := entryFrame_name hb
    have hqe := eq_of_name (·.1) (List.pairwise_map.2 h1) hq hp (hbq.symm.trans hbn)
    subst hqe
    rw [hpl] at hp'
    cases hp'
    rw [hh] at hh'
    cases b
    simp only at hbq hh' hroot hty ⊢
    rw [hbq, ← Option.some.inj hh', hroot, hty]

/-! ## The observations of a referent at entry -/

/-- Whether a held value is a passed range. -/
def heldRange : Held → Bool
  | .range .. => true
  | _ => false

/-- The argument comparison of an entry arrival types every observation the
signature's rows and clauses make of a reference parameter's referent, at
the positions the arguments fix. -/
theorem compared_typed {sig : EntrySig σ} {a : ArrivalAt σ} {x : String} {ty rty : σ.Ty} {rt : Root} {h : Held}
    (hc : (comparisonParts σ sig a.entry (entryFrame σ sig a).roots).any check = true)
    (hk : (referentName x, formalReads σ sig x) ∈ (entryRoots σ sig).known)
    (hlk : (entryFrame σ sig a).lookup x = some { name := x, root := rt, held := h, ty })
    (hrty : σ.referent ty = some rty) :
    let d := formalReads σ sig x
    let eval := frozenIndex (entryRoots σ sig) a.entry
      ((entryFrame σ sig a).roots.map fun e => (entryVerName e.name, some e.held)) d
    let see := fun path => observePath σ (fun y => eval (.name y)) path [] rty (captureContents a.entry h) (heldRange h)
    (∀ row ∈ d.rows, (see (row.region eval)).all (·.typed) = true) ∧
      ∀ path ∈ ({ d with reads := [], writes := [] } : FormalReads).regions σ eval true,
        (see path).all (·.typed) = true := by
  intro d eval see
  cases hcp : comparisonParts σ sig a.entry (entryFrame σ sig a).roots with
  | none =>
    rw [hcp] at hc
    cases hc
  | some refs =>
    unfold comparisonParts at hcp
    obtain ⟨groups, hg, -⟩ := Option.bind_eq_some_iff.1 hcp
    obtain ⟨g, hg1⟩ := some_of_mapM _ hg _ hk
    obtain ⟨e, he, hg2⟩ := Option.bind_eq_some_iff.1 hg1
    have hee : e = { name := x, root := rt, held := h, ty } := Option.some.inj (he.symm.trans hlk)
    rw [hee] at hg2
    obtain ⟨ty', hty', hg3⟩ := Option.bind_eq_some_iff.1 hg2
    have hte : ty' = rty := Option.some.inj (hty'.symm.trans hrty)
    rw [hte] at hg3
    obtain ⟨rows, hrows, hg4⟩ := Option.bind_eq_some_iff.1 hg3
    obtain ⟨contracts, hcs, -⟩ := Option.bind_eq_some_iff.1 hg4
    refine ⟨fun row hr => ?_, fun path hp => ?_⟩
    · obtain ⟨b, hb⟩ := some_of_mapM _ hrows row hr
      dsimp only at hb
      cases h <;> exact of_guard hb
    · obtain ⟨b, hb⟩ := some_of_mapM _ hcs path hp
      dsimp only at hb
      cases h <;> exact of_guard hb

/-- The positions of a formal's observations are the same at the arguments
of the entry frame and at the contents of the entry's roots. -/
theorem entry_frozenIndex (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ} (ha : EntryWith σ sig a check)
    (x : String) :
    frozenIndex (entryRoots σ sig) a.entry (evalAll σ (entryValuation σ sig a) (entryRoots σ sig))
        (formalReads σ sig x) =
      frozenIndex (entryRoots σ sig) a.entry
        ((entryFrame σ sig a).roots.map fun e => (entryVerName e.name, some e.held)) (formalReads σ sig x) := by
  have hf := ha.1
  apply frozenIndex_eq
  intro y hy
  refine ⟨rfl, ?_⟩
  obtain ⟨⟨y', ty, r⟩, hp, hye⟩ := List.mem_map.1 hy
  have hye' : y' = y := hye
  subst hye'
  obtain ⟨pl, h, hpl, hh, -⟩ := ha.2.2.2.1 y' ty r hp
  rw [(entry_param_content hl ha hp hpl hh).1]
  have hlk : ((entryFrame σ sig a).roots.map fun e => (entryVerName e.name, some e.held)).lookup
      (entryVerName y') = some (some h) := by
    refine lookup_of_unique _ (List.mem_map.2 ⟨{ name := y', root := pl.root, held := h, ty },
      List.mem_of_find?_eq_some (entryFrame_lookup hf hp hpl hh), rfl⟩) ?_
    intro e he hek
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    obtain ⟨q, hq, hbq, p', hp', hh', -, -⟩ := entryFrame_name hb
    have hby : b.name = y' := entryVerName_inj hek
    have hqe := eq_of_name (·.1) (List.pairwise_map.2 (params_apart hf).1) hq hp (hbq.symm.trans hby)
    subst hqe
    rw [hpl] at hp'
    cases hp'
    rw [hh] at hh'
    exact hh'.symm
  unfold contentIn
  rw [hlk]
  rfl

theorem held_same_refl (h : Held) : h.same h = true := by
  cases h <;> simp [Held.same]

/-- A referent root agrees with its formal snapshot: its version holds what
the capture holds at entry, which is what it holds now, and the argument
comparison types each observation of it. -/
theorem entry_formal_agreement (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryWith σ sig a check) {x : String} {ty : σ.Ty} (hp : (x, ty, true) ∈ sig.params) :
    ∃ q, a.place (referentName x) = some q ∧
      RootAgreement (entryRoots σ sig) (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) a.entry a.store
        (referentName x) (entryVerName (referentName x)) q := by
  have hf := ha.1
  have hes := ha.2.1
  obtain ⟨pl, h, hpl, hh, hty, -, href⟩ := ha.2.2.2.1 x ty true hp
  obtain ⟨-, q, rty, hq, hrty, hct⟩ := href rfl
  refine ⟨q, hq, ?_⟩
  obtain ⟨hk, hformal⟩ := entry_formal hf hp
  obtain ⟨w, hw⟩ : ∃ w, captureContents a.entry h = some w := by
    cases h with
    | ref q' =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at hct
      obtain ⟨⟨-, hqq⟩, hany⟩ := hct
      subst hqq
      cases hw : ownedAt a.entry q with
      | none =>
        rw [hw] at hany
        cases hany
      | some w => exact ⟨w, hw⟩
    | range b es => exact ⟨_, rfl⟩
    | owned w => simp [captureTyped] at hct
  have hmode : heldRange h = (formalReads σ sig x).mode.isSome := by
    show _ = (sig.ranges.lookup x).isSome
    cases h with
    | ref q' =>
      cases hr : sig.ranges.lookup x with
      | none => rfl
      | some m => simp [captureTyped, hr] at hct
    | range b es =>
      cases hr : sig.ranges.lookup x with
      | none => simp [captureTyped, hr] at hct
      | some m => rfl
    | owned w => simp [captureTyped] at hct
  have hamp := entry_amp_content hl hf hp hrty hpl hh hq hct hty
  have hpar := (entry_param_content hl ha hp hpl hh).1
  have hn : (⟨entryVerName (referentName x), .ver .base, rty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of hf hp (by simp [paramNodes, hrty])
  have htyr : (entryRoots σ sig).tyOf (entryVerName (referentName x)) = some rty := entry_tyOf hl hf hn
  have hver := (entryRoots_root_mem hf (entryRoots_root_mem_ref hf hp)).2
  have hcv : contentValue (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) (entryVerName (referentName x)) =
      captureContents a.entry h := by
    rw [hw]
    simp [contentValue, entry_ref_content hl hf hp hrty hpl hh hw]
  obtain ⟨hrows, hclauses⟩ := compared_typed ha.2.2.1 hk (entryFrame_lookup hf hp hpl hh) hrty
  have htyped : ((observedEach (entryRoots σ sig) (formalReads σ sig x)
      (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) a.entry rty (captureContents a.entry h)).all
      (·.all (·.typed))) = true := by
    unfold observedEach
    rw [entry_frozenIndex hl ha x, ← hmode, List.all_eq_true]
    intro parts hparts
    obtain ⟨path, hpath, rfl⟩ := List.mem_map.1 hparts
    rw [List.all_eq_true]
    intro part hin
    unfold FormalReads.regions at hpath
    rcases List.mem_append.1 hpath with hpath | hpath
    · rcases List.mem_append.1 hpath with hpath | hpath
      · obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hpath
        exact List.all_eq_true.1 (hrows row hrow) part hin
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hpath
        exact List.all_eq_true.1 (hclauses _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨(List.mem_filter.1 hu).1, rfl⟩, rfl⟩)))) part hin
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hpath
      exact List.all_eq_true.1 (hclauses _ (List.mem_append_right _
        (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨(List.mem_filter.1 hu).1, rfl⟩, rfl⟩))) part hin
  unfold RootAgreement
  rw [hformal, ← hes]
  show formalAgreement (entryRoots σ sig) (formalReads σ sig x)
    (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) a.entry a.entry (referentName x)
    (entryVerName (referentName x)) q = true
  unfold formalAgreement
  have hcap : contentIn (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) (formalReads σ sig x).capture =
      some h := hamp
  have hpar' : contentIn (evalAll σ (entryValuation σ sig a) (entryRoots σ sig))
      (entryVerName (formalReads σ sig x).parameter) = some h := hpar
  simp only [hcap, htyr, hcv, hpar', Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hver, hver⟩, hl.same_ty_refl rty⟩, held_same_refl h⟩, hct⟩, ?_⟩, ?_⟩, htyped⟩, ?_⟩
  · first | trivial | rfl
  · cases h with
    | range b es =>
      show ((projectRange a.entry es).partCount == es.length) = true
      simp [projectRange, Owned.partCount, projectSlots_length]
    | ref q' ks =>
      have hct' := hct
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at hct'
      obtain ⟨⟨_, hqq⟩, hany⟩ := hct'
      subst hqq
      have hin : (captureContents a.entry (.ref q ks)).all (fun w => inTypeRange σ (.owned w) rty) = true := by
        show (ownedAt a.entry q).all (fun w => inTypeRange σ (.owned w) rty) = true
        cases hq0 : ownedAt a.entry q with
        | none => rfl
        | some w0 =>
          rw [hq0] at hany
          have hany' : typedHeld σ (.owned w0) rty = true := hany
          exact (Bool.and_eq_true_iff.1 hany').1
      exact plainClause_iff.2 fun _ => ⟨rfl, hin, hin⟩
    | owned w' => simp [captureTyped] at hct
  · first | trivial | rfl

theorem entryRoots_covered_at (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryWith σ sig a check) : CoversUnder σ (entryRoots σ sig) a (entryValuation σ sig a) := by
  have hf := ha.1
  have sh := entryRoots_shape hf
  have hw := entryRoots_wellFormed hl hf
  have hes := ha.2.1
  have hplaced := ha.2.2.2.1
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro e he
    rw [sh.joins] at he
    simp at he
  · intro r hr
    rw [sh.roots] at hr
    obtain ⟨⟨x, ty, b⟩, hq, hrq⟩ := List.mem_flatMap.1 hr
    have hp := List.mem_reverse.1 hq
    have hplain : ∃ p, a.place x = some p ∧ RootAgreement (entryRoots σ sig)
        (evalAll σ (entryValuation σ sig a) (entryRoots σ sig)) a.entry a.store x (entryVerName x) p := by
      obtain ⟨pl, h, hpl, hh, hty, -, -⟩ := hplaced x ty b hp
      obtain ⟨hc, htyx⟩ := entry_param_content hl ha hp hpl hh
      refine ⟨pl, hpl, ?_⟩
      unfold RootAgreement
      rw [formal?_of_name (entryRoots_names_param hf hp)]
      refine ⟨by rw [hh, hc], ?_, fun _ => ⟨by rw [hes, hh, hc], ?_⟩⟩
      · intro h' ty' hh' hty'
        rw [hh] at hh'
        rw [htyx] at hty'
        cases hh'
        cases hty'
        exact hty
      · intro h' ty' hh' hty'
        rw [hes, hh] at hh'
        rw [htyx] at hty'
        cases hh'
        cases hty'
        exact hty
    cases b with
    | false =>
      simp only [paramRoots, List.mem_singleton] at hrq
      subst hrq
      exact hplain
    | true =>
      simp only [paramRoots, List.mem_cons, List.not_mem_nil, or_false] at hrq
      rcases hrq with hrq | hrq <;> subst hrq
      · exact hplain
      · exact entry_formal_agreement hl ha hp
  · intro f hfm _
    obtain ⟨⟨x, ty, b⟩, hq, hr, hsrc, -, hroute, hst⟩ := sh.facts f hfm
    simp only at hr
    subst hr
    obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 (((params_apart hf).2.2 _ hq).2)
    have hrty' : σ.referent ty = some rty := hrty
    have hn : (⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of hf hq (by simp [paramNodes, hrty'])
    refine ⟨fun _ => typeFacts_hold hl hw _ _ _ _ hn rfl _ hst, fun _ y hy _ => ?_⟩
    obtain ⟨-, -, hnames⟩ := typeFacts_form hst
    rw [hnames y hy]
    obtain ⟨pl, h, hpl, hh, hty, -, href⟩ := hplaced x ty true hq
    obtain ⟨-, q, rty2, hq2, hrty2, hct⟩ := href rfl
    rw [entry_amp_content hl hf hq hrty2 hpl hh hq2 hct hty]
    rfl

theorem entryRoots_covered (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryWith σ sig a check) : ∃ v, CoversUnder σ (entryRoots σ sig) a v :=
  ⟨_, entryRoots_covered_at hl ha⟩

/-- Under every valuation that covers the entry's roots a parameter's entry
version holds what its place holds. -/
theorem entryRoots_root_content {sig : EntrySig σ} {a : ArrivalAt σ} (ha : EntryWith σ sig a check)
    (w : SValuation) (hw : CoversUnder σ (entryRoots σ sig) a w) {x : String} {ty : σ.Ty} {r : Bool}
    {pl : Place} {h : Held} (hp : (x, ty, r) ∈ sig.params) (hpl : a.place x = some pl)
    (hh : a.store.get? pl = some h) :
    contentIn (evalAll σ w (entryRoots σ sig)) (entryVerName x) = some h := by
  have hf := ha.1
  obtain ⟨p', hp', hra⟩ := hw.2.2.2.1 (x, entryVerName x) (entryRoots_root_param hf hp)
  have hpp : p' = pl := Option.some.inj (hp'.symm.trans hpl)
  subst hpp
  unfold RootAgreement at hra
  rw [formal?_of_name (entryRoots_names_param hf hp)] at hra
  exact hra.1.symm.trans hh

/-- A name the entry's roots give a root is a parameter, its own root. -/
theorem entryRoots_names_mem {sig : EntrySig σ} (hf : sig.formed = true) {x r : String}
    (h : (entryRoots σ sig).names.lookup x = some r) : r = x ∧ ∃ ty b, (x, ty, b) ∈ sig.params := by
  have hm := mem_of_lookup _ h
  rw [(entryRoots_shape hf).names] at hm
  obtain ⟨⟨x', ty, b⟩, hp, hpe⟩ := List.mem_map.1 hm
  obtain ⟨h1, h2⟩ := Prod.mk.inj hpe
  subst h1
  exact ⟨h2.symm, ty, b, List.mem_reverse.1 hp⟩

theorem entryRoots_heldAt {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryWith σ sig a check) (xs : List String) :
    HeldAt σ (entryRoots σ sig) a xs := by
  have hf := ha.1
  obtain ⟨-, -, -, hplaced, -, -, -⟩ := ha
  unfold HeldAt heldAt
  rw [List.all_eq_true]
  intro x _
  cases hlk : (entryRoots σ sig).names.lookup x with
  | none => rfl
  | some r =>
    obtain ⟨hr, ty, b, hp⟩ := entryRoots_names_mem hf hlk
    subst hr
    have hrv := entryRoots_rootVer_param hf hp
    obtain ⟨pl, h, hpl, hh, -, -, -⟩ := hplaced _ _ _ hp
    simp [hrv, hpl, hh]

/-- Each name of a parameter of an entry arrival has its root in the entry
frame, and the point frame of any valuation covering the entry's roots gives
it the same root; no other name has one in either. -/
theorem entryRoots_frame {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryWith σ sig a check) (w : SValuation) (hw : CoversUnder σ (entryRoots σ sig) a w) (y : String) :
    (entryFrame σ sig a).lookup y = (pointFrame σ (entryRoots σ sig) w a).lookup y := by
  have hf := ha.1
  have sh := entryRoots_shape hf
  obtain ⟨h1, h2, h3⟩ := params_apart hf
  have hplaced := ha.2.2.2.1
  have hplace := hw.2.1
  by_cases hy : ∃ p ∈ sig.params, p.1 = y
  · obtain ⟨⟨x, ty, r⟩, hp, rfl⟩ := hy
    obtain ⟨pl, h, hpl, hh, -, -, -⟩ := hplaced x ty r hp
    have hE := entryFrame_lookup hf hp hpl hh
    have hnames := entryRoots_names_param hf hp
    have hrv := entryRoots_rootVer_param hf hp
    have hnodeTy : ∀ n ∈ (entryRoots σ sig).nodes, n.name = entryVerName x → n.ty = ty := by
      intro n hn hnn
      rw [sh.nodes] at hn
      obtain ⟨q, hq, hnq⟩ := List.mem_flatMap.1 hn
      have hq' := List.mem_reverse.1 hq
      rcases name_of_paramNodes hnq with h | ⟨hr, h | h⟩ <;> rw [h] at hnn
      · have hqe := eq_of_name (·.1) (List.pairwise_map.2 h1) hq' hp (entryVerName_inj hnn)
        subst hqe
        cases r with
        | false =>
          simp only [paramNodes, List.mem_singleton] at hnq
          rw [hnq]
        | true =>
          simp only [paramNodes] at hnq
          split at hnq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnq
            rcases hnq with hnq | hnq | hnq <;> subst hnq
            · rfl
            · exact absurd h (amp_ne_entry _ _)
            · exact absurd (entryVerName_inj h).symm (ne_referentName x)
          · simp at hnq
      · exact absurd hnn (amp_ne_entry _ _)
      · exact absurd (entryVerName_inj hnn).symm (h2 _ hp q hq' hr)
    have hnode : ∃ n ∈ (entryRoots σ sig).nodes, n.name = entryVerName x := by
      rw [sh.nodes]
      cases r with
      | false =>
        exact ⟨_, List.mem_flatMap.2 ⟨(x, ty, false), List.mem_reverse.2 hp, List.mem_singleton_self _⟩, rfl⟩
      | true =>
        obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 ((h3 _ hp).2)
        have hrty' : σ.referent ty = some rty := hrty
        exact ⟨⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩,
          List.mem_flatMap.2 ⟨(x, ty, true), List.mem_reverse.2 hp, by simp [paramNodes, hrty']⟩, rfl⟩
    have hty : (entryRoots σ sig).tyOf (entryVerName x) = some ty := by
      unfold State.tyOf State.node?
      cases hfind : (entryRoots σ sig).nodes.find? (·.name == entryVerName x) with
      | none =>
        obtain ⟨n, hn, hnn⟩ := hnode
        have := List.find?_eq_none.1 hfind n hn
        simp [hnn] at this
      | some m =>
        have hm := List.mem_of_find?_eq_some hfind
        have hmn : m.name = entryVerName x := by simpa using List.find?_some hfind
        rw [Option.map_some, hnodeTy m hm hmn]
    have hcontent := entryRoots_root_content ha w hw hp hpl hh
    have hpe : pointEntry σ (entryRoots σ sig) w x = some { name := x, root := pl.root, held := h, ty } := by
      simp only [pointEntry, hnames, hrv, hplace, hpl, hcontent, hty]
    rw [hE, pointFrame_lookup_of hnames hpe]
  · have hE : (entryFrame σ sig a).lookup y = none := by
      unfold RelFrame.lookup
      refine find_name_none RootEntry.name _ ?_
      intro b hb hby
      obtain ⟨q, hq, hbq, -⟩ := entryFrame_name hb
      exact hy ⟨q, hq, hbq.symm.trans hby⟩
    have hn : (entryRoots σ sig).names.lookup y = none := by
      cases hl' : (entryRoots σ sig).names.lookup y with
      | none => rfl
      | some r =>
        exfalso
        have hm := mem_of_lookup _ hl'
        rw [sh.names] at hm
        obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
        exact hy ⟨q, List.mem_reverse.1 hq, (Prod.mk.inj hqe).1⟩
    have hpe : pointEntry σ (entryRoots σ sig) w y = none := by
      simp only [pointEntry, hn]
    rw [hE, pointFrame_lookup_none hpe]

/-! ## The reads of the entry's clauses -/

/-- What holds under a prefix of binders in a frame holds in the frame with
other roots, where each name has the same root. -/
theorem underBinders_roots {τ : RelSetting} (rs : List (RootEntry τ)) {P Q : RelFrame τ → Prop}
    (hPQ : ∀ f : RelFrame τ, (∀ y, f.lookup y = ({ f with roots := rs } : RelFrame τ).lookup y) →
      P f → Q { f with roots := rs }) :
    ∀ (bs : List Binder) (f : RelFrame τ),
      (∀ y, f.lookup y = ({ f with roots := rs } : RelFrame τ).lookup y) →
      underBinders τ P f bs → underBinders τ Q { f with roots := rs } bs
  | [], f, h, H => hPQ f h H
  | b :: bs, f, h, H => by
    simp only [underBinders] at H ⊢
    intro lo hi hlo hhi z h1 h2
    have e : ∀ t, evalInt τ f t = evalInt τ { f with roots := rs } t := fun t => by
      unfold evalInt
      rw [evalVal_roots f rs t (fun y _ _ => h y)]
    exact underBinders_roots rs hPQ bs (f.bind b.var z) h
      (H lo hi ((e b.lo).trans hlo) ((e b.hi).trans hhi) z h1 h2)

/-- A read available in a frame is available in the frame with other roots,
where each name has the same root. -/
theorem available_roots {f : RelFrame σ.toRelSetting} (rs : List (RootEntry σ.toRelSetting))
    (h : ∀ y, f.lookup y = ({ f with roots := rs } : RelFrame σ.toRelSetting).lookup y) {u : ReadUse}
    (H : u.available σ f) : u.available σ { f with roots := rs } := by
  unfold ReadUse.available at H ⊢
  cases hs : u.selection with
  | none =>
    simp only [hs] at H ⊢
    refine ⟨?_, fun e he => H.2 e ((h _).trans he)⟩
    have H1 := H.1
    unfold readHolds at H1 ⊢
    rw [← readAt_roots f rs (.name u.root) false (fun y _ _ => h y),
      ← evalVal_roots f rs (.name u.root) (fun y _ _ => h y)]
    exact H1
  | some b =>
    simp only [hs] at H ⊢
    obtain ⟨e, ty, w, he, hv, hty, hcap, hsh, hub⟩ := H
    refine ⟨e, ty, w, (h _).symm.trans he, hv, hty, hcap, hsh, ?_⟩
    refine underBinders_roots rs ?_ u.scope f h hub
    intro g hg hp
    have e : ∀ t, evalInt σ.toRelSetting { g with roots := rs } t = evalInt σ.toRelSetting g t := fun t => by
      unfold evalInt
      rw [evalVal_roots g rs t (fun y _ _ => hg y)]
    simp only [e]
    exact hp

/-- The one path of a reference parameter's reference. -/
def paramTarget (σ : StateSetting) (sig : EntrySig σ) (x : String) : RefTarget :=
  { cond := [], root := referentName x, ver := entryVerName (referentName x), path := [],
    capture := ((formalReads σ sig x).mode.map Capture.formal).getD .plain }

theorem entry_canon {sig : EntrySig σ} (hf : sig.formed = true) (x : String) :
    (entryRoots σ sig).canon x = x := by
  unfold State.canon
  rw [(entryRoots_shape hf).aliases]
  rfl

theorem entry_node? {sig : EntrySig σ} (hf : sig.formed = true) {q : String × σ.Ty × Bool}
    (hq : q ∈ sig.params) {n : SNode σ} (hn : n ∈ paramNodes σ sig q) :
    (entryRoots σ sig).node? n.name = some n :=
  node?_of_mem (entryRoots_noRepeat hf) (entryRoots_node_of hf hq hn)

/-- A by-value parameter's value has no path. -/
theorem entry_val_targets {sig : EntrySig σ} (hf : sig.formed = true) {x : String} {ty : σ.Ty}
    (hp : (x, ty, false) ∈ sig.params) : ∀ n, (entryRoots σ sig).targetsOf n (entryVerName x) = []
  | 0 => rfl
  | n + 1 => by
    have hn := entry_node? hf hp (n := ⟨entryVerName x, .ver .base, ty⟩) (by simp [paramNodes])
    simp only at hn
    simp only [State.targetsOf, State.targetsVia, entry_canon hf, hn]
    rfl

/-- A reference parameter's value has its one path. -/
theorem entry_ref_targets {sig : EntrySig σ} (hf : sig.formed = true) {x : String} {ty rty : σ.Ty}
    (hp : (x, ty, true) ∈ sig.params) (hrty : σ.referent ty = some rty) :
    (entryRoots σ sig).targetsOf (entryRoots σ sig).nodes.length (entryVerName x) = [paramTarget σ sig x] := by
  have m1 : (⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩ : SNode σ) ∈ paramNodes σ sig (x, ty, true) := by
    simp [paramNodes, hrty]
  have m2 : (⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ : SNode σ) ∈ paramNodes σ sig (x, ty, true) := by
    simp [paramNodes, hrty]
  have hn1 := entry_node? hf hp m1
  have hn2 := entry_node? hf hp m2
  simp only at hn1 hn2
  have hlen : 2 ≤ (entryRoots σ sig).nodes.length :=
    two_le_length (entryRoots_node_of hf hp m1) (entryRoots_node_of hf hp m2)
      (fun h => amp_ne_entry x x (congrArg SNode.name h).symm)
  obtain ⟨n, hn⟩ : ∃ n, (entryRoots σ sig).nodes.length = n + 1 + 1 :=
    ⟨(entryRoots σ sig).nodes.length - 2, by omega⟩
  rw [hn]
  simp only [State.targetsOf, State.targetsVia, entry_canon hf, hn1, hn2, State.targetInputs, paramRef,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, id_eq]
  try rfl

/-- The run a reference parameter's referent projects is the parameter's
reference, where the state reads that referent as the signature says. -/
theorem param_projection {sig : EntrySig σ} {T : State σ} {x : String}
    (formal : T.formal? (referentName x) = some (formalReads σ sig x)) :
    T.projectionOf (referentName x) = (sig.ranges.lookup x).bind fun _ => some ("&" ++ x) := by
  unfold State.projectionOf
  rw [formal]
  show ((guard ((sig.ranges.lookup x).isSome = true) >>= fun _ => some ("&" ++ x)) : Option String) = _
  cases sig.ranges.lookup x <;> rfl

/-- The path of a reference parameter's reference reaches what the reference
names, in each state that places the parameter's referent where the reference
was captured and keeps the reference's content. -/
theorem paramTarget_at {sig : EntrySig σ} {T : State σ} {w : SValuation} {x ver : String} {rty cur : σ.Ty}
    {q : Place} {h : Held} {entry : Store} (hplace : w.place (referentName x) = some q)
    (hrv : T.rootVer (referentName x) = some ver) (hiv : T.isVer ver = true) (htyq : T.tyOf ver = some cur)
    (alike : σ.sameTy rty cur = true)
    (hproj : T.projectionOf (referentName x) = (sig.ranges.lookup x).bind fun _ => some ("&" ++ x))
    (hcont : contentIn (evalAll σ w T) ("&" ++ x) = some h)
    (hct : captureTyped σ rty (sig.ranges.lookup x) entry q h = true) (s : Store) :
    targetAt σ T w s (paramTarget σ sig x) h rty = true := by
  unfold targetAt paramTarget
  cases h with
  | owned w' => simp [captureTyped] at hct
  | ref q' =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at hct
    obtain ⟨⟨hnone, hqq⟩, -⟩ := hct
    subst hqq
    have hm : sig.ranges.lookup x = none := Option.isNone_iff_eq_none.1 hnone
    have hmd : (formalReads σ sig x).mode = none := hm
    rw [hm] at hproj
    simp only [Option.bind_none] at hproj
    simp [hplace, hrv, hiv, htyq, hproj, hmd, parentIn, pathTy, selectedPlace, alike]
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at hct
    obtain ⟨⟨⟨⟨hsome, hqq⟩, hnd⟩, -⟩, hel⟩ := hct
    replace hnd := placesApart_nodup hnd
    subst hqq
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hsome
    have hmd : (formalReads σ sig x).mode = some m := hm
    rw [hm] at hproj
    simp only [Option.bind_some] at hproj
    cases he : σ.element rty with
    | none =>
      rw [he] at hel
      cases hel
    | some el =>
      rw [he] at hel
      have hall : (es.all fun q' => b.covers q' &&
          ((T.rangeSource (referentName x) "").versionPath (some b.toPlace) (some (.range b es ks)) q').isSome) =
            true := by
        rw [List.all_eq_true]
        intro q' hq'
        have hcov := ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 hel q' hq')).1
        have hself : q'.covers q' = true := by simp [Place.covers, List.isPrefixOf_iff_prefix]
        obtain ⟨e, he'⟩ := Option.isSome_iff_exists.1
          (List.find?_isSome.2 ⟨q', hq', hself⟩ : (es.find? fun e => e.covers q').isSome = true)
        rw [hcov, Bool.true_and]
        simp [State.rangeSource, RangeSource.versionPath, hproj, he']
      simp only [hplace, hrv, hiv, htyq, hproj, parentIn, hcont, hall, hmd, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.map_some, Option.getD_some, List.isEmpty_nil, Bool.and_true]
      simp [hnd, he, Capture.isRun, Capture.mode?, Capture.leadsTo]

/-- The path of a reference parameter's reference reaches what its place
holds. -/
theorem entry_targetAt (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ} (ha : EntryWith σ sig a check)
    {w : SValuation} (hw : CoversUnder σ (entryRoots σ sig) a w) {x : String} {ty rty : σ.Ty} {pl q : Place}
    {h : Held} (hp : (x, ty, true) ∈ sig.params) (hrty : σ.referent ty = some rty)
    (hpl : a.place x = some pl) (hh : a.store.get? pl = some h) (hq : a.place (referentName x) = some q)
    (hct : captureTyped σ rty (sig.ranges.lookup x) a.entry q h = true) (s : Store) :
    targetAt σ (entryRoots σ sig) w s (paramTarget σ sig x) h rty = true := by
  have hf := ha.1
  have hplace : w.place (referentName x) = some q := by
    rw [hw.2.1]
    exact hq
  have hrv := entryRoots_rootVer_ref hf hp
  have hiv := (entryRoots_root_mem hf (entryRoots_root_mem_ref hf hp)).2
  have hn : (⟨entryVerName (referentName x), .ver .base, rty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of hf hp (by simp [paramNodes, hrty])
  have htyq : (entryRoots σ sig).tyOf (entryVerName (referentName x)) = some rty := entry_tyOf hl hf hn
  have hn1 : (⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of hf hp (by simp [paramNodes, hrty])
  have hcont : contentIn (evalAll σ w (entryRoots σ sig)) ("&" ++ x) = some h :=
    (entry_content hl hf w hn1).symm.trans (entryRoots_root_content ha w hw hp hpl hh)
  exact paramTarget_at hplace hrv hiv htyq (hl.same_ty_refl rty) (param_projection (entry_formal hf hp).2) hcont hct s

/-- The reads of the entry's clauses have their sources in the entry's roots
under every valuation that covers them. -/
theorem entryRoots_sources (hl : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (ha : EntryWith σ sig a check) (w : SValuation) (hw : CoversUnder σ (entryRoots σ sig) a w) :
    ReadSources σ (entryRoots σ sig) w a (entryUses σ sig) := by
  have hf := ha.1
  have hplaced := ha.2.2.2.1
  have hav := ha.2.2.2.2.2.2.2
  have hfr := entryRoots_frame ha w hw
  unfold ReadSources
  intro f u hu
  refine ⟨?_, available_roots (f := entryFrame σ sig a) (pointFrame σ (entryRoots σ sig) w a).roots hfr (hav u hu), ?_⟩
  · intro x _ _ _
    rw [ha.2.1]
  intro b _ r ver hr hver hrt
  obtain ⟨hrx, ty, c, hp⟩ := entryRoots_names_mem hf hr
  subst hrx
  have hv := Option.some.inj (hver.symm.trans (entryRoots_rootVer_param hf hp))
  subst hv
  obtain ⟨pl, h, hpl, hh, -, -, href⟩ := hplaced _ ty c hp
  cases c with
  | false =>
    exfalso
    unfold State.readsTarget State.singleTarget State.hasAlternatives at hrt
    rw [entry_val_targets hf hp] at hrt
    cases hrt
  | true =>
    obtain ⟨-, q, rty, hq, hrty, hct⟩ := href rfl
    refine ⟨_, rty, (hfr u.root).symm.trans (entryFrame_lookup hf hp hpl hh), hrty, ?_⟩
    unfold SelectedSource
    refine ⟨paramTarget σ sig u.root, ?_, entry_targetAt hl ha hw hp hrty hpl hh hq hct _⟩
    rw [entry_ref_targets hf hp hrty]
    rfl

/-- Entry coverage only needs the typed observations. The caller determines
which pairs must be separate. -/
theorem entryWith_covered (hT : TransfersExtend) (hR : ReadMapMeans) (hV : ValuesForCovered)
    {sig : EntrySig σ} {a : ArrivalAt σ} (hl : StateLaws σ) (ha : EntryWith σ sig a check) :
    Covers σ (stateAtEntry σ sig) a := by
  exact entryCovered_of_roots hT hR hV hl ha (entryRoots_wellFormed hl ha.1) (entryRoots_rootVer ha.1)
    (entryRoots_apart ha.1 _) (entryRoots_heldAt ha _) (entryRoots_covered hl ha)
    (entryRoots_sources hl ha) (entryRoots_frame ha)

/-- Piece 5: the entry state covers every entry arrival. -/
theorem entryCovered_of (hT : TransfersExtend) (hR : ReadMapMeans) (hV : ValuesForCovered) :
    EntryCovered := by
  intro σ sig a hl ha
  exact entryWith_covered hT hR hV hl ha

end StateProof
end Kernel
