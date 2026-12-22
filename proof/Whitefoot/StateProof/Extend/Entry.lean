import Whitefoot.StateProof.Extend.Writes
import Whitefoot.StateProof.Extend.ValuesFor

/-!
# The entry state is well formed: `EntryWellFormed`

`entryRoots` adds each parameter's roots in turn. `EntryInv` says, of the
state after some of the parameters, that it is well formed and that every
node, name and known formal in it is one a passed parameter makes, so the
next parameter's names are new: the signature gives distinct names to its
parameters and their referents (`EntrySig.formed`). The entry state then
reads the names its clauses need (`valuesFor_inv`) and adds facts, each only
where the state can read it (`addMapped_wf`).
-/

namespace Kernel
namespace StateProof
namespace Extend

variable {σ : StateSetting}

/-! ## The names of a parameter's nodes -/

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

theorem entry_plain (x : String) : Plain (entryVerName x).toList :=
  plain_pre (pre := "entry ") ⟨by decide, by decide⟩ x

theorem amp_not_v (y : String) : ("&" ++ y).startsWith "v " = false := by
  cases h : ("&" ++ y).startsWith "v " with
  | false => rfl
  | true =>
    rw [String.startsWith_string_iff] at h
    obtain ⟨rest, h⟩ := h
    simp [String.toList_append, show "&".toList = ['&'] by decide,
      show "v ".toList = ['v', ' '] by decide] at h

theorem amp_noConst (hl : StateLaws σ) (x : String) : (σ.constant ("&" ++ x)).isNone = true := by
  cases hc : σ.constant ("&" ++ x) with
  | none => rfl
  | some _ =>
    refine absurd (by decide : '&' ∈ [' ', '#', '?', '^', '&']) (hl.const_names _ (by rw [hc]; rfl) '&' ?_)
    rw [String.toList_append, show "&".toList = ['&'] by decide]
    exact List.mem_cons_self

/-! ## One parameter -/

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

/-- What the signature says of the parameters `ps`: distinct names, none a
referent's root, and a reference type exactly for a reference parameter. -/
structure Params (ps : List (String × σ.Ty × Bool)) : Prop where
  apart : ps.Pairwise (fun p q => p.1 ≠ q.1)
  referents : ∀ p ∈ ps, ∀ q ∈ ps, q.2.2 = true → p.1 ≠ referentName q.1
  types : ∀ p ∈ ps, (σ.referent p.2.1).isSome = p.2.2

theorem params_of_formed {sig : EntrySig σ} (hf : sig.formed = true) : Params sig.params := by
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
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2

/-- The names of the nodes a parameter makes. -/
def OfParam (q : String × σ.Ty × Bool) (y : String) : Prop :=
  y = entryVerName q.1 ∨ (q.2.2 = true ∧ (y = "&" ++ q.1 ∨ y = entryVerName (referentName q.1)))

/-- The entry's roots after the parameters `qs`. -/
structure EntryInv (qs : List (String × σ.Ty × Bool)) (st : State σ) : Prop where
  wf : WF st
  nodes : ∀ y, st.has y = true → ∃ q ∈ qs, OfParam q y
  names : ∀ e ∈ st.names, ∃ q ∈ qs, e.2 = q.1
  known : ∀ e ∈ st.known, ∃ q ∈ qs, q.2.2 = true ∧ e.1 = referentName q.1
  aliases : st.aliases = []

theorem addNode_has_cases {st : State σ} {name : String} {k : NodeKind} {ty : σ.Ty} {y : String}
    (h : (st.addNode name k ty).has y = true) : y = name ∨ st.has y = true := by
  by_cases hy : y = name
  · exact Or.inl hy
  · unfold State.has at h ⊢
    rw [addNode_node?_ne st name k ty hy] at h
    exact Or.inr h

theorem addValue_has_cases {st : State σ} {name : String} {sv : SVal} {ty : σ.Ty} {y : String}
    (h : (st.addValue name sv ty).has y = true) : y = name ∨ st.has y = true :=
  addNode_has_cases ((kept_of_nodes (addValue_nodes st name sv ty).symm).has h)

theorem entryStep_inv (hl : StateLaws σ) (sig : EntrySig σ) {qs : List (String × σ.Ty × Bool)}
    {p : String × σ.Ty × Bool} {st : State σ} (hp : Params (qs ++ [p])) (h : EntryInv qs st) :
    EntryInv (qs ++ [p]) (entryStep σ sig st p) := by
  have hpin : p ∈ qs ++ [p] := List.mem_append_right _ (List.mem_singleton_self _)
  have hqin : ∀ q ∈ qs, q ∈ qs ++ [p] := fun q hq => List.mem_append_left _ hq
  have hpq : ∀ q ∈ qs, q.1 ≠ p.1 := fun q hq =>
    (List.pairwise_append.1 hp.apart).2.2 q hq p (List.mem_singleton_self _)
  have hold : ∀ y, st.has y = true → ∃ q ∈ qs ++ [p], OfParam q y := fun y hy => by
    obtain ⟨q, hq, hy'⟩ := h.nodes y hy
    exact ⟨q, hqin q hq, hy'⟩
  -- the parameter's own entry version is new
  have hx : st.has (entryVerName p.1) = false := by
    cases hh : st.has (entryVerName p.1) with
    | false => rfl
    | true =>
      obtain ⟨q, hq, hy | ⟨hr, hy | hy⟩⟩ := h.nodes _ hh
      · exact absurd (entryVerName_inj hy).symm (hpq q hq)
      · exact absurd hy.symm (amp_ne_entry _ _)
      · exact absurd (entryVerName_inj hy) (hp.referents p hpin q (hqin q hq) hr)
  -- a known formal is no parameter's root
  have hkx : ∀ e ∈ st.known, e.1 ≠ p.1 := by
    intro e he heq
    obtain ⟨q, hq, hr, hk⟩ := h.known e he
    rw [hk] at heq
    exact hp.referents p hpin q (hqin q hq) hr heq.symm
  have free : ∀ y, st.aliases.lookup y = none := by
    intro y
    rw [h.aliases]
    rfl
  have vname : ∀ y, st.has (entryVerName y) = false → VersionName st (entryVerName y) := fun y hy =>
    ⟨hy, free _, noConst_of_space hl (entry_plain y).1, not_v_of_plain (entry_plain y)⟩
  obtain ⟨x, ty, isRef⟩ := p
  dsimp only at hx hkx hpq
  cases isRef with
  | false =>
    show EntryInv _ { (st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x) with
      names := (x, x) :: ((st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x)).names }
    obtain ⟨r1, w1⟩ := newVersion_wf h.wf (root := x) (v := .base) (ty := ty) (vname x hx)
      (fun y hy => by cases hy) rfl
    have hhas : ∀ y, ((st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x)).has y = true →
        y = entryVerName x ∨ st.has y = true := fun y hy => addNode_has_cases hy
    generalize (st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x) = s1 at r1 w1 hhas ⊢
    refine ⟨addName_wf w1 x (by rw [r1.known]; exact hkx), fun y hy => ?_, fun e he => ?_, fun e he => ?_, ?_⟩
    · rcases hhas y hy with hy | hy
      · exact ⟨_, hpin, Or.inl hy⟩
      · exact hold y hy
    · have he' : e ∈ (x, x) :: s1.names := he
      rw [r1.names] at he'
      rcases List.mem_cons.1 he' with he' | he'
      · exact ⟨_, hpin, by rw [he']⟩
      · obtain ⟨q, hq, hqe⟩ := h.names e he'
        exact ⟨q, hqin q hq, hqe⟩
    · have he' : e ∈ s1.known := he
      rw [r1.known] at he'
      obtain ⟨q, hq, hqe⟩ := h.known e he'
      exact ⟨q, hqin q hq, hqe⟩
    · show s1.aliases = []
      rw [r1.aliases, h.aliases]
  | true =>
    obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 (hp.types _ hpin)
    have hrty' : σ.referent ty = some rty := hrty
    have hr0 : st.has (entryVerName (referentName x)) = false := by
      cases hh : st.has (entryVerName (referentName x)) with
      | false => rfl
      | true =>
        obtain ⟨q, hq, hy | ⟨hr, hy | hy⟩⟩ := h.nodes _ hh
        · exact absurd (entryVerName_inj hy).symm (hp.referents q (hqin q hq) _ hpin rfl)
        · exact absurd hy.symm (amp_ne_entry _ _)
        · exact absurd (referentName_inj (entryVerName_inj hy)).symm (hpq q hq)
    have ha0 : st.has ("&" ++ x) = false := by
      cases hh : st.has ("&" ++ x) with
      | false => rfl
      | true =>
        obtain ⟨q, hq, hy | ⟨hr, hy | hy⟩⟩ := h.nodes _ hh
        · exact absurd hy (amp_ne_entry _ _)
        · exact absurd (amp_inj hy).symm (hpq q hq)
        · exact absurd hy (amp_ne_entry _ _)
    have e : entryStep σ sig st (x, ty, true) =
        (let s1 := (st.addNode (entryVerName (referentName x)) (.ver .base) rty).setRoot (referentName x)
          (entryVerName (referentName x))
        let s2 := s1.addValue ("&" ++ x) (.ref [{
          cond := [], root := referentName x, ver := entryVerName (referentName x), path := [],
          capture := ((formalReads σ sig x).mode.map Capture.formal).getD .plain }]) ty
        let s3 := (s2.addNode (entryVerName x) (.ver (.value ("&" ++ x))) ty).setRoot x (entryVerName x)
        { s3 with names := (x, x) :: s3.names, known := (referentName x, formalReads σ sig x) :: s3.known }) := by
      simp only [entryStep, hrty', ↓reduceIte]
      try rfl
    rw [e]
    dsimp only
    -- the referent's root
    obtain ⟨r1, w1⟩ := newVersion_wf h.wf (root := referentName x) (v := .base) (ty := rty) (vname _ hr0)
      (fun y hy => by cases hy) rfl
    have v1 : ((st.addNode (entryVerName (referentName x)) (.ver .base) rty).setRoot (referentName x)
        (entryVerName (referentName x))).isVer (entryVerName (referentName x)) = true :=
      addNode_isVer (st := st) (ty := rty) (v := .base) (fun hh => by rw [hr0] at hh; cases hh)
    have hhas1 : ∀ y, ((st.addNode (entryVerName (referentName x)) (.ver .base) rty).setRoot (referentName x)
        (entryVerName (referentName x))).has y = true → y = entryVerName (referentName x) ∨ st.has y = true :=
      fun y hy => addNode_has_cases hy
    generalize (st.addNode (entryVerName (referentName x)) (.ver .base) rty).setRoot (referentName x)
      (entryVerName (referentName x)) = s1 at r1 w1 v1 hhas1 ⊢
    -- the reference
    have ha1 : s1.has ("&" ++ x) = false := by
      cases hh : s1.has ("&" ++ x) with
      | false => rfl
      | true =>
        rcases hhas1 _ hh with hy | hy
        · exact absurd hy (amp_ne_entry _ _)
        · rw [ha0] at hy
          cases hy
    have hops : ∀ c, c = (((formalReads σ sig x).mode.map Capture.formal).getD Capture.plain) → c.operands = [] := by
      intro c hc
      rw [hc]
      cases (formalReads σ sig x).mode <;> rfl
    generalize ((formalReads σ sig x).mode.map Capture.formal).getD Capture.plain = c at hops ⊢
    have hv := addValue_wf w1 (name := "&" ++ x) (ty := ty) (sv := .ref [{
        cond := [], root := referentName x, ver := entryVerName (referentName x), path := [], capture := c }])
      fun _ => ⟨by rw [r1.aliases]; exact free _, amp_noConst hl x, fun y hy => by
        have hy' : y ∈ entryVerName (referentName x) :: ((c.operands ++ []) ++ []) ++ [] := hy
        rw [hops c rfl] at hy'
        have hy2 : y ∈ [entryVerName (referentName x)] := hy'
        rw [List.mem_singleton.1 hy2]
        exact has_of_isVer v1, rfl, readNamed_of_not_v (amp_not_v x)⟩
    have hval := addValue_isVal (st := s1) (name := "&" ++ x) (ty := ty) (sv := .ref [{
        cond := [], root := referentName x, ver := entryVerName (referentName x), path := [], capture := c }])
      (fun hh => by rw [ha1] at hh; cases hh)
    have hty : (s1.addValue ("&" ++ x) (.ref [{
        cond := [], root := referentName x, ver := entryVerName (referentName x), path := [], capture := c }])
        ty).tyOf ("&" ++ x) = some ty :=
      (kept_of_nodes (addValue_nodes s1 _ _ ty)).tyOf ty (tyOf_of_node? (addNode_node?_self s1 _ _ ty ha1))
    have hal2 := addValue_aliases s1 ("&" ++ x) (.ref [{
        cond := [], root := referentName x, ver := entryVerName (referentName x), path := [], capture := c }]) ty
    have hhas2 : ∀ y, (s1.addValue ("&" ++ x) (.ref [{
        cond := [], root := referentName x, ver := entryVerName (referentName x), path := [], capture := c }])
        ty).has y = true → y = "&" ++ x ∨ s1.has y = true := fun y hy => addValue_has_cases hy
    generalize s1.addValue ("&" ++ x) (.ref [{
        cond := [], root := referentName x, ver := entryVerName (referentName x), path := [], capture := c }]) ty =
      s2 at hv hval hty hal2 hhas2 ⊢
    obtain ⟨r2, w2⟩ := hv
    -- the parameter's root
    have hx2 : s2.has (entryVerName x) = false := by
      cases hh : s2.has (entryVerName x) with
      | false => rfl
      | true =>
        rcases hhas2 _ hh with hy | hy
        · exact absurd hy.symm (amp_ne_entry _ _)
        · rcases hhas1 _ hy with hy | hy
          · exact absurd (entryVerName_inj hy) (ne_referentName x)
          · rw [hx] at hy
            cases hy
    obtain ⟨r3, w3⟩ := newVersion_wf w2 (root := x) (ver := entryVerName x) (v := .value ("&" ++ x)) (ty := ty)
      ⟨hx2, by rw [hal2, r1.aliases]; exact free _, noConst_of_space hl (entry_plain x).1,
        not_v_of_plain (entry_plain x)⟩ (fun y hy => by
          have hy' : y ∈ ["&" ++ x] := hy
          rw [List.mem_singleton.1 hy']
          exact has_of_isVal hval) (by
        show (s2.isVal ("&" ++ x) && (s2.tyOf ("&" ++ x)).any (σ.sameTy ty)) = true
        rw [hval, hty, Bool.true_and]
        exact hl.same_ty_refl ty)
    have hhas3 : ∀ y, ((s2.addNode (entryVerName x) (.ver (.value ("&" ++ x))) ty).setRoot x
        (entryVerName x)).has y = true → y = entryVerName x ∨ s2.has y = true := fun y hy => addNode_has_cases hy
    generalize (s2.addNode (entryVerName x) (.ver (.value ("&" ++ x))) ty).setRoot x (entryVerName x) = s3
      at r3 w3 hhas3 ⊢
    have hnames : s3.names = st.names := by rw [r3.names, r2.names, r1.names]
    have hknown : s3.known = st.known := by rw [r3.known, r2.known, r1.known]
    have hkept : Kept s1 s3 := fun y n hy => r3.adds.kept y n (r2.adds.kept y n hy)
    refine ⟨?_, fun y hy => ?_, fun e he => ?_, fun e he => ?_, ?_⟩
    · refine w3.sameNodes rfl w3.facts w3.rootsVer w3.carried ?_ w3.aliases fun e he => ?_
      · show noRepeat (((referentName x, formalReads σ sig x) :: s3.known).map (·.1)) = true
        rw [List.map_cons]
        refine noRepeat_cons_of (fun hm => ?_) w3.knownNodup
        obtain ⟨e, he, heq⟩ := List.mem_map.1 hm
        rw [hknown] at he
        obtain ⟨q, hq, _, hk⟩ := h.known e he
        rw [hk] at heq
        exact hpq q hq (referentName_inj heq)
      · have he' : e ∈ (referentName x, formalReads σ sig x) :: s3.known := he
        rcases List.mem_cons.1 he' with he' | he'
        · subst he'
          refine ⟨?_, hkept.isVer v1, r3.adds.kept.isVal hval⟩
          show ((x, x) :: s3.names).any (·.2 == referentName x) = false
          rw [List.any_cons, hnames, Bool.or_eq_false_iff]
          refine ⟨beq_eq_false_iff_ne.2 (ne_referentName x), ?_⟩
          rw [List.any_eq_false]
          intro e he hee
          obtain ⟨q, hq, hqe⟩ := h.names e he
          have := beq_iff_eq.1 hee
          rw [hqe] at this
          exact hp.referents q (hqin q hq) _ hpin rfl this
        · have k := w3.known e he'
          refine ⟨?_, k.entry, k.capture⟩
          show ((x, x) :: s3.names).any (·.2 == e.1) = false
          rw [List.any_cons, k.unnamed, Bool.or_false]
          rw [hknown] at he'
          exact beq_eq_false_iff_ne.2 fun hr => hkx e he' hr.symm
    · rcases hhas3 y hy with hy | hy
      · exact ⟨_, hpin, Or.inl hy⟩
      rcases hhas2 y hy with hy | hy
      · exact ⟨_, hpin, Or.inr ⟨rfl, Or.inl hy⟩⟩
      rcases hhas1 y hy with hy | hy
      · exact ⟨_, hpin, Or.inr ⟨rfl, Or.inr hy⟩⟩
      · exact hold y hy
    · have he' : e ∈ (x, x) :: s3.names := he
      rw [hnames] at he'
      rcases List.mem_cons.1 he' with he' | he'
      · exact ⟨_, hpin, by rw [he']⟩
      · obtain ⟨q, hq, hqe⟩ := h.names e he'
        exact ⟨q, hqin q hq, hqe⟩
    · have he' : e ∈ (referentName x, formalReads σ sig x) :: s3.known := he
      rw [hknown] at he'
      rcases List.mem_cons.1 he' with he' | he'
      · exact ⟨_, hpin, rfl, by rw [he']⟩
      · obtain ⟨q, hq, hqe⟩ := h.known e he'
        exact ⟨q, hqin q hq, hqe⟩
    · show s3.aliases = []
      rw [r3.aliases, hal2, r1.aliases, h.aliases]

theorem entryFold_inv (hl : StateLaws σ) (sig : EntrySig σ) : ∀ (ps qs : List (String × σ.Ty × Bool)) (st : State σ),
    Params (qs ++ ps) → EntryInv qs st → EntryInv (qs ++ ps) (ps.foldl (entryStep σ sig) st)
  | [], qs, st, _, h => by
    rw [List.append_nil]
    exact h
  | p :: ps, qs, st, hp, h => by
    have he : qs ++ p :: ps = (qs ++ [p]) ++ ps := by simp
    rw [he] at hp ⊢
    rw [List.foldl_cons]
    have hsub : ∀ a ∈ qs ++ [p], a ∈ (qs ++ [p]) ++ ps := fun a ha => List.mem_append_left _ ha
    exact entryFold_inv hl sig ps (qs ++ [p]) _ hp (entryStep_inv hl sig
      ⟨(List.pairwise_append.1 hp.apart).1, fun a ha b hb => hp.referents a (hsub a ha) b (hsub b hb),
        fun a ha => hp.types a (hsub a ha)⟩ h)

/-- The empty state is well formed. -/
theorem empty_wf : WF ({} : State σ) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;> intro a ha <;> cases ha

theorem entryRoots_wf (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) : WF (entryRoots σ sig) := by
  rw [entryRoots_eq]
  have h := entryFold_inv hl sig sig.params [] {} (params_of_formed hf)
    ⟨empty_wf, fun y hy => by cases hy, fun e he => by cases he, fun e he => by cases he, rfl⟩
  exact h.wf

/-! ## The entry state -/

/-- A fold of steps that keep a state well formed keeps it well formed. -/
theorem wf_foldl {α : Type} {g : State σ → α → State σ} {l : List α} {st : State σ} (w : WF st)
    (hg : ∀ s, WF s → ∀ a ∈ l, WF (g s a)) : WF (l.foldl g st) :=
  foldl_inv WF l (fun s a ha h => hg s h a ha) st w

theorem entryWellFormed : EntryWellFormed := by
  intro σ hl sig hf
  have w0 := entryRoots_wf hl hf
  apply WF.wellFormed
  unfold stateAtEntry
  dsimp only
  split
  next st m heq =>
    have h : MapInv (entryRoots σ sig) (st, m) := by
      rw [← heq]
      exact valuesFor_inv hl w0 _ _ _
    refine wf_foldl (wf_foldl h.wf ?_) ?_
    · intro s ws a _
      obtain ⟨c, i⟩ := a
      exact (addMapped_wf ws _ _ _ _ none (Or.inl rfl)).2
    · intro s ws a _
      obtain ⟨⟨x, isRef, binder, c⟩, i⟩ := a
      dsimp only
      split
      · exact (addMapped_wf ws _ _ _ _ none (Or.inl rfl)).2
      · exact ws

end Extend
end StateProof
end Kernel
