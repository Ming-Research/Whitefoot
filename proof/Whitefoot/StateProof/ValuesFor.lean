module

public import Whitefoot.StateProof.PointReads
public import Whitefoot.StateProof.FrozenValue
public import Whitefoot.StateProof.CallReads

/-!
# The values a point reads keep an arrival covered (piece 4b)

`State.valuesFor` makes the values the clauses at a point read. This file
proves `ValuesForCovered`: the state it gives covers the arrival, each name
and each referent it maps has the content the point's frame reads, and the
map agrees with that frame on every clause it rewrites.

`StateProof/PointReads.lean` gives this but for one case. Where a reference
is a formal's own capture, the version of its referent agrees with the store
at what the formal lists alone, and `State.knownSelection` lets a clause read
that version where the formal lists a read that observes its place, the frozen
positions kept (`State.observes`). `own_ok` proves the case: a kept position has at the
point the value it was fixed to at entry (`Frozen.value_kept`), so the
clause's steps lie within the formal's (`outer_steps`), and the version is
observed along them as the store is (`Frozen.refine`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace PointValues

open Growing PointReads Frozen ReadMapProof

variable {σ : StateSetting}

/-! ## The frame of an activation's arguments -/

/-- An argument's root in the frame `frozenIndex` reads. -/
def argEntry (st : State σ) (memo : List (String × Option Held)) (x : String) : Option (RootEntry (frz σ)) :=
  match st.tyOf (entryVerName x), contentIn memo (entryVerName x) with
  | some ty, some h => some { name := x, root := .binding ([], 0) x, held := h, ty }
  | _, _ => none

/-- The frame `frozenIndex` reads. -/
def argFrame (st : State σ) (entry : Store) (memo : List (String × Option Held)) (ps : List String) :
    RelFrame (frz σ) :=
  { entry, now := entry, history := (), roots := ps.filterMap (argEntry st memo) }

theorem frozen_eq (st : State σ) (entry : Store) (memo : List (String × Option Held)) (d : FormalReads) :
    frozenIndex st entry memo d = fun t => evalInt (frz σ) (argFrame st entry memo d.params) t := rfl

theorem argEntry_name {st : State σ} {memo : List (String × Option Held)} {x : String} {e : RootEntry (frz σ)}
    (h : argEntry st memo x = some e) : e.name = x := by
  unfold argEntry at h
  split at h
  · cases h
    rfl
  · cases h

theorem arg_find (st : State σ) (memo : List (String × Option Held)) (x : String) :
    ∀ ps : List String, (ps.filterMap (argEntry st memo)).find? (·.name == x) =
      if x ∈ ps then argEntry st memo x else none
  | [] => rfl
  | p :: ps => by
    have ih := arg_find st memo x ps
    cases ha : argEntry st memo p with
    | none =>
      rw [List.filterMap_cons_none ha, ih]
      by_cases hx : x = p
      · subst hx
        rw [ha]
        split <;> split <;> rfl
      · simp only [List.mem_cons, hx, false_or]
    | some e =>
      have hn := argEntry_name ha
      rw [List.filterMap_cons_some ha, List.find?_cons]
      by_cases hx : x = p
      · subst hx
        rw [hn, beq_self_eq_true]
        rw [ite_eq_left List.mem_cons_self]
        exact ha.symm
      · rw [hn, beq_eq_false_iff_ne.2 (fun h => hx h.symm)]
        simp only [List.mem_cons, hx, false_or]
        exact ih

theorem arg_lookup (st : State σ) (entry : Store) (memo : List (String × Option Held)) (ps : List String)
    (x : String) : (argFrame st entry memo ps).lookup x = if x ∈ ps then argEntry st memo x else none :=
  arg_find st memo x ps

/-- A formal's region of a read, by the positions of that frame. -/
theorem region_eq (st : State σ) (entry : Store) (memo : List (String × Option Held)) (d : FormalReads)
    (req : Bool) (b : ReadUse) :
    b.region σ d req (frozenIndex st entry memo d) =
      b.term.observation (posR (argFrame st entry memo d.params) (b.keepPosition σ d req)) := rfl

theorem region_mem {d : FormalReads} {eval : Term → Option Int} {req : Bool} {b : ReadUse}
    (hb : b ∈ if req = true then d.requirements else d.postconditions) (hs : b.selection = some false) :
    b.region σ d req eval ∈ d.regions σ eval false := by
  have hf : ∀ l : List ReadUse, b ∈ l → b ∈ l.filter fun u => false || u.selection == some false := fun l hl =>
    List.mem_filter.2 ⟨hl, by rw [hs]; rfl⟩
  unfold FormalReads.regions
  dsimp only
  cases req with
  | true =>
    rw [ite_eq_left rfl] at hb
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (hf _ hb)))
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hb
    exact List.mem_append_right _ (List.mem_map_of_mem (hf _ hb))

/-! ## Two occurrences of one read -/

theorem same_parts {u b : ReadUse} (h : u.same b = true) :
    u.selection = b.selection ∧ u.term = b.term := by
  unfold ReadUse.same at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.2, rel_term_beq_eq _ _ h.1.2⟩

/-! ## The reads of a subscript -/

mutual
/-- Each name an expression holds, but for the variables of its scope, is the
root of a read it makes. -/
theorem uses_root (bs : List Binder) : ∀ (t w : Term) (x : String), x ∈ Frames.occ t →
    (bs.any fun b => b.var == x) = false → ∃ u ∈ Term.usesIn bs w t, u.root = x
  | .lit .., _, _, h, _ => nomatch h
  | .flt .., _, _, h, _ => nomatch h
  | .name y, w, x, h, hb => by
    have hy : x = y := List.mem_singleton.1 h
    subst hy
    refine ⟨⟨bs, x, w, none⟩, ?_, rfl⟩
    unfold Term.usesIn
    rw [hb]
    exact List.mem_singleton.2 rfl
  | .entry t, w, x, h, hb => uses_root bs t w x h hb
  | .field t _, w, x, h, hb => uses_root bs t w x h hb
  | .payload t _ _, w, x, h, hb => uses_root bs t w x h hb
  | .measure t _, w, x, h, hb => uses_root bs t w x h hb
  | .deref t, w, x, h, hb => by
    have ih := uses_root bs t w x h hb
    cases t with
    | name y => exact ⟨⟨bs, y, w, some false⟩, List.mem_singleton.2 rfl, (List.mem_singleton.1 h).symm⟩
    | entry s =>
      cases s with
      | name y => exact ⟨⟨bs, y, w, some true⟩, List.mem_singleton.2 rfl, (List.mem_singleton.1 h).symm⟩
      | _ => exact ih
    | _ => exact ih
  | .index t i, w, x, h, hb => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, hu, hr⟩ := uses_root bs t w x h hb
      exact ⟨u, List.mem_append_left _ hu, hr⟩
    · obtain ⟨u, hu, hr⟩ := uses_root bs i i x h hb
      exact ⟨u, List.mem_append_right _ hu, hr⟩
  | .row _ _ args, _, x, h, hb => usess_root bs args x h hb
  | .add a b, _, x, h, hb => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, hu, hr⟩ := uses_root bs a a x h hb
      exact ⟨u, List.mem_append_left _ hu, hr⟩
    · obtain ⟨u, hu, hr⟩ := uses_root bs b b x h hb
      exact ⟨u, List.mem_append_right _ hu, hr⟩
  | .sub a b, _, x, h, hb => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, hu, hr⟩ := uses_root bs a a x h hb
      exact ⟨u, List.mem_append_left _ hu, hr⟩
    · obtain ⟨u, hu, hr⟩ := uses_root bs b b x h hb
      exact ⟨u, List.mem_append_right _ hu, hr⟩
  | .mul a b, _, x, h, hb => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, hu, hr⟩ := uses_root bs a a x h hb
      exact ⟨u, List.mem_append_left _ hu, hr⟩
    · obtain ⟨u, hu, hr⟩ := uses_root bs b b x h hb
      exact ⟨u, List.mem_append_right _ hu, hr⟩

theorem usess_root (bs : List Binder) : ∀ (ts : Terms) (x : String), x ∈ Frames.occs ts →
    (bs.any fun b => b.var == x) = false → ∃ u ∈ Terms.usesIn bs ts, u.root = x
  | .nil, _, h, _ => nomatch h
  | .cons t ts, x, h, hb => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, hu, hr⟩ := uses_root bs t t x h hb
      exact ⟨u, List.mem_append_left _ hu, hr⟩
    · obtain ⟨u, hu, hr⟩ := usess_root bs ts x h hb
      exact ⟨u, List.mem_append_right _ hu, hr⟩
end

/-! ## The environments of a binder prefix -/

/-- A property of every environment that binds the prefix's variables alone
holds under the prefix. -/
theorem binders_intro {τ : RelSetting} {P : RelFrame τ → Prop} : ∀ (bs : List Binder) (f : RelFrame τ),
    (∀ l : List (String × Int), (∀ x, (bs.any fun b => b.var == x) = false → List.lookup x f.bound = none →
      List.lookup x l = none) → P { f with bound := l }) → underBinders τ P f bs
  | [], f, h => h f.bound fun _ _ h => h
  | b :: bs, f, h => fun _ _ _ _ z _ _ =>
    binders_intro bs (f.bind b.var z) fun l hl => h l fun x hx hf => by
      rw [List.any_cons, Bool.or_eq_false_iff] at hx
      refine hl x hx.2 ?_
      show List.lookup x ((b.var, z) :: f.bound) = none
      have hne : (x == b.var) = false :=
        beq_eq_false_iff_ne.2 fun he => beq_eq_false_iff_ne.1 hx.1 he.symm
      rw [List.lookup_cons, hne]
      exact hf

/-! ## What a kept position depends on -/

section Kept

variable {st : State σ} {a : ArrivalAt σ} {v : SValuation}

theorem observes_index {d : FormalReads} {req : Bool} {kept : ReadUse → Bool} {b u : ReadUse} {t i t' j : Term}
    (h : State.observes σ d req kept b u (.index t i) (.index t' j) = true) :
    State.observes σ d req kept b u t t' = true ∧ (b.keepPosition σ d req i = true →
      i = j ∧ u.keepPosition σ d req j = true ∧ ∀ dep ∈ j.readUses u.scope, kept dep = true) := by
  have h' : (State.observes σ d req kept b u t t' &&
      (!b.keepPosition σ d req i || (i.beq j && u.keepPosition σ d req j && (j.readUses u.scope).all kept))) = true := h
  rw [Bool.and_eq_true] at h'
  refine ⟨h'.1, fun hk => ?_⟩
  have h2 := h'.2
  rw [hk, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h2
  exact ⟨rel_term_beq_eq _ _ h2.1.1, h2.1.2, List.all_eq_true.1 h2.2⟩

/-- A state that keeps another's names, roots, formals and entry types keeps
the same positions. -/
theorem depKept_congr {t : State σ} (hn : t.names = st.names) (hr : t.roots = st.roots)
    (hk : t.known = st.known) (hty : ∀ y, t.tyOf (entryVerName y) = st.tyOf (entryVerName y))
    (d : FormalReads) : t.depKept d = st.depKept d := by
  have hrv : t.rootVer = st.rootVer := by
    funext r
    unfold State.rootVer
    rw [hr]
  funext dep
  unfold State.depKept
  simp only [hn, hrv, hk, hty]

variable {rs : List (RootEntry σ.toRelSetting)}

/-- A frame over an arrival's stores with an environment's integers. -/
abbrev envAt (a : ArrivalAt σ) (rs : List (RootEntry σ.toRelSetting)) (l : List (String × Int)) :
    RelFrame σ.toRelSetting := { overRoots a rs with bound := l }

theorem env_lookup (l : List (String × Int)) (x : String) :
    (envAt a rs l).lookup x = (overRoots a rs).lookup x := rfl

/-- The root of a name at its entry version, by its content and type. -/
theorem name_entry (D : FrameOf st a v rs) {x r : String} (hx : st.names.lookup x = some r)
    (hr : st.rootVer r = some (entryVerName x)) :
    (∃ (e : RootEntry σ.toRelSetting), (overRoots a rs).lookup x = some e ∧ argEntry st (evalAll σ v st) x =
      some { name := x, root := .binding ([], 0) x, held := e.held, ty := e.ty }) ∨
      (overRoots a rs).lookup x = none ∧ argEntry st (evalAll σ v st) x = none := by
  cases hl : (overRoots a rs).lookup x with
  | some e =>
    obtain ⟨r', ver, h1, h2, h3, h4⟩ := D.named x e hl
    obtain rfl := Option.some.inj (hx.symm.trans h1)
    obtain rfl := Option.some.inj (hr.symm.trans h2)
    refine Or.inl ⟨e, rfl, ?_⟩
    unfold argEntry
    rw [h3, h4]
  | none =>
    refine Or.inr ⟨rfl, ?_⟩
    unfold argEntry
    cases hc : contentIn (evalAll σ v st) (entryVerName x) with
    | none => cases st.tyOf (entryVerName x) <;> rfl
    | some h =>
      obtain ⟨e, he⟩ := D.present x r _ h hx hr hc
      rw [hl] at he
      cases he

theorem name_good (D : FrameOf st a v rs) {d : FormalReads} {dep : ReadUse} (hd : st.depKept d dep = true)
    {l : List (String × Int)} (hl : List.lookup dep.root l = none) :
    NameGood (envAt a rs l) (argFrame st a.entry (evalAll σ v st) d.params) dep.root := by
  refine ⟨hl, ?_⟩
  rw [env_lookup, arg_lookup]
  unfold State.depKept at hd
  by_cases hp : dep.root ∈ d.params
  · rw [List.contains_iff_mem.2 hp, Bool.not_true, ite_eq_right Bool.false_ne_true, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨r, hx, hr⟩ := Option.bind_eq_some_iff.1 hd.1
    rw [ite_eq_left hp]
    rcases name_entry D hx hr with ⟨e, h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨e, _, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  · have hno : d.params.contains dep.root = false := by
      cases h : d.params.contains dep.root with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.1 h) hp
    rw [hno, Bool.not_false, ite_eq_left rfl, Bool.and_eq_true] at hd
    rw [ite_eq_right hp]
    refine Or.inl ⟨?_, rfl⟩
    cases hl : (overRoots a rs).lookup dep.root with
    | none => rfl
    | some e =>
      obtain ⟨r, _, h1, _⟩ := D.named _ e hl
      rw [Option.isNone_iff_eq_none.1 hd.1] at h1
      cases h1

/-- What a formal's version at its entry version gives: the capture holds what
the parameter does, and the version is what the capture selects at entry. -/
theorem formal_held {memo : List (String × Option Held)} {entry now : Store} {root ver : String} {p : Place}
    {d : FormalReads} (h : RootAgreement st memo entry now root ver p) (hf : st.formal? root = some d) :
    ∃ c, contentIn memo d.capture = some c ∧ contentIn memo (entryVerName d.parameter) = some c ∧
      contentValue memo (entryVerName root) = captureContents entry c := by
  unfold RootAgreement at h
  rw [hf] at h
  dsimp only at h
  unfold formalAgreement at h
  dsimp only at h
  split at h
  · next hc ty cur hh hty hcur =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨_, hheld⟩, _⟩, hval⟩, _⟩, _⟩, _⟩ := h
    exact ⟨hc, hh, (sameHeld_eq hheld).symm, hval⟩
  · cases h

/-- A formal another formal's position depends on is a formal of the state. -/
theorem formal_of_known (hw : st.WellFormed = true) {r : String} {d : FormalReads} (h : (r, d) ∈ st.known) :
    st.formal? r = some d := by
  have w := Extend.wellFormed_iff.1 hw
  have hn : st.names.any (fun p => p.2 == r) = false := (w.known _ h).unnamed
  have he : st.known.isEmpty = false := by
    cases hk : st.known with
    | nil => rw [hk] at h; cases h
    | cons _ _ => rfl
  unfold State.formal?
  rw [he, hn]
  exact CallReads.lookup_of_mem (Extend.noRepeat_iff.1 w.knownNodup) h

theorem ref_good (hl : StateLaws σ) (hw : st.WellFormed = true) (D : FrameOf st a v rs) {d : FormalReads}
    {dep : ReadUse} (hd : st.depKept d dep = true) (hsel : dep.selection = some false)
    (l : List (String × Int)) :
    RefGood (envAt a rs l) (argFrame st a.entry (evalAll σ v st) d.params) dep := by
  intro e ty he hty
  rw [env_lookup] at he
  obtain ⟨r, ver, hx, hr, hcn, htv⟩ := D.named _ e he
  unfold State.depKept at hd
  by_cases hp : dep.root ∈ d.params
  · rw [List.contains_iff_mem.2 hp, Bool.not_true, ite_eq_right Bool.false_ne_true, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨hver, hknown⟩ := hd
    obtain ⟨r', hx', hr'⟩ := Option.bind_eq_some_iff.1 hver
    rw [hx] at hx'
    cases hx'
    have hv : ver = entryVerName dep.root := Option.some.inj (hr.symm.trans hr')
    subst hv
    have hne : (dep.selection != some false) = false := by rw [hsel]; rfl
    rw [hne, Bool.false_or, List.any_eq_true] at hknown
    obtain ⟨⟨rr, desc⟩, hmem, hk⟩ := hknown
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨hpar, hrr⟩, hps⟩, htyp⟩, huse⟩ := hk
    have hf := formal_of_known hw hmem
    obtain ⟨p, hpp⟩ := D.formals rr _ hrr (by rw [hf]; rfl)
    have hag := D.roots rr _ hrr p hpp
    obtain ⟨c, hcap, hparam, hval⟩ := formal_held hag hf
    have hce : c = e.held := by
      rw [hpar, hcn] at hparam
      exact (Option.some.inj hparam).symm
    subst hce
    have hV := versionOf_of_agreement hl hag
    unfold VersionOf at hV
    rw [hf] at hV
    obtain ⟨c', ty0, hc', hty0, hcapt, hrest⟩ := hV
    rw [hcap] at hc'
    cases hc'
    rw [ite_eq_right Bool.false_ne_true] at hrest
    obtain ⟨hobs, htyped, _⟩ := hrest
    have h0 : ty = ty0 := by
      rw [htv] at htyp
      simp only [Option.bind_some, hty, hty0, Option.any_some] at htyp
      exact hl.same_ty _ _ htyp
    subst h0
    -- The formal lists the read.
    have huse' : ∃ (req : Bool) (b : ReadUse),
        b ∈ (if req = true then desc.requirements else desc.postconditions) ∧ dep.same b = true := by
      rcases Bool.or_eq_true_iff.1 huse with h | h
      · obtain ⟨b, hb, hs⟩ := List.any_eq_true.1 h
        exact ⟨true, b, by rw [ite_eq_left rfl]; exact hb, hs⟩
      · obtain ⟨b, hb, hs⟩ := List.any_eq_true.1 h
        exact ⟨false, b, by rw [ite_eq_right Bool.false_ne_true]; exact hb, hs⟩
    obtain ⟨req, b, hb, hs⟩ := huse'
    obtain ⟨hs1, hs2⟩ := same_parts hs
    have hreg := region_mem (σ := σ) (eval := frozenIndex st a.entry (evalAll σ v st) desc) hb (hs1.symm.trans hsel)
    obtain ⟨h1, h2⟩ := region_agrees hreg hobs htyped
    rw [region_eq, hps, ← hs2, hval] at h1
    rw [region_eq, hps, ← hs2] at h2
    refine ⟨b.keepPosition σ desc req, fun x => frozenIndex st a.entry (evalAll σ v st) desc (.name x),
      fun q ks hq => ?_, fun base es ks hq => ?_⟩
    · rw [hq] at hcapt h1 h2
      unfold captureTyped at hcapt
      simp only [Bool.and_eq_true, beq_iff_eq] at hcapt
      obtain ⟨⟨hm, rfl⟩, ho⟩ := hcapt
      have hm' : desc.mode.isSome = false := by rw [Option.isNone_iff_eq_none.1 hm]; rfl
      rw [hm'] at h1 h2
      cases hw' : ownedAt a.entry p with
      | none => rw [hw'] at ho; cases ho
      | some W' =>
        refine ⟨W', rfl, ?_, h2⟩
        first
          | exact h1
          | (rw [← hw']; exact h1)
          | (rw [hw'] at h1; exact h1)
    · rw [hq] at hcapt h1 h2
      unfold captureTyped at hcapt
      simp only [Bool.and_eq_true] at hcapt
      obtain ⟨⟨⟨⟨hm, _⟩, _⟩, _⟩, ho⟩ := hcapt
      rw [hm] at h1 h2
      cases hel : σ.element ty with
      | none => rw [hel] at ho; cases ho
      | some el =>
        rw [hel] at ho
        have ho' := List.all_eq_true.1 (show (es.all _) = true from ho)
        refine ⟨rfl, fun q hq => ?_, h1, h2⟩
        have h3 := (Bool.and_eq_true_iff.1 (ho' q hq)).2
        cases hw' : ownedAt a.entry q with
        | none => rw [hw'] at h3; cases h3
        | some _ => rfl
  · have hno : d.params.contains dep.root = false := by
      cases h : d.params.contains dep.root with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.1 h) hp
    rw [hno, Bool.not_false, ite_eq_left rfl, Bool.and_eq_true, hx] at hd
    cases hd.1

/-- A kept position whose reads are kept has what `value_kept` asks. -/
theorem position_good (hl : StateLaws σ) (hw : st.WellFormed = true) (D : FrameOf st a v rs)
    {d : FormalReads} {req : Bool} {u : ReadUse} {l : List (String × Int)}
    (hb : ∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none) {i : Term}
    (hk : u.keepPosition σ d req i = true) (hd : ∀ dep ∈ i.readUses u.scope, st.depKept d dep = true) :
    Frozen.Good (envAt a rs l) (argFrame st a.entry (evalAll σ v st) d.params) u.scope i.norm i.norm := by
  refine ⟨RelSubst.normal_normAt false i, fun x hx => ?_, fun dep hdep hsel => ref_good hl hw D (hd dep hdep) hsel l⟩
  have hocc : x ∈ Frames.occ i := by
    have h := hx
    unfold Term.norm at h
    rw [occ_norm] at h
    exact h
  have hscope : (u.scope.any fun b => b.var == x) = false := by
    unfold ReadUse.keepPosition at hk
    have h1 := (Bool.and_eq_true_iff.1 hk).1
    rw [Bool.not_eq_true', List.any_eq_false] at h1
    have h2 := h1 x (Frames.occ_names hocc)
    rw [Bool.not_eq_true, Bool.or_eq_false_iff] at h2
    exact h2.2
  obtain ⟨dep, hdep, hroot⟩ := uses_root u.scope i.norm i.norm x hx hscope
  have h := name_good D (hd dep hdep) (l := l) (by rw [hroot]; exact hb x hscope)
  rw [hroot] at h
  exact h

/-- A frozen position whose reads are kept has at the point the value it was
fixed to. -/
theorem position_step (hl : StateLaws σ) (hw : st.WellFormed = true) (D : FrameOf st a v rs)
    (hkept : ConstantsKept σ.toRelSetting a.entry a.store) {d : FormalReads} {req : Bool} {u : ReadUse}
    {l : List (String × Int)} (hb : ∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none)
    {i : Term} (hk : u.keepPosition σ d req i = true) (hd : ∀ dep ∈ i.readUses u.scope, st.depKept d dep = true)
    {z : Int} (hz : evalInt σ.toRelSetting (envAt a rs l) i = some z) :
    StepsLe [keptStep (evalInt (frz σ) (argFrame st a.entry (evalAll σ v st) d.params)) i] [.index z] := by
  have S : Stores (envAt a rs l) (argFrame st a.entry (evalAll σ v st) d.params) := ⟨rfl, rfl, rfl, hkept⟩
  unfold keptStep
  rw [value_kept hl S (position_good hl hw D hb hk hd) (int_norm _ hz)]
  exact .index z .nil

/-- The steps a clause's read takes at the point lie within the steps of the
region of a formal's read that observes it. -/
theorem outer_steps (hl : StateLaws σ) (hw : st.WellFormed = true) (D : FrameOf st a v rs)
    (hkept : ConstantsKept σ.toRelSetting a.entry a.store) {d : FormalReads} {req : Bool} {b u : ReadUse}
    {l : List (String × Int)} (hb : ∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none) :
    ∀ e e' : Term, State.observes σ d req (st.depKept d) b u e e' = true →
      StepsLe (e.observation (posR (argFrame st a.entry (evalAll σ v st) d.params) (b.keepPosition σ d req)))
        (e'.observation (posE (envAt a rs l)))
  | .deref _, e', h => by
    cases e' with
    | deref _ => exact .nil
    | _ => exact nomatch (show false = true from h)
  | .field t f, e', h => by
    cases e' with
    | field t' g =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
        (show (f == g && State.observes σ d req (st.depKept d) b u t t') = true from h)
      cases beq_iff_eq.1 h1
      exact stepsLe_append (outer_steps hl hw D hkept hb t t' h2) (.field f .nil)
    | _ => exact nomatch (show false = true from h)
  | .payload t w f, e', h => by
    cases e' with
    | payload t' w' g =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
        (show ((w == w' && f == g) && State.observes σ d req (st.depKept d) b u t t') = true from h)
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h1
      cases beq_iff_eq.1 h3
      cases beq_iff_eq.1 h4
      exact stepsLe_append (outer_steps hl hw D hkept hb t t' h2) (.payload w f .nil)
    | _ => exact nomatch (show false = true from h)
  | .measure t m, e', h => by
    cases e' with
    | measure t' k =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
        (show (m == k && State.observes σ d req (st.depKept d) b u t t') = true from h)
      cases beq_iff_eq.1 h1
      exact stepsLe_append (outer_steps hl hw D hkept hb t t' h2) (.measure m)
    | _ => exact nomatch (show false = true from h)
  | .index t i, e', h => by
    cases e' with
    | index t' j =>
      obtain ⟨h1, h2⟩ := observes_index h
      refine stepsLe_append (outer_steps hl hw D hkept hb t t' h1) ?_
      show StepsLe [posR (argFrame st a.entry (evalAll σ v st) d.params) (b.keepPosition σ d req) i]
        [posE (envAt a rs l) j]
      unfold posE
      cases hz : evalInt σ.toRelSetting (envAt a rs l) j with
      | none => exact .missing
      | some z =>
        unfold posR
        cases hk : b.keepPosition σ d req i with
        | false => exact .every z .nil
        | true =>
          obtain ⟨hij, hu, hd⟩ := h2 hk
          rw [hij]
          exact position_step hl hw D hkept hb hu hd hz
    | _ => exact nomatch (show false = true from h)
  | .lit .., _, _ => .lost
  | .flt .., _, _ => .lost
  | .name _, _, _ => .lost
  | .entry _, _, _ => .lost
  | .row .., _, _ => .lost
  | .add .., _, _ => .lost
  | .sub .., _, _ => .lost
  | .mul .., _, _ => .lost

/-- Two contents that agree along a formal's regions agree along a clause's
read that one the formal lists observes. -/
theorem use_same (hl : StateLaws σ) (hw : st.WellFormed = true) (D : FrameOf st a v rs)
    (hkept : ConstantsKept σ.toRelSetting a.entry a.store) {d : FormalReads} {req : Bool} {u b : ReadUse}
    (hb : b ∈ if req = true then d.requirements else d.postconditions) (hsel : b.selection = some false)
    (hk : State.observes σ d req (st.depKept d) b u b.term u.term = true)
    {l : List (String × Int)} (hbound : ∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none)
    {idx : String → Option Int} {ty : σ.Ty} {w w' : Option Owned} {projected : Bool}
    (hobs : ∀ o ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
      Frozen.Listed σ idx o [] ty w w' projected) :
    Same σ (u.term.observation (posE (envAt a rs l))) [] ty w w' projected := by
  have h := hobs _ (region_mem hb hsel)
  rw [region_eq] at h
  exact Frozen.refine hl idx (outer_steps hl hw D hkept hbound b.term u.term hk) (obs_plain _ (posR_plain _) _)
    [] ty w w' projected h

end Kept

/-! ## The private vector of a formal's own range -/

/-- The parts a range's own projection takes from a version. -/
def shell (V : Owned) (n : Nat) : Parts := Parts.ofList ((List.range n).map fun i => V.at? [i])

theorem parts_beyond : ∀ (ps : Parts) (i : Nat), ps.length ≤ i → ps.get? i = none
  | .nil, _, _ => rfl
  | .vacant _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | .full _ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | .vacant r, i + 1, h => parts_beyond r i (Nat.le_of_succ_le_succ h)
  | .full _ r, i + 1, h => parts_beyond r i (Nat.le_of_succ_le_succ h)

theorem at_beyond {V : Owned} (plain : ∀ m, V ≠ .keyed m) {i : Nat} (h : V.partCount ≤ i) :
    V.at? [i] = none := by
  cases V with
  | keyed m => exact absurd rfl (plain m)
  | agg b t ps =>
    have h' : ps.length ≤ i := h
    simp only [Owned.at?, parts_beyond ps i h']
  | _ => rfl

theorem shell_length (V : Owned) (n : Nat) : (shell V n).length = n := by
  unfold shell
  rw [ofList_length, List.length_map, List.length_range]

theorem shell_at {V : Owned} (plain : ∀ m, V ≠ .keyed m) {n : Nat} (hn : V.partCount = n) (i : Nat) :
    (Owned.agg false 0 (shell V n)).at? [i] = V.at? [i] := by
  rcases Nat.lt_or_ge i n with h | h
  · have hg : (shell V n).get? i = some (V.at? [i]) := by
      unfold shell
      rw [get?_ofList, List.getElem?_map, List.getElem?_range h]
      rfl
    have hs : (Owned.agg false 0 (shell V n)).at? [i] =
        match (shell V n).get? i with
        | some (some w) => w.at? []
        | _ => none := by
      simp only [Owned.at?]
      rcases (shell V n).get? i with _ | _ | _ <;> rfl
    rw [hs, hg]
    cases V.at? [i] with
    | none => rfl
    | some w => simp only [Owned.at?]
  · rw [at_beyond plain (by rw [hn]; exact h)]
    refine at_beyond (V := .agg false 0 (shell V n)) (fun _ e => nomatch e) ?_
    show (shell V n).length ≤ i
    rw [shell_length]
    exact h

theorem contents_self {src : RangeSource} {c : String} (hs : src.projection = some c) (base : Option Place)
    {b : RunBase} {es ks : List Place} (ha : placesApart es = true) (V : Owned) :
    src.contents base (some (.range b es ks)) (some (.range b es ks)) (some V) =
      some (.agg false 0 (shell V es.length)) := by
  obtain ⟨ps, h1, h2⟩ := mapM_some (f := fun i => do
      let some (.inl p) := derefStep (.range b es ks) (.index i) | none
      src.versionPath base (some (.range b es ks)) p) (g := fun p => V.at? p) (k := fun i => V.at? [i])
    (List.range es.length) (by
      intro i hi
      have hlt : i < es.length := List.mem_range.1 hi
      refine ⟨[i], ?_, rfl⟩
      simp only [derefStep, List.getElem?_eq_getElem hlt, Option.map_some]
      exact versionPath_projected hs base ha (List.getElem?_eq_getElem hlt))
  unfold RangeSource.contents
  have hlen : derefStep (.range b es ks) .len = some (.inr es.length) := rfl
  simp only [Option.bind_eq_bind, Option.bind_some, hlen]
  refine (congrArg (fun o => Option.bind o fun paths =>
    some (Owned.agg false 0 (Parts.ofList (paths.map fun p => V.at? p)))) h1).trans ?_
  simp only [Option.bind_some, shell]
  rw [h2]

theorem payload_head (i : String → Option Int) (u f : String) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool) :
    ∃ rest, observePath σ i (.payload u f :: o) base ty w projected =
      { absentPart base with number := (w.bind Owned.tag?).map Int.ofNat } :: rest := by
  by_cases hn : ∀ vs k el, σ.variants ty = some vs → σ.payloadField ty u f = some (k, el) → False
  · exact ⟨[], payload_none i u f o base ty w projected hn⟩
  · cases hv : σ.variants ty with
    | none => exact (hn fun _ _ _ h => by rw [hv] at h; cases h).elim
    | some vs =>
      cases hp : σ.payloadField ty u f with
      | none => exact (hn fun _ _ _ _ h => by rw [hp] at h; cases h).elim
      | some q =>
        obtain ⟨k, el⟩ := q
        exact ⟨_, payload_form i u f o base ty el k vs w projected hv hp⟩

/-- An observation of a range's elements lists no more of a content than its
elements and its tag. -/
theorem shell_obs (i : String → Option Int) {e : ObservationPath} (hT : ∀ s ∈ e, TermStep s = true) (ty : σ.Ty)
    {V V' : Owned} (hn : V'.partCount = V.partCount) (ha : ∀ k, V'.at? [k] = V.at? [k])
    (ht : ∀ u f r, e = .payload u f :: r → V'.tag? = V.tag?) :
    observePath σ i e [] ty (some V') true = observePath σ i e [] ty (some V) true := by
  cases e with
  | nil =>
    cases he : σ.element ty with
    | none => simp [observePath, he]
    | some el => rw [observe_elements i [] ty el V' he, observe_elements i [] ty el V he, hn]; simp only [ha]
  | cons s r =>
    cases s with
    | missing => rw [observe_missing, observe_missing]
    | field f =>
      cases hf : σ.field ty f with
      | none => rw [step_field_none i f r [] ty _ true hf, step_field_none i f r [] ty _ true hf]
      | some q =>
        obtain ⟨k, el⟩ := q
        rw [step_field i f r [] ty el k _ true hf, step_field i f r [] ty el k _ true hf, Option.bind_some,
          Option.bind_some, ha]
        rfl
    | payload u f =>
      have htag := ht u f r rfl
      by_cases hno : ∀ vs k el, σ.variants ty = some vs → σ.payloadField ty u f = some (k, el) → False
      · rw [payload_none i u f r [] ty _ true hno, payload_none i u f r [] ty _ true hno, Option.bind_some,
          Option.bind_some, htag]
      · cases hv : σ.variants ty with
        | none => exact (hno fun _ _ _ h => by rw [hv] at h; cases h).elim
        | some vs =>
          cases hp : σ.payloadField ty u f with
          | none => exact (hno fun _ _ _ _ h => by rw [hp] at h; cases h).elim
          | some q =>
            obtain ⟨k, el⟩ := q
            rw [payload_form i u f r [] ty el k vs _ true hv hp, payload_form i u f r [] ty el k vs _ true hv hp]
            simp only [Option.bind_some, htag, ha]
    | index z =>
      have hw : ∀ w : Option Owned, wordsAt σ [] ty w z true = [] := by
        intro w
        unfold wordsAt
        cases w <;> cases σ.element ty <;> rfl
      have hs : elementSlot σ ty (some V') z true = elementSlot σ ty (some V) z true := by
        unfold elementSlot slotOf
        simp only [Option.bind_some, hn, ↓reduceIte]
      have hb : belowAt σ i r [] ty (some V') z true = belowAt σ i r [] ty (some V) z true := by
        unfold belowAt
        rw [hs]
        cases elementSlot σ ty (some V) z true with
        | none => rfl
        | some k =>
          cases σ.element ty with
          | none => rfl
          | some el =>
            show observePath σ i r _ el (V'.at? [k]) false = observePath σ i r _ el (V.at? [k]) false
            rw [ha]
      rw [index_form, index_form, hw, hw, hs, hb]
    | measure m => simp [observePath, hn]
    | every => exact nomatch hT _ List.mem_cons_self
    | group _ => exact nomatch hT _ List.mem_cons_self

/-- Agreement of a range's elements with a version is agreement with the
version's own projection. -/
theorem same_shell {e : ObservationPath} (hT : ∀ s ∈ e, TermStep s = true) {ty : σ.Ty} {S : Store}
    {es : List Place} {V : Owned} (hn : V.partCount = es.length)
    (h : Same σ e [] ty (some (projectRange S es)) (some V) true) :
    Same σ e [] ty (some (projectRange S es)) (some (.agg false 0 (shell V es.length))) true := by
  by_cases keyed : ∃ m, V = .keyed m
  · -- The contents of a map have no parts, so the range is empty.
    obtain ⟨m, rfl⟩ := keyed
    obtain rfl : es = [] := List.eq_nil_of_length_eq_zero (show es.length = 0 from hn.symm)
    exact ⟨rfl, h.2⟩
  have plain : ∀ m, V ≠ .keyed m := fun m e => keyed ⟨m, e⟩
  refine ⟨h.1.trans (shell_obs _ hT ty ?_ (shell_at plain hn) ?_).symm, h.2⟩
  · rw [hn]
    exact shell_length V es.length
  · rintro u f r rfl
    obtain ⟨r1, h1⟩ := payload_head (σ := σ) (fun _ => none) u f r [] ty (some (projectRange S es)) true
    obtain ⟨r2, h2⟩ := payload_head (σ := σ) (fun _ => none) u f r [] ty (some V) true
    have h3 := h.1
    rw [h1, h2] at h3
    exact map_ofNat_inj (congrArg ObservedPart.number (List.cons.inj h3).1)

/-! ## A formal's own whole selection -/

/-- What the reads of a referent need of a content standing for it: each finds
there what the store holds, and for a range it is a vector of the range's
length. -/
def OwnAgrees (a : ArrivalAt σ) (rs : List (RootEntry σ.toRelSetting)) (us : List ReadUse) (x : String) (h : Held)
    (target : σ.Ty) (W' : Owned) : Prop :=
  ∀ u ∈ reqs us x false, ∀ W, captureContents a.store h = some W →
    u.sameObservation σ target (overRoots a rs) W W'
        (match (generalizing := false) h with | .range .. => true | _ => false) ∧
      ∀ b es ks, h = .range b es ks → ∃ ps : Parts, W' = .agg false 0 ps ∧ ps.length = es.length

/-- Along a term that names no bound variable the steps are those outside the
binders. -/
theorem steps_unbound (f : RelFrame σ.toRelSetting) (b : List (String × Int)) : ∀ (t : Term),
    (∀ y ∈ Frames.occ t, List.lookup y f.bound = List.lookup y b) →
      t.observation (posE f) = t.observation (posE { f with bound := b })
  | .deref _, _ => rfl
  | .field t _, h => congrArg (· ++ _) (steps_unbound f b t h)
  | .payload t _ _, h => congrArg (· ++ _) (steps_unbound f b t h)
  | .measure t _, h => congrArg (· ++ _) (steps_unbound f b t h)
  | .index t i, h => by
    have ht := steps_unbound f b t fun y hy => h y (by simp [Frames.occ, hy])
    have hi : posE f i = posE { f with bound := b } i := by
      unfold posE evalInt
      rw [Frames.evalVal_agree f b i fun y hy => h y (by simp [Frames.occ, hy])]
    show t.observation (posE f) ++ [posE f i] = _
    rw [ht, hi]
    rfl
  | .lit .., _ => rfl
  | .flt .., _ => rfl
  | .name _, _ => rfl
  | .entry _, _ => rfl
  | .row .., _ => rfl
  | .add .., _ => rfl
  | .sub .., _ => rfl
  | .mul .., _ => rfl

/-- The other form of a read, if it is one, is of a term that names none of
the read's binders. -/
theorem forms_cases {u w : ReadUse} (h : w ∈ u.forms) : w = u ∨
    (w = { u with scope := [] } ∧ ∀ x ∈ Frames.occ u.term, (u.scope.any fun b => b.var == x) = false) := by
  unfold ReadUse.forms at h
  split at h
  · exact Or.inl (List.mem_singleton.1 h)
  · next hn =>
    rcases List.mem_cons.1 h with h | h
    · exact Or.inl h
    · refine Or.inr ⟨List.mem_singleton.1 h, fun x hx => ?_⟩
      rw [Bool.not_eq_true, List.any_eq_false] at hn
      simpa using hn x (Frames.occ_names hx)

/-- Why a formal's own whole selection is known: a read the formal lists
observes each read the clauses ask for, in one of its forms. -/
theorem known_own {t : State σ} {m : ReadMap} {x ref tv : String} {tg : RefTarget} {d : FormalReads}
    {us : List ReadUse} (hf : t.formal? tg.root = some d) (hreq : m.requests = some us)
    (hvr : t.versionRead tg.root tg.path = false) (h : t.knownSelection m x ref tg false true tv = true) :
    d.capture = t.canon ref ∧ (tg.capture == .plain || tg.capture.isRun) = true ∧ ∀ u ∈ reqs us x false, ∃ (req : Bool) (b w : ReadUse),
      b ∈ (if req = true then d.requirements else d.postconditions) ∧ w ∈ u.forms ∧ b.selection = u.selection ∧
        State.observes σ d req (t.depKept d) b w b.term w.term = true := by
  unfold State.knownSelection at h
  rw [hf] at h
  dsimp only at h
  split at h
  · next hc => simp at hc
  · split at h
    · next hr => rw [hvr] at hr; cases hr
    · rw [requested_eq hreq] at h
      obtain ⟨h1, hall⟩ := Bool.and_eq_true_iff.1 h
      have hcap : d.capture = t.canon ref := by
        have h2 := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h1).1).2
        exact beq_iff_eq.1 h2
      have hkind := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1
        h1).1).1).1).1
      refine ⟨hcap, hkind, fun u hu => ?_⟩
      have h3 := List.all_eq_true.1 (show (reqs us x false).all _ = true from hall) u hu
      rcases Bool.or_eq_true_iff.1 h3 with h4 | h4
      · obtain ⟨b, hb, h5⟩ := List.any_eq_true.1 h4
        obtain ⟨h6, h5⟩ := Bool.and_eq_true_iff.1 h5
        obtain ⟨w, hw, h7⟩ := List.any_eq_true.1 h5
        have h6 := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h6).2
        exact ⟨true, b, w, by rw [ite_eq_left rfl]; exact hb, hw, h6, h7⟩
      · obtain ⟨b, hb, h5⟩ := List.any_eq_true.1 h4
        obtain ⟨h6, h5⟩ := Bool.and_eq_true_iff.1 h5
        obtain ⟨w, hw, h7⟩ := List.any_eq_true.1 h5
        have h6 := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h6).2
        exact ⟨false, b, w, by rw [ite_eq_right Bool.false_ne_true]; exact hb, hw, h6, h7⟩

/-- The steps of a read are those of the same part of another referent. -/
theorem observation_ofReferent (pos : Term → ObservationStep) (y : String) : ∀ t : Term,
    (t.ofReferent y).observation pos = t.observation pos
  | .deref _ => rfl
  | .field t _ => congrArg (· ++ _) (observation_ofReferent pos y t)
  | .payload t _ _ => congrArg (· ++ _) (observation_ofReferent pos y t)
  | .index t _ => congrArg (· ++ _) (observation_ofReferent pos y t)
  | .measure t _ => congrArg (· ++ _) (observation_ofReferent pos y t)
  | .lit .. => rfl
  | .flt .. => rfl
  | .name _ => rfl
  | .entry _ => rfl
  | .row .. => rfl
  | .add .. => rfl
  | .sub .. => rfl
  | .mul .. => rfl

/-- Why a formal's version has each part the clauses ask of another reference: one
the formal lists observes the same part of the formal's own referent. -/
theorem known_part {t : State σ} {m : ReadMap} {x : String} {tg : RefTarget} {us : List ReadUse}
    (hreq : m.requests = some us) (h : t.partsKnown m x false tg = true) :
    m.parts = true ∧ tg.path = [] ∧ reqs us x false ≠ [] ∧ ∃ d, t.formal? tg.root = some d ∧ d.mode = none ∧
      ∀ u ∈ reqs us x false, ∃ (req : Bool) (b w : ReadUse),
        b ∈ (if req = true then d.requirements else d.postconditions) ∧ w ∈ (u.ofRoot d.parameter).forms ∧
          b.selection = some false ∧ State.observes σ d req (t.depKept d) b w b.term w.term = true := by
  unfold State.partsKnown at h
  cases hf : t.formal? tg.root with
  | none =>
    rw [hf] at h
    simp at h
  | some d =>
    rw [hf, requested_eq hreq] at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h3, hp⟩ := Bool.and_eq_true_iff.1 h1
    obtain ⟨hm, h4⟩ := Bool.and_eq_true_iff.1 h2
    have h4 : (!(reqs us x false).isEmpty && (reqs us x false).all _) = true := h4
    obtain ⟨hne, hall⟩ := Bool.and_eq_true_iff.1 h4
    refine ⟨(Bool.and_eq_true_iff.1 h3).1, List.isEmpty_iff.1 hp, fun e => ?_, d, rfl,
      Option.isNone_iff_eq_none.1 hm, fun u hu => ?_⟩
    · rw [e] at hne
      cases hne
    · obtain ⟨w, hw, h6⟩ := List.any_eq_true.1 (List.all_eq_true.1 hall u hu)
      rcases Bool.or_eq_true_iff.1 h6 with h7 | h7
      · obtain ⟨b, hb, h8⟩ := List.any_eq_true.1 h7
        obtain ⟨h9, h10⟩ := Bool.and_eq_true_iff.1 h8
        exact ⟨true, b, w, by rw [ite_eq_left rfl]; exact hb, hw, beq_iff_eq.1 h9, h10⟩
      · obtain ⟨b, hb, h8⟩ := List.any_eq_true.1 h7
        obtain ⟨h9, h10⟩ := Bool.and_eq_true_iff.1 h8
        exact ⟨false, b, w, by rw [ite_eq_right Bool.false_ne_true]; exact hb, hw, beq_iff_eq.1 h9, h10⟩

section Own

variable {st s : State σ} {a : ArrivalAt σ} {v : SValuation} {us : List ReadUse}
  {rs : List (RootEntry σ.toRelSetting)}

/-- An entry version has in every later state the type and the content it had. -/
theorem entry_same (C : AroundPoint st s v a) {t : State σ} (hst : Grow st t) (hts : Grow t s) (y : String) :
    t.tyOf (entryVerName y) = st.tyOf (entryVerName y) ∧
      contentIn (evalAll σ v s) (entryVerName y) = contentIn (evalAll σ v st) (entryVerName y) := by
  cases hy : st.has (entryVerName y) with
  | true => exact ⟨C.tyOf hst hts hy, C.content _ hy⟩
  | false =>
    have none_of : ∀ {t' : State σ}, Grow st t' → t'.has (entryVerName y) = false := by
      intro t' hg
      cases h : t'.has (entryVerName y) with
      | false => rfl
      | true => rw [hg.kept.entry y h] at hy; cases hy
    have h1 := none_of hst
    have h2 := none_of (hst.trans hts)
    refine ⟨?_, by rw [contentIn_of_not_has h2, contentIn_of_not_has hy]⟩
    unfold State.tyOf
    rw [node?_none_of_has h1, node?_none_of_has hy]

/-- Only a single capture requires the complete owned value. A range
projection carries the types of its present elements separately. -/
def SingleBases (st : State σ) (v : SValuation) : Prop :=
  ∀ r d ver ty, st.formal? r = some d → d.mode.isSome = false →
    st.rootVer r = some ver → st.tyOf ver = some ty →
    ∀ w, contentValue (evalAll σ v st) ver = some w → σ.typed w ty = true

/-- Only a whole selection from the unique target can reuse a formal
version for a single capture. Other parameters may have ended. -/
def SelectsRoot (st : State σ) (x r : String) : Prop :=
  ∃ holder ver tg, st.names.lookup x = some holder ∧ st.rootVer holder = some ver ∧
    st.targetsOf st.nodes.length ver = [tg] ∧ tg.path = [] ∧ tg.root = r

def SelectedBases (st : State σ) (v : SValuation) (x : String) : Prop :=
  ∀ r d ver ty, SelectsRoot st x r → st.formal? r = some d → d.mode.isSome = false →
    st.rootVer r = some ver → st.tyOf ver = some ty →
    ∀ w, contentValue (evalAll σ v st) ver = some w → σ.typed w ty = true

theorem SingleBases.selected (bases : SingleBases st v) (x : String) : SelectedBases st v x :=
  fun r d ver ty _ => bases r d ver ty

/-- Keep typing conditional so that observation agreement remains available
to callers which have no need to measure the selected value. -/
def OwnTyped (parts : Bool) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (rs : List (RootEntry σ.toRelSetting)) (us : List ReadUse) (x : String)
    (h : Held) (target : σ.Ty) (w : Owned) : Prop :=
  OwnAgrees a rs us x h target w ∧
    (parts = false → SelectedBases st v x → (∀ p es ks, h ≠ .range p es ks) → typedHeld σ (.owned w) target = true)

/-- The requests used to choose versions may name several observations for
one actual read. They ask for the same legs, and a leg asks only for lengths
in one exactly where it does in the other. At this arrival one complete path must agree.
Only unbound paths are replaced. -/
structure RequestCover (f : RelFrame σ.toRelSetting) (actual asked : List ReadUse) : Prop where
  legs : ∀ x b, reqs actual x b = [] ↔ reqs asked x b = []
  lengths : ∀ x b, (∀ u ∈ reqs asked x b, ∃ t, u.term = .measure (.deref t) "len") →
    ∀ u ∈ reqs actual x b, ∃ t, u.term = .measure (.deref t) "len"
  counts : ∀ x b, (∀ u ∈ reqs actual x b, ∃ t, u.term = .measure (.deref t) "len") →
    ∀ u ∈ reqs asked x b, ∃ t, u.term = .measure (.deref t) "len"
  paths : ∀ x u, u ∈ reqs actual x false → ∃ w ∈ reqs asked x false, u = w ∨
    (u.scope = [] ∧ w.scope = [] ∧ u.term.observation (posE (σ := σ) f) = w.term.observation (posE (σ := σ) f))

theorem RequestCover.refl (f : RelFrame σ.toRelSetting) (us : List ReadUse) :
    RequestCover (σ := σ) f us us :=
  ⟨fun _ _ => Iff.rfl, fun _ _ h => h, fun _ _ h => h, fun _ u h => ⟨u, h, .inl rfl⟩⟩

/-- Changing the paths asked for does not add a leg to the frame. -/
theorem RequestCover.sel {f : RelFrame σ.toRelSetting} {us asked : List ReadUse}
    (cover : RequestCover (σ := σ) f us asked) {st : State σ} {v : SValuation} {S : Bool → Store}
    {x ver : String} {h : Held} {ty : σ.Ty} (facts : SelFacts st v f S us x ver h ty) :
    SelFacts st v f S asked x ver h ty := by
  obtain ⟨b, nonempty⟩ := facts.some
  exact ⟨facts.shape, facts.range, facts.source,
    fun a => (facts.leg a).imp (cover.legs x a).mp (.imp (.imp id (cover.counts x a)) id),
    b, fun empty => nonempty ((cover.legs x b).mpr empty)⟩

/-- Only the length-only exception in a leg depends on its requests. -/
theorem RequestCover.restore {f : RelFrame σ.toRelSetting} {us asked : List ReadUse}
    (cover : RequestCover (σ := σ) f us asked) {s : State σ} {v : SValuation} {S : Bool → Store}
    {x : String} {h : Held} {ty : σ.Ty} {P : Bool → Owned → Prop} {raw : ReadMap}
    (requests : raw.requests = some asked) (mapped : Mapped s v S raw x h ty P) :
    Mapped s v S { raw with requests := some us } x h ty P := by
  have len : ∀ b, LengthOnly raw x b → LengthOnly { raw with requests := some us } x b := by
    intro b only
    unfold LengthOnly at only ⊢
    rw [requested_eq requests] at only
    obtain ⟨rs, mem, all⟩ := only
    have eq : reqs asked x b = rs := Option.some.inj mem
    subst rs
    exact ⟨reqs us x b, rfl, cover.lengths x b all⟩
  obtain ⟨range, shape, now, initial, length⟩ := mapped
  refine ⟨range, shape, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · exact (now y hy).imp (fun p => ⟨p.1, len false p.2⟩) id
  · exact (initial y hy).imp (fun p => ⟨p.1, len true p.2⟩) id
  · cases h <;> exact length

/-- **A formal's own whole selection** gives a content each read the clauses
ask for finds as the store holds it. -/
theorem own_ok (hl : StateLaws σ) (C : AroundPoint st s v a) (D : FrameOf st a v rs) {parts : Bool}
    (hkept : us ≠ [] → ConstantsKept σ.toRelSetting a.entry a.store)
    {asked : List ReadUse} (cover : RequestCover (σ := σ) (overRoots a rs) us asked) (x ver : String) {holder : String}
    (hx : st.names.lookup x = some holder) (holderVer : st.rootVer holder = some ver) (h : Held) (target : σ.Ty) :
    OwnOk st s v a.store asked x ver h target (OwnTyped parts st v a rs us x h target) := by
  intro t m ref tv tg p baseTy hst hts hreq hasked hcap hrt W hW sole hp hr hb hSA hpath hvr hks
  cases hf : t.formal? tg.root with
  | none => rw [versionRead_none _ hf] at hvr; cases hvr
  | some d =>
  obtain ⟨hcapture, hkind, hlisted⟩ := known_own hf hreq hvr hks
  have hf0 : st.formal? tg.root = some d := (hst.kept.formal? _).symm.trans hf
  have hfs : s.formal? tg.root = some d := (hts.kept.formal? _).trans hf
  have hbs : s.tyOf tv = some baseTy := (C.tyOf C.grow (Grow.refl s) (has_of_tyOf hb)).trans hb
  have hV := C.after _ _ hr _ hp
  unfold VersionOf at hV
  rw [hfs] at hV
  obtain ⟨h', ty', hh', hty', hcapt, hrest⟩ := hV
  rw [hcapture, hcap] at hh'
  cases hh'
  rw [hbs] at hty'
  cases hty'
  rw [ite_eq_right Bool.false_ne_true] at hrest
  obtain ⟨hobs, htyped, hrange, hplain⟩ := hrest
  have hfrozen : frozenIndex s a.entry (evalAll σ v s) d = frozenIndex st a.entry (evalAll σ v st) d :=
    frozenIndex_eq a.entry fun y _ => entry_same C C.grow (Grow.refl s) y
  have hregions : ∀ o ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
      Frozen.Listed σ (fun x => frozenIndex s a.entry (evalAll σ v s) d (.name x)) o [] baseTy
        (captureContents a.store h) (contentValue (evalAll σ v s) tv) d.mode.isSome := by
    intro o ho
    rw [← hfrozen] at ho
    exact region_agrees ho hobs htyped
  -- Each read the clauses ask for finds in the version what the store holds.
  have nonempty : us ≠ [] := by
    intro empty
    apply hasked
    apply (cover.legs x false).mp
    simp [empty, reqs]
  have along : ∀ u ∈ reqs asked x false, ∀ l : List (String × Int),
      (∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none) →
      Same σ (u.term.observation (posE (envAt a rs l))) [] baseTy
        (captureContents a.store h) (contentValue (evalAll σ v s) tv) d.mode.isSome := by
    intro u hu l hlk
    obtain ⟨req, b, w, hb', hw, hs, hk⟩ := hlisted u hu
    obtain ⟨_, _, hsel⟩ := mem_reqs.1 hu
    rw [depKept_congr hst.kept.names hst.kept.roots hst.kept.known
      (fun y => (entry_same C hst hts y).1)] at hk
    rcases forms_cases hw with rfl | ⟨rfl, hfree⟩
    · exact use_same hl C.wf D (hkept nonempty) hb' (hs.trans hsel) hk hlk hregions
    · have h1 := use_same hl C.wf D (hkept nonempty) hb' (hs.trans hsel) hk (l := []) (fun _ _ => rfl) hregions
      rw [steps_unbound (envAt a rs l) [] u.term fun y hy => hlk y (hfree y hy)]
      exact h1
  have hsame : ∀ u ∈ reqs us x false, ∀ l : List (String × Int),
      (∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none) →
      Same σ (u.term.observation (posE (envAt a rs l))) [] baseTy
        (captureContents a.store h) (contentValue (evalAll σ v s) tv) d.mode.isSome := by
    intro u hu l hlk
    obtain ⟨other, mem, eq | ⟨scope, _, path⟩⟩ := cover.paths x u hu
    · subst other
      exact along u mem l hlk
    · rw [steps_unbound (envAt a rs l) [] u.term fun y _ => hlk y (by simp [scope])]
      change Same σ (u.term.observation (posE (overRoots a rs))) _ _ _ _ _
      rw [path]
      exact along other mem [] (fun _ _ => rfl)
  have observe : ∀ {W' : Owned} {projected : Bool}, target = baseTy →
      (∀ u ∈ reqs us x false, ∀ l : List (String × Int),
        (∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none) →
        Same σ (u.term.observation (posE (envAt a rs l))) [] baseTy (some W) (some W') projected) →
      ∀ u ∈ reqs us x false, u.sameObservation σ target (overRoots a rs) W W' projected := by
    rintro W' projected rfl hall u hu
    unfold ReadUse.sameObservation
    refine binders_intro u.scope (overRoots a rs) fun l hlk => ?_
    have h1 := hall u hu l fun x hx => hlk x hx rfl
    exact ⟨List.all_eq_true.2 h1.2, h1.1⟩
  cases h with
  | owned _ => unfold captureTyped at hcapt; cases hcapt
  | ref q =>
    have hSA : tg.capture = .plain ∧ ∃ ty', pathTy σ baseTy tg.path = some ty' ∧ σ.sameTy target ty' = true := by
      have hrun := hSA.ref_kind
      rw [hrun, Bool.or_false, beq_iff_eq] at hkind
      rcases hSA with ⟨h1, h2, _⟩ | ⟨h1, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, _, _, h1, _⟩
      · exact ⟨h1, h2⟩
      · rw [hkind] at h1; cases h1
      · exact absurd hkind hn
      · rw [hkind] at h1; cases h1
    obtain ⟨hplaincap, ty1, hpt, hsty⟩ := hSA
    rw [hpath] at hpt
    have hty1 : baseTy = ty1 := Option.some.inj hpt
    subst hty1
    have htb : target = baseTy := hl.same_ty _ _ hsty
    obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil _ hasked
    obtain ⟨_, _, _, hb0, _, hs0, _⟩ := hlisted u0 hu0
    have hreg := region_mem (σ := σ) (eval := frozenIndex s a.entry (evalAll σ v s) d) hb0
      (hs0.trans (mem_reqs.1 hu0).2.2)
    obtain ⟨hsome, hin⟩ := hplain (fun _ _ _ h => nomatch h) fun h0 => by
      unfold observedEach at h0
      dsimp only at h0
      rw [List.map_eq_nil_iff] at h0
      rw [h0] at hreg
      cases hreg
    rw [hW] at hsome hsame
    cases hv : contentValue (evalAll σ v s) tv with
    | none => rw [hv] at hsome; cases hsome
    | some V =>
      rw [hv] at hsame
      have hmode : d.mode.isSome = false := by
        unfold captureTyped at hcapt
        simp only [Bool.and_eq_true] at hcapt
        rw [Option.isNone_iff_eq_none.1 hcapt.1.1]
        rfl
      rw [hmode] at hsame
      refine ⟨V, ⟨fun u hu W1 hW1 => ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun hne => by rw [hplaincap] at hne; cases hne⟩
      · rw [hW] at hW1
        cases hW1
        exact ⟨observe htb hsame u hu, fun _ _ _ h => nomatch h⟩
      · intro _ bases _
        rw [htb]
        simp only [typedHeld, Bool.and_eq_true]
        refine ⟨hin V hv, ?_⟩
        apply bases _ _ _ _ ⟨_, _, tg, hx, holderVer, sole, hpath, rfl⟩ hf0 hmode hr hb V
        unfold contentValue at hv ⊢
        rw [C.content tv (has_of_tyOf hb)] at hv
        exact hv
      · rw [hpath]
        exact contentValue_some hv
      · rw [htb]
        exact hin V hv
  | range b es ks =>
    obtain ⟨hnotplain, hnodup, _⟩ := hSA
    obtain ⟨V, hv, hcount⟩ := hrange b es ks rfl
    have hmode : d.mode.isSome = true := by
      unfold captureTyped at hcapt
      simp only [Bool.and_eq_true] at hcapt
      exact hcapt.1.1.1.1
    have hproj : st.projectionOf tg.root = some d.capture := by
      rw [projection_of_formal hf0, ite_eq_left hmode]
    obtain ⟨hhas, hcty⟩ := C.base _ _ _ _ hr hb hproj
    have htb : target = baseTy := by
      rw [← hcapture, C.tyOf C.grow (Grow.refl s) hhas, hcty] at hrt
      exact (Option.some.inj hrt).symm
    rw [hv, hmode] at hsame
    have hW0 : W = projectRange a.store es := (Option.some.inj hW).symm
    subst hW0
    refine ⟨.agg false 0 (shell V es.length),
      ⟨fun u hu W1 hW1 => ?_, fun _ _ single => (single b es ks rfl).elim⟩, fun hp => (by rw [hnotplain] at hp; cases hp), fun _ => ?_⟩
    · have hW1' : W1 = projectRange a.store es := (Option.some.inj hW1).symm
      subst hW1'
      refine ⟨observe htb (fun u hu l hlk => ?_) u hu, fun b' es' ks' he => ?_⟩
      · exact same_shell (obs_steps _ (posE_term (E := envAt a rs l)) _) hcount (hsame u hu l hlk)
      · cases he
        exact ⟨_, rfl, shell_length V _⟩
    · rw [hv, C.projectionOf, hproj, Option.bind_some, hcapture, hcap]
      refine contents_self rfl _ ?_ V
      unfold captureTyped at hcapt
      simp only [Bool.and_eq_true] at hcapt
      exact hcapt.1.1.2

/-- The same, with what the root is. -/
theorem own_formal (hl : StateLaws σ) (C : AroundPoint st s v a) (D : FrameOf st a v rs) {parts : Bool}
    (hkept : us ≠ [] → ConstantsKept σ.toRelSetting a.entry a.store)
    {asked : List ReadUse} (cover : RequestCover (σ := σ) (overRoots a rs) us asked) {x r ver : String} (hx : st.names.lookup x = some r)
    (hv : st.rootVer r = some ver) (h : Held) (target : σ.Ty) :
    OwnOk st s v a.store asked x ver h target
      (fun W' => OwnTyped parts st v a rs us x h target W' ∧ st.selectsFormal x = true) := by
  intro t m ref tv tg p baseTy hst hts hreq hasked hcap hrt W hW htg hp hr hb hSA hpath hvr hks
  obtain ⟨W', h1, h2⟩ := own_ok hl C D (parts := parts) hkept cover x ver hx hv h target t m ref tv tg p baseTy hst hts hreq hasked hcap hrt W hW
    htg hp hr hb hSA hpath hvr hks
  refine ⟨W', ⟨h1, ?_⟩, h2⟩
  have hf : (st.formal? tg.root).isSome = true := by
    cases hf : t.formal? tg.root with
    | none => rw [versionRead_none _ hf] at hvr; cases hvr
    | some d => rw [(hst.kept.formal? _).symm.trans hf]; rfl
  unfold State.selectsFormal
  rw [hx, Option.bind_some, hv]
  exact List.any_eq_true.2 ⟨tg, by rw [htg]; exact List.mem_singleton.2 rfl, hf⟩

/-- **A formal selected among several targets.** Where the formal's version has each
part the clauses ask of the reference, they find those parts there as the store
holds them. -/
theorem part_ok (hl : StateLaws σ) (C : AroundPoint st s v a) (D : FrameOf st a v rs) {parts : Bool}
    (hkept : us ≠ [] → ConstantsKept σ.toRelSetting a.entry a.store)
    {asked : List ReadUse} (cover : RequestCover (σ := σ) (overRoots a rs) us asked) {x r ver : String}
    (hx : st.names.lookup x = some r) (hv : st.rootVer r = some ver) (h : Held) (target : σ.Ty) :
    PartOk st s v a.store asked parts x ver h target
      (fun W' => OwnTyped parts st v a rs us x h target W' ∧ st.selectsFormal x = true) := by
  intro t m tv tg p baseTy hst hts hreq hparts W hW hmem hp hr hb hSA hplaincap hk
  obtain ⟨hon, hpath, hasked, d, hf, hmode, hlisted⟩ := known_part hreq hk
  have hf0 : st.formal? tg.root = some d := (hst.kept.formal? _).symm.trans hf
  have hfs : s.formal? tg.root = some d := (hts.kept.formal? _).trans hf
  have hbs : s.tyOf tv = some baseTy := (C.tyOf C.grow (Grow.refl s) (has_of_tyOf hb)).trans hb
  have hV := C.after _ _ hr _ hp
  unfold VersionOf at hV
  rw [hfs] at hV
  obtain ⟨h', ty', hh', hty', hcapt, hrest⟩ := hV
  rw [hbs] at hty'
  cases hty'
  rw [ite_eq_right Bool.false_ne_true] at hrest
  obtain ⟨hobs, htyped, _, hplain⟩ := hrest
  -- The reference and the formal's own capture lead to one place.
  obtain ⟨ks', rfl⟩ : ∃ ks', h' = .ref p ks' := by
    unfold captureTyped at hcapt
    cases h' with
    | owned _ => cases hcapt
    | ref q ks' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcapt
      exact ⟨ks', by rw [hcapt.1.2]⟩
    | range _ _ _ =>
      rw [hmode] at hcapt
      simp at hcapt
  obtain ⟨⟨ks, rfl⟩, htb⟩ : (∃ ks, h = .ref p ks) ∧ target = baseTy := by
    cases h with
    | owned _ => exact False.elim hSA
    | range _ _ _ =>
      obtain ⟨h1, _⟩ := hSA
      rw [hplaincap] at h1
      cases h1
    | ref q ks =>
      rcases hSA with ⟨_, ⟨ty1, hpt, hsty⟩, parent, hpar, hsel⟩ | ⟨h1, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, _, _, h1, _⟩
      · have hproj : s.projectionOf tg.root = none := by
          rw [projection_of_formal hfs, hmode]
          rfl
        rw [hproj] at hpar
        cases Option.some.inj hpar
        rw [hpath] at hsel hpt
        have hq : p = q := Option.some.inj hsel
        subst hq
        have h2 : baseTy = ty1 := Option.some.inj hpt
        subst h2
        exact ⟨⟨ks, rfl⟩, hl.same_ty _ _ hsty⟩
      · rw [hplaincap] at h1; cases h1
      · exact absurd hplaincap hn
      · rw [hplaincap] at h1; cases h1
  have hW' : captureContents a.store (.ref p ks') = some W := hW
  have hfrozen : frozenIndex s a.entry (evalAll σ v s) d = frozenIndex st a.entry (evalAll σ v st) d :=
    frozenIndex_eq a.entry fun y _ => entry_same C C.grow (Grow.refl s) y
  have hregions : ∀ o ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
      Listed σ (fun x => frozenIndex s a.entry (evalAll σ v s) d (.name x)) o [] baseTy
        (captureContents a.store (.ref p ks')) (contentValue (evalAll σ v s) tv) d.mode.isSome := by
    intro o ho
    rw [← hfrozen] at ho
    exact region_agrees ho hobs htyped
  have nonempty : us ≠ [] := by
    intro empty
    apply hasked
    apply (cover.legs x false).mp
    simp [empty, reqs]
  have along : ∀ u ∈ reqs asked x false, ∀ l : List (String × Int),
      (∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none) →
      Same σ (u.term.observation (posE (envAt a rs l))) [] baseTy
        (captureContents a.store (.ref p ks')) (contentValue (evalAll σ v s) tv) d.mode.isSome := by
    intro u hu l hlk
    obtain ⟨req, b, w, hb', hw, hs, hk⟩ := hlisted u hu
    have hne := hkept nonempty
    rw [depKept_congr hst.kept.names hst.kept.roots hst.kept.known
      (fun y => (entry_same C hst hts y).1)] at hk
    rw [← observation_ofReferent (posE (envAt a rs l)) d.parameter u.term]
    rcases forms_cases hw with rfl | ⟨rfl, hfree⟩
    · exact use_same hl C.wf D hne hb' hs hk hlk hregions
    · have h1 := use_same hl C.wf D hne hb' hs hk (l := []) (fun _ _ => rfl) hregions
      rw [steps_unbound (envAt a rs l) [] (u.term.ofReferent d.parameter) fun y hy => hlk y (hfree y hy)]
      exact h1
  have hsame : ∀ u ∈ reqs us x false, ∀ l : List (String × Int),
      (∀ x, (u.scope.any fun b => b.var == x) = false → List.lookup x l = none) →
      Same σ (u.term.observation (posE (envAt a rs l))) [] baseTy
        (captureContents a.store (.ref p ks')) (contentValue (evalAll σ v s) tv) d.mode.isSome := by
    intro u hu l hlk
    obtain ⟨other, mem, eq | ⟨scope, _, path⟩⟩ := cover.paths x u hu
    · subst other
      exact along u mem l hlk
    · rw [steps_unbound (envAt a rs l) [] u.term fun y _ => hlk y (by simp [scope])]
      change Same σ (u.term.observation (posE (overRoots a rs))) _ _ _ _ _
      rw [path]
      exact along other mem [] (fun _ _ => rfl)
  obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil _ hasked
  obtain ⟨_, _, _, hb0, _, hs0, _⟩ := hlisted u0 hu0
  have hreg := region_mem (σ := σ) (eval := frozenIndex s a.entry (evalAll σ v s) d) hb0 hs0
  obtain ⟨hsome, hin⟩ := hplain (fun _ _ _ h => nomatch h) fun h0 => by
    unfold observedEach at h0
    dsimp only at h0
    rw [List.map_eq_nil_iff] at h0
    rw [h0] at hreg
    cases hreg
  rw [hW'] at hsome hsame
  cases hc : contentValue (evalAll σ v s) tv with
  | none => rw [hc] at hsome; cases hsome
  | some V =>
    rw [hc, hmode] at hsame
    refine ⟨V, ⟨⟨fun u hu W1 hW1 => ⟨?_, fun _ _ _ h => nomatch h⟩, fun off => ?_⟩, ?_⟩, ?_, ?_⟩
    · have hW2 : W = W1 := Option.some.inj (hW.symm.trans hW1)
      subst hW2
      rw [htb]
      unfold ReadUse.sameObservation
      refine binders_intro u.scope (overRoots a rs) fun l hlk => ?_
      have h1 := hsame u hu l fun x hx => hlk x hx rfl
      exact ⟨List.all_eq_true.2 h1.2, h1.1⟩
    · have h1 := hon.symm.trans (hparts.trans off)
      cases h1
    · unfold State.selectsFormal
      rw [hx, Option.bind_some, hv]
      exact List.any_eq_true.2 ⟨tg, hmem, by rw [hf0]; rfl⟩
    · rw [hpath]
      exact contentValue_some hc
    · rw [htb]
      exact hin V hc

end Own

/-! ## The statement -/

section Statement

variable {st t : State σ} {a : ArrivalAt σ} {v : SValuation} {xs : List String} {ev : String → Option String}
  {us : List ReadUse} {m : ReadMap} {rs : List (RootEntry σ.toRelSetting)}

/-- What the map gives a name: a value of the content and the type the point's
frame holds. -/
structure NameValue (st t : State σ) (v : SValuation) (a : ArrivalAt σ)
    (rs : List (RootEntry σ.toRelSetting)) (m : ReadMap) (x y : String) : Prop where
  route : ∃ r ver, st.names.lookup x = some r ∧ st.rootVer r = some ver ∧ t.has y = true ∧
    t.targetsOf t.nodes.length y = st.targetsOf st.nodes.length ver ∧
    (st.readsTarget ver = false → m.deref x = none ∧ m.entryDeref x = none)
  value : ∃ (r ver : String) (e e' : RootEntry σ.toRelSetting), st.names.lookup x = some r ∧
    st.rootVer r = some ver ∧ (overRoots a rs).lookup x = some e ∧ typedHeld σ e.held e.ty = true ∧
    st.tyOf ver = some e.ty ∧ contentIn (evalAll σ v t) y = contentIn (evalAll σ v st) ver ∧
    (frameOf σ t (evalAll σ v t) a.entry a.store a.history).lookup y = some e' ∧ e'.held = e.held ∧
    e'.ty = e.ty ∧ MappedContent σ t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) y

theorem mapped_value (hw : t.WellFormed = true) {n : SNode σ} (hn : n ∈ t.nodes) {sv : SVal}
    (hk : n.kind = .val sv) {h : Held} (hc : contentIn (evalAll σ v t) n.name = some h) (entry now : Store)
    (history : σ.History) : ∃ e, (frameOf σ t (evalAll σ v t) entry now history).lookup n.name = some e ∧
      e.held = h ∧ e.ty = n.ty ∧ MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now history) n.name := by
  obtain ⟨e, h1, h2, h3⟩ := value_lookup hw hn hk hc entry now history
  refine ⟨e, h1, h2, h3, e, h1, ?_, ?_⟩
  · rw [tyOf_of_mem (wf_parts hw).1 hn, h3]
  · rw [hc, h2]

/-- A single selection either reads the physical capture or takes a
typed alternative from the selected version, with the same target type. -/
theorem mapped_typed_of_version {s : State σ} {S : Bool → Store} {u : ReadUse} {b : Bool} {y : String}
    {h : Held} {target : σ.Ty} {P : Bool → Owned → Prop} {W : Owned} (hs : u.selection = some b)
    (hy : u.mapped m = some y) (M : Mapped s v S m u.root h target P) (hlen0 : m.length u.root = none)
    (hW : captureContents (S b) h = some W)
    (hty : (∀ b' es ks, h ≠ .range b' es ks) → typedHeld σ (.owned W) target = true)
    (hP : (∀ p es ks, h ≠ .range p es ks) → ∀ x, P b x → typedHeld σ (.owned x) target = true) :
    ∃ W', Holds1 s v y W' target ∧ typedHeld σ (.owned W') target = true := by
  obtain ⟨y0, h0, hcase⟩ := mapped_selection hs hy
  obtain ⟨range, hrange, hcur, hent, hlen⟩ := M
  have hyy : y = y0 := by
    rcases hcase with ⟨_, h1⟩ | ⟨z, h1, _⟩
    · exact h1
    · rw [hlen0] at h1
      cases h1
  have hsome : (m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true := by
    cases b with
    | false => exact Or.inl (by rw [show m.deref u.root = some y0 from h0]; rfl)
    | true => exact Or.inr (by rw [show m.entryDeref u.root = some y0 from h0]; rfl)
  have hno : ∀ b' es ks, h ≠ .range b' es ks := by
    rintro b' es ks rfl
    obtain ⟨z, hz, _⟩ := hlen hsome
    rw [hlen0] at hz
    cases hz
  have hr : range = false := by
    cases range with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, he⟩ := hrange.1 rfl
      exact absurd he (hno _ _ _)
  subst hr
  have hWW : readW S h b = W := by
    unfold readW
    rw [hW]
    rfl
  rw [hyy]
  have hleg : ∃ W', (W' = readW S h b ∨ P b W') ∧ Holds1 s v y0 W' target := by
    cases b with
    | false =>
      rcases hcur y0 h0 with ⟨h1, _⟩ | ⟨W', h1, h2⟩
      · cases h1
      · exact ⟨W', h1, h2⟩
    | true =>
      rcases hent y0 h0 with ⟨h1, _⟩ | ⟨W', h1, h2⟩
      · cases h1
      · exact ⟨W', h1, h2⟩
  obtain ⟨W', h1 | h1, h2⟩ := hleg
  · refine ⟨W', h2, ?_⟩
    rw [h1, hWW]
    exact hty hno
  · exact ⟨_, h2, hP hno _ h1⟩

/-- A selection of a place that is no range is mapped to a value of the
referent's type, where the root it selects is no formal's. -/
theorem mapped_typed {s : State σ} {S : Bool → Store} {u : ReadUse} {b : Bool} {y : String}
    {h : Held} {target : σ.Ty} {P : Bool → Owned → Prop} {W : Owned} (hs : u.selection = some b)
    (hy : u.mapped m = some y) (M : Mapped s v S m u.root h target P) (hlen0 : m.length u.root = none)
    (hW : captureContents (S b) h = some W)
    (hty : (∀ b' es ks, h ≠ .range b' es ks) → typedHeld σ (.owned W) target = true) (hP : ∀ b' W', ¬ P b' W') :
    ∃ W' ty, Holds1 s v y W' ty ∧ typedHeld σ (.owned W') ty = true := by
  obtain ⟨x, held, typed⟩ := mapped_typed_of_version hs hy M hlen0 hW hty
    (fun _ _ hp => (hP _ _ hp).elim)
  exact ⟨x, target, held, typed⟩

/-- What the values made for a point's reads give, of the state and the map
they end in. A use whose root is none of the names is mapped to no value. -/
theorem values_of_requests (hl : StateLaws σ) {parts : Bool} (hw : st.WellFormed = true) (hev : EntryVers st ev)
    (D : FrameOf st a v rs)
    (hheld : ∀ x ∈ xs, ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver →
      ∃ e, (overRoots a rs).lookup x = some e)
    (hsrc : CountedSources σ st v (overRoots a rs) us)
    (hkept : us ≠ [] → ConstantsKept σ.toRelSetting a.entry a.store)
    {asked : List ReadUse} {raw : ReadMap}
    (cover : RequestCover (σ := σ) (overRoots a rs) us asked)
    (hr : st.valuesFor xs ev (some asked) parts = (t, raw))
    (restore : m = { raw with requests := some us })
    (hown : ∀ x h, (m.batch σ (overRoots a rs)).lookup x = some h → v.own x = h) :
    (Grow st t ∧ t.WellFormed = true ∧ ∀ fact ∈ t.facts, fact ∈ st.facts ∨ TypeFactHolds t v fact) ∧
    (∀ x y, m.name x = some y → NameValue st t v a rs m x y) ∧
    (∀ u ∈ us, ∀ y, u.mapped m = some y →
      MappedContent σ t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) y ∧
        u.Agrees σ m (overRoots a rs) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    (∀ (s body : Stated) (avoid : List String), s.readUses ⊆ us → s.checkedValues σ m avoid = some body →
      ReadMapAgrees σ m s (overRoots a rs) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    ∀ u ∈ us, ∀ b y, u.selection = some b → u.mapped m = some y → m.length u.root = none →
      (st.selectsFormal u.root = false ∨ parts = false ∧ SelectedBases st v u.root) → ∃ W ty, Holds1 t v y W ty ∧ typedHeld σ (.owned W) ty = true := by
  have hwf := Extend.wellFormed_iff.1 hw
  have hinv := Extend.valuesFor_inv hl hwf xs ev (some asked) parts
  rw [hr] at hinv
  let m0 : ReadMap := { requests := some asked, shadowed := fun y => (st.names.lookup y).isSome, parts }
  have hfold : xs.eraseDups.foldl (Extend.nameStep ev) (st, m0) = (t, raw) :=
    (Extend.valuesFor_eq st xs ev (some asked) parts).symm.trans hr
  have h0 : Extend.MapInv st (st, m0) ∧ Extend.NamesInv (st, m0) :=
    ⟨Extend.MapInv.start hwf rfl, fun _ _ h => nomatch h⟩
  have g := names_grow hl ev xs.eraseDups st m0 h0
  rw [hfold] at g
  have hwt : t.WellFormed = true := hinv.wf.wellFormed
  have G : Grow st t := g.grow
  subst m
  have hreq : ({ raw with requests := some us } : ReadMap).requests = some us := rfl
  have hin : InputsOf st t raw.inputs := g.own st (Grow.refl st) (InputsOf.nil _ _)
  have howni : ∀ i ∈ raw.inputs, v.own i.name = i.content σ (overRoots a rs) := fun i hi =>
    hown _ _ (batch_lookup hin _ hi)
  have hroots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement t (evalAll σ v t) a.entry a.store r ver p := fun r ver hv p hp =>
    rootAgreement_grow v hw hwt G.mem G.kept.entry (formal?_of_eq G.kept.known G.kept.names r)
      (mem_of_lookup _ hv) (D.roots r ver hv p hp)
  have hafter : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      VersionOf t (evalAll σ v t) a.entry a.store r ver p false :=
    fun r ver hv p hp => versionOf_of_agreement hl (hroots r ver hv p hp)
  have C : AroundPoint st t v a := by
    refine ⟨hw, hwt, G, fun _ h => h, Nat.le_refl _, rfl, G.kept.names, G.kept.known,
      fun y hy => content_cases v hw hwt G.mem (Or.inl hy), rfl, rfl, fun _ => rfl, hafter, hafter, ?_⟩
    intro r ver baseTy c hv hty hproj
    obtain ⟨d, hd, _⟩ := projection_formal hproj
    obtain ⟨p, hp⟩ := D.formals r ver hv (by rw [hd]; rfl)
    exact formal_base hl hw (D.roots r ver hv p hp) hproj hty
  have J := names_value (P := fun x h target W' => OwnTyped parts st v a rs us x h target W' ∧ st.selectsFormal x = true)
    (R := asked) hl C hroots hev
    xs.eraseDups st m0 (eraseDups_nodup _ xs (Nat.le_refl _))
    (fun x hx r ver hx' hv => by
      obtain ⟨h, ty, N⟩ := nameFacts_of hw D (hheld x (List.mem_eraseDups.1 hx) r ver hx' hv) hx' hv
      refine ⟨h, ty, N, ?_⟩
      rcases selFacts_of hsrc N with h1 | ⟨target, h1, h2⟩
      · exact Or.inl fun b => (cover.legs x b).mp (h1 b)
      · exact Or.inr ⟨target, h1, cover.sel h2, own_formal hl C D hkept cover hx' hv h target,
          part_ok hl C D hkept cover hx' hv h target⟩)
    (Grow.refl st) h0 rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (by rw [hfold]; exact Grow.refl t)
    (by rw [hfold]; exact howni)
  rw [hfold] at J
  obtain ⟨j1, j2, j3⟩ := J
  -- The names.
  let m : ReadMap := { raw with requests := some us }
  have hname : ∀ x y, m.name x = some y → NameValue st t v a rs m x y := by
    intro x y hy
    by_cases hx : x ∈ xs.eraseDups
    · by_cases hres : ∃ r ver, st.names.lookup x = some r ∧ st.rootVer r = some ver
      · obtain ⟨r, ver, hx', hv⟩ := hres
        obtain ⟨h, ty, N, ⟨n, hn, hnm, hnt, ⟨sv, hk⟩, hcn, targets, absent⟩, _⟩ := j3 x hx r ver hx' hv
        obtain ⟨e, he, heh, het⟩ := N.entry
        have hyn : y = n.name := Option.some.inj (hy.symm.trans hnm)
        subst hyn
        obtain ⟨e', h1, h2, h3, h4⟩ := mapped_value hwt hn hk hcn a.entry a.store a.history
        refine ⟨⟨r, ver, hx', hv, has_of_mem hn, targets, absent⟩, ?_⟩
        exact ⟨r, ver, e, e', hx', hv, he, by rw [heh, het]; exact N.typed, by rw [het]; exact N.type,
          hcn.trans N.content.symm, h1, h2.trans heh.symm, h3.trans (hnt.trans het.symm), h4⟩
      · have h1 := j2 x hx fun r ver hx' hv => hres ⟨r, ver, hx', hv⟩
        have h2 : m.name x = none := h1
        rw [h2] at hy
        cases hy
    · have h2 : m.name x = none := (g.other x hx).1
      rw [h2] at hy
      cases hy
  -- The reads.
  have hmapped : ∀ u ∈ us, ∀ b y, u.selection = some b → u.mapped m = some y → ∀ e ty,
      (overRoots a rs).lookup u.root = some e → σ.referent e.ty = some ty →
      Mapped t v (legStore a) m u.root e.held ty
        (fun b W' => b = false ∧ OwnTyped parts st v a rs us u.root e.held ty W' ∧ st.selectsFormal u.root = true) := by
    intro u hu b y hsel hy e ty he hty
    obtain ⟨r, ver, hx, hv, _, _⟩ := D.named _ e he
    have hux : u.root ∈ xs.eraseDups := by
      by_cases hux : u.root ∈ xs.eraseDups
      · exact hux
      · exfalso
        obtain ⟨_, o1, o2, _⟩ := g.other _ hux
        obtain ⟨y0, h0, _⟩ := mapped_selection hsel hy
        cases b with
        | false =>
          have h1 : m.deref u.root = some y0 := h0
          have h2 : m.deref u.root = none := o1
          rw [h2] at h1
          cases h1
        | true =>
          have h1 : m.entryDeref u.root = some y0 := h0
          have h2 : m.entryDeref u.root = none := o2
          rw [h2] at h1
          cases h1
    obtain ⟨h, ty0, N, _, hM⟩ := j3 u.root hux r ver hx hv
    obtain ⟨e0, he0, heh, het⟩ := N.entry
    rw [he] at he0
    cases he0
    subst heh
    subst het
    rcases hM with hidle | ⟨target, htarget, _, M⟩
    · have h1 := mem_reqs.2 ⟨hu, rfl, hsel⟩
      rw [(cover.legs u.root b).mpr (hidle b)] at h1
      cases h1
    · rw [hty] at htarget
      cases htarget
      exact cover.restore g.requests M
  have hselected : ∀ u ∈ us, u.available σ (overRoots a rs) →
      ∀ b y, u.selection = some b → u.mapped m = some y → ∃ e ty W,
      (overRoots a rs).lookup u.root = some e ∧ σ.refValid (overRoots a rs).history e.root = true ∧
      σ.referent e.ty = some ty ∧
      captureContents (if b then (overRoots a rs).entry else (overRoots a rs).now) e.held = some W ∧
      (match e.held with
       | .ref _ _ => typedHeld σ (.owned W) ty = true
       | .range b' es _ => es.Nodup ∧ (∀ p ∈ es, b'.covers p = true) ∧
          (∀ p ∈ es, ((if b then (overRoots a rs).entry else (overRoots a rs).now).get? p).isSome =
            (ownedAt (if b then (overRoots a rs).entry else (overRoots a rs).now) p).isSome) ∧
          (σ.element ty).isSome = true ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
       | _ => False) ∧
      underBinders σ.toRelSetting (fun env =>
        (observePath σ (fun _ => none) (u.term.observation fun t =>
          ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing) [] ty (some W)
          (match e.held with | .range .. => true | _ => false)).all
            (fun p => p.support || p.typed) = true) (overRoots a rs) u.scope ∧
      captureContents (legStore a b) e.held = some W ∧
      Mapped t v (legStore a) m u.root e.held ty
        (fun b W' => b = false ∧ OwnTyped parts st v a rs us u.root e.held ty W' ∧ st.selectsFormal u.root = true) := by
    intro u hu av b y hsel hy
    obtain ⟨e, ty, W, he, hvalid, hty, hW, hmatch, hbind⟩ := available_selection hsel av
    have hW1 : captureContents (legStore a b) e.held = some W := by
      cases b <;> exact hW
    exact ⟨e, ty, W, he, hvalid, hty, hW, hmatch, hbind, hW1, hmapped u hu b y hsel hy e ty he hty⟩
  have huse : ∀ u ∈ us, ∀ y, u.mapped m = some y →
      MappedContent σ t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) y ∧
        u.Agrees σ m (overRoots a rs) (frameOf σ t (evalAll σ v t) a.entry a.store a.history) := by
    intro u hu y hy
    cases hsel : u.selection with
    | none =>
      have hy' : m.name u.root = some y := by
        have h := hy
        unfold ReadUse.mapped at h
        rw [hsel] at h
        exact h
      obtain ⟨_, _, e, e', _, _, h1, h2, _, _, h3, h4, h5, h6⟩ := (hname _ _ hy').value
      refine ⟨h6, ?_⟩
      unfold ReadUse.Agrees
      rw [hsel, hy]
      exact ⟨e, e', h1, h3, h4, h5, h2⟩
    | some b =>
      rcases (hsrc.2 u hu).1 with av | ⟨count, valid⟩
      case inr =>
        have at_ := CallReads.count_agrees (S := legStore a) hwt count hy
          (fun b hb e ty he hty _ => hmapped u hu b y hb hy e ty he hty) valid a.entry a.store a.history
        obtain ⟨_, e, ty, _, _, _, _, _, he, hty, _⟩ := count
        obtain ⟨W1, ty1, ⟨n, hn, hnn, _, sv, hk⟩, hcn⟩ :=
          mapped_holds hreq hu hsel hy (hmapped u hu b y hsel hy e ty he hty)
        subst hnn
        obtain ⟨_, _, _, _, h6⟩ := mapped_value hwt hn hk hcn a.entry a.store a.history
        exact ⟨h6, at_⟩
      obtain ⟨e, ty, W, he, hvalid, hty, hW, hmatch, hbind, hW1, M⟩ := hselected u hu av b y hsel hy
      have hP : ∀ W', (b = false ∧ OwnTyped parts st v a rs us u.root e.held ty W' ∧ st.selectsFormal u.root = true) →
          u.sameObservation σ ty (overRoots a rs) W W'
              (match (generalizing := false) e.held with | .range .. => true | _ => false) ∧
            ∀ b' es ks, e.held = .range b' es ks → ∃ ps : Parts, W' = .agg false 0 ps ∧ ps.length = es.length := by
        rintro W' ⟨rfl, h1, _⟩
        exact h1.1 u (mem_reqs.2 ⟨hu, rfl, hsel⟩) W hW1
      obtain ⟨e', h4, h5⟩ := selection_agrees (S := legStore a) (target := ty) hwt hreq hu hsel hy hW1
        (by cases b <;> exact hmatch) hbind M hP a.entry a.store a.history
      obtain ⟨W1, ty1, ⟨n, hn, hnn, _, sv, hk⟩, hcn⟩ := mapped_holds hreq hu hsel hy M
      subst hnn
      obtain ⟨_, _, _, _, h6⟩ := mapped_value hwt hn hk hcn a.entry a.store a.history
      refine ⟨h6, ?_⟩
      unfold ReadUse.Agrees
      rw [hsel, hy]
      refine ⟨e, ty, e', he, hvalid, hty, h4, ?_⟩
      cases b <;> exact h5
  refine ⟨⟨G, hwt, j1⟩, hname, huse, fun s body avoid hsub hbody => ⟨rfl, rfl, fun u hu => ?_⟩,
    fun u hu b y hsel hy hlen hformal => ?_⟩
  rotate_left
  · rcases (hsrc.2 u hu).1 with av | ⟨count, _⟩
    case inr =>
      obtain ⟨_, e, ty, _, _, _, _, _, he, hty, _, _, held, _⟩ := count
      obtain ⟨z, hz⟩ := CallReads.mapped_length (hmapped u hu b y hsel hy e ty he hty) hsel hy held
      rw [hlen] at hz
      cases hz
    obtain ⟨e, ty, W, _, _, _, _, hmatch, _, hW1, M⟩ := hselected u hu av b y hsel hy
    suffices ∃ x, Holds1 t v y x ty ∧ typedHeld σ (.owned x) ty = true by
      obtain ⟨x, hx⟩ := this
      exact ⟨x, ty, hx⟩
    refine mapped_typed_of_version hsel hy M hlen hW1 (fun hno => ?_) fun hno _ h => ?_
    · cases hh : e.held with
      | owned w => rw [hh] at hmatch; exact hmatch.elim
      | ref p ks => rw [hh] at hmatch; exact hmatch
      | range b' es ks => exact absurd hh (hno b' es ks)
    · rcases hformal with excluded | ⟨off, bases⟩
      · exact absurd h.2.2 (by rw [excluded]; decide)
      · exact h.2.1.2 off bases hno
  cases hy : u.mapped m with
  | some y => exact (huse u (hsub hu) y hy).2
  | none =>
    rcases checked_reads hbody u hu with h | ⟨hsel, hshadow, hconst⟩
    · rw [hy] at h
      cases h
    · unfold ReadUse.Agrees
      rw [hsel, hy]
      have hnames : st.names.lookup u.root = none := by
        change raw.shadowed u.root = false at hshadow
        rw [g.shadowed] at hshadow
        have h1 : (st.names.lookup u.root).isSome = false := hshadow
        cases hq : st.names.lookup u.root with
        | none => rfl
        | some _ => rw [hq] at h1; cases h1
      refine ⟨hconst, ?_, ?_, rfl, rfl⟩
      · cases hq : (overRoots a rs).lookup u.root with
        | none => rfl
        | some e =>
          obtain ⟨_, _, h1, _⟩ := D.named _ e hq
          rw [hnames] at h1
          cases h1
      · rw [frame_lookup _ _ _ _ (wf_parts hwt).1]
        cases hq : t.has u.root with
        | true =>
          obtain ⟨n, hn, he⟩ := node_of_has hq
          have h1 := (wf_parts hwt).2.2.1 n hn
          rw [← he, Option.isNone_iff_eq_none.1 h1] at hconst
          cases hconst
        | false => rw [node?_none_of_has hq]; rfl


theorem values_of_versions (hl : StateLaws σ) {parts : Bool} (hw : st.WellFormed = true) (hev : EntryVers st ev)
    (D : FrameOf st a v rs)
    (hheld : ∀ x ∈ xs, ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver →
      ∃ e, (overRoots a rs).lookup x = some e)
    (hsrc : CountedSources σ st v (overRoots a rs) us)
    (hkept : us ≠ [] → ConstantsKept σ.toRelSetting a.entry a.store)
    (hr : st.valuesFor xs ev (some us) parts = (t, m))
    (hown : ∀ x h, (m.batch σ (overRoots a rs)).lookup x = some h → v.own x = h) :
    (Grow st t ∧ t.WellFormed = true ∧ ∀ fact ∈ t.facts, fact ∈ st.facts ∨ TypeFactHolds t v fact) ∧
    (∀ x y, m.name x = some y → NameValue st t v a rs m x y) ∧
    (∀ u ∈ us, ∀ y, u.mapped m = some y →
      MappedContent σ t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) y ∧
        u.Agrees σ m (overRoots a rs) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    (∀ (s body : Stated) (avoid : List String), s.readUses ⊆ us → s.checkedValues σ m avoid = some body →
      ReadMapAgrees σ m s (overRoots a rs) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    ∀ u ∈ us, ∀ b y, u.selection = some b → u.mapped m = some y → m.length u.root = none →
      (st.selectsFormal u.root = false ∨ parts = false ∧ SelectedBases st v u.root) → ∃ W ty, Holds1 t v y W ty ∧ typedHeld σ (.owned W) ty = true := by
  have req : m.requests = some us := by
    let m0 : ReadMap := { requests := some us, shadowed := fun y => (st.names.lookup y).isSome, parts }
    have hfold : xs.eraseDups.foldl (Extend.nameStep ev) (st, m0) = (t, m) :=
      (Extend.valuesFor_eq st xs ev (some us) parts).symm.trans hr
    have g := names_grow hl ev xs.eraseDups st m0
      ⟨Extend.MapInv.start (Extend.wellFormed_iff.1 hw) rfl, fun _ _ h => nomatch h⟩
    rw [hfold] at g
    exact g.requests
  exact values_of_requests hl hw hev D hheld hsrc hkept (RequestCover.refl _ us) hr
    (by rw [← req] <;> rfl) hown

/-- What the values made for a point's reads give, of the state and the map
they end in. A use whose root is none of the names is mapped to no value. -/
theorem values_of (hl : StateLaws σ) {parts : Bool} (hw : st.WellFormed = true) (hev : EntryVers st ev)
    (D : FrameOf st a v rs)
    (hheld : ∀ x ∈ xs, ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver →
      ∃ e, (overRoots a rs).lookup x = some e)
    (hsrc : CountedSources σ st v (overRoots a rs) us)
    (hkept : us ≠ [] → ConstantsKept σ.toRelSetting a.entry a.store)
    (hr : st.valuesFor xs ev (some us) parts = (t, m))
    (hown : ∀ x h, (m.batch σ (overRoots a rs)).lookup x = some h → v.own x = h) :
    (Grow st t ∧ t.WellFormed = true ∧ ∀ fact ∈ t.facts, fact ∈ st.facts ∨ TypeFactHolds t v fact) ∧
    (∀ x y, m.name x = some y → NameValue st t v a rs m x y) ∧
    (∀ u ∈ us, ∀ y, u.mapped m = some y →
      MappedContent σ t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) y ∧
        u.Agrees σ m (overRoots a rs) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    (∀ (s body : Stated) (avoid : List String), s.readUses ⊆ us → s.checkedValues σ m avoid = some body →
      ReadMapAgrees σ m s (overRoots a rs) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    ∀ u ∈ us, ∀ b y, u.selection = some b → u.mapped m = some y → m.length u.root = none →
      st.selectsFormal u.root = false → ∃ W ty, Holds1 t v y W ty ∧ typedHeld σ (.owned W) ty = true := by
  obtain ⟨grow, names, uses, agrees, selected⟩ :=
    values_of_versions hl hw hev D hheld hsrc hkept hr hown
  exact ⟨grow, names, uses, agrees, fun u hu b y hs hy len excluded =>
    selected u hu b y hs hy len (.inl excluded)⟩

/-- At an arrival the state covers, the values made for the reads of its
point keep it covered. -/
theorem covered_with_facts (hl : StateLaws σ) (hw : st.WellFormed = true) (hev : EntryVers st ev)
    (hc : CoversUnder σ st a v) (hheld : HeldAt σ st a xs) (hsrc : ReadSources σ st v a us)
    (hr : st.valuesFor xs ev (some us) = (t, m))
    (hown : ∀ x h, (m.batch σ (pointFrame σ st v a)).lookup x = some h → v.own x = h) :
    (∀ fact ∈ t.facts, fact ∈ st.facts ∨ TypeFactHolds t v fact) ∧
    CoversUnder σ t a v ∧
    (∀ x y, m.name x = some y → NameValue st t v a (pointFrame σ st v a).roots m x y) ∧
    (∀ u ∈ us, ∀ y, u.mapped m = some y →
      MappedContent σ t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) y ∧
        u.Agrees σ m (pointFrame σ st v a) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    (∀ (s body : Stated) (avoid : List String), s.readUses ⊆ us → s.checkedValues σ m avoid = some body →
      ReadMapAgrees σ m s (pointFrame σ st v a) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    ∀ u ∈ us, ∀ b y, u.selection = some b → u.mapped m = some y → m.length u.root = none →
      SelectedBases st v u.root → ∃ W ty, Holds1 t v y W ty ∧ typedHeld σ (.owned W) ty = true := by
  obtain ⟨⟨G, hwt, j1⟩, h2, h3, h4, selected⟩ := values_of_versions hl hw hev (frameOf_of_covers hc) (fun x hx r ver hxr hv => by
      have h1 := List.all_eq_true.1 hheld x hx
      obtain ⟨p, hp, hag⟩ := hc.2.2.2.1 (r, ver) (mem_of_lookup _ hv)
      rw [hxr] at h1
      dsimp only at h1 hp hag
      rw [hv, hp] at h1
      dsimp only at h1
      cases hs : a.store.get? p with
      | none => simp [hs] at h1
      | some h =>
        unfold RootAgreement at hag
        rw [formal?_of_name hxr] at hag
        exact (frameOf_of_covers hc).present x r ver h hxr hv (hag.1.symm.trans hs))
    (frameSources_of_covers hc hsrc).counted
    (fun hne => by
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
      exact (hsrc u hu).1) hr hown
  refine ⟨j1, kept_covers hw hwt G.mem G.kept (fun fact hf => ?_) hc, h2, h3, h4,
    fun u hu b y sel mapped len bases => selected u hu b y sel mapped len (.inr ⟨rfl, bases⟩)⟩
  rcases j1 fact hf with h | ⟨n, hn, ⟨sv, hk⟩, hcn, hsn⟩
  · exact Or.inl h
  · exact Or.inr (typeFact_true hl hwt a hn hk hcn hsn)

theorem covered_with_selections (hl : StateLaws σ) (hw : st.WellFormed = true) (hev : EntryVers st ev)
    (hc : CoversUnder σ st a v) (hheld : HeldAt σ st a xs) (hsrc : ReadSources σ st v a us)
    (hr : st.valuesFor xs ev (some us) = (t, m))
    (hown : ∀ x h, (m.batch σ (pointFrame σ st v a)).lookup x = some h → v.own x = h) :
    CoversUnder σ t a v ∧
    (∀ x y, m.name x = some y → NameValue st t v a (pointFrame σ st v a).roots m x y) ∧
    (∀ u ∈ us, ∀ y, u.mapped m = some y →
      MappedContent σ t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) y ∧
        u.Agrees σ m (pointFrame σ st v a) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    (∀ (s body : Stated) (avoid : List String), s.readUses ⊆ us → s.checkedValues σ m avoid = some body →
      ReadMapAgrees σ m s (pointFrame σ st v a) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    ∀ u ∈ us, ∀ b y, u.selection = some b → u.mapped m = some y → m.length u.root = none →
      SelectedBases st v u.root → ∃ W ty, Holds1 t v y W ty ∧ typedHeld σ (.owned W) ty = true :=
  (covered_with_facts hl hw hev hc hheld hsrc hr hown).2

theorem covered_of (hl : StateLaws σ) (hw : st.WellFormed = true) (hev : EntryVers st ev)
    (hc : CoversUnder σ st a v) (hheld : HeldAt σ st a xs) (hsrc : ReadSources σ st v a us)
    (hr : st.valuesFor xs ev (some us) = (t, m))
    (hown : ∀ x h, (m.batch σ (pointFrame σ st v a)).lookup x = some h → v.own x = h) :
    CoversUnder σ t a v ∧
    (∀ x y, m.name x = some y → NameValue st t v a (pointFrame σ st v a).roots m x y) ∧
    (∀ u ∈ us, ∀ y, u.mapped m = some y →
      MappedContent σ t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) y ∧
        u.Agrees σ m (pointFrame σ st v a) (frameOf σ t (evalAll σ v t) a.entry a.store a.history)) ∧
    ∀ (s body : Stated) (avoid : List String), s.readUses ⊆ us → s.checkedValues σ m avoid = some body →
      ReadMapAgrees σ m s (pointFrame σ st v a) (frameOf σ t (evalAll σ v t) a.entry a.store a.history) := by
  obtain ⟨covered, names, uses, agrees, _⟩ :=
    covered_with_selections hl hw hev hc hheld hsrc hr hown
  exact ⟨covered, names, uses, agrees⟩

end Statement

end PointValues
end StateProof

/-- **Piece 4b.** The values made for the reads of a point keep a covered
arrival covered, and the map they give agrees with the point's frame. -/
theorem valuesForCovered : ValuesForCovered := by
  intro σ st xs ev us a v hl hw _ hev _ hc hheld hsrc
  generalize hr : st.valuesFor xs ev (some us) = r
  obtain ⟨t, m⟩ := r
  dsimp only
  intro hown
  obtain ⟨h1, h2, h3, h4⟩ := StateProof.PointValues.covered_of hl hw hev hc hheld hsrc hr hown
  refine ⟨h1, fun x y hy => ?_, h3, h4⟩
  obtain ⟨r, ver, e, _, q1, q2, q3, q4, q5, q6, _, _, _, q7⟩ := (h2 x y hy).value
  exact ⟨r, ver, e, q1, q2, q3, q4, q5, q6, q7⟩

end Kernel
