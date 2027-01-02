module

public import Whitefoot.ObligationProblem.WindowProof
public import Whitefoot.StateProof.CallWrites.Fold
public import Whitefoot.StateProof.Growing
public import Whitefoot.StateProof.WindowElements

/-!
# The values of a state's nodes read a problem's terms

`Base` says what the state a problem is made from has at an arrival: it is
formed, its facts hold, and the names taken to hold values of their types do.
Under it a node that is a copy of a part of another holds the part's integers
(`Base.copy`), so a name read through what it is a copy of is still read at
its value, and `Env.interp` reads terms and relations at their values
(`reading_of`), under the bound variables and the reads of a range clause too
(`Under`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal ChangedShape)
open StateProof

variable {σ : StateSetting}

/-! ## Symbolic paths and concrete ones -/

theorem stepsOf_concrete {L : Labels} {g : String → Mem} : ∀ {path : SPath} {p : List PathVal},
    concrete L (fun x => g x []) path = some p → stepsOf L g path = p
  | [], p, h => by
    simp only [concrete, Option.some.injEq] at h
    subst h
    rfl
  | .index x :: rest, p, h => by
    simp only [concrete] at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    show PathVal.sub (g x []) :: stepsOf L g rest = _
    rw [stepsOf_concrete hq]
  | .field f :: rest, p, h => by
    simp only [concrete, Label.ofStep, Option.bind_some] at h
    cases hn : labelAt L (.field f) with
    | none => rw [hn] at h; cases h
    | some n =>
      cases hq : concrete L (fun x => g x []) rest with
      | none => rw [hn, hq] at h; cases h
      | some q =>
        rw [hn, hq] at h
        cases h
        show (labelStep L (.field f)).getD (.sel L.length) :: stepsOf L g rest = _
        rw [stepsOf_concrete hq]
        simp only [labelStep, Label.ofStep, Option.bind_some, hn, Option.map_some, Option.getD_some]
  | .payload u f :: rest, p, h => by
    simp only [concrete, Label.ofStep, Option.bind_some] at h
    cases hn : labelAt L (.payload u f) with
    | none => rw [hn] at h; cases h
    | some n =>
      cases hq : concrete L (fun x => g x []) rest with
      | none => rw [hn, hq] at h; cases h
      | some q =>
        rw [hn, hq] at h
        cases h
        show (labelStep L (.payload u f)).getD (.sel L.length) :: stepsOf L g rest = _
        rw [stepsOf_concrete hq]
        simp only [labelStep, Label.ofStep, Option.bind_some, hn, Option.map_some, Option.getD_some]

/-- The type a walk of a path ends at is the path's. -/
theorem walk_ty {idx : String → Option Int} : ∀ (path : SPath) (w : Owned) (ty el : σ.Ty) (t : Path),
    walkPath σ idx w ty path = some (t, el) → pathTy σ ty path = some el
  | [], w, ty, el, t, h => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]
    rfl
  | s :: rest, w, ty, el, t, h => by
    have go : ∀ (t1 : Path) (el1 : σ.Ty) (b : Bool),
        (match w.at? t1 with
          | some w' => (walkPath σ idx w' el1 rest).map fun (p, t) => (t1 ++ p, t)
          | none => if rest.isEmpty && b then some (t1, el1) else none) = some (t, el) →
        pathTy σ el1 rest = some el := by
      intro t1 el1 b h4
      cases ha : w.at? t1 with
      | none =>
        rw [ha] at h4
        dsimp only at h4
        split at h4
        · next hr =>
          rw [Bool.and_eq_true] at hr
          rw [List.isEmpty_iff.1 hr.1]
          cases h4
          rfl
        · cases h4
      | some w' =>
        rw [ha] at h4
        dsimp only at h4
        obtain ⟨⟨r, el2⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h4
        cases h2
        exact walk_ty rest w' el1 _ r h1
    cases s with
    | field f =>
      simp only [walkPath] at h
      simp only [pathTy]
      cases hf : σ.field ty f with
      | none => rw [hf] at h; cases h
      | some e =>
        obtain ⟨i, el1⟩ := e
        rw [hf] at h
        exact go [i] el1 _ h
    | payload u f =>
      simp only [walkPath] at h
      simp only [pathTy]
      cases hv : σ.variants ty with
      | none => rw [hv] at h; cases h
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none => rw [hv, hf] at h; cases h
        | some e =>
          obtain ⟨i, el1⟩ := e
          rw [hv, hf] at h
          dsimp only at h
          split at h
          · exact go [i] el1 _ h
          · cases h
    | index x =>
      simp only [walkPath] at h
      simp only [pathTy]
      cases he : σ.element ty with
      | none => rw [he] at h; cases h
      | some el1 =>
        cases hz : idx x with
        | none => rw [he, hz] at h; cases h
        | some z =>
          rw [he, hz] at h
          dsimp only at h
          cases hk : σ.slot ty w z with
          | none => rw [hk] at h; cases h
          | some k =>
            rw [hk] at h
            exact go _ el1 _ h

/-! ## Stand-ins -/

/-- At a type with a stand-in, a content in the type's range is an owned
value. -/
theorem owned_of_default {ty : σ.Ty} {h : Held} (hd : (defaultHeld σ ty).isSome = true)
    (hr : inTypeRange σ h ty = true) : ∃ w, h = .owned w := by
  unfold defaultHeld at hd
  unfold inTypeRange at hr
  cases h with
  | owned w => exact ⟨w, rfl⟩
  | ref p ks =>
    exfalso
    cases h1 : σ.range ty with
    | some e => simp [h1] at hr
    | none =>
      cases h2 : σ.variants ty with
      | none => simp [h1, h2] at hd
      | some vs => cases vs <;> simp [h1, h2] at hd hr
  | range b es ks =>
    exfalso
    cases h1 : σ.range ty with
    | some e => simp [h1] at hr
    | none =>
      cases h2 : σ.variants ty with
      | none => simp [h1, h2] at hd
      | some vs => cases vs <;> simp [h1, h2] at hd hr

/-! ## A state at an arrival -/

/-- What a problem's state has at an arrival under a valuation. -/
structure Base (E : Env σ) (v : SValuation) (entry now : Store) (hist : σ.History) : Prop where
  laws : StateLaws σ
  wf : E.st.WellFormed = true
  sound : E.sound = true
  chooses : v.choosesIn E.st
  facts : FactsHold σ E.st v entry now hist
  consts : ConstantsInStore σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist)
  typed : ∀ x ∈ E.typed, ∀ n, E.st.node? x = some n → (∃ sv, n.kind = .val sv) →
    ∃ w, contentValue (evalAll σ v E.st) x = some w ∧ σ.typed w n.ty = true
  made : ∀ x ∈ E.made, ∃ w, contentValue (evalAll σ v E.st) x = some w

variable {E : Env σ} {v : SValuation} {entry now : Store} {hist : σ.History}

/-- Recover the row check from the active fact itself. No additional
equation or valuation hypothesis is needed by the problem. -/
theorem Base.back_agrees (B : Base E v entry now hist) {fact : Fact}
    (member : fact ∈ E.st.facts) (active : v.holds fact.cond = true)
    {d : BackExit} (link : fact.backExit = some d) :
    d.agrees σ (contentIn (evalAll σ v E.st)) E.st.tyOf = true :=
  FactsHold.back_agrees B.facts member active link

theorem Base.ordered (B : Base E v entry now hist) : keysOrdered E.keys = true := by
  have h := B.sound
  unfold Env.sound at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem Base.few (B : Base E v entry now hist) : E.keys.length ≤ localBase := by
  have h := B.sound
  unfold Env.sound at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

theorem Base.names (B : Base E v entry now hist) : noRepeat (E.st.nodes.map (·.name)) = true := (wf_parts B.wf).1

theorem Base.mem_node (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) :
    E.mem v (evalAll σ v E.st) n.name = nodeMem E v (evalAll σ v E.st) (E.mem v (evalAll σ v E.st)) n :=
  memList_fix E v _ E.st.nodes (wf_parts B.wf).1 (wf_parts B.wf).2.1 n hn

theorem Base.mem_content (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {w : Owned}
    (hc : contentValue (evalAll σ v E.st) n.name = some w) (q : List PathVal) :
    E.mem v (evalAll σ v E.st) n.name q = leaf σ E.labels q w n.ty := by
  rw [B.mem_node hn]
  unfold nodeMem
  rw [hc]

theorem Base.mem_fallback (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes)
    (hc : contentValue (evalAll σ v E.st) n.name = none) :
    E.mem v (evalAll σ v E.st) n.name =
      fallback E v (evalAll σ v E.st) (E.mem v (evalAll σ v E.st)) n := by
  rw [B.mem_node hn]
  unfold nodeMem
  rw [hc]

/-- A name's integers are those of the value it holds. -/
theorem Base.mem_named (B : Base E v entry now hist) {x : String} {w : Owned} {t : σ.Ty}
    (hc : contentValue (evalAll σ v E.st) x = some w) (ht : E.st.tyOf x = some t) (q : List PathVal) :
    E.mem v (evalAll σ v E.st) x q = leaf σ E.labels q w t := by
  obtain ⟨n, hn, rfl⟩ := node_of_content (Growing.contentValue_some hc)
  rw [tyOf_of_mem B.names hn] at ht
  cases ht
  exact B.mem_content hn hc q

theorem Base.index (B : Base E v entry now hist) {x : String} {z : Int}
    (h : contentIndex (evalAll σ v E.st) x = some z) : E.mem v (evalAll σ v E.st) x [] = z := by
  unfold contentIndex at h
  split at h
  · next b s z' hc =>
    cases h
    obtain ⟨n, hn, rfl⟩ := node_of_content (Growing.contentValue_some hc)
    rw [B.mem_content hn hc]
    rfl
  · cases h

theorem reaches_ok (laws : StateLaws σ) {x : String} {path : SPath} {ty : σ.Ty} (h : E.reaches x path ty = true) :
    ∃ t, E.st.tyOf x = some t ∧ pathTy σ t path = some ty := by
  unfold Env.reaches at h
  cases h1 : E.st.tyOf x with
  | none => rw [h1] at h; cases h
  | some t =>
    rw [h1, Option.bind_some] at h
    cases h2 : pathTy σ t path with
    | none => rw [h2] at h; cases h
    | some t' =>
      rw [h2] at h
      exact ⟨t, rfl, by rw [h2, laws.same_ty _ _ h]⟩

/-- The integers of what a version holds along a path are the version's below
the path. -/
theorem Base.read_mem (B : Base E v entry now hist) {x : String} {path : SPath} {t ty : σ.Ty} {w : Owned}
    {p : List PathVal} (ht : E.st.tyOf x = some t) (hp : pathTy σ t path = some ty)
    (hr : readContent σ (evalAll σ v E.st) E.st.tyOf x path = some (.owned w))
    (hc : concrete E.labels (fun y => E.mem v (evalAll σ v E.st) y []) path = some p) (q : List PathVal) :
    E.mem v (evalAll σ v E.st) x (p ++ q) = leaf σ E.labels q w ty := by
  unfold readContent at hr
  split at hr
  · next he =>
    rw [List.isEmpty_iff.1 he] at hp hc
    simp only [concrete, Option.some.injEq] at hc
    simp only [pathTy, Option.some.injEq] at hp
    subst hc hp
    exact B.mem_named (Growing.contentValue_of hr) ht q
  · obtain ⟨w0, h0, hr⟩ := rel_bind_some hr
    obtain ⟨t', h1, hr⟩ := rel_bind_some hr
    obtain ⟨⟨m, el⟩, h2, hr'⟩ := rel_bind_some hr
    rw [ht] at h1
    cases h1
    obtain ⟨w1, h3, h4⟩ := rel_map_some (show (w0.at? m).map Held.owned = some (.owned w) from hr')
    cases h4
    have hel : el = ty := by
      have := walk_ty _ _ _ _ _ h2
      rw [hp] at this
      exact (Option.some.inj this).symm
    subst hel
    rw [B.mem_named h0 ht]
    exact leaf_reach p q w0 w t el m (walk_reach (fun y z hy => B.index hy) path p w0 t el m hc h2) h3

/-- A copy of a part holds the part's integers. -/
theorem Base.copy (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : String × SPath}
    (hc : E.copyOf n = some c) {p : List PathVal}
    (hp : concrete E.labels (fun y => E.mem v (evalAll σ v E.st) y []) c.2 = some p) (q : List PathVal) :
    E.mem v (evalAll σ v E.st) n.name q = E.mem v (evalAll σ v E.st) c.1 (p ++ q) := by
  cases hw : contentValue (evalAll σ v E.st) n.name with
  | none =>
    rw [B.mem_fallback hn hw]
    unfold fallback
    rw [hc]
    dsimp only
    rw [stepsOf_concrete hp]
  | some w =>
    rw [B.mem_content hn hw]
    have hcont := Growing.contentValue_some hw
    unfold Env.copyOf at hc
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hc
    obtain ⟨t, ht, hpt⟩ := reaches_ok B.laws h2
    refine (B.read_mem ht hpt ?_ hp q).symm
    obtain ⟨name, kind, ty⟩ := n
    dsimp only at h1
    split at h1
    · cases h1
      exact Growing.val_content B.wf hn rfl hcont
    · have h3 := Growing.val_content B.wf hn rfl hcont
      have h4 : (none : Option Held) = some (.owned w) := h3
      cases h4
    · cases h1
      have h3 := Growing.node_content B.wf v hn
      rw [hcont] at h3
      exact h3.symm
    · cases h1

/-! ## A valuation of the atoms -/

/-- An interpretation that has the versions' integers, the domain predicates
and each atom of the lists as `Env.interp` does; a clause's own atoms, which
are `localBase` or more, may have any value. -/
structure Below (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held))
    (J : Interp) : Prop where
  mem : J.mem = E.versMem v M
  dom : J.dom = (E.interp f v M).dom
  val : ∀ a, a < localBase → J.val a = E.val f v M a

theorem below_interp (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held)) :
    Below E f v M (E.interp f v M) := ⟨rfl, rfl, fun _ _ => rfl⟩

/-- A list's atom has its key's value. -/
theorem Base.key_at (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)}
    {J : Interp} (hJ : Below E f v M J) {k : Key} {a : Der.Atom} (h : E.keys[a]? = some k) :
    J.val a = keyVal E f v M J.val k := by
  have hlt : a < localBase := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h).1 B.few
  rw [hJ.val a hlt, Env.val_key B.ordered f v M h]
  have h2 := List.all_eq_true.1 B.ordered (k, a) (List.mk_mem_zipIdx_iff_getElem?.2 h)
  exact keyVal_congr (i := a) h2 fun b hb => (hJ.val b (Nat.lt_trans hb hlt)).symm

theorem Base.key_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)}
    {J : Interp} (hJ : Below E f v M J) {k : Key} {a : Der.Atom} (h : E.key k = .ok a) :
    J.val a = keyVal E f v M J.val k := B.key_at hJ (key_ok h)

/-- The atom of a literal is 1 where the literal holds, and 0 elsewhere. -/
theorem Base.holds_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)}
    {J : Interp} (hJ : Below E f v M J) {l : Lit} {a : Der.Atom} (h : E.key (.holds l) = .ok a) :
    (l.holds J ∧ J.val a = 1) ∨ (¬ l.holds J ∧ J.val a = 0) := by
  have h1 := B.key_val hJ h
  simp only [keyVal] at h1
  have h2 : l.holds { val := J.val, mem := E.versMem v M, dom := E.domHolds } ↔ l.holds J :=
    Der.Elaborate.holds_congr (J := J) (J' := { val := J.val, mem := E.versMem v M, dom := E.domHolds })
      hJ.dom.symm hJ.mem.symm l fun _ _ => rfl
  by_cases hl : l.holds J
  · rw [ite_eq_left (h2.2 hl)] at h1
    exact Or.inl ⟨hl, h1⟩
  · rw [ite_eq_right fun h3 => hl (h2.1 h3)] at h1
    exact Or.inr ⟨hl, h1⟩

theorem ver_mem {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)} {J : Interp}
    (hJ : Below E f v M J) {k : VerKey} {n : Nat} (h : E.ver k = .ok n) : J.mem n = verMem E v M k := by
  rw [hJ.mem]
  exact Env.mem_ok v M h

theorem Base.pathTr_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) : ∀ {p : SPath} {p' : List Der.Step}, pathTr E p = .ok p' →
      concrete E.labels (fun y => E.mem v (evalAll σ v E.st) y []) p = some (p'.map (Der.Step.val J.val))
  | [], p', h => by
    have h' : (pure [] : Tr σ (List Der.Step)) = .ok p' := h
    cases pure_ok h'
    rfl
  | s :: rest, p', h => by
    unfold pathTr at h
    rw [List.mapM_cons] at h
    obtain ⟨s', hs, h⟩ := bind_ok h
    obtain ⟨ps, hps, h⟩ := bind_ok h
    cases pure_ok h
    have ih := B.pathTr_val hJ (p := rest) (p' := ps) hps
    cases s with
    | index x =>
      obtain ⟨n, hn, hs⟩ := bind_ok hs
      obtain ⟨a, ha, hs⟩ := bind_ok hs
      cases pure_ok hs
      have h1 := B.key_val hJ ha
      have h2 : J.val a = E.mem v (evalAll σ v E.st) x [] := by
        rw [h1]
        show E.versMem v (evalAll σ v E.st) n [] = _
        rw [Env.mem_ok v _ hn]
        rfl
      simp only [concrete, ih, Option.map_some, List.map_cons, Der.Step.val, Der.Affine.eval_var, h2]
    | field f' =>
      obtain ⟨n, hn, hs⟩ := bind_ok hs
      cases pure_ok hs
      simp only [concrete, Label.ofStep, Option.bind_some, label_ok hn, ih, List.map_cons, Der.Step.val]
    | payload u f' =>
      obtain ⟨n, hn, hs⟩ := bind_ok hs
      cases pure_ok hs
      simp only [concrete, Label.ofStep, Option.bind_some, label_ok hn, ih, List.map_cons, Der.Step.val]

theorem Base.originPath_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {g : String → Tr σ (Nat × List Der.Step)}
    (hg : ∀ x o, g x = .ok o → ∀ q,
      E.mem v (evalAll σ v E.st) x q = J.mem o.1 (o.2.map (Der.Step.val J.val) ++ q)) :
    ∀ {p : SPath} {p' : List Der.Step}, originPath E g p = .ok p' →
      concrete E.labels (fun y => E.mem v (evalAll σ v E.st) y []) p = some (p'.map (Der.Step.val J.val))
  | [], p', h => by
    have h' : (pure [] : Tr σ (List Der.Step)) = .ok p' := h
    cases pure_ok h'
    rfl
  | s :: rest, p', h => by
    unfold originPath at h
    rw [List.mapM_cons] at h
    obtain ⟨s', hs, h⟩ := bind_ok h
    obtain ⟨ps, hps, h⟩ := bind_ok h
    cases pure_ok h
    have ih := B.originPath_val hJ hg (p := rest) (p' := ps) hps
    cases s with
    | index x =>
      obtain ⟨o, ho, hs⟩ := bind_ok hs
      obtain ⟨a, ha, hs⟩ := bind_ok hs
      cases pure_ok hs
      have h2 : J.val a = E.mem v (evalAll σ v E.st) x [] := by
        rw [B.key_val hJ ha, hg x o ho [], List.append_nil, hJ.mem]
        rfl
      simp only [concrete, ih, Option.map_some, List.map_cons, Der.Step.val, Der.Affine.eval_var, h2]
    | field f' =>
      obtain ⟨n, hn, hs⟩ := bind_ok hs
      cases pure_ok hs
      simp only [concrete, Label.ofStep, Option.bind_some, label_ok hn, ih, List.map_cons, Der.Step.val]
    | payload u f' =>
      obtain ⟨n, hn, hs⟩ := bind_ok hs
      cases pure_ok hs
      simp only [concrete, Label.ofStep, Option.bind_some, label_ok hn, ih, List.map_cons, Der.Step.val]

/-- The version a node's parts are read at has the node's integers below the
path there. -/
theorem Base.origin_mem (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) : ∀ (n : Nat) (x : String) (o : Nat × List Der.Step),
      E.origin n x = .ok o → ∀ q, E.mem v (evalAll σ v E.st) x q = J.mem o.1 (o.2.map (Der.Step.val J.val) ++ q) := by
  intro n
  induction n with
  | zero =>
    intro x o h q
    unfold Env.origin at h
    obtain ⟨k, hk, rfl⟩ := map_ok h
    rw [ver_mem hJ hk]
    rfl
  | succ n ih =>
    intro x o h q
    unfold Env.origin at h
    split at h
    · next c hc =>
      obtain ⟨o', ho, h⟩ := bind_ok h
      obtain ⟨p, hp, h⟩ := bind_ok h
      cases pure_ok h
      obtain ⟨m, hm, hcm⟩ := rel_bind_some hc
      obtain ⟨hmem, rfl⟩ := node?_mem hm
      rw [B.copy hmem hcm (B.originPath_val hJ ih hp) q, ih c.1 o' ho]
      simp only [List.map_append, List.append_assoc]
    · obtain ⟨k, hk, rfl⟩ := map_ok h
      rw [ver_mem hJ hk]
      rfl

theorem nameVer_node (E : Env σ) (x : String) :
    E.nameVer (.node x) = E.origin E.st.nodes.length (E.runName x) := by
  simp only [Env.nameVer, Env.runName]
  cases E.runTwin x <;> rfl

theorem nameVer_raw (E : Env σ) (x : String) : E.nameVer (.raw x) = (E.ver (.raw (E.runName x))).map (·, []) := by
  simp only [Env.nameVer, Env.runName]
  cases E.runTwin x <;> rfl

/-- Equal range observations consult the same captured source in the
same store version, including when that source has no content. -/
theorem Base.runName (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) :
    ∃ m ∈ E.st.nodes, E.runName n.name = m.name ∧ m.ty = n.ty ∧
      contentIn (evalAll σ v E.st) m.name = contentIn (evalAll σ v E.st) n.name := by
  unfold Env.runName Env.runTwin
  simp only [node?_of_mem B.names hn]
  cases hr : runRead n with
  | none => exact ⟨n, hn, rfl, rfl, rfl⟩
  | some key =>
    dsimp only
    generalize hm : E.st.nodes.find? (fun m => runRead m == some key && σ.sameTy n.ty m.ty) = found
    cases found with
    | none => exact ⟨n, hn, rfl, rfl, rfl⟩
    | some m =>
      have hm' := List.mem_of_find?_eq_some hm
      have both : (runRead m == some key && σ.sameTy n.ty m.ty) = true := by
        have := List.find?_some hm
        exact this
      obtain ⟨hkey, ht⟩ := Bool.and_eq_true_iff.1 both
      have hty : n.ty = m.ty := B.laws.same_ty _ _ ht
      refine ⟨m, hm', rfl, hty.symm, ?_⟩
      rw [Growing.node_content B.wf v hm', Growing.node_content B.wf v hn]
      have hs : runRead m = some key := beq_iff_eq.1 hkey
      obtain ⟨mn, mk, mt⟩ := m
      obtain ⟨nn, nk, nt⟩ := n
      dsimp only at hty
      subst hty
      unfold runRead at hr hs
      dsimp only at hr hs ⊢
      split at hr <;> cases hr <;> split at hs <;> cases hs <;>
        simp only [evalNode, nodeContent]

theorem Base.named_sub (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {n : SNode σ} (hn : n ∈ E.st.nodes) {w : Owned}
    (hw : contentIn (evalAll σ v E.st) n.name = some (.owned w)) {o : Nat × List Der.Step}
    (ho : E.nameVer (.node n.name) = .ok o) :
    Sub σ E.labels J o.1 (o.2.map (Der.Step.val J.val)) w n.ty := by
  obtain ⟨m, hm, he, ht, hc⟩ := B.runName hn
  rw [nameVer_node] at ho
  rw [he] at ho
  intro q
  rw [← B.origin_mem hJ _ _ o ho q, B.mem_content hm (Growing.contentValue_of (hc.trans hw)), ht]

/-- A checked measure may name the same projection as another read. -/
theorem Base.named_value_sub (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {x : String} {w : Owned} {t : σ.Ty}
    (hw : contentValue (evalAll σ v E.st) x = some w) (ht : E.st.tyOf x = some t)
    {o : Nat × List Der.Step} (ho : E.nameVer (.node x) = .ok o) :
    Sub σ E.labels J o.1 (o.2.map (Der.Step.val J.val)) w t := by
  obtain ⟨n, hn, rfl⟩ := node_of_content (Growing.contentValue_some hw)
  rw [tyOf_of_mem B.names hn] at ht
  cases ht
  exact B.named_sub hJ hn (Growing.contentValue_some hw) ho

/-! ## Which nodes hold a value -/

/-- A node that has another's content whole. -/
theorem Base.whole_content (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {y : String}
    (h : n.whole = some y) : contentIn (evalAll σ v E.st) n.name = contentIn (evalAll σ v E.st) y := by
  rw [Growing.node_content B.wf v hn]
  obtain ⟨name, kind, ty⟩ := n
  unfold SNode.whole at h
  dsimp only at h
  split at h
  · cases h
    simp only [evalNode, nodeContent]
  · split at h
    · next hc =>
      cases h
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at hc
      simp only [evalNode, nodeContent, readContent, List.isEmpty_nil, ↓reduceIte]
      cases contentIn (evalAll σ v E.st) y with
      | none => rfl
      | some w => simp only [Option.filter_some, inTypeRange, hc.1, hc.2, ↓reduceIte]
    · cases h
  · cases h

theorem Base.holder_content (B : Base E v entry now hist) (x : String) :
    contentIn (evalAll σ v E.st) (E.holder x) = contentIn (evalAll σ v E.st) x := by
  have go : ∀ (n : Nat) (x : String),
      contentIn (evalAll σ v E.st) (E.wholeOf n x) = contentIn (evalAll σ v E.st) x := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      unfold Env.wholeOf
      split
      · next y hy =>
        obtain ⟨m, hm, hw⟩ := rel_bind_some hy
        obtain ⟨hmem, rfl⟩ := node?_mem hm
        rw [ih y, B.whole_content hmem hw]
      · rfl
  exact go _ x

theorem Base.holder_value (B : Base E v entry now hist) (x : String) :
    contentValue (evalAll σ v E.st) (E.holder x) = contentValue (evalAll σ v E.st) x := by
  unfold contentValue
  rw [B.holder_content]

theorem Base.ex_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {x : String} {a : Der.Atom} (h : E.exAt x = .ok a) :
    J.val a = if (contentValue (evalAll σ v E.st) x).isSome then 1 else 0 := by
  rw [B.key_val hJ (show E.key (.ex (E.holder x)) = .ok a from h)]
  simp only [keyVal, B.holder_value]

/-! ## Reading terms -/

/-- What a frame and an interpretation have in a context of a translation: the
frame is that of the state's values with the context's bound variables, and
the interpretation gives them, and the clause's own reads, their values. -/
structure Under (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held))
    (C : Ctx) (g : RelFrame σ.toRelSetting) (J : Interp) : Prop extends Below E f v M J where
  cond : v.holds C.cond = true
  frame : g = { f with bound := g.bound }
  bound : ∀ x, g.bound.lookup x = (C.bound.lookup x).map J.val
  locals : ∀ r ∈ C.locals, J.val r.atom = J.mem r.ver (r.path.map (Der.Step.val J.val))
  read : ∀ x ∈ C.read, σ.constant x = none → ∃ e w, f.lookup x = some e ∧ e.held = .owned w

/-- The frame of a state's values has each value's stand-in or content. -/
theorem Base.frame_node (B : Base E v entry now hist) {n : SNode σ} {sv : SVal} (hn : n ∈ E.st.nodes)
    (hk : n.kind = .val sv) :
    (frameOf σ E.st (evalAll σ v E.st) entry now hist).lookup n.name =
      (frameHeld σ (evalAll σ v E.st) n).map fun h => ⟨n.name, .binding ([], 0) n.name, h, n.ty⟩ := by
  rw [frame_lookup _ _ _ _ B.names, node?_of_mem B.names hn, Option.bind_some]
  obtain ⟨name, kind, ty⟩ := n
  cases hk
  rfl

theorem Base.frame_other (B : Base E v entry now hist) {x : String}
    (h : ∀ n, E.st.node? x = some n → ∀ sv, n.kind ≠ .val sv) :
    (frameOf σ E.st (evalAll σ v E.st) entry now hist).lookup x = none := by
  rw [frame_lookup _ _ _ _ B.names]
  cases hn : E.st.node? x with
  | none => rfl
  | some n =>
    have h1 := h n hn
    obtain ⟨name, kind, ty⟩ := n
    cases kind with
    | val sv => exact absurd rfl (h1 sv)
    | ver d => rfl

/-- What a value's name is bound to lies in its type's range. -/
theorem Base.held_inRange (B : Base E v entry now hist) {n : SNode σ} {sv : SVal} (hn : n ∈ E.st.nodes)
    (hk : n.kind = .val sv) {h : Held} (hh : frameHeld σ (evalAll σ v E.st) n = some h) :
    inTypeRange σ h n.ty = true := by
  unfold frameHeld at hh
  split at hh
  · next h' hc =>
    cases hh
    rw [Growing.node_content B.wf v hn, evalNode_val hk] at hc
    exact (Option.filter_eq_some_iff.1 hc).2
  · exact defaultHeld_inRange B.laws hh

/-- A value named by a type fact whose condition holds, or known to hold one of
its type, has a content. -/
theorem Base.valued_content (B : Base E v entry now hist) {c : Cond} (hc : v.holds c = true) {n : SNode σ}
    {sv : SVal} (hn : n ∈ E.st.nodes) (hk : n.kind = .val sv) (h : E.valued c n.name = true) :
    (contentIn (evalAll σ v E.st) n.name).isSome = true := by
  unfold Env.valued at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨w, hw, _⟩ := B.typed n.name (by simpa using h) n (node?_of_mem B.names hn) ⟨sv, hk⟩
    rw [Growing.contentValue_some hw]
    rfl
  · obtain ⟨w, hw⟩ := B.made n.name (by simpa using h)
    rw [Growing.contentValue_some hw]
    rfl
  · obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hcond : v.holds f.cond = true := by
      unfold SValuation.holds at hc ⊢
      rw [List.all_eq_true] at hc h2 ⊢
      exact fun t ht => hc t (by simpa using h2 t ht)
    refine (B.facts f hf hcond).2.1 ?_ n.name (by simpa using h3) ?_
    · revert h1
      cases f.source <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))
    · unfold State.isVal
      rw [node?_of_mem B.names hn]
      obtain ⟨name, kind, ty⟩ := n
      cases hk
      rfl

theorem nameAt_ok {C : Ctx} {x : String} {k : VerKey} {ty : σ.Ty} {typed : Bool}
    (h : E.nameAt C x = some (k, ty, typed)) : ∃ n sv, n ∈ E.st.nodes ∧ n.name = x ∧ n.kind = .val sv ∧ n.ty = ty ∧
      typed = E.typed.contains x ∧
      k = if E.valued C.cond x || (defaultHeld σ ty).isNone then .node x else .raw x := by
  unfold Env.nameAt at h
  split at h
  · next nm sv ty' hn =>
    cases h
    obtain ⟨h1, h2⟩ := node?_mem hn
    exact ⟨_, sv, h1, h2, rfl, rfl, rfl, rfl⟩
  · cases h

theorem nameAt_none {C : Ctx} {x : String} (h : E.nameAt C x = none) :
    ∀ n, E.st.node? x = some n → ∀ sv, n.kind ≠ .val sv := by
  intro n hn sv hk
  unfold Env.nameAt at h
  rw [hn] at h
  obtain ⟨name, kind, ty⟩ := n
  cases hk
  cases h

theorem Base.no_const (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) :
    σ.constant n.name = none := by
  have h := (wf_parts B.wf).2.2.1 n hn
  simpa using h

theorem lookup_bound {f g : RelFrame σ.toRelSetting} (h : g = { f with bound := g.bound }) (x : String) :
    g.lookup x = f.lookup x := by
  rw [h]
  rfl

/-- A term that names no bound variable is the integer it is outside the
clause. -/
theorem Under.unbound_int {f g : RelFrame σ.toRelSetting} {M : List (String × Option Held)} {C : Ctx} {J : Interp}
    (U : Under E f v M C g J) (hf : f.bound = []) {t : Term}
    (hb : (t.names.any fun x => (C.bound.lookup x).isSome) = false) :
    evalInt σ.toRelSetting g t = evalInt σ.toRelSetting f t := by
  have h2 := Frames.evalVal_agree g [] t fun y hy => by
    have h3 : (C.bound.lookup y).isSome = false := by
      rw [List.any_eq_false] at hb
      cases hq : (C.bound.lookup y).isSome with
      | false => rfl
      | true => exact absurd hq (hb y (Frames.occ_names hy))
    rw [U.bound y]
    cases h4 : C.bound.lookup y with
    | none => rfl
    | some a => rw [h4] at h3; cases h3
  have h5 : ({ g with bound := [] } : RelFrame σ.toRelSetting) = f := by
    rw [U.frame, ← hf]
  unfold evalInt
  rw [h2, h5]

/-- The one name of a read is its own or that of a node of the same read. -/
theorem alike_cases (x : String) : E.alike x = x ∨ ∃ sv ty ty',
    (⟨x, .val sv, ty⟩ : SNode σ) ∈ E.st.nodes ∧ (⟨E.alike x, .val sv, ty'⟩ : SNode σ) ∈ E.st.nodes ∧
      σ.sameTy ty' ty = true ∧ readsPlace sv = true := by
  unfold Env.alike
  split
  · next nm sv ty hnode =>
    obtain ⟨mem, eq⟩ := node?_mem hnode
    change nm = x at eq
    subst eq
    split
    · next reads =>
      split
      · next n found =>
        have h := List.find?_some found
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        have mem' := List.mem_of_find?_eq_some found
        obtain ⟨name, kind, ty'⟩ := n
        obtain ⟨hk, like⟩ := h
        cases hk
        exact .inr ⟨sv, ty, ty', mem, mem', like, reads⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- Nodes of one read and one type are bound to one content. -/
theorem Base.read_alike (B : Base E v entry now hist) {x y : String} {sv : SVal} {ty : σ.Ty}
    (hx : (⟨x, .val sv, ty⟩ : SNode σ) ∈ E.st.nodes) (hy : (⟨y, .val sv, ty⟩ : SNode σ) ∈ E.st.nodes)
    (reads : readsPlace sv = true) :
    frameHeld σ (evalAll σ v E.st) ⟨y, .val sv, ty⟩ = frameHeld σ (evalAll σ v E.st) ⟨x, .val sv, ty⟩ := by
  have same : contentIn (evalAll σ v E.st) y = contentIn (evalAll σ v E.st) x := by
    refine (Growing.node_content B.wf v hy).trans (Eq.trans ?_ (Growing.node_content B.wf v hx).symm)
    cases sv <;> first | rfl | cases reads
  unfold frameHeld
  dsimp only
  rw [same]

/-- The interpretation reads terms and relations at their values. -/
theorem reading_of (B : Base E v entry now hist) {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp}
    (U : Under E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) C g J) :
    RelReading E C g J where
  read := by
    intro n p a h
    unfold Env.readAt at h
    split at h
    · split at h
      · next r hr =>
        cases h
        have h1 := List.find?_some hr
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
        rw [U.locals r (List.mem_of_find?_eq_some hr), h1.1, h1.2]
      · cases h
    · rw [B.key_val U.toBelow h, U.mem]
      rfl
  selected := by
    intro x m c ty e w ne hr hw
    obtain ⟨actual, t, mem, hd, _⟩ := (Growing.scalarBase_cases E.st x m).resolve_left ne
    have hframe := B.frame_node mem rfl
    have hconst := B.no_const mem
    dsimp only at hframe hconst
    rw [readAt, lookup_bound U.frame, hframe] at hr
    cases hb : List.lookup x g.bound
    case some => rw [hb] at hr; cases hr
    rw [hb] at hr
    dsimp only [frameHeld] at hr
    cases hc : contentIn (evalAll σ v E.st) x with
    | none => simp [hc, hd, constRead, hconst] at hr
    | some held =>
      simp only [hc, Option.map_some] at hr
      cases hr
      obtain ⟨a, u, t', b, rfl, _, hv, ht, ha, hu⟩ :=
        Growing.checkedMeasure_agrees B.wf (v := v) mem hc
      cases hw
      refine ⟨fun a he => ?_, b, ha, fun o ho => ⟨u, t', fun q => ?_, hu⟩⟩
      · rw [B.ex_val U.toBelow he, Growing.contentValue_of hc]
        rfl
      exact B.named_value_sub U.toBelow hv ht ho q
  alike := by
    intro x _ _
    rcases alike_cases (E := E) x with eq | ⟨sv, ty, ty', mem, mem', like, reads⟩
    · exact .inl eq
    have eq : ty' = ty := B.laws.same_ty _ _ like
    subst eq
    have lx := (lookup_bound U.frame x).trans (B.frame_node mem rfl)
    have ly := (lookup_bound U.frame (E.alike x)).trans (B.frame_node mem' rfl)
    dsimp only at lx ly
    rw [B.read_alike mem mem' reads] at ly
    refine .inr ⟨B.no_const mem', B.no_const mem, ?_⟩
    rw [lx, ly]
    cases frameHeld σ (evalAll σ v E.st) ⟨x, .val sv, ty'⟩ <;> rfl
  shared := by
    intro v' p y o n found ho hn
    obtain ⟨c, hc, found⟩ := List.exists_of_findSome?_eq_some found
    split at found
    · next nm x sel m ty hnode =>
      split at found
      · next checks =>
        obtain ⟨rfl, ne, like⟩ := checks
        split at found
        · next o' hx =>
          split at found
          · next here =>
            cases found
            rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at here
            obtain ⟨rfl, rfl⟩ := here
            obtain ⟨W, hW⟩ := B.made c hc
            obtain ⟨x', ty', mem, _, _⟩ := (Growing.scalarBase_cases E.st c "len").resolve_left ne
            have one := (node?_of_mem B.names mem).symm.trans hnode
            simp only [Option.some.injEq, SNode.mk.injEq, NodeKind.val.injEq, SVal.checkedMeasure.injEq] at one
            obtain ⟨_, ⟨ex, _, _⟩, et⟩ := one
            rw [← ex] at like hx
            rw [← et] at like
            obtain ⟨w, u, t, z, _, hxv, hyv, hty, ez, eu⟩ :=
              Growing.checkedMeasure_agrees B.wf (v := v) mem (Growing.contentValue_some hW)
            cases ht : E.st.tyOf x' with
            | none => rw [ht] at like; cases like
            | some s =>
              rw [ht] at like
              have eq : s = ty' := (B.laws.same_ty _ _ like).symm
              rw [eq] at ht
              rw [B.named_value_sub U.toBelow hyv hty ho [.sel n],
                B.named_value_sub U.toBelow hxv ht hx [.sel n]]
              have hl := labelAt_spec hn
              rw [leaf_end n (by simp only [partStep, hl]), leaf_end n (by simp only [partStep, hl])]
              simp only [endLeaf, hl, ez, eu]
          · cases found
        · cases found
      · cases found
    · cases found
  bound := U.bound
  term := by
    intro t a h hb z hz
    rw [B.key_val U.toBelow h]
    rw [U.unbound_int rfl hb] at hz
    simp only [keyVal, hz, Option.getD_some]
  made := by
    intro t a h hb
    rw [B.key_val U.toBelow h, U.unbound_int rfl hb]
    simp only [keyVal]
    cases (evalInt σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) (t.fill J.val)).isSome <;> simp
  name := by
    intro c x k ty typed hc hx h
    have holds : v.holds c = true := by
      rcases hc with rfl | rfl
      · exact U.cond
      · rfl
    obtain ⟨n, sv, hn, rfl, hk, rfl, ht, hver⟩ := nameAt_ok h
    refine ⟨B.no_const hn, fun e he => ?_⟩
    rw [lookup_bound U.frame, B.frame_node hn hk] at he
    obtain ⟨hd, hh, rfl⟩ := rel_map_some he
    refine ⟨rfl, fun w hw => ?_⟩
    dsimp only at hw
    subst hw
    refine ⟨B.held_inRange hn hk hh, fun htt => ?_, fun o ho q => ?_⟩
    · rw [ht] at htt
      obtain ⟨w', h1, h2⟩ := B.typed n.name (by simpa using htt) n (node?_of_mem B.names hn) ⟨sv, hk⟩
      unfold frameHeld at hh
      rw [Growing.contentValue_some h1] at hh
      cases hh
      exact h2
    · split at hver
      · next hv =>
        subst hver
        have hc : contentIn (evalAll σ v E.st) n.name = some (.owned w) := by
          unfold frameHeld at hh
          split at hh
          · next h' hc =>
            cases hh
            exact hc
          · next hc =>
            exfalso
            rw [Bool.or_eq_true] at hv
            rcases hv with hv | hv
            · have := B.valued_content holds hn hk hv
              rw [hc] at this
              cases this
            · rw [hh] at hv
              cases hv
        exact B.named_sub U.toBelow hn hc ho q
      · subst hver
        obtain ⟨m, hm, he, ht, hc⟩ := B.runName hn
        rw [nameVer_raw] at ho
        rw [he] at ho
        obtain ⟨k, hk, rfl⟩ := map_ok ho
        have hh' : frameHeld σ (evalAll σ v E.st) m = some (.owned w) := by
          unfold frameHeld
          rw [hc, ht]
          exact hh
        rw [ver_mem U.toBelow hk]
        simp only [verMem, node?_of_mem B.names hm, hh', ht, leafHeld, List.map_nil, List.nil_append]
  here := by
    intro x k ty typed hx h hor
    obtain ⟨n, sv, hn, rfl, hk, rfl, ht, hver⟩ := nameAt_ok h
    rw [lookup_bound U.frame]
    have give : ∀ w, frameHeld σ (evalAll σ v E.st) n = some (.owned w) →
        ∃ e w, (frameOf σ E.st (evalAll σ v E.st) entry now hist).lookup n.name = some e ∧ e.held = .owned w := by
      intro w hw
      rw [B.frame_node hn hk, hw]
      exact ⟨_, w, rfl, rfl⟩
    have content : ∀ w, contentValue (evalAll σ v E.st) n.name = some w →
        frameHeld σ (evalAll σ v E.st) n = some (.owned w) := by
      intro w hw
      unfold frameHeld
      rw [Growing.contentValue_some hw]
    rcases hor with h1 | h1 | h1 | h1 | ⟨a, h1, h2⟩
    · rw [ht] at h1
      obtain ⟨w, hw, _⟩ := B.typed n.name (by simpa using h1) n (node?_of_mem B.names hn) ⟨sv, hk⟩
      exact give w (content w hw)
    · have h2 : ∃ hd, frameHeld σ (evalAll σ v E.st) n = some hd := by
        unfold frameHeld
        split
        · exact ⟨_, rfl⟩
        · exact Option.isSome_iff_exists.1 h1
      obtain ⟨hd, h3⟩ := h2
      obtain ⟨w, rfl⟩ := owned_of_default h1 (B.held_inRange hn hk h3)
      exact give w h3
    · exact U.read _ h1 (B.no_const hn)
    · obtain ⟨w, hw⟩ := B.made n.name h1
      exact give w (content w hw)
    · rw [B.ex_val U.toBelow h1] at h2
      cases hw : contentValue (evalAll σ v E.st) n.name with
      | none => rw [hw] at h2; exact absurd h2 (by decide)
      | some w => exact give w (content w hw)
  ex := by
    intro x k ty typed a hx h hd ha e w he hw
    obtain ⟨n, sv, hn, rfl, hk, rfl, _, _⟩ := nameAt_ok h
    rw [lookup_bound U.frame, B.frame_node hn hk] at he
    obtain ⟨h0, hh, rfl⟩ := rel_map_some he
    dsimp only at hw
    subst hw
    have hc : contentValue (evalAll σ v E.st) n.name = some w := by
      unfold frameHeld at hh
      split at hh
      · next h' hc =>
        cases hh
        exact Growing.contentValue_of hc
      · rw [hd] at hh
        cases hh
    rw [B.ex_val U.toBelow ha, hc]
    simp
  const := by
    intro x t z hx h hc
    have h1 := B.frame_other (nameAt_none h)
    have hb : List.lookup x g.bound = none := by rw [U.bound, hx]; rfl
    have hl : g.lookup x = none := by rw [lookup_bound U.frame, h1]
    have hnow : g.now = now := by rw [U.frame]; rfl
    obtain ⟨_, h2⟩ := B.consts x t (some z) hc
    have h2' : ∀ hd, now.get? ⟨.constant x, []⟩ = some hd → ∃ b s, hd = .owned (.int b s z) :=
      fun hd hh => h2 z hd rfl hh
    simp only [evalVal, hb, hl, constRead, hc, hnow]
    cases hg : now.get? ⟨.constant x, []⟩ with
    | none => simp [hg]
    | some hd =>
      obtain ⟨b, s, rfl⟩ := h2' hd hg
      simp [Cursor.value?, hg, Val.ofOwned]
  agree := by
    intro x a b h1 h2
    unfold Env.typeName at h2
    unfold RelFrame.tyOf at h1
    rw [U.bound x] at h1
    cases hx : C.bound.lookup x with
    | some y =>
      rw [hx] at h1 h2
      exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
    | none =>
      rw [hx, Option.map_none] at h1
      rw [hx] at h2
      dsimp only at h1 h2
      rw [lookup_bound U.frame] at h1
      cases hn : E.nameAt C x with
      | none =>
        rw [hn] at h2
        rw [B.frame_other (nameAt_none hn)] at h1
        exact Option.some.inj (h1.symm.trans h2)
      | some e =>
        obtain ⟨k, ty, typed⟩ := e
        rw [hn] at h2
        cases h2
        obtain ⟨n, sv, hm, rfl, hk, rfl, _, _⟩ := nameAt_ok hn
        rw [B.frame_node hm hk] at h1
        cases hh : frameHeld σ (evalAll σ v E.st) n with
        | none =>
          rw [hh] at h1
          have h3 : (σ.constant n.name).map (·.1) = some a := h1
          rw [B.no_const hm] at h3
          cases h3
        | some hd =>
          rw [hh] at h1
          exact (Option.some.inj h1).symm
  doms := by
    intro d k h zs
    rw [U.dom]
    simp only [Env.interp, Env.domHolds, dom_ok B.laws h]
  app := by
    intro d i k h hk
    rw [ver_mem U.toBelow hk]
    simp only [verMem, dom_ok B.laws h]

/-! ## Versions -/

theorem nodup_of {α : Type} [BEq α] [LawfulBEq α] : ∀ {l : List α}, noRepeat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    unfold noRepeat at h
    rw [Bool.and_eq_true] at h
    exact List.nodup_cons.2 ⟨by simpa using h.1, nodup_of h.2⟩

theorem Base.labels (B : Base E v entry now hist) : E.labels.Nodup := by
  have h := B.sound
  unfold Env.sound at h
  simp only [Bool.and_eq_true] at h
  exact nodup_of h.1.1

theorem prefix_append : ∀ (p r : List PathVal), Der.isPrefix p (p ++ r) = true
  | [], _ => rfl
  | a :: p, r => by
    simp only [List.cons_append, Der.isPrefix, beq_self_eq_true, Bool.true_and]
    exact prefix_append p r

/-- The label a step of a symbolic path selects names the step. -/
theorem labelStep_ok {L : Labels} {s : SStep} {a : PathVal} (h : labelStep L s = some a) :
    ∃ l n, Label.ofStep s = some l ∧ L[n]? = some l ∧ a = .sel n := by
  unfold labelStep at h
  obtain ⟨n, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l, h2, h3⟩ := rel_bind_some h1
  exact ⟨l, n, h2, labelAt_spec h3, rfl⟩

theorem ofStep_inj {s s' : SStep} {l : Label} (h : Label.ofStep s = some l) (h' : Label.ofStep s' = some l) :
    s = s' := by
  cases s <;> cases s' <;> simp only [Label.ofStep, reduceCtorEq, Option.some.injEq] at h h' <;> subst h <;>
    simp only [reduceCtorEq, Label.field.injEq, Label.payload.injEq] at h'
  · rw [h']
  · rw [h'.1, h'.2]

theorem labelStep_inj {L : Labels} {s s' : SStep} {a : PathVal} (h : labelStep L s = some a)
    (h' : labelStep L s' = some a) : s = s' := by
  obtain ⟨l, n, h1, h2, rfl⟩ := labelStep_ok h
  obtain ⟨l', n', h1', h2', he⟩ := labelStep_ok h'
  cases he
  rw [h2] at h2'
  cases h2'
  exact ofStep_inj h1 h1'

theorem fieldsMem_at {L : Labels} {g : String → Mem} {a : PathVal} {r : List PathVal} {s : SStep} {y : String}
    (hs : labelStep L s = some a) : ∀ {fields : List (SStep × String)}, (fields.map (·.1)).Nodup →
      (s, y) ∈ fields → fieldsMem L g fields (a :: r) = g y r
  | [], _, h => by cases h
  | (s', y') :: rest, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [fieldsMem]
    rcases List.mem_cons.1 h with h | h
    · cases h
      rw [ite_eq_left hs]
    · rw [ite_eq_right, fieldsMem_at hs hn.2 h]
      intro h1
      rw [labelStep_inj h1 hs] at hn
      exact hn.1 (List.mem_map.2 ⟨_, h, rfl⟩)

theorem mapM_at {α β : Type} {g : α → Option β} : ∀ {xs : List α} {ws : List β}, xs.mapM g = some ws →
    ∀ {i : Nat} {x : α}, xs[i]? = some x → ∃ w, ws[i]? = some w ∧ g x = some w
  | [], _, _, i, x, hx => by simp at hx
  | y :: xs, ws, h, i, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨w, hw, h⟩ := rel_bind_some h
    obtain ⟨ws', hws, h⟩ := rel_bind_some h
    have he : w :: ws' = ws := Option.some.inj h
    subst he
    cases i with
    | zero =>
      have hxy : y = x := by simpa using hx
      subst hxy
      exact ⟨w, by simp, hw⟩
    | succ i =>
      obtain ⟨u, h1, h2⟩ := mapM_at hws (i := i) (by simpa using hx)
      exact ⟨u, by simpa using h1, h2⟩

theorem mapM_length {α β : Type} {g : α → Option β} : ∀ {xs : List α} {ws : List β}, xs.mapM g = some ws →
    ws.length = xs.length
  | [], ws, h => by
    rw [List.mapM_nil] at h
    cases (Option.some.inj h)
    rfl
  | y :: xs, ws, h => by
    rw [List.mapM_cons] at h
    obtain ⟨w, _, h⟩ := rel_bind_some h
    obtain ⟨ws', hws, h⟩ := rel_bind_some h
    have he : w :: ws' = ws := Option.some.inj h
    subst he
    rw [List.length_cons, List.length_cons, mapM_length hws]

theorem builds_at (laws : StateLaws σ) {ty : σ.Ty} {tag : Nat} {fields : List (SStep × String)}
    (h : E.builds ty tag fields = true) {i : Nat} {s : SStep} {y : String} (hi : fields[i]? = some (s, y)) :
    ∃ el, fieldPart σ ty tag s = some (i, el) ∧ E.st.tyOf y = some el := by
  unfold Env.builds at h
  rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 h.2 ((s, y), i) (List.mk_mem_zipIdx_iff_getElem?.2 hi)
  dsimp only at h1
  split at h1
  · next k el hf =>
    rw [Bool.and_eq_true] at h1
    have hk : k = i := by simpa using h1.1
    subst hk
    cases ht : E.st.tyOf y with
    | none => rw [ht] at h1; cases h1.2
    | some t =>
      rw [ht] at h1
      exact ⟨el, hf, by rw [laws.same_ty _ _ h1.2]⟩
  · cases h1

theorem builds_nodup {ty : σ.Ty} {tag : Nat} {fields : List (SStep × String)}
    (h : E.builds ty tag fields = true) : (fields.map (·.1)).Nodup := by
  unfold Env.builds at h
  rw [Bool.and_eq_true] at h
  exact nodup_of h.1

/-- Below a field's step a construction holds what the field is given. -/
theorem Base.construct_at (B : Base E v entry now hist) {x : String} {tag : Nat} {fields : List (SStep × String)}
    {ty : σ.Ty} (hn : (⟨x, .val (.construct tag fields), ty⟩ : SNode σ) ∈ E.st.nodes)
    (hb : E.builds ty tag fields = true) {i : Nat} {s : SStep} {y : String} (hi : fields[i]? = some (s, y))
    {a : PathVal} (hs : labelStep E.labels s = some a) (r : List PathVal) :
    E.mem v (evalAll σ v E.st) x (a :: r) = E.mem v (evalAll σ v E.st) y r := by
  obtain ⟨l, n, hl, hln, rfl⟩ := labelStep_ok hs
  cases hw : contentValue (evalAll σ v E.st) x with
  | none =>
    have h1 := congrFun (B.mem_fallback hn hw) (.sel n :: r)
    refine h1.trans ?_
    have h2 : fallback E v (evalAll σ v E.st) (E.mem v (evalAll σ v E.st)) ⟨x, .val (.construct tag fields), ty⟩
        (.sel n :: r) = if (labelAt E.labels .tag).any fun k => decide ((PathVal.sel n :: r) = [.sel k]) then
          (tag : Int) else fieldsMem E.labels (E.mem v (evalAll σ v E.st)) fields (.sel n :: r) := rfl
    rw [h2, ite_eq_right]
    · exact fieldsMem_at hs (builds_nodup hb) (List.mem_of_getElem? hi)
    · intro h3
      cases ht : labelAt E.labels .tag with
      | none => rw [ht] at h3; cases h3
      | some k =>
        rw [ht] at h3
        have h4 : (PathVal.sel n :: r) = [.sel k] := of_decide_eq_true h3
        cases h4
        rw [labelAt_spec ht] at hln
        cases hln
        cases s <;> cases hl
  | some w =>
    rw [B.mem_content hn hw]
    have hcont := Growing.val_content B.wf hn rfl (Growing.contentValue_some hw)
    obtain ⟨ws, hws, he⟩ := rel_map_some (show (((fields.map (·.2)).mapM (contentValue (evalAll σ v E.st))).map
      fun ws => Held.owned (.agg false tag (Parts.ofList (ws.map some)))) = some (.owned w) from hcont)
    cases he
    obtain ⟨u, hu, hy⟩ := mapM_at hws (i := i) (x := y) (by rw [List.getElem?_map, hi]; rfl)
    obtain ⟨el, hp, hty⟩ := builds_at B.laws hb hi
    have hat : (Owned.agg false tag (Parts.ofList (ws.map some))).at? [i] = some u := by
      have h1 : (Parts.ofList (ws.map some)).get? i = some (some u) := by
        rw [get?_ofList, List.getElem?_map, hu]
        rfl
      simp only [Owned.at?, h1]
    have hstep : ∃ o : ObservationStep, partStep E.labels (.sel n) = some o ∧
        o.part σ (.agg false tag (Parts.ofList (ws.map some))) ty = some ([i], el) := by
      cases s with
      | index z => cases hl
      | field f =>
        cases hl
        refine ⟨.field f, by simp only [partStep, hln], ?_⟩
        simp only [fieldPart] at hp
        split at hp
        · simp only [ObservationStep.part, hp, Option.map_some]
        · cases hp
      | payload vn f =>
        cases hl
        refine ⟨.payload vn f, by simp only [partStep, hln], ?_⟩
        simp only [fieldPart] at hp
        split at hp
        · next hv =>
          have hv' := beq_iff_eq.1 hv
          obtain ⟨vs, h1, h2⟩ := rel_bind_some hv'
          simp only [ObservationStep.part, h1, hp, Owned.tag?, h2, Option.isSome_some, beq_self_eq_true,
            Bool.and_self, ↓reduceIte]
        · cases hp
    obtain ⟨o, h1, h2⟩ := hstep
    rw [leaf_step h1 h2 hat]
    exact (B.mem_named hy hty r).symm

theorem write_holds {J : Interp} {self old : Nat} {js : List Der.Join} {place : List Der.Step} {w : Der.WVal}
    (h1 : ∀ q, Der.isPrefix (place.map (Der.Step.val J.val)) q = false →
      Der.isPrefix q (place.map (Der.Step.val J.val)) = false → J.mem self q = J.mem old q)
    (h2 : ∀ ver path rest, w = .read ver path →
      J.mem self (place.map (Der.Step.val J.val) ++ rest) = J.mem ver (path.map (Der.Step.val J.val) ++ rest))
    (h3 : ∀ a, w ≠ .atom a) : Der.VerDef.holds J self js (.write old place w) := by
  intro q
  exact ⟨h1 q, fun a ha => absurd ha (h3 a), fun ver path rest hw hq => by rw [hq]; exact h2 ver path rest hw⟩

theorem partKey_mem {J : Interp} {f : RelFrame σ.toRelSetting} (hJ : Below E f v (evalAll σ v E.st) J) {x : String}
    {k n : Nat} (h : E.ver (partKey x k) = .ok n) :
    J.mem n = partMem E (E.mem v (evalAll σ v E.st)) x k := by
  rw [ver_mem hJ h]
  unfold partKey
  split
  · next hk =>
    have hk' : k = 0 := by simpa using hk
    subst hk'
    funext q
    show E.mem v (evalAll σ v E.st) x q = _
    unfold partMem
    split
    · simp only [List.take_zero, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    · rfl
  · rfl

/-- The definitions of a construction, field by field. -/
theorem Base.fields_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {x : String} {tag : Nat} {fields : List (SStep × String)}
    {ty : σ.Ty} (hn : (⟨x, .val (.construct tag fields), ty⟩ : SNode σ) ∈ E.st.nodes)
    (hb : E.builds ty tag fields = true) (js : List Der.Join) :
    ∀ (rest : List (SStep × String)) (k : Nat) (ds : List (Nat × Der.VerDef)), fields.drop k = rest →
      fieldsTr E x k rest = .ok ds → ∀ d ∈ ds, Der.VerDef.holds J d.1 js d.2
  | [], k, ds, _, h => by
    unfold fieldsTr at h
    cases h
    intro d hd
    cases hd
  | (s, y) :: rest, k, ds, hd, h => by
    unfold fieldsTr at h
    obtain ⟨self, hself, h⟩ := bind_ok h
    obtain ⟨old, hold, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    obtain ⟨p, hp, h⟩ := bind_ok h
    obtain ⟨ds', hds, h⟩ := bind_ok h
    cases pure_ok h
    have hk : fields[k]? = some (s, y) := by
      have h1 := congrArg (·[0]?) hd
      simpa using h1
    have hrest : fields.drop (k + 1) = rest := by
      rw [← List.drop_drop, hd]
      rfl
    have hc := B.pathTr_val hJ hp
    -- the one step of the path is the field's label
    have hstep : ∃ a, labelStep E.labels s = some a ∧ p.map (Der.Step.val J.val) = [a] := by
      obtain ⟨el, hpart, _⟩ := builds_at B.laws hb hk
      cases s with
      | index z => cases hpart
      | field fl =>
        simp only [concrete, Label.ofStep, Option.bind_some] at hc
        cases hl : labelAt E.labels (.field fl) with
        | none => rw [hl] at hc; cases hc
        | some m =>
          rw [hl] at hc
          exact ⟨.sel m, by simp only [labelStep, Label.ofStep, Option.bind_some, hl, Option.map_some],
            (Option.some.inj hc).symm⟩
      | payload vn fl =>
        simp only [concrete, Label.ofStep, Option.bind_some] at hc
        cases hl : labelAt E.labels (.payload vn fl) with
        | none => rw [hl] at hc; cases hc
        | some m =>
          rw [hl] at hc
          exact ⟨.sel m, by simp only [labelStep, Label.ofStep, Option.bind_some, hl, Option.map_some],
            (Option.some.inj hc).symm⟩
    obtain ⟨a, ha, hpa⟩ := hstep
    have hnode : E.st.node? x = some ⟨x, .val (.construct tag fields), ty⟩ := node?_of_mem B.names hn
    have hlt : k < fields.length := (List.getElem?_eq_some_iff.1 hk).1
    have htake : fields.take (k + 1) = fields.take k ++ [(s, y)] := by
      rw [List.take_add_one, hk]
      rfl
    intro d hdm
    rcases List.mem_cons.1 hdm with rfl | hdm
    · refine write_holds (fun q h1 h2 => ?_) (fun ver path r he => ?_) fun b he => by cases he
      · rw [hpa] at h1 h2
        rw [partKey_mem hJ hself, partKey_mem hJ hold]
        cases q with
        | nil => cases h2
        | cons b q =>
          have hne : a ≠ b := by
            intro he
            subst he
            simp only [Der.isPrefix, beq_self_eq_true, Bool.true_and] at h1
            cases h1
          have hne' : decide (labelStep E.labels s = some b) = false := by
            rw [ha]
            simpa using hne
          simp only [partMem, hnode, htake, List.any_append, List.any_cons, hne', List.any_nil, Bool.or_false]
      · cases he
        rw [partKey_mem hJ hself, hpa]
        have h1 : ((fields.take k).any fun f => decide (labelStep E.labels f.1 = some a)) = false := by
          rw [List.any_eq_false]
          intro e he h2
          have h3 : e.1 = s := labelStep_inj (of_decide_eq_true h2) ha
          have hnd := builds_nodup hb
          have h4 : (fields.take k ++ (s, y) :: rest).map (·.1) = fields.map (·.1) := by
            rw [← hd, List.take_append_drop]
          rw [← h4, List.map_append, List.nodup_append] at hnd
          exact hnd.2.2 e.1 (List.mem_map_of_mem he) s (by simp) h3
        show partMem E (E.mem v (evalAll σ v E.st)) x k (a :: r) = J.mem w ([] ++ r)
        simp only [partMem, hnode, h1, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [ver_mem hJ hw]
        exact B.construct_at hn hb hk ha r
    · exact B.fields_hold hJ hn hb js rest (k + 1) ds' hrest hds d hdm

theorem concrete_ne {L : Labels} {idx : String → Int} : ∀ {path : SPath} {p : List PathVal},
    concrete L idx path = some p → path ≠ [] → p ≠ []
  | [], _, _, h => absurd rfl h
  | .index x :: rest, p, h, _ => by
    simp only [concrete] at h
    obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.cons_ne_nil _ _
  | .field f :: rest, p, h, _ => by
    simp only [concrete] at h
    split at h
    · cases h
      exact List.cons_ne_nil _ _
    · cases h
  | .payload u f :: rest, p, h, _ => by
    simp only [concrete] at h
    split at h
    · cases h
      exact List.cons_ne_nil _ _
    · cases h

theorem named_ty (laws : StateLaws σ) {x : String} {ty : σ.Ty} (h : (E.st.tyOf x).any (σ.sameTy ty) = true) :
    E.st.tyOf x = some ty := by
  cases hx : E.st.tyOf x with
  | none => rw [hx] at h; cases h
  | some t =>
    rw [hx] at h
    rw [laws.same_ty _ _ h]

/-- What a write below a version's root changes, where the version it makes
has a value. -/
theorem Base.written (B : Base E v entry now hist) {name old : String} {place : SPath} {w : WriteKind} {ty : σ.Ty}
    (hn : (⟨name, .ver (.write old place w), ty⟩ : SNode σ) ∈ E.st.nodes) {w1 : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w1) (hne : place ≠ []) :
    ∃ (o1 : Owned) (ty' el : σ.Ty) (t : Path) (y : Option Owned),
      contentValue (evalAll σ v E.st) old = some o1 ∧ E.st.tyOf old = some ty' ∧
      walkPath σ (contentIndex (evalAll σ v E.st)) o1 ty' place = some (t, el) ∧ o1.setAt t y = some w1 ∧
      ∀ x, w = .value x → ∃ yv, y = some yv ∧ contentValue (evalAll σ v E.st) x = some yv := by
  have h := (Growing.node_content B.wf v hn).symm.trans (Growing.contentValue_some hw)
  have h' : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.write old place w), ty⟩ =
      some (.owned w1) := h
  have hem : place.isEmpty = false := by
    cases place with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp only [nodeContent, hem, Bool.false_eq_true, ↓reduceIte] at h'
  split at h'
  · next o ty' h1 h2 =>
    split at h'
    · next t el y h3 h4 =>
      obtain ⟨w2, h5, h6⟩ := rel_map_some h'
      cases h6
      refine ⟨o, ty', el, t, some y, h1, h2, h3, (writeAt_some h5).2, fun x hx => ?_⟩
      subst hx
      exact ⟨y, rfl, Growing.contentValue_of h4⟩
    · next t el h3 h4 =>
      cases w with
      | value x => cases h'
      | effect =>
        obtain ⟨w2, h5, h6⟩ := rel_map_some h'
        cases h6
        exact ⟨o, ty', el, t, none, h1, h2, h3, (writeAt_some h5).2, fun x hx => by cases hx⟩
      | consumed =>
        obtain ⟨w2, h5, h6⟩ := rel_map_some h'
        cases h6
        exact ⟨o, ty', el, t, none, h1, h2, h3, (writeAt_some h5).2, fun x hx => by cases hx⟩
    · cases h'
  · cases h'

theorem writtenTr_ok (laws : StateLaws σ) {ty : σ.Ty} {place : SPath} {w : WriteKind} {w' : Der.WVal}
    (h : writtenTr E ty place w = .ok w') : w' = .own ∨ ∃ y n t, w = .value y ∧ w' = .read n [] ∧
      E.ver (.node y) = .ok n ∧ pathTy σ ty place = some t ∧ E.st.tyOf y = some t := by
  cases w with
  | value y =>
    simp only [writtenTr] at h
    split at h
    · next hy =>
      obtain ⟨n, hn, h⟩ := bind_ok h
      have h1 := pure_ok h
      cases ht : pathTy σ ty place with
      | none => rw [ht] at hy; cases hy
      | some t =>
        rw [ht] at hy
        exact Or.inr ⟨y, n, t, rfl, h1.symm, hn, rfl, named_ty laws hy⟩
    · cases h
      exact Or.inl rfl
  | effect => cases h; exact Or.inl rfl
  | consumed => cases h; exact Or.inl rfl

/-- The definition of a version a write makes. -/
theorem Base.write_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name old : String} {place : SPath} {w : WriteKind} {ty : σ.Ty}
    (hn : (⟨name, .ver (.write old place w), ty⟩ : SNode σ) ∈ E.st.nodes)
    (ho : (E.st.tyOf old).any (σ.sameTy ty) = true) {self o : Nat} {p : List Der.Step} {w' : Der.WVal}
    (hself : E.ver (.node name) = .ok self) (hp : pathTr E place = .ok p) (hold : E.ver (.node old) = .ok o)
    (hw : writtenTr E ty place w = .ok w') (js : List Der.Join) :
    Der.VerDef.holds J self js (.write o p w') := by
  have hc := B.pathTr_val hJ hp
  have hty := named_ty B.laws ho
  refine write_holds (fun q h1 h2 => ?_) (fun ver path rest he => ?_) (fun a he => ?_)
  · rw [ver_mem hJ hself, ver_mem hJ hold]
    show E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) old q
    cases hv : contentValue (evalAll σ v E.st) name with
    | none =>
      refine (congrFun (B.mem_fallback hn hv) q).trans ?_
      simp only [fallback, Env.copyOf, Option.filter_none, stepsOf_concrete hc, h1, Bool.false_eq_true, ↓reduceIte]
    | some w1 =>
      have hne : place ≠ [] := by
        intro he
        subst he
        have h3 : ([] : List PathVal) = p.map (Der.Step.val J.val) := Option.some.inj hc
        rw [← h3] at h1
        exact Bool.noConfusion (show true = false from h1)
      obtain ⟨o1, ty', el, t, y, h3, h4, h5, h6, _⟩ := B.written hn hv hne
      rw [hty] at h4
      cases h4
      refine (B.mem_content hn hv q).trans ?_
      rw [B.mem_named h3 hty]
      exact leaf_put_apart B.laws B.labels _ q o1 w1 y ty el t
        (walk_reach (fun y z hy => B.index hy) place _ o1 ty el t hc h5) h6 h1 h2
  · subst he
    rcases writtenTr_ok B.laws hw with h | ⟨y, n, t, rfl, h, hy, hpt, hyt⟩
    · cases h
    · cases h
      rw [ver_mem hJ hself, ver_mem hJ hy]
      show E.mem v (evalAll σ v E.st) name (p.map (Der.Step.val J.val) ++ rest) = E.mem v (evalAll σ v E.st) y rest
      cases hv : contentValue (evalAll σ v E.st) name with
      | none =>
        refine (congrFun (B.mem_fallback hn hv) _).trans ?_
        simp only [fallback, Env.copyOf, Option.filter_none, stepsOf_concrete hc, prefix_append, ↓reduceIte,
          List.drop_left]
      | some w1 =>
        by_cases hne : place = []
        · subst hne
          have h3 : ([] : List PathVal) = p.map (Der.Step.val J.val) := Option.some.inj hc
          rw [← h3]
          have h4 : contentIn (evalAll σ v E.st) y = some (.owned w1) :=
            (Growing.node_content B.wf v hn).symm.trans (Growing.contentValue_some hv)
          cases (show some ty = some t from hpt)
          exact (B.mem_content hn hv rest).trans (B.mem_named (Growing.contentValue_of h4) hyt rest).symm
        · obtain ⟨o1, ty', el, u, yo, h3, h4, h5, h6, h7⟩ := B.written hn hv hne
          obtain ⟨yv, rfl, h8⟩ := h7 y rfl
          rw [hty] at h4
          cases h4
          have h9 := walk_ty _ _ _ _ _ h5
          rw [hpt] at h9
          cases h9
          refine (B.mem_content hn hv _).trans ?_
          rw [B.mem_named h8 hyt]
          exact leaf_put B.laws _ rest o1 w1 yv ty t u (concrete_ne hc hne)
            (walk_reach (fun y z hy => B.index hy) place _ o1 ty t u hc h5) h6
  · subst he
    rcases writtenTr_ok B.laws hw with h | ⟨_, _, _, _, h, _⟩ <;> cases h

/-! ### Joined and conditional versions -/

theorem fold_ge {α : Type} {f : Nat → α → Nat} (hf : ∀ n a, n ≤ f n a) : ∀ (l : List α) (n : Nat), n ≤ l.foldl f n
  | [], n => Nat.le_refl n
  | a :: l, n => Nat.le_trans (hf n a) (fold_ge hf l (f n a))

theorem fold_mem {α : Type} {f : Nat → α → Nat} (hf : ∀ n a, n ≤ f n a) {k : Nat} {a : α} (ha : ∀ n, k ≤ f n a) :
    ∀ (l : List α) (n : Nat), a ∈ l → k ≤ l.foldl f n
  | b :: l, n, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (ha n) (fold_ge hf l _)
    · exact fold_mem hf ha l _ h

theorem arity_inputs (n : Nat) (is : List Nat) : n ≤ is.foldl (fun k i => max k (i + 1)) n :=
  fold_ge (fun k i => Nat.le_max_left k (i + 1)) is n

theorem arity_joined {name j : String} {ins : List String} {ty : σ.Ty}
    (h : (⟨name, .ver (.joined j ins), ty⟩ : SNode σ) ∈ E.st.nodes) : ins.length ≤ E.arity j := by
  unfold Env.arity
  refine Nat.le_trans ?_ (fold_ge (fun n e => ?_) E.st.joins _)
  · refine fold_mem (fun n m => ?_) (fun n => ?_) E.st.nodes 0 h
    · split
      · split
        · exact Nat.le_max_left _ _
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · dsimp only
      rw [ite_eq_left (beq_self_eq_true j)]
      exact Nat.le_max_right _ _
  · split
    · exact arity_inputs n _
    · exact Nat.le_refl _

theorem arity_recorded {c : Cond} {j : String} {is : List Nat} {i : Nat} (h : (c, j, is) ∈ E.st.joins)
    (hi : i ∈ is) : i < E.arity j := by
  unfold Env.arity
  refine fold_mem (k := i + 1) (fun n e => ?_) (fun n => ?_) E.st.joins _ h
  · split
    · exact arity_inputs n _
    · exact Nat.le_refl _
  · dsimp only
    rw [ite_eq_left (beq_self_eq_true j)]
    exact fold_mem (fun k i => Nat.le_max_left k (i + 1)) (fun k => Nat.le_max_right k (i + 1)) is n hi

/-- A join's selector is an input's number exactly where that input was
taken. -/
theorem joinVal_iff {j : String} {i : Nat} (hi : i < E.arity j) : E.joinVal v j = i ↔ v.took j = some i := by
  unfold Env.joinVal
  cases h : v.took j with
  | none =>
    dsimp only
    constructor
    · intro h1; omega
    · intro h1; cases h1
  | some k =>
    dsimp only
    split
    · next hk => simp
    · next hk =>
      constructor
      · intro h1; omega
      · intro h1
        cases h1
        exact absurd hi hk

theorem joinVal_le (j : String) : E.joinVal v j ≤ E.arity j := by
  unfold Env.joinVal
  split
  · split
    · omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem tr_mapM_at {α β : Type} {g : α → Tr σ β} : ∀ {xs : List α} {ws : List β}, xs.mapM g = .ok ws →
    ws.length = xs.length ∧ ∀ {i : Nat} {w : β}, ws[i]? = some w → ∃ x, xs[i]? = some x ∧ g x = .ok w
  | [], ws, h => by
    rw [List.mapM_nil] at h
    cases pure_ok h
    exact ⟨rfl, fun hw => by simp at hw⟩
  | y :: xs, ws, h => by
    rw [List.mapM_cons] at h
    obtain ⟨w0, hw, h⟩ := bind_ok h
    obtain ⟨ws', hws, h⟩ := bind_ok h
    cases pure_ok h
    obtain ⟨h1, h2⟩ := tr_mapM_at hws
    refine ⟨by simp [h1], fun {i w} hi => ?_⟩
    cases i with
    | zero =>
      have he : w0 = w := by simpa using hi
      subst he
      exact ⟨y, by simp, hw⟩
    | succ i =>
      obtain ⟨x, h3, h4⟩ := h2 (i := i) (by simpa using hi)
      exact ⟨x, by simpa using h3, h4⟩

/-- Two names of one type with one content hold the same integers. -/
theorem Base.same_mem (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) n.name = some w) {y : String}
    (hy : contentIn (evalAll σ v E.st) y = some (.owned w)) (ht : (E.st.tyOf y).any (σ.sameTy n.ty) = true) :
    E.mem v (evalAll σ v E.st) n.name = E.mem v (evalAll σ v E.st) y := by
  funext q
  rw [B.mem_content hn hw, B.mem_named (Growing.contentValue_of hy) (named_ty B.laws ht)]

/-- A joined version holds what the input taken does. -/
theorem Base.joined_mem (B : Base E v entry now hist) {name j : String} {ins : List String} {ty : σ.Ty}
    (hn : (⟨name, .ver (.joined j ins), ty⟩ : SNode σ) ∈ E.st.nodes) {i : Nat} {y : String}
    (htook : v.took j = some i) (hy : ins[i]? = some y) (ht : (E.st.tyOf y).any (σ.sameTy ty) = true)
    (q : List PathVal) : E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) y q := by
  cases hv : contentValue (evalAll σ v E.st) name with
  | none =>
    refine (congrFun (B.mem_fallback hn hv) q).trans ?_
    simp only [fallback, Env.copyOf, Option.filter_none, htook, Option.bind_some, hy]
  | some w =>
    have h1 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.joined j ins), ty⟩ = some (.owned w) :=
      (Growing.node_content B.wf v hn).symm.trans (Growing.contentValue_some hv)
    simp only [nodeContent, htook, hy] at h1
    exact congrFun (B.same_mem hn hv h1 ht) q

theorem Base.joined_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name j : String} {ins : List String} {ty : σ.Ty}
    (hn : (⟨name, .ver (.joined j ins), ty⟩ : SNode σ) ∈ E.st.nodes)
    (ht : (ins.all fun y => (E.st.tyOf y).any (σ.sameTy ty)) = true) {self a : Nat} {ws : List Nat}
    (hself : E.ver (.node name) = .ok self) (ha : E.key (.join j) = .ok a)
    (hws : ins.mapM (fun y => E.ver (.node y)) = .ok ws) {js : List Der.Join} (hjs : ∀ jn ∈ js, jn.id = jn.sel) :
    Der.VerDef.holds J self js (.joined a (ws.map some)) := by
  intro jn hjn hid i v' hsel hv' q
  rw [← hjs jn hjn, hid, B.key_val hJ ha] at hsel
  have hsel' : E.joinVal v j = i := Int.ofNat.inj hsel
  rw [List.getElem?_map] at hv'
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.1 hv'
  cases he
  obtain ⟨y, hy, hver⟩ := (tr_mapM_at hws).2 hu
  have hlt : i < E.arity j := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hy).1 (arity_joined hn)
  rw [ver_mem hJ hself, ver_mem hJ hver]
  exact B.joined_mem hn ((joinVal_iff hlt).1 hsel') hy (List.all_eq_true.1 ht y (List.mem_of_getElem? hy)) q

/-- A conditional version holds what the version of the case taken does. -/
theorem Base.cond_mem (B : Base E v entry now hist) {name chosen other : String} {c : Cond}
    {choice : Option TargetChoice} {ty : σ.Ty} (hn : (⟨name, .ver (.cond c choice chosen other), ty⟩ : SNode σ) ∈ E.st.nodes)
    (ht : ([chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy ty)) = true) (q : List PathVal) :
    E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st)
      (if v.holds c && choiceHolds (evalAll σ v E.st) choice then chosen else other) q := by
  cases hv : contentValue (evalAll σ v E.st) name with
  | none =>
    refine (congrFun (B.mem_fallback hn hv) q).trans ?_
    simp only [fallback, Env.copyOf, Option.filter_none]
    split <;> rfl
  | some w =>
    have h1 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.cond c choice chosen other), ty⟩ =
        some (.owned w) := (Growing.node_content B.wf v hn).symm.trans (Growing.contentValue_some hv)
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ht
    simp only [nodeContent] at h1
    split at h1
    · next hc =>
      rw [ite_eq_left hc]
      exact congrFun (B.same_mem hn hv h1 ht.1) q
    · next hc =>
      rw [ite_eq_right hc]
      exact congrFun (B.same_mem hn hv h1 ht.2) q

/-! ### A read through a reference -/

/-- A node made over others has an owned value only where one of them has. -/
theorem Base.over_step (B : Base E v entry now hist) {name : String} {l : List String}
    (hl : ∀ y ∈ l, ∀ w, contentValue (evalAll σ v E.st) y = some w → ∃ w', contentValue (evalAll σ v E.st) name = some w')
    {n : SNode σ} (hn : n ∈ E.st.nodes) (h : madeOver l n = true) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) n.name = some w) : ∃ w', contentValue (evalAll σ v E.st) name = some w' := by
  have use : ∀ {y : String}, l.contains y = true → contentIn (evalAll σ v E.st) y = some (.owned w) →
      ∃ w', contentValue (evalAll σ v E.st) name = some w' := fun hy hu =>
    hl _ (List.contains_iff_mem.1 hy) w (Growing.contentValue_of hu)
  obtain ⟨x, kind, ty⟩ := n
  have h0 := Growing.contentValue_some hw
  unfold madeOver at h
  dsimp only at h
  split at h
  · next y =>
    have h1 := Growing.val_content B.wf hn (sv := .read y []) rfl h0
    exact use h h1
  · next y =>
    have h1 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨x, .ver (.value y), ty⟩ = some (.owned w) :=
      (Growing.node_content B.wf v hn).symm.trans h0
    exact use h h1
  · next y s rest k =>
    have h1 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨x, .ver (.write y (s :: rest) k), ty⟩ = some (.owned w) :=
      (Growing.node_content B.wf v hn).symm.trans h0
    cases ho : contentValue (evalAll σ v E.st) y with
    | some u => exact hl y (List.contains_iff_mem.1 h) u ho
    | none => simp [nodeContent, ho] at h1
  · next j ins =>
    have h1 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨x, .ver (.joined j ins), ty⟩ = some (.owned w) :=
      (Growing.node_content B.wf v hn).symm.trans h0
    simp only [nodeContent] at h1
    cases ht : v.took j with
    | none => rw [ht] at h1; cases h1
    | some i =>
      rw [ht] at h1
      dsimp only at h1
      cases hi : ins[i]? with
      | none => rw [hi] at h1; cases h1
      | some y =>
        rw [hi] at h1
        exact use (List.all_eq_true.1 h y (List.mem_of_getElem? hi)) h1
  · next c choice chosen other =>
    have h1 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨x, .ver (.cond c choice chosen other), ty⟩ =
        some (.owned w) := (Growing.node_content B.wf v hn).symm.trans h0
    rw [Bool.and_eq_true] at h
    simp only [nodeContent] at h1
    split at h1
    · exact use h.1 h1
    · exact use h.2 h1
  · cases h

theorem Base.overs_content (B : Base E v entry now hist) {name : String} : ∀ x ∈ E.overs name, ∀ w,
    contentValue (evalAll σ v E.st) x = some w → ∃ w', contentValue (evalAll σ v E.st) name = some w' := by
  have fold : ∀ ns : List (SNode σ), (∀ n ∈ ns, n ∈ E.st.nodes) →
      ∀ x ∈ ns.foldr (fun n l => if n.name = name ∨ madeOver l n = true then n.name :: l else l) [], ∀ w,
        contentValue (evalAll σ v E.st) x = some w → ∃ w', contentValue (evalAll σ v E.st) name = some w' := by
    intro ns
    induction ns with
    | nil => exact fun _ x hx => nomatch hx
    | cons n ns ih =>
      intro hin x hx w hw
      have rest := ih fun m hm => hin m (List.mem_cons_of_mem _ hm)
      rw [List.foldr_cons] at hx
      split at hx
      · next hc =>
        rcases List.mem_cons.1 hx with rfl | hx
        · rcases hc with he | hc
          · exact ⟨w, he ▸ hw⟩
          · exact B.over_step rest (hin n List.mem_cons_self) hc hw
        · exact rest x hx w hw
      · exact rest x hx w hw
  exact fold E.st.nodes fun _ h => h

/-- What a read through a reference that has a value holds is what the
alternative taken gives. -/
theorem Base.read_taken (B : Base E v entry now hist) {name : String} {reads : List RefRead}
    {selection : RefSelection} {ty : σ.Ty} (hn : (⟨name, .val (.refRead reads selection), ty⟩ : SNode σ) ∈ E.st.nodes)
    (h : E.wholeReads ⟨name, .val (.refRead reads selection), ty⟩ reads = true) :
    ∃ r w, reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v E.st)) = [r] ∧
      E.reaches r.version r.path ty = true ∧ contentValue (evalAll σ v E.st) name = some w ∧
      readContent σ (evalAll σ v E.st) E.st.tyOf r.version r.path = some (.owned w) := by
  unfold Env.wholeReads at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨hc, hall⟩ := h
  have hval : ∃ w, contentValue (evalAll σ v E.st) name = some w := by
    rcases hc with hc | ⟨hc, hd⟩
    · obtain ⟨x, hx, hc⟩ := List.any_eq_true.1 hc
      rw [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with ⟨hc, hval⟩ | hc
      · obtain ⟨n, hm, rfl, hk⟩ := isVal_mem hval
        obtain ⟨w, hw, _⟩ := B.typed n.name (List.contains_iff_mem.1 hc) n (node?_of_mem B.names hm) hk
        exact B.overs_content _ hx w hw
      · obtain ⟨w, hw⟩ := B.made x (List.contains_iff_mem.1 hc)
        exact B.overs_content _ hx w hw
    · obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1
        (B.valued_content (c := []) rfl hn (sv := .refRead reads selection) rfl hc)
      have hh1 : frameHeld σ (evalAll σ v E.st) ⟨name, .val (.refRead reads selection), ty⟩ = some h0 := by
        unfold frameHeld
        rw [hh0]
      obtain ⟨w, rfl⟩ := owned_of_default hd (B.held_inRange hn (sv := .refRead reads selection) rfl hh1)
      exact ⟨w, Growing.contentValue_of hh0⟩
  obtain ⟨w, hw⟩ := hval
  have h1 := Growing.val_content B.wf hn (sv := .refRead reads selection) rfl (Growing.contentValue_some hw)
  simp only [nodeContent] at h1
  split at h1
  · next r hf =>
    have hr : r ∈ reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v E.st)) := by
      rw [hf]
      exact List.mem_singleton.2 rfl
    have hs := List.all_eq_true.1 hall r (List.mem_filter.1 hr).1
    rw [Bool.and_eq_true] at hs
    unfold RefRead.content at h1
    rw [Option.isNone_iff_eq_none.1 hs.1] at h1
    exact ⟨r, w, hf, hs.2, hw, h1⟩
  · cases h1

/-- The one element a filter keeps is the first one. -/
theorem findIdx_of_filter {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α}, l.filter p = [x] → l[l.findIdx p]? = some x
  | [], h => by simp at h
  | y :: l, h => by
    rw [List.findIdx_cons]
    cases hy : p y with
    | true =>
      rw [List.filter_cons_of_pos hy] at h
      exact congrArg some (List.cons.inj h).1
    | false =>
      rw [List.filter_cons_of_neg (by rw [hy]; exact Bool.false_ne_true)] at h
      exact findIdx_of_filter h

/-! ### The versions a call leaves -/

theorem opt_any {α : Type} {x : Option α} {p : α → Bool} (h : x.any p = true) : ∃ y, x = some y ∧ p y = true := by
  cases x with
  | none => cases h
  | some y => exact ⟨y, rfl, h⟩

/-- A condition that holds has each of its inputs taken. -/
theorem took_of_holds {c : Cond} (h : v.holds c = true) {t : Took} (ht : t ∈ c) : v.took t.join = some t.input := by
  have h1 : (v.took t.join == some t.input) = true := List.all_eq_true.1 h t ht
  exact beq_iff_eq.1 h1

/-- What a plain target gives is the place its path takes in its version. -/
theorem plain_given {M : List (String × Option Held)} {tyOf : String → Option σ.Ty} {t : RefTarget} {name : String}
    {cap : Held} (hplain : t.capture = .plain) (hproj : t.projection = none)
    (h : t.given σ v M tyOf name = some cap) :
    ∃ b w ty q el ks, v.place t.root = some b ∧ tyOf t.ver = some ty ∧ contentValue M t.ver = some w ∧
      walkPath σ (contentIndex M) w ty t.path = some (q, el) ∧ cap = .ref ⟨b.root, b.path ++ q⟩ ks := by
  obtain ⟨cond, root, ver, path, capture, projection, choice⟩ := t
  dsimp only at hplain hproj
  subst hplain hproj
  have h2 : (match v.place root, contentValue M ver, tyOf ver with
      | some p, some w, some ty =>
        (walkPath σ (contentIndex M) w ty path).map fun (q, _) =>
          Held.ref ⟨p.root, p.path ++ q⟩ (((v.own name).map Held.selectors).getD [])
      | _, _, _ => none) = some cap := h
  split at h2
  · next b w t' hb hw' ht' =>
    obtain ⟨⟨q, el⟩, hw, he⟩ := rel_map_some h2
    exact ⟨b, w, t', q, el, _, hb, ht', hw', hw, he.symm⟩
  · cases h2

/-- A target that is selected where a condition holds has no input another than
the condition's. -/
theorem selected_mayHold {M : List (String × Option Held)} {c : Cond} (hc : v.holds c = true) {t : RefTarget}
    (h : t.selected v M = true) : t.mayHold c = true := by
  unfold RefTarget.mayHold
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  intro hany
  obtain ⟨a, ha, hany⟩ := List.any_eq_true.1 hany
  obtain ⟨b, hb, hab⟩ := List.any_eq_true.1 hany
  rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hab
  have h6 : (v.holds t.cond && choiceHolds M t.choice) = true := h
  rw [Bool.and_eq_true] at h6
  have h7 := took_of_holds h6.1 ha
  rw [hab.1, took_of_holds hc hb] at h7
  exact hab.2 (Option.some.inj h7).symm

/-- What a plain reference refers to where the condition holds under which it
has one target: the place the target's path takes in its version. -/
theorem Base.target_held (B : Base E v entry now hist) {c : Cond} (hc : v.holds c = true) {t : RefTarget} :
    ∀ (n : Nat) (x : String), E.targetAt c n x = some t → ∀ {cap : Held}, contentIn (evalAll σ v E.st) x = some cap →
    ∃ b w ty q el ks, v.place t.root = some b ∧ E.st.tyOf t.ver = some ty ∧
      contentValue (evalAll σ v E.st) t.ver = some w ∧
      walkPath σ (contentIndex (evalAll σ v E.st)) w ty t.path = some (q, el) ∧
      cap = .ref ⟨b.root, b.path ++ q⟩ ks
  | 0, _, h, _, _ => nomatch h
  | n + 1, x, h, cap, hcap => by
    unfold Env.targetAt at h
    rw [← B.holder_content] at hcap
    split at h
    · next name j ins ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      obtain ⟨tk, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      have hj := List.find?_some h1
      rw [beq_iff_eq] at hj
      have htook := took_of_holds hc (List.mem_of_find?_eq_some h1)
      rw [hj] at htook
      rw [← hname] at hcap
      have h5 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.joined j ins), ty⟩ = some cap :=
        (Growing.node_content B.wf v hn).symm.trans hcap
      simp only [nodeContent, htook, h3] at h5
      exact B.target_held hc n y h4 h5
    · next name ts ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      split at h
      · next t1 hf =>
        split at h
        · next hplain =>
          rw [Option.some.inj h] at hplain hf
          rw [← hname] at hcap
          have h5 := Growing.val_content B.wf hn (sv := .ref ts) rfl hcap
          simp only [nodeContent] at h5
          split at h5
          · next t2 ht2 =>
            have hsel := List.find?_some ht2
            have hin : t2 ∈ ts.filter fun t => !t.cond.any fun a => c.any fun b => a.join == b.join && a.input != b.input := by
              refine List.mem_filter.2 ⟨List.mem_of_find?_eq_some ht2, ?_⟩
              rw [Bool.not_eq_true', ← Bool.not_eq_true]
              intro hany
              obtain ⟨a, ha, hany⟩ := List.any_eq_true.1 hany
              obtain ⟨b, hb, hab⟩ := List.any_eq_true.1 hany
              rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hab
              have h6 : (v.holds t2.cond && choiceHolds (evalAll σ v E.st) t2.choice) = true := hsel
              rw [Bool.and_eq_true] at h6
              have h7 := took_of_holds h6.1 ha
              rw [hab.1, took_of_holds hc hb] at h7
              exact hab.2 (Option.some.inj h7).symm
            rw [hf] at hin
            rw [List.mem_singleton.1 hin] at h5
            rw [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hplain
            exact plain_given hplain.1 hplain.2 h5
          · cases h5
        · cases h
      · cases h
    · cases h

/-- The integers the nodes hold, as subscripts. -/
abbrev Env.subs (E : Env σ) (v : SValuation) : String → Int := fun y => E.mem v (evalAll σ v E.st) y []

theorem rowPlace_path {c : Cond} {src : RangeSource} {ty : σ.Ty} {more : SPath} {t : RefTarget} {P : SPath}
    (h : E.rowPlace c src ty more = some (t, P)) : ∃ S, P = t.path ++ S ∧ S.all isField = true := by
  unfold Env.rowPlace at h
  obtain ⟨t', _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
    refine ⟨_, rfl, ?_⟩
    split
    · exact map_fields _
    · rfl
  · cases h

/-- The place a call's reference refers to, and each part below it that a path
starting with the fields of `more` selects, lies at or below the part the path
found for them leads to in the version the reference was formed in. -/
theorem Base.row_place (B : Base E v entry now hist) {c : Cond} {src : RangeSource} {ty : σ.Ty} {more : SPath}
    {t : RefTarget} {P : SPath} (h : E.rowPlace c src ty more = some (t, P)) (hc : v.holds c = true) {cap : Held}
    (hcap : contentIn (evalAll σ v E.st) src.ref = some cap) :
    src.projection = none ∧ ∃ b w q ks q' el, v.place src.root = some b ∧ cap = .ref ⟨b.root, b.path ++ q⟩ ks ∧
      E.st.tyOf t.ver = some ty ∧ contentValue (evalAll σ v E.st) t.ver = some w ∧
      leadPath σ (E.subs v) (some w) ty P = some (q ++ q', el) ∧
      ∀ x, (∀ r, (E.st.tyOf src.ref).bind σ.referent = some r →
        ∀ t el, fieldsAt σ r (fieldSteps more) = some (t, el) → t <+: x) → q' <+: x := by
  unfold Env.rowPlace at h
  obtain ⟨t', ht', h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next hsrc =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hsrc
    obtain ⟨⟨hproj, hroot⟩, hver⟩ := hsrc
    obtain ⟨b, w, ty', q, el, ks, hb, hty, hw, hwalk, rfl⟩ := B.target_held hc _ _ ht' hcap
    rw [named_ty B.laws hver] at hty
    cases hty
    have hl : leadPath σ (E.subs v) (some w) ty t'.path = some (q, el) :=
      walk_lead (fun _ _ hy => B.index hy) t'.path w ty el q hwalk
    have hpt := walk_ty _ _ _ _ _ hwalk
    rw [hroot] at hb
    cases h
    refine ⟨hproj, b, w, q, ks, ?_⟩
    split
    · next hr =>
      cases hr1 : (E.st.tyOf src.ref).bind σ.referent with
      | none =>
        rw [hr1] at hr
        cases hr
      | some r =>
        rw [hr1] at hr
        have hr2 : ((pathTy σ ty t.path).any (σ.sameTy r) && (fieldsAt σ r (fieldSteps more)).isSome) = true := hr
        rw [Bool.and_eq_true, hpt] at hr2
        have hr3 : r = el := B.laws.same_ty _ _ hr2.1
        subst hr3
        obtain ⟨⟨q', el'⟩, hf⟩ := Option.isSome_iff_exists.1 hr2.2
        refine ⟨q', el', hb, rfl, named_ty B.laws hver, hw, ?_, fun x hx => hx r rfl q' el' hf⟩
        rw [lead_append, hl]
        simp only [Option.bind_some, lead_fields, hf, Option.map_some]
    · refine ⟨[], el, hb, rfl, named_ty B.laws hver, hw, ?_, fun x _ => List.nil_prefix⟩
      rw [List.append_nil, List.append_nil]
      exact hl
  · cases h

theorem Base.ver_content (B : Base E v entry now hist) {name : String} {u : Ver} {ty : σ.Ty}
    (hn : (⟨name, .ver u, ty⟩ : SNode σ) ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w) :
    nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver u, ty⟩ = some (.owned w) :=
  (Growing.node_content B.wf v hn).symm.trans (Growing.contentValue_some hw)

/-- The version a call leaves is the one it is made from, with parts replaced
at and below the part the changed place led to when the reference was formed. -/
theorem Base.row_changed (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {old : String} {t : RefTarget} {P : SPath} (h : E.rowAt c n = some (old, t, P))
    {w : Owned} (hw : contentValue (evalAll σ v E.st) n.name = some w) :
    contentValue (evalAll σ v E.st) old = some w ∨ ∃ o w0 q el, contentValue (evalAll σ v E.st) old = some o ∧
      E.st.tyOf t.ver = some n.ty ∧ contentValue (evalAll σ v E.st) t.ver = some w0 ∧
      leadPath σ (E.subs v) (some w0) n.ty P = some (q, el) ∧ Changed (fun p => ∃ r, p = q ++ r) o w := by
  unfold Env.rowAt at h
  obtain ⟨name, kind, ty⟩ := n
  dsimp only at h hw ⊢
  split at h
  · next old' before src row =>
    obtain ⟨⟨t', P'⟩, hrow, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    have h3 : src.applyRegion σ row (row.positions.map fun x => (x, contentIndex (evalAll σ v E.st) x))
        (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st)))
        (contentIn (evalAll σ v E.st) src.ref) (E.st.tyOf src.ref) (contentValue (evalAll σ v E.st) before)
        (contentValue (evalAll σ v E.st) old) (v.own name) = some (.owned w) := (region_taken (B.ver_content hn hw)).2
    obtain ⟨cap, rty, u, sel, ps, hcap, hrty, hu, hsel, hps⟩ := CallWrites.applyRegion_some h3
    rw [CallWrites.applyRegion_eq _ _ hcap hrty hu hsel hps] at h3
    obtain ⟨hproj, b, w0, q, ks, q', el, hb, rfl, hty, hw0, hl, hbelow⟩ := B.row_place hrow hc hcap
    cases hown : ownedOf (v.own name) with
    | none =>
      rw [hown, Option.elim_none] at h3
      rw [h3] at hown
      cases hown
    | some post =>
      rw [hown, Option.elim_some] at h3
      obtain ⟨out, hout, he⟩ := rel_map_some h3
      cases he
      obtain ⟨o, ho, hout⟩ := rel_bind_some hout
      refine .inr ⟨o, w0, q ++ q', el, ho, hty, hw0, hl, fold_changed ps o _ (fun x hx => ?_) hout⟩
      unfold RowRegion.places at hps
      dsimp only at hps
      obtain ⟨_, _, hps⟩ := rel_bind_some hps
      obtain ⟨part, hpart, hx'⟩ := mapM_mem hps _ hx
      obtain ⟨hpart, hsup⟩ := List.mem_filter.1 hpart
      have hxe : x = ⟨b.root, b.path ++ (q ++ part.path)⟩ := by
        rw [← List.append_assoc]
        exact (Option.some.inj hx').symm
      obtain ⟨r, hr⟩ := hbelow part.path fun r' hr' t el ht => by
        rw [hrty] at hr'
        cases hr'
        have key : ∀ ev idx, part ∈ observePath σ idx (row.region ev) [] rty (some sel) false → t <+: part.path := by
          intro ev idx hp
          obtain ⟨m, hm⟩ := region_fields ev row
          rw [hm] at hp
          exact observe_fields idx m _ [] rty el t _ ht part hp (by simpa using hsup)
        exact key _ _ hpart
      refine ⟨q ++ part.path, ?_, r, by rw [← hr, List.append_assoc]⟩
      rw [hxe]
      rw [hb]
      exact versionPath_plain hproj b _ _
  · next old' call i t1 =>
    obtain ⟨⟨t', P'⟩, hrow, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    have h3 : (match (contentValue (evalAll σ v E.st) old).bind (call.puts σ v (evalAll σ v E.st) E.st.tyOf i t1) with
        | some w => some (Held.owned w)
        | none => contentIn (evalAll σ v E.st) old) = some (.owned w) := stored_taken (B.ver_content hn hw)
    split at h3
    · next w1 hput =>
      cases h3
      obtain ⟨o, ho, hput⟩ := rel_bind_some hput
      unfold TableCall.puts at hput
      split at hput
      · next ws _ pl p1 _ hplace =>
        obtain ⟨u, _, hput⟩ := rel_bind_some hput
        unfold TableTarget.place at hplace
        split at hplace
        · next hsel =>
          split at hplace
          · next pl' ks' hcap =>
            obtain ⟨p2, hp2, he⟩ := rel_map_some hplace
            cases he
            have hsel' : (v.holds t1.target.cond && choiceHolds (evalAll σ v E.st) t1.target.choice) = true := hsel
            rw [Bool.and_eq_true] at hsel'
            obtain ⟨hproj, b, w0, q1, ks, q', el, hb, he, hty, hw0, hl, hbelow⟩ := B.row_place hrow hsel'.1 hcap
            cases he
            rw [hb] at hp2
            rw [← Option.some.inj ((versionPath_plain hproj b _ q1).symm.trans hp2)] at hput
            have hnil := hbelow [] fun r' _ t el ht => by
              cases ht
              exact List.prefix_refl _
            rw [List.prefix_nil.1 hnil, List.append_nil] at hl
            refine .inr ⟨o, w0, q1, el, ho, hty, hw0, hl, ?_⟩
            unfold Owned.putPart at hput
            split at hput
            · cases hput
              exact .refl _
            · split at hput
              · next hemp =>
                exact .whole ⟨[], by rw [List.isEmpty_iff.1 hemp]; rfl⟩ (.refl _)
              · next hemp =>
                exact .set ⟨[], (List.append_nil _).symm⟩ (fun he => hemp (by rw [he]; rfl)) hput (.refl _)
          · cases hplace
        · cases hplace
      · cases hput
    · exact .inl (Growing.contentValue_of h3)
  · cases h

/-! ### The windows a call writes -/

theorem beside_of {ty : σ.Ty} (h : slotsBeside σ ty = true) : SlotsBeside σ ty := by
  intro hel hnil
  unfold slotsBeside at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hel
    cases hel
  · rw [hnil] at h
    cases h

theorem fields_all : ∀ {path : SPath}, path.all isField = true → path = (fieldSteps path).map .field
  | [], _ => rfl
  | .field f :: rest, h => congrArg (SStep.field f :: ·) (fields_all (path := rest) (by simpa [isField] using h))
  | .payload _ _ :: _, h => Bool.noConfusion (show false = true from h)
  | .index _ :: _, h => Bool.noConfusion (show false = true from h)

/-- The place a plain reference has where the condition holds, by the path found
for it. -/
theorem Base.place_held (B : Base E v entry now hist) {c : Cond} {src : RangeSource} {ty : σ.Ty} {P : SPath}
    (h : E.placeOf c src ty = some P) (hc : v.holds c = true) {cap : Held}
    (hcap : contentIn (evalAll σ v E.st) src.ref = some cap) :
    src.projection = none ∧ ∃ b w t ks el, v.place src.root = some b ∧ cap = .ref ⟨b.root, b.path ++ t⟩ ks ∧
      (E.st.tyOf src.ref).bind σ.referent = some el ∧ SlotsBeside σ el ∧
      leadPath σ (E.subs v) (some w) ty P = some (t, el) := by
  unfold Env.placeOf at h
  obtain ⟨t', ht', h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next hsrc =>
    cases h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hsrc
    obtain ⟨⟨⟨hproj, hroot⟩, hver⟩, href⟩ := hsrc
    obtain ⟨r, hr, hr2⟩ := opt_any href
    obtain ⟨b, w, ty', q, el, ks, hb, hty, hw, hwalk, rfl⟩ := B.target_held hc _ _ ht' hcap
    rw [named_ty B.laws hver] at hty
    cases hty
    rw [Bool.and_eq_true, walk_ty _ _ _ _ _ hwalk] at hr2
    have he : r = el := B.laws.same_ty _ _ hr2.1
    rw [he] at hr hr2
    rw [hroot] at hb
    exact ⟨hproj, b, w, q, ks, el, hb, rfl, hr, beside_of hr2.2,
      walk_lead (fun _ _ hy => B.index hy) t'.path w ty el q hwalk⟩
  · cases h

theorem Base.fields_held (B : Base E v entry now hist) {c : Cond} {src : RangeSource} {ty : σ.Ty} {P : List String}
    (h : E.fieldsTo c src ty = some P) (hc : v.holds c = true) {cap : Held}
    (hcap : contentIn (evalAll σ v E.st) src.ref = some cap) :
    src.projection = none ∧ ∃ b t ks el, v.place src.root = some b ∧ cap = .ref ⟨b.root, b.path ++ t⟩ ks ∧
      (E.st.tyOf src.ref).bind σ.referent = some el ∧ SlotsBeside σ el ∧ fieldsAt σ ty P = some (t, el) := by
  unfold Env.fieldsTo at h
  obtain ⟨P', h1, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  · next hall =>
    cases h2
    obtain ⟨hproj, b, w, t, ks, el, hb, he, href, hs, hl⟩ := B.place_held h1 hc hcap
    refine ⟨hproj, b, t, ks, el, hb, he, href, hs, ?_⟩
    rw [fields_all hall, lead_fields] at hl
    exact hl
  · cases h2

theorem lookup_mapped {β : Type} {g : String → Option β} : ∀ {xs : List String} {x : String} {b : β},
    ((xs.map fun y => (y, g y)).lookup x).join = some b → g x = some b
  | [], _, _, h => by simp at h
  | y :: xs, x, b, h => by
    simp only [List.map_cons, List.lookup] at h
    split at h
    · next he =>
      rw [beq_iff_eq.1 he]
      exact h
    · exact lookup_mapped h

/-- The version an entry makes of the parts it writes, which it selects in the
version before the call. -/
theorem Base.region_put (B : Base E v entry now hist) {name old before : String} {src : RangeSource} {row : RowRegion}
    {ty : σ.Ty} (hn : (⟨name, .ver (.region old before src row), ty⟩ : SNode σ) ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w) :
    ∃ cap rty u idx, contentIn (evalAll σ v E.st) src.ref = some cap ∧
      (E.st.tyOf src.ref).bind σ.referent = some rty ∧ contentValue (evalAll σ v E.st) before = some u ∧
      ((row.positions = [] → idx = fun _ => none) ∧
        ∀ x z, idx x = some z → E.subs v x = z) ∧
      ∀ {b : Place} {t : Path} {ks : List Place}, src.projection = none → v.place src.root = some b →
        cap = .ref ⟨b.root, b.path ++ t⟩ ks → ∃ a o, u.at? t = some a ∧
          contentValue (evalAll σ v E.st) old = some o ∧ Observed σ idx rty a row ∧
          Changed (fun p => ∃ x ∈ row.parts σ idx rty (some a) false, x.support = false ∧ p = t ++ x.path) o w := by
  have h3 : src.applyRegion σ row (row.positions.map fun x => (x, contentIndex (evalAll σ v E.st) x))
      (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st)))
      (contentIn (evalAll σ v E.st) src.ref) (E.st.tyOf src.ref) (contentValue (evalAll σ v E.st) before)
      (contentValue (evalAll σ v E.st) old) (v.own name) = some (.owned w) := (region_taken (B.ver_content hn hw)).2
  obtain ⟨cap, rty, u, sel, ps, hcap, hrty, hu, hsel, hps⟩ := CallWrites.applyRegion_some h3
  rw [CallWrites.applyRegion_eq _ _ hcap hrty hu hsel hps] at h3
  refine ⟨cap, rty, u, fun x => ((row.positions.map fun x => (x, contentIndex (evalAll σ v E.st) x)).lookup x).join,
    hcap, hrty, hu, ⟨fun h => by rw [h]; rfl,
      fun _ _ hx => B.index (lookup_mapped (g := contentIndex (evalAll σ v E.st)) hx)⟩, fun {b t ks} hproj hb he => ?_⟩
  subst he
  have hat : u.at? t = some sel := by
    rw [hb] at hsel
    have h5 : (src.versionPath (some b) (src.projection.bind (contentIn (evalAll σ v E.st)))
      ⟨b.root, b.path ++ t⟩).bind u.at? = some sel := hsel
    rw [versionPath_plain hproj] at h5
    exact h5
  cases hown : ownedOf (v.own name) with
  | none =>
    rw [hown, Option.elim_none] at h3
    rw [h3] at hown
    cases hown
  | some post =>
    rw [hown, Option.elim_some] at h3
    obtain ⟨out, hout, he⟩ := rel_map_some h3
    cases he
    obtain ⟨o, ho, hout⟩ := rel_bind_some hout
    unfold RowRegion.places at hps
    dsimp only at hps
    obtain ⟨_, hg, hps⟩ := rel_bind_some hps
    refine ⟨sel, o, hat, ho, ?_, fold_changed ps o _ (fun x hx => ?_) hout⟩
    · have hg := of_guard_some hg
      exact hg
    · obtain ⟨part, hpart, hx'⟩ := mapM_mem hps _ hx
      obtain ⟨hpart, hsup⟩ := List.mem_filter.1 hpart
      have hxe : x = ⟨b.root, b.path ++ (t ++ part.path)⟩ := by
        rw [← List.append_assoc]
        exact (Option.some.inj hx').symm
      refine ⟨t ++ part.path, ?_, part, hpart, by simpa using hsup, rfl⟩
      rw [hxe, hb]
      exact versionPath_plain hproj b _ _

/-- A version an operation table row leaves has a value only where the version
it is made from has one. -/
theorem Base.stored_old (B : Base E v entry now hist) {name old : String} {call : TableCall} {k : Nat} {t : TableTarget}
    {ty : σ.Ty} (hn : (⟨name, .ver (.stored old call k t), ty⟩ : SNode σ) ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w) : ∃ o, contentValue (evalAll σ v E.st) old = some o := by
  have h3 : (match (contentValue (evalAll σ v E.st) old).bind (call.puts σ v (evalAll σ v E.st) E.st.tyOf k t) with
      | some w => some (Held.owned w)
      | none => contentIn (evalAll σ v E.st) old) = some (.owned w) := stored_taken (B.ver_content hn hw)
  split at h3
  · next w1 hput =>
    obtain ⟨o, ho, _⟩ := rel_bind_some hput
    exact ⟨o, ho⟩
  · exact ⟨w, Growing.contentValue_of h3⟩

/-- An operation table row's window holds what the row leaves of the one before
the call, or the call gives none and the version is the older one. -/
theorem Base.stored_put (B : Base E v entry now hist) {name old : String} {call : TableCall} {k : Nat} {t : TableTarget}
    {ty : σ.Ty} (hn : (⟨name, .ver (.stored old call k t), ty⟩ : SNode σ) ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w) {P : List String}
    (hP : E.fieldsTo t.target.cond t.src ty = some P) {rows : List RowRegion}
    (hr : windowWrites σ call k t = some rows) (hpart : ∀ row ∈ rows, writesPart row = true) :
    contentValue (evalAll σ v E.st) old = some w ∨ ∃ o w0 p cty a b, contentValue (evalAll σ v E.st) old = some o ∧
      contentValue (evalAll σ v E.st) t.before = some w0 ∧ fieldsAt σ ty P = some (p, cty) ∧ w0.at? p = some a ∧
      RowKept σ rows cty a b ∧ b.putPart p o = some w := by
  have h3 : (match (contentValue (evalAll σ v E.st) old).bind (call.puts σ v (evalAll σ v E.st) E.st.tyOf k t) with
      | some w => some (Held.owned w)
      | none => contentIn (evalAll σ v E.st) old) = some (.owned w) := stored_taken (B.ver_content hn hw)
  split at h3
  · next w1 hput =>
    cases h3
    obtain ⟨o, ho, hput⟩ := rel_bind_some hput
    unfold TableCall.puts at hput
    split at hput
    · next ws res pl p1 hgives hplace =>
      obtain ⟨b, hb, hput⟩ := rel_bind_some hput
      have hplace0 := hplace
      unfold TableTarget.place at hplace
      split at hplace
      · next hsel =>
        split at hplace
        · next pl' ks' hcap =>
          obtain ⟨p2, hp2, he⟩ := rel_map_some hplace
          cases he
          have hsel' : (v.holds t.target.cond && choiceHolds (evalAll σ v E.st) t.target.choice) = true := hsel
          rw [Bool.and_eq_true] at hsel'
          obtain ⟨hproj, b0, p, ks, el, hb0, he, href, _, hf⟩ := B.fields_held hP hsel'.1 hcap
          cases he
          rw [hb0] at hp2
          have hpe := Option.some.inj ((versionPath_plain hproj b0 _ p).symm.trans hp2)
          subst hpe
          unfold windowWrites at hr
          obtain ⟨⟨x, i⟩, hx, hr⟩ := Option.bind_eq_some_iff.1 hr
          split at hr
          · next hcond =>
            cases hr
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            unfold TableCall.gives at hgives
            obtain ⟨os, hos, hst⟩ := Option.bind_eq_some_iff.1 hgives
            obtain ⟨oi, hoi, hop⟩ := mapM_at hos hcond.2
            have hop : TableTarget.operand σ v (evalAll σ v E.st) E.st.tyOf t = some oi := by
              have h1 : List.findSome? (TableTarget.operand σ v (evalAll σ v E.st) E.st.tyOf) [t] = some oi := hop
              rw [List.findSome?_cons] at h1
              split at h1
              · next h2 => exact h2.trans h1
              · cases h1
            unfold TableTarget.operand at hop
            rw [hplace0, href] at hop
            cases hw0 : contentValue (evalAll σ v E.st) t.before with
            | none =>
              rw [hw0] at hop
              cases hop
            | some w0 =>
              rw [hw0] at hop
              obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 hop
              cases he
              obtain ⟨⟨h1, h2, h4⟩, h5, h6, h7⟩ := B.laws.row_keeps call.callee call.op x os ws res a b k i el
                hcond.1 hst hx hoi hb fun row hrow he => (writesPart_spec (hpart row hrow)).2.2 (by rw [he])
              exact .inr ⟨o, w0, p, el, a, b, ho, rfl, hf, ha, ⟨h1, h2, h4, h5, h6, h7⟩, hput⟩
          · cases hr
        · cases hplace
      · cases hplace
    · cases hput
  · exact .inl (Growing.contentValue_of h3)

/-- A version chosen under no condition is the one it chooses. -/
theorem Base.only_chosen (B : Base E v entry now hist) {name chosen other : String} {ty : σ.Ty}
    (hn : (⟨name, .ver (.cond [] none chosen other), ty⟩ : SNode σ) ∈ E.st.nodes) (hty : E.st.tyOf chosen = some ty) :
    (∀ q, E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) chosen q) ∧
      ∀ w, contentValue (evalAll σ v E.st) name = some w → contentValue (evalAll σ v E.st) chosen = some w := by
  have h : ∀ w, contentValue (evalAll σ v E.st) name = some w → contentValue (evalAll σ v E.st) chosen = some w := by
    intro w hw
    have h3 : contentIn (evalAll σ v E.st) chosen = some (.owned w) := B.ver_content hn hw
    exact Growing.contentValue_of h3
  refine ⟨fun q => ?_, h⟩
  cases hv : contentValue (evalAll σ v E.st) name with
  | none => exact (congrFun (B.mem_fallback hn hv) q).trans rfl
  | some w => exact (B.mem_content hn hv q).trans (B.mem_named (h w hv) hty q).symm

/-- What the versions the entries of a call make hold, from the version before
the call. A version without a value holds the integers of an older one. -/
theorem Base.links_held (B : Base E v entry now hist) {T : σ.Ty} {before : String} {w0 : Owned}
    (hT : E.st.tyOf before = some T) (hw0 : contentValue (evalAll σ v E.st) before = some w0) (hs : SlotsBeside σ T)
    (n : Nat) : ∀ (x : String) (ls : List RowLink), E.rowLinks T before n x = some ls → ∃ w' ls',
      (∀ l ∈ ls', l ∈ ls) ∧ CallKeeps σ E.labels T False w0 ls' w' ∧
      (∀ q, E.mem v (evalAll σ v E.st) x q = leaf σ E.labels q w' T) ∧
      ∀ w, contentValue (evalAll σ v E.st) x = some w → w = w' ∧ ls' = ls := by
  induction n with
  | zero => exact fun _ _ h => by cases h
  | succ n ih =>
    intro x ls h
    unfold Env.rowLinks at h
    split at h
    · next he =>
      cases h
      rw [beq_iff_eq.1 he]
      exact ⟨w0, [], fun _ h => h, .start T False w0, fun q => B.mem_named hw0 hT q, fun w hw =>
        ⟨Option.some.inj (hw.symm.trans hw0), rfl⟩⟩
    · split at h
      · next name old b src row ty' hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        have hname : name = x := hname
        subst hname
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨hb, hst⟩, hwp⟩ := hc
          have hty := B.laws.same_ty _ _ hst
          subst hty hb
          obtain ⟨P, hP, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨ls1, hls, he⟩ := Option.map_eq_some_iff.1 h
          cases he
          obtain ⟨w', ls', hsub, C, hmem, hval⟩ := ih _ _ hls
          cases hv : contentValue (evalAll σ v E.st) name with
          | none =>
            refine ⟨w', ls', fun l hl => List.mem_cons_of_mem _ (hsub l hl), C, fun q => ?_, fun w hw => by cases hw⟩
            refine (congrFun (B.mem_fallback hn hv) q).trans ?_
            simp only [fallback, Env.copyOf, Option.filter_none]
            exact hmem q
          | some w =>
            obtain ⟨cap, rty, u, idx, hcap, href, hu, hidx, hput⟩ := B.region_put hn hv
            obtain ⟨hproj, b0, t, ks, cty, hb0, hce, href2, hbes, hf⟩ := B.fields_held hP rfl hcap
            rw [href] at href2
            cases href2
            rw [hw0] at hu
            cases hu
            obtain ⟨a, o, ha, ho, hobs, hch⟩ := hput hproj hb0 hce
            obtain ⟨hpath, _, hsel⟩ := writesPart_spec hwp
            have hidx := hidx.1 (writesPart_positions hwp)
            subst hidx
            obtain ⟨h5, h6⟩ := hval o ho
            subst h5 h6
            refine ⟨w, _, fun _ h => h, C.region (l := ⟨P, src, row⟩) B.laws hs hwp hf hbes ha hobs (hch.mono ?_),
              fun q => B.mem_content hn hv q, fun w2 hw2 => ⟨(Option.some.inj hw2).symm, rfl⟩⟩
            rintro p ⟨x, hx, hsup, rfl⟩
            obtain ⟨t', cty', b', r, h1, h2, h3, h4⟩ := region_part _ (by rw [hpath]; rfl) hsel hx hsup
            rw [hpath] at h1
            cases h1
            rw [Writes.at_nil] at h2
            cases h2
            exact ⟨r, by rw [h3]; rfl, h4⟩
        · cases h
      · next name chosen other ty' hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        have hname : name = x := hname
        subst hname
        split at h
        · next hc =>
          rw [Bool.and_eq_true] at hc
          have hty := B.laws.same_ty _ _ hc.1
          subst hty
          obtain ⟨h1, h2⟩ := B.only_chosen hn (named_ty B.laws hc.2)
          obtain ⟨w', ls', hsub, C, hmem, hval⟩ := ih _ _ h
          exact ⟨w', ls', hsub, C, fun q => (h1 q).trans (hmem q), fun w hw => hval w (h2 w hw)⟩
        · cases h
      · cases h

theorem linked_spec {call : TableCall} {k : Nat} {t : TableTarget} {P : List String} {ls : List RowLink}
    (h : linked σ call k t P ls = true) : ∃ rows, windowWrites σ call k t = some rows ∧
      (∃ l ∈ ls, l.place = P) ∧ ∀ row ∈ rows, ∃ l ∈ ls, l.place = P ∧ l.row = row := by
  unfold linked at h
  obtain ⟨rows, hr, h⟩ := opt_any h
  rw [Bool.and_eq_true] at h
  have hall : ∀ row ∈ rows, ∃ l ∈ ls, l.place = P ∧ l.row = row := by
    intro row hrow
    obtain ⟨l, hl, h1⟩ := List.any_eq_true.1 (List.all_eq_true.1 h.2 row hrow)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨l, hl, h1.1.1, h1.2⟩
  refine ⟨rows, hr, ?_, hall⟩
  cases rows with
  | nil => exact Bool.noConfusion (show false = true from h.1)
  | cons row _ =>
    obtain ⟨l, hl, h1, _⟩ := hall row List.mem_cons_self
    exact ⟨l, hl, h1⟩

theorem rowLinks_parts {T : σ.Ty} {before : String} (n : Nat) : ∀ (x : String) (ls : List RowLink),
    E.rowLinks T before n x = some ls → ∀ l ∈ ls, writesPart l.row = true := by
  induction n with
  | zero => exact fun _ _ h => by cases h
  | succ n ih =>
    intro x ls h
    unfold Env.rowLinks at h
    split at h
    · cases h
      exact fun _ h => by cases h
    · split at h
      · split at h
        · next hc =>
          obtain ⟨P, _, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨ls1, hls, he⟩ := Option.map_eq_some_iff.1 h
          cases he
          intro l hl
          rcases List.mem_cons.1 hl with rfl | hl
          · exact (Bool.and_eq_true_iff.1 hc).2
          · exact ih _ _ hls l hl
        · cases h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

theorem callLinks_parts {T : σ.Ty} {before : String} (n : Nat) : ∀ (x : String) (ls : List RowLink),
    E.callLinks T before n x = some ls → ∀ l ∈ ls, writesPart l.row = true := by
  induction n with
  | zero => exact fun _ _ h => by cases h
  | succ n ih =>
    intro x ls h
    unfold Env.callLinks at h
    split at h
    · split at h
      · obtain ⟨P, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ls1, hls, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · cases h
          exact ih _ _ hls
        · cases h
      · cases h
    · exact rowLinks_parts _ _ _ h

/-- What a call that makes a window grow is, as `Env.growth` finds it. -/
structure GrowthOf (E : Env σ) (T : σ.Ty) (old : String) (call : TableCall) (k : Nat) (t : TableTarget)
    (g : String × SPath × List ChangedPlace) (x : String) (i : Nat) (rows : List RowRegion) : Prop where
  refs : (σ.rowRefs call.callee)[k]? = some (x, i)
  place : E.placeOf [] t.src T = some g.2.1
  entries : E.entriesOf T t.src t.before E.st.nodes.length old = some rows
  steady : steady σ T g.2.1 = true
  beside : slotsBeside σ T = true
  typed : E.st.tyOf t.before = some T
  some_ : rows ≠ []
  less : σ.changesLess call.callee = true
  located : t.src.locs.isEmpty = false
  always : t.target.cond = [] ∧ t.target.choice = none
  whole : ∃ ws, windowWrites σ call k t = some ws ∧ ∃ row ∈ ws, writesPart row = false
  fields : ∀ c ∈ g.2.2, c.above = none ∧ c.path.all isField = true
  changes : g.2.2 = σ.changesOf call.callee x

theorem growth_spec (laws : StateLaws σ) {name old : String} {call : TableCall} {k : Nat} {t : TableTarget} {ty : σ.Ty}
    {g : String × SPath × List ChangedPlace} (h : E.growth ⟨name, .ver (.stored old call k t), ty⟩ = some g) :
    ∃ x i rows, GrowthOf E ty old call k t g x i rows := by
  unfold Env.growth at h
  dsimp only at h
  obtain ⟨⟨x, i⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨P, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rows, h3, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next hc =>
    cases h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hc
    obtain ⟨ws, h14, h15⟩ := opt_any h12
    obtain ⟨row, h16, h17⟩ := List.any_eq_true.1 h15
    exact ⟨x, i, rows, h1, h2, h3, h4, h5, named_ty laws h6, fun he => by simp [he] at h7, h8, by simpa using h9,
      ⟨List.isEmpty_iff.1 h10, Option.isNone_iff_eq_none.1 h11⟩, ⟨ws, h14, row, h16, by simpa using h17⟩,
      fun c hc => by
        have h18 := List.all_eq_true.1 h13 c hc
        rw [Bool.and_eq_true] at h18
        exact ⟨Option.isNone_iff_eq_none.1 h18.1, h18.2⟩, rfl⟩
  · cases h

/-- A window whose parts the entries of its call write is none the call makes
grow. -/
theorem linked_growth (laws : StateLaws σ) {T : σ.Ty} {before name old : String} {call : TableCall} {k : Nat}
    {t : TableTarget} {n : Nat} {P : List String} {ls : List RowLink} (hls : E.callLinks T before n old = some ls)
    (hl : linked σ call k t P ls = true) : E.growth ⟨name, .ver (.stored old call k t), T⟩ = none := by
  cases hg : E.growth ⟨name, .ver (.stored old call k t), T⟩ with
  | none => rfl
  | some g =>
    obtain ⟨x, i, rows, G⟩ := growth_spec laws hg
    obtain ⟨ws, h1, row, h2, h3⟩ := G.whole
    obtain ⟨ws', h4, _, h5⟩ := linked_spec hl
    rw [h1] at h4
    cases h4
    obtain ⟨l, h6, _, h7⟩ := h5 row h2
    have h8 := callLinks_parts _ _ _ hls l h6
    rw [h7, h3] at h8
    cases h8

/-- The same through the versions an operation table row leaves its windows
in. -/
theorem Base.calls_held (B : Base E v entry now hist) {T : σ.Ty} {before : String} {w0 : Owned}
    (hT : E.st.tyOf before = some T) (hw0 : contentValue (evalAll σ v E.st) before = some w0) (hs : SlotsBeside σ T)
    (n : Nat) : ∀ (x : String) (ls : List RowLink), E.callLinks T before n x = some ls → ∃ w' ls',
      (∀ l ∈ ls', l ∈ ls) ∧ CallKeeps σ E.labels T True w0 ls' w' ∧
      (∀ q, E.mem v (evalAll σ v E.st) x q = leaf σ E.labels q w' T) ∧
      ∀ w, contentValue (evalAll σ v E.st) x = some w → w = w' ∧ ls' = ls := by
  induction n with
  | zero => exact fun _ _ h => by cases h
  | succ n ih =>
    intro x ls h
    unfold Env.callLinks at h
    split at h
    · next name old call k t ty' hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      have hname : name = x := hname
      subst hname
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hb, hst⟩ := hc
        have hty := B.laws.same_ty _ _ hst
        subst hty
        obtain ⟨P, hP, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ls1, hls, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · next hl =>
          cases h
          obtain ⟨w', ls', hsub, C, hmem, hval⟩ := ih _ _ hls
          cases hv : contentValue (evalAll σ v E.st) name with
          | none =>
            refine ⟨w', ls', hsub, C, fun q => ?_, fun w hw => by cases hw⟩
            refine (congrFun (B.mem_fallback hn hv) q).trans ?_
            simp only [fallback, Env.copyOf, Option.filter_none, linked_growth B.laws hls hl]
            exact hmem q
          | some w =>
            obtain ⟨o, ho⟩ := B.stored_old hn hv
            obtain ⟨h5, h6⟩ := hval o ho
            subst h5 h6
            obtain ⟨rows, hr, hex, hrows⟩ := linked_spec hl
            have hpart : ∀ row ∈ rows, writesPart row = true := by
              intro row hrow
              obtain ⟨l, hl, _, rfl⟩ := hrows row hrow
              exact (C.rows l hl).1
            have hself : ∀ q, E.mem v (evalAll σ v E.st) name q = leaf σ E.labels q w _ := B.mem_content hn hv
            rcases B.stored_put hn hv hP hr hpart with h | ⟨o2, u, p, cty, a, b, ho2, hu, hf, ha, hk, hput⟩
            · cases ho.symm.trans h
              exact ⟨_, _, fun _ h => h, C, hself, fun w2 hw2 => ⟨(Option.some.inj hw2).symm, rfl⟩⟩
            · cases ho.symm.trans ho2
              rw [hb, hw0] at hu
              cases hu
              exact ⟨w, _, fun _ h => h, C.stored B.laws hs hf hex hrows ha hk hput, hself,
                fun w2 hw2 => ⟨(Option.some.inj hw2).symm, rfl⟩⟩
        · cases h
      · cases h
    · obtain ⟨w', ls', hsub, C, hmem, hval⟩ := B.links_held hT hw0 hs _ _ _ h
      exact ⟨w', ls', hsub, C.weaken, hmem, hval⟩

/-- Where the version before the call has no value, no version of the call has
one, and each holds its integers. -/
theorem Base.links_none (B : Base E v entry now hist) {T : σ.Ty} {before : String}
    (hw0 : contentValue (evalAll σ v E.st) before = none) (n : Nat) : ∀ (x : String) (ls : List RowLink),
      E.rowLinks T before n x = some ls → contentValue (evalAll σ v E.st) x = none ∧
        ∀ q, E.mem v (evalAll σ v E.st) x q = E.mem v (evalAll σ v E.st) before q := by
  induction n with
  | zero => exact fun _ _ h => by cases h
  | succ n ih =>
    intro x ls h
    unfold Env.rowLinks at h
    split at h
    · next he =>
      rw [beq_iff_eq.1 he]
      exact ⟨hw0, fun _ => rfl⟩
    · split at h
      · next name old b src row ty' hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        have hname : name = x := hname
        subst hname
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hb := hc.1.1
          subst hb
          obtain ⟨P, _, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨ls1, hls, _⟩ := Option.map_eq_some_iff.1 h
          have hv : contentValue (evalAll σ v E.st) name = none := by
            cases hv : contentValue (evalAll σ v E.st) name with
            | none => rfl
            | some w =>
              obtain ⟨_, _, _, _, _, _, hu, _⟩ := B.region_put hn hv
              rw [hw0] at hu
              cases hu
          refine ⟨hv, fun q => (congrFun (B.mem_fallback hn hv) q).trans ?_⟩
          simp only [fallback, Env.copyOf, Option.filter_none]
          exact (ih _ _ hls).2 q
        · cases h
      · next name chosen other ty' hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        have hname : name = x := hname
        subst hname
        split at h
        · next hc =>
          rw [Bool.and_eq_true] at hc
          have hty := B.laws.same_ty _ _ hc.1
          subst hty
          obtain ⟨h1, h2⟩ := B.only_chosen hn (named_ty B.laws hc.2)
          obtain ⟨h3, h4⟩ := ih _ _ h
          refine ⟨?_, fun q => (h1 q).trans (h4 q)⟩
          cases hv : contentValue (evalAll σ v E.st) name with
          | none => rfl
          | some w =>
            rw [h2 w hv] at h3
            cases h3
        · cases h
      · cases h

theorem Base.calls_none (B : Base E v entry now hist) {T : σ.Ty} {before : String}
    (hw0 : contentValue (evalAll σ v E.st) before = none) (n : Nat) : ∀ (x : String) (ls : List RowLink),
      E.callLinks T before n x = some ls → contentValue (evalAll σ v E.st) x = none ∧
        ∀ q, E.mem v (evalAll σ v E.st) x q = E.mem v (evalAll σ v E.st) before q := by
  induction n with
  | zero => exact fun _ _ h => by cases h
  | succ n ih =>
    intro x ls h
    unfold Env.callLinks at h
    split at h
    · next name old call k t ty' hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      have hname : name = x := hname
      subst hname
      split at h
      · next hc =>
        have hty := B.laws.same_ty _ _ (Bool.and_eq_true_iff.1 hc).2
        subst hty
        obtain ⟨P, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ls1, hls, h⟩ := Option.bind_eq_some_iff.1 h
        have hl : linked σ call k t P ls1 = true := by
          split at h
          · assumption
          · cases h
        obtain ⟨h1, h2⟩ := ih _ _ hls
        have hv : contentValue (evalAll σ v E.st) name = none := by
          cases hv : contentValue (evalAll σ v E.st) name with
          | none => rfl
          | some w =>
            obtain ⟨o, ho⟩ := B.stored_old hn hv
            rw [h1] at ho
            cases ho
        refine ⟨hv, fun q => (congrFun (B.mem_fallback hn hv) q).trans ?_⟩
        simp only [fallback, Env.copyOf, Option.filter_none, linked_growth B.laws hls hl]
        exact h2 q
      · cases h
    · exact B.links_none hw0 _ _ _ h

/-- A version an operation table row leaves follows the versions its call's
entries make. -/
theorem callLinks_stored {T : σ.Ty} {before name old : String} {call : TableCall} {k : Nat} {t : TableTarget} {ty : σ.Ty}
    (hnode : E.st.node? name = some ⟨name, .ver (.stored old call k t), ty⟩) {n : Nat} {ls : List RowLink}
    (h : E.callLinks T before n name = some ls) : ∃ m P, E.fieldsTo t.target.cond t.src T = some P ∧
      E.callLinks T before m old = some ls ∧ linked σ call k t P ls = true := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold Env.callLinks at h
    rw [hnode] at h
    dsimp only at h
    split at h
    · obtain ⟨P, hP, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ls1, hls, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · next hl =>
        cases h
        exact ⟨n, P, hP, hls, hl⟩
      · cases h
    · cases h

theorem elementOf_spec {P : List String} {path : SPath} (h : elementOf P path = true) :
    ∃ x rest, path = P.map .field ++ .index x :: rest ∧ rest.all isField = true := by
  unfold elementOf at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨s, rfl⟩ := List.isPrefixOf_iff_prefix.1 h1
  rw [List.drop_left' (by rw [List.length_map])] at h2
  cases s with
  | nil => exact Bool.noConfusion (show false = true from h2)
  | cons st rest =>
    cases st with
    | index x => exact ⟨x, rest, rfl, h2⟩
    | field _ => exact Bool.noConfusion (show false = true from h2)
    | payload _ _ => exact Bool.noConfusion (show false = true from h2)

/-! ### Where a reference's path leads later -/

theorem Base.row_lead (B : Base E v entry now hist) {ty : σ.Ty} {path : SPath} {m : List String} {c : Cond}
    (hc : v.holds c = true) {n : SNode σ} (hn : n ∈ E.st.nodes) (h : E.rowKeepsLead ty path m c n = true)
    {a0 : Option Owned}
    (ih : ∀ y ∈ m, E.st.tyOf y = some ty ∧ ∀ w, contentValue (evalAll σ v E.st) y = some w →
      Aligned σ (E.subs v) path a0 (some w) ty)
    {w : Owned} (hw : contentValue (evalAll σ v E.st) n.name = some w) :
    Aligned σ (E.subs v) path a0 (some w) ty := by
  unfold Env.rowKeepsLead at h
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hty, h⟩ := h
  have hty := B.laws.same_ty _ _ hty
  rcases h with h | h
  · obtain ⟨⟨old, t, P⟩, hk, h⟩ := opt_any h
    rw [Bool.and_eq_true] at h
    have hold : old ∈ m := by simpa using h.1
    rcases B.row_changed hn hc hk hw with h1 | ⟨o, w0, q, el, ho, _, _, hl, hch⟩
    · exact (ih old hold).2 w h1
    · rw [hty] at hl
      refine aligned_changed B.laws (fun p hp => ?_) hch ((ih old hold).2 o ho)
      obtain ⟨r, rfl⟩ := hp
      exact spares_lies path P ty _ h.2 (lead_below r hl)
  · unfold Env.partKeepsLead at h
    obtain ⟨name, kind, T⟩ := n
    dsimp only at h hw hty
    subst hty
    split at h
    · next old before src row =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hold, hpath⟩, h⟩ := h
      have hold : old ∈ m := by simpa using hold
      obtain ⟨P, hP, h⟩ := opt_any h
      have hsel : row.selection ≠ .whole := fun he => by
        rw [he] at h
        cases h
      obtain ⟨cap, rty, u, idx, hcap, href, hu, _, hput⟩ := B.region_put hn hw
      obtain ⟨hproj, b, w1, t, ks, el, hb, hce, href2, _, hl⟩ := B.place_held hP hc hcap
      rw [href] at href2
      cases href2
      obtain ⟨a, o, ha, ho, _, hch⟩ := hput hproj hb hce
      refine aligned_changed B.laws (fun p hp => ?_) hch ((ih old hold).2 o ho)
      obtain ⟨x, hx, hsup, rfl⟩ := hp
      obtain ⟨t1, cty, b1, r, h1, _, h3, h4⟩ := region_part _ hpath hsel hx hsup
      have h5 : leadPath σ (E.subs v) ((some w1).bind fun x => x.at? t) rty row.path = some (t1, cty) := by
        rw [fields_all hpath, lead_fields]
        exact h1
      have hl2 : leadPath σ (E.subs v) (some w1) T (P ++ row.path) = some (t ++ t1, cty) := by
        rw [lead_append, hl]
        show (leadPath σ (E.subs v) ((some w1).bind fun x => x.at? t) rty row.path).map _ = _
        rw [h5]
        rfl
      rw [h3, ← List.append_assoc]
      by_cases hm : ∃ m, row.selection = .measure m
      · obtain ⟨m', hm⟩ := hm
        rw [hm] at h
        have h : (m' == "len" && lenPast path (P ++ row.path)) = true := h
        rw [Bool.and_eq_true, beq_iff_eq] at h
        have h6 := rowPart_word h4 hm
        rw [h.1] at h6
        refine spares_word path _ T _ h.2 (word_lead _ _ _ _ _ r hl2 ⟨fun he => ?_, .inr ⟨b1, h6⟩⟩)
        rw [he] at h6
        exact B.laws.measure_inside _ _ _ h6
      · have hpast : leadsPast path (P ++ row.path ++ [.index ""]) = true := by
          cases hs : row.selection with
          | whole => exact absurd hs hsel
          | measure m' => exact absurd ⟨m', hs⟩ hm
          | _ =>
            rw [hs] at h
            exact h
        obtain ⟨k, el', r', he, rfl⟩ := rowPart_slots h4 hsel fun m' h => hm ⟨m', h⟩
        exact spares_lies path _ T _ hpast (lead_lies _ [.index ""] _ _ _ _ _ hl2
          (.inl ⟨σ.slotsPath cty ++ [k], el', r', ⟨he, k, rfl⟩, rfl, trivial⟩))
    · next old call k t =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hold, hbef⟩, hbes⟩, hel⟩, hls⟩, hmv⟩ := h
      have hold : old ∈ m := by simpa using hold
      have hbef : t.before ∈ m := by simpa using hbef
      obtain ⟨P, hP, hel⟩ := opt_any hel
      obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 hls
      obtain ⟨rows, hr, hmv⟩ := opt_any hmv
      obtain ⟨o, ho⟩ := B.stored_old hn hw
      obtain ⟨n', P', hP', hls, hlink⟩ := callLinks_stored (node?_of_mem B.names hn) hls
      rw [hP] at hP'
      cases hP'
      cases hw0 : contentValue (evalAll σ v E.st) t.before with
      | none =>
        rw [(B.calls_none hw0 _ _ _ hls).1] at ho
        cases ho
      | some w0 =>
        obtain ⟨w', ls', _, C, _, hval⟩ := B.calls_held (ih _ hbef).1 hw0 (beside_of hbes) _ _ _ hls
        obtain ⟨h5, h6⟩ := hval o ho
        subst h5 h6
        obtain ⟨rows', hr', _, hrows⟩ := linked_spec hlink
        rw [hr] at hr'
        cases hr'
        have hpart : ∀ row ∈ rows, writesPart row = true := by
          intro row hrow
          obtain ⟨l, hl, _, rfl⟩ := hrows row hrow
          exact (C.rows l hl).1
        rcases B.stored_put hn hw hP hr hpart with h | ⟨o2, u, p, cty, a, b, _, hu, hf, ha, hk, hput⟩
        · exact (ih old hold).2 w h
        · rw [hw0] at hu
          cases hu
          obtain ⟨x, rest, rfl, hall⟩ := elementOf_spec hel
          have hobs : ∀ row ∈ rows, writesPart row = true ∧ Observed σ (fun _ => none) cty a row := by
            intro row hrow
            obtain ⟨l, hl, he, rfl⟩ := hrows row hrow
            obtain ⟨h1, t2, ty2, a2, h2, _, h3, h4⟩ := C.rows l hl
            rw [he, hf] at h2
            cases h2
            rw [ha] at h3
            cases h3
            exact ⟨h1, h4⟩
          have h0 := (aligned_below P _ _ _ T).1 ((ih _ hbef).2 w0 hw0) p cty hf
          refine (aligned_below P _ _ _ T).2 fun t2 el hf2 => ?_
          rw [hf] at hf2
          cases hf2
          intro a' ha'
          obtain ⟨c', hc', hwin, _⟩ := h0 a' ha'
          cases ha.symm.trans hc'
          refine ⟨b, (putPart_spec hput).1, ⟨hwin.tag.trans hk.tag, hwin.count.trans hk.count, fun z d hd => ?_⟩,
            fun _ el' _ => aligned_fields hall _ _ el'⟩
          refine (hwin.support z d hd).trans (hk.words a' (.slot z) hwin.tag hwin.count d
            (List.mem_append_right _ hd) (support_spared B.laws hobs (fun row hrow m' hm => ?_) a' z hd))
          have h1 := List.all_eq_true.1 hmv row hrow
          unfold movesNone at h1
          rw [hm] at h1
          exact beq_iff_eq.1 h1
    · cases h

theorem apart_holds {c d : Cond} (hd : v.holds d = true) (h : apart c d = true) : v.holds c = false := by
  cases hc : v.holds c with
  | false => rfl
  | true =>
    unfold apart at h
    obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
    obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    have h1 := took_of_holds hc ha
    rw [h.1, took_of_holds hd hb] at h1
    exact absurd (Option.some.inj h1).symm h.2

theorem inputTaken_holds {d : Cond} (hd : v.holds d = true) {j y : String} {ins : List String}
    (h : inputTaken d j ins = some y) : ∃ i, v.took j = some i ∧ ins[i]? = some y := by
  unfold inputTaken at h
  obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have hj := List.find?_some h1
  rw [beq_iff_eq] at hj
  have h3 := took_of_holds hd (List.mem_of_find?_eq_some h1)
  rw [hj] at h3
  exact ⟨t.input, h3, h2⟩

/-- In each version the pass finds, the path is found by what it is found by in
the version the pass starts from. -/
theorem Base.leads_sound (B : Base E v entry now hist) {d : Cond} (hd : v.holds d = true) {ty : σ.Ty}
    {path : SPath} {base : String} {w0 : Owned}
    (hty0 : E.st.tyOf base = some ty) (hw0 : contentValue (evalAll σ v E.st) base = some w0)
    (hpath : ¬ path.all isField = true) : ∀ y ∈ E.leads d ty path base, E.st.tyOf y = some ty ∧
      ∀ w, contentValue (evalAll σ v E.st) y = some w →
        Aligned σ (E.subs v) path (some w0) (some w) ty := by
  unfold Env.leads
  suffices H : ∀ ns : List (SNode σ), (∀ n ∈ ns, n ∈ E.st.nodes) →
      ∀ y ∈ ns.foldr (fun n m => if n.name == base || E.keepsLead d ty path m n then n.name :: m else m) [],
        E.st.tyOf y = some ty ∧ ∀ w, contentValue (evalAll σ v E.st) y = some w →
          Aligned σ (E.subs v) path (some w0) (some w) ty from
    H E.st.nodes fun _ h => h
  intro ns
  induction ns with
  | nil =>
    intro _ y hy
    cases hy
  | cons n ns ih =>
    intro hns y hy
    have ih := ih fun k hk => hns k (List.mem_cons_of_mem _ hk)
    have hn := hns n List.mem_cons_self
    rw [List.foldr_cons] at hy
    generalize ns.foldr (fun n m => if n.name == base || E.keepsLead d ty path m n then n.name :: m else m) [] = m at ih hy
    split at hy
    · next hc =>
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [Bool.or_eq_true] at hc
        rcases hc with hc | hc
        · rw [beq_iff_eq.1 hc]
          refine ⟨hty0, fun w hw => ?_⟩
          rw [hw0] at hw
          cases hw
          exact aligned_refl path _ ty
        · have hrow : ∀ {c : Cond} {k : SNode σ}, k ∈ E.st.nodes → v.holds c = true →
              E.rowKeepsLead ty path m c k = true → ∀ w, contentValue (evalAll σ v E.st) k.name = some w →
                Aligned σ (E.subs v) path (some w0) (some w) ty :=
            fun hk hc h w hw => B.row_lead hc hk h ih hw
          have hself := tyOf_of_mem B.names hn
          have same : σ.sameTy n.ty ty = true → E.st.tyOf n.name = some ty := fun h => by
            rw [hself, B.laws.same_ty _ _ h]
          obtain ⟨name, kind, ty'⟩ := n
          unfold Env.keepsLead at hc
          dsimp only at hc same ⊢
          split at hc
          · next old place wk =>
            rw [Bool.and_eq_true, Bool.and_eq_true] at hc
            obtain ⟨⟨hst, hold⟩, hpast⟩ := hc
            have hold : old ∈ m := by simpa using hold
            refine ⟨same hst, fun w hw => ?_⟩
            have hne : place ≠ [] := fun he => hpath (past_nil (he ▸ hpast))
            obtain ⟨o1, ty1, el, t, y, h3, h4, h5, h6, _⟩ := B.written hn hw hne
            rw [(ih old hold).1] at h4
            cases h4
            have hl := walk_lead (val := E.subs v) (fun _ _ hy => B.index hy) place o1 ty el t h5
            have hlies := lead_below [] hl
            rw [List.append_nil] at hlies
            exact aligned_set B.laws path ty t (some w0) o1 w y ((ih old hold).2 o1 h3)
              (spares_lies path place ty t hpast hlies) (lead_ne hne hl) h6
          · next c choice chosen other =>
            rw [Bool.and_eq_true, Bool.and_eq_true] at hc
            obtain ⟨⟨hst, hother⟩, hchosen⟩ := hc
            have hother : other ∈ m := by simpa using hother
            refine ⟨same hst, fun w hw => ?_⟩
            have h1 := B.ver_content hn hw
            simp only [nodeContent] at h1
            split at h1
            · next hcase =>
              rw [Bool.and_eq_true] at hcase
              rw [Bool.or_eq_true, Bool.or_eq_true] at hchosen
              rcases hchosen with (hap | hch) | hch
              · rw [apart_holds hd hap] at hcase
                cases hcase.1
              · exact (ih chosen (by simpa using hch)).2 w (Growing.contentValue_of h1)
              · obtain ⟨k, hk, hkeeps⟩ := opt_any hch
                obtain ⟨hkn, rfl⟩ := node?_mem hk
                exact hrow hkn hcase.1 hkeeps w (Growing.contentValue_of h1)
            · exact (ih other hother).2 w (Growing.contentValue_of h1)
          · next j ins =>
            rw [Bool.and_eq_true] at hc
            refine ⟨same hc.1, fun w hw => ?_⟩
            have h1 := B.ver_content hn hw
            simp only [nodeContent] at h1
            split at h1
            · next i htook =>
              split at h1
              · next x hx =>
                have hxm : m.contains x = true := by
                  rcases Bool.or_eq_true_iff.1 hc.2 with hin | hin
                  · obtain ⟨y, hy, hym⟩ := opt_any hin
                    obtain ⟨i', h3, h4⟩ := inputTaken_holds hd hy
                    rw [htook] at h3
                    cases h3
                    rw [hx] at h4
                    cases h4
                    exact hym
                  · exact List.all_eq_true.1 hin x (List.mem_of_getElem? hx)
                exact (ih x (by simpa using hxm)).2 w (Growing.contentValue_of h1)
              · cases h1
            · cases h1
          · next entering pats =>
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨⟨hst, hent⟩, hsl⟩, hpats⟩ := hc
            have hent : entering ∈ m := by simpa using hent
            refine ⟨same hst, fun w hw => ?_⟩
            have hcs : ∀ c ∈ pats, changePast path c = true := List.all_eq_true.1 hpats
            have hp : ¬ pats.any (·.whole) = true := by
              intro h1
              obtain ⟨c, hcm, h1⟩ := List.any_eq_true.1 h1
              have h2 := hcs c hcm
              rw [ChangedPlace.eq_of_whole h1] at h2
              unfold changePast at h2
              rw [Bool.or_eq_true] at h2
              rcases h2 with h2 | h2
              · exact hpath (past_nil h2)
              · exact Bool.noConfusion (show false = true from h2)
            by_cases hcase : contentValue (evalAll σ v E.st) entering = none ∨ ∀ x, v.own name ≠ some (.owned x)
            · have h1 := StateProof.Iterations.header_entering B.wf v hn hp hcase
              exact (ih entering hent).2 w (Growing.contentValue_of (h1.symm.trans (Growing.contentValue_some hw)))
            · rw [not_or, Classical.not_forall] at hcase
              obtain ⟨h1, x, h2⟩ := hcase
              obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h1
              have hx : v.own name = some (.owned x) := Classical.not_not.1 h2
              have h3 := StateProof.Iterations.header_over B.wf v hn hp hu (ih entering hent).1 hx
              rw [Growing.contentValue_some hw] at h3
              cases h3
              refine overlay_aligned B.laws ?_ pats u hcs ((ih entering hent).2 u hu)
              intro hel hnil
              rw [Bool.or_eq_true] at hsl
              rcases hsl with hs | hs
              · rw [Option.isNone_iff_eq_none] at hs
                rw [hs] at hel
                cases hel
              · rw [hnil] at hs
                cases hs
          · have hst := (Bool.and_eq_true_iff.1 (show (σ.sameTy ty' ty && _) = true from hc)).1
            exact ⟨same hst, fun w hw => hrow hn hd hc w hw⟩
      · exact ih y hy
    · exact ih y hy

/-! ### What a call keeps -/

/-- The path uses the captured index in the very version in which the
effect selects its slot. A previous write can invalidate that choice. -/
theorem indexed_spec {c : Cond} {n : SNode σ} {k : String × SPath} (h : E.indexedPath c n = some k) :
    ∃ old src x rest sel suffix P el t result,
      n.kind = .ver (.region old old src ⟨.index x :: rest, sel, suffix⟩) ∧
      E.fieldsTo c src n.ty = some P ∧ ((E.st.tyOf src.ref).bind σ.referent).bind σ.element = some el ∧
      fieldsAt σ el (fieldSteps (rowSteps ⟨rest, sel, suffix⟩)) = some (t, result) ∧
      k = (old, P.map .field ++ (.index x :: (fieldSteps (rowSteps ⟨rest, sel, suffix⟩)).map .field)) := by
  unfold Env.indexedPath at h
  split at h
  · next old before src x rest sel suffix hn =>
    obtain ⟨P, hP, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next hcond =>
      obtain ⟨heq, hel⟩ := Bool.and_eq_true_iff.1 hcond
      obtain ⟨el, hty, hf⟩ := opt_any hel
      obtain ⟨⟨t, result⟩, ht⟩ := Option.isSome_iff_exists.1 hf
      rw [← beq_iff_eq.1 heq] at hn
      exact ⟨old, src, x, rest, sel, suffix, P, el, t, result, hn, hP, hty, ht, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem Base.indexed_leaf (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {k : String × SPath} (hk : E.indexedPath c n = some k) {p : List PathVal}
    (hp : concrete E.labels (E.subs v) k.2 = some p) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) n.name = some w) (hs : SlotsBeside σ n.ty) :
    ∃ o, contentValue (evalAll σ v E.st) k.1 = some o ∧
      ∀ q, Der.isPrefix p q = false → Der.isPrefix q p = false →
        leaf σ E.labels q w n.ty = leaf σ E.labels q o n.ty := by
  obtain ⟨name, kind, ty⟩ := n
  obtain ⟨old, src, x, rest, sel, suffix, P, el, t, result, hkind, hP, hel, hf, rfl⟩ := indexed_spec hk
  dsimp only at hkind hP hn hw hs hp ⊢
  subst kind
  obtain ⟨cap, rty, u, idx, hcap, href, hu, hi, hput⟩ := B.region_put hn hw
  obtain ⟨hproj, b, path, ks, cty, hb, hce, href2, _, hfields⟩ := B.fields_held hP hc hcap
  rw [href] at href2 hel
  cases href2
  obtain ⟨a, o, ha, ho, _, hch⟩ := hput hproj hb hce
  rw [hu] at ho
  cases ho
  refine ⟨u, hu, fun q hq _ => hit_leaf B.laws hs hch fun y hy => ?_⟩
  obtain ⟨pt, hpt, hsup, rfl⟩ := hy
  obtain ⟨slot, hlead, r, hr⟩ := indexed_part hi.2 (ty := rty) hel hf hpt hsup
  let S := P.map SStep.field ++ (.index x :: (fieldSteps (rowSteps ⟨rest, sel, suffix⟩)).map .field)
  have hl : leadPath σ (E.subs v) (some u) ty S = some (path ++ slot, result) := by
    unfold S
    rw [lead_append, lead_fields, hfields]
    simp only [Option.bind_some, ha, hlead, Option.map_some]
  rw [← hr, ← List.append_assoc]
  exact ⟨_, _, aligned_hit B.laws S (some u) u w ty result _ r (aligned_refl ..) hl, fun ht =>
    Bool.noConfusion (hq.symm.trans (touches_exact B.labels S p q ty hp ht))⟩

theorem effect_spec {c : Cond} {n : SNode σ} {k : String × SPath} (h : E.effectPath c n = some k) :
    ∃ old before src path suffix P,
      n.kind = .ver (.region old before src ⟨path, .whole, suffix⟩) ∧
      E.fieldsTo c src n.ty = some P ∧ (E.st.tyOf before).any (σ.sameTy n.ty) = true ∧
      k = (old, P.map .field ++ (path ++ suffix)) ∧
      (steady σ n.ty k.2 || (E.leads c n.ty k.2 before).contains old) = true := by
  unfold Env.effectPath at h
  split at h
  · next old before src path suffix hn =>
    obtain ⟨P, hP, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · next ok =>
      cases h
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.1 ok
      exact ⟨_, _, _, _, _, _, hn, hP, (Bool.and_eq_true_iff.1 left).2, rfl, right⟩
    · cases h
  · cases h

theorem Base.effect_leaf (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {k : String × SPath} (hk : E.effectPath c n = some k) {p : List PathVal}
    (hp : concrete E.labels (E.subs v) k.2 = some p) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) n.name = some w) (hs : SlotsBeside σ n.ty) :
    ∃ o, contentValue (evalAll σ v E.st) k.1 = some o ∧
      ∀ q, Der.isPrefix p q = false → Der.isPrefix q p = false →
        leaf σ E.labels q w n.ty = leaf σ E.labels q o n.ty := by
  obtain ⟨name, kind, ty⟩ := n
  obtain ⟨old, before, src, path, suffix, P, hkind, hP, ht, rfl, stable⟩ := effect_spec hk
  dsimp only at hkind hP hn hw hs hp ht stable ⊢
  subst kind
  obtain ⟨cap, rty, u, idx, hcap, href, hu, hi, hput⟩ := B.region_put hn hw
  obtain ⟨hproj, b, loc, ks, cty, hb, hce, href2, _, hfields⟩ := B.fields_held hP hc hcap
  rw [href] at href2
  cases href2
  obtain ⟨a, o, ha, ho, _, hch⟩ := hput hproj hb hce
  refine ⟨o, ho, fun q hq _ => hit_leaf B.laws hs hch fun y hy => ?_⟩
  obtain ⟨pt, hpt, hsup, rfl⟩ := hy
  have observed : pt ∈ observePath σ idx ((path ++ suffix).map (effectStep idx)) [] rty (some a) false := by
    simp only [RowRegion.parts, RowRegion.region, List.append_nil] at hpt
    rw [List.map_append]
    exact hpt
  obtain ⟨t, el, hl, he⟩ := effect_lead hi.2 hsup _ _ _ _ observed
  rw [List.nil_append] at he
  let S := P.map SStep.field ++ (path ++ suffix)
  have lead : leadPath σ (E.subs v) (some u) ty S = some (loc ++ t, el) := by
    unfold S
    rw [lead_append, lead_fields, hfields]
    simp only [Option.bind_some, ha, hl, Option.map_some]
  rw [he, ← List.append_nil (loc ++ t)]
  refine ⟨S.map (exactStep (E.subs v)), none, ?_, fun touches =>
    Bool.noConfusion (hq.symm.trans (touches_exact B.labels S p q ty hp touches))⟩
  rcases Bool.or_eq_true_iff.1 stable with st | inList
  · exact steady_hit B.laws S _ o w ty el _ [] st lead
  refine aligned_hit B.laws S (some u) o w ty el _ [] ?_ lead
  by_cases hall : S.all isField = true
  · exact aligned_fields hall _ _ _
  · exact (B.leads_sound hc (named_ty B.laws ht) hu hall old (by simpa [S] using inList)).2 o ho

/-- Apart from the place found for it, a call's version has the content the
version it is made from had. -/
theorem Base.kept_leaf (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {k : String × SPath} (hk : E.keptPath c n = some k) {p : List PathVal}
    (hp : concrete E.labels (E.subs v) k.2 = some p) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) n.name = some w) :
    ∃ o, contentValue (evalAll σ v E.st) k.1 = some o ∧
      ∀ q, Der.isPrefix p q = false → Der.isPrefix q p = false →
        leaf σ E.labels q w n.ty = leaf σ E.labels q o n.ty := by
  unfold Env.keptPath at hk
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hk
  have hs := beside_of (Bool.and_eq_true_iff.1 h2).2
  split at h1
  · next k' hi =>
    cases h1
    unfold Env.capturedPath at hi
    split at hi
    · next he => cases hi; exact B.effect_leaf hn hc he hp hw hs
    · exact B.indexed_leaf hn hc hi hp hw hs
  obtain ⟨⟨old, t, P⟩, hrow, rfl⟩ := Option.map_eq_some_iff.1 h1
  dsimp only at hp ⊢
  rcases B.row_changed hn hc hrow hw with h3 | ⟨o, w0, q, el, ho, hty, hw0, hl, hch⟩
  · exact ⟨w, h3, fun _ _ _ => rfl⟩
  · refine ⟨o, ho, fun q' hq' _ => ?_⟩
    have hP : ∃ S, P = t.path ++ S ∧ S.all isField = true := by
      unfold Env.rowAt at hrow
      split at hrow
      · obtain ⟨⟨_, _⟩, h4, he⟩ := Option.map_eq_some_iff.1 hrow
        cases he
        exact rowPlace_path h4
      · obtain ⟨⟨_, _⟩, h4, he⟩ := Option.map_eq_some_iff.1 hrow
        cases he
        exact rowPlace_path h4
      · cases hrow
    obtain ⟨S, rfl, hS⟩ := hP
    split at hp
    · next hled =>
      by_cases hst : steady σ n.ty t.path = true
      · exact steady_leaf B.laws B.labels hs hp (steady_append hS _ _ hst) hl hch q' hq'
      -- the path is found in the later version by what it was when the reference was formed
      have hsame : Aligned σ (E.subs v) t.path (some w0) (some o) n.ty := by
        by_cases hall : t.path.all isField = true
        · exact aligned_fields hall _ _ _
        · have hm : old ∈ E.leads c n.ty t.path t.ver := by simpa [hst] using hled
          exact (B.leads_sound hc hty hw0 hall old hm).2 o ho
      exact changed_leaf B.laws B.labels hs hp (aligned_append hS _ _ _ _ hsame) hl hch q' hq'
    · obtain ⟨S', hsplit⟩ := fieldSteps_split t.path
      rw [hsplit, List.append_assoc, lead_append] at hl
      obtain ⟨⟨q1, el1⟩, h4, h5⟩ := Option.bind_eq_some_iff.1 hl
      obtain ⟨⟨q2, el2⟩, _, h6⟩ := Option.map_eq_some_iff.1 h5
      cases h6
      refine changed_leaf B.laws B.labels hs hp (aligned_fields (map_fields _) (some w0) (some o) _) h4
        (hch.mono (Q := fun x => ∃ r, x = q1 ++ r) ?_) q' hq'
      rintro x ⟨r, rfl⟩
      exact ⟨q2 ++ r, List.append_assoc _ _ _⟩

theorem Base.kept_mem (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {k : String × SPath} (hk : E.keptPath c n = some k) {p : List PathVal}
    (hp : concrete E.labels (E.subs v) k.2 = some p) (q : List PathVal) (h1 : Der.isPrefix p q = false)
    (h2 : Der.isPrefix q p = false) :
    E.mem v (evalAll σ v E.st) n.name q = E.mem v (evalAll σ v E.st) k.1 q := by
  cases hv : contentValue (evalAll σ v E.st) n.name with
  | none =>
    refine (congrFun (B.mem_fallback hn hv) q).trans ?_
    obtain ⟨name, kind, ty⟩ := n
    unfold Env.keptPath at hk
    obtain ⟨h1, hgrow⟩ := Option.filter_eq_some_iff.1 hk
    have noGrowth := Option.isNone_iff_eq_none.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hgrow).1).2
    split at h1
    · next k' hi =>
      cases h1
      unfold Env.capturedPath at hi
      split at hi
      · next he =>
        cases hi
        obtain ⟨_, _, _, _, _, _, hkind, _, _, rfl, _⟩ := effect_spec he
        dsimp only at hkind
        subst kind
        simp only [fallback, Env.copyOf, Option.filter_none]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hkind, _, _, _, rfl⟩ := indexed_spec hi
      dsimp only at hkind
      subst kind
      simp only [fallback, Env.copyOf, Option.filter_none]
    obtain ⟨⟨old, t, P⟩, hrow, rfl⟩ := Option.map_eq_some_iff.1 h1
    unfold Env.rowAt at hrow
    dsimp only at hrow ⊢
    split at hrow
    · obtain ⟨⟨_, _⟩, _, he⟩ := Option.map_eq_some_iff.1 hrow
      cases he
      simp only [fallback, Env.copyOf, Option.filter_none]
    · obtain ⟨⟨_, _⟩, _, he⟩ := Option.map_eq_some_iff.1 hrow
      cases he
      simp only [fallback, Env.copyOf, Option.filter_none, noGrowth]
    · cases hrow
  | some w =>
    obtain ⟨u, hu, h3⟩ := B.kept_leaf hn hc hk hp hv
    have hty := named_ty B.laws (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1
      (Option.filter_eq_some_iff.1 (show Option.filter _ _ = some k from hk)).2).1).1).1
    rw [B.mem_content hn hv, B.mem_named hu hty]
    exact h3 q h1 h2

/-- What the problem says of a version a call leaves holds. -/
theorem Base.kept_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {n : SNode σ} (hn : n ∈ E.st.nodes) {k : String × SPath}
    (hk : E.keptPath [] n = some k) {self o : Nat} {p : List Der.Step} (hself : E.ver (.node n.name) = .ok self)
    (hp : pathTr E k.2 = .ok p) (hold : E.ver (.node k.1) = .ok o) (js : List Der.Join) :
    Der.VerDef.holds J self js (.write o p .own) := by
  refine write_holds (fun q h1 h2 => ?_) (fun ver path rest he => by cases he) (fun a he => by cases he)
  rw [ver_mem hJ hself, ver_mem hJ hold]
  exact B.kept_mem hn rfl hk (B.pathTr_val hJ hp) q h1 h2

theorem holds_iff {c : Cond} (hc : E.names c = true) : v.holds c = E.caseHolds v c := by
  unfold Env.names at hc
  unfold SValuation.holds Env.caseHolds
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h t ht
    exact beq_iff_eq.2 ((joinVal_iff (of_decide_eq_true (List.all_eq_true.1 hc t ht))).2 (beq_iff_eq.1 (h t ht)))
  · intro h t ht
    exact beq_iff_eq.2 ((joinVal_iff (of_decide_eq_true (List.all_eq_true.1 hc t ht))).1 (beq_iff_eq.1 (h t ht)))

/-- The way a conditional version was made, and the alternative a read through a
reference took, is one of its cases, and holds. -/
theorem Base.select_case (B : Base E v entry now hist) {x : String} (h : E.selectCases x ≠ []) :
    ∃ c, (E.selectCases x)[E.selectVal v (evalAll σ v E.st) x]? = some c ∧ E.caseHolds v c = true := by
  generalize hM : evalAll σ v E.st = M
  cases hn : E.st.node? x with
  | none => exact absurd (by simp only [Env.selectCases, hn]) h
  | some n =>
    obtain ⟨name, kind, ty⟩ := n
    cases kind with
    | val sv =>
      cases sv with
      | refRead reads selection =>
        obtain ⟨hmem, he⟩ := node?_mem hn
        dsimp only at he
        subst he
        cases hb : E.wholeReads ⟨name, .val (.refRead reads selection), ty⟩ reads &&
            reads.all fun r => E.names r.target.cond with
        | false => exact absurd (by simp only [Env.selectCases, hn, hb, Bool.false_eq_true, ↓reduceIte]) h
        | true =>
          have hs : E.selectCases name = reads.map (·.target.cond) := by
            simp only [Env.selectCases, hn, hb, ↓reduceIte]
          have hv : E.selectVal v M name = reads.findIdx (RefRead.selected (selection.origin v.took) v M) := by
            simp only [Env.selectVal, hn]
          rw [Bool.and_eq_true] at hb
          obtain ⟨r, w, hf, _⟩ := B.read_taken hmem hb.1
          rw [hM] at hf
          have hr : r ∈ reads.filter (RefRead.selected (selection.origin v.took) v M) := by
            rw [hf]
            exact List.mem_singleton.2 rfl
          obtain ⟨hr, hsel⟩ := List.mem_filter.1 hr
          unfold RefRead.selected RefTarget.selected at hsel
          rw [Bool.and_eq_true, Bool.and_eq_true] at hsel
          refine ⟨r.target.cond, ?_, ?_⟩
          · rw [hs, hv, List.getElem?_map, findIdx_of_filter hf]
            rfl
          · rw [← holds_iff (List.all_eq_true.1 hb.2 r hr)]
            exact hsel.2.1
      | _ => exact absurd (by simp only [Env.selectCases, hn]) h
    | ver w =>
      cases w with
      | cond c choice chosen other =>
        by_cases hc : E.names c = true
        · have hs : E.selectCases x = c :: ((c.flatMap fun t => (List.range (E.arity t.join + 1)).filterMap fun i =>
              if i == t.input then none else some [⟨t.join, i⟩]) ++ (if choice.isSome then [[]] else [])) := by
            simp only [Env.selectCases, hn, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hv : E.selectVal v M x = if v.holds c && choiceHolds M choice then 0
              else (E.selectCases x).tail.findIdx (E.caseHolds v) + 1 := by
            simp only [Env.selectVal, hn]
          rw [hv]
          cases hb : v.holds c && choiceHolds M choice with
          | true =>
            rw [Bool.and_eq_true] at hb
            refine ⟨c, ?_, ?_⟩
            · rw [hs]
              rfl
            · rw [← holds_iff hc]
              exact hb.1
          | false =>
            have hex : ∃ d ∈ (E.selectCases x).tail, E.caseHolds v d = true := by
              rw [hs, List.tail_cons]
              cases hh : v.holds c with
              | true =>
                rw [hh, Bool.true_and] at hb
                have h1 : choice.isSome = true := by
                  cases choice with
                  | none => cases hb
                  | some _ => rfl
                exact ⟨[], List.mem_append_right _ (by rw [h1]; exact List.mem_singleton.2 rfl), rfl⟩
              | false =>
                rw [holds_iff hc] at hh
                unfold Env.caseHolds at hh
                rw [List.all_eq_false] at hh
                obtain ⟨t, ht, h1⟩ := hh
                refine ⟨[⟨t.join, E.joinVal v t.join⟩], List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht,
                  List.mem_filterMap.2 ⟨E.joinVal v t.join, List.mem_range.2 ?_, ?_⟩⟩), ?_⟩
                · have := joinVal_le (E := E) (v := v) t.join
                  omega
                · rw [ite_eq_right h1]
                · simp only [Env.caseHolds, List.all_cons, List.all_nil, beq_self_eq_true, Bool.and_true]
            obtain ⟨d, hd, hd'⟩ := hex
            have hlt := List.findIdx_lt_length_of_exists ⟨d, hd, hd'⟩
            refine ⟨(E.selectCases x).tail[(E.selectCases x).tail.findIdx (E.caseHolds v)], ?_,
              List.findIdx_getElem (w := hlt)⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← List.getElem?_tail, List.getElem?_eq_getElem hlt]
        · exact absurd (by simp only [Env.selectCases, hn, hc, Bool.not_false, ↓reduceIte]) h
      | _ => exact absurd (by simp only [Env.selectCases, hn]) h

/-- Past the versions a condition that holds rules out the content is the
same. -/
theorem Base.past_mem (B : Base E v entry now hist) {d : Cond} (hd : E.caseHolds v d = true) (q : List PathVal) :
    ∀ (n : Nat) (x : String), E.mem v (evalAll σ v E.st) (E.past d n x) q = E.mem v (evalAll σ v E.st) x q
  | 0, _ => rfl
  | n + 1, x => by
    unfold Env.past
    split
    · next name c choice chosen other ty hnode =>
      split
      · next hno =>
        obtain ⟨hmem, he⟩ := node?_mem hnode
        dsimp only at he
        subst he
        rw [Bool.and_eq_true] at hno
        obtain ⟨hok, hno⟩ := hno
        unfold Env.splits at hok
        rw [Bool.and_eq_true] at hok
        have h1 := B.cond_mem hmem hok.2 q
        have hf : v.holds c = false := by
          rw [holds_iff hok.1]
          unfold apart at hno
          obtain ⟨a, ha, hno⟩ := List.any_eq_true.1 hno
          obtain ⟨b, hb, hno⟩ := List.any_eq_true.1 hno
          rw [Bool.and_eq_true] at hno
          have h2 : E.joinVal v b.join = b.input := beq_iff_eq.1 (List.all_eq_true.1 hd b hb)
          unfold Env.caseHolds
          rw [List.all_eq_false]
          refine ⟨a, ha, fun h3 => ?_⟩
          have h4 : E.joinVal v a.join = a.input := beq_iff_eq.1 h3
          rw [beq_iff_eq.1 hno.1, h2] at h4
          exact bne_iff_ne.1 hno.2 h4.symm
        rw [hf] at h1
        exact (B.past_mem hd q n other).trans h1.symm
      · rfl
    · next name j ins ty hnode =>
      split
      · next y hy =>
        split
        · next ht =>
          obtain ⟨hmem, he⟩ := node?_mem hnode
          dsimp only at he
          subst he
          unfold inputTaken at hy
          obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 hy
          have hj := List.find?_some h1
          rw [beq_iff_eq] at hj
          have h3 : E.joinVal v t.join = t.input :=
            beq_iff_eq.1 (List.all_eq_true.1 hd t (List.mem_of_find?_eq_some h1))
          rw [hj] at h3
          have hlt : t.input < E.arity j :=
            Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h2).1 (arity_joined hmem)
          exact (B.past_mem hd q n y).trans (B.joined_mem hmem ((joinVal_iff hlt).1 h3) h2 ht q).symm
        · rfl
      · rfl
    · rfl

theorem past_older {rest : List (SNode σ)} (hro : readsOlder rest = true)
    (hat : ∀ k ∈ rest, E.st.node? k.name = some k) (d : Cond) : ∀ (n : Nat) (x : String),
      (∃ k ∈ rest, k.name = x) → ∃ k ∈ rest, k.name = E.past d n x
  | 0, _, h => h
  | n + 1, x, h => by
    unfold Env.past
    split
    · next name c choice chosen other ty hnode =>
      split
      · refine past_older hro hat d n other ?_
        obtain ⟨k, hk, rfl⟩ := h
        rw [hat k hk] at hnode
        have he := Option.some.inj hnode
        exact readsOlder_mem rest hro k hk other (by simp [SNode.reads, he])
      · exact h
    · next name j ins ty hnode =>
      split
      · next y hy =>
        split
        · refine past_older hro hat d n y ?_
          obtain ⟨k, hk, rfl⟩ := h
          rw [hat k hk] at hnode
          have he := Option.some.inj hnode
          unfold inputTaken at hy
          obtain ⟨t, _, h2⟩ := Option.bind_eq_some_iff.1 hy
          have hin := List.mem_of_getElem? h2
          exact readsOlder_mem rest hro k hk y (by simpa [SNode.reads, he] using hin)
        · exact h
      · exact h
    · exact h

theorem along_taken {d : Cond} {x y : String} (h : E.along d x = .taken y) : y = E.past d E.st.nodes.length x := by
  unfold Env.along at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
        rfl
      · cases h
    · cases h
  · cases h

theorem takenMem_congr {M : List (String × Option Held)} {g t t' : String → Mem} {n : SNode σ}
    (h : ∀ c choice chosen other y, n.kind = .ver (.cond c choice chosen other) → E.along c other = .taken y →
      t y = t' y) : takenMem E v M g t n = takenMem E v M g t' n := by
  unfold takenMem
  cases hk : n.kind with
  | val e => rfl
  | ver e =>
    cases e with
    | cond c choice chosen other =>
      dsimp only
      cases hy : E.along c other with
      | taken y =>
        dsimp only
        rw [h c choice chosen other y hk hy]
      | _ => rfl
    | _ => rfl

/-- `takenMem` over what it gives the older versions is what it gives over
all. -/
theorem takenList_fix {M : List (String × Option Held)} {g : String → Mem} :
    ∀ (ns : List (SNode σ)), noRepeat (ns.map (·.name)) = true → readsOlder ns = true →
      (∀ k ∈ ns, E.st.node? k.name = some k) → ∀ n ∈ ns,
        memIn (takenList E v M g ns) n.name = takenMem E v M g (memIn (takenList E v M g ns)) n
  | [], _, _, _, n, hn => by cases hn
  | m :: rest, hnr, hro, hat, n, hn => by
    obtain ⟨hm, hnr'⟩ := noRepeat_cons hnr
    obtain ⟨hreads, hro'⟩ := readsOlder_cons hro
    have hat' : ∀ k ∈ rest, E.st.node? k.name = some k := fun k hk => hat k (List.mem_cons_of_mem _ hk)
    have hcons : takenList E v M g (m :: rest) =
        (m.name, takenMem E v M g (memIn (takenList E v M g rest)) m) :: takenList E v M g rest := rfl
    have hrest : ∀ y, (∃ k ∈ rest, k.name = y) →
        memIn (takenList E v M g (m :: rest)) y = memIn (takenList E v M g rest) y := by
      rintro y ⟨k, hk, he⟩
      rw [hcons]
      apply memIn_ne
      rw [← he]
      exact ne_of_noRepeat hm hk
    have same : ∀ k : SNode σ, (∀ y ∈ k.reads, ∃ k' ∈ rest, k'.name = y) →
        takenMem E v M g (memIn (takenList E v M g rest)) k =
          takenMem E v M g (memIn (takenList E v M g (m :: rest))) k := by
      intro k hk
      refine takenMem_congr fun c choice chosen other y hkind hy => (hrest y ?_).symm
      rw [along_taken hy]
      exact past_older hro' hat' c _ other (hk other (by simp [SNode.reads, hkind]))
    rcases List.mem_cons.1 hn with he | hn'
    · rw [he]
      have h1 : memIn (takenList E v M g (m :: rest)) m.name =
          takenMem E v M g (memIn (takenList E v M g rest)) m := by
        rw [hcons, memIn_self]
      rw [h1]
      exact same m hreads
    · rw [hrest n.name ⟨n, hn', rfl⟩, takenList_fix rest hnr' hro' hat' n hn']
      exact same n (readsOlder_mem rest hro' n hn')

def VerKey.whole : VerKey → Bool
  | .node _ | .taken _ => true
  | _ => false

theorem along_whole (d : Cond) (x : String) : (E.along d x).whole = true := by
  unfold Env.along
  dsimp only
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- What the version `.taken` of a conditional version holds. -/
theorem Base.taken_mem (B : Base E v entry now hist) {name chosen other : String} {c : Cond}
    {choice : Option TargetChoice} {ty : σ.Ty}
    (hn : (⟨name, .ver (.cond c choice chosen other), ty⟩ : SNode σ) ∈ E.st.nodes) :
    verMem E v (evalAll σ v E.st) (.taken name) =
      if (v.holds c && choiceHolds (evalAll σ v E.st) choice) = true then E.mem v (evalAll σ v E.st) name
      else verMem E v (evalAll σ v E.st) (E.along c other) := by
  have h := takenList_fix (E := E) (v := v) (M := evalAll σ v E.st) (g := E.mem v (evalAll σ v E.st)) E.st.nodes
    (wf_parts B.wf).1 (wf_parts B.wf).2.1 (fun k hk => node?_of_mem B.names hk) _ hn
  refine Eq.trans h ?_
  unfold takenMem
  dsimp only
  have hw := along_whole (E := E) c other
  cases ha : E.along c other with
  | node y => rfl
  | taken y => rfl
  | _ =>
    rw [ha] at hw
    simp [VerKey.whole] at hw

/-- Where a condition holds, the version it leads to has the content. -/
theorem Base.along_mem (B : Base E v entry now hist) {d : Cond} (hd : E.caseHolds v d = true) (x : String)
    (q : List PathVal) : verMem E v (evalAll σ v E.st) (E.along d x) q = E.mem v (evalAll σ v E.st) x q := by
  refine Eq.trans ?_ (B.past_mem hd q E.st.nodes.length x)
  unfold Env.along
  dsimp only
  generalize E.past d E.st.nodes.length x = y
  split
  · next name c chosen other ty hnode =>
    obtain ⟨hmem, he⟩ := node?_mem hnode
    dsimp only at he
    subst he
    split
    · next hyes =>
      rw [Bool.and_eq_true] at hyes
      obtain ⟨hok, hyes⟩ := hyes
      unfold Env.splits at hok
      rw [Bool.and_eq_true] at hok
      have ht : v.holds c = true := by
        rw [holds_iff hok.1]
        unfold Env.caseHolds
        rw [List.all_eq_true]
        intro t ht
        exact List.all_eq_true.1 hd t (by simpa using List.all_eq_true.1 hyes t ht)
      split
      · refine (congrFun (B.taken_mem hmem) q).trans ?_
        rw [ite_eq_left (by simp [ht, choiceHolds])]
      · have h1 := B.cond_mem hmem hok.2 q
        rw [ht] at h1
        exact h1.symm
    · rfl
  · rfl

theorem whole_mem {M : List (String × Option Held)} {k : VerKey} (h : k.whole = true) :
    wholeMem E v M k = verMem E v M k := by
  cases k <;> first | rfl | (simp [VerKey.whole] at h)

theorem alt_mem {x : String} {reads : List RefRead} {selection : RefSelection} {ty : σ.Ty} {i : Nat} {r : RefRead}
    (B : Base E v entry now hist) (hn : (⟨x, .val (.refRead reads selection), ty⟩ : SNode σ) ∈ E.st.nodes)
    (hr : reads[i]? = some r) {p : List PathVal}
    (hp : concrete E.labels (fun y => E.mem v (evalAll σ v E.st) y []) r.path = some p) (q : List PathVal) :
    verMem E v (evalAll σ v E.st) (.alt x i) q =
      verMem E v (evalAll σ v E.st) (E.along r.target.cond r.version) (p ++ q) := by
  have hnode : E.st.node? x = some ⟨x, .val (.refRead reads selection), ty⟩ := node?_of_mem B.names hn
  show altMem E (E.mem v (evalAll σ v E.st)) (wholeMem E v (evalAll σ v E.st)) x i q = _
  unfold altMem
  rw [hnode]
  dsimp only
  rw [hr]
  dsimp only
  rw [stepsOf_concrete hp, whole_mem (along_whole _ _)]

/-- What the entries of `altsTr` are. -/
theorem altsTr_at {x : String} {reads : List RefRead} {ds : List (Nat × Der.VerDef)} (h : altsTr E x reads = .ok ds)
    {i : Nat} {d : Nat × Der.VerDef} (hd : ds[i]? = some d) :
    ∃ r ver p, reads[i]? = some r ∧ E.ver (.alt x i) = .ok d.1 ∧
      E.ver (E.along r.target.cond r.version) = .ok ver ∧ pathTr E r.path = .ok p ∧ d.2 = .write d.1 [] (.read ver p) := by
  unfold altsTr at h
  obtain ⟨⟨r, k⟩, h1, h2⟩ := (tr_mapM_at h).2 hd
  rw [List.getElem?_zipIdx] at h1
  obtain ⟨r', hr, he⟩ := Option.map_eq_some_iff.1 h1
  cases he
  dsimp only at h2
  obtain ⟨w, hw, h2⟩ := bind_ok h2
  obtain ⟨ver, hver, h2⟩ := bind_ok h2
  obtain ⟨p, hp, h2⟩ := bind_ok h2
  cases pure_ok h2
  exact ⟨r, ver, p, hr, by simpa using hw, hver, hp, rfl⟩

/-- A read through a reference has the content of the alternative taken. -/
theorem Base.refRead_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name : String} {reads : List RefRead} {selection : RefSelection}
    {ty : σ.Ty} (hn : (⟨name, .val (.refRead reads selection), ty⟩ : SNode σ) ∈ E.st.nodes)
    (hc : (E.selectCases name).isEmpty = false) {self a : Nat} {ds : List (Nat × Der.VerDef)}
    (hself : E.ver (.node name) = .ok self) (ha : E.key (.select name) = .ok a) (hds : altsTr E name reads = .ok ds)
    {js : List Der.Join} (hjs : ∀ jn ∈ js, jn.id = jn.sel) :
    ∀ d ∈ (self, Der.VerDef.joined a (ds.map (some ·.1))) :: ds, Der.VerDef.holds J d.1 js d.2 := by
  have hnode : E.st.node? name = some ⟨name, .val (.refRead reads selection), ty⟩ := node?_of_mem B.names hn
  have hboth : (E.wholeReads ⟨name, .val (.refRead reads selection), ty⟩ reads &&
      reads.all fun r => E.names r.target.cond) = true := by
    cases hb : E.wholeReads ⟨name, .val (.refRead reads selection), ty⟩ reads &&
        reads.all fun r => E.names r.target.cond with
    | true => rfl
    | false =>
      simp only [Env.selectCases, hnode, hb, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil] at hc
      cases hc
  rw [Bool.and_eq_true] at hboth
  obtain ⟨hwhole, hnames⟩ := hboth
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · show Der.VerDef.holds J self js (.joined a (ds.map (some ·.1)))
    intro jn hjn hid i v' hsel hv' q
    rw [← hjs jn hjn, hid, B.key_val hJ ha] at hsel
    have hsel' : E.selectVal v (evalAll σ v E.st) name = i := Int.ofNat.inj hsel
    simp only [Env.selectVal, hnode] at hsel'
    rw [List.getElem?_map] at hv'
    obtain ⟨d', hd', he⟩ := Option.map_eq_some_iff.1 hv'
    cases he
    obtain ⟨r, ver, p, hr, hver, _, hp, _⟩ := altsTr_at hds hd'
    obtain ⟨r', w, hf, hty, hw, hcon⟩ := B.read_taken hn hwhole
    have h1 := findIdx_of_filter hf
    rw [hsel', hr] at h1
    cases h1
    -- the condition that selects the alternative holds
    have hcase : E.caseHolds v r.target.cond = true := by
      have hin : r ∈ reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v E.st)) := by
        rw [hf]
        exact List.mem_singleton.2 rfl
      obtain ⟨hin, hsel⟩ := List.mem_filter.1 hin
      unfold RefRead.selected RefTarget.selected at hsel
      rw [Bool.and_eq_true, Bool.and_eq_true] at hsel
      rw [← holds_iff (List.all_eq_true.1 hnames r hin)]
      exact hsel.2.1
    obtain ⟨t, ht, hpt⟩ := reaches_ok B.laws hty
    have hpv := B.pathTr_val hJ hp
    rw [ver_mem hJ hself, ver_mem hJ hver, alt_mem B hn hr hpv q, B.along_mem hcase, B.read_mem ht hpt hcon hpv q]
    exact B.mem_content hn hw q
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
    obtain ⟨r, ver, p, hr, hver, hv, hp, he⟩ := altsTr_at hds hi
    rw [he]
    refine write_holds (fun q h1 _ => Bool.noConfusion (show true = false from h1)) (fun ver' path rest he => ?_)
      (fun a he => by cases he)
    cases he
    rw [ver_mem hJ hver, ver_mem hJ hv]
    exact alt_mem B hn hr (B.pathTr_val hJ hp) rest

/-- In each way a conditional version keeps the old content, the version named
for that way has it. -/
theorem Base.cond_rest (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name chosen other : String} {c : Cond} {choice : Option TargetChoice}
    {ty : σ.Ty} (hn : (⟨name, .ver (.cond c choice chosen other), ty⟩ : SNode σ) ∈ E.st.nodes)
    (ht : ([chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy ty)) = true) {self : Nat} {os : List Nat}
    (hself : E.ver (.node name) = .ok self) (hos : E.kept name other = .ok os) {i v' : Nat} (hv' : os[i]? = some v')
    (hsel : E.selectVal v (evalAll σ v E.st) name = i + 1) (q : List PathVal) : J.mem self q = J.mem v' q := by
  have hnode : E.st.node? name = some ⟨name, .ver (.cond c choice chosen other), ty⟩ := node?_of_mem B.names hn
  unfold Env.kept at hos
  obtain ⟨d, hd, hver⟩ := (tr_mapM_at hos).2 hv'
  have hcase : E.caseHolds v d = true := by
    obtain ⟨c', h1, h2⟩ := B.select_case (x := name) fun he => by
      rw [he] at hd
      cases hd
    rw [hsel, ← List.getElem?_tail, hd] at h1
    cases h1
    exact h2
  have h1 := B.cond_mem hn ht q
  cases hb : v.holds c && choiceHolds (evalAll σ v E.st) choice with
  | true =>
    simp only [Env.selectVal, hnode] at hsel
    rw [hb] at hsel
    cases hsel
  | false =>
    rw [hb] at h1
    rw [ver_mem hJ hself, ver_mem hJ hver, B.along_mem hcase other q]
    exact h1

/-- Where a conditional version took its first way, its condition holds. -/
theorem Base.cond_first (B : Base E v entry now hist) {name chosen other : String} {c : Cond}
    {choice : Option TargetChoice} {ty : σ.Ty}
    (hn : (⟨name, .ver (.cond c choice chosen other), ty⟩ : SNode σ) ∈ E.st.nodes)
    (hsel : E.selectVal v (evalAll σ v E.st) name = 0) :
    (v.holds c && choiceHolds (evalAll σ v E.st) choice) = true := by
  have hnode : E.st.node? name = some ⟨name, .ver (.cond c choice chosen other), ty⟩ := node?_of_mem B.names hn
  simp only [Env.selectVal, hnode] at hsel
  cases hb : v.holds c && choiceHolds (evalAll σ v E.st) choice with
  | true => rfl
  | false =>
    rw [hb] at hsel
    cases hsel

/-- What the problem says of a conditional version holds: `new` is what it holds
where its condition does. -/
theorem Base.cond_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name chosen other : String} {c : Cond} {choice : Option TargetChoice}
    {ty : σ.Ty} (hn : (⟨name, .ver (.cond c choice chosen other), ty⟩ : SNode σ) ∈ E.st.nodes)
    (ht : ([chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy ty)) = true) {self a new : Nat} {os : List Nat}
    (hself : E.ver (.node name) = .ok self) (ha : E.key (.select name) = .ok a) (hos : E.kept name other = .ok os)
    (hnew : (v.holds c && choiceHolds (evalAll σ v E.st) choice) = true → ∀ q, J.mem self q = J.mem new q)
    {js : List Der.Join} (hjs : ∀ jn ∈ js, jn.id = jn.sel) :
    Der.VerDef.holds J self js (.joined a ((new :: os).map some)) := by
  intro jn hjn hid i v' hsel hv' q
  rw [← hjs jn hjn, hid, B.key_val hJ ha] at hsel
  have hsel' : E.selectVal v (evalAll σ v E.st) name = i := Int.ofNat.inj hsel
  rw [List.getElem?_map] at hv'
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.1 hv'
  cases he
  cases i with
  | zero =>
    have he : new = v' := by simpa using hu
    rw [← he]
    exact hnew (B.cond_first hn hsel') q
  | succ i =>
    rw [List.getElem?_cons_succ] at hu
    exact B.cond_rest hJ hn ht hself hos hu hsel' q

/-- Under its condition a conditional version holds what its new version does. -/
theorem Base.chosen_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name chosen other : String} {c : Cond} {choice : Option TargetChoice}
    {ty : σ.Ty} (hn : (⟨name, .ver (.cond c choice chosen other), ty⟩ : SNode σ) ∈ E.st.nodes)
    (ht : ([chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy ty)) = true) {self new : Nat}
    (hself : E.ver (.node name) = .ok self) (hnew : E.ver (.node chosen) = .ok new)
    (hb : (v.holds c && choiceHolds (evalAll σ v E.st) choice) = true) (q : List PathVal) : J.mem self q = J.mem new q := by
  have h1 := B.cond_mem hn ht q
  rw [hb] at h1
  rw [ver_mem hJ hself, ver_mem hJ hnew]
  exact h1

/-- Where a reference of several targets selects one, the version a call through
it leaves has the content it was made over but at the target's place. -/
theorem Base.taken_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name chosen other : String} {c : Cond} {choice : Option TargetChoice}
    {ty : σ.Ty} (hn : (⟨name, .ver (.cond c choice chosen other), ty⟩ : SNode σ) ∈ E.st.nodes)
    (hc : E.names c = true)
    (ht : ([chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy ty)) = true) {place : SPath}
    (hplace : E.chosenPath c chosen other = some place) {self new o : Nat} {p : List Der.Step}
    (hself : E.ver (.node name) = .ok self) (hnew : E.ver (.taken name) = .ok new) (hp : pathTr E place = .ok p)
    (ho : E.ver (E.along c other) = .ok o) (js : List Der.Join) :
    ((v.holds c && choiceHolds (evalAll σ v E.st) choice) = true → ∀ q, J.mem self q = J.mem new q) ∧
      Der.VerDef.holds J new js (.write o p .own) := by
  refine ⟨fun hb q => ?_, write_holds (fun q h1 h2 => ?_) (fun ver path rest he => by cases he) fun a he => by cases he⟩
  · rw [ver_mem hJ hself, ver_mem hJ hnew, B.taken_mem hn, ite_eq_left hb]
    rfl
  · rw [ver_mem hJ hnew, ver_mem hJ ho, B.taken_mem hn]
    cases hb : v.holds c && choiceHolds (evalAll σ v E.st) choice with
    | false => rfl
    | true =>
      have hcase : E.caseHolds v c = true := by
        rw [← holds_iff hc]
        exact (Bool.and_eq_true_iff.1 hb).1
      rw [B.along_mem hcase other q]
      have h3 := B.cond_mem hn ht q
      rw [hb] at h3
      refine Eq.trans h3 ?_
      show E.mem v (evalAll σ v E.st) chosen q = _
      unfold Env.chosenPath at hplace
      obtain ⟨m, hm, hchosen⟩ := Option.bind_eq_some_iff.1 hplace
      obtain ⟨hmem, rfl⟩ := node?_mem hm
      split at hchosen
      · cases hchosen
      · obtain ⟨e, he, hfrom⟩ := Option.bind_eq_some_iff.1 hchosen
        split at hfrom
        · next hold =>
          cases hfrom
          rw [← beq_iff_eq.1 hold]
          exact B.kept_mem hmem (Bool.and_eq_true_iff.1 hb).1 he (B.pathTr_val hJ hp) q h1 h2
        · cases hfrom

theorem selectCases_names {name chosen other : String} {c : Cond} {choice : Option TargetChoice} {ty : σ.Ty}
    (hn : E.st.node? name = some ⟨name, .ver (.cond c choice chosen other), ty⟩)
    (h : (!(E.selectCases name).isEmpty) = true) : E.names c = true := by
  cases hc : E.names c with
  | true => rfl
  | false =>
    exact absurd h (by simp [Env.selectCases, hn, hc])

/-- The places a header's version may change have no ranges. -/
theorem headerKept_ranges {n : SNode σ} {k : String × List Der.ChangedShape} (h : E.headerKept n = some k) :
    ∀ c ∈ k.2, c.ranges = [] := by
  obtain ⟨name, kind, ty⟩ := n
  unfold Env.headerKept at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      intro c hc
      obtain ⟨_, _, hc⟩ := List.mem_flatMap.1 hc
      exact changedShapes_ranges c hc
    · cases h
  · cases h

/-- A version kept but at some places, of which nothing is said. -/
theorem kept_holds {J : Interp} {self old : Nat} {js : List Der.Join} {cs : List ChangedShape}
    (h : ∀ q, cs.any (·.touches J.val q) = false → J.mem self q = J.mem old q) :
    Der.VerDef.holds J self js (.kept old cs) := by
  intro q
  cases hq : cs.any (·.touches J.val q) with
  | false =>
    refine .inl fun r hr => ?_
    rcases hr with rfl | ⟨_, h1, _⟩
    · exact h r hq
    · cases h1
  | true =>
    obtain ⟨c, hc, ht⟩ := List.any_eq_true.1 hq
    exact .inr ⟨c, hc, ht, fun _ h => by cases h⟩

/-- What the problem says of a loop header's version holds. -/
theorem Base.header_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name entering : String} {pats : List ChangedPlace} {projected : Bool}
    {ty : σ.Ty} (hn : (⟨name, .ver (.header entering pats projected), ty⟩ : SNode σ) ∈ E.st.nodes)
    {k : String × List Der.ChangedShape} (hk : E.headerKept ⟨name, .ver (.header entering pats projected), ty⟩ = some k)
    {self o : Nat} (hself : E.ver (.node name) = .ok self) (hold : E.ver (.node k.1) = .ok o) (js : List Der.Join) :
    Der.VerDef.holds J self js (.kept o k.2) := by
  refine kept_holds fun q hq => ?_
  rw [any_touches (headerKept_ranges hk)] at hq
  rw [ver_mem hJ hself, ver_mem hJ hold]
  show E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) k.1 q
  cases hv : contentValue (evalAll σ v E.st) name with
  | none =>
    refine (congrFun (B.mem_fallback hn hv) q).trans ?_
    simp only [fallback, Env.copyOf, Option.filter_none, hk, hq, Bool.false_eq_true, ↓reduceIte]
  | some w =>
    unfold Env.headerKept at hk
    dsimp only at hk
    cases projected with
    | true => cases hk
    | false =>
      dsimp only at hk
      split at hk
      · next hc =>
        cases hk
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hw, ht⟩, hs⟩ := hc
        have hp : ¬ pats.any (·.whole) = true := by simpa using hw
        have hty := named_ty B.laws ht
        by_cases hcase : contentValue (evalAll σ v E.st) entering = none ∨ ∀ x, v.own name ≠ some (.owned x)
        · have h1 := StateProof.Iterations.header_entering B.wf v hn hp hcase
          exact congrFun (B.same_mem hn hv (h1.symm.trans (Growing.contentValue_some hv)) ht) q
        · rw [not_or, Classical.not_forall] at hcase
          obtain ⟨h1, x, h2⟩ := hcase
          obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h1
          have hx : v.own name = some (.owned x) := Classical.not_not.1 h2
          have h3 := StateProof.Iterations.header_over B.wf v hn hp hu hty hx
          rw [Growing.contentValue_some hv] at h3
          cases h3
          rw [B.mem_content hn hv, B.mem_named hu hty]
          refine overlay_leaf B.laws B.labels ?_ pats u hq
          intro hel hnil
          rw [Bool.or_eq_true] at hs
          rcases hs with hs | hs
          · rw [Option.isNone_iff_eq_none] at hs
            rw [hs] at hel
            cases hel
          · rw [hnil] at hs
            cases hs
      · cases hk

/-! ### What a write or a call through a range keeps -/

theorem opt_mapM_of {α β : Type} {g : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys →
    ∀ x ∈ xs, ∃ y ∈ ys, g x = some y
  | [], _, _, _, hx => by cases hx
  | a :: xs, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨y0, h0, h⟩ := rel_bind_some h
    obtain ⟨zs, hzs, h⟩ := rel_bind_some h
    cases h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y0, List.mem_cons_self, h0⟩
    · obtain ⟨y, h1, h2⟩ := opt_mapM_of hzs x hx
      exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

/-- A length of a problem has its value. -/
theorem Base.len_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {b : Option (String × SPath)} {e : Der.Affine}
    (h : lenTr E b = .ok e) : e.eval J.val = lenVal E.labels (E.mem v (evalAll σ v E.st)) b := by
  cases b with
  | none =>
    cases (show (Except.ok (Der.Affine.ofConst 0) : Tr σ Der.Affine) = .ok e from h)
    exact Der.Affine.eval_ofConst _ 0
  | some y =>
    simp only [lenTr] at h
    obtain ⟨n, hn, h⟩ := bind_ok h
    obtain ⟨p, hp, h⟩ := bind_ok h
    obtain ⟨k, hk, h⟩ := bind_ok h
    obtain ⟨a, ha, h⟩ := bind_ok h
    cases pure_ok h
    have h1 : J.val a = E.versMem v (evalAll σ v E.st) n ((p ++ [Der.Step.sel k]).map (Der.Step.val J.val)) := B.key_val hJ ha
    have h2 := stepsOf_concrete (g := E.mem v (evalAll σ v E.st)) (B.pathTr_val hJ hp)
    rw [Der.Affine.eval_var, h1, Env.mem_ok v _ hn, List.map_append]
    unfold lenVal
    dsimp only
    rw [h2, label_ok hk]
    rfl

/-- An offset of a problem has its value. -/
theorem Base.bound_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {b : ZBound} {e : Der.Affine} (h : boundTr E b = .ok e) :
    e.eval J.val = b.val E.labels (E.mem v (evalAll σ v E.st)) := by
  unfold boundTr at h
  obtain ⟨l, hl, h⟩ := bind_ok h
  obtain ⟨as, has, h⟩ := bind_ok h
  cases pure_ok h
  have key : ∀ (e0 : Affine) (xs : List String) (as : List Der.Atom),
      (xs.mapM fun x => do
        let v ← E.ver (.node x)
        E.key (.read v [])) = .ok as →
      (as.foldr (fun a e => Affine.var a + e) e0).eval J.val =
        xs.foldr (fun x z => E.mem v (evalAll σ v E.st) x [] + z) (e0.eval J.val) := by
    intro e0 xs
    induction xs with
    | nil =>
      intro as has
      rw [List.mapM_nil] at has
      cases pure_ok has
      rfl
    | cons x xs ih =>
      intro as has
      rw [List.mapM_cons] at has
      obtain ⟨a, ha, has⟩ := bind_ok has
      obtain ⟨as', has', has⟩ := bind_ok has
      cases pure_ok has
      obtain ⟨n, hn, ha⟩ := bind_ok ha
      have h1 : J.val a = E.versMem v (evalAll σ v E.st) n [] := B.key_val hJ ha
      rw [Env.mem_ok v _ hn] at h1
      show (Der.Affine.add (Der.Affine.var a) (as'.foldr (fun a e => Der.Affine.var a + e) e0)).eval J.val = _
      rw [Der.Affine.eval_add, ih as' has', Der.Affine.eval_var, h1]
      rfl
  have h0 : (l + Affine.ofConst b.off).eval J.val = l.eval J.val + b.off := by
    show (Der.Affine.add l (Der.Affine.ofConst b.off)).eval J.val = _
    rw [Der.Affine.eval_add, Der.Affine.eval_ofConst]
  refine (key _ _ _ has).trans ?_
  unfold ZBound.val
  rw [h0, B.len_val hJ hl]

theorem tr_mapM_of {α β : Type} {g : α → Tr σ β} : ∀ {xs : List α} {ws : List β}, xs.mapM g = .ok ws →
    ∀ {x : α}, x ∈ xs → ∃ w ∈ ws, g x = .ok w
  | [], _, _, _, hx => by cases hx
  | y :: xs, ws, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨w0, hw, h⟩ := bind_ok h
    obtain ⟨ws', hws, h⟩ := bind_ok h
    cases pure_ok h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w0, List.mem_cons_self, hw⟩
    · obtain ⟨w, h1, h2⟩ := tr_mapM_of hws hx
      exact ⟨w, List.mem_cons_of_mem _ h1, h2⟩

theorem isPrefix_snoc {α : Type} [BEq α] [LawfulBEq α] {a : α} : ∀ {p q : List α}, p.isPrefixOf q = true →
    q[p.length]? = some a → (p ++ [a]).isPrefixOf q = true := by
  intro p q h ha
  obtain ⟨s, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
  refine List.isPrefixOf_iff_prefix.2 ?_
  cases s with
  | nil => simp at ha
  | cons b s =>
    have hb : b = a := by simpa using ha
    subst hb
    exact ⟨s, by simp⟩

/-- A path that takes a place's steps has its shape, and its subscripts lie in
the ranges of the place. -/
theorem Base.steps_within (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) : ∀ (S : List ZoneStep) (q : List PathVal),
      meetsAll E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) S q = true →
      (S.map (ZoneStep.shape E.labels)).isPrefixOf (q.map PathVal.shape) = true ∧
        ∀ (P : List PathVal) (rs : List Der.SubscriptRange), rangesTr E P.length S = .ok rs →
          ∀ r ∈ rs, r.within J.val (P ++ q) = true
  | [], q, _ => by
    refine ⟨by simp, fun P rs h => ?_⟩
    cases (show (Except.ok [] : Tr σ (List Der.SubscriptRange)) = .ok rs from h)
    intro r hr
    cases hr
  | st :: S, [], h => by simp [meetsAll] at h
  | st :: S, s :: q, h => by
    simp only [meetsAll, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := B.steps_within hJ S q h2
    have next : ∀ (P : List PathVal) (rs : List Der.SubscriptRange), rangesTr E (P.length + 1) S = .ok rs →
        ∀ r ∈ rs, r.within J.val (P ++ s :: q) = true := by
      intro P rs h r hr
      have h3 := ih2 (P ++ [s]) rs (by rw [List.length_append]; exact h) r hr
      rw [List.append_assoc] at h3
      exact h3
    have hshape : ZoneStep.shape E.labels st = s.shape := by
      cases st with
      | field f => exact (beq_iff_eq.1 (show (s.shape == some _) = true from h1)).symm
      | any => exact (beq_iff_eq.1 (show (s.shape == none) = true from h1)).symm
      | span lo hi =>
        cases s with
        | sub x => rfl
        | sel n => exact Bool.noConfusion (show false = true from h1)
    refine ⟨?_, fun P rs h => ?_⟩
    · rw [List.map_cons, List.map_cons, hshape]
      simp only [List.isPrefixOf, beq_self_eq_true, Bool.true_and]
      exact ih1
    · cases st with
      | field f => exact next P rs h
      | any => exact next P rs h
      | span lo hi =>
        cases s with
        | sel n => exact Bool.noConfusion (show false = true from h1)
        | sub x =>
          simp only [rangesTr] at h
          obtain ⟨l, hl, h⟩ := bind_ok h
          obtain ⟨u, hu, h⟩ := bind_ok h
          obtain ⟨rs', hrs, h⟩ := bind_ok h
          cases pure_ok h
          intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · have h3 : (decide (ZBound.val E.labels (E.mem v (evalAll σ v E.st)) lo ≤ x) && hi.all fun h =>
                decide (x < ZBound.val E.labels (E.mem v (evalAll σ v E.st)) h)) = true := h1
            rw [Bool.and_eq_true] at h3
            unfold Der.SubscriptRange.within
            have h4 : (P ++ PathVal.sub x :: q)[P.length]? = some (.sub x) := by simp
            simp only [h4, Bool.and_eq_true]
            refine ⟨by rw [B.bound_val hJ hl]; exact h3.1, ?_⟩
            cases hi with
            | none =>
              cases (show (Except.ok none : Tr σ (Option Der.Affine)) = .ok u from hu)
              rfl
            | some b =>
              obtain ⟨e, he, rfl⟩ := map_ok hu
              show decide (x < e.eval J.val) = true
              rw [B.bound_val hJ he]
              exact h3.2
          · exact next P rs' hrs r hr

/-- A path that leads to a changed place, or reads the word it is, touches one
the problem lists. -/
theorem Base.zone_touches (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {ty : σ.Ty} {z : Zone} {cs : List ChangedShape} (h : zoneTr E ty z = .ok cs)
    {q : List PathVal} (hq : z.hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) ty q = true) :
    cs.any (·.touches J.val q) = true := by
  unfold zoneTr at h
  obtain ⟨rs, hrs, h⟩ := bind_ok h
  unfold Zone.hits at hq
  rw [Bool.and_eq_true] at hq
  obtain ⟨hq, hword⟩ := hq
  obtain ⟨h1, h2⟩ := B.steps_within hJ z.steps q hq
  have h3 : rs.all (·.within J.val q) = true := List.all_eq_true.2 (h2 [] rs hrs)
  cases hw : z.word with
  | none =>
    rw [hw] at h
    cases pure_ok h
    refine List.any_eq_true.2 ⟨_, List.mem_singleton_self _, ?_⟩
    unfold ChangedShape.touches ChangedShape.covers
    rw [Bool.and_eq_true]
    exact ⟨h1, h3⟩
  | some w =>
    obtain ⟨m, bs⟩ := w
    rw [hw] at h hword
    dsimp only at h hword
    obtain ⟨ls, hls, h⟩ := bind_ok h
    cases pure_ok h
    split at hword
    · cases hword
    · next s hs =>
      rw [Bool.and_eq_true] at hword
      have h4 : ((z.steps.map (ZoneStep.shape E.labels)) ++ [s.shape]).isPrefixOf (q.map PathVal.shape) = true := by
        refine isPrefix_snoc h1 ?_
        simp only [List.length_map, List.getElem?_map, hs, Option.map_some]
      have hmem : s.shape ∈ wordReaders σ E.labels (zoneTy σ ty z.steps) m := List.mem_of_elem_eq_true hword.1
      rw [List.any_flatMap]
      refine List.any_eq_true.2 ⟨s.shape, hmem, ?_⟩
      split
      · next hc =>
        rw [Bool.and_eq_true] at hc
        cases s with
        | sel n => cases hc.1
        | sub x =>
          cases bs with
          | none => cases hc.2
          | some bs =>
            obtain ⟨b, hb, hle⟩ := List.any_eq_true.1 (show (bs.any fun b =>
              decide (ZBound.val E.labels (E.mem v (evalAll σ v E.st)) b ≤ x)) = true from hword.2)
            obtain ⟨l, hl, hbl⟩ := tr_mapM_of hls hb
            rw [List.any_map]
            refine List.any_eq_true.2 ⟨l, hl, ?_⟩
            show ChangedShape.touches J.val _ q = true
            unfold ChangedShape.touches ChangedShape.covers
            rw [Bool.and_eq_true]
            refine ⟨h4, ?_⟩
            dsimp only
            rw [List.all_append, h3, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
            unfold Der.SubscriptRange.within
            dsimp only
            rw [List.length_map, hs]
            dsimp only
            rw [B.bound_val hJ hbl]
            simpa using hle
      · refine List.any_eq_true.2 ⟨_, List.mem_singleton_self _, ?_⟩
        unfold ChangedShape.touches ChangedShape.covers
        rw [Bool.and_eq_true]
        exact ⟨h4, h3⟩

/-- The captured segment contains the slot at the version used to select it. -/
def SegmentSlot (E : Env σ) (v : SValuation) (ver : String) (ty : σ.Ty) (m : Nat)
    (segment : Option Nat) : Prop :=
  ∀ j, segment = some j → ∃ tc w l h, σ.rangeCells = some tc ∧
    contentValue (evalAll σ v E.st) ver = some w ∧ tc.segmentExtent ty w j = some (l, h) ∧ l ≤ m ∧ m < h

/-- The elements `es` lie at the run `u`, in order from its first offset where
that is said, and below the place the run's path leads to in its version. -/
def RunHeld (E : Env σ) (v : SValuation) (u : RunAt) (es : List Place) : Prop :=
  ∀ (i : Nat) (p : Place), es[i]? = some p → ∃ b ty qp cty m, v.place u.root = some b ∧ E.st.tyOf u.ver = some ty ∧
    p = ⟨b.root, b.path ++ qp⟩ ∧
    afterPath σ (contentIndex (evalAll σ v E.st)) ty u.path qp = some (cty, σ.slotsPath cty ++ [m]) ∧
    (∀ s, u.span = some s → Int.ofNat m = s.1.val E.labels (E.mem v (evalAll σ v E.st)) + Int.ofNat i ∧
      Int.ofNat m < s.2.val E.labels (E.mem v (evalAll σ v E.st))) ∧
    (u.whole = true → m = i) ∧ SegmentSlot E v u.ver ty m u.segment ∧
    (u.path = [] ∨ ∃ w q, contentValue (evalAll σ v E.st) u.ver = some w ∧
      walkPath σ (contentIndex (evalAll σ v E.st)) w ty u.path = some (q, cty) ∧ qp = q ++ (σ.slotsPath cty ++ [m]))

/-- What `RefTarget.led` says of a place along the target's path. -/
theorem led_spec (laws : StateLaws σ) {t : RefTarget} (hproj : t.projection = none) {idx : String → Option Int}
    {b : Place} {tt cty : σ.Ty} {w : Option Owned} {qp s : Path}
    (h : t.led σ idx (some b) w (some tt) ⟨b.root, b.path ++ qp⟩ = true)
    (hafter : afterPath σ idx tt t.path qp = some (cty, s)) :
    t.path = [] ∨ ∃ w0 q, w = some w0 ∧ walkPath σ idx w0 tt t.path = some (q, cty) ∧ qp = q ++ s := by
  unfold RefTarget.led at h
  rw [hproj] at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · exact .inl (List.isEmpty_iff.1 h)
    · exact Bool.noConfusion (show false = true from h)
  · cases w with
    | none => exact Bool.noConfusion (show false = true from h)
    | some w0 =>
      obtain ⟨⟨q, el⟩, hw, hcov⟩ := opt_any (show ((walkPath σ idx w0 tt t.path).any fun r =>
        Place.covers ⟨b.root, b.path ++ r.1⟩ ⟨b.root, b.path ++ qp⟩) = true from h)
      obtain ⟨d, hd⟩ := covers_split hcov
      have h1 : qp = q ++ d := by
        have h2 : b.path ++ qp = (b.path ++ q) ++ d := congrArg Place.path hd
        rw [List.append_assoc] at h2
        exact List.append_cancel_left h2
      subst h1
      rw [(afterPath_walk laws t.path w0 tt q el hw).2 d] at hafter
      cases hafter
      exact .inr ⟨w0, q, rfl, hw, rfl⟩

/-- Where the path to a run leads in an older version as it led where the run
was taken (`Env.ledTo`), it is found there by what it was found by. -/
theorem Base.run_led (B : Base E v entry now hist) {c : Cond} (hc : v.holds c = true) {ty cty : σ.Ty} {u : RunAt}
    {old : String} {o : Owned} {qp s : Path} (hty : E.st.tyOf u.ver = some ty)
    (ho : contentValue (evalAll σ v E.st) old = some o)
    (hled : u.path = [] ∨ ∃ w q, contentValue (evalAll σ v E.st) u.ver = some w ∧
      walkPath σ (contentIndex (evalAll σ v E.st)) w ty u.path = some (q, cty) ∧ qp = q ++ s)
    (h : E.ledTo c ty u old = true) :
    ∃ a t, leadPath σ (E.subs v) a ty u.path = some (t, cty) ∧ Aligned σ (E.subs v) u.path a (some o) ty ∧
      qp = t ++ s := by
  unfold Env.ledTo at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hall : ¬ u.path.all isField = true := fun h1 => by
    rw [steady_fields _ _ h1] at h
    cases h.1
  rcases hled with h1 | ⟨w, q, hw, hwalk, hq⟩
  · rw [h1] at hall
    exact absurd rfl hall
  · exact ⟨some w, q, walk_lead (fun _ _ hy => B.index hy) u.path w ty cty q hwalk,
      (B.leads_sound hc hty hw hall old (by simpa using h.2)).2 o ho, hq⟩

/-- What gives a value only under a condition gives it where the condition
holds. -/
theorem of_ite_some {α : Type} {c : Prop} [Decidable c] {a : Option α} {k : α}
    (h : (if c then a else none) = some k) : c ∧ a = some k := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h
    cases h

/-- An offset from the first of an interval's endpoints on lies as its bounds say. -/
theorem Base.interval_span (B : Base E v entry now hist) {l h : String} {lo hi : Int}
    (hl : contentIndex (evalAll σ v E.st) l = some lo) (hh : contentIndex (evalAll σ v E.st) h = some hi) (h0 : 0 ≤ lo)
    (h1 : lo ≤ hi) {m i : Nat} (hm : m = i + lo.toNat) (hlt : m < hi.toNat) :
    Int.ofNat m = ZBound.val E.labels (E.mem v (evalAll σ v E.st)) { names := [l] } + Int.ofNat i ∧
      Int.ofNat m < ZBound.val E.labels (E.mem v (evalAll σ v E.st)) { names := [h] } := by
  have e1 : ZBound.val E.labels (E.mem v (evalAll σ v E.st)) { names := [l] } =
      E.mem v (evalAll σ v E.st) l [] + (0 + 0) := rfl
  have e2 : ZBound.val E.labels (E.mem v (evalAll σ v E.st)) { names := [h] } =
      E.mem v (evalAll σ v E.st) h [] + (0 + 0) := rfl
  have e3 : Int.ofNat lo.toNat = lo := Int.toNat_of_nonneg h0
  have e4 : Int.ofNat hi.toNat = hi := Int.toNat_of_nonneg (Int.le_trans h0 h1)
  have e5 : Int.ofNat (i + lo.toNat) = Int.ofNat i + Int.ofNat lo.toNat := rfl
  have e6 : Int.ofNat m < Int.ofNat hi.toNat := Int.ofNat_lt.2 hlt
  rw [e1, e2, B.index hl, B.index hh, hm, e5, e3]
  rw [hm, e5, e3, e4] at e6
  exact ⟨by omega, by omega⟩

/-- What a reference with plain targets refers to is the place one of them
names. -/
theorem Base.bases_held (B : Base E v entry now hist) {c : Cond} (hc : v.holds c = true) :
    ∀ (n : Nat) (x : String) {bs : List RefTarget}, E.basesOf c n x = some bs →
      ∀ {cap : Held}, contentIn (evalAll σ v E.st) x = some cap →
        ∃ t ∈ bs, ∃ b w ty q el ks, v.place t.root = some b ∧ E.st.tyOf t.ver = some ty ∧
          contentValue (evalAll σ v E.st) t.ver = some w ∧
          walkPath σ (contentIndex (evalAll σ v E.st)) w ty t.path = some (q, el) ∧
          cap = .ref ⟨b.root, b.path ++ q⟩ ks
  | 0, _, _, h, _, _ => nomatch h
  | n + 1, x, bs, h, cap, hcap => by
    unfold Env.basesOf at h
    rw [← B.holder_content] at hcap
    split at h
    · next name j ins ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      rw [← hname] at hcap
      have h5 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.joined j ins), ty⟩ = some cap :=
        (Growing.node_content B.wf v hn).symm.trans hcap
      split at h
      · next y hy =>
        obtain ⟨i, h1, h2⟩ := inputTaken_holds hc hy
        simp only [nodeContent, h1, h2] at h5
        exact B.bases_held hc n y h h5
      · obtain ⟨uss, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [nodeContent] at h5
        split at h5
        · split at h5
          · next y hy =>
            obtain ⟨us', hm, h2⟩ := opt_mapM_of h1 y (List.mem_of_getElem? hy)
            obtain ⟨t, ht, hr⟩ := B.bases_held hc n y h2 h5
            exact ⟨t, List.mem_flatten.2 ⟨us', hm, ht⟩, hr⟩
          · cases h5
        · cases h5
    · next name ts ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      split at h
      · next hall =>
        cases h
        rw [← hname] at hcap
        have h5 := Growing.val_content B.wf hn (sv := .ref ts) rfl hcap
        simp only [nodeContent] at h5
        split at h5
        · next t ht =>
          have hmem := List.mem_filter.2 ⟨List.mem_of_find?_eq_some ht, selected_mayHold hc (List.find?_some ht)⟩
          have hplain := List.all_eq_true.1 hall t hmem
          rw [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hplain
          exact ⟨t, hmem, plain_given hplain.1 hplain.2 h5⟩
        · cases h5
      · cases h
    · cases h

/-- What a range reference holds lies at one of its runs. -/
theorem Base.runs_held (B : Base E v entry now hist) {pages : Bool} {c : Cond} (hc : v.holds c = true) :
    ∀ (n : Nat) (x : String) {us : List RunAt}, E.runsOf pages c n x = some us →
      ∀ {cap : Held}, contentIn (evalAll σ v E.st) x = some cap →
        ∃ b es ks, cap = .range b es ks ∧ ∃ u ∈ us, RunHeld E v u es
  | 0, _, _, h, _, _ => nomatch h
  | n + 1, x, us, h, cap, hcap => by
    unfold Env.runsOf at h
    rw [← B.holder_content] at hcap
    split at h
    · next name j ins ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      rw [← hname] at hcap
      have h5 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.joined j ins), ty⟩ = some cap :=
        (Growing.node_content B.wf v hn).symm.trans hcap
      split at h
      · next y hy =>
        obtain ⟨i, h1, h2⟩ := inputTaken_holds hc hy
        simp only [nodeContent, h1, h2] at h5
        exact B.runs_held hc n y h h5
      · obtain ⟨uss, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [nodeContent] at h5
        split at h5
        · split at h5
          · next y hy =>
            obtain ⟨us', hm, h2⟩ := opt_mapM_of h1 y (List.mem_of_getElem? hy)
            obtain ⟨b, es, ks, he, u, hu, hr⟩ := B.runs_held hc n y h2 h5
            exact ⟨b, es, ks, he, u, List.mem_flatten.2 ⟨us', hm, hu⟩, hr⟩
          · cases h5
        · cases h5
    · next name ts ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      obtain ⟨uss, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [← hname] at hcap
      have h5 := Growing.val_content B.wf hn (sv := .ref ts) rfl hcap
      simp only [nodeContent] at h5
      split at h5
      · next t ht =>
        obtain ⟨us', hm, h2⟩ := opt_mapM_of h1 t
          (List.mem_filter.2 ⟨List.mem_of_find?_eq_some ht, selected_mayHold hc (List.find?_some ht)⟩)
        have key : t.capture.isRun = true → ∃ b es ks, cap = .range b es ks ∧
            t.fits σ v (evalAll σ v E.st) E.st.tyOf (.range b es ks) = true := by
          intro hrun
          unfold RefTarget.given at h5
          rw [ite_eq_left hrun] at h5
          split at h5
          · next b es ks _ =>
            split at h5
            · next hf =>
              cases h5
              exact ⟨b, es, ks, rfl, hf⟩
            · cases h5
          · cases h5
        split at h2
        · next mode l u hcapt hproj =>
          cases h2
          obtain ⟨b, es, ks, he, hf⟩ := key ((congrArg Capture.isRun hcapt).trans rfl)
          refine ⟨b, es, ks, he, _, List.mem_flatten.2 ⟨_, hm, List.mem_singleton_self _⟩, ?_⟩
          intro i p hp
          simp only [RefTarget.fits, hcapt] at hf
          replace hf := (Bool.and_eq_true_iff.1 hf).2
          split at hf
          · next l' u' hlo hu =>
            obtain ⟨hf, hall⟩ := Bool.and_eq_true_iff.1 hf
            have hl := List.all_eq_true.1 hall p (List.mem_of_getElem? hp)
            obtain ⟨h6, h7, h8⟩ := of_decide_eq_true hf
            have h9 := congrArg (fun xs => xs[i]?) h8
            simp only [List.getElem?_map, hp, Option.map_some] at h9
            obtain ⟨m, hm', h10⟩ := Option.map_eq_some_iff.1 h9.symm
            obtain ⟨b0, tt, qp, cty, hb, ht', rfl, hafter⟩ := slotAt_spec hproj h10.symm
            obtain ⟨h11, h12⟩ := offsets_at hm'
            rw [hb, ht'] at hl
            refine ⟨b0, tt, qp, cty, m, hb, ht', rfl, hafter, fun s hs => ?_, (by intro bad; cases bad), (by intro _ bad; cases bad), led_spec B.laws hproj hl hafter⟩
            obtain rfl := Option.some.inj hs
            exact B.interval_span hlo hu h6 h7 h11 h12
          · cases hf
        · next mode l u r hcapt hproj =>
          split at h2
          · next us'' h3 =>
            cases h2
            obtain ⟨b, es, ks, he, hf⟩ := key ((congrArg Capture.isRun hcapt).trans rfl)
            simp only [RefTarget.fits, hcapt] at hf
            split at hf
            · next b' es' ks' l' u' hr hl hu =>
              obtain ⟨_, h6, h7, _, h8⟩ := of_decide_eq_true hf
              obtain ⟨b1, es1, ks1, he1, w, hw, hheld⟩ := B.runs_held hc n r h3 hr
              cases he1
              refine ⟨b, es, ks, he, _, List.mem_flatten.2 ⟨_, hm, List.mem_map.2 ⟨w, hw, rfl⟩⟩, ?_⟩
              intro i p hp
              rw [h8, List.getElem?_take] at hp
              split at hp
              · next hi =>
                rw [List.getElem?_drop] at hp
                obtain ⟨b0, tt, qp, cty, m, h9, h10, h11, h12, h13, _, _, hlead⟩ := hheld _ p hp
                refine ⟨b0, tt, qp, cty, m, h9, h10, h11, h12, fun s hs => ?_, (by intro bad; cases bad), (by intro _ bad; cases bad), hlead⟩
                obtain ⟨⟨lo, top⟩, hspan, rfl⟩ := Option.map_eq_some_iff.1 hs
                have h13 := (h13 _ hspan).1
                dsimp only at h13
                refine ⟨?_, ?_⟩
                · have e1 : Int.ofNat l'.toNat = l' := Int.toNat_of_nonneg h6
                  have e2 : Int.ofNat (l'.toNat + i) = Int.ofNat l'.toNat + Int.ofNat i := rfl
                  show Int.ofNat m = ZBound.val _ _ (lo.plus l) + Int.ofNat i
                  rw [val_plus, B.index hl, h13, e2, e1]
                  omega
                · have e1 : Int.ofNat l'.toNat = l' := Int.toNat_of_nonneg h6
                  have e2 : Int.ofNat (l'.toNat + i) = Int.ofNat l'.toNat + Int.ofNat i := rfl
                  have e3 : Int.ofNat (u'.toNat - l'.toNat) = u' - l' := by
                    have h14 : (Int.ofNat u'.toNat) = u' := Int.toNat_of_nonneg (Int.le_trans h6 h7)
                    have h15 : Int.ofNat (u'.toNat - l'.toNat) = Int.ofNat u'.toNat - Int.ofNat l'.toNat :=
                      Int.ofNat_sub (by omega)
                    rw [h15, h14, e1]
                  have e4 : Int.ofNat i < Int.ofNat (u'.toNat - l'.toNat) := Int.ofNat_lt.2 hi
                  show Int.ofNat m < ZBound.val _ _ (lo.plus u)
                  rw [val_plus, B.index hu, h13, e2, e1]
                  rw [e3] at e4
                  omega
              · cases hp
            · next hr _ _ =>
              obtain ⟨_, _, _, he1, _⟩ := B.runs_held hc n r h3 hr
              cases he1
            · cases hf
          · next hnone =>
            obtain ⟨bs, hbs, h2⟩ := Option.bind_eq_some_iff.1 h2
            obtain ⟨b, es, ks, he, hf⟩ := key ((congrArg Capture.isRun hcapt).trans rfl)
            simp only [RefTarget.fits, hcapt] at hf
            split at hf
            · next hr _ _ =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he1⟩ := B.bases_held hc n r hbs hr
              cases he1
            · next p ms l' u' hr hl hu =>
              obtain ⟨_, h6, h7, h8⟩ := of_decide_eq_true hf
              obtain ⟨t0, ht0, b0, w, tt, q, el, ks0, hb, htt, hcon, hw, he1⟩ := B.bases_held hc n r hbs hr
              obtain ⟨hpt, hafter⟩ := afterPath_walk B.laws t0.path w tt q el hw
              obtain ⟨u0, hu0, h9⟩ := opt_mapM_of h2 t0 ht0
              obtain ⟨hslots, h9⟩ := of_ite_some h9
              cases h9
              rw [htt, Option.bind_some, hpt, Option.any_some, beq_iff_eq] at hslots
              refine ⟨b, es, ks, he, _, List.mem_flatten.2 ⟨_, hm, hu0⟩, ?_⟩
              intro i x hx
              rw [h8, List.getElem?_map] at hx
              obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.1 hx
              obtain ⟨h11, h12⟩ := offsets_at hm'
              cases he1
              refine ⟨b0, tt, q ++ [Layout.slots, m], el, m, hb, htt, ?_, ?_, fun s hs => ?_, (by intro bad; cases bad), (by intro _ bad; cases bad), .inr ⟨w, q, hcon, hw, by simp [hslots]⟩⟩
              · show (⟨b0.root, b0.path ++ q ++ [Layout.slots, m]⟩ : Place) = _
                rw [List.append_assoc]
              · rw [hafter, hslots]
                rfl
              · obtain rfl := Option.some.inj hs
                exact B.interval_span hl hu h6 h7 h11 h12
            · cases hf
        · next k hcapt hproj =>
          cases h2
          obtain ⟨b, es, ks, he, hf⟩ := key ((congrArg Capture.isRun hcapt).trans rfl)
          refine ⟨b, es, ks, he, _, List.mem_flatten.2 ⟨_, hm, List.mem_singleton_self _⟩, ?_⟩
          intro i p hp
          simp only [RefTarget.fits, hcapt] at hf
          replace hf := (Bool.and_eq_true_iff.1 hf).2
          split at hf
          · next tc base z cells type index =>
            obtain ⟨data, all⟩ := Bool.and_eq_true_iff.1 hf
            obtain ⟨_, bound, slots⟩ := of_decide_eq_true data
            have hl := List.all_eq_true.1 all p (List.mem_of_getElem? hp)
            have atSlot := congrArg (fun xs => xs[i]?) slots
            simp only [List.getElem?_map, hp, Option.map_some] at atSlot
            obtain ⟨m, hm', eq⟩ := Option.map_eq_some_iff.1 atSlot.symm
            obtain ⟨b0, tt, qp, cty, hb, ht, rfl, after⟩ := slotAt_spec hproj eq.symm
            rw [hb, ht] at hl
            refine ⟨b0, tt, qp, cty, m, hb, ht, rfl, after, fun s hs => ?_, (by intro bad; cases bad), (by intro _ bad; cases bad), led_spec B.laws hproj hl after⟩
            change (if pages then E.pageSpan t k else none) = some s at hs
            split at hs
            case isFalse => cases hs
            unfold Env.pageSpan at hs
            rw [cells, type] at hs
            cases lit : E.st.litIndex k with
            | none => rw [lit] at hs; cases hs
            | some value =>
              rw [lit] at hs
              have ix := Growing.LitIn.index B.wf v (Growing.litIndex_in E.st) _ _ lit
              rw [index] at ix
              cases ix
              simp only [Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at hs
              subst s
              obtain ⟨eqm, lt⟩ := offsets_at hm'
              simp only [ZBound.val, List.foldr_nil, lenVal, Int.zero_add]
              constructor
              · rw [eqm, Nat.add_comm i]; rfl
              · exact Int.ofNat_lt.2 (Nat.lt_of_lt_of_le lt (Nat.add_le_add_left bound _))
          · cases hf
        · next hcapt hproj =>
          cases h2
          obtain ⟨b, es, ks, he, hf⟩ := key ((congrArg Capture.isRun hcapt).trans rfl)
          refine ⟨b, es, ks, he, _, List.mem_flatten.2 ⟨_, hm, List.mem_singleton_self _⟩, ?_⟩
          intro i p hp
          simp only [RefTarget.fits, hcapt] at hf
          replace hf := (Bool.and_eq_true_iff.1 hf).2
          obtain ⟨data, all⟩ := Bool.and_eq_true_iff.1 hf
          have hl := List.all_eq_true.1 all p (List.mem_of_getElem? hp)
          have atSlot := congrArg (fun xs => xs[i]?) (of_decide_eq_true data)
          simp only [List.getElem?_map, hp, Option.map_some] at atSlot
          obtain ⟨m, hm', eq⟩ := Option.map_eq_some_iff.1 atSlot.symm
          obtain ⟨b0, tt, qp, cty, hb, ht, rfl, after⟩ := slotAt_spec hproj eq.symm
          rw [hb, ht] at hl
          exact ⟨b0, tt, qp, cty, m, hb, ht, rfl, after, (fun s hs => by
            cases (show (none : Option (ZBound × ZBound)) = some s from hs)),
            fun _ => (offsets_at hm').1, (by intro _ bad; cases bad), led_spec B.laws hproj hl after⟩
        · next k hcapt hproj =>
          cases h2
          obtain ⟨b, es, ks, he, hf⟩ := key ((congrArg Capture.isRun hcapt).trans rfl)
          refine ⟨b, es, ks, he, _, List.mem_flatten.2 ⟨_, hm, List.mem_singleton_self _⟩, ?_⟩
          intro i p hp
          simp only [RefTarget.fits, hcapt] at hf
          replace hf := (Bool.and_eq_true_iff.1 hf).2
          obtain ⟨data, all⟩ := Bool.and_eq_true_iff.1 hf
          obtain ⟨slot, hl⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 all p (List.mem_of_getElem? hp))
          obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.1 slot
          obtain ⟨b0, tt, qp, cty, hb, ht, rfl, after⟩ := slotAt_spec hproj hm'
          rw [hb, ht] at hl
          refine ⟨b0, tt, qp, cty, m, hb, ht, rfl, after, (fun s hs => by
            cases (show (none : Option (ZBound × ZBound)) = some s from hs)),
            (by intro bad; cases bad), ?_, led_spec B.laws hproj hl after⟩
          intro j hj
          change (if t.ownedRoot ∧ t.path = [] then (E.st.litIndex k).map Int.toNat else none) = some j at hj
          split at hj
          case isFalse => cases hj
          next own =>
          obtain ⟨z, lit, rfl⟩ := Option.map_eq_some_iff.1 hj
          have ix := Growing.LitIn.index B.wf v (Growing.litIndex_in E.st) _ _ lit
          rw [ite_eq_left own] at data
          split at data
          · next tc ty w value hc hty hw hz =>
            rw [ht] at hty
            rw [ix] at hz
            cases hty
            cases hz
            obtain ⟨⟨l, u⟩, ext, shape⟩ := (Option.any_eq_true _ _).1 data
            have pos := congrArg (fun xs => xs[i]?) (of_decide_eq_true shape)
            simp only [List.getElem?_map, hp, Option.map_some, hm'] at pos
            obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.1 pos.symm
            cases eq
            obtain ⟨e, lt⟩ := offsets_at ha
            exact ⟨tc, w, l, u, hc, hw, ext, by omega, lt⟩
          · cases data
        · cases h2
      · cases h5
    · cases h

theorem runWrite_region {name old before : String} {src : RangeSource} {row : RowRegion} {ty : σ.Ty}
    {w : String × RangeSource × Option String × SPath}
    (h : runWrite (⟨name, .ver (.region old before src row), ty⟩ : SNode σ) = some w) :
    w = (old, src, none, []) ∨ ∃ x rest sel suffix, row = ⟨.index x :: rest, sel, suffix⟩ ∧
      w = (old, src, some x, rowSteps ⟨rest, sel, suffix⟩) := by
  obtain ⟨path, sel, suffix⟩ := row
  cases path with
  | nil =>
    cases h
    exact .inl rfl
  | cons s rest =>
    cases s with
    | index x =>
      cases h
      exact .inr ⟨x, rest, sel, suffix, rfl, rfl⟩
    | field f =>
      cases h
      exact .inl rfl
    | payload u f =>
      cases h
      exact .inl rfl

/-- The version a write or a call through a range makes is the older one with
parts replaced that lie at the places found for the step. -/
theorem Base.run_changed (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {k : String × List Zone} (hk : E.runZones c n = some k) {w : Owned} (hw : contentValue (evalAll σ v E.st) n.name = some w) :
    ∃ o, contentValue (evalAll σ v E.st) k.1 = some o ∧ Changed (fun p => ∃ z ∈ k.2, ∀ w,
      Hit σ o w n.ty (z.steps.map (·.sem (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))))
        (z.wordAt (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))) false p) o w := by
  unfold Env.runZones at hk
  obtain ⟨wr, hwrite, hk⟩ := Option.bind_eq_some_iff.1 hk
  split at hk
  · next hsrc =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hsrc
    obtain ⟨⟨hproj, _⟩, _⟩ := hsrc
    obtain ⟨us, hus, hk⟩ := Option.bind_eq_some_iff.1 hk
    split at hk
    · next hall =>
      cases hk
      have hidx : ∀ x m, contentIndex (evalAll σ v E.st) x = some m → E.mem v (evalAll σ v E.st) x [] = m :=
        fun _ _ h => B.index h
      -- a part below an element of the run
      have part : ∀ {es : List Place} {u : RunAt}, u ∈ us → RunHeld E v u es → ∀ {i : Nat} {p : Place} (r : Path),
          es[i]? = some p → (∀ x, wr.2.2.1 = some x → Int.ofNat i = E.mem v (evalAll σ v E.st) x []) →
          (∀ e, ((E.st.tyOf wr.2.1.ref).bind σ.referent).bind σ.element = some e → ∀ t e',
            fieldsAt σ e (fieldSteps wr.2.2.2) = some (t, e') → t <+: r) →
          ∃ b qp, v.place wr.2.1.root = some b ∧ p = ⟨b.root, b.path ++ qp⟩ ∧
            ∃ z ∈ us.map (fun u => u.zone σ (E.ledTo c n.ty u wr.1) n.ty
              (((E.st.tyOf wr.2.1.ref).bind σ.referent).bind σ.element) wr.2.2.1 wr.2.2.2), ∀ o w,
              contentValue (evalAll σ v E.st) wr.1 = some o →
              Hit σ o w n.ty (z.steps.map (·.sem (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))))
                (z.wordAt (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))) false (qp ++ r) := by
        intro es u hu hheld i p r hp hoff hr
        obtain ⟨b, ty, qp, cty, m, hb, hty, he, hafter, hspan, _, _, hled⟩ := hheld i p hp
        have h1 := List.all_eq_true.1 hall u hu
        rw [Bool.and_eq_true, beq_iff_eq] at h1
        have hty' := named_ty B.laws h1.2
        rw [hty] at hty'
        cases hty'
        refine ⟨b, qp, by rw [← h1.1]; exact hb, he, _, List.mem_map.2 ⟨u, hu, rfl⟩, fun o w ho => ?_⟩
        exact run_hit B.laws hidx hafter hspan (Int.natCast_nonneg i) hoff hr o w (B.run_led hc hty ho hled)
      obtain ⟨name, kind, ty⟩ := n
      cases kind with
      | val _ => cases hwrite
      | ver u =>
        have h3 := B.ver_content hn hw
        cases u with
        | region old before src row =>
          have h4 := runWrite_region hwrite
          obtain ⟨old', src', k', more⟩ := wr
          dsimp only at hproj hus hall part ⊢
          have h5 : old' = old ∧ src' = src := by
            rcases h4 with h4 | ⟨_, _, _, _, _, h4⟩ <;> cases h4 <;> exact ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := h5
          have h3 : src'.applyRegion σ row (row.positions.map fun x => (x, contentIndex (evalAll σ v E.st) x))
              (v.place src'.root) (src'.projection.bind (contentIn (evalAll σ v E.st)))
              (contentIn (evalAll σ v E.st) src'.ref) (E.st.tyOf src'.ref) (contentValue (evalAll σ v E.st) before)
              (contentValue (evalAll σ v E.st) old') (v.own name) = some (.owned w) := (region_taken h3).2
          obtain ⟨cap, rty, u, tgt, ps, hcap, hrty, hu, htgt, hps⟩ := CallWrites.applyRegion_some h3
          rw [CallWrites.applyRegion_eq _ _ hcap hrty hu htgt hps] at h3
          obtain ⟨b1, es, ks, rfl, ru, hru, hheld⟩ := B.runs_held hc _ _ hus hcap
          cases hown : ownedOf (v.own name) with
          | none =>
            rw [hown, Option.elim_none] at h3
            rw [h3] at hown
            cases hown
          | some post =>
            rw [hown, Option.elim_some] at h3
            obtain ⟨out, hout, he⟩ := rel_map_some h3
            cases he
            obtain ⟨o, ho, hout⟩ := rel_bind_some hout
            refine ⟨o, ho, fold_changed ps o _ (fun x0 hx => ?_) hout⟩
            unfold RowRegion.places at hps
            dsimp only at hps
            obtain ⟨_, _, hps⟩ := rel_bind_some hps
            obtain ⟨pt, hpt, hx'⟩ := mapM_mem hps _ hx
            obtain ⟨hpt, hsup⟩ := List.mem_filter.1 hpt
            have hsup : pt.support = false := by simpa using hsup
            cases hpath : pt.path with
            | nil =>
              unfold physicalObservation at hx'
              rw [hpath] at hx'
              cases hx'
            | cons i r =>
              unfold physicalObservation at hx'
              rw [hpath] at hx'
              obtain ⟨p, hp, hx'⟩ := Option.map_eq_some_iff.1 hx'
              have hat : (∀ x, k' = some x → Int.ofNat i = E.mem v (evalAll σ v E.st) x []) ∧
                  ∀ e, ((E.st.tyOf src'.ref).bind σ.referent).bind σ.element = some e → ∀ t e',
                    fieldsAt σ e (fieldSteps more) = some (t, e') → t <+: r := by
                rcases h4 with h4 | ⟨x, rest, sel, suffix, hrow, h4⟩
                · cases h4
                  refine ⟨fun x hx => (by cases hx), fun e _ t e' ht => ?_⟩
                  cases ht
                  exact List.nil_prefix
                · cases h4
                  subst hrow
                  have key : ∀ (idx : String → Option Int) (ev : Term → Option Int),
                      pt ∈ observePath σ idx ((⟨.index x :: rest, sel, suffix⟩ : RowRegion).region ev) [] rty (some tgt)
                        true → (∀ z, ev (.name x) = some z → contentIndex (evalAll σ v E.st) x = some z) →
                      (∀ y, some x = some y → Int.ofNat i = E.mem v (evalAll σ v E.st) y []) ∧
                        ∀ e, ((E.st.tyOf src'.ref).bind σ.referent).bind σ.element = some e → ∀ t e',
                          fieldsAt σ e (fieldSteps (rowSteps ⟨rest, sel, suffix⟩)) = some (t, e') → t <+: r := by
                    intro idx ev hpt hev
                    have hreg : (⟨.index x :: rest, sel, suffix⟩ : RowRegion).region ev =
                        (((ev (.name x)).map ObservationStep.index).getD .missing) ::
                          (⟨rest, sel, suffix⟩ : RowRegion).region ev := rfl
                    rw [hreg] at hpt
                    cases hz : ev (.name x) with
                    | none =>
                      rw [hz] at hpt
                      have h7 : pt.path = [] := by
                        simp only [Option.map_none, Option.getD_none, observePath, List.mem_singleton] at hpt
                        rw [hpt]
                      rw [h7] at hpath
                      cases hpath
                    | some z =>
                      rw [hz] at hpt
                      have hpt : pt ∈ observePath σ idx (.index z :: (⟨rest, sel, suffix⟩ : RowRegion).region ev) [] rty
                        (some tgt) true := hpt
                      obtain ⟨e1, w1, he1, hz0, hpt⟩ := projected_index hpt hsup
                      have h7 := hev z hz
                      have h8 : [z.toNat] <+: pt.path := Writes.observe_prefix _ _ _ _ _ pt hpt
                      rw [hpath, List.cons_prefix_cons] at h8
                      refine ⟨fun y hy => ?_, fun e he t e' ht => ?_⟩
                      · cases hy
                        rw [hidx x z h7, ← h8.1]
                        exact Int.toNat_of_nonneg hz0
                      · rw [hrty, Option.bind_some, he1] at he
                        cases he
                        obtain ⟨m, hm⟩ := region_fields ev ⟨rest, sel, suffix⟩
                        rw [hm] at hpt
                        have h9 : z.toNat :: t <+: pt.path :=
                          observe_fields _ m _ [z.toNat] e1 e' t w1 ht pt hpt hsup
                        rw [hpath, List.cons_prefix_cons] at h9
                        exact h9.2
                  unfold RowRegion.parts at hpt
                  dsimp only at hpt
                  refine key _ _ hpt fun z hz => ?_
                  exact lookup_mapped (g := contentIndex (evalAll σ v E.st)) hz
              obtain ⟨b, qp, hb, hpe, z, hz, hhit⟩ := part hru hheld r hp hat.1 hat.2
              refine ⟨qp ++ r, ?_, z, hz, fun w => hhit o w ho⟩
              have hxe : x0 = ⟨b.root, b.path ++ (qp ++ r)⟩ := by
                rw [← hx', hpe]
                show (⟨b.root, b.path ++ qp ++ r⟩ : Place) = _
                rw [List.append_assoc]
              rw [hxe]
              rw [hb]
              exact versionPath_plain hproj b _ _
        | slots old src path wk =>
          cases path with
          | nil => cases hwrite
          | cons s rest =>
            cases s with
            | field f => cases hwrite
            | payload u f => cases hwrite
            | index x =>
              cases hwrite
              dsimp only at hproj hus hall part ⊢
              simp only [nodeContent] at h3
              obtain ⟨_, h3⟩ := of_ite_some h3
              obtain ⟨o, ho, h3⟩ := rel_bind_some h3
              obtain ⟨⟨pl, q⟩, hq, h3⟩ := rel_bind_some h3
              dsimp only at h3
              refine ⟨o, ho, ?_⟩
              cases hcap : contentIn (evalAll σ v E.st) src.ref with
              | none =>
                rw [hcap] at hq
                exact (element_none (show src.elementAddress σ (contentIndex (evalAll σ v E.st)) (v.place src.root)
                  (src.projection.bind (contentIn (evalAll σ v E.st))) none (E.st.tyOf src.ref) (some o)
                  (.index x :: rest) = some (pl, q) from hq)).elim
              | some cap =>
                obtain ⟨b1, es, ks, rfl, ru, hru, hheld⟩ := B.runs_held hc _ _ hus hcap
                rw [hcap] at hq
                obtain ⟨z, p, q1, el, r, hz, hz0, hd, hq1, hel, rfl, _, _, hr⟩ := element_at (show
                  src.elementAddress σ (contentIndex (evalAll σ v E.st)) (v.place src.root)
                    (src.projection.bind (contentIn (evalAll σ v E.st))) (some (.range b1 es ks)) (E.st.tyOf src.ref)
                    (some o) (.index x :: rest) = some (pl, q) from hq)
                obtain ⟨p', hp, hpe⟩ := Option.map_eq_some_iff.1
                  (show (es[z.toNat]?).map Sum.inl = some (Sum.inl p) from hd)
                cases hpe
                obtain ⟨b, qp, hb, hpe, z', hz', hhit⟩ := part hru hheld r hp (fun y hy => by
                  cases hy
                  rw [hidx x z hz]
                  exact Int.toNat_of_nonneg hz0) (fun e he t e' ht => by
                    rw [hel] at he
                    cases he
                    exact hr t e' ht)
                have h9 : qp = q1 := by
                  rw [hb, hpe, versionPath_plain hproj] at hq1
                  exact Option.some.inj hq1
                subst h9
                have hne : qp ++ r ≠ [] := by
                  intro he
                  have h10 := (List.append_eq_nil_iff.1 he).1
                  obtain ⟨b', ty', qp', cty, m, hb', _, he', hafter, _⟩ := hheld _ _ hp
                  have h11 := List.all_eq_true.1 hall ru hru
                  rw [Bool.and_eq_true, beq_iff_eq] at h11
                  rw [h11.1, hb] at hb'
                  cases hb'
                  rw [hpe] at he'
                  have h12 : qp = qp' := List.append_cancel_left (congrArg Place.path he')
                  rw [← h12, h10] at hafter
                  have h13 := after_nil _ _ _ _ hafter
                  simp at h13
                have h10 : ¬ (qp ++ r).isEmpty = true := fun he => hne (List.isEmpty_iff.1 he)
                rw [ite_eq_right h10] at h3
                obtain ⟨out, hout, he⟩ := rel_map_some h3
                cases he
                replace hout := (writeAt_some hout).2
                exact .set ⟨z', hz', fun w => hhit o w ho⟩ hne hout (.refl _)
        | _ => cases hwrite
    · cases hk
  · cases hk

/-- A value `Env.holdsValue` finds has a content. -/
theorem Base.holds_value (B : Base E v entry now hist) {y : String} (h : E.holdsValue y = true) :
    ∃ w, contentValue (evalAll σ v E.st) y = some w := by
  unfold Env.holdsValue at h
  split at h
  · next name sv ty hnode =>
    obtain ⟨hn, hname⟩ := node?_mem hnode
    have hname : name = y := hname
    subst hname
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨w, hw, _⟩ := B.typed name (by simpa using h) _ hnode ⟨sv, rfl⟩
      exact ⟨w, hw⟩
    · exact B.made name (by simpa using h)
    · rw [Bool.and_eq_true] at h
      obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1 (B.valued_content (c := []) rfl hn (sv := sv) rfl h.1)
      have hh1 : frameHeld σ (evalAll σ v E.st) ⟨name, .val sv, ty⟩ = some h0 := by
        unfold frameHeld
        rw [hh0]
      obtain ⟨w, rfl⟩ := owned_of_default h.2 (B.held_inRange hn (sv := sv) rfl hh1)
      exact ⟨w, Growing.contentValue_of hh0⟩
  · cases h

/-- A write through a range that puts a value changes places no deeper than the
value lies. -/
theorem runPut_zones {n : SNode σ} {k : String × List Zone} (hk : E.runZones [] n = some k) {y : String} {d : Nat}
    (hput : E.runPut n = some (y, d)) : ∀ z ∈ k.2, z.word = none ∧ z.steps.length ≤ d := by
  obtain ⟨name, kind, ty⟩ := n
  unfold Env.runPut at hput
  dsimp only at hput
  split at hput
  · next old src x rest y' =>
    obtain ⟨us, hus, hput⟩ := Option.bind_eq_some_iff.1 hput
    obtain ⟨u0, _, hput⟩ := Option.bind_eq_some_iff.1 hput
    split at hput
    · next hc =>
      cases hput
      rw [Bool.and_eq_true] at hc
      unfold Env.runZones runWrite at hk
      simp only [Option.bind_some] at hk
      split at hk
      · rw [hus, Option.bind_some] at hk
        split at hk
        · cases hk
          intro z hz
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
          have h1 := List.all_eq_true.1 hc.2 u hu
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          refine ⟨rfl, Nat.le_trans (zone_length u ty _ _ rest) ?_⟩
          omega
        · cases hk
      · cases hk
    · cases hput
  · cases hput

/-- Along a path, and each that shares the steps to the place written, a
version a write through a range makes holds the older one's integers, or along
each those of the value written. -/
theorem Base.run_put (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {k : String × List Zone}
    (hk : E.runZones [] n = some k) (hs : SlotsBeside σ n.ty) (hty : E.st.tyOf k.1 = some n.ty) {y : String} {d : Nat}
    (hput : E.runPut n = some (y, d)) {w : Owned} (hw : contentValue (evalAll σ v E.st) n.name = some w)
    (q : List PathVal) :
    (∀ r : List PathVal, r.take d = q.take d →
        E.mem v (evalAll σ v E.st) n.name r = E.mem v (evalAll σ v E.st) k.1 r) ∨
      ∀ r : List PathVal, r.take d = q.take d →
        E.mem v (evalAll σ v E.st) n.name r = E.mem v (evalAll σ v E.st) y (r.drop d) := by
  obtain ⟨name, kind, ty⟩ := n
  unfold Env.runPut at hput
  dsimp only at hput
  split at hput
  · next old src x rest y' =>
    obtain ⟨us, hus, hput⟩ := Option.bind_eq_some_iff.1 hput
    obtain ⟨u0, _, hput⟩ := Option.bind_eq_some_iff.1 hput
    split at hput
    · next hc =>
      cases hput
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hrest, hy⟩, hall⟩ := hc
      obtain ⟨yv, hyv⟩ := B.holds_value hy
      have hk' : k.1 = old ∧ src.projection = none ∧ us.all (fun u => u.root == src.root &&
          (E.st.tyOf u.ver).any (σ.sameTy ty)) = true := by
        unfold Env.runZones runWrite at hk
        simp only [Option.bind_some] at hk
        split at hk
        · next hc =>
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          rw [hus, Option.bind_some] at hk
          split at hk
          · next ha =>
            cases hk
            exact ⟨rfl, hc.1.1, ha⟩
          · cases hk
        · cases hk
      obtain ⟨hold, hproj, hroots⟩ := hk'
      have h3 := B.ver_content hn hw
      simp only [nodeContent] at h3
      obtain ⟨_, h3⟩ := of_ite_some h3
      obtain ⟨o, ho, h3⟩ := rel_bind_some h3
      obtain ⟨⟨pl, q1⟩, hq, h3⟩ := rel_bind_some h3
      dsimp only at h3
      cases hcap : contentIn (evalAll σ v E.st) src.ref with
      | none =>
        rw [hcap] at hq
        exact (element_none (show src.elementAddress σ (contentIndex (evalAll σ v E.st)) (v.place src.root)
          (src.projection.bind (contentIn (evalAll σ v E.st))) none (E.st.tyOf src.ref) (some o)
          (.index x :: rest) = some (pl, q1) from hq)).elim
      | some cap =>
        obtain ⟨b1, es, ks, rfl, u, hu, hheld⟩ := B.runs_held (c := []) rfl _ _ hus hcap
        rw [hcap] at hq
        obtain ⟨z, p, q2, el, r, _, _, hd, hq2, hel, rfl, _, ⟨child, t, hwalk⟩, _⟩ := element_at (show
          src.elementAddress σ (contentIndex (evalAll σ v E.st)) (v.place src.root)
            (src.projection.bind (contentIn (evalAll σ v E.st))) (some (.range b1 es ks)) (E.st.tyOf src.ref)
            (some o) (.index x :: rest) = some (pl, q1) from hq)
        obtain ⟨p', hp, hpe⟩ := Option.map_eq_some_iff.1
          (show (es[z.toNat]?).map Sum.inl = some (Sum.inl p) from hd)
        cases hpe
        obtain ⟨b, ty', qp, cty, m, hb, hty', hpp, hafter, _⟩ := hheld _ _ hp
        have h4 := List.all_eq_true.1 hroots u hu
        rw [Bool.and_eq_true, beq_iff_eq] at h4
        have h5 := named_ty B.laws h4.2
        rw [hty'] at h5
        cases h5
        have h6 : qp = q2 := by
          rw [← h4.1, hb, hpp, versionPath_plain hproj] at hq2
          exact Option.some.inj hq2
        subst h6
        have h7 := List.all_eq_true.1 hall u hu
        simp only [Bool.and_eq_true, beq_iff_eq] at h7
        obtain ⟨⟨hlen, hplain⟩, h8⟩ := h7
        rw [hel, Option.any_some, Bool.and_eq_true] at h8
        obtain ⟨h9, h10⟩ := h8
        -- the place lies along the run's path, at a slot, and along the fields
        have hr := walk_below rest child el t r hrest hwalk
        have hpath := walk_ty rest child el t r hwalk
        rw [hpath, Option.any_some] at h10
        have hyt := named_ty B.laws h10
        have hafter' := after_append r _ _ _ _ _ hafter
        have hcty : pathTy σ ty u.path = some cty := after_ty u.path ty _ hafter
        rw [hcty, Option.bind_some] at h9
        cases hce : σ.element cty with
        | none => rw [hce] at h9; cases h9
        | some e =>
          rw [hce, Option.any_some] at h9
          have h11 := B.laws.same_ty _ _ h9
          subst h11
          have h12 := after_below (PartBelow.slot (k := m) hce hr) u.path ty _ hplain hafter'
          have hne : qp ++ r ≠ [] := by
            intro he
            have h13 := after_nil _ _ _ _ (he ▸ hafter')
            simp at h13
          have h14 : ¬ (qp ++ r).isEmpty = true := fun he => hne (List.isEmpty_iff.1 he)
          rw [ite_eq_right h14] at h3
          obtain ⟨out, hout, he⟩ := rel_map_some h3
          cases he
          replace hout := (writeAt_some hout).2
          rw [hyv] at hout
          rw [hold] at hty ⊢
          have hd : u0.path.length + 1 + rest.length = u.path.length + (rest.length + 1) := by omega
          rw [hd]
          rcases below_or (L := E.labels) B.laws hs h12 hne hout q with h15 | h15
          · refine .inl fun s hs' => ?_
            rw [B.mem_content hn hw, B.mem_named ho hty]
            exact h15 s hs'
          · refine .inr fun s hs' => ?_
            rw [B.mem_content hn hw, B.mem_named hyv hyt]
            exact h15 s hs'
    · cases hput
  · cases hput

/-! ### What a write or a call through a reference a loop rebinds keeps -/

/-- What a reference holds lies along the target's path: at its end for a plain
target, in a slot there for a run of a type with elements. -/
def HeadHeld (E : Env σ) (v : SValuation) (t : RefTarget) (cap : Held) : Prop :=
  (t.capture = .plain → ∃ p ks, cap = .ref p ks) ∧
  ∀ p ∈ heldPlaces cap, ∃ b ty qp el r, v.place t.root = some b ∧ E.st.tyOf t.ver = some ty ∧
    p = ⟨b.root, b.path ++ qp⟩ ∧ afterPath σ (contentIndex (evalAll σ v E.st)) ty t.path qp = some (el, r) ∧
    (t.capture = .plain → r = []) ∧
    (t.capture.isRun = true → (σ.element el).isSome = true → (slotUnder σ el r).isSome = true)

/-- What a target gives its reference lies where its path leads. -/
theorem Base.given_held (B : Base E v entry now hist) {t : RefTarget} (hproj : t.projection = none)
    (hkind : t.capture = .plain ∨ t.capture.isSaved = true) {name : String} {cap : Held}
    (h : t.given σ v (evalAll σ v E.st) E.st.tyOf name = some cap) : HeadHeld E v t cap := by
  have leads : ∀ p, t.leadsTo σ (contentIndex (evalAll σ v E.st)) (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v E.st))) (E.st.tyOf t.ver) p = true →
      ∃ b ty qp el r, v.place t.root = some b ∧ E.st.tyOf t.ver = some ty ∧ p = ⟨b.root, b.path ++ qp⟩ ∧
        afterPath σ (contentIndex (evalAll σ v E.st)) ty t.path qp = some (el, r) ∧
        t.past σ (contentIndex (evalAll σ v E.st)) (v.place t.root)
          (t.projection.bind (contentIn (evalAll σ v E.st))) (E.st.tyOf t.ver) p = some (el, r) := by
    intro p hp
    unfold RefTarget.leadsTo at hp
    have hn : ¬ (t.projection.isSome && t.path.isEmpty) = true := by
      rw [hproj]
      simp
    rw [ite_eq_right hn] at hp
    obtain ⟨⟨el, r⟩, hq⟩ := Option.isSome_iff_exists.1 hp
    obtain ⟨b, ty, qp, h1, h2, h3, h4⟩ := past_spec hproj hq
    exact ⟨b, ty, qp, el, r, h1, h2, h3, h4, hq⟩
  cases hcap : t.capture with
  | plain =>
    obtain ⟨cond, root, ver, path, capture, projection, choice⟩ := t
    dsimp only at hproj hcap
    subst hproj hcap
    have h2 : (match v.place root, contentValue (evalAll σ v E.st) ver, E.st.tyOf ver with
        | some p, some w, some ty =>
          (walkPath σ (contentIndex (evalAll σ v E.st)) w ty path).map fun (q, _) =>
            Held.ref ⟨p.root, p.path ++ q⟩ (((v.own name).map Held.selectors).getD [])
        | _, _, _ => none) = some cap := h
    split at h2
    · next b w ty hb _ hty =>
      obtain ⟨⟨q, el⟩, hw, he⟩ := rel_map_some h2
      cases he
      refine ⟨fun _ => ⟨_, _, rfl⟩, fun p hp => ?_⟩
      cases List.mem_singleton.1 hp
      have h3 := (afterPath_walk B.laws path w ty q el hw).2 []
      rw [List.append_nil] at h3
      exact ⟨b, ty, q, el, [], hb, hty, rfl, h3, fun _ => rfl, fun hr => by cases hr⟩
    · cases h2
  | saved l =>
    have hsaved : t.capture.isSaved = true := by rw [hcap]; rfl
    have hnot : t.capture ≠ .plain := by
      rw [hcap]
      exact fun hp => by cases hp
    unfold RefTarget.given at h
    cases hmode : l.mode with
    | none =>
      have hrun : ¬ t.capture.isRun = true := by
        rw [hcap]
        simp [Capture.isRun, Capture.mode?, hmode]
      rw [ite_eq_right hrun, ite_eq_left hsaved] at h
      split at h
      · next p ks _ =>
        split at h
        · next hf =>
          cases h
          simp only [RefTarget.fits, hcap] at hf
          refine ⟨fun hp => absurd hp hnot, fun q hq => ?_⟩
          cases List.mem_singleton.1 hq
          obtain ⟨test, placed⟩ := Bool.and_eq_true_iff.1 hf
          have at_p : t.leadsTo σ (contentIndex (evalAll σ v E.st)) (v.place t.root)
              (t.projection.bind (contentIn (evalAll σ v E.st))) (E.st.tyOf t.ver) p = true := by
            simpa only [hproj, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using test
          obtain ⟨b, ty, qp, el, r, h1, h2, h3, h4, _⟩ := leads p at_p
          exact ⟨b, ty, qp, el, r, h1, h2, h3, h4, fun hp => absurd hp hnot, fun hr => absurd hr hrun⟩
        · cases h
      · cases h
    | some m =>
      have hrun : t.capture.isRun = true := by rw [hcap]; simp [Capture.isRun, Capture.mode?, hmode]
      rw [ite_eq_left hrun] at h
      split at h
      · next b0 es ks _ =>
        split at h
        · next hf =>
          cases h
          simp only [RefTarget.fits, hcap] at hf
          refine ⟨fun hp => absurd hp hnot, fun q hq => ?_⟩
          have hq' := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hf q hq)).1
          obtain ⟨b, ty, qp, el, r, h1, h2, h3, h4, h5⟩ := leads q hq'.1
          refine ⟨b, ty, qp, el, r, h1, h2, h3, h4, fun hp => absurd hp hnot, fun _ hel => ?_⟩
          have h6 := hq'.2
          unfold RefTarget.inSlot at h6
          rw [h5] at h6
          have h7 : ((σ.element el).isNone || (slotUnder σ el r).isSome) = true := h6
          rw [Bool.or_eq_true] at h7
          rcases h7 with h7 | h7
          · rw [Option.isNone_iff_eq_none] at h7
            rw [h7] at hel
            cases hel
          · exact h7
        · cases h
      · cases h
  | _ =>
    rw [hcap] at hkind
    rcases hkind with hkind | hkind <;> cases hkind

/-- What a reference a loop binds again refers to, where the condition holds and
the choice has a content: what lies along that choice's target. -/
theorem Base.head_held (B : Base E v entry now hist) {c : Cond} (hc : v.holds c = true) {ch : TargetChoice}
    (hch : choiceHolds (evalAll σ v E.st) (some ch) = true) {t : RefTarget} :
    ∀ (n : Nat) (x : String), E.headTarget c ch n x = some t → ∀ {cap : Held},
      contentIn (evalAll σ v E.st) x = some cap → HeadHeld E v t cap
  | 0, _, h, _, _ => nomatch h
  | n + 1, x, h, cap, hcap => by
    unfold Env.headTarget at h
    rw [← B.holder_content] at hcap
    split at h
    · next name j ins ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      obtain ⟨tk, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      have hj := List.find?_some h1
      rw [beq_iff_eq] at hj
      have htook := took_of_holds hc (List.mem_of_find?_eq_some h1)
      rw [hj] at htook
      rw [← hname] at hcap
      have h5 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.joined j ins), ty⟩ = some cap :=
        (Growing.node_content B.wf v hn).symm.trans hcap
      simp only [nodeContent, htook, h3] at h5
      exact B.head_held hc hch n y h4 h5
    · next name ts ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      have ht := List.find?_some h
      have hmem := List.mem_of_find?_eq_some h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at ht
      obtain ⟨⟨⟨hchoice, hcond⟩, hproj⟩, hkind⟩ := ht
      have hsel : t.selected v (evalAll σ v E.st) = true := by
        unfold RefTarget.selected
        rw [hchoice, hcond, hch]
        rfl
      rw [← hname] at hcap
      have h5 := Growing.val_content B.wf hn (sv := .summary ts) rfl hcap
      simp only [nodeContent] at h5
      split at h5
      · next t' ht' =>
        split at h5
        · next hone =>
          rw [Bool.and_eq_true] at hone
          have hsame : t' = t := by
            have h6 : (ts.filter (RefTarget.selected v (evalAll σ v E.st))).length = 1 :=
              beq_iff_eq.1 (show ((ts.filter (RefTarget.selected v (evalAll σ v E.st))).length == 1) = true from hone.1)
            obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 h6
            have h7 : t ∈ ts.filter (RefTarget.selected v (evalAll σ v E.st)) := List.mem_filter.2 ⟨hmem, hsel⟩
            have h8 : t' ∈ ts.filter (RefTarget.selected v (evalAll σ v E.st)) :=
              List.mem_filter.2 ⟨List.mem_of_find?_eq_some ht', List.find?_some ht'⟩
            rw [hu, List.mem_singleton] at h7 h8
            rw [h7, h8]
          subst hsame
          exact B.given_held hproj hkind ((sameHeld_eq hone.2).symm.trans h5)
        · cases h5
      · next hnone => exact absurd hsel (List.find?_eq_none.1 hnone t hmem)
    · cases h

/-- The version a write or a call through a reference makes is the older one with
parts replaced that lie at the places `zs`, where each part at or below a place
the reference holds, and below the fields the write starts with, lies at one. -/
theorem Base.place_changed (B : Base E v entry now hist) {m : SNode σ} (hn : m ∈ E.st.nodes)
    {wr : String × RangeSource × SPath} (hwrite : headWrite m = some wr) (hproj : wr.2.1.projection = none)
    {zs : List Zone}
    (part : ∀ {cap : Held}, contentIn (evalAll σ v E.st) wr.2.1.ref = some cap → ∀ {p : Place}, p ∈ heldPlaces cap →
      ∀ s : Path, ((∃ p ks, cap = .ref p ks) → ∀ e, (E.st.tyOf wr.2.1.ref).bind σ.referent = some e →
          ∀ u e', fieldsAt σ e (fieldSteps wr.2.2) = some (u, e') → u <+: s) →
        ∃ b qp, v.place wr.2.1.root = some b ∧ p = ⟨b.root, b.path ++ qp⟩ ∧ ∃ z' ∈ zs, ∀ o w,
          contentValue (evalAll σ v E.st) wr.1 = some o →
          Hit σ o w m.ty (z'.steps.map (·.sem (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))))
            (z'.wordAt (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))) false (qp ++ s))
    {w : Owned} (hw : contentValue (evalAll σ v E.st) m.name = some w) :
    ∃ o, contentValue (evalAll σ v E.st) wr.1 = some o ∧ Changed (fun p => ∃ z' ∈ zs, ∀ w,
      Hit σ o w m.ty (z'.steps.map (·.sem (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))))
        (z'.wordAt (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))) false p) o w := by
  obtain ⟨name, kind, ty⟩ := m
  cases kind with
  | val _ => cases hwrite
  | ver u =>
    have h3 := B.ver_content hn hw
    cases u with
    | region old before src row =>
      cases hwrite
      dsimp only at hproj part ⊢
      have h3 : src.applyRegion σ row (row.positions.map fun x => (x, contentIndex (evalAll σ v E.st) x))
          (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st)))
          (contentIn (evalAll σ v E.st) src.ref) (E.st.tyOf src.ref) (contentValue (evalAll σ v E.st) before)
          (contentValue (evalAll σ v E.st) old) (v.own name) = some (.owned w) := (region_taken h3).2
      obtain ⟨cap, rty, u, tgt, ps, hcap, hrty, hu, htgt, hps⟩ := CallWrites.applyRegion_some h3
      rw [CallWrites.applyRegion_eq _ _ hcap hrty hu htgt hps] at h3
      cases hown : ownedOf (v.own name) with
      | none =>
        rw [hown, Option.elim_none] at h3
        rw [h3] at hown
        cases hown
      | some post =>
        rw [hown, Option.elim_some] at h3
        obtain ⟨out, hout, he⟩ := rel_map_some h3
        cases he
        obtain ⟨o, ho, hout⟩ := rel_bind_some hout
        refine ⟨o, ho, fold_changed ps o _ (fun x0 hx => ?_) hout⟩
        unfold RowRegion.places at hps
        dsimp only at hps
        obtain ⟨_, _, hps⟩ := rel_bind_some hps
        obtain ⟨pt, hpt, hx'⟩ := mapM_mem hps _ hx
        obtain ⟨hpt, hsup⟩ := List.mem_filter.1 hpt
        have hsup : pt.support = false := by simpa using hsup
        have hplace : ∃ p s, p ∈ heldPlaces cap ∧ x0 = ⟨p.root, p.path ++ s⟩ ∧
            ((∃ p ks, cap = .ref p ks) → ∀ e, (E.st.tyOf src.ref).bind σ.referent = some e →
              ∀ u e', fieldsAt σ e (fieldSteps (rowSteps row)) = some (u, e') → u <+: s) := by
          cases cap with
          | owned _ => simp [physicalObservation] at hx'
          | ref p ks =>
            refine ⟨p, pt.path, List.mem_singleton_self _, (Option.some.inj hx').symm, fun _ e he u e' hf => ?_⟩
            rw [hrty] at he
            cases he
            have key : ∀ ev idx, pt ∈ observePath σ idx (row.region ev) [] rty (some tgt) false → u <+: pt.path := by
              intro ev idx hp
              obtain ⟨m, hm⟩ := region_fields ev row
              rw [hm] at hp
              exact observe_fields idx m _ [] rty e' u _ hf pt hp hsup
            exact key _ _ hpt
          | range b0 es ks =>
            cases hpath : pt.path with
            | nil =>
              unfold physicalObservation at hx'
              rw [hpath] at hx'
              cases hx'
            | cons i s =>
              unfold physicalObservation at hx'
              rw [hpath] at hx'
              obtain ⟨p, hp, hx'⟩ := Option.map_eq_some_iff.1 hx'
              refine ⟨p, s, List.mem_of_getElem? hp, hx'.symm, fun hpl => ?_⟩
              obtain ⟨p', ks', he⟩ := hpl
              cases he
        obtain ⟨p, s, hp, hxe, hs⟩ := hplace
        obtain ⟨b, qp, hb, hpe, z', hz', hhit⟩ := part hcap hp s hs
        refine ⟨qp ++ s, ?_, z', hz', fun w => hhit o w ho⟩
        rw [hxe, hpe, hb]
        show src.versionPath (some b) _ ⟨b.root, b.path ++ qp ++ s⟩ = _
        rw [List.append_assoc]
        exact versionPath_plain hproj b _ _
    | slots old src path wk =>
      cases hwrite
      dsimp only at hproj part ⊢
      simp only [nodeContent] at h3
      obtain ⟨_, h3⟩ := of_ite_some h3
      obtain ⟨o, ho, h3⟩ := rel_bind_some h3
      obtain ⟨⟨pl, q⟩, hq, h3⟩ := rel_bind_some h3
      dsimp only at h3
      refine ⟨o, ho, ?_⟩
      have hat : ∃ z' ∈ zs, ∀ w,
          Hit σ o w ty (z'.steps.map (·.sem (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))))
            (z'.wordAt (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))) false q := by
        have run : ∀ {cap : Held}, contentIn (evalAll σ v E.st) src.ref = some cap →
            src.elementAddress σ (contentIndex (evalAll σ v E.st)) (v.place src.root)
              (src.projection.bind (contentIn (evalAll σ v E.st))) (some cap) (E.st.tyOf src.ref) (some o) path =
                some (pl, q) → (∀ p ks, cap ≠ .ref p ks) → ∃ p s q1, p ∈ heldPlaces cap ∧
              src.versionPath (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) p = some q1 ∧
                q = q1 ++ s := by
          intro cap _ hq hne
          cases path with
          | nil => simp [RangeSource.elementAddress] at hq
          | cons st rest =>
            cases st with
            | field _ => simp [RangeSource.elementAddress] at hq
            | payload _ _ => simp [RangeSource.elementAddress] at hq
            | index x =>
              obtain ⟨i, p, q1, _, s, _, _, hd, hq1, _, he, _, _⟩ := element_at hq
              cases cap with
              | owned _ => cases hd
              | ref p ks => exact absurd rfl (hne p ks)
              | range b0 es ks =>
                obtain ⟨p', hp, hpe⟩ := Option.map_eq_some_iff.1
                  (show (es[i.toNat]?).map Sum.inl = some (Sum.inl p) from hd)
                cases hpe
                exact ⟨p, s, q1, List.mem_of_getElem? hp, hq1, he⟩
        cases hcap : contentIn (evalAll σ v E.st) src.ref with
        | none =>
          rw [hcap] at hq
          cases path with
          | nil => simp [RangeSource.address, RangeSource.elementAddress] at hq
          | cons st rest =>
            cases st with
            | field _ => simp [RangeSource.address, RangeSource.elementAddress] at hq
            | payload _ _ => simp [RangeSource.address, RangeSource.elementAddress] at hq
            | index x => exact (element_none (show src.elementAddress σ (contentIndex (evalAll σ v E.st))
                (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) none (E.st.tyOf src.ref)
                (some o) (.index x :: rest) = some (pl, q) from hq)).elim
        | some cap =>
          rw [hcap] at hq
          have hplace : ∃ p s q1, p ∈ heldPlaces cap ∧
              src.versionPath (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) p = some q1 ∧
                q = q1 ++ s ∧ ((∃ p ks, cap = .ref p ks) → ∀ e, (E.st.tyOf src.ref).bind σ.referent = some e →
                  ∀ u e', fieldsAt σ e (fieldSteps path) = some (u, e') → u <+: s) := by
            have run' : ∀ {cap : Held}, contentIn (evalAll σ v E.st) src.ref = some cap →
                src.elementAddress σ (contentIndex (evalAll σ v E.st)) (v.place src.root)
                  (src.projection.bind (contentIn (evalAll σ v E.st))) (some cap) (E.st.tyOf src.ref) (some o) path =
                    some (pl, q) → (∀ p ks, cap ≠ .ref p ks) → ∃ p s q1, p ∈ heldPlaces cap ∧
                  src.versionPath (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) p = some q1 ∧
                    q = q1 ++ s ∧ ((∃ p ks, cap = .ref p ks) → ∀ e, (E.st.tyOf src.ref).bind σ.referent = some e →
                      ∀ u e', fieldsAt σ e (fieldSteps path) = some (u, e') → u <+: s) := by
              intro cap hcap hq hne
              obtain ⟨p, s, q1, h4, h5, h6⟩ := run hcap hq hne
              exact ⟨p, s, q1, h4, h5, h6, fun ⟨p', ks', he⟩ => absurd he (hne p' ks')⟩
            cases cap with
            | ref p ks =>
              obtain ⟨q1, s, h4, h5, h6⟩ := place_at (show src.placeAddress σ (contentIndex (evalAll σ v E.st))
                (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) p (E.st.tyOf src.ref)
                (some o) path = some (pl, q) from hq)
              exact ⟨p, s, q1, List.mem_singleton_self _, h4, h5, fun _ e he => h6 e he⟩
            | owned x => exact run' hcap hq fun _ _ h => by cases h
            | range b0 es ks => exact run' hcap hq fun _ _ h => by cases h
          obtain ⟨p, s, q1, hp, hq1, rfl, hs⟩ := hplace
          obtain ⟨b, qp, hb, hpe, z', hz', hhit⟩ := part hcap hp s hs
          have h9 : qp = q1 := by
            rw [hb, hpe, versionPath_plain hproj] at hq1
            exact Option.some.inj hq1
          subst h9
          exact ⟨z', hz', fun w => hhit o w ho⟩
      by_cases hne : q = []
      · subst hne
        exact .whole hat (.refl _)
      · have h10 : ¬ q.isEmpty = true := fun he => hne (List.isEmpty_iff.1 he)
        rw [ite_eq_right h10] at h3
        obtain ⟨out, hout, he⟩ := rel_map_some h3
        cases he
        replace hout := (writeAt_some hout).2
        exact .set hat hne hout (.refl _)
    | _ => cases hwrite

/-- The version a write or a call through such a reference makes is the older
one with parts replaced that lie at the place found for it. -/
theorem Base.head_changed (B : Base E v entry now hist) {m : SNode σ} (hn : m ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {ch : Option TargetChoice} (hch : choiceHolds (evalAll σ v E.st) ch = true)
    {other : String} {z : Zone} (hk : E.headKept c ch m.name other = some z) :
    SlotsBeside σ m.ty ∧ (∃ x, headWrite m = some x ∧ x.1 = other) ∧
      ∀ {w : Owned}, contentValue (evalAll σ v E.st) m.name = some w →
        ∃ o, contentValue (evalAll σ v E.st) other = some o ∧ Changed (fun p => ∃ z' ∈ [z], ∀ w,
          Hit σ o w m.ty (z'.steps.map (·.sem (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))))
            (z'.wordAt (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))) false p) o w := by
  unfold Env.headKept at hk
  rw [node?_of_mem B.names hn, Option.bind_some] at hk
  obtain ⟨wr, hwrite, hk1⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨k, hchoice, hk2⟩ := Option.bind_eq_some_iff.1 hk1
  obtain ⟨t, htarget, hk3⟩ := Option.bind_eq_some_iff.1 hk2
  rw [hchoice] at hch
  split at hk3
  · next hall =>
    cases hk3
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hall
    obtain ⟨⟨⟨⟨hold, hproj⟩, hroot⟩, hty⟩, hslots⟩ := hall
    have hty := named_ty B.laws hty
    refine ⟨fun hel hnil => ?_, ⟨wr, hwrite, hold⟩, fun {w} hw => ?_⟩
    · rw [Bool.or_eq_true] at hslots
      rcases hslots with h | h
      · rw [Option.isNone_iff_eq_none] at h
        rw [h] at hel
        cases hel
      · rw [hnil] at h
        cases h
    subst hold
    have hidx : ∀ x m, contentIndex (evalAll σ v E.st) x = some m → E.mem v (evalAll σ v E.st) x [] = m :=
      fun _ _ h => B.index h
    -- a part at or below a place the reference holds
    have part : ∀ {cap : Held}, contentIn (evalAll σ v E.st) wr.2.1.ref = some cap → ∀ {p : Place},
        p ∈ heldPlaces cap → ∀ s : Path, (t.capture = .plain → ∀ e, (E.st.tyOf wr.2.1.ref).bind σ.referent = some e →
          ∀ u e', fieldsAt σ e (fieldSteps wr.2.2) = some (u, e') → u <+: s) →
        ∃ b qp, v.place wr.2.1.root = some b ∧ p = ⟨b.root, b.path ++ qp⟩ ∧
          ∃ z' ∈ [t.headZone σ m.ty ((E.st.tyOf wr.2.1.ref).bind σ.referent) wr.2.2], ∀ o w, contentValue (evalAll σ v E.st) wr.1 = some o →
            Hit σ o w m.ty (z'.steps.map (·.sem (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))))
              (z'.wordAt (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))) false (qp ++ s) := by
      intro cap hcap p hp s hs
      obtain ⟨b, ty, qp, el, r, hb, hty', he, hafter, hplain, hrun⟩ := (B.head_held hc hch _ _ htarget hcap).2 p hp
      rw [hty] at hty'
      cases hty'
      exact ⟨b, qp, by rw [← hroot]; exact hb, he, _, List.mem_singleton_self _, fun o w _ =>
        head_hit B.laws hidx hafter hplain hrun hs o w⟩
    exact B.place_changed hn hwrite hproj (fun {cap} hcap {p} hp s hs => part hcap hp s fun hpl =>
      hs ((B.head_held hc hch _ _ htarget hcap).1 hpl)) hw
  · cases hk3

/-- What a version made through a reference has of an older one, whose content it
keeps but at some places: its type, and its integers where it has no content. -/
def MadeFrom (E : Env σ) (v : SValuation) (n : SNode σ) (old : String) : Prop :=
  E.st.tyOf old = some n.ty ∧ SlotsBeside σ n.ty ∧ (contentValue (evalAll σ v E.st) n.name = none → ∀ q,
    E.mem v (evalAll σ v E.st) n.name q = E.mem v (evalAll σ v E.st) old q)

/-- Where the content a version has is an older one's but at some places. -/
def ChangedAt (E : Env σ) (v : SValuation) (n : SNode σ) (old : String) (zs : List Zone) : Prop :=
  ∀ {w : Owned}, contentValue (evalAll σ v E.st) n.name = some w →
    ∃ o, contentValue (evalAll σ v E.st) old = some o ∧ Changed (fun p => ∃ z ∈ zs, ∀ w,
      Hit σ o w n.ty (z.steps.map (·.sem (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))))
        (z.wordAt (ZBound.val E.labels (E.mem v (evalAll σ v E.st)))) false p) o w

theorem Base.made_from (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes)
    {x : String × RangeSource × SPath} (hx : headWrite n = some x) (hty : (E.st.tyOf x.1).any (σ.sameTy n.ty) = true)
    (hs : ((σ.element n.ty).isNone || !(σ.slotsPath n.ty).isEmpty) = true) : MadeFrom E v n x.1 := by
  refine ⟨named_ty B.laws hty, fun hel hnil => ?_, fun hv q => ?_⟩
  · rw [Bool.or_eq_true] at hs
    rcases hs with h | h
    · rw [Option.isNone_iff_eq_none] at h
      rw [h] at hel
      cases hel
    · rw [hnil] at h
      cases h
  · refine (congrFun (B.mem_fallback hn hv) q).trans ?_
    clear hty hs hv
    obtain ⟨name, kind, ty⟩ := n
    unfold headWrite at hx
    dsimp only at hx
    split at hx <;> cases hx <;> simp only [fallback, Env.copyOf, Option.filter_none]

theorem runWrite_head {n : SNode σ} {w : String × RangeSource × Option String × SPath} (h : runWrite n = some w) :
    ∃ y, headWrite n = some (w.1, y) := by
  obtain ⟨name, kind, ty⟩ := n
  unfold runWrite at h
  dsimp only at h
  split at h <;> cases h <;> exact ⟨_, rfl⟩

theorem Base.runZones_from (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    {k : String × List Zone} (hk : E.runZones c n = some k) : MadeFrom E v n k.1 := by
  unfold Env.runZones at hk
  obtain ⟨w, hw, hk⟩ := Option.bind_eq_some_iff.1 hk
  split at hk
  · next hc =>
    obtain ⟨_, _, hk⟩ := Option.bind_eq_some_iff.1 hk
    split at hk
    · cases hk
      simp only [Bool.and_eq_true] at hc
      obtain ⟨y, hy⟩ := runWrite_head hw
      exact B.made_from hn hy hc.1.2 hc.2
    · cases hk
  · cases hk

/-- What a reference to an element of a run, or to a part of one, refers to. -/
theorem Base.elements_held (B : Base E v entry now hist) {c : Cond} (hc : v.holds c = true) :
    ∀ (n : Nat) (x : String) {us : List (ElementAt σ)}, E.elementsOf c n x = some us →
      ∀ {cap : Held}, contentIn (evalAll σ v E.st) x = some cap →
        ∃ e ∈ us, ∃ es i p r ks el child t, RunHeld E v e.run es ∧ es[i]? = some p ∧
          Int.ofNat i = E.mem v (evalAll σ v E.st) e.index [] ∧ e.ty = some el ∧
          walkPath σ (contentIndex (evalAll σ v E.st)) child el e.below = some (r, t) ∧
          cap = .ref ⟨p.root, p.path ++ r⟩ ks
  | 0, _, _, h, _, _ => nomatch h
  | n + 1, x, us, h, cap, hcap => by
    unfold Env.elementsOf at h
    rw [← B.holder_content] at hcap
    split at h
    · next name j ins ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      rw [← hname] at hcap
      have h5 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.joined j ins), ty⟩ = some cap :=
        (Growing.node_content B.wf v hn).symm.trans hcap
      split at h
      · next y hy =>
        obtain ⟨i, h1, h2⟩ := inputTaken_holds hc hy
        simp only [nodeContent, h1, h2] at h5
        exact B.elements_held hc n y h h5
      · obtain ⟨uss, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [nodeContent] at h5
        split at h5
        · split at h5
          · next y hy =>
            obtain ⟨us', hm, h2⟩ := opt_mapM_of h1 y (List.mem_of_getElem? hy)
            obtain ⟨e, he, hr⟩ := B.elements_held hc n y h2 h5
            exact ⟨e, List.mem_flatten.2 ⟨us', hm, he⟩, hr⟩
          · cases h5
        · cases h5
    · next name ts ty hnode =>
      obtain ⟨hn, hname⟩ := node?_mem hnode
      obtain ⟨uss, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [← hname] at hcap
      have h5 := Growing.val_content B.wf hn (sv := .ref ts) rfl hcap
      simp only [nodeContent] at h5
      split at h5
      · next t ht =>
        obtain ⟨us', hm, h2⟩ := opt_mapM_of h1 t
          (List.mem_filter.2 ⟨List.mem_of_find?_eq_some ht, selected_mayHold hc (List.find?_some ht)⟩)
        split at h2
        · next r k rest hcapt hproj =>
          obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 h2
          unfold RefTarget.given at h5
          have hrun : ¬ t.capture.isRun = true := by
            rw [hcapt]
            exact Bool.false_ne_true
          have hsaved : ¬ t.capture.isSaved = true := by
            rw [hcapt]
            exact Bool.false_ne_true
          have hplain : (t.capture != .plain) = true := by
            rw [hcapt]
            rfl
          rw [ite_eq_right hrun, ite_eq_right hsaved, ite_eq_left hplain] at h5
          simp only [hcapt, Capture.source, Capture.below, hproj] at h5
          split at h5
          · next a ha =>
            obtain ⟨pl, q⟩ := a
            cases hr : contentIn (evalAll σ v E.st) r with
            | none =>
              rw [hr] at ha
              simp only [RangeSource.address] at ha
              exact (element_none ha).elim
            | some g =>
              obtain ⟨b, es, ks, rfl, u, hu, hheld⟩ := B.runs_held hc n r hrs hr
              rw [hr] at ha
              obtain ⟨z, p, _, el, tail, hz, hz0, hd, _, hel, _, hpl, ⟨child, tt, hwalk⟩, _⟩ := element_at ha
              obtain ⟨p', hp, hpe⟩ := Option.map_eq_some_iff.1
                (show (es[z.toNat]?).map Sum.inl = some (Sum.inl p) from hd)
              cases hpe
              subst hpl
              cases h5
              refine ⟨_, List.mem_flatten.2 ⟨_, hm, List.mem_map.2 ⟨u, hu, rfl⟩⟩, es, z.toNat, p, tail, _, el, child, tt,
                hheld, hp, ?_, hel, hwalk, rfl⟩
              show Int.ofNat z.toNat = E.mem v (evalAll σ v E.st) k []
              rw [B.index hz]
              exact Int.toNat_of_nonneg hz0
          · rw [number_none] at h5
            · cases h5
            · refine Bool.eq_false_iff.2 fun hany => ?_
              obtain ⟨u, _, hlen⟩ := opt_any hany
              unfold StateSetting.entriesLength at hlen
              rw [Bool.and_eq_true, beq_iff_eq] at hlen
              exact absurd hlen.2 (by simp)
            · rfl
        · cases h2
      · cases h5
    · cases h

theorem fieldSteps_map : ∀ fs : List String, fieldSteps (fs.map .field) = fs
  | [] => rfl
  | f :: fs => congrArg (f :: ·) (fieldSteps_map fs)

theorem fieldSteps_fields {fs : List String} : ∀ {P : SPath}, P.all isField = true →
    fieldSteps (P ++ fs.map .field) = fieldSteps P ++ fs
  | [], _ => fieldSteps_map fs
  | .field f :: P, h => congrArg (f :: ·) (fieldSteps_fields (P := P) (Bool.and_eq_true_iff.1 h).2)
  | .payload _ _ :: _, h => Bool.noConfusion (show false = true from h)
  | .index _ :: _, h => Bool.noConfusion (show false = true from h)

/-- A part below the one a reference to a part of an element refers to starts
with the fields its place is found by. -/
theorem element_fields (laws : StateLaws σ) {idx : String → Option Int} {e : ElementAt σ} {el t : σ.Ty} {child : Owned}
    {r s : Path} {rt : Option σ.Ty} {more : SPath} (hty : e.ty = some el)
    (hwalk : walkPath σ idx child el e.below = some (r, t))
    (hs : ∀ x, rt = some x → ∀ u e', fieldsAt σ x (fieldSteps more) = some (u, e') → u <+: s) :
    ∀ x, e.ty = some x → ∀ u e', fieldsAt σ x (fieldSteps (e.below ++ e.fields rt more)) = some (u, e') → u <+: r ++ s := by
  intro x hx u e' hu
  rw [hty] at hx
  cases hx
  unfold ElementAt.fields at hu
  split at hu
  · next hc =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨hall, hc⟩ := hc
    obtain ⟨x, hx, hc⟩ := opt_any hc
    rw [Bool.and_eq_true, hty, Option.bind_some, walk_ty _ _ _ _ _ hwalk, Option.any_some] at hc
    obtain ⟨hsame, hsome⟩ := hc
    have hxt : x = t := laws.same_ty _ _ hsame
    subst hxt
    obtain ⟨⟨u2, e2⟩, hu2⟩ := Option.isSome_iff_exists.1 hsome
    have h1 := walk_lead (val := fun x => (idx x).getD 0) (fun x n hx => by simp only [hx, Option.getD_some]) e.below
      child el x r hwalk
    rw [fields_all hall, lead_fields] at h1
    rw [fieldSteps_fields hall, fields_append h1 hu2] at hu
    cases hu
    obtain ⟨d, rfl⟩ := hs x hx u2 _ hu2
    exact ⟨d, by rw [List.append_assoc]⟩
  · rw [List.append_nil] at hu
    exact (walk_fields hwalk hu).trans (List.prefix_append _ _)

theorem Base.elementZones_from (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    {k : String × List Zone} (hk : E.elementZones c n = some k) : MadeFrom E v n k.1 := by
  unfold Env.elementZones at hk
  obtain ⟨w, hw, hk⟩ := Option.bind_eq_some_iff.1 hk
  split at hk
  · next hc =>
    obtain ⟨_, _, hk⟩ := Option.bind_eq_some_iff.1 hk
    split at hk
    · cases hk
      simp only [Bool.and_eq_true] at hc
      exact B.made_from hn hw hc.1.2 hc.2
    · cases hk
  · cases hk

/-- The version a write or a call through a reference to an element of a run
makes is the older one with parts replaced that lie at the places found for the
element. -/
theorem Base.element_changed (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {k : String × List Zone} (hk : E.elementZones c n = some k) : ChangedAt E v n k.1 k.2 := by
  intro w hw
  unfold Env.elementZones at hk
  obtain ⟨wr, hwrite, hk⟩ := Option.bind_eq_some_iff.1 hk
  split at hk
  · next hsrc =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hsrc
    obtain ⟨us, hus, hk⟩ := Option.bind_eq_some_iff.1 hk
    split at hk
    · next hall =>
      cases hk
      refine B.place_changed hn hwrite hsrc.1.1 (fun {cap} hcap {p} hp s hs => ?_) hw
      obtain ⟨e, he, es, i, p0, r, ks, el, child, t, hheld, hp0, hi, hel, hwalk, rfl⟩ := B.elements_held hc _ _ hus hcap
      cases List.mem_singleton.1 (show p ∈ [(⟨p0.root, p0.path ++ r⟩ : Place)] from hp)
      obtain ⟨b, ty, qp, cty, m, hb, hty, rfl, hafter, hspan, _, _, hled⟩ := hheld i p0 hp0
      have h1 := List.all_eq_true.1 hall e he
      rw [Bool.and_eq_true, beq_iff_eq] at h1
      have hty' := named_ty B.laws h1.2
      rw [hty] at hty'
      cases hty'
      refine ⟨b, qp ++ r, by rw [← h1.1]; exact hb, ?_, _, List.mem_map.2 ⟨e, he, rfl⟩, fun o w ho => ?_⟩
      · show (⟨b.root, b.path ++ qp ++ r⟩ : Place) = _
        rw [List.append_assoc]
      · rw [List.append_assoc]
        exact run_hit B.laws (fun _ _ h => B.index h) hafter hspan (Int.natCast_nonneg i)
          (fun x hx => by cases hx; exact hi) (element_fields B.laws hel hwalk (hs ⟨_, _, rfl⟩)) o w
          (B.run_led hc hty ho hled)
    · cases hk
  · cases hk

/-- What the problem says of such a version holds. -/
theorem Base.changed_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {n : SNode σ} (hn : n ∈ E.st.nodes) {old : String} {zs : List Zone}
    (hfrom : MadeFrom E v n old) (hch : ChangedAt E v n old zs) {self o : Nat} (hself : E.ver (.node n.name) = .ok self)
    (hold : E.ver (.node old) = .ok o) {cs : List (List ChangedShape)} (hcs : zs.mapM (zoneTr E n.ty) = .ok cs)
    (js : List Der.Join) : Der.VerDef.holds J self js (.kept o cs.flatten) := by
  refine kept_holds fun q hq => ?_
  rw [ver_mem hJ hself, ver_mem hJ hold]
  show E.mem v (evalAll σ v E.st) n.name q = E.mem v (evalAll σ v E.st) old q
  cases hv : contentValue (evalAll σ v E.st) n.name with
  | none => exact hfrom.2.2 hv q
  | some w =>
    obtain ⟨u, hu, hchg⟩ := hch hv
    rw [B.mem_content hn hv, B.mem_named hu hfrom.1]
    refine zone_leaf B.laws B.labels hfrom.2.1 hchg fun z hz => Bool.eq_false_iff.2 fun h => ?_
    obtain ⟨c, hc, h1⟩ := tr_mapM_of hcs hz
    obtain ⟨x, hx, h2⟩ := List.any_eq_true.1 (B.zone_touches hJ h1 h)
    exact Bool.noConfusion (hq.symm.trans (List.any_eq_true.2 ⟨x, List.mem_flatten.2 ⟨c, hc, hx⟩, h2⟩))

theorem Base.chosenZones_changed (B : Base E v entry now hist) {m : SNode σ} (hn : m ∈ E.st.nodes) {c : Cond}
    (hc : v.holds c = true) {ch : Option TargetChoice} (hch : choiceHolds (evalAll σ v E.st) ch = true)
    {other : String} {zs : List Zone} (hother : (E.st.tyOf other).any (σ.sameTy m.ty) = true)
    (hk : E.chosenZones c ch m.name other = some zs) : MadeFrom E v m other ∧ ChangedAt E v m other zs := by
  unfold Env.chosenZones at hk
  split at hk
  · next z hz =>
    cases hk
    obtain ⟨hs, ⟨x, hx, rfl⟩, hchg⟩ := B.head_changed hn hc hch hz
    refine ⟨B.made_from hn hx hother ?_, fun {w} hw => hchg hw⟩
    cases hel : σ.element m.ty with
    | none => rfl
    | some e =>
      have h := hs (by rw [hel]; rfl)
      cases hp : σ.slotsPath m.ty with
      | nil => exact absurd hp h
      | cons _ _ => rfl
  · rw [node?_of_mem B.names hn, Option.bind_some] at hk
    split at hk
    · cases hk
    · split at hk
      · next k hz =>
        split at hk
        · next he =>
          cases hk
          rw [← beq_iff_eq.1 he]
          exact ⟨B.runZones_from hn hz, fun {w} hw => B.run_changed hn hc hz hw⟩
        · cases hk
      · obtain ⟨k, hz, hk⟩ := Option.bind_eq_some_iff.1 hk
        split at hk
        · next he =>
          cases hk
          rw [← beq_iff_eq.1 he]
          exact ⟨B.elementZones_from hn hz, B.element_changed hn hc hz⟩
        · cases hk

/-- Where a condition and a choice of a loop's head select a target, the version a
write or a call through the reference leaves has the content it was made over but
at the target's places. -/
theorem Base.head_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {name chosen other : String} {c : Cond} {choice : Option TargetChoice}
    {ty : σ.Ty} (hn : (⟨name, .ver (.cond c choice chosen other), ty⟩ : SNode σ) ∈ E.st.nodes)
    (hc : E.names c = true)
    (ht : ([chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy ty)) = true) {zs : List Zone}
    (hz : E.chosenZones c choice chosen other = some zs) {self new o : Nat} {cs : List (List ChangedShape)}
    (hself : E.ver (.node name) = .ok self) (hnew : E.ver (.taken name) = .ok new) (hcs : zs.mapM (zoneTr E ty) = .ok cs)
    (ho : E.ver (E.along c other) = .ok o) (js : List Der.Join) :
    ((v.holds c && choiceHolds (evalAll σ v E.st) choice) = true → ∀ q, J.mem self q = J.mem new q) ∧
      Der.VerDef.holds J new js (.kept o cs.flatten) := by
  refine ⟨fun hb q => ?_, kept_holds fun q hq => ?_⟩
  · rw [ver_mem hJ hself, ver_mem hJ hnew, B.taken_mem hn, ite_eq_left hb]
    rfl
  · rw [ver_mem hJ hnew, ver_mem hJ ho, B.taken_mem hn]
    cases hb : v.holds c && choiceHolds (evalAll σ v E.st) choice with
    | false => rfl
    | true =>
      have hholds := Bool.and_eq_true_iff.1 hb
      have hcase : E.caseHolds v c = true := by
        rw [← holds_iff hc]
        exact hholds.1
      rw [B.along_mem hcase other q]
      have h3 := B.cond_mem hn ht q
      rw [hb] at h3
      refine Eq.trans h3 ?_
      show E.mem v (evalAll σ v E.st) chosen q = _
      have hnode : ∃ m, E.st.node? chosen = some m := by
        unfold Env.chosenZones at hz
        split at hz
        · next z hk =>
          unfold Env.headKept at hk
          obtain ⟨m, hm, _⟩ := Option.bind_eq_some_iff.1 hk
          exact ⟨m, hm⟩
        · obtain ⟨m, hm, _⟩ := Option.bind_eq_some_iff.1 hz
          exact ⟨m, hm⟩
      obtain ⟨m, hm⟩ := hnode
      obtain ⟨hmem, rfl⟩ := node?_mem hm
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ht
      have h4 := named_ty B.laws ht.1
      rw [tyOf_of_mem B.names hmem] at h4
      have h5 : m.ty = ty := Option.some.inj h4
      obtain ⟨hfrom, hch⟩ := B.chosenZones_changed hmem hholds.1 hholds.2 (by rw [h5]; exact ht.2) hz
      cases hv : contentValue (evalAll σ v E.st) m.name with
      | none => exact hfrom.2.2 hv q
      | some w =>
        obtain ⟨u, hu, hchg⟩ := hch hv
        rw [B.mem_content hmem hv, B.mem_named hu hfrom.1]
        refine zone_leaf B.laws B.labels hfrom.2.1 hchg fun z' hz' => Bool.eq_false_iff.2 fun h => ?_
        rw [← h5] at hcs
        obtain ⟨c', hc', h1⟩ := tr_mapM_of hcs hz'
        obtain ⟨x, hx, h2⟩ := List.any_eq_true.1 (B.zone_touches hJ h1 h)
        exact Bool.noConfusion (hq.symm.trans (List.any_eq_true.2 ⟨x, List.mem_flatten.2 ⟨c', hc', hx⟩, h2⟩))

/-- What the problem says of a version a write or a call through a range makes
holds. -/
theorem Base.run_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {n : SNode σ} (hn : n ∈ E.st.nodes) {k : String × List Zone}
    (hk : E.runZones [] n = some k) {self o : Nat} (hself : E.ver (.node n.name) = .ok self)
    (hold : E.ver (.node k.1) = .ok o) {cs : List (List ChangedShape)} (hcs : k.2.mapM (zoneTr E n.ty) = .ok cs)
    {put : Option Der.PutValue} (hput : putTr E (E.runPut n) = .ok put)
    (js : List Der.Join) : Der.VerDef.holds J self js (.kept o cs.flatten put) := by
  obtain ⟨hty, hs, hnone⟩ := B.runZones_from hn hk
  -- a path that shares the steps to the value's place touches what this one does
  have hsame : ∀ q r, Der.Together put q r → ∀ z ∈ k.2,
      z.hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) n.ty r =
        z.hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) n.ty q := by
    intro q r hr z hz
    rcases hr with rfl | ⟨x, hx, hr⟩
    · rfl
    · subst hx
      cases hp : E.runPut n with
      | none =>
        rw [hp] at hput
        cases (show (Except.ok none : Tr σ (Option Der.PutValue)) = .ok (some x) from hput)
      | some y =>
        rw [hp] at hput
        obtain ⟨m, _, hput⟩ := bind_ok (show (E.ver (.node y.1) >>= fun v =>
          pure (some { ver := v, path := [], depth := y.2 } : Option Der.PutValue)) = .ok (some x) from hput)
        cases pure_ok hput
        obtain ⟨h1, h2⟩ := runPut_zones hk hp z hz
        unfold Zone.hits
        rw [h1, meets_take z.steps y.2 q r h2 hr]
  intro q
  cases hv : contentValue (evalAll σ v E.st) n.name with
  | none =>
    refine .inl fun r _ => ?_
    rw [ver_mem hJ hself, ver_mem hJ hold]
    exact hnone hv r
  | some w =>
  cases hq : cs.flatten.any (·.touches J.val q) with
  | true =>
    obtain ⟨c, hc, ht⟩ := List.any_eq_true.1 hq
    cases hr : E.runPut n with
    | none =>
      rw [hr] at hput
      cases (show (Except.ok none : Tr σ (Option Der.PutValue)) = .ok put from hput)
      exact .inr ⟨c, hc, ht, fun _ h => by cases h⟩
    | some y =>
      rw [hr] at hput
      obtain ⟨m, hm, hput⟩ := bind_ok (show (E.ver (.node y.1) >>= fun v =>
        pure (some { ver := v, path := [], depth := y.2 } : Option Der.PutValue)) = .ok put from hput)
      cases pure_ok hput
      have hmate : ∀ {r}, Der.Together (some { ver := m, path := [], depth := y.2 }) q r → r.take y.2 = q.take y.2 := by
        intro r hr
        rcases hr with rfl | ⟨x, hx, hr⟩
        · rfl
        · cases hx
          exact hr
      rcases B.run_put hn hk hs hty hr hv q with h | h
      · refine .inl fun r hr' => ?_
        rw [ver_mem hJ hself, ver_mem hJ hold]
        exact h r (hmate hr')
      · refine .inr ⟨c, hc, ht, fun x hx r hr' => ?_⟩
        cases hx
        rw [ver_mem hJ hself, ver_mem hJ hm]
        exact h r (hmate hr')
  | false =>
    refine .inl fun r hr => ?_
    have hz : ∀ z ∈ k.2, z.hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) n.ty r = false := by
      intro z hz
      rw [hsame q r hr z hz]
      refine Bool.eq_false_iff.2 fun h => ?_
      obtain ⟨c, hc, h1⟩ := tr_mapM_of hcs hz
      obtain ⟨x, hx, h2⟩ := List.any_eq_true.1 (B.zone_touches hJ h1 h)
      exact Bool.noConfusion (hq.symm.trans (List.any_eq_true.2 ⟨x, List.mem_flatten.2 ⟨c, hc, hx⟩, h2⟩))
    obtain ⟨u, hu, hch⟩ := B.run_changed hn (c := []) rfl hk hv
    rw [ver_mem hJ hself, ver_mem hJ hold]
    show E.mem v (evalAll σ v E.st) n.name r = E.mem v (evalAll σ v E.st) k.1 r
    rw [B.mem_content hn hv, B.mem_named hu hty]
    exact zone_leaf B.laws B.labels hs hch hz

/-! ### What a call keeps of the windows it changes -/

/-- The length a problem reads at the container some fields lead to bounds the
offsets the content there admits. -/
theorem Base.len_held {x : String} {T cty : σ.Ty} {w c : Owned} {P : List String} {t : Path}
    (hm : ∀ q, E.mem v (evalAll σ v E.st) x q = leaf σ E.labels q w T) (hf : fieldsAt σ T P = some (t, cty))
    (hc : w.at? t = some c) :
    LenBound σ cty c (ZBound.val E.labels (E.mem v (evalAll σ v E.st)) (lenAt x P)) := by
  intro y h0 hy
  refine len_bound (L := E.labels) (g := E.mem v (evalAll σ v E.st)) P T cty t w c hf hc y h0 ?_
  have h1 : ZBound.val E.labels (E.mem v (evalAll σ v E.st)) (lenAt x P) = E.mem v (evalAll σ v E.st) x
      (stepsOf E.labels (E.mem v (evalAll σ v E.st)) (P.map .field) ++
        [.sel ((labelAt E.labels (.measure "len")).getD E.labels.length)]) + 0 := rfl
  rw [h1, Int.add_zero, hm] at hy
  exact hy

/-- An entry that writes a part of the container some fields lead to changes
the version before it at the part's place alone. -/
theorem Base.region_zone (B : Base E v entry now hist) {name old before : String} {src : RangeSource} {row : RowRegion}
    {T cty : σ.Ty} (hn : (⟨name, .ver (.region old before src row), T⟩ : SNode σ) ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w) {P : List String} (hP : E.fieldsTo [] src T = some P)
    {tf : Path} (hfs : fieldsAt σ T (P ++ fieldSteps row.path) = some (tf, cty)) (hpath : row.path.all isField = true)
    (hsel : row.selection ≠ .whole) (hs : SlotsBeside σ T) (hold : E.st.tyOf old = some T)
    (hbef : E.st.tyOf before = some T) (hlen : old = before ∨ ∀ m, row.selection = .measure m → m = "len")
    {lo : Option ZBound} (hlo : ∀ b, lo = some b → b = lenAt before (P ++ fieldSteps row.path) ∧ (old = before ∨
      old ∈ E.leads [] T ((P ++ fieldSteps row.path).map .field ++ [.index ""]) before)) {q : List PathVal}
    (hq : ((rowPart σ cty lo [lenAt old (P ++ fieldSteps row.path), lenAt name (P ++ fieldSteps row.path)] row).under
      (P ++ fieldSteps row.path)).hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) T q = false) :
    E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) old q := by
  obtain ⟨cap, rty, u, idx, hcap, href, hu, _, hput⟩ := B.region_put hn hw
  obtain ⟨hproj, b, t, ks, el, hb, hce, href2, _, hf⟩ := B.fields_held hP rfl hcap
  rw [href] at href2
  cases href2
  obtain ⟨a, o, ha, ho, _, hch⟩ := hput hproj hb hce
  have hself : ∀ q, E.mem v (evalAll σ v E.st) name q = leaf σ E.labels q w T := B.mem_content hn hw
  rw [hself, B.mem_named ho hold]
  refine hit_leaf B.laws hs hch fun p hp => ?_
  obtain ⟨x, hx, hsup, rfl⟩ := hp
  obtain ⟨t1, cty1, b1, r, h1, h2, h3, h4⟩ := region_part _ hpath hsel hx hsup
  have hfs' := fields_append hf h1
  rw [hfs] at hfs'
  cases hfs'
  have hat : u.at? (t ++ t1) = some b1 := by
    rw [rel_at?_append, ha]
    exact h2
  -- where the entry is the call's first, it changes the version its parts are selected in
  have same : ∀ {o' : Owned}, old = before → o.at? (t ++ t1) = some o' → o' = b1 := by
    intro o' he ho'
    rw [he, hu] at ho
    cases ho
    exact Option.some.inj (ho'.symm.trans hat)
  rw [h3, ← List.append_assoc]
  refine ⟨_, _, fields_below (P ++ fieldSteps row.path) o w T cty (t ++ t1) r _ _ hfs (fun o' z' ho' hz' =>
    rowPart_hit (len := lo)
      (ends := [lenAt old (P ++ fieldSteps row.path), lenAt name (P ++ fieldSteps row.path)])
      (val := ZBound.val E.labels (E.mem v (evalAll σ v E.st))) B.laws (fun b => val_off _ b 1) h4 hsel
      (fun m hm h => ?_) (fun _ x h0 hx => ⟨?_, ?_⟩) fun b hb => ?_)
    (fun h0 => absurd h0 (rowPart_ne B.laws h4 hsel)), fun ht => ?_⟩
  · rcases hlen with he | hl
    · rw [same he ho']
      exact h
    · rw [hl m hm] at h ⊢
      exact (B.laws.measure_path cty "len" o' b1).trans h
  · exact Base.len_held (B.mem_named ho hold) hfs ho' x h0 (hx _ List.mem_cons_self)
  · exact Base.len_held hself hfs hz' x h0 (hx _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · obtain ⟨rfl, hc⟩ := hlo b hb
    refine ⟨?_, Base.len_held (B.mem_named hu hbef) hfs hat⟩
    rcases hc with he | hl
    · rw [same he ho']
      exact .refl _ _
    · have h5 := (B.leads_sound (d := []) rfl hbef hu (by simp [isField]) old hl).2 o ho
      obtain ⟨b', hb', hwin, _⟩ := (aligned_below (P ++ fieldSteps row.path) [.index ""] (some u) (some o) T).1 h5
        (t ++ t1) cty hfs b1 hat
      cases ho'.symm.trans hb'
      exact hwin
  · refine Bool.noConfusion (hq.symm.trans (hits_of_touches B.labels ?_))
    unfold Zone.touched
    rw [under_steps]
    exact ht

/-! ### A call that changes one window below a path that leads to one place -/

/-- Where the reference a call passes leads, and the window there before the
call. -/
structure WindowAt (E : Env σ) (v : SValuation) (src : RangeSource) (T : σ.Ty) (P : SPath) (w0 : Owned) (t : Path)
    (el : σ.Ty) (a : Owned) : Prop where
  plain : src.projection = none
  refer : ∃ b ks, v.place src.root = some b ∧
    contentIn (evalAll σ v E.st) src.ref = some (.ref ⟨b.root, b.path ++ t⟩ ks)
  typed : (E.st.tyOf src.ref).bind σ.referent = some el
  beside : SlotsBeside σ el
  lead : ∃ a0, leadPath σ (E.subs v) a0 T P = some (t, el)
  holds : w0.at? t = some a

theorem WindowAt.unique {src : RangeSource} {T : σ.Ty} {P : SPath} {w0 : Owned} {t t' : Path} {el el' : σ.Ty}
    {a a' : Owned} (W : WindowAt E v src T P w0 t el a) (W' : WindowAt E v src T P w0 t' el' a') :
    t' = t ∧ el' = el ∧ a' = a := by
  obtain ⟨b, ks, h1, h2⟩ := W.refer
  obtain ⟨b', ks', h3, h4⟩ := W'.refer
  rw [h1] at h3
  cases h3
  rw [h2] at h4
  have h5 := Held.ref.inj (Option.some.inj h4)
  have h6 : t = t' := List.append_cancel_left (Place.mk.inj h5.1).2
  subst h6
  have h7 := W.typed.symm.trans W'.typed
  cases h7
  have h8 := W.holds.symm.trans W'.holds
  cases h8
  exact ⟨rfl, rfl, rfl⟩

/-- A part an entry writes of the window its reference names. -/
def EntryPart (σ : StateSetting) (el : σ.Ty) (a : Owned) (row : RowRegion) (r : Path) : Prop :=
  ∃ x ∈ row.parts σ (fun _ => none) el (some a) false, x.support = false ∧ r = x.path

/-- What the versions the entries of a call make through one reference hold,
from the version before the call. A version without a value holds the integers
of an older one. -/
theorem Base.entries_held (B : Base E v entry now hist) {T : σ.Ty} {src : RangeSource} {before : String} {P : SPath}
    {w0 : Owned} (hP : E.placeOf [] src T = some P) (hT : E.st.tyOf before = some T)
    (hw0 : contentValue (evalAll σ v E.st) before = some w0) (n : Nat) : ∀ (x : String) (rows : List RowRegion),
      E.entriesOf T src before n x = some rows → ∃ w' rows',
        (∀ q, E.mem v (evalAll σ v E.st) x q = leaf σ E.labels q w' T) ∧
        (∀ w, contentValue (evalAll σ v E.st) x = some w → w = w' ∧ rows' = rows) ∧ (∀ row ∈ rows', row ∈ rows) ∧
        (rows' = [] ∧ w' = w0 ∨ ∃ t el a, WindowAt E v src T P w0 t el a ∧
          Changed (fun p => ∃ r, p = t ++ r ∧ ∃ row ∈ rows', EntryPart σ el a row r) w0 w' ∧
          ∀ row ∈ rows', Observed σ (fun _ => none) el a row) := by
  induction n with
  | zero => exact fun _ _ h => by cases h
  | succ n ih =>
    intro x rows h
    unfold Env.entriesOf at h
    split at h
    · next he =>
      cases h
      rw [beq_iff_eq.1 he]
      exact ⟨w0, [], fun q => B.mem_named hw0 hT q, fun w hw => ⟨Option.some.inj (hw.symm.trans hw0), rfl⟩,
        fun _ h => h, .inl ⟨rfl, rfl⟩⟩
    · split at h
      · next name old b s row ty' hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        have hname : name = x := hname
        subst hname
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨hb, hsrc⟩, hst⟩, hpos⟩ := hc
          have hty := B.laws.same_ty _ _ hst
          subst hty hb hsrc
          obtain ⟨rows1, hls, he⟩ := Option.map_eq_some_iff.1 h
          cases he
          obtain ⟨w', rows', hmem, hval, hsub, hcase⟩ := ih _ _ hls
          cases hv : contentValue (evalAll σ v E.st) name with
          | none =>
            refine ⟨w', rows', fun q => ?_, (fun w hw => by cases hw), fun r hr => List.mem_cons_of_mem _ (hsub r hr), hcase⟩
            refine (congrFun (B.mem_fallback hn hv) q).trans ?_
            simp only [fallback, Env.copyOf, Option.filter_none]
            exact hmem q
          | some w =>
            obtain ⟨cap, rty, u, idx, hcap, href, hu, hidx, hput⟩ := B.region_put hn hv
            obtain ⟨hproj, b0, w1, t, ks, el, hb0, hce, href2, hbes, hl⟩ := B.place_held hP rfl hcap
            rw [href] at href2
            cases href2
            rw [hw0] at hu
            cases hu
            obtain ⟨a, o, ha, ho, hobs, hch⟩ := hput hproj hb0 hce
            have hidx := hidx.1 (List.isEmpty_iff.1 hpos)
            subst hidx
            obtain ⟨h5, h6⟩ := hval o ho
            subst h5 h6
            have W : WindowAt E v s _ P w0 t rty a := ⟨hproj, ⟨b0, ks, hb0, by rw [hcap, hce]⟩, href, hbes, ⟨_, hl⟩, ha⟩
            have hnew : Changed (fun p => ∃ r, p = t ++ r ∧ ∃ row' ∈ row :: rows', EntryPart σ rty a row' r) o w := by
              refine hch.mono ?_
              rintro p ⟨y, hy, hsup, rfl⟩
              exact ⟨y.path, rfl, row, List.mem_cons_self, y, hy, hsup, rfl⟩
            refine ⟨w, row :: rows', fun q => B.mem_content hn hv q, fun w2 hw2 => ⟨(Option.some.inj hw2).symm, rfl⟩,
              fun _ h => h, .inr ⟨t, rty, a, W, ?_, ?_⟩⟩
            · rcases hcase with ⟨_, rfl⟩ | ⟨t', el', a', W', hold, _⟩
              · exact hnew
              · obtain ⟨rfl, rfl, rfl⟩ := W.unique W'
                refine (hold.mono ?_).trans hnew
                rintro p ⟨r, he, row', hr, hp⟩
                exact ⟨r, he, row', List.mem_cons_of_mem _ hr, hp⟩
            · intro row' hr
              rcases List.mem_cons.1 hr with rfl | hr
              · exact hobs
              · rcases hcase with ⟨rfl, _⟩ | ⟨t', el', a', W', _, hall⟩
                · cases hr
                · obtain ⟨rfl, rfl, rfl⟩ := W.unique W'
                  exact hall row' hr
        · cases h
      · next name chosen other ty' hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        have hname : name = x := hname
        subst hname
        split at h
        · next hc =>
          rw [Bool.and_eq_true] at hc
          have hty := B.laws.same_ty _ _ hc.1
          subst hty
          obtain ⟨h1, h2⟩ := B.only_chosen hn (named_ty B.laws hc.2)
          obtain ⟨w', rows', hmem, hval, hrest⟩ := ih _ _ h
          exact ⟨w', rows', fun q => (h1 q).trans (hmem q), fun w hw => hval w (h2 w hw), hrest⟩
        · cases h
      · cases h

/-- Where the version before the call has no value, no version its entries make
has one, and each holds its integers. -/
theorem Base.entries_none (B : Base E v entry now hist) {T : σ.Ty} {src : RangeSource} {before : String}
    (hw0 : contentValue (evalAll σ v E.st) before = none) (n : Nat) : ∀ (x : String) (rows : List RowRegion),
      E.entriesOf T src before n x = some rows → contentValue (evalAll σ v E.st) x = none ∧
        ∀ q, E.mem v (evalAll σ v E.st) x q = E.mem v (evalAll σ v E.st) before q := by
  induction n with
  | zero => exact fun _ _ h => by cases h
  | succ n ih =>
    intro x rows h
    unfold Env.entriesOf at h
    split at h
    · next he =>
      rw [beq_iff_eq.1 he]
      exact ⟨hw0, fun _ => rfl⟩
    · split at h
      · next name old b s row ty' hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        have hname : name = x := hname
        subst hname
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hb := hc.1.1.1
          subst hb
          obtain ⟨rows1, hls, _⟩ := Option.map_eq_some_iff.1 h
          have hv : contentValue (evalAll σ v E.st) name = none := by
            cases hv : contentValue (evalAll σ v E.st) name with
            | none => rfl
            | some w =>
              obtain ⟨_, _, _, _, _, _, hu, _⟩ := B.region_put hn hv
              rw [hw0] at hu
              cases hu
          refine ⟨hv, fun q => (congrFun (B.mem_fallback hn hv) q).trans ?_⟩
          simp only [fallback, Env.copyOf, Option.filter_none]
          exact (ih _ _ hls).2 q
        · cases h
      · next name chosen other ty' hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        have hname : name = x := hname
        subst hname
        split at h
        · next hc =>
          rw [Bool.and_eq_true] at hc
          have hty := B.laws.same_ty _ _ hc.1
          subst hty
          obtain ⟨h1, h2⟩ := B.only_chosen hn (named_ty B.laws hc.2)
          obtain ⟨h3, h4⟩ := ih _ _ h
          refine ⟨?_, fun q => (h1 q).trans (h4 q)⟩
          cases hv : contentValue (evalAll σ v E.st) name with
          | none => rfl
          | some w =>
            rw [h2 w hv] at h3
            cases h3
        · cases h
      · cases h

theorem windowWrites_spec {call : TableCall} {k : Nat} {t : TableTarget} {rows : List RowRegion}
    (h : windowWrites σ call k t = some rows) : ∃ x i, (σ.rowRefs call.callee)[k]? = some (x, i) ∧
      σ.rowOp call.callee = some call.op ∧ call.operands[i]? = some (.ref [t]) ∧ rows = σ.writesOf call.callee x := by
  unfold windowWrites at h
  obtain ⟨⟨x, i⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next hc =>
    cases h
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
    exact ⟨x, i, h1, hc.1, hc.2, rfl⟩
  · cases h

/-- An operation table row's window holds what the row leaves of the one before
the call, or the row gives none and the version is the older one. A row that
changes less than its effect row writes gives one wherever the version has a
value, so what keeps it out is that the older version has no room for it. -/
theorem Base.stored_row (B : Base E v entry now hist) {name old : String} {call : TableCall} {k : Nat} {t : TableTarget}
    {T : σ.Ty} (hn : (⟨name, .ver (.stored old call k t), T⟩ : SNode σ) ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w) {P : SPath} {w0 : Owned} {p : Path} {el : σ.Ty} {a : Owned}
    (hw0 : contentValue (evalAll σ v E.st) t.before = some w0) (W : WindowAt E v t.src T P w0 p el a) {i : Nat}
    (hat : call.operands[i]? = some (.ref [t])) : ∃ o, contentValue (evalAll σ v E.st) old = some o ∧
      ((o = w ∧ (σ.changesLess call.callee = true → t.target.selected v (evalAll σ v E.st) = true →
          (t.src.locs.isEmpty = false → w0.unmapped p = true) ∧ ∃ b : Owned, b.putPart p o = none)) ∨
        ∃ os ws res b, σ.rowStored call.op os = some (ws, res) ∧ os[i]? = some (el, a) ∧ ws[k]? = some b ∧
          b.putPart p o = some w) := by
  obtain ⟨b0, ks, hb0, hcap⟩ := W.refer
  have hpl : t.target.selected v (evalAll σ v E.st) = true →
      t.place v (evalAll σ v E.st) = some (⟨b0.root, b0.path ++ p⟩, p) := by
    intro hs
    unfold TableTarget.place
    rw [ite_eq_left hs, hcap]
    dsimp only
    rw [hb0, versionPath_plain W.plain b0 _ p]
    rfl
  have h : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.stored old call k t), T⟩ = some (.owned w) :=
    B.ver_content hn hw
  simp only [nodeContent] at h
  split at h
  · cases h
  next hlack =>
  split at h
  · next w1 hput =>
    cases h
    obtain ⟨o, ho, hput⟩ := rel_bind_some hput
    refine ⟨o, ho, .inr ?_⟩
    unfold TableCall.puts at hput
    split at hput
    · next ws res pl p1 hgives hplace =>
      obtain ⟨b, hb, hput⟩ := rel_bind_some hput
      have hs : t.target.selected v (evalAll σ v E.st) = true := by
        unfold TableTarget.place at hplace
        split at hplace
        · assumption
        · cases hplace
      rw [hpl hs] at hplace
      cases hplace
      unfold TableCall.gives at hgives
      obtain ⟨os, hos, hst⟩ := Option.bind_eq_some_iff.1 hgives
      obtain ⟨oi, hoi, hop⟩ := mapM_at hos hat
      have hop : TableTarget.operand σ v (evalAll σ v E.st) E.st.tyOf t = some oi := by
        have h1 : List.findSome? (TableTarget.operand σ v (evalAll σ v E.st) E.st.tyOf) [t] = some oi := hop
        rw [List.findSome?_cons] at h1
        split at h1
        · next h2 => exact h2.trans h1
        · cases h1
      unfold TableTarget.operand at hop
      rw [hpl hs, W.typed, hw0] at hop
      obtain ⟨a', ha, he⟩ := Option.map_eq_some_iff.1 hop
      cases W.holds.symm.trans ha
      cases he
      exact ⟨os, ws, res, b, hst, hoi, hb, hput⟩
    · cases hput
  · next hnone =>
    have ho : contentValue (evalAll σ v E.st) old = some w := Growing.contentValue_of h
    refine ⟨w, ho, .inl ⟨rfl, fun hless hs => ?_⟩⟩
    rw [ho] at hnone
    have hnone : call.puts σ v (evalAll σ v E.st) E.st.tyOf k t w = none := hnone
    unfold TableCall.lacks at hlack
    rw [hs, hless, Bool.true_and, Bool.true_and, Bool.or_eq_true, Bool.or_eq_true] at hlack
    have h2 : t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn (evalAll σ v E.st)))
        (contentIn (evalAll σ v E.st) t.src.ref) (E.st.tyOf t.src.ref) (E.st.tyOf t.before)
        (contentValue (evalAll σ v E.st) t.before) = true :=
      Bool.of_not_eq_false fun h => hlack (.inl (.inr (congrArg Bool.not h)))
    have h3 : ((t.place v (evalAll σ v E.st)).isSome &&
        (call.gives σ v (evalAll σ v E.st) E.st.tyOf).any fun g => (g.1[k]?).isSome) = true :=
      Bool.of_not_eq_false fun h => hlack (.inr (congrArg Bool.not h))
    refine ⟨fun hlocs => ?_, ?_⟩
    · unfold RangeSource.within at h2
      rw [hlocs, Bool.false_or, hcap] at h2
      simp only [Option.any_some, heldPlaces, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
      have h4 := h2.2
      rw [hb0, versionPath_plain W.plain b0 _ p, hw0] at h4
      exact h4
    · obtain ⟨⟨ws, res⟩, hg, hb⟩ := opt_any (Bool.and_eq_true_iff.1 h3).2
      have hb : (ws[k]?).isSome = true := hb
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
      have hb : ws[k]? = some b := hb
      unfold TableCall.puts at hnone
      rw [hpl hs, hg] at hnone
      dsimp only at hnone
      rw [hb] at hnone
      exact ⟨b, hnone⟩

theorem sub_bounds {L : Labels} (g : String → Mem) (x : String) : ZBound.val L g { names := [x] } = g x [] ∧
    ZBound.val L g (ZBound.next { names := [x] }) = g x [] + 1 := by
  have h1 : ZBound.val L g { names := [x] } = g x [] + (0 + 0) := rfl
  have h2 : ZBound.val L g (ZBound.next { names := [x] }) = g x [] + (0 + (0 + 1)) := rfl
  exact ⟨by rw [h1]; omega, by rw [h2]; omega⟩

/-- The length a problem reads at the container such a path leads to bounds the
offsets the content there admits. -/
theorem Base.len_path (B : Base E v entry now hist) {x : String} {T el : σ.Ty} {w c : Owned} {P : SPath} {t : Path}
    (hm : ∀ q, E.mem v (evalAll σ v E.st) x q = leaf σ E.labels q w T) (ha : steady σ T P = true) {a0 : Option Owned}
    (hl : leadPath σ (E.subs v) a0 T P = some (t, el)) (hc : w.at? t = some c) :
    LenBound σ el c (ZBound.val E.labels (E.mem v (evalAll σ v E.st)) (lenAlong x P)) := by
  intro y h0 hy
  refine len_along B.laws (L := E.labels) (g := E.mem v (evalAll σ v E.st)) P a0 T el t w c ha hl hc y h0 ?_
  have h1 : ZBound.val E.labels (E.mem v (evalAll σ v E.st)) (lenAlong x P) = E.mem v (evalAll σ v E.st) x
      (stepsOf E.labels (E.mem v (evalAll σ v E.st)) P ++
        [.sel ((labelAt E.labels (.measure "len")).getD E.labels.length)]) + 0 := rfl
  rw [h1, Int.add_zero, hm] at hy
  exact hy

theorem placeZone_steps {c : ChangedPlace} {val : ZBound → Int} (h : c.path.all isField = true) :
    (placeZone c).steps.map (·.sem val) = c.path.map SStep.wide := by
  unfold placeZone
  dsimp only
  rw [List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have h1 := List.all_eq_true.1 h s hs
  cases s with
  | field f => rfl
  | payload _ _ => cases h1
  | index _ => cases h1

theorem placeZone_word {c : ChangedPlace} {val : ZBound → Int} : (placeZone c).wordAt val = c.word.map wideWord := by
  unfold placeZone Zone.wordAt
  dsimp only
  cases c.word with
  | none => rfl
  | some m =>
    simp only [Option.map_some, wideWord, Option.some.injEq, Prod.mk.injEq, true_and]
    funext x
    exact propext ⟨fun _ => trivial, fun _ _ h => by cases h⟩

/-- A call that makes a window grow leaves the version before it but at the
places the row changes. -/
theorem Base.growth_mem (B : Base E v entry now hist) {name old : String} {call : TableCall} {k : Nat} {t : TableTarget}
    {T : σ.Ty} (hn : (⟨name, .ver (.stored old call k t), T⟩ : SNode σ) ∈ E.st.nodes)
    {g : String × SPath × List ChangedPlace} (hg : E.growth ⟨name, .ver (.stored old call k t), T⟩ = some g)
    {q : List PathVal} (hq : ∀ z ∈ g.2.2.map fun c => (placeZone c).below g.2.1,
      z.hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) T q = false) :
    E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) g.1 q := by
  cases hv : contentValue (evalAll σ v E.st) name with
  | none =>
    refine (congrFun (B.mem_fallback hn hv) q).trans ?_
    simp only [fallback, Env.copyOf, Option.filter_none, hg]
  | some z =>
    obtain ⟨x, i, rows, G⟩ := growth_spec B.laws hg
    rw [growth_before hg]
    obtain ⟨o, ho⟩ := B.stored_old hn hv
    cases hw0 : contentValue (evalAll σ v E.st) t.before with
    | none =>
      rw [(B.entries_none hw0 _ _ _ G.entries).1] at ho
      cases ho
    | some w0 =>
      obtain ⟨w', rows', _, hval, _, hcase⟩ := B.entries_held G.place G.typed hw0 _ _ _ G.entries
      obtain ⟨h1, h2⟩ := hval o ho
      subst h1 h2
      rcases hcase with ⟨h3, _⟩ | ⟨p, el, a, W, hch, _⟩
      · exact absurd h3 G.some_
      have hch : Changed (fun y => ∃ r, y = p ++ r) w0 o := hch.mono fun y hy => by
        obtain ⟨r, he, _⟩ := hy
        exact ⟨r, he⟩
      obtain ⟨ws0, hws, _⟩ := G.whole
      obtain ⟨x', i', hx, hop, hat, _⟩ := windowWrites_spec hws
      rw [G.refs] at hx
      cases hx
      obtain ⟨o', ho', hput⟩ := B.stored_row hn hv hw0 W hat
      rw [ho] at ho'
      cases ho'
      rcases hput with ⟨_, hput⟩ | ⟨os, ws, res, b, hst, hoi, hb, hput⟩
      · have hsel : t.target.selected v (evalAll σ v E.st) = true := by
          unfold RefTarget.selected
          rw [G.always.1, G.always.2]
          rfl
        obtain ⟨hm, b, hb⟩ := hput G.less hsel
        exact absurd hb (put_room W.holds (hm G.located) hch)
      · obtain ⟨hz, hch2⟩ := putPart_spec hput
        have law := B.laws.row_changes call.callee call.op x os ws res a b k i el hop hst G.refs hoi hb
        rw [← G.changes] at law
        obtain ⟨a0, hl⟩ := W.lead
        rw [B.mem_content hn hv, B.mem_named hw0 G.typed]
        refine below_steady B.laws (val := ZBound.val E.labels (E.mem v (evalAll σ v E.st))) (sub := E.subs v)
          (fun y => sub_bounds _ y) (beside_of G.beside) G.steady hl (hch.trans hch2) W.holds hz
          (zs := g.2.2.map placeZone) (fun y hy ht => ?_) fun q' hq' => ?_
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
          exact Bool.noConfusion ((hq _ (List.mem_map.2 ⟨c, hc, rfl⟩)).symm.trans (hits_of_touches B.labels ht))
        · rw [← law]
          refine overlay_apart B.laws W.beside g.2.2 a fun c hc S ht => hq' (placeZone c) (List.mem_map.2 ⟨c, hc, rfl⟩) ?_
          obtain ⟨h4, h5⟩ := G.fields c hc
          rw [placeZone_steps h5, placeZone_word]
          have h6 : placePath c S = c.path := by
            unfold placePath
            rw [h4]
          rwa [h6] at ht

/-- A call that changes one window leaves the version before it but at the
parts of the window its entries write. -/
theorem Base.window_mem (B : Base E v entry now hist) {name old : String} {call : TableCall} {i : Nat} {t : TableTarget}
    {T : σ.Ty} (hn : (⟨name, .ver (.stored old call i t), T⟩ : SNode σ) ∈ E.st.nodes)
    (hg : E.growth ⟨name, .ver (.stored old call i t), T⟩ = none) {k : String × List Zone}
    (hk : E.windowZones ⟨name, .ver (.stored old call i t), T⟩ = some k) {q : List PathVal}
    (hq : ∀ z ∈ k.2, z.hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) T q = false) :
    E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) k.1 q := by
  unfold Env.windowZones at hk
  dsimp only at hk
  obtain ⟨P, hP, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨el, hel, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨rows, hrows, hk⟩ := Option.bind_eq_some_iff.1 hk
  split at hk
  · next hc =>
    cases hk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hst, hbes⟩, hbef⟩, hne⟩, hparts⟩, hws⟩ := hc
    have hbef := named_ty B.laws hbef
    obtain ⟨ws0, hws, hin⟩ := opt_any hws
    obtain ⟨x, j, hx, hop, hat, hwrites⟩ := windowWrites_spec hws
    show E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) t.before q
    have hback : contentValue (evalAll σ v E.st) name = none → ∀ q,
        E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) old q := by
      intro hv q
      refine (congrFun (B.mem_fallback hn hv) q).trans ?_
      simp only [fallback, Env.copyOf, Option.filter_none, hg]
    cases hw0 : contentValue (evalAll σ v E.st) t.before with
    | none =>
      obtain ⟨h1, h2⟩ := B.entries_none hw0 _ _ _ hrows
      cases hv : contentValue (evalAll σ v E.st) name with
      | none => exact (hback hv q).trans (h2 q)
      | some z =>
        obtain ⟨o, ho⟩ := B.stored_old hn hv
        rw [h1] at ho
        cases ho
    | some w0 =>
      obtain ⟨w', rows', hmem, hval, hsub, hcase⟩ := B.entries_held hP hbef hw0 _ _ _ hrows
      have hpart : ∀ row ∈ rows, writesPart row = true := List.all_eq_true.1 hparts
      rcases hcase with ⟨h3, rfl⟩ | ⟨p, el', a, W, hch, hobs⟩
      · cases hv : contentValue (evalAll σ v E.st) name with
        | none => rw [hback hv q, hmem q, B.mem_named hw0 hbef]
        | some z =>
          obtain ⟨o, ho⟩ := B.stored_old hn hv
          rw [(hval o ho).2] at h3
          simp [h3] at hne
      have h4 := W.typed
      rw [hel] at h4
      cases h4
      obtain ⟨a0, hl⟩ := W.lead
      have hch : Changed (fun y => ∃ r, y = p ++ r ∧ ∃ row, row ∈ rows' ∧ RowPart σ (fun _ => none) el a row r) w0 w' := by
        refine hch.mono ?_
        rintro y ⟨r, he, row, hr, x, hx, hsup, rfl⟩
        obtain ⟨hpath, _, hsel⟩ := writesPart_spec (hpart row (hsub row hr))
        obtain ⟨t', cty', b', r', h1, h2, h3, h4⟩ := region_part _ (by rw [hpath]; rfl) hsel hx hsup
        rw [hpath] at h1
        cases h1
        rw [Writes.at_nil] at h2
        cases h2
        rw [List.nil_append] at h3
        rw [h3] at he
        exact ⟨r', he, row, hr, h4⟩
      obtain ⟨c, hc, hwin⟩ := changed_child (fun r hr => by
        obtain ⟨row, h5, h6⟩ := hr
        exact rowPart_ne B.laws h6 (writesPart_spec (hpart row (hsub row h5))).2.2) hch W.holds
      have hwide : Changed (fun y => ∃ r, y = p ++ r) w0 w' := hch.mono fun y hy => by
        obtain ⟨r, he, _⟩ := hy
        exact ⟨r, he⟩
      let zone := fun row => rowPart σ el (some (lenAlong t.before P)) [lenAlong t.before P, lenAlong name P] row
      have hoff : ∀ b : ZBound, ZBound.val E.labels (E.mem v (evalAll σ v E.st)) { b with off := b.off - 1 } =
          ZBound.val E.labels (E.mem v (evalAll σ v E.st)) b - 1 := fun b => val_off _ b 1
      have hfar : ∀ y ∈ rows.map zone,
          ¬ (y.below P).touched σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) T q := by
        intro y hy ht
        obtain ⟨row, hr, rfl⟩ := List.mem_map.1 hy
        exact Bool.noConfusion ((hq _ (List.mem_map.2 ⟨row, hr, rfl⟩)).symm.trans (hits_of_touches B.labels ht))
      have hlen := B.len_path (B.mem_named hw0 hbef) hst hl W.holds
      -- the version is the one the entries make
      have same : (∀ q, E.mem v (evalAll σ v E.st) name q = leaf σ E.labels q w' T) →
          leaf σ E.labels q w' T = leaf σ E.labels q w0 T := by
        intro hself
        have hnew := B.len_path hself hst hl hc
        refine below_steady B.laws (val := ZBound.val E.labels (E.mem v (evalAll σ v E.st))) (sub := E.subs v)
          (fun y => sub_bounds _ y) (beside_of hbes) hst hl hwide W.holds hc (zs := rows.map zone) hfar fun q' hq' => ?_
        exact region_leaf B.laws hoff W.beside hwin (fun row hr => (writesPart_spec (hpart row (hsub row hr))).2.2)
          hlen hnew fun row hr => hq' (zone row) (List.mem_map.2 ⟨row, hsub row hr, rfl⟩)
      rw [B.mem_named hw0 hbef]
      cases hv : contentValue (evalAll σ v E.st) name with
      | none =>
        have hself := fun q => (hback hv q).trans (hmem q)
        exact (hself q).trans (same hself)
      | some z =>
        have hself : ∀ q, E.mem v (evalAll σ v E.st) name q = leaf σ E.labels q z T := B.mem_content hn hv
        obtain ⟨o, ho, hput⟩ := B.stored_row hn hv hw0 W hat
        obtain ⟨h5, h6⟩ := hval o ho
        subst h5
        rcases hput with ⟨rfl, _⟩ | ⟨os, ws, res, b, hstored, hoi, hb, hput⟩
        · exact (hself q).trans (same hself)
        · have hrow : ∀ row ∈ ws0, row ∈ rows := by
            intro row hr
            obtain ⟨row', h7, h8⟩ := List.any_eq_true.1 (List.all_eq_true.1 hin row hr)
            rw [beq_iff_eq.1 h8] at h7
            exact h7
          obtain ⟨hz, hch2⟩ := putPart_spec hput
          obtain ⟨⟨h1, h2, h4⟩, h7, h8, h9⟩ := B.laws.row_keeps call.callee call.op x os ws res a b i j el hop hstored hx
            hoi hb fun row hr he => (writesPart_spec (hpart row (hrow row (by rw [hwrites]; exact hr)))).2.2 (by rw [he])
          rw [← hwrites] at h7 h8
          have K : RowKept σ ws0 el a b := ⟨h1, h2, h4, h7, h8, h9⟩
          have hnew := B.len_path hself hst hl hz
          rw [hself q]
          refine below_steady B.laws (val := ZBound.val E.labels (E.mem v (evalAll σ v E.st))) (sub := E.subs v)
            (fun y => sub_bounds _ y) (beside_of hbes) hst hl (hwide.trans hch2) W.holds hz (zs := rows.map zone) hfar
            fun q' hq' => ?_
          exact window_leaf B.laws hoff K (fun row hr => ⟨hpart row (hrow row hr), hobs row (by
            rw [h6]
            exact hrow row hr)⟩) hlen hnew fun row hr => hq' (zone row) (List.mem_map.2 ⟨row, hrow row hr, rfl⟩)
  · cases hk

/-- A version of a call whose windows fields lead to holds what the one before
the call holds along each path that touches no part the call writes. -/
theorem Base.fields_mem (B : Base E v entry now hist) {name old : String} {call : TableCall} {i : Nat} {t : TableTarget}
    {T : σ.Ty} {k : String × List Zone}
    (hk : E.fieldZones ⟨name, .ver (.stored old call i t), T⟩ t = some k) {q : List PathVal}
    (hq : ∀ z ∈ k.2, z.hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) T q = false) :
    E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) k.1 q := by
  unfold Env.fieldZones at hk
  dsimp only at hk
  obtain ⟨ls, hls, hk⟩ := Option.bind_eq_some_iff.1 hk
  split at hk
  · next hc =>
    obtain ⟨zs, hzs, he⟩ := Option.map_eq_some_iff.1 hk
    cases he
    show E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) t.before q
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hbes, hbef⟩, hap⟩ := hc
    have hbef := named_ty B.laws hbef
    cases hw0 : contentValue (evalAll σ v E.st) t.before with
    | none => exact (B.calls_none hw0 _ _ _ hls).2 q
    | some w0 =>
      obtain ⟨w', ls', hsub, C, hmem, _⟩ := B.calls_held hbef hw0 (beside_of hbes) _ _ _ hls
      rw [hmem q, B.mem_named hw0 hbef]
      refine C.kept (val := ZBound.val E.labels (E.mem v (evalAll σ v E.st))) (len := lenAt t.before)
        (new := lenAt name) B.laws (fun b => val_off _ b 1) (fun l hl l' hl' => ?_)
        (fun P p ty c hf hc => Base.len_held (B.mem_named hw0 hbef) hf hc)
        (fun P p ty c hf hc => Base.len_held hmem hf hc) fun l hl p ty hf ht => ?_
      · have h1 := List.all_eq_true.1 (List.all_eq_true.1 hap l (hsub l hl)) l' (hsub l' hl')
        rw [Bool.or_eq_true, beq_iff_eq] at h1
        exact h1
      · obtain ⟨z, hz, he⟩ := opt_mapM_of hzs l (hsub l hl)
        rw [hf] at he
        cases he
        exact Bool.noConfusion ((hq _ hz).symm.trans (hits_of_touches B.labels ht))
  · cases hk

/-- A version a call leaves holds what the version found for it holds along each
path that touches none of the parts found. -/
theorem Base.part_mem (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {k : String × List Zone}
    (hk : E.partZones n = some k) {q : List PathVal}
    (hq : ∀ z ∈ k.2, z.hits σ E.labels (ZBound.val E.labels (E.mem v (evalAll σ v E.st))) n.ty q = false) :
    E.mem v (evalAll σ v E.st) n.name q = E.mem v (evalAll σ v E.st) k.1 q := by
  obtain ⟨name, kind, T⟩ := n
  unfold Env.partZones at hk
  dsimp only at hk hq ⊢
  split at hk
  · next old before src row =>
    obtain ⟨P, hP, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨⟨tf, cty⟩, hfs, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨hc, hk⟩ := of_ite_some hk
    cases hk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hpath, hsel⟩, hbes⟩, hold⟩, hbef⟩, hlen⟩ := hc
    cases hv : contentValue (evalAll σ v E.st) name with
    | none =>
      refine (congrFun (B.mem_fallback hn hv) q).trans ?_
      simp only [fallback, Env.copyOf, Option.filter_none]
    | some w =>
      refine B.region_zone hn hv hP hfs hpath (bne_iff_ne.1 hsel) (beside_of hbes) (named_ty B.laws hold)
        (named_ty B.laws hbef) ?_ (fun b hb => ?_) (hq _ List.mem_cons_self)
      · rw [Bool.or_eq_true, beq_iff_eq] at hlen
        refine hlen.imp_right fun h m hm => ?_
        rw [hm] at h
        exact beq_iff_eq.1 h
      · obtain ⟨h, hb⟩ := of_ite_some hb
        cases hb
        rw [Bool.or_eq_true, beq_iff_eq] at h
        exact ⟨rfl, h.imp_right fun h => by simpa using h⟩
  · next old call i t =>
    split at hk
    · next g hg =>
      cases hk
      exact B.growth_mem hn hg hq
    split at hk
    · next k' hk' =>
      cases hk
      exact B.fields_mem hk' hq
    · exact B.window_mem hn (by assumption) hk hq
  · cases hk

theorem Base.part_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {n : SNode σ} (hn : n ∈ E.st.nodes) {k : String × List Zone}
    (hk : E.partZones n = some k) {self o : Nat} (hself : E.ver (.node n.name) = .ok self)
    (hold : E.ver (.node k.1) = .ok o) {cs : List (List ChangedShape)} (hcs : k.2.mapM (zoneTr E n.ty) = .ok cs)
    (js : List Der.Join) : Der.VerDef.holds J self js (.kept o cs.flatten) := by
  refine kept_holds fun q hq => ?_
  rw [ver_mem hJ hself, ver_mem hJ hold]
  refine B.part_mem hn hk fun z hz => Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨c, hc, ht⟩ := tr_mapM_of hcs hz
  obtain ⟨s, hs, h1⟩ := List.any_eq_true.1 (B.zone_touches hJ ht h)
  exact Bool.noConfusion (hq.symm.trans (List.any_eq_true.2 ⟨s, List.mem_flatten.2 ⟨c, hc, hs⟩, h1⟩))

/-- Each definition the problem gives a version holds, where every join's
number is its selector. -/
theorem Base.vers_hold (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {js : List Der.Join} (hjs : ∀ jn ∈ js, jn.id = jn.sel)
    {n : SNode σ} (hn : n ∈ E.st.nodes) {ds : List (Nat × Der.VerDef)} (h : verTr E n = .ok ds) :
    ∀ d ∈ ds, Der.VerDef.holds J d.1 js d.2 := by
  unfold verTr at h
  obtain ⟨self, hself, h'⟩ := bind_ok h
  clear h
  have h := h'
  clear h'
  cases hc : E.copyOf n with
  | some c =>
    rw [hc] at h
    dsimp only at h
    obtain ⟨ver, hver, h⟩ := bind_ok h
    obtain ⟨p, hp, h⟩ := bind_ok h
    cases pure_ok h
    intro d hd
    cases List.mem_singleton.1 hd
    refine write_holds (fun q h1 _ => Bool.noConfusion (show true = false from h1)) (fun ver' path rest he => ?_)
      (fun a he => by cases he)
    cases he
    rw [ver_mem hJ hself, ver_mem hJ hver]
    exact B.copy hn hc (B.pathTr_val hJ hp) rest
  | none =>
    rw [hc] at h
    obtain ⟨name, kind, ty⟩ := n
    dsimp only at h hself
    split at h
    · split at h
      · next x source =>
        obtain ⟨o, ho, h⟩ := bind_ok h
        cases pure_ok h
        intro d hd
        cases List.mem_singleton.1 hd
        refine write_holds (fun q h1 _ => Bool.noConfusion (show true = false from h1))
          (fun ver' path rest he => ?_) (fun a he => by cases he)
        cases he
        rw [ver_mem hJ hself, ver_mem hJ ho]
        obtain ⟨link, check⟩ := Option.filter_eq_some_iff.mp source
        obtain ⟨w, input, result⟩ := B.facts.back_source B.laws B.wf link
        have typed : E.st.tyOf x = some ty := by
          cases ht : E.st.tyOf x with
          | none => rw [ht] at check; cases check
          | some t =>
            rw [ht, Option.any_some] at check
            exact congrArg some (B.laws.same_ty ty t check).symm
        exact (B.mem_content hn (Growing.contentValue_of result) rest).trans
          (B.mem_named (Growing.contentValue_of input) typed rest).symm
      · cases pure_ok h
        intro d hd
        cases hd
    · next tag fields =>
      split at h
      · next hb => exact B.fields_hold hJ hn hb js fields 0 ds rfl h
      · cases h
    · next old place w =>
      split at h
      · next ho =>
        obtain ⟨p, hp, h⟩ := bind_ok h
        obtain ⟨o, hold, h⟩ := bind_ok h
        obtain ⟨w', hw, h⟩ := bind_ok h
        cases pure_ok h
        intro d hd
        cases List.mem_singleton.1 hd
        exact B.write_hold hJ hn ho hself hp hold hw js
      · cases h
    · next j ins =>
      split at h
      · next ht =>
        obtain ⟨a, ha, h⟩ := bind_ok h
        obtain ⟨ws, hws, h⟩ := bind_ok h
        cases pure_ok h
        intro d hd
        cases List.mem_singleton.1 hd
        exact B.joined_hold hJ hn ht hself ha hws hjs
      · cases h
    · next c choice chosen other =>
      split at h
      · next ht =>
        rw [Bool.and_eq_true] at ht
        obtain ⟨a, ha, h⟩ := bind_ok h
        obtain ⟨os, hos, h⟩ := bind_ok h
        split at h
        · next place hplace =>
          obtain ⟨o, ho, h⟩ := bind_ok h
          obtain ⟨new, hnew, h⟩ := bind_ok h
          obtain ⟨p, hp, h⟩ := bind_ok h
          cases pure_ok h
          have hnames := selectCases_names (node?_of_mem B.names hn) ht.1
          obtain ⟨h1, h2⟩ := B.taken_hold hJ hn hnames ht.2 hplace hself hnew hp ho js
          intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact B.cond_hold hJ hn ht.2 hself ha hos h1 hjs
          · cases List.mem_singleton.1 hd
            exact h2
        · split at h
          · next zs hz =>
            obtain ⟨o, ho, h⟩ := bind_ok h
            obtain ⟨new, hnew, h⟩ := bind_ok h
            obtain ⟨cs, hcs, h⟩ := bind_ok h
            cases pure_ok h
            have hnames := selectCases_names (node?_of_mem B.names hn) ht.1
            obtain ⟨h1, h2⟩ := B.head_hold hJ hn hnames ht.2 hz hself hnew hcs ho js
            intro d hd
            rcases List.mem_cons.1 hd with rfl | hd
            · exact B.cond_hold hJ hn ht.2 hself ha hos h1 hjs
            · cases List.mem_singleton.1 hd
              exact h2
          · obtain ⟨new, hnew, h⟩ := bind_ok h
            cases pure_ok h
            intro d hd
            cases List.mem_singleton.1 hd
            exact B.cond_hold hJ hn ht.2 hself ha hos (B.chosen_hold hJ hn ht.2 hself hnew) hjs
      · cases h
    · next reads selection =>
      split at h
      · cases pure_ok h
        intro d hd
        cases hd
      · next hc =>
        obtain ⟨a, ha, h⟩ := bind_ok h
        obtain ⟨ds', hds, h⟩ := bind_ok h
        cases pure_ok h
        exact B.refRead_hold hJ hn (Bool.eq_false_iff.2 hc) hself ha hds hjs
    · split at h
      · next k hk =>
        obtain ⟨o, hold, h⟩ := bind_ok h
        cases pure_ok h
        intro d hd
        cases List.mem_singleton.1 hd
        exact B.header_hold hJ hn hk hself hold js
      · cases pure_ok h
        intro d hd
        cases hd
    · split at h
      · next k hk =>
        obtain ⟨o, hold, h⟩ := bind_ok h
        obtain ⟨cs, hcs, h⟩ := bind_ok h
        cases pure_ok h
        intro d hd
        cases List.mem_singleton.1 hd
        exact B.part_hold hJ hn hk hself hold hcs js
      split at h
      · next k hk =>
        obtain ⟨p, hp, h⟩ := bind_ok h
        obtain ⟨o, hold, h⟩ := bind_ok h
        cases pure_ok h
        intro d hd
        cases List.mem_singleton.1 hd
        exact B.kept_hold hJ hn hk hself hp hold js
      · split at h
        · next k hk =>
          obtain ⟨o, hold, h⟩ := bind_ok h
          obtain ⟨cs, hcs, h⟩ := bind_ok h
          obtain ⟨w, hw, h⟩ := bind_ok h
          cases pure_ok h
          intro d hd
          cases List.mem_singleton.1 hd
          exact B.run_hold hJ hn hk hself hold hcs hw js
        · split at h
          · next k hk =>
            obtain ⟨o, hold, h⟩ := bind_ok h
            obtain ⟨cs, hcs, h⟩ := bind_ok h
            cases pure_ok h
            intro d hd
            cases List.mem_singleton.1 hd
            exact B.changed_hold hJ hn (B.elementZones_from hn hk) (B.element_changed hn (c := []) rfl hk) hself hold hcs js
          · cases pure_ok h
            intro d hd
            cases hd

/-! ## Joins -/

theorem tookTr_ok {t : Took} {l : Lit} (h : tookTr E t = .ok l) :
    ∃ a, E.key (.join t.join) = .ok a ∧ l = .eq (Affine.var a - Affine.ofConst (t.input : Int)) := by
  unfold tookTr at h
  cases ha : E.key (.join t.join) with
  | error m => rw [ha] at h; cases h
  | ok a =>
    rw [ha] at h
    cases h
    exact ⟨a, rfl, rfl⟩

/-- An input taken holds as its selector equality exactly where the selector
is its number. -/
theorem Base.took_holds (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting}
    {M : List (String × Option Held)} {J : Interp} (hJ : Below E f v M J) {t : Took} {l : Lit}
    (h : tookTr E t = .ok l) : Lit.holds J l ↔ E.joinVal v t.join = t.input := by
  obtain ⟨a, ha, rfl⟩ := tookTr_ok h
  have h1 : J.val a = (E.joinVal v t.join : Int) := B.key_val hJ ha
  simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var, Der.Affine.eval_ofConst, h1]
  omega

theorem tr_mapM_mem {α β : Type} {g : α → Tr σ β} {xs : List α} {ws : List β} (h : xs.mapM g = .ok ws)
    {w : β} (hw : w ∈ ws) : ∃ x ∈ xs, g x = .ok w := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
  obtain ⟨x, h1, h2⟩ := (tr_mapM_at h).2 hi
  exact ⟨x, List.mem_of_getElem? h1, h2⟩

/-- The literals of a condition's inputs hold together exactly where each was
taken. -/
theorem Base.case_holds (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting}
    {M : List (String × Option Held)} {J : Interp} (hJ : Below E f v M J) {c : Cond} {ls : List Lit}
    (h : c.mapM (tookTr E) = .ok ls) (hc : E.caseHolds v c = true) : ∀ l ∈ ls, Lit.holds J l := by
  intro l hl
  obtain ⟨t, ht, h1⟩ := tr_mapM_mem h hl
  have h2 := List.all_eq_true.1 hc t ht
  exact (B.took_holds hJ h1).2 (beq_iff_eq.1 h2)

theorem getD_of {α : Type} {l : List α} {i : Nat} {x d : α} (h : l[i]? = some x) : l.getD i d = x := by
  rw [List.getD_eq_getElem?_getD, h]
  rfl

theorem joinTr_id {fs : List (List Lit × List Der.Atom)} {ls : List (List Lit × Lit)} {a : Nat} {k : Key} {jn : Der.Join}
    (h : joinTr E fs ls a k = .ok (some jn)) : jn.id = jn.sel := by
  cases k with
  | join j =>
    unfold joinTr at h
    obtain ⟨cs, _, h⟩ := bind_ok h
    cases pure_ok h
    rfl
  | select x =>
    unfold joinTr at h
    obtain ⟨cs, _, h⟩ := bind_ok h
    have h1 := pure_ok h
    split at h1
    · cases h1
    · cases h1
      rfl
  | _ => cases h

theorem Base.leftOut_holds (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting}
    {M : List (String × Option Held)} {J : Interp} (hJ : Below E f v M J) {c : Cond} {l : Lit}
    (h : leftOut E c = .ok l) (hv : v.holds c = false) : Lit.holds J l := by
  unfold leftOut at h
  split at h
  · next hc =>
    rw [List.isEmpty_iff.1 hc] at hv
    exact absurd (show true = false from hv) (by decide)
  · obtain ⟨a, ha, rfl⟩ := map_ok h
    have h2 : J.val a = if v.holds c then 1 else 0 := B.key_val hJ ha
    rw [hv] at h2
    simpa [Lit.holds, Der.Affine.eval_var] using h2

/-- What the case a join took says holds. -/
theorem Base.caseTr_holds (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting}
    {J : Interp} (hJ : Below E f v (evalAll σ v E.st) J) {ls : List (List Lit × Lit)}
    (hls : ∀ g ∈ ls, (∀ c ∈ g.1, Lit.holds J c) → Lit.holds J g.2) {j : String} {a i : Nat}
    (ha : J.val a = (E.joinVal v j : Int)) (hi : E.joinVal v j = i) {ks : List Lit} (h : caseTr E ls j a i = .ok ks) :
    ∀ l ∈ ks, Lit.holds J l := by
  subst hi
  intro l hl
  unfold caseTr at h
  obtain ⟨out, hout, h2⟩ := bind_ok h
  rw [← pure_ok h2] at hl
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨e, he, hl⟩ := tr_mapM_mem hout hl
    obtain ⟨he, hf⟩ := List.mem_filter.1 he
    rw [Bool.and_eq_true] at hf
    refine B.leftOut_holds hJ hl ?_
    cases hv : v.holds e.1 with
    | false => rfl
    | true =>
      obtain ⟨n, hn, htook⟩ := B.chooses e he hv
      have hj : e.2.1 = j := beq_iff_eq.1 hf.1
      have h3 := hf.2
      rw [← hj, (joinVal_iff (arity_recorded (c := e.1) (j := e.2.1) (is := e.2.2) he hn)).2 htook] at h3
      simp [hn] at h3
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hg, he⟩ := List.mem_filter.1 hg
    refine hls g hg fun c hc => ?_
    rw [of_decide_eq_true he] at hc
    rw [List.mem_singleton.1 hc]
    simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
      Der.Affine.eval_ofConst, ha]
    omega

/-- Each join took one of its cases. -/
theorem Base.join_holds (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting}
    {J : Interp} (hJ : Below E f v (evalAll σ v E.st) J) {fs : List (List Lit × List Der.Atom)}
    {ls : List (List Lit × Lit)} (hls : ∀ g ∈ ls, (∀ c ∈ g.1, Lit.holds J c) → Lit.holds J g.2) {a : Nat} {k : Key}
    (hk : E.keys[a]? = some k) {jn : Der.Join} (h : joinTr E fs ls a k = .ok (some jn)) : jn.holds J := by
  cases k with
  | join j =>
    unfold joinTr at h
    obtain ⟨cs, hcs, h⟩ := bind_ok h
    cases pure_ok h
    have hle := joinVal_le (E := E) (v := v) j
    have hlen := (tr_mapM_at hcs).1
    have hlt : E.joinVal v j < cs.length := by
      rw [hlen, List.length_range]
      omega
    refine ⟨E.joinVal v j, hlt, B.key_at hJ hk, ?_, fun val hval => by cases hval⟩
    intro l hl
    rw [getD_of (List.getElem?_eq_getElem hlt)] at hl
    obtain ⟨i, h1, h2⟩ := (tr_mapM_at hcs).2 (List.getElem?_eq_getElem hlt)
    rw [List.getElem?_range (by omega)] at h1
    cases Option.some.inj h1
    exact B.caseTr_holds hJ hls (B.key_at hJ hk) rfl h2 l hl
  | select x =>
    unfold joinTr at h
    obtain ⟨cs, hcs, h⟩ := bind_ok h
    have h1 := pure_ok h
    split at h1
    · cases h1
    · next hne =>
      cases h1
      have hlen := (tr_mapM_at hcs).1
      have hne' : E.selectCases x ≠ [] := by
        intro he
        rw [he] at hlen
        exact hne (by rw [List.length_eq_zero_iff.1 hlen]; rfl)
      obtain ⟨c, h2, h3⟩ := B.select_case hne'
      have hlt := (List.getElem?_eq_some_iff.1 h2).1
      rw [← hlen] at hlt
      obtain ⟨c', h4, h5⟩ := (tr_mapM_at hcs).2 (List.getElem?_eq_getElem hlt)
      rw [h2] at h4
      cases h4
      refine ⟨E.selectVal v (evalAll σ v E.st) x, hlt, B.key_at hJ hk, ?_, fun val hval => by cases hval⟩
      intro l hl
      rw [getD_of (List.getElem?_eq_getElem hlt)] at hl
      obtain ⟨l1, h6, h5⟩ := bind_ok h5
      obtain ⟨l2, h7, h5⟩ := bind_ok h5
      rw [← pure_ok h5] at hl
      rcases List.mem_append.1 hl with hl | hl
      · exact B.case_holds hJ h6 h3 l hl
      · obtain ⟨l3, h8, hl⟩ := List.mem_flatten.1 hl
        obtain ⟨t, ht, h9⟩ := tr_mapM_mem h7 h8
        obtain ⟨b, hb, h9⟩ := bind_ok h9
        exact B.caseTr_holds hJ hls (B.key_val hJ hb) (beq_iff_eq.1 (List.all_eq_true.1 h3 t ht)) h9 l hl
  | _ => cases h

/-- A condition's literals hold together exactly where the condition does. -/
theorem Base.cond_iff (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting}
    {M : List (String × Option Held)} {J : Interp} (hJ : Below E f v M J) {c : Cond} {ls : List Lit}
    (h : condTr E c = .ok ls) : (∀ l ∈ ls, Lit.holds J l) ↔ v.holds c = true := by
  unfold condTr at h
  split at h
  · next hc =>
    rw [holds_iff hc]
    refine ⟨fun hl => ?_, fun hh => B.case_holds hJ h hh⟩
    unfold Env.caseHolds
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
    have hlen := (tr_mapM_at h).1
    have hlt : i < ls.length := by
      rw [hlen]
      exact (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨t', h1, h2⟩ := (tr_mapM_at h).2 (List.getElem?_eq_getElem hlt)
    rw [hi] at h1
    cases h1
    exact beq_iff_eq.2 ((B.took_holds hJ h2).1 (hl _ (List.getElem_mem hlt)))
  · cases h

end Kernel.ObligationProblem
