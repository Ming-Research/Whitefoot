import Whitefoot.ObligationProblem.Interp
import Whitefoot.StateProof.Growing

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

namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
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
        show (labelStep L (.field f)).getD (.sel 0) :: stepsOf L g rest = _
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
        show (labelStep L (.payload u f)).getD (.sel 0) :: stepsOf L g rest = _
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

theorem defaultHeld_owned {ty : σ.Ty} {h : Held} (hd : defaultHeld σ ty = some h) : ∃ w, h = .owned w := by
  unfold defaultHeld at hd
  split at hd
  · cases hd; exact ⟨_, rfl⟩
  · cases hd; exact ⟨_, rfl⟩
  · cases hd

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

variable {E : Env σ} {v : SValuation} {entry now : Store} {hist : σ.History}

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
    obtain ⟨⟨m, el⟩, h2, hr⟩ := rel_bind_some hr
    rw [ht] at h1
    cases h1
    obtain ⟨w1, h3, h4⟩ := rel_map_some hr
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

theorem key_lt {k : Key} {a : Der.Atom} (h : E.key k = .ok a) : a < E.keys.length := by
  have h1 := key_ok h
  exact (List.getElem?_eq_some_iff.1 h1).1

/-- A list's atom has its key's value. -/
theorem Base.key_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)}
    {J : Interp} (hJ : Below E f v M J) {k : Key} {a : Der.Atom} (h : E.key k = .ok a) :
    J.val a = keyVal E f v M J.val k := by
  have hlt : a < localBase := Nat.lt_of_lt_of_le (key_lt h) B.few
  rw [hJ.val a hlt, Env.val_ok B.ordered f v M h]
  have h2 := List.all_eq_true.1 B.ordered (k, a) (List.mk_mem_zipIdx_iff_getElem?.2 (key_ok h))
  exact keyVal_congr (i := a) h2 fun b hb => (hJ.val b (Nat.lt_trans hb hlt)).symm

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
      rw [B.copy hmem hcm (B.pathTr_val hJ hp) q, ih c.1 o' ho]
      simp only [List.map_append, List.append_assoc]
    · obtain ⟨k, hk, rfl⟩ := map_ok h
      rw [ver_mem hJ hk]
      rfl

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
  read : ∀ x ∈ C.read, ∃ e w, f.lookup x = some e ∧ e.held = .owned w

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
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨w, hw, _⟩ := B.typed n.name (by simpa using h) n (node?_of_mem B.names hn) ⟨sv, hk⟩
    rw [Growing.contentValue_some hw]
    rfl
  · obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hcond : v.holds f.cond = true := by
      unfold SValuation.holds at hc ⊢
      rw [List.all_eq_true] at hc h2 ⊢
      exact fun t ht => hc t (by simpa using h2 t ht)
    refine (B.facts f hf hcond).2 ?_ n.name (by simpa using h3) ?_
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
  bound := U.bound
  term := by
    intro t a h hb z hz
    rw [B.key_val U.toBelow h]
    have h1 : evalVal σ.toRelSetting g t =
        evalVal σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) t := by
      have h2 := Frames.evalVal_agree g [] t fun y hy => by
        have h3 : (C.bound.lookup y).isSome = false := by
          rw [List.any_eq_false] at hb
          simpa using hb y (Frames.occ_names hy)
        rw [U.bound y]
        cases h4 : C.bound.lookup y with
        | none => rfl
        | some a => rw [h4] at h3; cases h3
      rw [h2, U.frame]
      rfl
    have h2 : evalInt σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) t = some z := by
      unfold evalInt at hz ⊢
      rw [← h1]
      exact hz
    simp only [keyVal, h2, Option.getD_some]
  name := by
    intro x k ty typed hx h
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
            · have := B.valued_content U.cond hn hk hv
              rw [hc] at this
              cases this
            · rw [hh] at hv
              cases hv
        have h1 := B.origin_mem U.toBelow _ _ o ho q
        rw [← h1]
        exact B.mem_content hn (Growing.contentValue_of hc) q
      · subst hver
        obtain ⟨m, hm, rfl⟩ := map_ok (show (E.ver (.raw n.name)).map (·, []) = .ok o from ho)
        rw [ver_mem U.toBelow hm]
        simp only [verMem, node?_of_mem B.names hn, hh, leafHeld, List.map_nil, List.nil_append]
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
    rcases hor with h1 | h1 | h1 | ⟨a, h1, h2⟩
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
    · exact U.read _ h1
    · rw [B.key_val U.toBelow h1] at h2
      simp only [keyVal] at h2
      cases hw : contentValue (evalAll σ v E.st) n.name with
      | none => rw [hw] at h2; exact absurd h2 (by decide)
      | some w => exact give w (content w hw)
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
    | none => simp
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
    simp only [Env.interp, dom_ok B.laws h]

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
      rw [if_pos hs]
    · rw [if_neg, fieldsMem_at hs hn.2 h]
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
    rw [h2, if_neg]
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
      rw [List.take_succ, hk]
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

end Kernel.ObligationProblem
