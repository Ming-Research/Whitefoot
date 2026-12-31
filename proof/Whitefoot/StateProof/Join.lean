module

public import Whitefoot.StateProof.JoinStages
public import Whitefoot.StateProof.Bounds

/-!
# Piece 6 of part L8's proofs: the structure of a join (#899)

`wholeKeepsCovered_of` proves of a join before it bounds the parts of its
joined values (`joinWhole`) what `JoinKeepsCovered` says of the join, from
`WholeBoundsHold` and `WholeExtends`: an arrival that took one of a join's
inputs, and that the input's state covers, is covered by the join under the
same valuation. `StateProof/JoinParts.lean` adds the last stage.

- The basis does not leave the input out: every fact it reads is true at
  the arrival, and the theory step is sound where the stores hold the named
  consts at their folded values (`basis_kept`). So the join is
  made from the inputs that remain, this one among them.
- A root keeps the version the input passes, or takes a joined version
  whose content and type are those of the version the input passes
  (`Take.rootJoined`), so it agrees with the stores as it did
  (`rootAgreement_moved`).
- A fact comes from the input taken, from another input under a literal the
  arrival makes false, from a joined value or from a bound of the join. A
  joined value is made only where the input taken has a value of the place
  whose type's facts it holds with no condition, so it has that value's
  content (`read_placed`, `measure_placed`), and its facts are true of it.
- `WholeBoundsHold` gives the bounds and the carried forms.

The file reads the lemmas of `StateProof/JoinStages.lean`,
`StateProof/Bounds/`, `StateProof/Growing.lean`, `StateProof/Values.lean` and
`StateProof/Basics.lean`.
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what the piece may take.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace JoinCovered

open Growing ValueActs JoinStages
open CallReads (Prefixed prefixed_more unused_prefixed prefixed_ne_entry)
open Bounds (nodup_of_noRepeat wf_alias wf_kinds node_unique measureAt_node measuresOf_of_at extentOf_node)

variable {σ : StateSetting}

/-! ### A state within a well-formed one -/

theorem read_has {st : State σ} (hw : st.WellFormed = true) {n : SNode σ} (hn : n ∈ st.nodes) {y : String}
    (hy : y ∈ n.reads) : st.has y = true := by
  obtain ⟨m, hm, he⟩ := readsOlder_mem _ (wf_parts hw).2.1 n hn y hy
  rw [← he]
  exact has_of_mem hm

theorem node_eq {m : SNode σ} {k : NodeKind} (h : m.kind = k) : m = ⟨m.name, k, m.ty⟩ := by
  obtain ⟨_, _, _⟩ := m
  cases h
  rfl

theorem isVer_of_node {st : State σ} (hw : st.WellFormed = true) {n : SNode σ} (hn : n ∈ st.nodes) {k : Ver}
    (hk : n.kind = .ver k) : st.isVer n.name = true := by
  unfold State.isVer
  rw [node?_of_mem (wf_parts hw).1 hn, node_eq hk]

theorem within_node? {S J : State σ} (hJ : J.WellFormed = true) (hsub : ∀ n ∈ S.nodes, n ∈ J.nodes) {x : String}
    (hx : S.has x = true) : S.node? x = J.node? x := by
  obtain ⟨n, hn, he⟩ := node_of_has hx
  rw [← he, node?_of_sub hsub (wf_parts hJ).1 hn, node?_of_mem (wf_parts hJ).1 (hsub n hn)]

theorem within_tyOf {S J : State σ} (hJ : J.WellFormed = true) (hsub : ∀ n ∈ S.nodes, n ∈ J.nodes) {x : String}
    (hx : S.has x = true) : S.tyOf x = J.tyOf x := by
  unfold State.tyOf
  rw [within_node? hJ hsub hx]

/-- A state a larger one is grown from names no older value by the name of
a node of the larger. -/
theorem canon_within {S J : State σ} (hJ : J.WellFormed = true) (hS : Grows S J) {x : String}
    (hx : J.has x = true) : S.canon x = x := by
  unfold State.canon
  cases h : S.aliases.lookup x with
  | none => rfl
  | some b =>
    have h1 := wf_alias hJ (x, b) (hS.aliases.subset (mem_of_lookup _ h))
    dsimp only at h1
    rw [hx] at h1
    cases h1

theorem readable_within {S J : State σ} (hJ : J.WellFormed = true) (hS : Grows S J) : Readable S := by
  have hsub : ∀ n ∈ S.nodes, n ∈ J.nodes := fun _ hn => hS.nodes.subset hn
  refine ⟨fun n hn => canon_within hJ hS (has_of_mem (hsub n hn)), ?_, ?_⟩
  · intro ver nm y t h
    have hm := List.mem_of_find?_eq_some h
    obtain ⟨n, hn, he, hk⟩ := wf_value hJ (hsub _ hm)
    obtain ⟨xs, hxs⟩ := hS.nodes
    have hro : readsOlder S.nodes = true := readsOlder_suffix xs (by rw [hxs]; exact (wf_parts hJ).2.1)
    obtain ⟨n', hn', he'⟩ := readsOlder_mem _ hro _ hm y List.mem_cons_self
    have hs : n' = n := node_unique hJ (hsub _ hn') hn (he'.trans he.symm)
    rw [hs] at hn'
    exact ⟨n, hn', he, hk⟩
  · obtain ⟨xs, hxs⟩ := hS.nodes
    refine noRepeat_suffix (xs.map (·.name)) ?_
    rw [← List.map_append, hxs]
    exact (wf_parts hJ).1

theorem termOf_within {S J : State σ} (hJ : J.WellFormed = true) (hS : Grows S J) {n : SNode σ}
    (hn : n ∈ S.nodes) : S.termOf n.name = J.termOf n.name := by
  have hx := has_of_mem (hS.nodes.subset hn)
  unfold State.termOf
  rw [canon_within hJ hS hx, canon_within hJ (Grows.refl J) hx,
    within_node? hJ (fun _ h => hS.nodes.subset h) (has_of_mem hn)]

/-! ### What an input reads of a place -/

theorem filter_some_holds {α : Type} {p : α → Bool} {o : Option α} {a : α} (h : o.filter p = some a) :
    p a = true := by
  cases o with
  | none => simp [Option.filter] at h
  | some b =>
    cases hp : p b with
    | false => simp [Option.filter, hp] at h
    | true =>
      have hb : b = a := by simpa [Option.filter, hp] using h
      rw [← hb]
      exact hp

theorem content_ranged {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {h : Held}
    (hc : contentIn (evalAll σ v st) n.name = some h) : inTypeRange σ h n.ty = true := by
  rw [node_content hw v hn, evalNode_val hk] at hc
  exact filter_some_holds (p := fun x => inTypeRange σ x n.ty) hc

theorem readContent_at {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {a b : String}
    (hc : contentIn memo a = contentIn memo b) (ht : tyOf a = tyOf b) (p : SPath) :
    readContent σ memo tyOf a p = readContent σ memo tyOf b p := by
  have hv : contentValue memo a = contentValue memo b := by
    unfold contentValue
    rw [hc]
  unfold readContent
  rw [hc, hv, ht]

theorem wf_valueTy (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {nm y : String} {t : σ.Ty}
    (hn : (⟨nm, .ver (.value y), t⟩ : SNode σ) ∈ st.nodes) : st.tyOf y = some t := by
  have hk := wf_kinds hw
  unfold State.nodeKinds at hk
  simp only [Bool.and_eq_true] at hk
  have h1 : (st.isVal y && (st.tyOf y).any (σ.sameTy t)) = true := List.all_eq_true.1 hk.2 _ hn
  simp only [Bool.and_eq_true] at h1
  cases ht : st.tyOf y with
  | none => rw [ht] at h1; cases h1.2
  | some u =>
    rw [ht] at h1
    rw [hl.same_ty t u h1.2]

theorem wf_readTy (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {nm u : String} {p : SPath}
    {t : σ.Ty} (hn : (⟨nm, .val (.read u p), t⟩ : SNode σ) ∈ st.nodes) :
    st.isVer u = true ∧ (st.tyOf u).bind (fun ty => pathTy σ ty p) = some t := by
  have hk := wf_kinds hw
  unfold State.nodeKinds at hk
  simp only [Bool.and_eq_true] at hk
  have h1 : (st.isVer u && ((st.tyOf u).bind fun ty => pathTy σ ty p).any fun ty => σ.sameTy ty t) = true :=
    List.all_eq_true.1 hk.2 _ hn
  simp only [Bool.and_eq_true] at h1
  refine ⟨h1.1, ?_⟩
  cases ht : (st.tyOf u).bind fun ty => pathTy σ ty p with
  | none => rw [ht] at h1; cases h1.2
  | some s =>
    rw [ht] at h1
    rw [hl.same_ty s t h1.2]

/-- The read of a version along a path has a content of the type it has
there, and the state holds what the read names. -/
structure InputValue (st : State σ) (v : SValuation) (e : String) (p : SPath) (c : Held) (ty : σ.Ty) : Prop where
  version : st.has e = true
  subs : ∀ x ∈ p.subscripts, st.has x = true
  read : readContent σ (evalAll σ v st) st.tyOf e p = some c
  typed : (st.tyOf e).bind (fun t => pathTy σ t p) = some ty
  ranged : inTypeRange σ c ty = true

theorem valueOf_isVal {st : State σ} (hw : st.WellFormed = true) {e x : String} (h : st.valueOf e = some x) :
    st.isVal x = true := by
  unfold State.valueOf at h
  split at h
  · next nm x0 t hnode =>
    obtain ⟨n, hn, he, sv, hk⟩ := wf_value hw (List.mem_of_find?_eq_some hnode)
    have hx : st.canon x0 = x0 := by
      rw [← he]
      exact wf_canon hw n hn
    rw [hx] at h
    have h' : x0 = x := Option.some.inj h
    rw [← h', ← he]
    exact isVal_of_node (wf_parts hw).1 hn hk
  · obtain ⟨n, hf, hx⟩ := Option.map_eq_some_iff.1 h
    have hp := List.find?_some hf
    split at hp
    · next u hk =>
      rw [← hx]
      exact isVal_of_node (wf_parts hw).1 (List.mem_of_find?_eq_some hf) hk
    · cases hp

/-- The value a state names for the whole of a version is the version's
content. -/
theorem valueOf_read (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {e x : String}
    (h : st.valueOf e = some x) {c : Held} (hc : contentIn (evalAll σ v st) x = some c) :
    ∃ ty, InputValue st v e [] c ty ∧ st.tyOf x = some ty := by
  unfold State.valueOf at h
  split at h
  · next nm x0 t hnode =>
    have hm := List.mem_of_find?_eq_some hnode
    have hnm : nm = e := name_of_node? hnode
    obtain ⟨n, hn, he, sv, hk⟩ := wf_value hw hm
    have hx : st.canon x0 = x0 := by
      rw [← he]
      exact wf_canon hw n hn
    rw [hx] at h
    have h' : x0 = x := Option.some.inj h
    rw [← h'] at hc
    have hty := wf_valueTy hl hw hm
    have hnt : n.ty = t := by
      have h2 := tyOf_of_mem (wf_parts hw).1 hn
      rw [he, hty] at h2
      exact (Option.some.inj h2).symm
    have het : st.tyOf e = some t := by
      rw [← hnm]
      exact tyOf_of_mem (wf_parts hw).1 hm
    refine ⟨t, ⟨has_of_node? hnode, fun _ hy => (by cases hy), ?_, by rw [het]; rfl, ?_⟩,
      by rw [← h']; exact hty⟩
    · show contentIn (evalAll σ v st) e = some c
      have h3 : contentIn (evalAll σ v st) nm = contentIn (evalAll σ v st) x0 := node_content hw v hm
      rw [← hnm, h3]
      exact hc
    · rw [← hnt]
      rw [← he] at hc
      exact content_ranged hw hn hk hc
  · obtain ⟨n, hf, hx⟩ := Option.map_eq_some_iff.1 h
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    split at hp
    · next u hk =>
      have hu : u = e := beq_iff_eq.1 hp
      rw [hu] at hk
      rw [← hx] at hc
      have hm' := hm
      rw [node_eq hk] at hm'
      obtain ⟨h1, h2⟩ := wf_readTy hl hw hm'
      have h3 := val_content hw hm hk hc
      rw [node_eq hk] at h3
      exact ⟨n.ty, ⟨has_of_isVer h1, fun _ hy => (by cases hy), h3, h2, content_ranged hw hm hk hc⟩,
        by rw [← hx]; exact tyOf_of_mem (wf_parts hw).1 hm⟩
    · cases hp

/-- A measure a state names of a read of a version is a measure of that
read's content. -/
theorem measureAt_read (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {v : SValuation}
    (hms : ∀ n ∈ st.nodes, ∀ x m, n.kind = .val (.measure x m) → σ.sameTy n.ty (σ.int 64 false) = true)
    {e y m : String} {p : SPath} (h : st.measureAt? e p m = some y)
    (hc : (contentIn (evalAll σ v st) y).isSome = true) :
    ∃ w ty z, InputValue st v e p (.owned w) ty ∧ σ.measure ty m w = some z ∧
      inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true := by
  obtain ⟨y0, t, hn, hp⟩ := measureAt_node h
  have ht : t = σ.int 64 false := hl.same_ty _ _ (hms _ hn y0 m rfl)
  rw [ht] at hn
  obtain ⟨w, ty, z, hw1, hty, hz, hh⟩ := measure_content hw hn hc
  refine ⟨w, ty, z, ?_, hz, content_ranged hw hn rfl hh⟩
  rcases hp with ⟨hp, hv⟩ | ⟨t0, hm0⟩
  · obtain ⟨ty', hi, ht'⟩ := valueOf_read hl hw hv hw1
    rw [hty] at ht'
    rw [hp, Option.some.inj ht']
    exact hi
  · have hT : st.tyOf y0 = some t0 := tyOf_of_mem (wf_parts hw).1 hm0
    rw [hty] at hT
    rw [← Option.some.inj hT] at hm0
    obtain ⟨h1, h2⟩ := wf_readTy hl hw hm0
    exact ⟨has_of_isVer h1, fun x hx => read_has hw hm0 (List.mem_cons_of_mem _ hx), val_content hw hm0 rfl hw1,
      h2, content_ranged hw hm0 rfl hw1⟩

theorem measureAt_isVal {st : State σ} (hw : st.WellFormed = true) {e y m : String} {p : SPath}
    (h : st.measureAt? e p m = some y) : st.isVal y = true := by
  obtain ⟨y0, t, hn, _⟩ := measureAt_node h
  exact isVal_of_node (n := ⟨y, .val (.measure y0 m), t⟩) (wf_parts hw).1 hn rfl

/-- A value whose type's facts a state holds with no condition has a content
at each arrival the state covers. -/
theorem plain_content {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hf : FactsHold σ st v a.entry a.store a.history) {x : String} (hx : st.isVal x = true)
    (h : st.readPlain x = true) : (contentIn (evalAll σ v st) x).isSome = true := by
  unfold State.readPlain at h
  obtain ⟨f, hm, hp⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hs, hpl⟩, hn⟩ := hp
  unfold Fact.plain at hpl
  simp only [Bool.and_eq_true] at hpl
  have hcond : f.cond = [] := List.isEmpty_iff.1 hpl.1
  exact (hf f hm (by rw [hcond]; rfl)).2.1 hs x (List.contains_iff_mem.1 hn) hx

/-! ### A joined value has the content the input taken gives it -/

/-- What a join gives a root the inputs pass different versions of, at an
arrival that took an input with the version `e`. -/
structure RootJoined (j : String) (st V J : State σ) (v : SValuation) (r e : String) : Prop where
  root : st.rootVer r = some e
  version : st.has e = true
  joined : V.rootVer r = some (joinedVer j r)
  node : ∃ m ∈ V.nodes, m.name = joinedVer j r ∧ ∃ ins, m.kind = .ver (.joined j ins)
  content : contentIn (evalAll σ v J) (joinedVer j r) = contentIn (evalAll σ v J) e
  type : J.tyOf (joinedVer j r) = J.tyOf e
  formal : J.formal? r = st.formal? r
  projected : st.projectionOf r ≠ none → st.valueOf e = none ∧ st.measuresOfVer e = []

/-- What the facts about one join are proved from: the input taken and the
join are well formed, the join has the input's nodes, and the input's facts
hold at the arrival. -/
structure Placing (j : String) (st V J : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop where
  laws : StateLaws σ
  made : State.madeByTransfer (j ++ " ") = false
  wf : st.WellFormed = true
  jwf : J.WellFormed = true
  sub : ∀ n ∈ st.nodes, n ∈ J.nodes
  facts : FactsHold σ st v a.entry a.store a.history
  measures : ∀ n ∈ st.nodes, ∀ x m, n.kind = .val (.measure x m) → σ.sameTy n.ty (σ.int 64 false) = true

theorem projectionOf_congr {S T : State σ} {r : String} (h : S.formal? r = T.formal? r) :
    S.projectionOf r = T.projectionOf r := by
  unfold State.projectionOf
  rw [h]

theorem formal_grows {S J : State σ} (hS : Grows S J) (r : String) : S.formal? r = J.formal? r := by
  unfold State.formal?
  rw [hS.known, hS.names]

/-- The read of a joined version along a path the input taken reads: it has
the content the input's read has, and the facts it adds are true. -/
theorem read_placed {j : String} {st V J : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hP : Placing j st V J a v) {r e : String} (hr : RootJoined j st V J v r e) (hproj : st.projectionOf r = none)
    {S : State σ} (hV : Grows V S) {p : SPath} {c : Held} {ty : σ.Ty} (hi : InputValue st v e p c ty)
    {name : String} (hhas : S.has name = false) (hal : S.aliases.lookup name = none)
    (hne : ∀ x, name ≠ entryVerName x) (hT : Grows (S.readInto name r p) J) :
    (∃ n ∈ (S.readInto name r p).nodes, n.name = (S.readInto name r p).canon name ∧ n.ty = ty ∧
      (∃ sv, n.kind = .val sv) ∧ contentIn (evalAll σ v J) n.name = some c) ∧
    ∀ f ∈ (S.readInto name r p).facts, f ∈ S.facts ∨ FactTrue J a v f := by
  have hS : Grows S J := (readInto_grows S name r p).trans hT
  have hsubS : ∀ n ∈ S.nodes, n ∈ J.nodes := fun _ hn => hS.nodes.subset hn
  have hsubT : ∀ n ∈ (S.readInto name r p).nodes, n ∈ J.nodes := fun _ hn => hT.nodes.subset hn
  have hroot : S.rootVer r = some (joinedVer j r) := by
    unfold State.rootVer
    rw [hV.roots]
    exact hr.joined
  have hprojS : S.projectionOf r = none := by
    rw [projectionOf_congr ((formal_grows hS r).trans hr.formal)]
    exact hproj
  have heq : S.readInto name r p = S.readVer name (joinedVer j r) p := by
    unfold State.readInto
    rw [hroot]
    dsimp only
    rw [hprojS]
  have hcan : p.canonical S.canon = p :=
    canonical_self p fun x hx => canon_within hP.jwf hS (has_of_sub hP.sub (hi.subs x hx))
  obtain ⟨m, hm, hmn, ins, hmk⟩ := hr.node
  have hmS : m ∈ S.nodes := hV.nodes.subset hm
  have hSt : S.tyOf (joinedVer j r) = st.tyOf e := by
    rw [within_tyOf hP.jwf hsubS (by rw [← hmn]; exact has_of_mem hmS), hr.type,
      tyOf_cases hP.wf hP.jwf hP.sub (Or.inl hi.version)]
  have hfound : ∃ n ∈ (S.readInto name r p).nodes, n.name = (S.readInto name r p).canon name ∧ n.ty = ty ∧
      (∃ sv, n.kind = .val sv) ∧ contentIn (evalAll σ v J) n.name = some c := by
    rw [heq] at hsubT ⊢
    obtain ⟨n, hn, hname, hnty, hk, hread⟩ :=
      readVer_found (path := p) (ty := ty) hP.laws (readable_within hP.jwf hS) hhas hal
        (ver := joinedVer j r) (by rw [hcan, hSt]; exact hi.typed)
    refine ⟨n, hn, hname, hnty, hk, ?_⟩
    rw [hcan] at hread
    have hrk := (holdsRead_sub hsubT hread).stop (wf_parts hP.jwf).1 (hsubS m hmS) hmn hmk (fun _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
    have hnc : nodeContent σ v (evalAll σ v J) J.tyOf n = some c := by
      rw [node_eq hrk]
      show readContent σ (evalAll σ v J) J.tyOf (joinedVer j r) p = some c
      rw [readContent_at hr.content hr.type, readContent_sub v hP.wf hP.jwf hP.sub hi.version hi.subs]
      exact hi.read
    rw [node_content hP.jwf v (hsubT n hn), evalNode_val hrk, hnc]
    exact filter_some_of (by rw [hnty]; exact hi.ranged)
  refine ⟨hfound, fun f hf => ?_⟩
  obtain ⟨n, hn, hname, _, _, hc⟩ := hfound
  rcases (readInto_spec hP.laws (readable_within hP.jwf hS) hhas hal hne r p).facts f hf with
    h | ⟨n', hn', ⟨sv, hk⟩, hname', hs⟩
  · exact Or.inl h
  · have he : n' = n := node_unique hP.jwf (hsubT n' hn') (hsubT n hn) (hname'.trans hname.symm)
    refine Or.inr (typeFact_true hP.laws hP.jwf a (hsubT n' hn') hk ?_ hs)
    rw [he, hc]
    rfl

/-- The measure of a joined value whose content has the measure: the facts
it adds are true. -/
theorem measure_placed {j : String} {st V J : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hP : Placing j st V J a v) {S : State σ} {name measured m : String} {n : SNode σ} (hn : n ∈ S.nodes)
    (hname : n.name = S.canon name) {sv : SVal} (hk : n.kind = .val sv) {w : Owned} {z : Int}
    (hc : contentIn (evalAll σ v J) n.name = some (.owned w)) (hz : σ.measure n.ty m w = some z)
    (hrange : inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true)
    (hhas : S.has measured = false) (hne : ∀ x, measured ≠ entryVerName x)
    (hT : Grows (S.measureRead measured name m false) J) :
    ∀ f ∈ (S.measureRead measured name m false).facts, f ∈ S.facts ∨ FactTrue J a v f := by
  intro f hf
  have hS : Grows S J := (measureRead_grows S measured name m).trans hT
  have hnJ : n ∈ J.nodes := hS.nodes.subset hn
  have hsp := measureRead_spec S measured name m hhas hne false
  rcases hsp.facts f hf with h | ⟨ty', hty', h⟩
  · exact Or.inl h
  · have h1 : S.tyOf n.name = some n.ty := by
      unfold State.tyOf
      rw [node?_of_sub (fun _ h => hS.nodes.subset h) (wf_parts hP.jwf).1 hn]
      rfl
    rw [← hname] at hty' h
    rw [h1] at hty'
    rw [← Option.some.inj hty'] at h
    have hmade := hsp.made n.ty (by rw [← hname]; exact h1)
    rw [← hname] at hmade
    have hmJ := hT.nodes.subset hmade
    have hJt : J.tyOf n.name = some n.ty := tyOf_of_mem (wf_parts hP.jwf).1 hnJ
    have hcm : contentIn (evalAll σ v J) measured = some (.owned (.int 64 false z)) := by
      have h2 : contentIn (evalAll σ v J) measured =
          evalNode σ v (evalAll σ v J) J.tyOf ⟨measured, .val (.measure n.name m), σ.int 64 false⟩ :=
        node_content hP.jwf v hmJ
      have h3 : nodeContent σ v (evalAll σ v J) J.tyOf ⟨measured, .val (.measure n.name m), σ.int 64 false⟩ =
          some (.owned (.int 64 false z)) := by
        simp only [nodeContent, contentValue_of hc, hJt, hz, Option.map_some]
      rw [h2, evalNode_val rfl, h3]
      exact filter_some_of hrange
    exact Or.inr (measure_facts_true hP.laws hP.jwf a hnJ hk hJt hmJ (by rw [hcm]; rfl) h)

/-! ### The facts of the bounded places -/

theorem filterMap_full {α β : Type} {g : α → Option β} : ∀ {l : List α}, (l.filterMap g).length = l.length →
    ∀ x ∈ l, (g x).isSome = true
  | [], _, _, h => by cases h
  | y :: l, h, x, hx => by
    cases hy : g y with
    | none =>
      rw [List.filterMap_cons_none hy, List.length_cons] at h
      have h1 := List.length_filterMap_le g l
      omega
    | some b =>
      rw [List.filterMap_cons_some hy, List.length_cons, List.length_cons] at h
      rcases List.mem_cons.1 hx with he | hx
      · rw [he, hy]
        rfl
      · exact filterMap_full (Nat.succ.inj h) x hx

theorem some_of_plain {o : Option String} {st : State σ} {i : Nat}
    (h : (o.bind fun e => if st.readPlain e then some (i, e) else none).isSome = true) :
    ∃ x, o = some x ∧ st.readPlain x = true := by
  cases o with
  | none => cases h
  | some x =>
    refine ⟨x, rfl, ?_⟩
    cases hp : st.readPlain x with
    | true => rfl
    | false => simp [hp] at h

theorem bindingPlace_cases (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (acc : JoinPlaced σ)
    (r : String) (ty : σ.Ty) :
    (bindingPlace j fork remaining acc r ty).1 = acc.1 ∨
      ((bindingEnds remaining r).length = remaining.length ∧ (bindingPlace j fork remaining acc r ty).1 =
        acc.1.readInto (acc.1.unused (joinedVer j r ++ " value")) r []) := by
  unfold bindingPlace
  dsimp only
  split
  · split
    · next h => exact Or.inr ⟨beq_iff_eq.1 h, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem lengthPlace_cases (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (r : String)
    (acc : JoinPlaced σ) :
    (lengthPlace j fork remaining r acc).1 = acc.1 ∨
      ((lengthEnds remaining r).length = remaining.length ∧ ∃ name length,
        name = acc.1.unused (joinedVer j r ++ " value") ∧
        length = (acc.1.readInto name r []).unused (name ++ ".len") ∧
        (lengthPlace j fork remaining r acc).1 =
          (acc.1.readInto name r []).addValue length (.extent ((acc.1.readInto name r []).canon name))
            (σ.int 64 false)) := by
  unfold lengthPlace
  dsimp only
  split
  · split
    · next h => exact Or.inr ⟨beq_iff_eq.1 h, _, _, rfl, rfl, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem measurePlace_cases (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (r : String)
    (acc : JoinPlaced σ) (pm : SPath × String) :
    (measurePlace j fork remaining r acc pm).1 = acc.1 ∨
      ((measureEnds remaining r pm.1 pm.2).length = remaining.length ∧ ∃ name measured,
        name = acc.1.unused (joinedVer j r ++ SPath.key pm.1 ++ " value") ∧
        measured = (acc.1.readInto name r pm.1).unused (name ++ "." ++ pm.2) ∧
        (measurePlace j fork remaining r acc pm).1 =
          (acc.1.readInto name r pm.1).measureRead measured name pm.2 false) := by
  unfold measurePlace
  dsimp only
  split
  · next h => exact Or.inr ⟨beq_iff_eq.1 h, _, _, rfl, rfl, rfl⟩
  · exact Or.inl rfl

theorem bindingPlace_facts {j : String} {st V J : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hP : Placing j st V J a v) {r e : String} (hr : RootJoined j st V J v r e) (fork : State σ)
    {remaining : List (Nat × State σ)} {i : Nat} (hi : (i, st) ∈ remaining) (acc : JoinPlaced σ) (ty : σ.Ty)
    (hV : Grows V acc.1) (hJ : Grows (bindingPlace j fork remaining acc r ty).1 J) :
    ∀ f ∈ (bindingPlace j fork remaining acc r ty).1.facts, f ∈ acc.1.facts ∨ FactTrue J a v f := by
  rcases bindingPlace_cases j fork remaining acc r ty with he | ⟨hfull, he⟩
  · rw [he]
    exact fun _ hf => Or.inl hf
  · rw [he] at hJ ⊢
    have h1 : (((st.rootVer r).bind st.valueOf).bind fun e =>
        if st.readPlain e then some (i, e) else none).isSome = true := filterMap_full hfull (i, st) hi
    obtain ⟨x, hx, hp⟩ := some_of_plain h1
    rw [hr.root] at hx
    have hx' : st.valueOf e = some x := hx
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (plain_content hP.facts (valueOf_isVal hP.wf hx') hp)
    obtain ⟨ty', hin, _⟩ := valueOf_read hP.laws hP.wf hx' hc
    have hproj : st.projectionOf r = none := by
      cases hpr : st.projectionOf r with
      | none => rfl
      | some _ =>
        have h2 := (hr.projected (by rw [hpr]; exact fun h => by cases h)).1
        rw [hx'] at h2
        cases h2
    have hu := unused_apart acc.1 (joinedVer j r ++ " value") []
    exact (read_placed hP hr hproj hV hin hu.2.1 hu.2.2
      (fun y => prefixed_ne_entry hP.made (unused_prefixed _ (prefixed_more (joinedVer_prefixed j r) _) []) y) hJ).2

theorem lengthPlace_facts {j : String} {st V J : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hP : Placing j st V J a v) {r e : String} (hr : RootJoined j st V J v r e) (fork : State σ)
    {remaining : List (Nat × State σ)} {i : Nat} (hi : (i, st) ∈ remaining) (acc : JoinPlaced σ)
    (hV : Grows V acc.1) (hJ : Grows (lengthPlace j fork remaining r acc).1 J) :
    ∀ f ∈ (lengthPlace j fork remaining r acc).1.facts, f ∈ acc.1.facts ∨ FactTrue J a v f := by
  rcases lengthPlace_cases j fork remaining r acc with he | ⟨hfull, name, length, hname, hlength, he⟩
  · rw [he]
    exact fun _ hf => Or.inl hf
  · rw [he] at hJ ⊢
    have h1 : (((st.rootVer r).bind st.extentOf?).bind fun y =>
        if st.readPlain y then some (i, y) else none).isSome = true := filterMap_full hfull (i, st) hi
    obtain ⟨x, hx, hp⟩ := some_of_plain h1
    rw [hr.root] at hx
    have hx' : st.extentOf? e = some x := hx
    obtain ⟨y, t, hn, hy, ht⟩ := extentOf_node hx'
    have ht' : t = σ.int 64 false := hP.laws.same_ty _ _ ht
    subst ht'
    have hxv : st.isVal x = true :=
      isVal_of_node (n := ⟨x, .val (.extent y), σ.int 64 false⟩) (wf_parts hP.wf).1 hn rfl
    obtain ⟨h0, hc0⟩ := Option.isSome_iff_exists.1 (plain_content hP.facts hxv hp)
    obtain ⟨c, k, hc, hk, hh0⟩ := extent_content hP.wf hn hc0
    subst hh0
    have hrange : inTypeRange σ (.owned (.int 64 false (Int.ofNat k))) (σ.int 64 false) = true :=
      content_ranged hP.wf hn rfl hc0
    obtain ⟨ty, hin, _⟩ := valueOf_read hP.laws hP.wf hy hc
    have hproj : st.projectionOf r = none := by
      cases hpr : st.projectionOf r with
      | none => rfl
      | some _ =>
        have h2 := (hr.projected (by rw [hpr]; exact fun h => by cases h)).1
        rw [hy] at h2
        cases h2
    have hnamed : Prefixed j name := by
      rw [hname]
      exact unused_prefixed _ (prefixed_more (joinedVer_prefixed j r) _) []
    have hu : acc.1.has name = false ∧ acc.1.aliases.lookup name = none := by
      rw [hname]
      exact (unused_apart acc.1 _ []).2
    have hu' : (acc.1.readInto name r []).has length = false := by
      rw [hlength]
      exact (unused_apart _ _ []).2.1
    obtain ⟨⟨n, _, hnn, _, _, hcn⟩, hfacts⟩ := read_placed hP hr hproj hV hin hu.1 hu.2
      (fun y => prefixed_ne_entry hP.made hnamed y) ((addValue_grows _ _ _ _).trans hJ)
    have hmJ : (⟨length, .val (.extent ((acc.1.readInto name r []).canon name)), σ.int 64 false⟩ : SNode σ) ∈
        J.nodes := by
      refine hJ.nodes.subset ?_
      rw [addValue_new_nodes _ _ _ _ hu']
      exact List.mem_cons_self
    have hcm : contentIn (evalAll σ v J) length = some (.owned (.int 64 false (Int.ofNat k))) := by
      have h2 := node_content hP.jwf v hmJ
      dsimp only at h2
      have h3 : nodeContent σ v (evalAll σ v J) J.tyOf
          ⟨length, .val (.extent ((acc.1.readInto name r []).canon name)), σ.int 64 false⟩ =
            some (.owned (.int 64 false (Int.ofNat k))) := by
        unfold nodeContent
        dsimp only
        rw [← hnn, hcn]
        dsimp only [bind, Option.bind, pure]
        simp only [hk]
      rw [h2, evalNode_val rfl, h3]
      exact filter_some_of hrange
    intro f hf
    rcases addValue_facts_mem _ _ _ _ hf with h | ⟨_, _, _, hs⟩
    · exact hfacts f h
    · exact Or.inr (typeFact_true hP.laws hP.jwf a hmJ rfl (by dsimp only; rw [hcm]; rfl) hs)

theorem measurePlace_facts {j : String} {st V J : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hP : Placing j st V J a v) {r e : String} (hr : RootJoined j st V J v r e) (fork : State σ)
    {remaining : List (Nat × State σ)} {i : Nat} (hi : (i, st) ∈ remaining) (acc : JoinPlaced σ)
    (pm : SPath × String) (hV : Grows V acc.1) (hJ : Grows (measurePlace j fork remaining r acc pm).1 J) :
    ∀ f ∈ (measurePlace j fork remaining r acc pm).1.facts, f ∈ acc.1.facts ∨ FactTrue J a v f := by
  rcases measurePlace_cases j fork remaining r acc pm with he | ⟨hfull, name, measured, hname, hmeasured, he⟩
  · rw [he]
    exact fun _ hf => Or.inl hf
  · rw [he] at hJ ⊢
    have h1 : (((st.rootVer r).bind fun e => st.measureAt? e pm.1 pm.2).bind fun y =>
        if st.readPlain y then some (i, y) else none).isSome = true := filterMap_full hfull (i, st) hi
    obtain ⟨y, hy, hp⟩ := some_of_plain h1
    rw [hr.root] at hy
    have hy' : st.measureAt? e pm.1 pm.2 = some y := hy
    obtain ⟨w, ty, z, hin, hz, hrange⟩ := measureAt_read hP.laws hP.wf hP.measures hy'
      (plain_content hP.facts (measureAt_isVal hP.wf hy') hp)
    have hproj : st.projectionOf r = none := by
      cases hpr : st.projectionOf r with
      | none => rfl
      | some _ =>
        exact absurd (hr.projected (by rw [hpr]; exact fun h => by cases h)).2 (measuresOf_of_at hy')
    have hnamed : Prefixed j name := by
      rw [hname]
      exact unused_prefixed _ (prefixed_more (prefixed_more (joinedVer_prefixed j r) _) _) []
    have hnamed' : Prefixed j measured := by
      rw [hmeasured]
      exact unused_prefixed _ (prefixed_more (prefixed_more hnamed _) _) []
    have hu : acc.1.has name = false ∧ acc.1.aliases.lookup name = none := by
      rw [hname]
      exact (unused_apart acc.1 _ []).2
    have hu' : (acc.1.readInto name r pm.1).has measured = false := by
      rw [hmeasured]
      exact (unused_apart _ _ []).2.1
    obtain ⟨⟨n, hn, hnn, hnty, ⟨sv, hk⟩, hc⟩, hfacts⟩ := read_placed hP hr hproj hV hin hu.1 hu.2
      (fun y => prefixed_ne_entry hP.made hnamed y) ((measureRead_grows _ _ _ _).trans hJ)
    intro f hf
    rcases measure_placed hP hn hnn hk hc (by rw [hnty]; exact hz) hrange hu'
        (fun y => prefixed_ne_entry hP.made hnamed' y) hJ f hf with h | h
    · exact hfacts f h
    · exact Or.inr h

theorem foldl_placed_facts {α : Type} {j : String} {g : JoinPlaced σ → α → JoinPlaced σ} {V J : State σ}
    {P : Fact → Prop} (hg : ∀ acc x, Grows acc.1 (g acc x).1 ∧ NewNamed j acc.1 (g acc x).1) :
    ∀ (l : List α), (∀ acc x, x ∈ l → Grows V acc.1 → Grows (g acc x).1 J →
        ∀ f ∈ (g acc x).1.facts, f ∈ acc.1.facts ∨ P f) →
      ∀ acc, Grows V acc.1 → Grows (l.foldl g acc).1 J →
        ∀ f ∈ (l.foldl g acc).1.facts, f ∈ acc.1.facts ∨ P f
  | [], _, _, _, _, _, hf => Or.inl hf
  | x :: l, hstep, acc, hV, hJ, f, hf => by
    rw [List.foldl_cons] at hJ hf
    have h1 := (hg acc x).1
    have h2 := (foldl_placed_grows hg l (g acc x)).1
    rcases foldl_placed_facts hg l (fun acc' y hy => hstep acc' y (List.mem_cons_of_mem _ hy)) (g acc x)
        (hV.trans h1) hJ f hf with h | h
    · exact hstep acc x List.mem_cons_self hV (h2.trans hJ) f h
    · exact Or.inr h

theorem joinPlace_cases (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (acc : JoinPlaced σ)
    (rv : String × String) :
    joinPlace j fork remaining acc rv = acc ∨
      ∃ ty, joinPlace j fork remaining acc rv =
        (measuredPlaces remaining rv.1 ty).foldl (measurePlace j fork remaining rv.1)
          (lengthPlace j fork remaining rv.1 (bindingPlace j fork remaining acc rv.1 ty)) := by
  unfold joinPlace
  split
  · next ty _ => exact Or.inr ⟨ty, rfl⟩
  · exact Or.inl rfl

/-- Each fact the joined values bring is true at an arrival that took a
remaining input. -/
theorem joinPlaces_facts {j : String} {st V J : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hP : Placing j st V J a v) (fork : State σ) {remaining : List (Nat × State σ)} {i : Nat}
    (hi : (i, st) ∈ remaining) {joined : List (String × String)}
    (hr : ∀ q ∈ joined, ∃ e, RootJoined j st V J v q.1 e)
    (hJ : Grows (joinPlaces j fork remaining joined V).1 J) :
    ∀ f ∈ (joinPlaces j fork remaining joined V).1.facts, f ∈ V.facts ∨ FactTrue J a v f := by
  unfold joinPlaces at hJ ⊢
  refine foldl_placed_facts (V := V) (joinPlace_grows j fork remaining) joined ?_ (V, [], []) (Grows.refl V) hJ
  intro acc q hq hV hJ'
  obtain ⟨e, hre⟩ := hr q hq
  rcases joinPlace_cases j fork remaining acc q with he | ⟨ty, he⟩
  · rw [he]
    exact fun _ hf => Or.inl hf
  · rw [he] at hJ' ⊢
    have hb := (bindingPlace_grows j fork remaining acc q.1 ty).1
    have hlen := (lengthPlace_grows j fork remaining q.1 (bindingPlace j fork remaining acc q.1 ty)).1
    have hrest := (foldl_placed_grows (measurePlace_grows j fork remaining q.1) (measuredPlaces remaining q.1 ty)
      (lengthPlace j fork remaining q.1 (bindingPlace j fork remaining acc q.1 ty))).1
    intro f hf
    rcases foldl_placed_facts (V := V) (P := FactTrue J a v) (measurePlace_grows j fork remaining q.1)
        (measuredPlaces remaining q.1 ty)
        (fun acc' pm _ hV' hG => measurePlace_facts hP hre fork hi acc' pm hV' hG)
        (lengthPlace j fork remaining q.1 (bindingPlace j fork remaining acc q.1 ty)) (hV.trans (hb.trans hlen))
        hJ' f hf with h | h
    · rcases lengthPlace_facts hP hre fork hi (bindingPlace j fork remaining acc q.1 ty) (hV.trans hb)
          (hrest.trans hJ') f h with h | h
      · exact bindingPlace_facts hP hre fork hi acc ty hV (hlen.trans (hrest.trans hJ')) f h
      · exact Or.inr h
    · exact Or.inr h

/-! ### The input taken remains -/

/-- The basis finds no contradiction in a state that covers an arrival: the
theory step is sound where the stores hold each named const at its folded
value, and every fact the basis reads is true there. -/
theorem basis_kept (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (hc : CoversUnder σ st a v)
    (hs : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history)) :
    basisContradictory σ st = false := by
  cases hb : basisContradictory σ st with
  | false => rfl
  | true =>
    refine absurd (fun r hr => ?_)
      (hl.theory_sound _ (frameOf σ st (evalAll σ v st) a.entry a.store a.history)
        (Bounds.constants_read hw hs) hb)
    rcases List.mem_cons.1 hr with he | hr
    · rw [he]
      rfl
    · unfold State.plainRels at hr
      obtain ⟨f, hf, hs⟩ := List.mem_filterMap.1 hr
      obtain ⟨hf, hp⟩ := List.mem_filter.1 hf
      unfold Fact.plain at hp
      simp only [Bool.and_eq_true] at hp
      have hcond : f.cond = [] := List.isEmpty_iff.1 hp.1
      have hroute : f.route = none := Option.isNone_iff_eq_none.1 hp.2
      have h := (hc.2.2.2.2 f hf (by rw [hcond]; rfl)).1 (by unfold Fact.Selected; rw [hroute]; trivial)
      split at hs
      · next r' he =>
        rw [he] at h
        rw [← Option.some.inj hs]
        exact h
      · cases hs

/-! ### The roots of the join -/

/-- A state's names hide none of its known referents. -/
theorem wf_known_apart {st : State σ} (hw : st.WellFormed = true) :
    ∀ e ∈ st.known, st.names.any (·.2 == e.1) = false := by
  intro e he
  unfold State.WellFormed at hw
  simp only [Bool.and_eq_true] at hw
  have h := List.all_eq_true.1 hw.2.2.2.2 e he
  simp only [Bool.and_eq_true] at h
  simpa using h.1.1.1

theorem formal_same {st J : State σ} (hw : st.WellFormed = true) (hJ : J.WellFormed = true)
    (hk : J.known = st.known) (r : String) : J.formal? r = st.formal? r := by
  have h1 : ∀ {T : State σ}, T.WellFormed = true → T.formal? r = T.known.lookup r := by
    intro T hT
    unfold State.formal?
    cases h : T.known.lookup r with
    | none => split <;> rfl
    | some d =>
      have hm := mem_of_lookup _ h
      have hno := wf_known_apart hT (r, d) hm
      dsimp only at hno
      have hne : T.known.isEmpty = false := by
        cases hkn : T.known with
        | nil => rw [hkn] at hm; cases hm
        | cons _ _ => rfl
      rw [hno, hne]
      rfl
  rw [h1 hJ, h1 hw, hk]

/-- What an arrival that took the input `st` of a join knows of it, over
`first`, the input the join takes its roots from. -/
structure Take (j : String) (fork : State σ) (inputs : List (State σ)) (i k : Nat) (st first J : State σ)
    (v : SValuation) : Prop where
  laws : StateLaws σ
  formed : InputsFormed j fork inputs
  wf : ∀ s ∈ inputs, s.WellFormed = true
  input : inputs[i]? = some st
  took : v.took j = some i
  taken : (i, st) ∈ liveInputs σ inputs
  live : (k, first) ∈ liveInputs σ inputs
  jwf : J.WellFormed = true
  sub : ∀ n ∈ st.nodes, n ∈ J.nodes
  firstSub : ∀ n ∈ first.nodes, n ∈ J.nodes
  grows : Grows (versionsOf j fork inputs first) J
  named : NewNamed j (versionsOf j fork inputs first) J

/-- What the join takes from its inputs. -/
abbrev baseOf (j : String) (fork : State σ) (inputs : List (State σ)) (first : State σ) : State σ :=
  joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first

namespace Take

variable {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {st first J : State σ} {v : SValuation}

theorem mem (h : Take j fork inputs i k st first J v) : st ∈ inputs := List.mem_of_getElem? h.input

theorem firstMem (h : Take j fork inputs i k st first J v) : first ∈ inputs :=
  List.mem_of_getElem? (mem_liveInputs h.live)

theorem made (_ : Take j fork inputs i k st first J v) :
    VersionsMade (baseOf j fork inputs first) (versionsOf j fork inputs first) :=
  joinVersions_made j inputs _ _

theorem baseSub (h : Take j fork inputs i k st first J v) :
    ∀ n ∈ (baseOf j fork inputs first).nodes, n ∈ J.nodes :=
  fun _ hn => h.grows.nodes.subset (h.made.nodes.subset hn)

theorem known (h : Take j fork inputs i k st first J v) : J.known = st.known := by
  rw [h.grows.known, h.made.known, h.formed.known st h.mem]
  rfl

/-- An input has a node of each name of a node the join has that is not one
the join makes, where the name is an entry version's. -/
theorem entry (h : Take j fork inputs i k st first J v) (x : String) (hx : J.has (entryVerName x) = true) :
    st.has (entryVerName x) = true := by
  obtain ⟨n, hn, he⟩ := node_of_has hx
  have hno : ¬ Prefixed j n.name := fun hnm => prefixed_ne_entry h.formed.made hnm x he
  rcases h.named n hn with hn | hn
  · rcases joinVersions_newNamed j inputs _ _ n hn with hn | hn
    · exact h.formed.entry st h.mem x ⟨n, mem_unionNodes hn, he⟩
    · exact absurd hn hno
  · exact absurd hn hno

theorem joinedRoot (_ : Take j fork inputs i k st first J v) {q : String × String}
    (hq : q ∈ joinedRoots (liveInputs σ inputs) first) :
    q ∈ first.roots ∧ q ∈ commonRoots (liveInputs σ inputs) first := by
  have h1 := (List.mem_filter.1 hq).1
  exact ⟨(List.mem_filter.1 h1).1, h1⟩

theorem commonRoot (h : Take j fork inputs i k st first J v) {q : String × String}
    (hq : q ∈ commonRoots (liveInputs σ inputs) first) : ∃ e, st.rootVer q.1 = some e := by
  have h1 : (st.roots.lookup q.1).isSome = true :=
    List.all_eq_true.1 (List.mem_filter.1 hq).2 (i, st) h.taken
  exact Option.isSome_iff_exists.1 h1

theorem baseHas (h : Take j fork inputs i k st first J v) : ∀ q ∈ joinedRoots (liveInputs σ inputs) first,
    (baseOf j fork inputs first).has q.2 = true := by
  intro q hq
  have hver := has_of_isVer (wf_rootVer (h.wf first h.firstMem) q (h.joinedRoot hq).1)
  obtain ⟨n, hn, he⟩ := node_of_has hver
  obtain ⟨m, hm, he'⟩ := unionNodes_name (fork := fork) h.firstMem hn
  rw [← he, ← he']
  exact has_of_mem (st := baseOf j fork inputs first) hm

theorem baseNew (h : Take j fork inputs i k st first J v) (r : String) :
    (baseOf j fork inputs first).has (joinedVer j r) = false := by
  cases hh : (baseOf j fork inputs first).has (joinedVer j r) with
  | false => rfl
  | true =>
    obtain ⟨n, hn, he⟩ := node_of_has hh
    have hnm : Prefixed j n.name := by
      rw [he]
      exact joinedVer_prefixed j r
    have hinput : ∀ s ∈ inputs, ∀ m ∈ s.nodes, m.name = n.name → False := by
      intro s hs m hm hmn
      refine h.formed.newNodes s hs m hm ?_
      rw [hmn]
      exact hnm
    rcases mem_unionNodes (fork := fork) (inputs := inputs) hn with hn | ⟨s, hs, hn⟩
    · obtain ⟨m, hm, hmn⟩ := node_of_has (h.formed.forkNodes st h.mem n hn)
      exact (hinput st h.mem m hm hmn).elim
    · exact (hinput s hs n hn rfl).elim

theorem rootsOnce (h : Take j fork inputs i k st first J v) :
    ((joinedRoots (liveInputs σ inputs) first).map (·.1)).Nodup := by
  have h1 := nodup_of_noRepeat (h.formed.rootsOnce first h.firstMem)
  have h2 : (joinedRoots (liveInputs σ inputs) first).Sublist first.roots :=
    List.filter_sublist.trans List.filter_sublist
  exact List.Pairwise.sublist (h2.map (·.1)) h1

/-- A root whose inputs pass different versions takes a joined version of
the content and type of the version the input taken passes. -/
theorem rootJoined (h : Take j fork inputs i k st first J v) : ∀ q ∈ joinedRoots (liveInputs σ inputs) first,
    ∃ e, RootJoined j st (versionsOf j fork inputs first) J v q.1 e := by
  intro q hq
  obtain ⟨hqf, hqc⟩ := h.joinedRoot hq
  obtain ⟨e, he⟩ := h.commonRoot hqc
  have hw := h.wf st h.mem
  have hem : (q.1, e) ∈ st.roots := mem_of_lookup _ he
  have hever : st.has e = true := has_of_isVer (wf_rootVer hw (q.1, e) hem)
  obtain ⟨ta, tb, hta, htb, hsame⟩ := h.formed.rootTy first h.firstMem st h.mem q hqf e he
  have hab : ta = tb := h.laws.same_ty _ _ hsame
  have hq2 : first.has q.2 = true := has_of_isVer (wf_rootVer (h.wf first h.firstMem) q hqf)
  have hbty : (baseOf j fork inputs first).tyOf q.2 = some ta := by
    rw [within_tyOf h.jwf h.baseSub (h.baseHas q hq), ← within_tyOf h.jwf h.firstSub hq2]
    exact hta
  have hnode := joinVersions_nodes j inputs (joinedRoots (liveInputs σ inputs) first) (baseOf j fork inputs first)
    h.baseHas (fun q' _ => h.baseNew q'.1) h.rootsOnce q hq ta hbty
  have hnodeJ := h.grows.nodes.subset hnode
  have hins : (inputs.map fun s => (s.rootVer q.1).getD q.2)[i]? = some e := by
    rw [List.getElem?_map, h.input]
    simp [he]
  refine ⟨e, he, hever, ?_, ⟨_, hnode, rfl, _, rfl⟩, ?_, ?_, formal_same hw h.jwf h.known q.1,
    fun hp => h.formed.projected st h.mem (q.1, e) hem hp⟩
  · have hne : (baseOf j fork inputs first).rootVer q.1 ≠ none :=
      lookup_ne_none (x := q.1) (b := q.2) _ hqc
    have hne' := joinVersions_keeps j inputs q.1 (joinedRoots (liveInputs σ inputs) first) _ hne
    cases hv : (versionsOf j fork inputs first).rootVer q.1 with
    | none => exact absurd hv hne'
    | some ver =>
      rcases joinVersions_roots j inputs _ _ h.baseHas (q.1, ver) (mem_of_lookup _ hv) with
        ⟨q', _, he'⟩ | ⟨_, hno⟩
      · have h1 : q.1 = q'.1 := (Prod.mk.inj he').1
        have h2 : ver = joinedVer j q'.1 := (Prod.mk.inj he').2
        rw [h2, h1]
      · exact absurd rfl (hno q hq)
  · have h1 := node_content h.jwf v hnodeJ
    exact h1.trans (joined_content J v (evalAll σ v J) _ _ h.took hins)
  · have h1 : J.tyOf (joinedVer j q.1) = some ta := tyOf_of_mem (wf_parts h.jwf).1 hnodeJ
    rw [h1, tyOf_cases hw h.jwf h.sub (Or.inl hever), htb, hab]

/-- Both a common version and a newly joined version read the type and
content of the root on the edge taken. -/
theorem passed (h : Take j fork inputs i k st first J v) {rv : String × String} (hrv : rv ∈ J.roots) :
    ∃ e, st.rootVer rv.1 = some e ∧ J.tyOf rv.2 = st.tyOf e ∧
      contentIn (evalAll σ v J) rv.2 = contentIn (evalAll σ v st) e := by
  have hw := h.wf st h.mem
  rw [h.grows.roots] at hrv
  rcases joinVersions_roots j inputs _ _ h.baseHas rv hrv with ⟨q, hq, he⟩ | ⟨hm, hno⟩
  · obtain ⟨e, hr⟩ := h.rootJoined q hq
    rw [he]
    exact ⟨e, hr.root, hr.type.trans (tyOf_cases hw h.jwf h.sub (.inl hr.version)),
      hr.content.trans (content_cases v hw h.jwf h.sub (.inl hr.version))⟩
  · have hver : st.rootVer rv.1 = some rv.2 := by
      cases hall : (liveInputs σ inputs).all fun (_, s) => s.rootVer rv.1 == some rv.2 with
      | true => exact beq_iff_eq.1 (List.all_eq_true.1 hall (i, st) h.taken)
      | false =>
        have hj : rv ∈ joinedRoots (liveInputs σ inputs) first :=
          List.mem_filter.2 ⟨hm, by show (!_) = true; rw [hall]; rfl⟩
        exact absurd rfl (hno rv hj)
    have hem : (rv.1, rv.2) ∈ st.roots := mem_of_lookup _ hver
    have hiv := wf_rootVer hw (rv.1, rv.2) hem
    have hhas := has_of_isVer hiv
    exact ⟨rv.2, hver, tyOf_cases hw h.jwf h.sub (.inl hhas), content_cases v hw h.jwf h.sub (.inl hhas)⟩

theorem roots (h : Take j fork inputs i k st first J v) {a : ArrivalAt σ} (hc : CoversUnder σ st a v) :
    ∀ rv ∈ J.roots, ∃ p, a.place rv.1 = some p ∧
      RootAgreement J (evalAll σ v J) a.entry a.store rv.1 rv.2 p := by
  intro rv hrv
  have hw := h.wf st h.mem
  have hformal := formal_same hw h.jwf h.known
  obtain ⟨e, root, ty, value⟩ := h.passed hrv
  obtain ⟨p, hp, hra⟩ := hc.2.2.2.1 (rv.1, e) (mem_of_lookup _ root)
  exact ⟨p, hp, rootAgreement_moved v hw h.jwf h.sub (hformal rv.1) h.entry
    (wf_rootVer h.jwf rv hrv) value ty hra⟩

/-- A literal of another input is false at the arrival, so what the join
keeps under a literal is the input's own. -/
theorem literal (h : Take j fork inputs i k st first J v) {i' : Nat} {s : State σ} {c : Cond}
    (hs : (i', s) ∈ liveInputs σ inputs) (hc : v.holds ({ join := j, input := i' } :: c) = true) :
    s = st ∧ v.holds c = true := by
  unfold SValuation.holds at hc
  rw [List.all_cons, Bool.and_eq_true, h.took] at hc
  have hi : i = i' := Option.some.inj (beq_iff_eq.1 hc.1)
  have h1 := mem_liveInputs hs
  rw [← hi, h.input] at h1
  exact ⟨(Option.some.inj h1).symm, hc.2⟩

/-- The valuation chooses an input of each join the join records. -/
theorem chooses (h : Take j fork inputs i k st first J v) (hrem : (i, st) ∈ joinRemaining σ inputs)
    (hc : v.choosesIn st) : v.choosesIn J := by
  intro e he hh
  rw [h.grows.joins, h.made.joins] at he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_cons.1 he with he | he
    · rw [he]
      exact ⟨i, List.mem_map.2 ⟨(i, st), hrem, rfl⟩, h.took⟩
    · obtain ⟨hm, hall⟩ := List.mem_filter.1 he
      exact hc e (h.formed.joins first h.firstMem st h.mem e hm (List.all_eq_true.1 hall (i, st) h.taken)) hh
  · obtain ⟨⟨i', s⟩, hs, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨c, j', ins⟩, hm, he'⟩ := List.mem_map.1 he
    rw [← he'] at hh ⊢
    obtain ⟨hst, hcond⟩ := h.literal hs hh
    have hm' := (List.mem_filter.1 hm).1
    rw [hst] at hm'
    exact hc (c, j', ins) hm' hcond

/-- A plain fact inherited at a join belongs to the actual input, even
when the first live input used to enumerate common facts was another one. -/
theorem plainBase (h : Take j fork inputs i k st first J v) {f : Fact}
    (hf : f ∈ (baseOf j fork inputs first).facts) (hp : f.plain = true) : f ∈ st.facts := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨hm, hall⟩ := List.mem_filter.1 hf
    exact h.formed.fact first h.firstMem st h.mem f hm (List.all_eq_true.1 hall (i, st) h.taken)
  · obtain ⟨⟨_, _⟩, _, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨g, _, he⟩ := List.mem_map.1 hf
    rw [← he] at hp
    simp [Fact.plain] at hp

/-- Each fact the join takes from its inputs is true at the arrival. -/
theorem baseFacts (h : Take j fork inputs i k st first J v) {a : ArrivalAt σ}
    (hf : FactsHold σ st v a.entry a.store a.history) :
    ∀ f ∈ (baseOf j fork inputs first).facts, FactTrue J a v f := by
  have hw := h.wf st h.mem
  intro f hm hh
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨hm, hall⟩ := List.mem_filter.1 hm
    exact fact_grow v hw h.jwf h.sub hf
      (h.formed.fact first h.firstMem st h.mem f hm (List.all_eq_true.1 hall (i, st) h.taken)) hh
  · obtain ⟨⟨i', s⟩, hs, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hm
    subst he
    obtain ⟨hst, hcond⟩ := h.literal hs hh
    have hg' := (List.mem_filter.1 hg).1
    rw [hst] at hg'
    exact fact_grow (fact := g) v hw h.jwf h.sub hf hg' hcond

end Take

end JoinCovered

open Growing JoinStages JoinCovered ValueActs in
/-- STATE-4's join, before it bounds the parts of its joined values, keeps an
arrival covered that took an input whose state covers it, and the forms it
carries hold. -/
theorem wholeKeepsCovered_of {σ : StateSetting} (hB : WholeBoundsHold σ) (hE : WholeExtends σ) :
    ∀ (j : String) (fork : State σ) (inputs : List (State σ)) (i : Nat) (st : State σ)
      (a : ArrivalAt σ),
      StateLaws σ → joinFormed j fork inputs = true → (∀ s ∈ inputs, s.WellFormed = true) →
      inputs[i]? = some st → a.took j = some i →
      fork.facts ⊆ st.facts → fork.carried ⊆ st.carried →
      ∀ v, CoversUnder σ st a v → CarriedHold σ st v a.entry a.store a.history →
        ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
        CoversUnder σ (joinWhole σ j fork inputs) a v ∧
          CarriedHold σ (joinWhole σ j fork inputs) v a.entry a.store a.history := by
  intro j fork inputs i st a hl hjf hwf hi htook hff hfc v hc hcar hcs
  have hf := joinFormed_parts hjf
  have hbasis := basis_kept hl (hwf st (List.mem_of_getElem? hi)) hc hcs
  have hrem := mem_joinRemaining.2 ⟨hi, hbasis⟩
  have hlive := liveInputs_remaining hrem
  obtain ⟨hJ, hext⟩ := hE hl j fork inputs hjf hwf
  obtain ⟨k, first, hm, hgp, hgv, hnn, hbf⟩ := join_grows (j := j) (fork := fork) hf.nonempty
  have hfirst := mem_joinRemaining.1 (by rw [← hlive]; exact hm)
  have ht : Take j fork inputs i k st first (joinWhole σ j fork inputs) v :=
    { laws := hl, formed := hf, wf := hwf, input := hi, took := by rw [hc.1]; exact htook
      taken := by rw [hlive]; exact hrem
      live := hm, jwf := hJ, sub := (hext i st hi (Or.inl hbasis)).1
      firstSub := (hext k first hfirst.1 (Or.inl hfirst.2)).1, grows := hgv, named := hnn }
  have hw := hwf st ht.mem
  have hP : Placing j st (versionsOf j fork inputs first) (joinWhole σ j fork inputs) a v :=
    ⟨hl, hf.made, hw, hJ, ht.sub, hc.2.2.2.2, hf.measures st ht.mem⟩
  obtain ⟨hbounds, hcarried⟩ := hB j fork inputs i st a v hl hjf hwf hi htook hc hff hfc hcar hcs hbasis
  refine ⟨⟨hc.1, hc.2.1, ht.chooses hrem hc.2.2.1, ht.roots hc, fun f hfm hh => ?_⟩, hcarried⟩
  rcases hbf f hfm with hfm | ⟨hsrc, hnm⟩
  · rcases joinPlaces_facts hP fork hrem (fun q hq => ht.rootJoined q (mem_declaredOrder.1 hq)) hgp f hfm with hfm | h
    · rw [ht.made.facts] at hfm
      exact ht.baseFacts hc.2.2.2.2 f hfm hh
    · exact h hh
  · have hnew : ∀ s ∈ inputs, s.facts.all (·.id != f.id) = true := by
      intro s hs
      refine List.all_eq_true.2 fun g hg => ?_
      have hne : g.id ≠ f.id := fun he => hf.newIds s hs g hg (by rw [he]; exact hnm)
      simpa using hne
    refine ⟨fun _ => hbounds f hfm hsrc hnew, fun hty => ?_,
      Fact.exitDefined_of_none (Fact.noExit (by rw [hsrc]; decide))⟩
    rw [hsrc] at hty
    cases hty

end StateProof
end Kernel
