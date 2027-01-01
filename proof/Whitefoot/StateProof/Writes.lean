module

public import Whitefoot.StateProof.Writes.Contents
public import Std.Data.String.ToNat

/-!
# A write keeps the arrival covered: `WriteKeepsCovered` (piece 2b)

A write changes the store at one place and gives one root a new version. The
other roots keep what they read (`readsKept_put`, `storeChange`) and their
versions' contents; the written root agrees by `Writes/Contents.lean`. The
valuation gives the new version the content the write leaves where the
version has a content of its own.

A write through a reference passes each target of the reference. An
unselected target's root keeps its content under a new name, and the selected
one gets the version with the write. `writeThrough_contents` says so of the
versions alone, for a step's place, a range's slot and a call's effect region
alike. `Wrote` is what a step's write, at a root or through a reference, makes
of the state, and `Wrote.covers` the arrival's coverage after it.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Writes

open Growing Extend
open ValueActs (fresh_ne_entry)
open Iterations (FormalParts formalParts_of)

variable {σ : StateSetting}

/-! ## Contents in a larger state -/

theorem content_node {S : State σ} (w : WF S) (u : SValuation) {x : String} {n : SNode σ} (h : S.node? x = some n)
    {k : Ver} (hk : n.kind = .ver k) :
    contentIn (evalAll σ u S) x = nodeContent σ u (evalAll σ u S) S.tyOf n := by
  obtain ⟨hm, he⟩ := node?_mem h
  have h1 : contentIn (evalAll σ u S) n.name = evalNode σ u (evalAll σ u S) S.tyOf n :=
    fold_content u S.tyOf S.nodes w.nodup w.older n hm
  rw [he] at h1
  rw [h1]
  simp only [evalNode, hk]

theorem Same.of_kept {st S : State σ} (hw : st.WellFormed = true) (hS : S.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ S.nodes) (u : SValuation) : Same st S u u := by
  refine ⟨fun y hy => ?_, fun y hy => tyOf_cases hw hS hsub (Or.inl hy), fun y hy => ?_, rfl⟩
  · obtain ⟨n, hn, he⟩ := Extend.has_iff.1 hy
    rw [← he]
    exact content_sub u hw hS hsub n hn
  · exact (isVer_cases hw hS hsub (Or.inl (has_of_isVer hy))).trans hy

theorem version_typed {st : State σ} (w : WF st) {r old : String} (h : st.rootVer r = some old) :
    ∃ ty, st.tyOf old = some ty := by
  obtain ⟨n, _, hn, _⟩ := isVer_iff.1 (w.rootsVer (r, old) (mem_of_lookup _ h))
  exact ⟨n.ty, Extend.tyOf_of_node? hn⟩

/-- Agreement moves to another version of the same content and type. -/
theorem rootAgreement_version {S : State σ} {memo : List (String × Option Held)} {entry now : Store}
    {r o n : String} {p : Place} (hc : contentIn memo n = contentIn memo o) (ht : S.tyOf n = S.tyOf o)
    (hv : S.isVer n = S.isVer o) (h : RootAgreement S memo entry now r o p) :
    RootAgreement S memo entry now r n p := by
  unfold RootAgreement at h ⊢
  cases hf : S.formal? r with
  | none =>
    rw [hf] at h
    dsimp only at h ⊢
    rw [hc, ht]
    exact h
  | some d =>
    rw [hf] at h
    dsimp only at h ⊢
    have hv' : contentValue memo n = contentValue memo o := by rw [contentValue_eq, contentValue_eq, hc]
    unfold formalAgreement at h ⊢
    dsimp only at h ⊢
    rw [ht, hv', hv]
    exact h

/-! ## The coverage of a state with new versions -/

/-- A state whose other roots have versions of the contents they had covers
the arrival after a change of the store that keeps their reads, where the
written root agrees with it. -/
theorem covers_version {st S : State σ} {a a' : ArrivalAt σ} {u : SValuation} {root : String}
    (hw : st.WellFormed = true) (R : Rooted st S) (hS : WF S) (facts : S.facts = st.facts)
    (hent : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true)
    (hc : CoversUnder σ st a u) (hsame : a.sameBut a') (hread : ReadsKept st (evalAll σ u st) a a' (· == root))
    (others : ∀ rv ∈ S.roots, rv.1 ≠ root → ∃ o, (rv.1, o) ∈ st.roots ∧
      contentIn (evalAll σ u S) rv.2 = contentIn (evalAll σ u S) o ∧ S.tyOf rv.2 = S.tyOf o)
    (mine : ∀ rv ∈ S.roots, rv.1 = root → ∃ p0, a'.place root = some p0 ∧
      RootAgreement S (evalAll σ u S) a'.entry a'.store root rv.2 p0) :
    CoversUnder σ S a' u := by
  obtain ⟨e1, e2, e3, e4⟩ := hsame
  have hwS := hS.wellFormed
  obtain ⟨x1, x2, x3, x4, x5⟩ := storeChange σ st a a' u u (· == root) hw hc rfl (hc.2.1.trans e2.symm) rfl e1 e3
    (fun r _ => by rw [e2]) e4 hread
  refine ⟨x1, x2, ?_, ?_, factsHold_grow u hw hwS R.adds.nodes x5 fun f hf => Or.inl (by rw [← facts]; exact hf)⟩
  · intro e he
    rw [R.adds.joins] at he
    exact x3 e he
  · intro rv hrv
    by_cases hr : rv.1 = root
    · obtain ⟨p0, h1, h2⟩ := mine rv hrv hr
      rw [hr]
      exact ⟨p0, h1, h2⟩
    · obtain ⟨o, hm, h1, h2⟩ := others rv hrv hr
      obtain ⟨p, hp, hag⟩ := x4 (rv.1, o) hm (by simpa using hr)
      refine ⟨p, hp, ?_⟩
      have g := rootAgreement_grow u hw hwS R.adds.nodes hent (formal?_of_eq R.known R.names rv.1) hm hag
      exact rootAgreement_version h1 h2
        ((hS.rootsVer rv hrv).trans (R.adds.kept.isVer (wf_rootVer hw (rv.1, o) hm)).symm) g

theorem inputs_held {st : State σ} {a : ArrivalAt σ} {u : SValuation} (hc : CoversUnder σ st a u)
    (hr : st.formalsRooted = true) (root : String) : InputsHeld st a (evalAll σ u st) root :=
  fun r hm _ _ hd x hx => (parameters_held (r := r.1) (ver := r.2) hc hr hm hd x hx).2

/-! ## The valuation with the written content -/

theorem supply_fresh {st : State σ} {name : String} (h : st.has name = false) (c : Option Held) :
    ∀ n ∈ st.nodes, List.lookup n.name [(name, c)] = none := by
  intro n hn
  have hne : n.name ≠ name := by
    intro he
    rw [Extend.has_iff.2 ⟨n, hn, he⟩] at h
    cases h
  have hb : (n.name == name) = false := by simpa using hne
  simp only [List.lookup, hb]

theorem supply_own (v : SValuation) (name : String) (c : Option Held) : (v.supply [(name, c)]).own name = c := by
  simp [SValuation.supply, List.lookup]

theorem placeAtPath_val {st : State σ} {u v : SValuation} (hp : u.place = v.place)
    (he : evalAll σ u st = evalAll σ v st) (root : String) (path : SPath) :
    placeAtPath σ st u root path = placeAtPath σ st v root path := by
  unfold placeAtPath rangeAddress
  rw [hp, he]

/-- What the write leaves, as the version's node reads it. -/
theorem leaves_of {st S : State σ} {u v : SValuation} (C : Same st S u u) (he : evalAll σ u st = evalAll σ v st)
    {name : String} {c : Option Held} {w : WriteKind} (ho : w = .effect → u.own name = c) (hr : st.writeReads w = true)
    (hg : WriteGives st (evalAll σ v st) c w) : Leaves u (evalAll σ u S) name c (st.canonWrite w) := by
  cases w with
  | value x =>
    have h1 : c = contentIn (evalAll σ v st) (st.canon x) := hg.1
    refine ⟨?_, hg.2⟩
    rw [C.content _ (has_of_isVal (canonWrite_reads hr _ rfl)), he]
    exact h1
  | effect => exact ho rfl
  | consumed => exact hg

/-- A write makes versions only, so each value keeps its content. -/
theorem output_of {st : State σ} {act : Act σ} {v : SValuation} {name : String} {c : Option Held}
    (hw : st.WellFormed = true) (hS : WF (st.perform act)) (hsub : ∀ n ∈ st.nodes, n ∈ (st.perform act).nodes)
    (hn : st.has name = false)
    (hnew : ∀ y, (st.perform act).has y = true → st.has y = true ∨ (st.perform act).isVer y = true) :
    ActOutput st act v (v.supply [(name, c)]) := by
  have he := evalAll_supply (σ := σ) v st [(name, c)] (supply_fresh hn c)
  refine ⟨fun n _ => by rw [he], fun x hx => ?_⟩
  have hx' : st.has x = true := by
    rcases hnew x (has_of_isVal hx) with h | h
    · exact h
    · obtain ⟨n, sv, h1, h2⟩ := Extend.isVal_iff.1 hx
      obtain ⟨m, k, h3, h4⟩ := isVer_iff.1 h
      rw [h1] at h3
      cases h3
      rw [h2] at h4
      cases h4
  rw [(Same.of_kept hw hS.wellFormed hsub v).content x hx', (Same.of_kept hw hS.wellFormed hsub _).content x hx', he]

/-! ## A write at a place of a root -/

/-- A formal over a run has no place for the empty path: its capture is the
run, never one place. -/
theorem placeAtPath_nil (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ}
    {u : SValuation} (hc : CoversUnder σ st a u) {root old : String} {p : Place} (hr : st.rootVer root = some old)
    (h : placeAtPath σ st u root [] = some p) : st.projectionOf root = none := by
  cases hq : st.projectionOf root with
  | none => rfl
  | some c =>
    obtain ⟨p1, _, hag⟩ := hc.2.2.2.1 (root, old) (mem_of_lookup _ hr)
    cases hf : st.formal? root with
    | none =>
      unfold State.projectionOf at hq
      rw [hf] at hq
      cases hq
    | some d =>
      have hd : d.mode.isSome = true ∧ d.capture = c := by
        unfold State.projectionOf at hq
        rw [hf] at hq
        cases hm : d.mode with
        | none => simp [hm, guard, option_failure] at hq
        | some _ => exact ⟨rfl, by simpa [hm, guard] using hq⟩
      unfold RootAgreement at hag
      rw [hf] at hag
      dsimp only at hag
      obtain ⟨c', _, F⟩ := formalParts_of laws hag
      have hcap : st.has c = true := by
        rw [← hd.2]
        exact has_of_isVal (wf_known hw (root, d) (known_of_formal hf)).2
      have hcon : contentIn (evalAll σ u st) (st.canon c) = some c' := by
        rw [canon_of_has hw hcap, ← hd.2]
        exact F.capture
      have hmode := capture_mode F.held
      rw [hd.1] at hmode
      cases c' with
      | owned _ => cases hmode
      | ref _ _ => cases hmode
      | range b es ks =>
        cases h1 : u.place root <;>
          simp [placeAtPath, hq, h1, hr, rangeAddress, State.rangeSource, RangeSource.address,
            RangeSource.elementAddress, hcon] at h

/-- The state after a write: one node more, the root's new version. -/
theorem write_shape {st : State σ} {root old ver : String} {ty : σ.Ty} (hr : st.rootVer root = some old)
    (ht : st.tyOf old = some ty) (path : SPath) (wk : WriteKind) :
    ∃ k, st.write root path wk ver = (st.addNode ver (.ver k) ty).setRoot root ver ∧
      ((path = [] → st.projectionOf root = none) → ∀ u memo T, nodeContent σ u memo T ⟨ver, .ver k, ty⟩ =
        nodeContent σ u memo T ⟨ver, .ver (st.writeVersion root old path wk), ty⟩) := by
  unfold State.write
  rw [hr]
  dsimp only
  rw [ht]
  dsimp only
  cases path with
  | cons s rest => exact ⟨_, rfl, fun _ _ _ _ => rfl⟩
  | nil =>
    cases wk with
    | value x =>
      refine ⟨.value x, rfl, fun h u memo T => ?_⟩
      simp only [State.writeVersion, h rfl, nodeContent, List.isEmpty_nil, ↓reduceIte]
    | effect => exact ⟨_, rfl, fun _ _ _ _ => rfl⟩
    | consumed => exact ⟨_, rfl, fun _ _ _ _ => rfl⟩

/-- What a write of `h` at the place `p`, a step's own, makes of the state `st`,
under a valuation `u` of both states: the state `S`, in which the root it is
attributed to has at each of its versions the old version with `h` at the path
`q` that leads to `p`, and every other root a content and a type it had. -/
structure Wrote (st S : State σ) (a : ArrivalAt σ) (u : SValuation) (root old : String) (ty : σ.Ty) (p0 p : Place)
    (q : Path) (h : Option Held) : Prop where
  rooted : Rooted st S
  wf : WF S
  facts : S.facts = st.facts
  entries : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true
  new : ∀ y, S.has y = true → st.has y = true ∨ S.isVer y = true
  same : Same st S u u
  rootVer : st.rootVer root = some old
  oldTy : st.tyOf old = some ty
  place : a.place root = some p0
  lands : Lands st (evalAll σ u st) p0 root p q
  mine : ∀ rv ∈ S.roots, rv.1 = root → S.tyOf rv.2 = some ty ∧
    Written q h (contentIn (evalAll σ u st) old) (contentIn (evalAll σ u S) rv.2)
  others : ∀ rv ∈ S.roots, rv.1 ≠ root → ∃ o, (rv.1, o) ∈ st.roots ∧
    contentIn (evalAll σ u S) rv.2 = contentIn (evalAll σ u S) o ∧ S.tyOf rv.2 = S.tyOf o
  keeps : ∀ r, (st.rootVer r).isSome = true → (S.rootVer r).isSome = true
  current : ∀ r n, r ≠ root → S.rootVer r = some n → ∃ o, st.rootVer r = some o ∧
    contentIn (evalAll σ u S) n = contentIn (evalAll σ u S) o ∧ S.tyOf n = S.tyOf o

/-- The state after a write covers the arrival the write leaves, where the
write is the row's and apart from what the other roots read. -/
theorem Wrote.covers (laws : StateLaws σ) {st S : State σ} {a a' : ArrivalAt σ} {u : SValuation} {root old : String}
    {ty : σ.Ty} {p0 p : Place} {q : Path} {h : Option Held} (W : Wrote st S a u root old ty p0 p q h)
    (hw : st.WellFormed = true) (hc : CoversUnder σ st a u) (rooted : st.formalsRooted = true)
    (put : a.store.put p h = some a'.store) (same : a.sameBut a') (attributed : attributedWrite st a root p true = true)
    (apart : PlaceApart st a root p) (typed : StoreTyped σ S a') : CoversUnder σ S a' u := by
  refine covers_version (root := root) hw W.rooted W.wf W.facts W.entries hc same
    (readsKept_put laws hc (inputs_held hc rooted root) put apart) W.others fun rv hrv hrr => ?_
  obtain ⟨hty, hwr⟩ := W.mine rv hrv hrr
  exact ⟨p0, by rw [same.2.1]; exact W.place,
    Rewrite.agreement laws hw (st := st) (S := S) (a := a) (a' := a') (v := u) (u := u) (root := root)
      (old := old) (new := rv.2) (ty := ty) (p0 := p0) (p := p) (q := q) (h := h)
      { same := W.same, entries := W.entries, known := W.rooted.known, names := W.rooted.names, covers := hc
        rooted := rooted, rootVer := W.rootVer, oldTy := W.oldTy, newRoot := by rw [← hrr]; exact hrv
        newVer := W.wf.rootsVer _ hrv, newTy := hty, entry := same.1, places := same.2.1, put := put
        attributed := attributed, typed := typed, place := W.place, lands := W.lands, written := hwr }⟩

/-- A write at a place of a root, under a valuation `u` with the contents that
`v`, by which the act is taken, gives the state. -/
theorem write_wrote {st : State σ} {a : ArrivalAt σ} {u v : SValuation} {root ver : String} {place : SPath}
    {w : WriteKind} {p : Place} {c : Option Held} {s : Store} (laws : StateLaws σ) (hw : st.WellFormed = true)
    (hcu : CoversUnder σ st a u) (hf : (Act.write root place w ver).formedIn st = true)
    (he : evalAll σ u st = evalAll σ v st) (hpl : u.place = v.place)
    (hp : placeUnder σ st v root place = some p) (hg : WriteGives st (evalAll σ v st) c w)
    (hown : w = .effect → u.own ver = c) (hput : a.store.put p c = some s) :
    ∃ old ty p0 q, Wrote st (st.perform (.write root place w ver)) a u root old ty p0 p q c := by
  have wf := wellFormed_iff.1 hw
  have hS := (perform_addsWF laws wf _ hf).2
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, _⟩ := hf
  have hn := fresh_name h1
  have hp' : placeAtPath σ st u root (place.canonical st.canon) = some p :=
    (placeAtPath_val hpl he root _).trans hp
  have hrv : ∃ old, st.rootVer root = some old := by
    cases hr : st.rootVer root with
    | some old => exact ⟨old, rfl⟩
    | none =>
      cases h1 : u.place root <;> simp [placeAtPath, hr, h1] at hp'
  obtain ⟨old, hr⟩ := hrv
  obtain ⟨ty, ht⟩ := version_typed wf hr
  obtain ⟨p0, hp0, _⟩ := hcu.2.2.2.1 (root, old) (mem_of_lookup _ hr)
  have hp0' : a.place root = some p0 := hp0
  have hpu : u.place root = some p0 := by
    rw [hcu.2.1]
    exact hp0'
  obtain ⟨k, hshape, hcontent⟩ := write_shape (ver := ver) hr ht (place.canonical st.canon) (st.canonWrite w)
  have hSe : st.perform (.write root place w ver) = (st.addNode ver (.ver k) ty).setRoot root ver := hshape
  have hroot : Rooted st (st.perform (.write root place w ver)) := by
    rw [hSe]
    exact (addNode_rooted st ver _ ty).trans (setRoot_rooted _ root ver)
  have hnode : (st.perform (.write root place w ver)).node? ver = some ⟨ver, .ver k, ty⟩ := by
    rw [hSe]
    exact addNode_node?_self st ver _ ty hn.new
  have hroots : ∀ rv ∈ (st.perform (.write root place w ver)).roots,
      rv = (root, ver) ∨ (rv ∈ st.roots ∧ rv.1 ≠ root) := by
    intro rv hrv
    rw [hSe] at hrv
    have h4 := Iterations.setRoot_mem hrv
    rw [addNode_roots] at h4
    exact h4
  have hkeeps : ∀ r, (st.rootVer r).isSome = true →
      ((st.perform (.write root place w ver)).rootVer r).isSome = true := by
    intro r some_
    rw [hSe]
    by_cases hrr : r = root
    · rw [hrr, setRoot_rootVer_self]
      rfl
    · rw [setRoot_rootVer_ne _ ver hrr]
      show (((st.addNode ver (.ver k) ty).roots).lookup r).isSome = true
      rw [addNode_roots]
      exact some_
  have hother : ∀ r, r ≠ root → (st.perform (.write root place w ver)).rootVer r = st.rootVer r := by
    intro r hrr
    rw [hSe, setRoot_rootVer_ne _ ver hrr]
    show ((st.addNode ver (.ver k) ty).roots).lookup r = _
    rw [addNode_roots]
    rfl
  have hfacts : (st.perform (.write root place w ver)).facts = st.facts := by
    rw [hSe]
    exact addNode_facts st ver _ ty
  have hnames : ∀ y, (st.perform (.write root place w ver)).has y = true → st.has y = true ∨ y = ver := by
    intro y hy
    by_cases hyv : y = ver
    · exact Or.inr hyv
    · rw [hSe] at hy
      have hy' : ((st.addNode ver (.ver k) ty).node? y).isSome = true := hy
      rw [addNode_node?_ne st ver _ ty hyv] at hy'
      exact Or.inl hy'
  have hnew : ∀ y, (st.perform (.write root place w ver)).has y = true →
      st.has y = true ∨ (st.perform (.write root place w ver)).isVer y = true := fun y hy =>
    (hnames y hy).imp id fun hyv => by
      rw [hyv]
      exact isVer_iff.2 ⟨_, k, hnode, rfl⟩
  have hent : ∀ x, (st.perform (.write root place w ver)).has (entryVerName x) = true →
      st.has (entryVerName x) = true := fun x hx => (hnames _ hx).resolve_right fun h4 => fresh_ne_entry h1 x h4.symm
  obtain ⟨S, hS0⟩ : ∃ S, S = st.perform (.write root place w ver) := ⟨_, rfl⟩
  rw [← hS0] at hS hroot hnode hroots hfacts hent hnew hkeeps hother ⊢
  have C := Same.of_kept hw hS.wellFormed hroot.adds.nodes u
  obtain ⟨q, hl, hwr⟩ := version_written (name := ver) (ty := ty) hw C hpu hr ht
    (subscripts_has (capturePath_subscripts h2)) (leaves_of C he hown h3 hg) hput hp'
  have hcon : contentIn (evalAll σ u S) ver = nodeContent σ u (evalAll σ u S) S.tyOf
      ⟨ver, .ver (st.writeVersion root old (place.canonical st.canon) (st.canonWrite w)), ty⟩ := by
    rw [content_node hS u hnode rfl]
    exact hcontent (fun hnil => placeAtPath_nil laws hw hcu hr (by rw [← hnil]; exact hp')) _ _ _
  refine ⟨old, ty, p0, q, { rooted := hroot, wf := hS, facts := hfacts, entries := hent, new := hnew, same := C
                            rootVer := hr, oldTy := ht, place := hp0', lands := hl, keeps := hkeeps
                            mine := fun rv hrv hrr => ?_, others := fun rv hrv hne => ?_
                            current := fun r n hne h => ⟨n, (hother r hne).symm.trans h, rfl, rfl⟩ }⟩
  · have h4 : rv = (root, ver) := (hroots rv hrv).resolve_right fun h4 => h4.2 hrr
    rw [h4]
    refine ⟨Extend.tyOf_of_node? hnode, ?_⟩
    rw [hcon]
    exact hwr
  · rcases hroots rv hrv with h4 | h4
    · exact absurd (by rw [h4]) hne
    · exact ⟨rv.2, h4.1, rfl, rfl⟩

theorem write_covers {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {root ver : String} {place : SPath}
    {w : WriteKind} (laws : StateLaws σ) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v)
    (hf : (Act.write root place w ver).formedIn st = true)
    (hact : ActTaken σ st v a a' (.write root place w ver)) :
    ∃ u, CoversUnder σ (st.perform (.write root place w ver)) a' u ∧ ActOutput st (.write root place w ver) v u := by
  obtain ⟨p, c, _, hp, hg, hput, hsame, hattr, hapart, htyped, _⟩ := hact
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  obtain ⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, hrooted⟩ := hf'
  have hn := (fresh_name h1).new
  have he := evalAll_supply (σ := σ) v st [(ver, c)] (supply_fresh hn c)
  have hcu := coversUnder_supply [(ver, c)] (supply_fresh hn c) hc
  obtain ⟨_, _, _, _, W⟩ := write_wrote laws hw hcu hf he rfl hp hg (fun _ => supply_own v ver c) hput
  exact ⟨_, W.covers laws hw hcu hrooted hput hsame hattr hapart htyped,
    output_of hw W.wf W.rooted.adds.nodes hn W.new⟩

/-! ## The names of a write through a reference -/

theorem written_inj {ver : String} {i j : Nat} (h : State.writtenVersion ver i = State.writtenVersion ver j) :
    i = j := by
  unfold State.writtenVersion at h
  have l := congrArg String.toList h
  simp only [String.toList_append] at l
  exact Nat.repr_inj.mp (String.toList_injective (List.append_cancel_left l))

/-- The name of the version that chooses between a target's two contents. -/
def chosenVersion (ver : String) (i : Nat) : String := ver ++ "?" ++ toString i

theorem chosen_inj {ver : String} {i j : Nat} (h : chosenVersion ver i = chosenVersion ver j) : i = j := by
  unfold chosenVersion at h
  have l := congrArg String.toList h
  simp only [String.toList_append] at l
  exact Nat.repr_inj.mp (String.toList_injective (List.append_cancel_left l))

theorem written_ne_chosen {ver : String} {i j : Nat} : State.writtenVersion ver i ≠ chosenVersion ver j := by
  intro h
  unfold State.writtenVersion chosenVersion at h
  have l := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at l
  have l' := List.append_cancel_left l
  rw [show "#".toList = ['#'] by decide, show "?".toList = ['?'] by decide] at l'
  exact absurd (List.cons.inj l').1 (by decide)

/-! ## The targets of a write through a reference, one after another -/

/-- What a write through a reference takes of the state: its targets and what
it reads are the state's, and the names of its versions are new and are no
entry version's. -/
structure ThroughFormed (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath) (wk : WriteKind)
    (ver : String) (region : State.ThroughSource) : Prop where
  target : ∀ t ∈ targets, TargetOk st t
  names : ∀ i, i < targets.length → VersionName st (State.writtenVersion ver i) ∧ VersionName st (chosenVersion ver i)
  entries : ∀ i, i < targets.length → ∀ x, State.writtenVersion ver i ≠ entryVerName x ∧
    chosenVersion ver i ≠ entryVerName x
  ref : targets ≠ [] → st.has (st.canon ref) = true
  reads : WriteReads st place wk
  row : ∀ e, region.entry = some e → RowReads st e

/-- The state after the first `k` targets. -/
structure Stage (st s : State σ) (ver : String) (k : Nat) : Prop where
  inv : ThroughInv st s
  facts : s.facts = st.facts
  names : ∀ y, s.has y = true → st.has y = true ∨
    ∃ j, j < k ∧ (y = State.writtenVersion ver j ∨ y = chosenVersion ver j)
  rooted : ∀ r, (st.rootVer r).isSome = true → (s.rootVer r).isSome = true

theorem Stage.start {st : State σ} (w : WF st) (ver : String) : Stage st st ver 0 :=
  ⟨⟨Rooted.refl st, w, fun _ h => Or.inl h⟩, rfl, fun _ h => Or.inl h, fun _ h => h⟩

/-- What one target's part of the write does: nothing where its root is not
in the state, else two nodes more and the root's new version. -/
structure Stepped (s s' : State σ) (ref : String) (place : SPath) (wk : WriteKind) (ver : String)
    (region : State.ThroughSource) (t : RefTarget) (k : Nat) (old : String) (ty : σ.Ty) : Prop where
  rootVer : s.rootVer t.root = some old
  oldTy : s.tyOf old = some ty
  roots : ∀ rv ∈ s'.roots, rv = (t.root, chosenVersion ver k) ∨ (rv ∈ s.roots ∧ rv.1 ≠ t.root)
  self : s'.rootVer t.root = some (chosenVersion ver k)
  other : ∀ r, r ≠ t.root → s'.rootVer r = s.rootVer r
  written : s'.node? (State.writtenVersion ver k) =
    some ⟨State.writtenVersion ver k, .ver (throughVersion ref place wk region s t old), ty⟩
  chosen : s'.node? (chosenVersion ver k) =
    some ⟨chosenVersion ver k, .ver (.cond t.cond t.choice (State.writtenVersion ver k) old), ty⟩

theorem has_addNode_ne {s : State σ} {name y : String} (k : NodeKind) (ty : σ.Ty) (h : y ≠ name) :
    (s.addNode name k ty).has y = s.has y := by
  show ((s.addNode name k ty).node? y).isSome = (s.node? y).isSome
  rw [addNode_node?_ne s name k ty h]

theorem step_spec {st s : State σ} {ref : String} {targets : List RefTarget} {place : SPath} {wk : WriteKind}
    {ver : String} {region : State.ThroughSource} (F : ThroughFormed st ref targets place wk ver region) {k : Nat}
    (hk : k < targets.length) {t : RefTarget} (ht : t ∈ targets) (I : Stage st s ver k) :
    Stage st (throughStep ref place wk ver region s (t, k)) ver (k + 1) ∧
      ((throughStep ref place wk ver region s (t, k) = s ∧ s.rootVer t.root = none) ∨
        ∃ old ty, Stepped s (throughStep ref place wk ver region s (t, k)) ref place wk ver region t k old ty) := by
  obtain ⟨n1, n2⟩ := F.names k hk
  have hinv := throughStep_inv I.inv ((F.target t ht).mono I.inv.rooted.adds.kept) n1 n2
    (F.ref (List.ne_nil_of_mem ht)) F.reads F.row (region := region)
  have hf : s.has (State.writtenVersion ver k) = false := by
    cases hh : s.has (State.writtenVersion ver k) with
    | false => rfl
    | true =>
      rcases I.names _ hh with h | ⟨j, hj, h | h⟩
      · rw [n1.new] at h
        cases h
      · have := written_inj h
        omega
      · exact absurd h written_ne_chosen
  have hc : s.has (chosenVersion ver k) = false := by
    cases hh : s.has (chosenVersion ver k) with
    | false => rfl
    | true =>
      rcases I.names _ hh with h | ⟨j, hj, h | h⟩
      · rw [n2.new] at h
        cases h
      · exact absurd h.symm written_ne_chosen
      · have := chosen_inj h
        omega
  cases hr : s.rootVer t.root with
  | none =>
    have hs : throughStep ref place wk ver region s (t, k) = s := by
      unfold throughStep
      dsimp only
      rw [hr]
    rw [hs]
    exact ⟨⟨I.inv, I.facts, fun y hy => (I.names y hy).imp id fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩, I.rooted⟩,
      Or.inl ⟨rfl, rfl⟩⟩
  | some old =>
    obtain ⟨ty, hty⟩ := version_typed I.inv.wf hr
    have hs : throughStep ref place wk ver region s (t, k) =
        (((s.addNode (State.writtenVersion ver k) (.ver (throughVersion ref place wk region s t old)) ty).addNode
          (chosenVersion ver k) (.ver (.cond t.cond t.choice (State.writtenVersion ver k) old)) ty).setRoot t.root
            (chosenVersion ver k)) := by
      unfold throughStep
      dsimp only
      rw [hr]
      dsimp only
      rw [hty]
      rfl
    have hne : State.writtenVersion ver k ≠ chosenVersion ver k := written_ne_chosen
    have hc1 : (s.addNode (State.writtenVersion ver k) (.ver (throughVersion ref place wk region s t old)) ty).has
        (chosenVersion ver k) = false := by
      rw [has_addNode_ne _ _ hne.symm]
      exact hc
    have hself : (throughStep ref place wk ver region s (t, k)).rootVer t.root = some (chosenVersion ver k) := by
      rw [hs]
      exact setRoot_rootVer_self _ _ _
    have hother : ∀ r, r ≠ t.root → (throughStep ref place wk ver region s (t, k)).rootVer r = s.rootVer r := by
      intro r h
      rw [hs, setRoot_rootVer_ne _ _ h]
      unfold State.rootVer
      rw [addNode_roots, addNode_roots]
    refine ⟨⟨hinv, ?_, fun y hy => ?_, fun r h => ?_⟩,
      Or.inr ⟨old, ty, hr, hty, fun rv hrv => ?_, hself, hother, ?_, ?_⟩⟩
    · rw [hs, setRoot_facts, addNode_facts, addNode_facts]
      exact I.facts
    · by_cases h1 : y = chosenVersion ver k
      · exact Or.inr ⟨k, by omega, Or.inr h1⟩
      by_cases h2 : y = State.writtenVersion ver k
      · exact Or.inr ⟨k, by omega, Or.inl h2⟩
      rw [hs] at hy
      have hy' : ((s.addNode (State.writtenVersion ver k) (.ver (throughVersion ref place wk region s t old))
          ty).addNode (chosenVersion ver k) (.ver (.cond t.cond t.choice (State.writtenVersion ver k) old)) ty).has y = true := hy
      rw [has_addNode_ne _ _ h1, has_addNode_ne _ _ h2] at hy'
      exact (I.names y hy').imp id fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩
    · by_cases h1 : r = t.root
      · rw [h1, hself]
        rfl
      · rw [hother r h1]
        exact I.rooted r h
    · rw [hs] at hrv
      have h4 := Iterations.setRoot_mem hrv
      rw [addNode_roots, addNode_roots] at h4
      exact h4
    · rw [hs, setRoot_node?, addNode_node?_ne _ _ _ _ hne]
      exact addNode_node?_self s _ _ ty hf
    · rw [hs, setRoot_node?]
      exact addNode_node?_self _ _ _ ty hc1

/-! ## What the other roots keep -/

/-- Each root of `b` that is not skipped has a version of the content and
type of one that `a` has for it, the contents and types being those of a
later state. -/
structure KeepRoots (memo : List (String × Option Held)) (T : String → Option σ.Ty) (skip : String → Prop)
    (a b : State σ) : Prop where
  mem : ∀ rv ∈ b.roots, ¬skip rv.1 → ∃ o, (rv.1, o) ∈ a.roots ∧ contentIn memo rv.2 = contentIn memo o ∧ T rv.2 = T o
  ver : ∀ r n, ¬skip r → b.rootVer r = some n → ∃ o, a.rootVer r = some o ∧ contentIn memo n = contentIn memo o ∧
    T n = T o

theorem KeepRoots.refl (memo : List (String × Option Held)) (T : String → Option σ.Ty) (skip : String → Prop)
    (a : State σ) : KeepRoots memo T skip a a :=
  ⟨fun rv h _ => ⟨rv.2, h, rfl, rfl⟩, fun _ n _ h => ⟨n, h, rfl, rfl⟩⟩

theorem KeepRoots.trans {memo : List (String × Option Held)} {T : String → Option σ.Ty} {skip : String → Prop}
    {a b c : State σ} (h1 : KeepRoots memo T skip a b) (h2 : KeepRoots memo T skip b c) :
    KeepRoots memo T skip a c := by
  refine ⟨fun rv h hs => ?_, fun r n hs h => ?_⟩
  · obtain ⟨o, m1, c1, t1⟩ := h2.mem rv h hs
    obtain ⟨o', m2, c2, t2⟩ := h1.mem (rv.1, o) m1 hs
    exact ⟨o', m2, c1.trans c2, t1.trans t2⟩
  · obtain ⟨o, m1, c1, t1⟩ := h2.ver r n hs h
    obtain ⟨o', m2, c2, t2⟩ := h1.ver r o hs m1
    exact ⟨o', m2, c1.trans c2, t1.trans t2⟩

theorem KeepRoots.mono {memo : List (String × Option Held)} {T : String → Option σ.Ty} {skip skip' : String → Prop}
    {a b : State σ} (h : KeepRoots memo T skip a b) (hs : ∀ r, skip r → skip' r) : KeepRoots memo T skip' a b :=
  ⟨fun rv hm h1 => h.mem rv hm fun h2 => h1 (hs _ h2), fun r n h1 hr => h.ver r n (fun h2 => h1 (hs _ h2)) hr⟩

/-- The version that chooses has the written content where its target is
selected, and else the old one. -/
theorem chosen_content {S s s' : State σ} (hS : WF S) (u : SValuation) (hkept : NodesKept s' S) {ref : String}
    {place : SPath} {wk : WriteKind} {ver : String} {region : State.ThroughSource} {t : RefTarget} {k : Nat} {old : String}
    {ty : σ.Ty} (P : Stepped s s' ref place wk ver region t k old ty) :
    contentIn (evalAll σ u S) (chosenVersion ver k) =
      if t.selected u (evalAll σ u S) = true then contentIn (evalAll σ u S) (State.writtenVersion ver k)
      else contentIn (evalAll σ u S) old := by
  rw [content_node hS u (hkept _ _ P.chosen) rfl]
  rfl

theorem step_keep {S s s' : State σ} (hS : WF S) (u : SValuation) (hks : NodesKept s S) (hkept : NodesKept s' S)
    {ref : String} {place : SPath} {wk : WriteKind} {ver : String} {region : State.ThroughSource} {t : RefTarget} {k : Nat}
    {old : String} {ty : σ.Ty} (P : Stepped s s' ref place wk ver region t k old ty) (skip : String → Prop)
    (h : skip t.root ∨ t.selected u (evalAll σ u S) = false) :
    KeepRoots (evalAll σ u S) S.tyOf skip s s' := by
  have hc : ¬skip t.root → contentIn (evalAll σ u S) (chosenVersion ver k) = contentIn (evalAll σ u S) old := by
    intro hn
    rw [chosen_content hS u hkept P, h.resolve_left hn]
    rfl
  have ht : S.tyOf (chosenVersion ver k) = S.tyOf old := by
    rw [Extend.tyOf_of_node? (hkept _ _ P.chosen), hks.tyOf _ P.oldTy]
  refine ⟨fun rv hrv hs => ?_, fun r n hs hr => ?_⟩
  · rcases P.roots rv hrv with h1 | h1
    · rw [h1] at hs ⊢
      exact ⟨old, mem_of_lookup _ P.rootVer, hc hs, ht⟩
    · exact ⟨rv.2, h1.1, rfl, rfl⟩
  · by_cases h1 : r = t.root
    · rw [h1] at hs hr ⊢
      rw [P.self] at hr
      cases hr
      exact ⟨old, P.rootVer, hc hs, ht⟩
    · rw [P.other r h1] at hr
      exact ⟨n, hr, rfl, rfl⟩

theorem fold_stage {st : State σ} {ref : String} {targets : List RefTarget} {place : SPath} {wk : WriteKind}
    {ver : String} {region : State.ThroughSource} (F : ThroughFormed st ref targets place wk ver region) :
    ∀ (l : List RefTarget) (k : Nat) (s : State σ), (∀ t ∈ l, t ∈ targets) → k + l.length ≤ targets.length →
      Stage st s ver k → Stage st ((l.zipIdx k).foldl (throughStep ref place wk ver region) s) ver (k + l.length) ∧
        NodesKept s ((l.zipIdx k).foldl (throughStep ref place wk ver region) s)
  | [], _, _, _, _, I => ⟨I, fun _ _ h => h⟩
  | t :: l, k, s, hm, hl, I => by
    rw [List.length_cons] at hl
    rw [List.zipIdx_cons, List.foldl_cons]
    have h1 := (step_spec F (by omega) (hm t List.mem_cons_self) I).1
    have h2 := fold_stage F l (k + 1) _ (fun x hx => hm x (List.mem_cons_of_mem _ hx)) (by omega) h1
    rw [show k + (t :: l).length = k + 1 + l.length by rw [List.length_cons]; omega]
    exact ⟨h2.1, fun x n hx => h2.2 x n (throughStep_kept ref place wk ver region s (t, k) x n hx)⟩

/-- Targets that are not selected leave each root its content. -/
theorem fold_keep {st S : State σ} (hS : WF S) (u : SValuation) {ref : String} {targets : List RefTarget}
    {place : SPath} {wk : WriteKind} {ver : String} {region : State.ThroughSource} (F : ThroughFormed st ref targets place wk ver region) :
    ∀ (l : List RefTarget) (k : Nat) (s : State σ), (∀ t ∈ l, t ∈ targets) → k + l.length ≤ targets.length →
      Stage st s ver k → (∀ t ∈ l, t.selected u (evalAll σ u S) = false) →
        NodesKept ((l.zipIdx k).foldl (throughStep ref place wk ver region) s) S →
          KeepRoots (evalAll σ u S) S.tyOf (fun _ => False) s
            ((l.zipIdx k).foldl (throughStep ref place wk ver region) s)
  | [], _, s, _, _, _, _, _ => KeepRoots.refl _ _ _ s
  | t :: l, k, s, hm, hl, I, hn, hk => by
    rw [List.length_cons] at hl
    rw [List.zipIdx_cons, List.foldl_cons] at hk ⊢
    obtain ⟨h1, h3⟩ := step_spec F (by omega) (hm t List.mem_cons_self) I
    have hm' : ∀ x ∈ l, x ∈ targets := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    have h2 := (fold_stage F l (k + 1) _ hm' (by omega) h1).2
    have k1 : NodesKept (throughStep ref place wk ver region s (t, k)) S := fun x n hx => hk x n (h2 x n hx)
    have k0 : NodesKept s S := fun x n hx => k1 x n (throughStep_kept ref place wk ver region s (t, k) x n hx)
    refine KeepRoots.trans ?_ (fold_keep hS u F l (k + 1) _ hm' (by omega) h1
      (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hk)
    rcases h3 with ⟨h3, _⟩ | ⟨old, ty, P⟩
    · rw [h3]
      exact KeepRoots.refl _ _ _ s
    · exact step_keep hS u k0 k1 P _ (Or.inr (hn t List.mem_cons_self))

/-! ## The contents after a write through a reference -/

theorem selected_same {st S : State σ} {u : SValuation} (C : Same st S u u) {t : RefTarget} (ht : TargetOk st t) :
    t.selected u (evalAll σ u S) = t.selected u (evalAll σ u st) := by
  have hc := choice_has ht
  unfold RefTarget.selected
  cases h : t.choice with
  | none => rfl
  | some c =>
    rw [h] at hc
    show (u.holds t.cond && (contentIn (evalAll σ u S) c).isSome) =
      (u.holds t.cond && (contentIn (evalAll σ u st) c).isSome)
    rw [C.content c (hc c List.mem_cons_self)]

theorem throughVersion_rooted {st s : State σ} (R : Rooted st s) (ref : String) (place : SPath) (wk : WriteKind)
    (region : State.ThroughSource) (t : RefTarget) (old : String) :
    throughVersion ref place wk region s t old = throughVersion ref place wk region st t old := by
  unfold throughVersion State.writeVersion
  simp only [R.rangeSource, R.writeSource, R.projectionOf]

/-- A target's new version reads the old one by its content and type alone. -/
theorem throughVersion_old {st : State σ} {u : SValuation} {memo : List (String × Option Held)}
    {T : String → Option σ.Ty} {old old' : String} (hc : contentIn memo old = contentIn memo old') (ht : T old = T old')
    (name ref : String) (place : SPath) (wk : WriteKind) (region : State.ThroughSource) (t : RefTarget) (ty : σ.Ty) :
    nodeContent σ u memo T ⟨name, .ver (throughVersion ref place wk region st t old), ty⟩ =
      nodeContent σ u memo T ⟨name, .ver (throughVersion ref place wk region st t old'), ty⟩ := by
  have hv : contentValue memo old = contentValue memo old' := by rw [contentValue_eq, contentValue_eq, hc]
  unfold throughVersion State.writeVersion
  cases region.entry with
  | some e =>
    obtain ⟨row, roots⟩ := e
    cases hl : roots.lookup t.root with
    | none => simp only [nodeContent, hl, Option.getD_none, hv, ht]
    | some _ => simp only [nodeContent, hl, Option.getD_some, hv]
  | none =>
    dsimp only
    cases hp : (t.capture == .plain) with
    | true =>
      cases hq : st.projectionOf t.root with
      | none => simp only [↓reduceIte, nodeContent, hv, ht]
      | some c => simp only [↓reduceIte, nodeContent, hv, ht]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, nodeContent, hv, ht]

/-- The versions after a write through a reference that selects one of its
targets, whatever the store holds: every version of the selected root has the
content its new version's definition gives from the state before the write,
and each other root, in its current version too, keeps a content and a type it
had. Each node of the state before keeps its content (`Same`). The new version is a step's write, a
range's slot or a call's effect region (`throughVersion`). -/
theorem writeThrough_contents {st : State σ} (w : WF st) {ref : String} {targets : List RefTarget} {place : SPath}
    {wk : WriteKind} {ver : String} {region : State.ThroughSource} (F : ThroughFormed st ref targets place wk ver region)
    {pre post : List RefTarget} {t : RefTarget} (hts : targets = pre ++ t :: post) {u : SValuation}
    (hsel : t.selected u (evalAll σ u st) = true)
    (hno : ∀ x ∈ pre ++ post, x.selected u (evalAll σ u st) = false) {old : String} {ty : σ.Ty}
    (hr : st.rootVer t.root = some old) (hty : st.tyOf old = some ty) {S : State σ}
    (hSe : S = st.writeThrough ref targets place wk ver region) :
    Stage st S ver targets.length ∧ Same st S u u ∧ (S.rootVer t.root).isSome = true ∧
      (∀ rv ∈ S.roots, rv.1 = t.root → S.tyOf rv.2 = some ty ∧ contentIn (evalAll σ u S) rv.2 =
        nodeContent σ u (evalAll σ u S) S.tyOf ⟨State.writtenVersion ver pre.length,
          .ver (throughVersion ref place wk region st t old), ty⟩) ∧
      (∀ rv ∈ S.roots, rv.1 ≠ t.root → ∃ o, (rv.1, o) ∈ st.roots ∧
        contentIn (evalAll σ u S) rv.2 = contentIn (evalAll σ u S) o ∧ S.tyOf rv.2 = S.tyOf o) ∧
      (∃ o, S.node? (State.writtenVersion ver pre.length) = some ⟨State.writtenVersion ver pre.length,
        .ver (throughVersion ref place wk region st t o), ty⟩) ∧
      ∀ r n, r ≠ t.root → S.rootVer r = some n → ∃ o, st.rootVer r = some o ∧
        contentIn (evalAll σ u S) n = contentIn (evalAll σ u S) o ∧ S.tyOf n = S.tyOf o := by
  have hlen : targets.length = pre.length + 1 + post.length := by
    rw [hts, List.length_append, List.length_cons]
    omega
  have hmpre : ∀ x ∈ pre, x ∈ targets := fun x hx => by
    rw [hts]
    exact List.mem_append_left _ hx
  have hmt : t ∈ targets := by
    rw [hts]
    exact List.mem_append_right _ List.mem_cons_self
  have hmpost : ∀ x ∈ post, x ∈ targets := fun x hx => by
    rw [hts]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = (pre.zipIdx 0).foldl (throughStep ref place wk ver region) st := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = throughStep ref place wk ver region s0 (t, pre.length) := ⟨_, rfl⟩
  have hS2 : S = (post.zipIdx (pre.length + 1)).foldl (throughStep ref place wk ver region) s1 := by
    rw [hSe, writeThrough_eq, hts, List.zipIdx_append, List.foldl_append, Nat.zero_add, List.zipIdx_cons,
      List.foldl_cons, hs1, hs0]
  have A0 := fold_stage F pre 0 st hmpre (by omega) (Stage.start w ver)
  rw [← hs0, Nat.zero_add] at A0
  have A1 := step_spec F (by omega) hmt A0.1
  rw [← hs1] at A1
  have A2 := fold_stage F post (pre.length + 1) s1 hmpost (by omega) A1.1
  rw [← hS2, ← hlen] at A2
  have hS := A2.1.inv.wf
  have k1 : NodesKept s1 S := A2.2
  have k0 : NodesKept s0 S := fun x n hx => k1 x n (by
    rw [hs1]
    exact throughStep_kept ref place wk ver region s0 (t, pre.length) x n hx)
  have C := Same.of_kept w.wellFormed hS.wellFormed A2.1.inv.rooted.adds.nodes u
  have hsel' : t.selected u (evalAll σ u S) = true := (selected_same C (F.target t hmt)).trans hsel
  have K0 := fold_keep hS u F pre 0 st hmpre (by omega) (Stage.start w ver)
    (fun x hx => (selected_same C (F.target x (hmpre x hx))).trans (hno x (List.mem_append_left _ hx)))
    (by rw [← hs0]; exact k0)
  rw [← hs0] at K0
  have K2 := fold_keep hS u F post (pre.length + 1) s1 hmpost (by omega) A1.1
    (fun x hx => (selected_same C (F.target x (hmpost x hx))).trans (hno x (List.mem_append_right _ hx)))
    (by rw [← hS2]; exact fun _ _ h => h)
  rw [← hS2] at K2
  have hsome : (st.rootVer t.root).isSome = true := by rw [hr]; rfl
  rcases A1.2 with ⟨_, hnone⟩ | ⟨old0, ty0, P⟩
  · have := A0.1.rooted _ hsome
    rw [hnone] at this
    cases this
  obtain ⟨o, ho, hco, hto⟩ := K0.ver t.root old0 (fun h => h) P.rootVer
  rw [hr] at ho
  cases ho
  have hold : S.tyOf old = some ty := (C.types old (has_of_tyOf hty)).trans hty
  have hty0 : ty0 = ty := by
    have h1 := k0.tyOf _ P.oldTy
    rw [hto, hold] at h1
    exact (Option.some.inj h1).symm
  have K := (K0.mono (skip' := (· = t.root)) fun _ h => h.elim).trans
    ((step_keep hS u k0 k1 P (· = t.root) (Or.inl rfl)).trans (K2.mono fun _ h => h.elim))
  refine ⟨A2.1, C, A2.1.rooted _ hsome, fun rv hrv hrr => ?_, fun rv hrv hne => K.mem rv hrv hne, ⟨old0, ?_⟩,
    fun r n hne h => K.ver r n hne h⟩
  · obtain ⟨n, hm, hcn, htn⟩ := K2.mem rv hrv fun h => h
    have hn : n = chosenVersion ver pre.length := by
      rcases P.roots _ hm with h1 | h1
      · exact (Prod.mk.inj h1).2
      · exact absurd hrr h1.2
    rw [hn] at hcn htn
    refine ⟨?_, ?_⟩
    · rw [htn, Extend.tyOf_of_node? (k1 _ _ P.chosen), hty0]
    · rw [hcn, chosen_content hS u k1 P, hsel']
      show contentIn (evalAll σ u S) (State.writtenVersion ver pre.length) = _
      rw [content_node hS u (k1 _ _ P.written) rfl, throughVersion_rooted A0.1.inv.rooted, hty0]
      exact throughVersion_old hco hto _ ref place wk region t ty
  · rw [k1 _ _ P.written, throughVersion_rooted A0.1.inv.rooted, hty0]

/-! ## A write through a reference -/

/-- The place a write through a reference changes is the one its target's
version names. -/
theorem throughPlace_backed {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} (h : throughPlace σ st v s ref t path = some p) :
    (t.capture == .plain) = true ∧ placeAtPath σ st v t.root (t.path ++ path.canonical st.canon) = some p ∨
      (t.capture == .plain) = false ∧ heldWithin σ st v t (t.capture.source (st.canon ref)) = true ∧
        ∃ q, rangeAddress σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
          (t.capture.below ++ path.canonical st.canon) = some (p, q) ∧
          slotBacked ((st.rootVer t.root).bind (contentValue (evalAll σ v st))) s p q = true := by
  unfold throughPlace at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p1, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases hb : (t.capture == .plain) with
  | true =>
    simp only [hb, ↓reduceIte] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    have h1 : p1 = q := of_guard_some hg
    have h2 : p1 = p := Option.some.inj h
    refine Or.inl ⟨rfl, ?_⟩
    rw [hq, ← h1, h2]
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, hin, h⟩ := Option.bind_eq_some_iff.1 h
    have hin := (Bool.or_eq_true_iff.1 (of_guard_some hin)).resolve_left Bool.false_ne_true
    have h1 : p1 = q := of_guard_some hg
    have h2 : p1 = p := Option.some.inj h
    obtain ⟨⟨p2, r⟩, hr, h3⟩ := Option.bind_eq_some_iff.1 hq
    split at h3
    · next backed =>
      have h4 : p2 = p := (Option.some.inj h3).trans (h1.symm.trans h2)
      subst p2
      exact Or.inr ⟨rfl, hin, r, hr, backed⟩
    · cases h3

theorem throughPlace_at {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} (h : throughPlace σ st v s ref t path = some p) :
    (t.capture == .plain) = true ∧ placeAtPath σ st v t.root (t.path ++ path.canonical st.canon) = some p ∨
      (t.capture == .plain) = false ∧ heldWithin σ st v t (t.capture.source (st.canon ref)) = true ∧
        ∃ q, rangeAddress σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
          (t.capture.below ++ path.canonical st.canon) = some (p, q) := by
  rcases throughPlace_backed h with plain | ⟨other, inside, q, addr, _⟩
  · exact .inl plain
  · exact .inr ⟨other, inside, q, addr⟩

theorem rangeAddress_val {st : State σ} {u v : SValuation} (hp : u.place = v.place)
    (he : evalAll σ u st = evalAll σ v st) (src : RangeSource) (path : SPath) :
    rangeAddress σ st u src path = rangeAddress σ st v src path := by
  unfold rangeAddress
  rw [hp, he]

theorem selected_val {u v : SValuation} (holds : u.holds = v.holds) (memo : List (String × Option Held)) (t : RefTarget) :
    t.selected u memo = t.selected v memo := by
  unfold RefTarget.selected
  rw [holds]

/-- A read and a write resolve the same place under valuations that agree
on the choices, root places and evaluated contents of this state. -/
theorem throughPlace_val {S : State σ} {u v : SValuation} (place : u.place = v.place) (holds : u.holds = v.holds)
    (same : evalAll σ u S = evalAll σ v S) (s : Store) (ref : String) (t : RefTarget) (path : SPath) :
    throughPlace σ S u s ref t path = throughPlace σ S v s ref t path := by
  unfold throughPlace
  dsimp only
  rw [same, selected_val holds]
  have within : ∀ r x, heldWithin σ S u r x = heldWithin σ S v r x := by
    intro r x
    unfold heldWithin
    dsimp only
    rw [same, place]
  simp only [placeAtPath_val place same, rangeAddress_val place same, within]

theorem placeAtPath_root {st : State σ} {u : SValuation} {root : String} {path : SPath} {p : Place}
    (h : placeAtPath σ st u root path = some p) : ∃ old, st.rootVer root = some old := by
  cases hr : st.rootVer root with
  | some old => exact ⟨old, rfl⟩
  | none => cases h1 : u.place root <;> simp [placeAtPath, hr, h1] at h

/-- The write a step makes through a reference is formed of the state's own
targets, operands and new names. -/
theorem through_formed {st : State σ} {ref ver : String} {place : SPath} {w : WriteKind} (wf : WF st)
    (hf : (Act.through ref place w ver).formedIn st = true) :
    ThroughFormed st ref (st.targetsOf st.nodes.length ref) (place.canonical st.canon) (st.canonWrite w) ver
      { locs := st.locationsOf } := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨h1, some_⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩ := hf
  have hrefh : st.has (st.canon ref) = true := has_of_isVal h1
  refine ⟨targetsOf_ok wf _ ref, fun i hi => ?_, fun i hi x => ?_, fun _ => hrefh,
    ⟨?_, fun x hx => has_of_isVal (canonWrite_reads h3 x hx)⟩, fun _ h => nomatch h⟩
  · have h6 := List.all_eq_true.1 h5 i (List.mem_range.2 hi)
    rw [Bool.and_eq_true] at h6
    exact ⟨fresh_name h6.1, fresh_name h6.2⟩
  · have h6 := List.all_eq_true.1 h5 i (List.mem_range.2 hi)
    rw [Bool.and_eq_true] at h6
    exact ⟨fresh_ne_entry h6.1 x, fresh_ne_entry h6.2 x⟩
  · cases hts : st.targetsOf st.nodes.length ref with
    | nil => simp [hts] at some_
    | cons t rest =>
      have h6 := List.all_eq_true.1 h4 t (by rw [hts]; exact List.mem_cons_self)
      rw [Bool.and_eq_true] at h6
      refine subscripts_has ?_
      have h7 := h6.1
      split at h7
      · have h8 := capturePath_subscripts h7
        rw [subscripts_append, List.all_append, Bool.and_eq_true] at h8
        exact h8.2
      · rw [Bool.and_eq_true, Bool.and_eq_true, subscripts_append, List.all_append, Bool.and_eq_true] at h7
        exact h7.1.2.2

/-- A write through a reference that selects one of its targets, under a
valuation `u` with the contents and choices that `v`, by which the act is
taken, gives the state. -/
theorem through_wrote {st : State σ} {a : ArrivalAt σ} {u v : SValuation} {ref ver : String} {place : SPath}
    {w : WriteKind} {p : Place} {c : Option Held} {s' : Store} {pre post : List RefTarget} {t : RefTarget}
    (hw : st.WellFormed = true) (hcu : CoversUnder σ st a u) (hf : (Act.through ref place w ver).formedIn st = true)
    (hts : st.targetsOf st.nodes.length ref = pre ++ t :: post) (hsel : t.selected v (evalAll σ v st) = true)
    (hno : ∀ x ∈ pre ++ post, x.selected v (evalAll σ v st) = false) (he : evalAll σ u st = evalAll σ v st)
    (hpl : u.place = v.place) (hholds : u.holds = v.holds) (hp : throughPlace σ st v a.store ref t place = some p)
    (hg : WriteGives st (evalAll σ v st) c w)
    (hown : w = .effect → u.own (State.writtenVersion ver pre.length) = c) (hput : a.store.put p c = some s') :
    ∃ old ty p0 q, Wrote st (st.perform (.through ref place w ver)) a u t.root old ty p0 p q c := by
  have wf := wellFormed_iff.1 hw
  have F := through_formed wf hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ := hf
  have hrefh : st.has (st.canon ref) = true := has_of_isVal h1
  have hplace := F.reads.1
  have htm : t ∈ st.targetsOf st.nodes.length ref := by
    rw [hts]
    exact List.mem_append_right _ List.mem_cons_self
  have hselv : ∀ x : RefTarget, x.selected u (evalAll σ u st) = x.selected v (evalAll σ v st) := by
    intro x
    unfold RefTarget.selected
    rw [he, hholds]
  have hno' : ∀ x ∈ pre ++ post, x.selected u (evalAll σ u st) = false := fun x hx => (hselv x).trans (hno x hx)
  -- The path the target's version has the write at, and where it leads.
  have hroot : ∃ old, st.rootVer t.root = some old := by
    rcases throughPlace_at hp with ⟨_, h6⟩ | ⟨_, _, q, h6⟩
    · exact placeAtPath_root h6
    · obtain ⟨x, _, h7, _⟩ := address_parts (rangeAddress_spec h6).1
      cases hr : st.rootVer t.root with
      | some old => exact ⟨old, rfl⟩
      | none =>
        have h8 : (st.rootVer t.root).bind (contentValue (evalAll σ v st)) = some x := h7
        rw [hr] at h8
        cases h8
  obtain ⟨old, hr⟩ := hroot
  obtain ⟨ty, hty⟩ := version_typed wf hr
  obtain ⟨p0, hp0, _⟩ := hcu.2.2.2.1 (t.root, old) (mem_of_lookup _ hr)
  have hp0' : a.place t.root = some p0 := hp0
  have hpu : u.place t.root = some p0 := by
    rw [hcu.2.1]
    exact hp0'
  obtain ⟨S, hSe⟩ : ∃ S, S = st.perform (.through ref place w ver) := ⟨_, rfl⟩
  have hSe' : S = st.writeThrough ref (st.targetsOf st.nodes.length ref) (place.canonical st.canon)
      (st.canonWrite w) ver { locs := st.locationsOf } := hSe
  obtain ⟨I, C, _, hmine, hothers, _, hcurrent⟩ := writeThrough_contents wf F hts ((hselv t).trans hsel) hno' hr hty hSe'
  rw [← hSe]
  have hent : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hx
    rcases I.names _ hx with h | ⟨j, hj, h | h⟩
    · exact h
    · exact absurd h.symm (F.entries j hj x).1
    · exact absurd h.symm (F.entries j hj x).2
  have hleaves := leaves_of (name := State.writtenVersion ver pre.length) C he hown h3 hg
  have hwritten : ∃ q, Lands st (evalAll σ u st) p0 t.root p q ∧ Written q c (contentIn (evalAll σ u st) old)
      (nodeContent σ u (evalAll σ u S) S.tyOf ⟨State.writtenVersion ver pre.length,
        .ver (throughVersion ref (place.canonical st.canon) (st.canonWrite w) { locs := st.locationsOf } st t old), ty⟩) := by
    unfold throughVersion
    rcases throughPlace_backed hp with ⟨h6, h7⟩ | ⟨h6, hin, q, h7, backed⟩
    · rw [← placeAtPath_val hpl he] at h7
      simp only [h6, ↓reduceIte]
      refine version_written hw C hpu hr hty (fun i hi => ?_) hleaves hput h7
      rw [subscripts_append] at hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (targetsOf_ok wf _ ref t htm).path i hi
      · exact hplace i hi
    · have hok := targetsOf_ok wf st.nodes.length ref t htm
      have hself : st.rangeSource t.root (st.canon ref) = st.rangeSource t.root ref := by
        unfold State.rangeSource
        rw [canon_of_has hw hrefh]
      have hcc : st.rangeSource t.root (t.capture.source (st.canon ref)) =
          st.rangeSource t.root (t.capture.source ref) := by
        cases t.capture <;> first
          | exact hself
          | rfl
      have hcl : st.writeSource (st.locationsOf t) t.root (t.capture.source (st.canon ref)) =
          st.writeSource (st.locationsOf t) t.root (t.capture.source ref) := by
        cases t.capture <;> first
          | (show st.writeSource (st.locationsOf t) t.root (st.canon ref) = st.writeSource (st.locationsOf t) t.root ref
             unfold State.writeSource
             rw [hself, canon_of_has hw hrefh])
          | rfl
      have hin' := heldWithin_at hin hr
      rw [hcl, hcc, ← he, ← hpl] at hin'
      rw [← rangeAddress_val hpl he, hcc] at h7
      simp only [h6, Bool.false_eq_true, ↓reduceIte]
      exact ⟨q, rangeAddress_lands hpu h7,
        slots_written C hr (has_of_tyOf hty) (rangeSource_has wf t.root (hok.source wf hrefh)) (fun i hi => by
          rw [subscripts_append] at hi
          rcases List.mem_append.1 hi with hi | hi
          · exact hok.below i hi
          · exact hplace i hi) hleaves h7 (fun _ => ⟨a.store, s', by
            rw [hr, Option.bind_some, ← he] at backed
            exact backed, hput⟩) hin'⟩
  obtain ⟨q, hl, hwr⟩ := hwritten
  refine ⟨old, ty, p0, q, { rooted := I.inv.rooted, wf := I.inv.wf, facts := I.facts, entries := hent, new := I.inv.new
                            same := C, rootVer := hr, oldTy := hty, place := hp0', lands := hl, keeps := I.rooted
                            mine := fun rv hrv hrr => ?_, others := hothers, current := hcurrent }⟩
  obtain ⟨hnty, hcon⟩ := hmine rv hrv hrr
  refine ⟨hnty, ?_⟩
  rw [hcon]
  exact hwr

/-- The one target a reference selects among its targets, and the others. -/
theorem selected_split {v : SValuation} {memo : List (String × Option Held)} {targets : List RefTarget} {t : RefTarget}
    (one : targets.filter (RefTarget.selected v memo) = [t]) :
    ∃ pre post, targets = pre ++ t :: post ∧ ∀ x ∈ pre ++ post, x.selected v memo = false := by
  obtain ⟨pre, post, hts, hpre, _, hpost⟩ := List.filter_eq_cons_iff.1 one
  have hpost' := List.filter_eq_nil_iff.1 hpost
  refine ⟨pre, post, hts, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · simpa using hpre x hx
  · simpa using hpost' x hx

/-- Coverage uses the physical edit. Permission to perform it is
checked separately by the execution rule for the instruction. -/
theorem through_edit_covers {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {ref ver : String} {place : SPath}
    {w : WriteKind} (laws : StateLaws σ) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v)
    (hf : (Act.through ref place w ver).formedIn st = true)
    {t : RefTarget} {p : Place} {c : Option Held}
    (hsel : t.selected v (evalAll σ v st) = true)
    (hone : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (hp : throughPlace σ st v a.store ref t place = some p)
    (hg : WriteGives st (evalAll σ v st) c w) (hput : a.store.put p c = some a'.store)
    (hsame : a.sameBut a') (hattr : attributedWrite st a t.root p true = true)
    (hapart : PlaceApart st a t.root p) (htyped : StoreTyped σ (st.perform (.through ref place w ver)) a') :
    ∃ u, CoversUnder σ (st.perform (.through ref place w ver)) a' u ∧
      ActOutput st (.through ref place w ver) v u := by
  have hrooted : st.formalsRooted = true := by
    have hf' := hf
    simp only [Act.formedIn, Bool.and_eq_true] at hf'
    exact hf'.1.2
  obtain ⟨pre, post, hts, hno⟩ := selected_split hone
  have hlt : pre.length < (st.targetsOf st.nodes.length ref).length := by
    rw [hts, List.length_append, List.length_cons]
    omega
  have hn := ((through_formed (wellFormed_iff.1 hw) hf).names pre.length hlt).1.new
  have he := evalAll_supply (σ := σ) v st [(State.writtenVersion ver pre.length, c)] (supply_fresh hn c)
  have hcu := coversUnder_supply [(State.writtenVersion ver pre.length, c)] (supply_fresh hn c) hc
  obtain ⟨_, _, _, _, W⟩ := through_wrote hw hcu hf hts hsel hno he rfl rfl hp hg
    (fun _ => supply_own v (State.writtenVersion ver pre.length) c) hput
  exact ⟨_, W.covers laws hw hcu hrooted hput hsame hattr hapart htyped,
    output_of hw W.wf W.rooted.adds.nodes hn W.new⟩

theorem through_covers {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {ref ver : String} {place : SPath}
    {w : WriteKind} (laws : StateLaws σ) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v)
    (hf : (Act.through ref place w ver).formedIn st = true)
    (hact : ActTaken σ st v a a' (.through ref place w ver)) :
    ∃ u, CoversUnder σ (st.perform (.through ref place w ver)) a' u ∧
      ActOutput st (.through ref place w ver) v u := by
  obtain ⟨t, p, c, _, hsel, hone, _, hp, hg, hput, hsame, hattr, hapart, htyped, _⟩ := hact
  exact through_edit_covers laws hw hc hf hsel hone hp hg hput hsame hattr hapart htyped

theorem finish_covers {st : State σ} {a b : ArrivalAt σ} {v : SValuation} {s : ExchangeOrigin.Site σ}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (formed : s.last.formedIn st = true) (write : ExchangeOrigin.SecondWrite s st v a b) :
    ∃ u, CoversUnder σ (st.perform s.last) b u ∧ ActOutput st s.last v u := by
  obtain ⟨t, only, address, attributed, apart⟩ := write.address
  have mem : t ∈ (st.targetsOf st.nodes.length s.ref).filter (RefTarget.selected v (evalAll σ v st)) := by
    rw [only]
    exact List.mem_singleton.2 rfl
  exact through_edit_covers (ref := s.ref) (place := s.right.path) (ver := s.name ++ " second written")
    (w := .value (s.name ++ " operand 0")) laws wf cover formed (List.mem_filter.mp mem).2 only address
    write.saved write.put write.kept attributed apart write.store

end Writes

/-- Keep the output witness of this exact suffix, including the additional
content required by a known result. -/
theorem finish_input {σ : StateSetting} {s : ExchangeOrigin.Site σ} {a b : ExchangeOrigin.Cut σ} {v : SValuation}
    (laws : StateLaws σ) (wf : a.st.WellFormed = true) (formed : s.last.formedIn a.st = true)
    (step : ExchangeOrigin.Runs a [.finish s] b) (input : a.admits v)
    (cover : CoversUnder σ a.st a.arrival v) :
    ∃ u, b.admits u ∧ CoversUnder σ (a.st.perform s.last) b.arrival u ∧ KeepsInputs a.st v u ∧
      b.arrival.entry = a.arrival.entry ∧ ConstantsKept σ.toRelSetting a.arrival.store b.arrival.store := by
  cases step with
  | cons _ output prepare tail =>
    cases tail
    obtain ⟨batch, fresh, write, _⟩ := prepare v input cover
    simp only [ExchangeOrigin.Instruction.taken] at write
    obtain ⟨u, after, change⟩ := Writes.finish_covers laws wf (coversUnder_supply batch fresh cover) formed write
    refine ⟨u, ?_, after, ?_, write.kept.1, write.kept.2.2.2⟩
    · rw [output]
      exact ⟨v, batch, input, cover, fresh, write, change⟩
    intro n hn
    have same := change.1 n hn
    rw [evalAll_supply v a.st batch fresh] at same
    exact same
  | known x h _ output value prepare tail =>
    cases tail
    obtain ⟨batch, fresh, write, known⟩ := prepare v input cover
    simp only [ExchangeOrigin.Instruction.taken] at write
    obtain ⟨u, after, change⟩ := Writes.finish_covers laws wf (coversUnder_supply batch fresh cover) formed write
    refine ⟨u, ?_, after, ?_, write.kept.1, write.kept.2.2.2⟩
    · rw [output]
      exact ⟨⟨v, batch, input, cover, fresh, write, change⟩, (change.2 x value).symm.trans known⟩
    intro n hn
    have same := change.1 n hn
    rw [evalAll_supply v a.st batch fresh] at same
    exact same

end StateProof

/-- A write to a place of a root, direct or through a reference, keeps the
arrival covered. -/
theorem writeKeepsCovered : WriteKeepsCovered :=
  fun _ _ _ _ _ _ _ _ _ laws hw hc => ⟨StateProof.Writes.write_covers laws hw hc,
    StateProof.Writes.through_covers laws hw hc⟩

end Kernel
