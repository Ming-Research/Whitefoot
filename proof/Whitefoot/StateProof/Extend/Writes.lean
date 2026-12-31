module

public import Whitefoot.StateProof.Extend.Reads

/-!
# Writes keep a state well formed

A write gives a root a new version over the old one. `write_wf` and
`writeThrough_wf` give that the state keeps every node, fact, join and
carried form, its names, its known formals and its aliases (`Rooted`), and
stays well formed, where the versions' names are new to the state
(`VersionName`) and what the versions read is there. `writeThrough_wf` holds
for a write at the path of each target and for a call's effect region alike.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

open Growing ValueActs

variable {σ : StateSetting}

/-- `T` has what `st` has, at the same names, known formals and aliases; its
roots may be at new versions. -/
structure Rooted (st T : State σ) : Prop where
  adds : Adds st T
  names : T.names = st.names
  known : T.known = st.known
  aliases : T.aliases = st.aliases

theorem Rooted.refl (st : State σ) : Rooted st st := ⟨Adds.refl st, rfl, rfl, rfl⟩

theorem Rooted.trans {a b c : State σ} (h1 : Rooted a b) (h2 : Rooted b c) : Rooted a c :=
  ⟨h1.adds.trans h2.adds, h2.names.trans h1.names, h2.known.trans h1.known, h2.aliases.trans h1.aliases⟩

theorem Rooted.canon {st T : State σ} (h : Rooted st T) : T.canon = st.canon := by
  funext x
  exact canon_of_aliases h.aliases x

theorem Rooted.projectionOf {st T : State σ} (h : Rooted st T) (r : String) :
    T.projectionOf r = st.projectionOf r := by
  unfold State.projectionOf State.formal?
  rw [h.known, h.names]

theorem Rooted.rangeSource {st T : State σ} (h : Rooted st T) (root ref : String) :
    T.rangeSource root ref = st.rangeSource root ref := by
  unfold State.rangeSource
  rw [h.projectionOf, h.canon]

theorem Rooted.writeSource {st T : State σ} (h : Rooted st T) (locs : String → List HeaderLoc) (root ref : String) :
    T.writeSource locs root ref = st.writeSource locs root ref := by
  unfold State.writeSource
  rw [h.rangeSource, h.canon]

theorem addNode_rooted (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    Rooted st (st.addNode name k ty) :=
  ⟨addNode_adds st name k ty, addNode_names st name k ty, addNode_known st name k ty,
    addNode_aliases st name k ty⟩

theorem setRoot_rooted (st : State σ) (r ver : String) : Rooted st (st.setRoot r ver) :=
  ⟨⟨fun _ h => h, fun _ _ h => h, fun _ h => h, rfl, fun _ h => h⟩, rfl, rfl, rfl⟩

/-- What the name of a new version has to be in `st`. -/
structure VersionName (st : State σ) (name : String) : Prop where
  new : st.has name = false
  free : st.aliases.lookup name = none
  noConst : (σ.constant name).isNone = true
  notRead : name.startsWith "v " = false

theorem addNode_isVer {st : State σ} {name : String} {v : Ver} {ty : σ.Ty}
    (h : st.has name = true → st.isVer name = true) : (st.addNode name (.ver v) ty).isVer name = true := by
  cases hh : st.has name with
  | true =>
    rw [addNode_of_has st name _ ty hh]
    exact h hh
  | false => exact isVer_iff.2 ⟨_, v, addNode_node?_self st name _ ty hh, rfl⟩

/-- What a write reads: its place's subscripts and its value. -/
def WriteReads (st : State σ) (place : SPath) (wk : WriteKind) : Prop :=
  (∀ i ∈ place.subscripts, st.has i = true) ∧ ∀ x, wk = .value x → st.has x = true

theorem WriteReads.mono {st T : State σ} (h : NodesKept st T) {place : SPath} {wk : WriteKind}
    (hw : WriteReads st place wk) : WriteReads T place wk :=
  ⟨fun i hi => h.has (hw.1 i hi), fun x hx => h.has (hw.2 x hx)⟩

/-- What an entry of a call's row reads: its positions, and the versions its
places resolve in. -/
def RowReads (st : State σ) (e : RowRegion × List (String × String)) : Prop :=
  (∀ p ∈ e.1.positions, st.has p = true) ∧ ∀ rv ∈ e.2, st.has rv.2 = true

/-- The value a write reads. -/
def writtenValue : WriteKind → List String
  | .value x => [x]
  | _ => []

theorem writeKind_mem {st : State σ} {place : SPath} {wk : WriteKind} (hw : WriteReads st place wk) {y : String}
    (hy : y ∈ writtenValue wk) : st.has y = true := by
  cases wk with
  | value x =>
    have : y ∈ [x] := hy
    rw [List.mem_singleton.1 this]
    exact hw.2 x rfl
  | effect => cases hy
  | consumed => cases hy

theorem slots_reads {st : State σ} (w : WF st) {name old root ref : String} {place : SPath} {wk : WriteKind} {ty : σ.Ty}
    {locs : List HeaderLoc} (hold : st.has old = true) (href : st.has (st.canon ref) = true)
    (hw : WriteReads st place wk) :
    ∀ y ∈ (⟨name, .ver (.slots old { st.rangeSource root ref with locs } place wk), ty⟩ : SNode σ).reads, st.has y = true := by
  intro y hy
  have hs := rangeSource_has w root href
  have hy' : y ∈ old :: (st.rangeSource root ref).ref :: (((st.rangeSource root ref).projection.toList ++
      place.subscripts) ++ writtenValue wk) := hy
  rcases List.mem_cons.1 hy' with hy' | hy'
  · rw [hy']
    exact hold
  rcases List.mem_cons.1 hy' with hy' | hy'
  · exact hs y (by rw [hy']; exact List.mem_cons_self)
  rcases List.mem_append.1 hy' with hy' | hy'
  · rcases List.mem_append.1 hy' with hy' | hy'
    · exact hs y (List.mem_cons_of_mem _ hy')
    · exact hw.1 y hy'
  · exact writeKind_mem hw hy'

theorem writeVersion_ok {st : State σ} (w : WF st) {name old root : String} {place : SPath} {wk : WriteKind} {ty : σ.Ty}
    (hold : st.has old = true) (hw : WriteReads st place wk) :
    (∀ y ∈ (⟨name, .ver (st.writeVersion root old place wk), ty⟩ : SNode σ).reads, st.has y = true) ∧
      kindOk st ⟨name, .ver (st.writeVersion root old place wk), ty⟩ = true := by
  unfold State.writeVersion
  cases hp : st.projectionOf root with
  | none =>
    refine ⟨fun y hy => ?_, rfl⟩
    have hy' : y ∈ old :: (place.subscripts ++ writtenValue wk) := hy
    rcases List.mem_cons.1 hy' with hy' | hy'
    · rw [hy']
      exact hold
    rcases List.mem_append.1 hy' with hy' | hy'
    · exact hw.1 y hy'
    · exact writeKind_mem hw hy'
  | some r =>
    have hr := has_of_isVal (projectionOf_isVal w hp)
    refine ⟨slots_reads w hold ?_ hw, rfl⟩
    rw [w.canon hr]
    exact hr

/-- A new version is added and becomes its root's. -/
theorem newVersion_wf {st : State σ} (w : WF st) {root ver : String} {v : Ver} {ty : σ.Ty}
    (hn : VersionName st ver) (hr : ∀ y ∈ (⟨ver, .ver v, ty⟩ : SNode σ).reads, st.has y = true)
    (hk : kindOk st ⟨ver, .ver v, ty⟩ = true) :
    Rooted st ((st.addNode ver (.ver v) ty).setRoot root ver) ∧ WF ((st.addNode ver (.ver v) ty).setRoot root ver) := by
  have h1 := addNode_wf w (name := ver) (k := .ver v) (ty := ty) fun _ =>
    ⟨hn.free, hn.noConst, hr, hk, readNamed_of_not_v hn.notRead⟩
  refine ⟨(addNode_rooted st ver _ ty).trans (setRoot_rooted _ root ver), (setRoot_wf h1.2 root ?_).2⟩
  refine addNode_isVer fun h => ?_
  rw [hn.new] at h
  cases h

theorem write_wf {st : State σ} (w : WF st) {root ver : String} {place : SPath} {wk : WriteKind}
    (hn : VersionName st ver) (hw : WriteReads st place wk)
    (hv : ∀ x, wk = .value x → place = [] → st.isVal x = true ∧
      ∀ ty, (st.rootVer root).bind st.tyOf = some ty → (st.tyOf x).any (σ.sameTy ty) = true) :
    Rooted st (st.write root place wk ver) ∧ WF (st.write root place wk ver) := by
  unfold State.write
  cases hr : st.rootVer root with
  | none => exact ⟨Rooted.refl st, w⟩
  | some old =>
    dsimp only
    cases ht : st.tyOf old with
    | none => exact ⟨Rooted.refl st, w⟩
    | some ty =>
      dsimp only
      have hold : st.has old = true := has_of_tyOf ht
      split
      · next x =>
        obtain ⟨h1, h2⟩ := hv x rfl rfl
        refine newVersion_wf w hn (fun y hy => ?_) ?_
        · have hy' : y ∈ [x] := hy
          rw [List.mem_singleton.1 hy']
          exact has_of_isVal h1
        · show (st.isVal x && (st.tyOf x).any (σ.sameTy ty)) = true
          rw [h1, Bool.true_and]
          exact h2 ty (by rw [hr]; exact ht)
      · obtain ⟨h1, h2⟩ := writeVersion_ok w (name := ver) (root := root) (ty := ty) hold hw
        exact newVersion_wf w hn h1 h2

/-- The version that holds a target's new content. -/
def throughVersion (ref : String) (place : SPath) (wk : WriteKind) (region : State.ThroughSource) (st : State σ)
    (t : RefTarget) (old : String) : Ver :=
  match region.entry with
  | some (row, roots) => Ver.region old ((roots.lookup t.root).getD old) (st.writeSource (region.locs t) t.root ref) row
  | none => if t.capture == .plain then st.writeVersion t.root old (t.path ++ place) wk
    else Ver.slots old (st.writeSource (region.locs t) t.root (t.capture.source ref)) (t.capture.below ++ place) wk

/-- One target's part of a write through a reference: the version that holds
its new content, and the version that chooses between it and the old one. -/
def throughStep (ref : String) (place : SPath) (wk : WriteKind) (ver : String) (region : State.ThroughSource)
    (st : State σ) : RefTarget × Nat → State σ
  | (t, i) =>
    match st.rootVer t.root with
    | some old =>
      match st.tyOf old with
      | some ty =>
        let fresh := State.writtenVersion ver i
        let chosen := ver ++ "?" ++ toString i
        let st := st.addNode fresh (.ver (throughVersion ref place wk region st t old)) ty
        (st.addNode chosen (.ver (.cond t.cond t.choice fresh old)) ty).setRoot t.root chosen
      | none => st
    | none => st

theorem writeThrough_eq (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath) (wk : WriteKind)
    (ver : String) (region : State.ThroughSource) :
    st.writeThrough ref targets place wk ver region =
      targets.zipIdx.foldl (throughStep ref place wk ver region) st := rfl

theorem subscripts_append (p q : SPath) : SPath.subscripts (p ++ q) = p.subscripts ++ q.subscripts :=
  List.filterMap_append ..

/-- What stays true while a write through a reference passes its targets: a
node that was not in the state is a version. -/
structure ThroughInv (st s : State σ) : Prop where
  rooted : Rooted st s
  wf : WF s
  new : ∀ y, s.has y = true → st.has y = true ∨ s.isVer y = true

theorem addNode_version_inv {st s : State σ} (h : ThroughInv st s) {name : String} {v : Ver} {ty : σ.Ty}
    (hn : VersionName st name) (hr : ∀ y ∈ (⟨name, .ver v, ty⟩ : SNode σ).reads, s.has y = true)
    (hk : kindOk s ⟨name, .ver v, ty⟩ = true) :
    ThroughInv st (s.addNode name (.ver v) ty) ∧ (s.addNode name (.ver v) ty).isVer name = true := by
  have hv : s.has name = true → s.isVer name = true := by
    intro hh
    rcases h.new name hh with h' | h'
    · rw [hn.new] at h'
      cases h'
    · exact h'
  have h1 := addNode_wf h.wf (name := name) (k := .ver v) (ty := ty) fun _ =>
    ⟨by rw [h.rooted.aliases]; exact hn.free, hn.noConst, hr, hk, readNamed_of_not_v hn.notRead⟩
  refine ⟨⟨h.rooted.trans (addNode_rooted s name _ ty), h1.2, fun y hy => ?_⟩, addNode_isVer hv⟩
  by_cases hyn : y = name
  · rw [hyn]
    exact Or.inr (addNode_isVer hv)
  · have hy' : s.has y = true := by
      unfold State.has at hy ⊢
      rw [addNode_node?_ne s name _ ty hyn] at hy
      exact hy
    rcases h.new y hy' with h' | h'
    · exact Or.inl h'
    · exact Or.inr (h1.1.kept.isVer h')

theorem throughStep_inv {st s : State σ} (h : ThroughInv st s) {ref : String} {place : SPath} {wk : WriteKind}
    {ver : String} {region : State.ThroughSource} {t : RefTarget} {i : Nat} (ht : TargetOk s t)
    (hf : VersionName st (State.writtenVersion ver i)) (hc : VersionName st (ver ++ "?" ++ toString i))
    (href : st.has (st.canon ref) = true) (hw : WriteReads st place wk)
    (hrow : ∀ e, region.entry = some e → RowReads st e) :
    ThroughInv st (throughStep ref place wk ver region s (t, i)) := by
  have kept := h.rooted.adds.kept
  unfold throughStep
  dsimp only
  cases hr : s.rootVer t.root with
  | none => exact h
  | some old =>
    dsimp only
    cases hty : s.tyOf old with
    | none => exact h
    | some ty =>
      dsimp only
      have hold : s.has old = true := has_of_tyOf hty
      have href' : s.has (s.canon ref) = true := by
        rw [h.rooted.canon]
        exact kept.has href
      have hw' : WriteReads s place wk := hw.mono kept
      have hw2 : WriteReads s (t.path ++ place) wk := by
        refine ⟨fun x hx => ?_, hw'.2⟩
        rw [subscripts_append] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ht.path x hx
        · exact hw'.1 x hx
      obtain ⟨u1, u2⟩ : (∀ y ∈ (⟨State.writtenVersion ver i, .ver (throughVersion ref place wk region s t old),
            ty⟩ : SNode σ).reads, s.has y = true) ∧
          kindOk s ⟨State.writtenVersion ver i, .ver (throughVersion ref place wk region s t old), ty⟩ = true := by
        unfold throughVersion
        cases he : region.entry with
        | some e =>
          obtain ⟨row, roots⟩ := e
          refine ⟨fun y hy => ?_, rfl⟩
          have hs := rangeSource_has h.wf t.root href'
          have hy' : y ∈ old :: (roots.lookup t.root).getD old :: (s.rangeSource t.root ref).ref ::
              ((s.rangeSource t.root ref).projection.toList ++ row.positions) := hy
          rcases List.mem_cons.1 hy' with hy' | hy'
          · rw [hy']
            exact hold
          rcases List.mem_cons.1 hy' with hy' | hy'
          · rw [hy']
            cases hl : roots.lookup t.root with
            | none => exact hold
            | some b => exact kept.has ((hrow _ he).2 (t.root, b) (mem_of_lookup _ hl))
          rcases List.mem_cons.1 hy' with hy' | hy'
          · exact hs y (by rw [hy']; exact List.mem_cons_self)
          rcases List.mem_append.1 hy' with hy' | hy'
          · exact hs y (List.mem_cons_of_mem _ hy')
          · exact kept.has ((hrow _ he).1 y hy')
        | none =>
          dsimp only
          split
          · exact writeVersion_ok h.wf hold hw2
          · refine ⟨slots_reads h.wf hold (ht.source h.wf href') ⟨fun x hx => ?_, hw'.2⟩, rfl⟩
            rw [subscripts_append] at hx
            rcases List.mem_append.1 hx with hx | hx
            · exact ht.below x hx
            · exact hw'.1 x hx
      obtain ⟨h1, v1⟩ := addNode_version_inv h hf u1 u2
      obtain ⟨h2, v2⟩ := addNode_version_inv h1 (name := ver ++ "?" ++ toString i)
        (v := .cond t.cond t.choice (State.writtenVersion ver i) old) (ty := ty) hc (fun y hy => by
          have hy' : y ∈ State.writtenVersion ver i :: old :: choiceReads t.choice := hy
          rcases List.mem_cons.1 hy' with hy' | hy'
          · rw [hy']
            exact has_of_isVer v1
          rcases List.mem_cons.1 hy' with hy' | hy'
          · rw [hy']
            exact (addNode_kept s _ _ ty).has hold
          · exact (addNode_kept s _ _ ty).has (choice_has ht y hy')) rfl
      exact ⟨h2.rooted.trans (setRoot_rooted _ t.root _), (setRoot_wf h2.wf t.root v2).2, h2.new⟩

/-- One target's part of a write keeps every node under its name. -/
theorem throughStep_kept (ref : String) (place : SPath) (wk : WriteKind) (ver : String) (region : State.ThroughSource)
    (s : State σ) (a : RefTarget × Nat) : NodesKept s (throughStep ref place wk ver region s a) := by
  obtain ⟨t, i⟩ := a
  unfold throughStep
  dsimp only
  cases s.rootVer t.root with
  | none => exact fun _ _ h => h
  | some old =>
    dsimp only
    cases s.tyOf old with
    | none => exact fun _ _ h => h
    | some ty => exact fun x n h => addNode_kept _ _ _ ty x n (addNode_kept s _ _ ty x n h)

/-- A write through a reference keeps the state well formed, where each
target's two versions have names new to the state. -/
theorem writeThrough_wf {st : State σ} (w : WF st) {ref : String} {targets : List RefTarget} {place : SPath}
    {wk : WriteKind} {ver : String} {region : State.ThroughSource} (ht : ∀ t ∈ targets, TargetOk st t)
    (hn : ∀ i, i < targets.length → VersionName st (State.writtenVersion ver i) ∧
      VersionName st (ver ++ "?" ++ toString i))
    (href : targets ≠ [] → st.has (st.canon ref) = true) (hw : WriteReads st place wk)
    (hrow : ∀ e, region.entry = some e → RowReads st e) :
    Rooted st (st.writeThrough ref targets place wk ver region) ∧
      WF (st.writeThrough ref targets place wk ver region) := by
  rw [writeThrough_eq]
  have h := foldl_inv (ThroughInv st) targets.zipIdx (g := throughStep ref place wk ver region)
    (fun s a ha h => by
      obtain ⟨t, i⟩ := a
      have hm := mem_of_mem_zipIdx ha
      have hi : i < targets.length := by
        have := (List.mem_zipIdx ha).2.1
        omega
      exact throughStep_inv h ((ht t hm).mono h.rooted.adds.kept) (hn i hi).1 (hn i hi).2 (href (by
        intro he
        rw [he] at hm
        cases hm)) hw hrow) st ⟨Rooted.refl st, w, fun _ h => Or.inl h⟩
  exact ⟨h.rooted, h.wf⟩

end Extend
end StateProof
end Kernel
