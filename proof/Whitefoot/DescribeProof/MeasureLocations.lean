import Whitefoot.DescribeProof.MeasureTargets
import Whitefoot.DescribeProof.OwnWriteTyped
import Whitefoot.StateProof.CallReads

/-!
# The locations of the reference a write goes through

A write through a reference that is no plain place compares the captured
places with the locations of the reference (`heldWithin`). The comparison
says nothing where there is no location. A target taken of no other
reference has a location of its own. A part of a run, and a place below an
element or a saved reference, has those of its parent on the same path and
root, so for these the parent has to name what it holds.
-/

namespace Kernel.StateProof

open Writes CallReads DescribeProof.OwnWriteTyped

variable {σ : StateSetting}

/-- A write through a reference with no known place is not formed. -/
theorem through_known {st : State σ} {ref ver : String} {path : SPath} {wk : WriteKind}
    (formed : (Act.through ref path wk ver).formedIn st = true) : st.placesKnown ref = true := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  exact formed.2

private abbrev Memo := List (String × List HeaderLoc)

/-- What one target adds in the fold of `State.locationsIn`. -/
private def step (S : State σ) (keep : RefTarget → Bool) (n : Nat) :
    List HeaderLoc × Memo → RefTarget → List HeaderLoc × Memo :=
  fun (ls, seen) t =>
    let below := fun (l : HeaderLoc) =>
      if l.cover then { l with mode := t.capture.mode? }
      else { l with steps := l.steps ++ t.capture.steps.map .run, mode := t.capture.mode? }
    match t.capture, t.capture.parent? with
    | .saved l, _ => (ls ++ [l], seen)
    | .element parent path, _ =>
      let (ps, seen) := S.locationsIn keep (fun _ l => some l) n parent seen
      (ls ++ (ps.filter (·.root == t.root)).map fun l =>
        if l.cover then { l with suffix := l.suffix ++ path.shape, mode := none }
        else { l with steps := l.steps ++ path.shape, mode := none }, seen)
    | _, some parent =>
      let (ps, seen) := S.locationsIn keep (fun _ l => some l) n parent seen
      (ls ++ (ps.filter (·.root == t.root)).map below, seen)
    | _, none => (ls ++ [below { root := t.root, steps := t.path.shape }], seen)

private theorem step_keeps (S : State σ) (keep : RefTarget → Bool) (n : Nat) (acc : List HeaderLoc × Memo)
    (u : RefTarget) (l : HeaderLoc) (h : l ∈ acc.1) : l ∈ (step S keep n acc u).1 := by
  obtain ⟨ls, seen⟩ := acc
  obtain ⟨c, r, ver, path, cap, proj, choice⟩ := u
  change l ∈ ls at h
  cases cap with
  | interval mode lo hi parent =>
    cases parent with
    | none => exact List.mem_append_left _ h
    | some y => exact List.mem_append_left _ h
  | _ => exact List.mem_append_left _ h

private theorem step_adds (S : State σ) (keep : RefTarget → Bool) (n : Nat) (acc : List HeaderLoc × Memo)
    (t : RefTarget) (own : t.capture.parent? = none) (saved : ∀ l, t.capture = .saved l → l.root = t.root) :
    ∃ l ∈ (step S keep n acc t).1, l.root = t.root := by
  obtain ⟨ls, seen⟩ := acc
  obtain ⟨c, r, ver, path, cap, proj, choice⟩ := t
  cases cap with
  | interval mode lo hi parent =>
    cases parent with
    | none => exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
    | some y => exact nomatch (show some y = none from own)
  | element y way => exact nomatch (show some y = none from own)
  | saved l => exact ⟨l, List.mem_append_right _ List.mem_cons_self, saved l rfl⟩
  | _ => exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩

private theorem fold_keeps {f : List HeaderLoc × Memo → RefTarget → List HeaderLoc × Memo}
    (keep : ∀ acc u, ∀ l ∈ acc.1, l ∈ (f acc u).1) :
    ∀ (ts : List RefTarget) (acc : List HeaderLoc × Memo), ∀ l ∈ acc.1, l ∈ (ts.foldl f acc).1
  | [], _, _, h => h
  | u :: ts, acc, l, h => fold_keeps keep ts (f acc u) l (keep acc u l h)

private theorem fold_adds {f : List HeaderLoc × Memo → RefTarget → List HeaderLoc × Memo} {t : RefTarget}
    {P : HeaderLoc → Prop} (keep : ∀ acc u, ∀ l ∈ acc.1, l ∈ (f acc u).1)
    (add : ∀ acc, ∃ l ∈ (f acc t).1, P l) :
    ∀ (ts : List RefTarget) (acc : List HeaderLoc × Memo), t ∈ ts → ∃ l ∈ (ts.foldl f acc).1, P l
  | [], _, h => nomatch h
  | u :: ts, acc, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with eq | h
    · rw [← eq]
      obtain ⟨l, hl, p⟩ := add acc
      exact ⟨l, fold_keeps keep ts _ l hl, p⟩
    · exact fold_adds keep add ts _ h

/-- A target taken of no other reference has a location at its root. A
target a header saved has the location it was saved with. -/
theorem own_location {st : State σ} {x : String} {t : RefTarget} (mem : t ∈ st.targetsOf st.nodes.length x)
    (own : t.capture.parent? = none) (saved : ∀ l, t.capture = .saved l → l.root = t.root) :
    ∃ l ∈ st.locationsOf t x, l.root = t.root := by
  have passes : t ∈ (st.targetsOf st.nodes.length x).filter (State.onTargetPath t) :=
    List.mem_filter.2 ⟨mem, by simp [State.onTargetPath, List.all_eq_true]⟩
  obtain ⟨l, hl, root⟩ := fold_adds (step_keeps st (State.onTargetPath t) st.nodes.length)
    (fun acc => step_adds st (State.onTargetPath t) st.nodes.length acc t own saved) _ ([], []) passes
  have eq : st.locationsOf t x = (((st.targetsOf st.nodes.length x).filter (State.onTargetPath t)).foldl
      (step st (State.onTargetPath t) st.nodes.length) ([], [])).1.eraseDups := by
    unfold State.locationsOf
    rw [State.locationsIn]
    rfl
  exact ⟨l, by rw [eq]; exact List.mem_eraseDups.2 hl, root⟩

/-- An address below a capture is below a place it holds. -/
private theorem address_held {src : RangeSource} {idx : String → Option Int} {base : Option Place}
    {parent cap : Option Held} {refTy : Option σ.Ty} {w : Option Owned} {path : SPath} {p : Place} {q : Path}
    (at_ : src.address σ idx base parent cap refTy w path = some (p, q)) :
    ∃ h, cap = some h ∧ ∃ z, z ∈ heldPlaces h := by
  cases cap with
  | none =>
    have at_ : src.elementAddress σ idx base parent none refTy w path = some (p, q) := at_
    unfold RangeSource.elementAddress at at_
    split at at_
    · obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
      obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
      obtain ⟨_, eq, _⟩ := Option.bind_eq_some_iff.1 at_
      cases eq
    · cases at_
  | some h =>
    refine ⟨h, rfl, ?_⟩
    cases h with
    | ref z ks => exact ⟨z, List.mem_singleton.2 rfl⟩
    | owned x =>
      have at_ : src.elementAddress σ idx base parent (some (.owned x)) refTy w path = some (p, q) := at_
      unfold RangeSource.elementAddress at at_
      split at at_
      · obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
        obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
        obtain ⟨_, eq, at_⟩ := Option.bind_eq_some_iff.1 at_
        cases eq
        cases at_
      · cases at_
    | range b es ks =>
      have at_ : src.elementAddress σ idx base parent (some (.range b es ks)) refTy w path = some (p, q) := at_
      unfold RangeSource.elementAddress at at_
      split at at_
      · obtain ⟨z, _, at_⟩ := Option.bind_eq_some_iff.1 at_
        obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
        obtain ⟨_, eq, at_⟩ := Option.bind_eq_some_iff.1 at_
        cases eq
        split at at_
        · next p1 hd =>
          have hd : (es[z.toNat]?).map Sum.inl = some (.inl p1 : Place ⊕ Nat) := hd
          obtain ⟨e, slot, _⟩ := Option.map_eq_some_iff.1 hd
          exact ⟨e, List.mem_of_getElem? slot⟩
        · cases at_
      · cases at_

/-- For a target taken of another reference, or saved by a header, each
place its source holds has a location of the source at the target's root,
among those on the target's own path. This is what a source whose places
are named by its locations gives. -/
def SourceLocated (st : State σ) (v : SValuation) (ref : String) (t : RefTarget) : Prop :=
  (t.capture.parent?.isSome = true ∨ t.capture.isSaved = true) →
    ∀ g, contentIn (evalAll σ v st) (st.canon (t.capture.source (st.canon ref))) = some g →
      ∀ p ∈ heldPlaces g, ∃ l ∈ st.locationsOf t (st.canon (t.capture.source (st.canon ref))), l.root = t.root

private theorem source_self {st : State σ} (wf : st.WellFormed = true) {ref : String} {rty : σ.Ty} {t : RefTarget}
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (own : t.capture.parent? = none) :
    st.canon (t.capture.source (st.canon ref)) = st.canon ref := by
  have source : t.capture.source (st.canon ref) = st.canon ref := by
    cases h : t.capture with
    | element y way =>
      rw [h] at own
      exact nomatch (show some y = none from own)
    | _ => rfl
  obtain ⟨_, known, _⟩ := Option.bind_eq_some_iff.1 refers
  rw [source]
  exact (Extend.wellFormed_iff.mp wf).canon (has_of_tyOf known)

private theorem own_source {st : State σ} (wf : st.WellFormed = true) {ref : String} {rty : σ.Ty} {t : RefTarget}
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty)
    (mem : t ∈ st.targetsOf st.nodes.length ref) (own : t.capture.parent? = none)
    (saved : ∀ l, t.capture = .saved l → l.root = t.root) :
    ∃ l ∈ st.locationsOf t (st.canon (t.capture.source (st.canon ref))), l.root = t.root := by
  obtain ⟨_, known, _⟩ := Option.bind_eq_some_iff.1 refers
  rw [source_self wf refers own]
  refine own_location ?_ own saved
  rw [targetsOf_canon ((Extend.wellFormed_iff.mp wf).canon (has_of_tyOf known))]
  exact mem

/-- A saved target whose location is at its own root needs nothing else. -/
theorem saved_located {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {ref : String} {rty : σ.Ty}
    {t : RefTarget} {l : HeaderLoc} (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty)
    (mem : t ∈ st.targetsOf st.nodes.length ref) (saved : t.capture = .saved l) (root : l.root = t.root) :
    SourceLocated st v ref t := by
  intro _ _ _ _ _
  refine own_source wf refers mem (by rw [saved]; rfl) fun k eq => ?_
  obtain rfl : l = k := Capture.saved.inj (saved.symm.trans eq)
  exact root

/-- The selected target of a write has a location. The write reaches a
place the source holds, so a source whose places are located has one, and
a target of no other reference has its own. -/
theorem through_located {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {s : Store} {ref : String}
    {t : RefTarget} {path : SPath} {p : Place} (goes : throughPlace σ st v s ref t path = some p)
    (mem : t ∈ st.targetsOf st.nodes.length ref) (source : SourceLocated st v ref t) : Located st ref t := by
  intro other
  have found : ∃ l ∈ st.locationsOf t (st.canon (t.capture.source (st.canon ref))), l.root = t.root := by
    by_cases needs : t.capture.parent?.isSome = true ∨ t.capture.isSaved = true
    · rcases throughPlace_at goes with ⟨one, _⟩ | ⟨_, _, _, addr⟩
      · exact absurd (beq_iff_eq.1 one) other
      · obtain ⟨h, cap, z, hz⟩ := address_held (rangeAddress_spec addr).1
        exact source needs h cap z hz
    · obtain ⟨_, _, _, refers, _⟩ := through_parts goes
      have own : t.capture.parent? = none := by
        cases h : t.capture.parent? with
        | none => rfl
        | some y => exact (needs (.inl (by rw [h]; rfl))).elim
      exact own_source wf refers mem own fun l h => (needs (.inr (by rw [h]; rfl))).elim
  obtain ⟨l, hl, root⟩ := found
  intro empty
  have mem : l ∈ (st.writeSource (st.locationsOf t) t.root (t.capture.source (st.canon ref))).locs :=
    List.mem_filter.2 ⟨hl, beq_iff_eq.2 root⟩
  rw [empty] at mem
  cases mem

end Kernel.StateProof
