import Whitefoot.StateProof.EntriesWord
import Whitefoot.StateCode

/-! The two views of a selected length before a borrow or a read [PRE-1, MSR-1].
The physical capture and the current version must identify the same number.
An ordinary element address would instead let an update reach this word. -/

namespace Kernel.FormsProof

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store}
  {ref ver : String} {t : RefTarget} {path : SPath} {w : EntriesWord}

/-- The row reads the map's number even when the selected sequence is empty. -/
theorem selected_number {T : Type} {tc : TypeCells T} {mapTy el : T} {m : Place}
    {heap : Bool} {tag : Nat} {ps : Parts} {ks : Prelude.KeySet} {keys : List Place}
    {view : σ.Ty} (decl : σ.entriesLength view [.field "len"] = true)
    (valid : ks.valid = true) (elem : tc.elem mapTy = some el) (keyed : tc.keyed mapTy = true)
    (stored : ownedAt s m = some (.agg heap tag ps)) (fit : fitsTy tc mapTy (.agg heap tag ps) = true)
    (idx : String → Option Int) :
    let word : EntriesWord := ⟨m, ks.keys.length, keys⟩
    selectedReadPlace σ s idx view ((Sel.entries m ks).capture keys) [.field "len"] = some word.place ∧
      (ownedAt s word.map).any word.inMap = true ∧ ownedAt s word.place = some word.value := by
  obtain ⟨ofView, inside, value⟩ := StateProof.entries_word (keys := keys) decl valid elem keyed stored fit
  refine ⟨?_, ?_, value⟩
  · simp [selectedReadPlace, ofView, stored, inside, guard]
  · exact (Option.any_eq_true _ _).2 ⟨_, stored, inside⟩

/-- Resolve the current version using the capture's own source. A saved
scalar uses its current binding, an element its recorded parent. -/
structure NumberAt (st : State σ) (v : SValuation) (s : Store) (ref : String)
    (t : RefTarget) (path : SPath) (ver : String) (w : EntriesWord) : Prop where
  canonical : st.canon (st.canon ref) = st.canon ref
  version : st.rootVer t.root = some ver
  present : ∃ u, contentValue (evalAll σ v st) ver = some u
  physical : ∃ h ty, contentIn (evalAll σ v st) (st.canon ref) = some h ∧
    (st.tyOf (st.canon ref)).bind σ.referent = some ty ∧
    selectedReadPlace σ s (contentIndex (evalAll σ v st)) ty h (path.canonical st.canon) = some w.place ∧
    w.keys = h.selectors
  table : (ownedAt s w.map).any w.inMap = true
  immutable : throughPlace σ st v s ref t path = none
  source :
    let memo := evalAll σ v st
    let src := st.rangeSource t.root (t.capture.source (st.canon ref))
    let below := t.capture.below ++ path.canonical st.canon
    src.address σ (contentIndex memo) (v.place t.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (st.tyOf src.ref) (contentValue memo ver) below = none ∧
    src.number σ (v.place t.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (st.tyOf src.ref) (st.tyOf ver) (contentValue memo ver) below t.path = some w

theorem NumberAt.place (n : NumberAt st v s ref t path ver w)
    (chosen : t.selected v (evalAll σ v st) = true) :
    throughReadPlace σ st v s ref t path = some w.place := by
  obtain ⟨h, ty, held, refers, actual, keys⟩ := n.physical
  have number := n.source.2
  simp [throughReadPlace, n.immutable, chosen, held, refers, actual, n.version, number, keys, n.table, guard]

/-- A later read takes the number from the same version and the same
selection as the physical read, including when a header saved the word. -/
theorem NumberAt.content (n : NumberAt st v s ref t path ver w) (other : t.capture ≠ .plain)
    {ty : σ.Ty} {origin : String} {r : RefRead} {c : Cond}
    (read : st.refReadAt ty ref (path.canonical st.canon) origin { t with cond := c } = some r) :
    r.content σ v (evalAll σ v st) st.tyOf = some (.owned w.value) := by
  have no : (t.capture == .plain) = false := by simpa using other
  unfold State.refReadAt at read
  obtain ⟨ver', root, read⟩ := Option.bind_eq_some_iff.1 read
  have same : ver' = ver := Option.some.inj (root.symm.trans n.version)
  subst ver'
  simp only [no, Bool.false_eq_true, ite_false] at read
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 read
  cases Option.some.inj eq
  obtain ⟨u, value⟩ := n.present
  obtain ⟨absent, number⟩ := n.source
  rw [value] at absent number
  have src : st.rangeSource t.root (t.capture.source ref) =
      st.rangeSource t.root (t.capture.source (st.canon ref)) := by
    cases t.capture <;> simp [State.rangeSource, Capture.source, n.canonical]
  rw [← src] at absent number
  simp only [State.rangeSource] at absent number
  simp only [RefRead.content, RangeSource.read, value, Option.bind_some, State.rangeSource,
    absent, number] <;> rfl

end Kernel.FormsProof
