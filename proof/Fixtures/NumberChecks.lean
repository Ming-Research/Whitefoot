import Whitefoot.DescribeProof.Expressions.LaterUses

/-!
# Checks of the number a reference to selected entries leads to

`EntriesFacts`, what the borrow of the length of selected entries takes of the state,
and `NumberFound`, what a read through the reference to that length takes, each as a
Boolean of a state, an arrival and a valuation given outright, with the proof that the
check gives the facts. The target is the one the reference selects, found here, so a
second active target fails the check.
-/

namespace NumberChecks

open Kernel FormsProof

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {ref : String}

/-- The one target the reference selects. -/
def target (st : State σ) (v : SValuation) (ref : String) : Option RefTarget :=
  match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
  | [t] => some t
  | _ => none

theorem target_one {t : RefTarget} (h : target st v ref = some t) :
    (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] := by
  unfold target at h
  split at h
  · next t' one =>
    cases h
    exact one
  · cases h

/-- A binding holds the reference, or it leads to its target in the store. -/
def resolves (st : State σ) (v : SValuation) (s : Store) (ref : String) : Bool :=
  !(st.holdersOf ref).isEmpty ||
    match contentIn (evalAll σ v st) (st.canon ref), (st.tyOf (st.canon ref)).bind σ.referent, target st v ref with
    | some h, some ty, some t => targetAt σ st v s t h ty && decide (InputsKept st t.cond)
    | _, _, _ => false

theorem resolves_sound {s : Store} (h : resolves st v s ref = true) : TemporaryResolves σ st v s ref := by
  intro none_ x t ty held type refers
  unfold resolves at h
  have both : (st.tyOf (st.canon ref)).bind σ.referent = some ty := by
    rw [type]
    exact refers
  rw [none_, held, both] at h
  cases sel : target st v ref with
  | none =>
    rw [sel] at h
    cases h
  | some u =>
    rw [sel] at h
    have h : (targetAt σ st v s u x ty && decide (InputsKept st u.cond)) = true := h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨⟨u, target_one sel, h.1⟩, fun t' one => ?_⟩
    rw [target_one sel] at one
    cases one
    exact h.2

/-- `EntriesFacts` of the selection `es` of the map `m`. -/
def facts (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ref : String) (m : Place) (es ks : List Place) : Bool :=
  referenceValid st a v ref && resolves st v a.store ref &&
    (ownedAt a.store m).any (EntriesWord.inMap ⟨m, es.length, ks⟩) &&
    (target st v ref).any fun t => t.capture.isRun && (st.rootVer t.root).all fun ver =>
      let memo := evalAll σ v st
      let src := st.rangeSource t.root (st.canon ref)
      (src.number σ (v.place t.root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref)
        (st.tyOf src.ref) (st.tyOf ver) (contentValue memo ver) [.field "len"] t.path).isSome

theorem facts_sound {m : Place} {es ks : List Place} (h : facts st a v ref m es ks = true) :
    EntriesFacts st a v ref m es ks := by
  unfold facts at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨valid, resolved⟩, table⟩, source⟩ := h
  obtain ⟨t, sel, h⟩ := (Option.any_eq_true _ _).1 source
  rw [Bool.and_eq_true] at h
  refine ⟨valid, resolves_sound resolved, table, t, target_one sel, h.1, fun ver at_ => ?_⟩
  have all := h.2
  rw [at_] at all
  exact all

/-- `NumberAt` of the part `path` below the target `t`. -/
def at_ (st : State σ) (v : SValuation) (s : Store) (ref : String) (t : RefTarget) (path : SPath) (ver : String)
    (w : EntriesWord) : Bool :=
  let memo := evalAll σ v st
  let src := st.rangeSource t.root (t.capture.source (st.canon ref))
  let below := t.capture.below ++ path.canonical st.canon
  (t.capture.isRun || !t.writable) && decide (st.canon (st.canon ref) = st.canon ref) &&
    (contentValue memo ver).isSome &&
    (match contentIn memo (st.canon ref), (st.tyOf (st.canon ref)).bind σ.referent with
      | some h, some ty =>
        decide (selectedReadPlace σ s (contentIndex memo) ty h (path.canonical st.canon) = some w.place) &&
          decide (w.keys = h.selectors)
      | _, _ => false) &&
    (ownedAt s w.map).any w.inMap && (throughPlace σ st v s ref t path).isNone &&
    (src.address σ (contentIndex memo) (v.place t.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (st.tyOf src.ref) (contentValue memo ver) below).all (fun r =>
        decide (r.1 = w.place) && decide ((contentValue memo ver).bind (·.at? r.2) = some w.value)) &&
    decide (src.number σ (v.place t.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (st.tyOf src.ref) (st.tyOf ver) (contentValue memo ver) below t.path = some w)

theorem at_sound {s : Store} {t : RefTarget} {path : SPath} {ver : String} {w : EntriesWord}
    (version : st.rootVer t.root = some ver) (h : at_ st v s ref t path ver w = true) :
    NumberAt st v s ref t path ver w := by
  unfold at_ at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨marked, canonical⟩, present⟩, physical⟩, table⟩, immutable⟩, leads⟩, number⟩ := h
  refine ⟨by simpa using marked, of_decide_eq_true canonical, version, Option.isSome_iff_exists.1 present, ?_, table,
    Option.isNone_iff_eq_none.1 immutable, fun r address => ?_, of_decide_eq_true number⟩
  rotate_left
  · simp only [address, Option.all_some, Bool.and_eq_true] at leads
    exact ⟨of_decide_eq_true leads.1, of_decide_eq_true leads.2⟩
  split at physical
  · next h' ty held type =>
    rw [Bool.and_eq_true] at physical
    exact ⟨h', ty, held, type, of_decide_eq_true physical.1, of_decide_eq_true physical.2⟩
  · cases physical

/-- `NumberFound` of the part `path` below the reference, and that a read through
the reference finds its target. -/
def found (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ref : String) (path : SPath) (w : EntriesWord) : Bool :=
  referenceValid st a v ref && resolves st v a.store ref && (target st v ref).any fun t =>
    decide (t.capture ≠ .plain) && decide (InputsKept st t.cond) && !t.writable &&
      (t.capture.isRun || t.capture.isSaved || decide (t.projection = st.projectionOf t.root)) &&
      (st.rootVer t.root).any fun ver => at_ st v a.store ref t path ver w

theorem found_sound {path : SPath} {w : EntriesWord} (h : found st a v ref path w = true) :
    TargetKept σ st v ref ∧ ∃ t ver, t.writable = false ∧ NumberFound st a v ref path t ver w := by
  unfold found at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨valid, resolved⟩, source⟩ := h
  obtain ⟨t, sel, h⟩ := (Option.any_eq_true _ _).1 source
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨other, kept⟩, number⟩, recorded⟩, version⟩ := h
  obtain ⟨ver, version, place⟩ := (Option.any_eq_true _ _).1 version
  refine ⟨fun t' one => ?_, t, ver, by simpa using number, target_one sel, valid, resolves_sound resolved, of_decide_eq_true other,
    fun run saved => ?_, at_sound version place⟩
  · rw [target_one sel] at one
    cases one
    exact of_decide_eq_true kept
  · rw [run, saved] at recorded
    exact of_decide_eq_true recorded

end NumberChecks
