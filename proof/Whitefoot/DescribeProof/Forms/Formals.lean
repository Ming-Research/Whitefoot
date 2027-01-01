module

public import Whitefoot.DescribeProof.Forms.Narrowing
public import Whitefoot.DescribeProof.RootTypes.Code
public import Whitefoot.SyntaxProof.ReferentOperand

/-!
# The reference parameters of a state (part L8, #2025)

A state knows some paths of a reference parameter's referent from the entry on
(`State.known`), and only the entry records them. So each root `State.formal?`
finds is the referent of the parameter it was captured at (`states_referents`), and
a root of another name is none (`FormalsNamed.own`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.Formed DescribeProof.RootTypes StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting}

/-- What a state knows, it knows of the referents of parameters. -/
def FormalsNamed (st : State σ) : Prop := ∀ e ∈ st.known, e.1 = referentName e.2.parameter

/-- A reference parameter's root is the referent of the parameter. -/
theorem FormalsNamed.named {st : State σ} (h : FormalsNamed st) {r : String} {d : FormalReads}
    (formal : st.formal? r = some d) : r = referentName d.parameter := by
  rw [formal?_eq] at formal
  split at formal
  · cases formal
  · exact h (r, d) (StateProof.mem_of_lookup _ formal)

theorem FormalsNamed.plain {st : State σ} (h : FormalsNamed st) {r : String} (never : ∀ y, r ≠ referentName y) :
    st.formal? r = none := by
  cases formal : st.formal? r with
  | none => rfl
  | some d => exact absurd (h.named formal) (never _)

/-- A root of no referent's name is no reference parameter's. -/
theorem FormalsNamed.own {st : State σ} (h : FormalsNamed st) {r : String} (plain : referentBinding r = none) :
    st.formal? r = none := by
  cases formal : st.formal? r with
  | none => rfl
  | some d =>
    rw [h.named formal, referentBinding_referentName] at plain
    cases plain

theorem FormalsNamed.fewer {st T : State σ} (h : FormalsNamed st) (less : ∀ e ∈ T.known, e ∈ st.known) :
    FormalsNamed T := fun e mem => h e (less e mem)

theorem FormalsNamed.same {st T : State σ} (h : FormalsNamed st) (eq : T.known = st.known) : FormalsNamed T :=
  h.fewer fun e mem => by rw [← eq]; exact mem

theorem write_known (st : State σ) (root : String) (place : SPath) (wk : WriteKind) (ver : String) :
    (st.write root place wk ver).known = st.known := by
  unfold State.write
  cases st.rootVer root with
  | none => rfl
  | some old =>
    dsimp only
    cases st.tyOf old with
    | none => rfl
    | some ty => exact addNode_known _ _ _ _

theorem writeThrough_known (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath) (wk : WriteKind)
    (ver : String) (region : State.ThroughSource) :
    (st.writeThrough ref targets place wk ver region).known = st.known := by
  rw [writeThrough_eq]
  generalize targets.zipIdx = l
  induction l generalizing st with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨t, i⟩ := x
    unfold throughStep
    dsimp only
    cases st.rootVer t.root with
    | none => rfl
    | some old =>
      dsimp only
      cases st.tyOf old with
      | none => rfl
      | some ty => exact (addNode_known _ _ _ _).trans (addNode_known _ _ _ _)

theorem constant_known (st : State σ) (name k : String) : (st.constRead name k).known = st.known := by
  have grown : JoinStages.Grows (st.constRoot k) (st.constRead name k) := by
    unfold State.constRead
    dsimp only
    have h0 := JoinStages.readInto_grows (st.constRoot k) name (State.constRootName k) []
    split
    · exact h0.trans ((JoinStages.addFact_grows _ _ _ _ _ _).trans (JoinStages.addFact_grows _ _ _ _ _ _))
    · exact h0
  rw [grown.known]
  unfold State.constRoot
  dsimp only
  split
  · exact addNode_known _ _ _ _
  · rfl

theorem mem_same {α : Type} {x : α} {a b : List α} (eq : a = b) (mem : x ∈ a) : x ∈ b := eq ▸ mem

/-- No act adds to what a state knows. -/
theorem perform_known (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (formed : act.formedIn st = true) :
    ∀ e ∈ (st.perform act).known, e ∈ st.known := by
  intro e mem
  by_cases only : act.quiet = true
  · rw [(perform_quiet laws w act formed only).1.known] at mem
    exact mem
  cases act with
  | constant name k => exact mem_same (constant_known st name k) mem
  | write root place wk ver =>
    exact mem_same (write_known st root (place.canonical st.canon) (st.canonWrite wk) ver) mem
  | through ref place wk ver =>
    exact mem_same (writeThrough_known st ref (st.targetsOf st.nodes.length ref) (place.canonical st.canon)
      (st.canonWrite wk) ver { locs := st.locationsOf }) mem
  | declare x root v ver =>
    have same : (st.declare x root v ver).known = st.known := by
      unfold State.declare
      dsimp only
      split
      · exact addNode_known _ _ _ _
      · rfl
    exact mem_same same mem
  | atomic root ver ty site =>
    have grown : JoinStages.Grows
        { (st.addNode ver (.ver .base) ty).setRoot root ver with
          known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
        (st.atomicEntry root ver ty site) := by
      unfold State.atomicEntry
      dsimp only
      refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
      obtain ⟨c, i⟩ := a
      dsimp only
      split
      · exact JoinStages.addRead_grows _ _ _ _ _ _
      · exact JoinStages.Grows.refl _
    have mem : e ∈ (st.atomicEntry root ver ty site).known := mem
    rw [grown.known] at mem
    have same : ((st.addNode ver (.ver .base) ty).setRoot root ver).known = st.known := addNode_known _ _ _ _
    exact mem_same same (List.mem_filter.1 mem).1
  | leave root => exact (List.mem_filter.1 (show e ∈ st.known.filter (·.1 != root) from mem)).1
  | _ => exact absurd rfl only

theorem FormalsNamed.acts (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, WF st →
    st.actsFormed acts = true → FormalsNamed st → FormalsNamed (st.applyAll acts)
  | [], _, _, _, h => h
  | act :: acts, st, w, formed, h => by
    have formed : (act.formedIn st && (st.perform act).actsFormed acts) = true := formed
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 formed
    exact FormalsNamed.acts laws (acts := acts) (DescribeProof.RootTypes.perform_wf laws w one) rest
      (h.fewer (perform_known laws w one))

/-- Each state of a formed code knows paths of referents alone. -/
theorem states_referents (laws : StateLaws σ) {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (formed : CodeFormed σ c derives) (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) :
    ∀ p st, stateAt c derives p = some st → FormalsNamed st := by
  have there : ∀ {p st}, stateAt c derives p = some st → WF st := fun h => wellFormed_iff.1 (wf _ _ h)
  refine states_induction formed (fun _ st => FormalsNamed st)
    (fun _ st h => FormalsNamed.same h (readMeasures_kept st).known) ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ sig _ good e mem
    rw [(entry_quiet laws good).known, (entryRoots_shape good).known] at mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
    rfl
  · intro _ _ _ _ _ _ at_ h good
    exact FormalsNamed.acts laws (there at_) good h
  · intro _ _ j _ _ fs sts _ _ h good _
    exact FormalsNamed.same h
      ((JoinStages.join_whole_grows j fs sts).known.trans (join_known (JoinStages.joinFormed_parts good)))
  · intro _ _ _ _ _ _ _ _ at_ known good made
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    have headed := header_made laws derives w.wellFormed made
    exact (FormalsNamed.acts laws (there at_) good known).same
      ((readMeasures_kept _).known.symm.trans headed.known)
  · intro _ _ _ _ info _ _ _ at_ known good called rest
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    have quiet := callContinuation_quiet laws w called
    refine FormalsNamed.acts laws quiet.2 rest ?_
    exact (FormalsNamed.acts laws (there at_) good known).same (quiet.1.known.trans
      (CallReads.callValued_versions w.wellFormed info (callFormed_of called).formed.nodes).known)
  · intro _ _ _ _ inv site _ _ at_ known good
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    exact (FormalsNamed.acts laws (there at_) good known).same
      (DescribeProof.RootTypes.invariant_quiet laws derives w inv site).1.known

end FormsProof

end Kernel
