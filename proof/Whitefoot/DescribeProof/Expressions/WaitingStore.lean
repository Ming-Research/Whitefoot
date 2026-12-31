module

public import Whitefoot.DescribeProof.Complete
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.SyntaxProof.ReferentOperand
public import Whitefoot.DescribeProof.Expressions.WaitingTransfer
public import Whitefoot.DescribeProof.FormalsApart

/-!
# Reading through an atomic prefix

Follow the witness at the cut backwards. A declaration or an opening
changes only the root it places. If each such name occurs once, its
placement can be read at the cut even when later acts have intervened.
-/

@[expose] public section


namespace Kernel.DescribeProof.WaitingCuts

variable {σ : StateSetting}

def installed : Act σ → Option String
  | .atomic r .. | .declare _ r .. => some r
  | _ => none

/-- Offsets may move a whole binding. They never install a new value. -/
def permitted : Act σ → Prop
  | .write r path w _ => path = [] ∧ w = .consumed ∧ referentBinding r = none
  | .through .. => False
  | _ => True

def Whole (a : ArrivalAt σ) : Prop :=
  ∀ r, referentBinding r = none → ∀ p, a.place r = some p → p.path = []

private theorem next_whole {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ}
    (took : ActTaken σ st v a b act) (whole : Whole a) : Whole b := by
  intro r own p at_
  suffices b.place r = a.place r ∨ p.path = [] from
    this.elim (fun eq => whole r own p (eq.symm.trans at_)) id
  cases act with
  | write =>
    obtain ⟨_, _, _, _, _, _, same, _⟩ := took
    exact .inl (congrFun same.2.1 r)
  | through =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, same, _⟩ := took
    exact .inl (congrFun same.2.1 r)
  | atomic root ver ty site =>
    obtain ⟨q, ⟨placed, _⟩, _, _, _, other, _, _, _, _, _, _, path, _⟩ := took
    by_cases eq : r = root
    · subst r
      cases Option.some.inj (placed.symm.trans at_)
      exact .inr path
    · exact .inl (other r eq)
  | declare x root val ver =>
    obtain ⟨q, placed, _, _, _, other, _, _, _, _, path⟩ := took
    by_cases eq : r = root
    · subst r
      cases Option.some.inj (placed.symm.trans at_)
      exact .inr path.1
    · exact .inl (other r eq)
  | branch => rw [took.2.2]; exact .inl rfl
  | _ => rw [took.1]; exact .inl rfl

private theorem one {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ}
    (took : ActTaken σ st v a b act) (safe : permitted act) (refs : Referents st)
    (places : v.place = a.place) (whole : Whole a) (q : Place)
    (away : ∀ r p, installed act = some r → b.place r = some p → q.root ≠ p.root) :
    (∀ h, b.store.get? q = some h → a.store.get? q = some h) ∧
      ∀ r, installed act ≠ some r → b.place r = a.place r := by
  cases act with
  | through => cases safe
  | write root path w ver =>
    obtain ⟨rfl, rfl, own⟩ := safe
    obtain ⟨p, value, _, under, gone, put, same, _⟩ := took
    have ordinary := refs.ordinary (r := root) fun y eq => by
      rw [eq, referentBinding_referentName] at own
      cases own
    have placed : a.place root = some p := by
      rw [StateProof.ValueActs.placeUnder_eq, places] at under
      have proj : st.projectionOf root = none := by
        unfold State.projectionOf
        rw [ordinary]
        rfl
      cases hp : a.place root with
      | none => rw [hp] at under; cases under
      | some loc =>
        cases hv : st.rootVer root with
        | none => rw [hp, hv] at under; cases under
        | some ver =>
          rw [hp, hv] at under
          dsimp only at under
          rw [proj] at under
          exact under
    have empty := whole root own p placed
    have none_ : value = none := gone
    subst value
    refine ⟨fun h got => ?_, fun r _ => congrFun same.2.1 r⟩
    have apart : p.root ≠ q.root := by
      intro eq
      have lost := StateProof.get?_put_self put
      have base : b.store.get? ⟨q.root, []⟩ = none := by rw [← eq, ← empty]; exact lost
      have impossible : b.store.get? q = none := get?_below base q.path
      rw [impossible] at got
      cases got
    exact (StateProof.get?_put_apart put (FormalsApart.apart_of_root apart)).symm.trans got
  | atomic root ver ty site =>
    obtain ⟨p, ⟨placed, _⟩, _, _, _, other, same, _⟩ := took
    exact ⟨fun _ got => (same q (away root p rfl placed)).symm.trans got,
      fun r ne => other r fun eq => ne (congrArg some eq.symm)⟩
  | declare x root val ver =>
    obtain ⟨p, placed, put, _, _, other, _⟩ := took
    have same := StateProof.get?_put_apart (q := q) put (FormalsApart.apart_of_root (away root p rfl placed).symm)
    exact ⟨fun _ got => same.symm.trans got, fun r ne => other r fun eq => ne (congrArg some eq.symm)⟩
  | branch => rw [took.2.2]; exact ⟨fun _ h => h, fun _ _ => rfl⟩
  | _ => rw [took.1]; exact ⟨fun _ h => h, fun _ _ => rfl⟩

private theorem installed_later {act : Act σ} {acts : List (Act σ)} {r : String}
    (mem : r ∈ acts.filterMap installed) : r ∈ (act :: acts).filterMap installed := by
  obtain ⟨y, hy, eq⟩ := List.mem_filterMap.mp mem
  exact List.mem_filterMap.mpr ⟨y, List.mem_cons_of_mem _ hy, eq⟩

private theorem installed_once {act : Act σ} {acts : List (Act σ)}
    (once : ((act :: acts).filterMap installed).Nodup) : (acts.filterMap installed).Nodup := by
  cases h : installed act with
  | none => simpa [List.filterMap_cons, h] using once
  | some r =>
    simp [h] at once
    exact once.2

/-- What the later acts keep of a read and of the places, one act earlier. -/
private theorem extend {st : State σ} {v : SValuation} {act : Act σ} {acts : List (Act σ)} {a mid b : ArrivalAt σ}
    (took : ActTaken σ st v a mid act) (safe : permitted act) (refs : Referents st)
    (places : v.place = a.place) (once : ((act :: acts).filterMap installed).Nodup) (q : Place)
    (away : ∀ r ∈ (act :: acts).filterMap installed, ∀ p, b.place r = some p → q.root ≠ p.root)
    (later : Whole mid → (∀ h, b.store.get? q = some h → mid.store.get? q = some h) ∧
      ∀ r, r ∉ acts.filterMap installed → b.place r = mid.place r) (whole : Whole a) :
    (∀ h, b.store.get? q = some h → a.store.get? q = some h) ∧
      ∀ r, r ∉ (act :: acts).filterMap installed → b.place r = a.place r := by
  obtain ⟨same, kept⟩ := later (next_whole took whole)
  have head : ∀ r, installed act = some r → r ∈ (act :: acts).filterMap installed :=
    fun r eq => List.mem_filterMap.mpr ⟨act, List.mem_cons_self, eq⟩
  obtain ⟨read, other⟩ := one took safe refs places whole q fun r p eq placed => by
    have fresh : r ∉ acts.filterMap installed := by
      simp only [List.filterMap_cons, eq, List.nodup_cons] at once
      exact once.1
    exact away r (head r eq) p ((kept r fresh).trans placed)
  exact ⟨fun h got => read h (same h got), fun r hr => (kept r (fun h => hr (installed_later h))).trans
    (other r fun eq => hr (head r eq))⟩

theorem prefix_store {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {inputs held : SValuation → Prop} (taken : ActsTaken σ st acts a b inputs held)
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (refs : Referents st) (safe : ∀ act ∈ acts, permitted act) (once : (acts.filterMap installed).Nodup)
    (q : Place) (away : ∀ r ∈ acts.filterMap installed, ∀ p, b.place r = some p → q.root ≠ p.root)
    (witness : ∃ v, held v) :
    (∃ v, inputs v) ∧ (Whole a →
      (∀ h, b.store.get? q = some h → a.store.get? q = some h) ∧
      ∀ r, r ∉ acts.filterMap installed → b.place r = a.place r) := by
  induction taken with
  | nil => exact ⟨witness, fun _ => ⟨fun _ h => h, fun _ _ => rfl⟩⟩
  | cons st act acts a mid b inputs out _ _ ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨⟨_, v, batch, hv, cover, _, took, _⟩, later⟩ := ih
      (StateProof.Identities.perform_ok laws wf formed.1).2 formed.2 (perform_referents laws wf formed.1 refs)
      (fun y hy => safe y (List.mem_cons_of_mem _ hy)) (installed_once once)
      (fun r hr => away r (installed_later hr)) witness
    exact ⟨⟨v, hv⟩, extend took (safe act List.mem_cons_self) refs cover.2.1 once q away later⟩
  | known st act acts a mid b inputs _ _ out _ _ _ ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨⟨_, ⟨v, batch, hv, cover, _, took, _⟩, _⟩, later⟩ := ih
      (StateProof.Identities.perform_ok laws wf formed.1).2 formed.2 (perform_referents laws wf formed.1 refs)
      (fun y hy => safe y (List.mem_cons_of_mem _ hy)) (installed_once once)
      (fun r hr => away r (installed_later hr)) witness
    exact ⟨⟨v, hv⟩, extend took (safe act List.mem_cons_self) refs cover.2.1 once q away later⟩

end Kernel.DescribeProof.WaitingCuts
