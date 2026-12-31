module

public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.DescribeProof.WaysKept.Heads

/-!
# What the evaluation of a call's arguments keeps for a reference (#2136)

The acts before a call read values and move values out (`ArgumentActs`). A move out
is a consumption, which ends every reference to the place it empties or below it
[REF-2]. So a reference that is valid after such acts was held and valid before
them, and each value at a place it refers to or above has the head it had
(`operands_kept`): the variant, and the number of parts.
-/

@[expose] public section


namespace Kernel.WaysKept

open StateProof StateProof.Extend DescribeProof.Formed DescribeProof.RootTypes
open RowKept (SameHead Edit)

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ}

theorem operand_gives (is : argumentAct act = true) {r : String} {ty : σ.Ty} : ¬ DescribeProof.RootTypes.Gives st act r ty := by
  cases act <;> first | exact fun h => h | exact absurd is (by simp [argumentAct])

/-- A place that holds a reference is a whole root. -/
theorem refers_whole {s : Store} {q : Place} {held : Held} {ts : List Place} (at_ : s.get? q = some held)
    (refers : held.targets = some ts) : q.path = [] := by
  obtain ⟨r, path⟩ := q
  cases path with
  | nil => rfl
  | cons i rest =>
    cases found : s.root? r with
    | none => simp [Store.get?, found] at at_
    | some x =>
      cases x with
      | owned w =>
        simp only [Store.get?, found, Option.map_eq_some_iff] at at_
        obtain ⟨_, _, rfl⟩ := at_
        cases refers
      | _ => simp [Store.get?, found] at at_

/-- What a move out of the place `p` keeps for the root at `q`, of the state,
that holds a valid reference after it. -/
theorem consumed_keeps {p q : Place} {root ver : String} {held : Held} {ts : List Place}
    (mem : (root, ver) ∈ st.roots) (place : a.place root = some q) (put : a.store.put p none = some b.store)
    (history : historyAfter st a b p none (.consume p) = true) (holds : b.store.get? q = some held)
    (refers : held.targets = some ts) (valid : σ.refValid b.history q.root = true) :
    a.store.get? q = some held ∧ σ.refValid a.history q.root = true ∧
      ∀ z ∈ ts ++ held.support.places, ∀ d : Place, d.covers z = true → SameHead (a.store.get? d) (b.store.get? d) := by
  have whole := refers_whole holds refers
  have ne : q ≠ p := by
    rintro rfl
    rw [get?_put_self put] at holds
    cases holds
  have off : p.covers q ≠ true := by
    intro c
    obtain ⟨root, pre⟩ := ov_covers_iff.mp c
    rw [whole] at pre
    have none_ := List.prefix_nil.1 pre
    refine ne ?_
    cases p
    cases q
    dsimp only at root whole none_
    rw [root, whole, none_]
  have edit : Edit a.store b.store p := .inr ⟨none, put⟩
  have before : a.store.get? q = some held := by
    rcases edit.at_place off with same | ⟨_, w, _, _, _, now, _⟩
    · exact same.trans holds
    · rw [now] at holds
      cases holds
      cases refers
  unfold historyAfter validAfter at history
  have after := (Bool.and_eq_true_iff.1 history).1
  have one := List.all_eq_true.1 after (root, ver) mem
  simp only [place, Option.all_some, before, refers, Option.isNone_some, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    ne, false_or] at one
  rw [valid] at one
  obtain ⟨was, open_⟩ := Bool.and_eq_true_iff.1 one.symm
  refine ⟨before, was, fun z hz d above => edit.head fun c => ?_⟩
  have ends : held.endedBy (.consume p) = true := by
    unfold Held.endedBy
    rw [refers, Option.getD_some]
    rcases List.mem_append.mp hz with target | support
    · exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨z, target, ov_covers_trans c above⟩))
    · apply Bool.or_eq_true_iff.2
      exact .inr (List.any_eq_true.2 ⟨z, support, ov_covers_trans c above⟩)
  rw [ends] at open_
  exact absurd open_ (by decide)

/-- What one act of an operand's evaluation keeps so. -/
theorem operand_keeps (is : argumentAct act = true) (taken : ActTaken σ st v a b act) {q : Place} {root ver : String}
    {held : Held} {ts : List Place} (mem : (root, ver) ∈ st.roots) (place : a.place root = some q)
    (holds : b.store.get? q = some held) (refers : held.targets = some ts)
    (valid : σ.refValid b.history q.root = true) :
    a.store.get? q = some held ∧ σ.refValid a.history q.root = true ∧
      ∀ z ∈ ts ++ held.support.places, ∀ d : Place, d.covers z = true → SameHead (a.store.get? d) (b.store.get? d) := by
  have same : b = a → a.store.get? q = some held ∧ σ.refValid a.history q.root = true ∧
      ∀ z ∈ ts ++ held.support.places, ∀ d : Place, d.covers z = true → SameHead (a.store.get? d) (b.store.get? d) := by
    rintro rfl
    exact ⟨holds, valid, fun _ _ _ _ => .same _⟩
  cases act with
  | write r at_ w name =>
    cases w with
    | consumed =>
      obtain ⟨p, h, _, _, gives, put, _, _, _, _, history, _⟩ := taken
      have gives : h = none := gives
      subst gives
      exact consumed_keeps mem place put history holds refers valid
    | _ => exact absurd is (by simp [argumentAct])
  | through r at_ w name =>
    cases w with
    | consumed =>
      obtain ⟨t, p, h, _, _, _, _, _, gives, put, _, _, _, _, history, _⟩ := taken
      have gives : h = none := gives
      subst gives
      exact consumed_keeps mem place put history holds refers valid
    | _ => exact absurd is (by simp [argumentAct])
  | branch c truth site => exact same taken.2.2
  | declare => exact absurd is (by simp [argumentAct])
  | atomic => exact absurd is (by simp [argumentAct])
  | leave => exact absurd is (by simp [argumentAct])
  | _ => exact same taken.1

/-- What the evaluation of a call's arguments keeps for the references the roots
hold after it. -/
theorem operands_kept (laws : StateLaws σ) {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (w : WF st) (formed : st.actsFormed acts = true)
    (reads : ArgumentActs acts) (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) :
    (∀ r, b.place r = a.place r) ∧ ∀ root ver, (st.applyAll acts).rootVer root = some ver →
      (∃ old, st.rootVer root = some old) ∧ ∀ q held ts, a.place root = some q → b.store.get? q = some held →
        held.targets = some ts → σ.refValid b.history q.root = true →
        a.store.get? q = some held ∧ σ.refValid a.history q.root = true ∧
          ∀ z ∈ ts ++ held.support.places, ∀ d : Place, d.covers z = true → SameHead (a.store.get? d) (b.store.get? d) := by
  induction acts generalizing st a prior with
  | nil => cases taken; exact ⟨fun _ => rfl, fun root ver at_ => ⟨⟨ver, at_⟩, fun _ _ _ _ holds _ valid =>
      ⟨holds, valid, fun _ _ _ _ => .same _⟩⟩⟩
  | cons act acts ih =>
    obtain ⟨a', _, origin, rest⟩ := FormsProof.taken_cons taken
    have formed' : (act.formedIn st && (st.perform act).actsFormed acts) = true := formed
    obtain ⟨first, later⟩ := Bool.and_eq_true_iff.1 formed'
    have is := reads act List.mem_cons_self
    obtain ⟨⟨u, from_, _⟩, _⟩ := FormsProof.acts_back rest some_
    obtain ⟨u0, batch, _, _, _, one, _⟩ := origin u from_
    obtain ⟨places, kept⟩ := ih rest (perform_wf laws w first) later (fun x mem => reads x (List.mem_cons_of_mem _ mem)) some_
    have place : ∀ r, a'.place r = a.place r := fun r => (FormsProof.act_keeps one).2.2 r
      (FormsProof.unplaced reads.operands.rootless r act List.mem_cons_self)
    refine ⟨fun r => (places r).trans (place r), fun root ver at_ => ?_⟩
    obtain ⟨⟨mid, atMid⟩, back⟩ := kept root ver at_
    have wf' := perform_wf laws w first
    obtain ⟨ty, typed⟩ := Writes.version_typed wf' atMid
    obtain ⟨old, atOld, _⟩ := rootTyOf_ver
      ((rootTyOf_perform laws w first (rootTyOf_some atMid typed)).resolve_right (operand_gives is))
    refine ⟨⟨old, atOld⟩, fun q held ts at0 holds refers valid => ?_⟩
    obtain ⟨holds', valid', heads'⟩ := back q held ts ((place root).trans at0) holds refers valid
    obtain ⟨holds0, valid0, heads0⟩ := operand_keeps is one (mem_of_lookup _ atOld) at0 holds' refers valid'
    exact ⟨holds0, valid0, fun z hz d above => (heads0 z hz d above).trans (heads' z hz d above)⟩

/-- Recover the actual binding in the machine that evaluated the arguments. -/
theorem binding_before (laws : StateLaws σ) {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (wf : WF st) (formed : st.actsFormed acts = true)
    (reads : ArgumentActs acts) (inputs : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v)
    {root ver : String} {held : Held} {ts : List Place} {p : Place} (mem : (root, ver) ∈ (st.applyAll acts).roots)
    (place : b.place root = some p) (holds : b.store.get? p = some held) (refers : held.targets = some ts)
    (valid : σ.refValid b.history p.root = true) :
    a.store.get? p = some held ∧ σ.refValid a.history p.root = true ∧
      ∀ z ∈ ts ++ held.support.places, ∀ d : Place, d.covers z = true → SameHead (a.store.get? d) (b.store.get? d) := by
  obtain ⟨ver', found⟩ : ∃ ver', (st.applyAll acts).rootVer root = some ver' := by
    cases found : (st.applyAll acts).rootVer root with
    | some ver' => exact ⟨ver', rfl⟩
    | none =>
      have none_ : (st.applyAll acts).roots.lookup root = none := found
      have other := List.lookup_eq_none_iff.1 none_ _ mem
      simp at other
  obtain ⟨places, kept⟩ := operands_kept laws taken wf formed reads inputs
  obtain ⟨_, back⟩ := kept root ver' found
  exact back _ held _ ((places root).symm.trans place) holds refers valid

end Kernel.WaysKept
