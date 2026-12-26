import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.DescribeProof.Forms.Holes
import Whitefoot.StateProof.Extend.Acts

/-!
# What an operand's acts leave of the references an arrival holds (part L8, #2122)

An operand reads, forms or constructs values, and it takes whole owners
(`Eating`). So a reference the arrival after its acts holds and counts as valid
was there and valid before them, and no place they emptied is at or above what
it selects (`acts_comes`). The row's side is `valid_over`: such a reference is
valid in the trace after the operand's records where it was before them.
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof DescribeProof.Formed

variable {σ : StateSetting}

/-! ## What ends a reference ends it at any place above -/

theorem ended_below {held : Held} {p x : Place} (cover : p.covers x = true)
    (spared : held.endedBy (.consume p) = false) : held.endedBy (.consume x) = false := by
  unfold Held.endedBy at spared ⊢
  rw [Bool.or_eq_false_iff] at spared ⊢
  refine ⟨List.any_eq_false.2 fun t mem hit => ?_, List.any_eq_false.2 fun t mem hit => ?_⟩
  · have hit : x.covers t = true := hit
    exact List.any_eq_false.1 spared.1 t mem (show p.covers t = true from ov_covers_trans cover hit)
  · have hit : x.covers t = true := hit
    have spared : held.support.places.any (rangePathEnds (.consume p)) = false := spared.2
    exact List.any_eq_false.1 spared t mem (show p.covers t = true from ov_covers_trans cover hit)

theorem ended_written {held : Held} {p : Place} (spared : held.endedBy (.consume p) = false) :
    held.endedBy (.write p) = false := by
  unfold Held.endedBy at spared ⊢
  rw [Bool.or_eq_false_iff] at spared ⊢
  refine ⟨List.any_eq_false.2 fun t mem hit => ?_, spared.2⟩
  have hit : (p.root == t.root && decide (p.path.length < t.path.length) && p.path.isPrefixOf t.path) = true := hit
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  refine List.any_eq_false.1 spared.1 t mem (show p.covers t = true from ?_)
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq]
  exact ⟨hit.1.1.symm, hit.2⟩

/-! ## The acts -/

/-- Each reference the arrival `b` holds in the state `T` the arrival `a` holds
in the state `st`. Where `b` counts it as valid `a` does, and it is ended by the
consumption of no place that has a value at `a` and none at `b`. -/
def Comes (st : State σ) (a : ArrivalAt σ) (T : State σ) (b : ArrivalAt σ) : Prop :=
  ∀ r ∈ T.roots, ∀ q, b.place r.1 = some q → ∀ held, b.store.get? q = some held → held.targets.isNone = false →
    (∃ r' ∈ st.roots, r'.1 = r.1) ∧ a.place r.1 = some q ∧ a.store.get? q = some held ∧
      (σ.refValid b.history q.root = true → σ.refValid a.history q.root = true ∧
        ∀ x, (a.store.get? x).isSome = true → b.store.get? x = none → held.endedBy (.consume x) = false)

theorem comes_same {st T : State σ} {a : ArrivalAt σ} (roots : T.roots = st.roots) : Comes st a T a :=
  fun r mem _ at_ _ got _ => ⟨⟨r, roots ▸ mem, rfl⟩, at_, got, fun valid => ⟨valid, fun x had gone => by
    rw [gone] at had
    cases had⟩⟩

theorem Comes.trans {st T U : State σ} {a b c : ArrivalAt σ} (one : Comes st a T b) (two : Comes T b U c) :
    Comes st a U c := by
  intro r mem q at_ held got refers
  obtain ⟨⟨r1, mem1, eq1⟩, at1, got1, valid1⟩ := two r mem q at_ held got refers
  obtain ⟨⟨r2, mem2, eq2⟩, at2, got2, valid2⟩ := one r1 mem1 q (by rw [eq1]; exact at1) held got1 refers
  refine ⟨⟨r2, mem2, eq2.trans eq1⟩, by rw [← eq1]; exact at2, got2, fun valid => ?_⟩
  obtain ⟨valid1, spared1⟩ := valid1 valid
  obtain ⟨valid2, spared2⟩ := valid2 valid1
  refine ⟨valid2, fun x had gone => ?_⟩
  cases mid : b.store.get? x with
  | none => exact spared2 x had mid
  | some _ => exact spared1 x (by rw [mid]; rfl) gone

theorem write_roots {st : State σ} {root : String} {path : SPath} {wk : WriteKind} {ver : String}
    {r : String × String} (mem : r ∈ (st.write root path wk ver).roots) : ∃ r' ∈ st.roots, r'.1 = r.1 := by
  unfold State.write at mem
  split at mem
  · rename_i old here
    split at mem
    · rcases Iterations.setRoot_mem mem with rfl | ⟨mem, _⟩
      · exact ⟨(root, old), DescribeProof.Formed.mem_of_lookup _ _ _ here, rfl⟩
      · rw [addNode_roots] at mem
        exact ⟨r, mem, rfl⟩
    · exact ⟨r, mem, rfl⟩
  · exact ⟨r, mem, rfl⟩

theorem constRead_roots {st : State σ} {name c : String} {r : String × String}
    (mem : r ∈ (st.constRead name c).roots) : (∃ r' ∈ st.roots, r'.1 = r.1) ∨ r.1 = State.constRootName c := by
  have eq : (st.constRead name c).roots = (st.constRoot c).roots := by
    unfold State.constRead
    dsimp only
    split
    · rw [addFact_roots, addFact_roots]
      exact (Bounds.grown_readInto _ _ _ _).roots
    · exact (Bounds.grown_readInto _ _ _ _).roots
  rw [eq] at mem
  unfold State.constRoot at mem
  dsimp only at mem
  split at mem
  · rcases Iterations.setRoot_mem mem with rfl | ⟨mem, _⟩
    · exact .inr rfl
    · rw [addNode_roots] at mem
      exact .inl ⟨r, mem, rfl⟩
  · exact .inl ⟨r, mem, rfl⟩

theorem setRoot_keeps {st : State σ} {root ver : String} {r : String × String} (mem : r ∈ st.roots) :
    ∃ r' ∈ (st.setRoot root ver).roots, r'.1 = r.1 := by
  by_cases same : r.1 = root
  · exact ⟨(root, ver), List.mem_cons_self, same.symm⟩
  · exact ⟨r, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem, bne_iff_ne.2 same⟩), rfl⟩

theorem write_keeps {st : State σ} {root : String} {path : SPath} {wk : WriteKind} {ver : String}
    {r : String × String} (mem : r ∈ st.roots) : ∃ r' ∈ (st.write root path wk ver).roots, r'.1 = r.1 := by
  unfold State.write
  split
  · split
    · exact setRoot_keeps (by rw [addNode_roots]; exact mem)
    · exact ⟨r, mem, rfl⟩
  · exact ⟨r, mem, rfl⟩

theorem constRead_keeps {st : State σ} {name c : String} {r : String × String} (mem : r ∈ st.roots) :
    ∃ r' ∈ (st.constRead name c).roots, r'.1 = r.1 := by
  have eq : (st.constRead name c).roots = (st.constRoot c).roots := by
    unfold State.constRead
    dsimp only
    split
    · rw [addFact_roots, addFact_roots]
      exact (Bounds.grown_readInto _ _ _ _).roots
    · exact (Bounds.grown_readInto _ _ _ _).roots
  rw [eq]
  unfold State.constRoot
  dsimp only
  split
  · exact setRoot_keeps (by rw [addNode_roots]; exact mem)
  · exact ⟨r, mem, rfl⟩

theorem write_formal? {st : State σ} {root r ver : String} {path : SPath} {wk : WriteKind} :
    (st.write root path wk ver).formal? r = st.formal? r := by
  unfold State.write
  split
  · split
    · unfold State.formal? State.setRoot
      dsimp only
      rw [Extend.addNode_known, Extend.addNode_names]
    · rfl
  · rfl

theorem constRead_formal? {st : State σ} {name c r : String} : (st.constRead name c).formal? r = st.formal? r := by
  have same : (st.constRead name c).known = (st.constRoot c).known ∧
      (st.constRead name c).names = (st.constRoot c).names := by
    unfold State.constRead
    dsimp only
    split
    · rw [addFact_known, addFact_known, addFact_names, addFact_names]
      exact ⟨(Bounds.grown_readInto _ _ _ _).known, (Bounds.grown_readInto _ _ _ _).names⟩
    · exact ⟨(Bounds.grown_readInto _ _ _ _).known, (Bounds.grown_readInto _ _ _ _).names⟩
  have root : (st.constRoot c).known = st.known ∧ (st.constRoot c).names = st.names := by
    unfold State.constRoot
    dsimp only
    split
    · exact ⟨Extend.addNode_known _ _ _ _, Extend.addNode_names _ _ _ _⟩
    · exact ⟨rfl, rfl⟩
  unfold State.formal?
  rw [same.1, same.2, root.1, root.2]

theorem none_of_more {α : Type} {a b d : Bool} {x : Option α} (h : (if a || b then none else x) = none) :
    (if a || (d || b) then none else x) = none := by
  cases a <;> cases b <;> cases d <;> first | rfl | exact h

theorem declare_formal? {st : State σ} {y root v ver r : String} (plain : st.formal? r = none) :
    (st.declare y root v ver).formal? r = none := by
  unfold State.declare
  dsimp only
  split
  · rename_i ty _
    have known : (st.addNode ver (.ver (.value (st.canon v))) ty).known = st.known := Extend.addNode_known _ _ _ _
    show (if (st.addNode ver (.ver (.value (st.canon v))) ty).known.isEmpty ||
        (((y, root) :: st.names).any fun x => x.2 == r) then none
      else (st.addNode ver (.ver (.value (st.canon v))) ty).known.lookup r) = none
    rw [known, List.any_cons]
    exact none_of_more plain
  · exact plain

/-- An act of the first row of a statement that moves a part: one of an
operand's, or the binding that holds the operand. -/
def holding : Act σ → Bool
  | .declare .. => true
  | act => eats act

/-- Such acts make no root a formal. -/
theorem acts_formal? (laws : StateLaws σ) {acts : List (Act σ)} {st : State σ} (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (each : ∀ act ∈ acts, holding act = true) {r : String}
    (plain : st.formal? r = none) : (st.applyAll acts).formal? r = none := by
  induction acts generalizing st with
  | nil => exact plain
  | cons act acts ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have eaten := each act List.mem_cons_self
    have one : (st.perform act).formal? r = none := by
      have quiet : Extend.valuesOnly act = true → (st.perform act).formal? r = none := fun quiet =>
        ((Extend.perform_quietWF laws (Extend.wellFormed_iff.1 wf) act formed.1 quiet).1.formal? r).trans plain
      cases act with
      | write => exact write_formal?.trans plain
      | constant => exact constRead_formal?.trans plain
      | declare => exact declare_formal? plain
      | through | branch | arm | atomic | binder | leave => exact absurd eaten (by simp [holding, eats])
      | _ => exact quiet rfl
    exact ih ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2 formed.2
      (fun x mem => each x (List.mem_cons_of_mem _ mem)) one

/-- An operand's acts keep each root of the state. -/
theorem acts_roots (laws : StateLaws σ) {acts : List (Act σ)} {st : State σ} (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (eating : Eating acts) {r : String × String} (mem : r ∈ st.roots) :
    ∃ r' ∈ (st.applyAll acts).roots, r'.1 = r.1 := by
  induction acts generalizing st r with
  | nil => exact ⟨r, mem, rfl⟩
  | cons act acts ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have eaten := eating act List.mem_cons_self
    have one : ∃ r' ∈ (st.perform act).roots, r'.1 = r.1 := by
      have quiet : Extend.valuesOnly act = true → ∃ r' ∈ (st.perform act).roots, r'.1 = r.1 := fun quiet =>
        ⟨r, by rw [(Extend.perform_quietWF laws (Extend.wellFormed_iff.1 wf) act formed.1 quiet).1.roots]; exact mem, rfl⟩
      cases act with
      | write => exact write_keeps mem
      | constant => exact constRead_keeps mem
      | declare | through | branch | arm | atomic | binder | leave => exact absurd eaten (by simp [eats])
      | _ => exact quiet rfl
    obtain ⟨r1, mem1, eq1⟩ := one
    obtain ⟨r2, mem2, eq2⟩ := ih ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2 formed.2
      (fun x mem => eating x (List.mem_cons_of_mem _ mem)) mem1
    exact ⟨r2, mem2, eq2.trans eq1⟩

theorem unplaced_eating {acts : List (Act σ)} (h : Eating acts) (r : String) : ∀ act ∈ acts, placed act ≠ some r := by
  intro act mem
  have eaten := h act mem
  revert eaten
  cases act <;> simp [eats, placed]

theorem declare_root_or {st : State σ} {y root x ver : String} {r : String × String}
    (mem : r ∈ (st.declare y root x ver).roots) : r.1 = root ∨ r ∈ st.roots := by
  unfold State.declare at mem
  dsimp only at mem
  split at mem
  · rcases Iterations.setRoot_mem mem with rfl | ⟨mem, _⟩
    · exact .inl rfl
    · rw [addNode_roots] at mem
      exact .inr mem
  · exact .inr mem

theorem declare_keeps {st : State σ} {y root x ver : String} {r : String × String} (mem : r ∈ st.roots) :
    ∃ r' ∈ (st.declare y root x ver).roots, r'.1 = r.1 := by
  unfold State.declare
  dsimp only
  split
  · exact setRoot_keeps (by rw [addNode_roots]; exact mem)
  · exact ⟨r, mem, rfl⟩

theorem consumed_comes {st : State σ} {root : String} {place : SPath} {ver : String} {a b : ArrivalAt σ}
    {v : SValuation} (taken : ActTaken σ st v a b (.write root place .consumed ver)) :
    Comes st a (st.perform (.write root place .consumed ver)) b := by
  obtain ⟨p, h, _, _, gives, put, ⟨_, placed, _⟩, _, _, _, after⟩ := taken
  have gives : h = none := gives
  subst gives
  intro r mem q at_ held got refers
  obtain ⟨⟨n, old⟩, mem', eq⟩ := write_roots mem
  have eq : n = r.1 := eq
  subst eq
  have at_ : a.place r.1 = some q := by rw [← placed]; exact at_
  have whole := root_of_reference got refers
  have away : p.root ≠ q.root := by
    intro same
    obtain ⟨pr, path⟩ := p
    have same : pr = q.root := same
    subst same
    cases path with
    | nil =>
      have gone : b.store.root? q.root = none := by simpa [Store.get?] using StateProof.get?_put_self put
      rw [whole] at gone
      cases gone
    | cons i rest =>
      obtain ⟨_, _, v', _, _, _, eq⟩ := StateProof.put_part put
      rw [eq, Store.root?_setRoot_self] at whole
      cases whole
      cases refers
  have off : p.overlaps q = false := overlaps_root (q := p) (r := q.root) (path := q.path) away
  have got : a.store.get? q = some held := (StateProof.get?_put_apart put off).symm.trans got
  simp only [historyAfter, validAfter, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at after
  rcases after.1 _ mem' q at_ with same | here
  · exact (away (by rw [same])).elim
  rcases here held got with none_ | here
  · rw [none_] at refers
    cases refers
  refine ⟨⟨_, mem', rfl⟩, at_, got, fun valid => ?_⟩
  rw [here, Bool.and_eq_true, Bool.not_eq_true'] at valid
  have spared : held.endedBy (.consume p) = false := valid.2
  refine ⟨valid.1, fun x had gone => ?_⟩
  cases over : p.overlaps x with
  | false =>
    rw [← StateProof.get?_put_apart put over, gone] at had
    cases had
  | true =>
    rcases overlap_cases over with ⟨rest, eq⟩ | ⟨i, rest, eq⟩
    · exact ended_below (covers_iff.2 ⟨by rw [eq], by rw [eq]; exact List.prefix_append _ _⟩) spared
    · rw [eq] at put
      obtain ⟨_, _, _, here, _⟩ := get?_put_above put
      rw [gone] at here
      cases here

theorem act_comes (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) (eaten : eats act = true) {a b : ArrivalAt σ} {v : SValuation}
    (taken : ActTaken σ st v a b act) : Comes st a (st.perform act) b := by
  have quiet : Extend.valuesOnly act = true → b = a → Comes st a (st.perform act) b := by
    rintro quiet rfl
    exact comes_same (Extend.perform_quietWF laws (Extend.wellFormed_iff.1 wf) act formed quiet).1.roots
  cases act with
  | write root place w ver =>
    cases w with
    | consumed => exact consumed_comes taken
    | _ => exact absurd eaten (by simp [eats])
  | constant name k =>
    obtain ⟨rfl, _, p, w, _, _, placed, holds, _⟩ := taken
    intro r mem q at_ held got refers
    rcases constRead_roots mem with old | new
    · exact ⟨old, at_, got, fun valid => ⟨valid, fun x had gone => by
        rw [gone] at had
        cases had⟩⟩
    · rw [new, placed] at at_
      cases at_
      rw [holds] at got
      cases got
      cases refers
  | declare | through | branch | arm | atomic | binder | leave => exact absurd eaten (by simp [eats])
  | _ => exact quiet rfl taken.1

theorem acts_comes (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (some_ : ∃ v, prior v ∧ CoversUnder σ st a v) (eating : Eating acts) :
    Comes st a (st.applyAll acts) b := by
  induction taken with
  | nil => exact comes_same rfl
  | cons st act acts a a' a'' prior out here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨v, holds, covers⟩ := some_
    obtain ⟨batch, fresh, one⟩ := here v holds covers
    obtain ⟨w, covered, output⟩ := act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
    exact (act_comes laws wf formed.1 (eating act List.mem_cons_self) one).trans
      (ih ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2 formed.2
        ⟨w, ⟨v, batch, holds, covers, fresh, one, output⟩, covered⟩ fun x mem => eating x (List.mem_cons_of_mem _ mem))

/-! ## The records -/

section Records

variable {P : Type} {m : Machine P} {s : StrandId}

/-- A read leaves each reference's validity. -/
theorem valid_after_read {t : History} {c : Access} (read : c.kind = .read) (o : StrandId) {r : Root}
    (valid : Kernel.refValid t r = true) : Kernel.refValid (t.push ⟨s, .access c, o, false⟩) r = true := by
  have quiet : OtherSteps.Unbinding (⟨s, .access c, o, false⟩ : Event) := fun _ _ _ no => nomatch no
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  refine Creation.valid_push last valid _ (OtherSteps.last_unbinding quiet) (fun ev h => ?_)
    (Creation.completes_none fun o ends => nomatch ends)
  simp [invEvOf, read] at h

/-- A reference that no consumption among the records ends is valid after them
where it was before. -/
theorem valid_over (recording : m.record = true) {held : Held} {r : Root} {i : Nat} :
    ∀ (events acc : List RowEvent), Kernel.refValid (tracedBy m s acc) r = true →
      lastBind (tracedBy m s acc) r = some (i, held.targets.getD [], held.support) →
      (∀ e ∈ events, ∃ c v, e = .access c v ∧
        (c.kind = .read ∨ c.kind = .consume ∧ held.endedBy (.consume c.place) = false)) →
      Kernel.refValid (tracedBy m s (acc ++ events)) r = true ∧
        lastBind (tracedBy m s (acc ++ events)) r = some (i, held.targets.getD [], held.support)
  | [], acc, valid, last, _ => by
    rw [List.append_nil]
    exact ⟨valid, last⟩
  | e :: events, acc, valid, last, each => by
    obtain ⟨c, v, rfl, kind⟩ := each e List.mem_cons_self
    have quiet : OtherSteps.Unbinding (⟨s, .access c, m.originOf s, false⟩ : Event) := fun _ _ _ no => nomatch no
    have pushed : tracedBy m s (acc ++ [.access c v]) =
        (tracedBy m s acc).push ⟨s, .access c, m.originOf s, false⟩ := rowTrace_push recording s acc _
    have more := valid_over recording events (acc ++ [.access c v]) (held := held) (r := r) (i := i) (by
      rw [pushed]
      rcases kind with read | ⟨consume, spared⟩
      · exact valid_after_read read _ valid
      · cases mark : c.updateTarget with
        | false =>
          rw [valid_after_change (fun _ => ⟨i, last⟩) (ev := .consume c.place) (by simp [invEvOf, consume, mark]) quiet
            rfl, valid, spared]
          rfl
        | true =>
          rw [valid_after_change (fun _ => ⟨i, last⟩) (ev := .write c.place) (by simp [invEvOf, consume, mark]) quiet
            rfl, valid, ended_written spared]
          rfl) (by rw [pushed, OtherSteps.last_unbinding quiet]; exact last)
      fun x mem => each x (List.mem_cons_of_mem _ mem)
    rw [List.append_assoc] at more
    exact more

end Records

end FormsProof

end Kernel
