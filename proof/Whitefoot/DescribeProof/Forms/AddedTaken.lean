module

public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.StateProof.Identities
public import Whitefoot.StateProof.TabledNames

/-!
# A run from two states that differ in the facts of operations' rows [STATE-1, OP-17]

What a run does at an act (`ActTaken`) is read from a state's nodes, roots and
names. Facts are asked only where an arm, a counted binder's edge or an atomic
statement states them, and those have names no row gives (`Tabled`). So an act
taken in the one of two such states is taken in the other (`Differ.taken`), and
each valuation the act leaves of the one covers the other after it
(`Beside.step`): the new facts of each speak of values, whose contents the
outputs of the act agree on (`facts_of_output`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## What a run reads of a state -/

namespace FactsDiffer

variable {s t : State σ}

theorem symm (h : FactsDiffer s t) : FactsDiffer t s := by
  refine ⟨?_, fun y word => (h.2 y word).symm⟩
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  exact ⟨s.facts, rfl⟩

theorem evalAll_eq (h : FactsDiffer s t) (v : SValuation) : evalAll σ v t = evalAll σ v s :=
  evalAll_of_nodes v h.nodes

theorem frameOf_eq (h : FactsDiffer s t) : frameOf σ t = frameOf σ s := by
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  rfl

theorem heldAt_eq (h : FactsDiffer s t) : HeldAt σ t = HeldAt σ s := by
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  rfl

theorem storeTyped_eq (h : FactsDiffer s t) : StoreTyped σ t = StoreTyped σ s := by
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  rfl

theorem throughPlace_eq (h : FactsDiffer s t) : throughPlace σ t = throughPlace σ s := by
  have within : heldWithin σ t = heldWithin σ s := by
    have spots := h.locationsOf
    obtain ⟨⟨_, rfl⟩, _⟩ := h
    funext v target ref
    unfold heldWithin
    rw [spots]
    rfl
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  funext v store ref target path
  unfold throughPlace
  rw [within]
  rfl

theorem throughReadPlace_eq (h : FactsDiffer s t) : throughReadPlace σ t = throughReadPlace σ s := by
  have direct := h.throughPlace_eq
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  funext v store ref target path
  unfold throughReadPlace
  rw [direct]
  rfl

theorem resolves_eq (h : FactsDiffer s t) : TemporaryResolves σ t = TemporaryResolves σ s := by
  have targets := h.targetsOf
  have places := h.placesKnown
  have spots : rootSpots σ t = rootSpots σ s := by
    obtain ⟨⟨_, rfl⟩, _⟩ := h
    funext v a root
    unfold rootSpots
    rw [targets, places]
    rfl
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  funext v a ref
  unfold TemporaryResolves
  rw [targets, spots]
  rfl

theorem newNodes_eq (h : FactsDiffer s t) {act : Act σ} (next : FactsDiffer (s.perform act) (t.perform act))
    (v : SValuation) : NewNodesTaken σ t v act = NewNodesTaken σ s v act := by
  unfold NewNodesTaken
  rw [next.nodes, next.evalAll_eq v, h.has]

theorem output_eq (h : FactsDiffer s t) {act : Act σ} (next : FactsDiffer (s.perform act) (t.perform act))
    (v w : SValuation) : ActOutput t act v w = ActOutput s act v w := by
  unfold ActOutput KeepsInputs
  rw [h.nodes, h.evalAll_eq v, h.evalAll_eq w, next.isVal, next.evalAll_eq v, next.evalAll_eq w]

/-- The facts of the second are all that is left to ask of an arrival the first
covers. -/
theorem covers (h : FactsDiffer s t) {a : ArrivalAt σ} {v : SValuation} (covered : CoversUnder σ s a v)
    (facts : FactsHold σ t v a.entry a.store a.history) : CoversUnder σ t a v := by
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  exact ⟨covered.1, covered.2.1, covered.2.2.1, covered.2.2.2.1, facts⟩

end FactsDiffer

/-! ## An act -/

namespace Differ

variable {s t : State σ}

theorem symm {N : String → Prop} (h : Differ N s t) : Differ N t s :=
  ⟨h.facts.symm, fun f off => (h.same f off).symm⟩

/-- **An act taken in the one is taken in the other.** -/
theorem taken (h : Differ Tabled s t) {act : Act σ} (site : PlainSite act) {v : SValuation} {a b : ArrivalAt σ}
    (taken : ActTaken σ s v a b act) : ActTaken σ t v a b act := by
  have f := h.facts
  have next := (h.perform act).facts
  have new := f.newNodes_eq next v
  have targets := f.targetsOf
  have direct := f.throughPlace_eq
  have read := f.throughReadPlace_eq
  have version := f.versionRead
  cases act with
  | write root place w ver =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [after]
    rfl
  | through ref place w ver =>
    have resolves := f.resolves_eq
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [targets, direct, resolves, after]
    rfl
  | declare y root x ver =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [after]
    rfl
  | branch c truth id =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    rfl
  | arm x arms k id =>
    refine ⟨taken.1, fun g mem fresh => ?_⟩
    obtain ⟨inside, free⟩ := h.news site rfl mem fresh
    rw [f.frameOf_eq, f.evalAll_eq v]
    exact taken.2 g inside free
  | binder x upper inside id =>
    refine ⟨taken.1, by rw [f.heldAt_eq]; exact taken.2.1, fun g mem fresh => ?_⟩
    obtain ⟨inside, free⟩ := h.news site rfl mem fresh
    rw [next.frameOf_eq, next.evalAll_eq v]
    exact taken.2.2 g inside free
  | atomic root ver ty id =>
    obtain ⟨p, placed, content, entry, took, place, others, constants, nodes, typed, facts, kept, whole, same⟩ := taken
    have placed : AtomicPlacement t a b root p := by
      obtain ⟨⟨_, rfl⟩, _⟩ := f
      exact placed
    have kept : historyKept t a b = true := by
      obtain ⟨⟨_, rfl⟩, _⟩ := f
      exact kept
    have same : SameStateType t a p ty := by
      obtain ⟨⟨_, rfl⟩, _⟩ := f
      exact same
    refine ⟨p, placed, by rw [next.evalAll_eq v]; exact content, entry, took, place, others, constants,
      new.mpr nodes, by rw [next.storeTyped_eq]; exact typed, fun g mem fresh => ?_, kept, whole, same⟩
    obtain ⟨inside, free⟩ := h.news site rfl mem fresh
    rw [next.frameOf_eq, next.evalAll_eq v]
    exact facts g inside free
  | constant name k =>
    refine Eq.mpr ?_ taken
    unfold ActTaken
    dsimp only
    rw [new]
  | read name root path =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [new, version, after]
    rfl
  | readThrough name ref path =>
    have after : ∃ F, t.readThrough name ref path = { s.readThrough name ref path with facts := F } := next.1
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨_, after⟩ := after
    unfold ActTaken
    dsimp only
    rw [new, targets, read, after]
    rfl
  | measureAt name root path m =>
    have known := f.measureKnown
    have called := f.measuredName name
    have base := (h.readMeasured (s.measuredName name) root path m).facts.canon
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [new, version, known, called, base, after]
    rfl
  | lengthOf name ref =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [new, after]
    rfl
  | form name root path ty extent =>
    have called := f.formationTarget name
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [new, version, called, after]
    rfl
  | refPart name ref path ty =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [new, targets, read, direct, after]
    rfl
  | slice name len ref mode lo hi ty e =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    unfold ActTaken
    dsimp only
    rw [new, targets]
    rfl
  | entries name len map set ty e =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    unfold ActTaken
    dsimp only
    rw [new]
    rfl
  | formRange name len root path ty sel e =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    unfold ActTaken
    dsimp only
    rw [new]
    rfl
  | measureThrough name ref path m =>
    have called := f.measuredName name
    have base := (h.readMeasuredThrough (s.measuredName name) ref path m).facts.canon
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    obtain ⟨⟨_, after⟩, _⟩ := next
    unfold ActTaken
    dsimp only
    rw [new, called, base, after]
    rfl
  | leave root =>
    refine Eq.mpr ?_ taken
    obtain ⟨⟨_, rfl⟩, _⟩ := f
    unfold ActTaken
    dsimp only
    rw [new]
    rfl
  | _ => exact ⟨taken.1, new.mpr taken.2⟩

end Differ

/-! ## What an act's outputs agree on -/

private theorem values_agree {α β : Type} {f g : α → Option β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, same => by
    rw [List.filterMap_cons, List.filterMap_cons, same x List.mem_cons_self,
      values_agree l fun y mem => same y (List.mem_cons_of_mem _ mem)]

/-- The frame of a state's values reads the contents of its values alone. -/
theorem frame_of_values {st : State σ} (wf : st.WellFormed = true) {v w : SValuation}
    (same : ∀ x, st.isVal x = true → contentIn (evalAll σ v st) x = contentIn (evalAll σ w st) x)
    (entry now : Store) (history : σ.History) :
    frameOf σ st (evalAll σ v st) entry now history = frameOf σ st (evalAll σ w st) entry now history := by
  have roots : st.nodes.filterMap (frameEntry σ (evalAll σ v st)) =
      st.nodes.filterMap (frameEntry σ (evalAll σ w st)) := by
    refine values_agree _ fun n mem => ?_
    unfold frameEntry
    split
    · next kind =>
      have value : st.isVal n.name = true := isVal_of_node (wf_parts wf).1 mem kind
      unfold frameHeld
      rw [same n.name value]
    · rfl
  unfold frameOf
  rw [roots]

/-- **The facts of a state after an act hold under each output of the act**, not
only under the one that shows the arrival covered. -/
theorem facts_of_output (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) {a b : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (taken : ActTaken σ st v a b act) {w : SValuation} (out : ActOutput st act v w) (took : w.took = b.took) :
    FactsHold σ (st.perform act) w b.entry b.store b.history := by
  obtain ⟨u, covered, output⟩ := FormsProof.act_covered laws wf formed covers taken
  have same : ∀ x, (st.perform act).isVal x = true →
      contentIn (evalAll σ u (st.perform act)) x = contentIn (evalAll σ w (st.perform act)) x := fun x value =>
    (output.2 x value).symm.trans (out.2 x value)
  have frame := frame_of_values (Identities.perform_ok laws wf formed).2 same b.entry b.store b.history
  intro fact mem holds
  have holds : u.holds fact.cond = true := by
    unfold SValuation.holds at holds ⊢
    rw [covered.1, ← took]
    exact holds
  obtain ⟨body, types⟩ := covered.2.2.2.2 fact mem holds
  rw [frame] at body
  exact ⟨body, fun typed x named value => by rw [← same x value]; exact types typed x named value⟩

/-! ## Two states side by side -/

/-- Two states that differ in the facts of operations' rows alone, and what is
admitted of each where it covers the arrival: the one with the one constraint
covers it exactly where the other does with the other. -/
structure Beside (P Q : SValuation → Prop) (s t : State σ) (a : ArrivalAt σ) : Prop where
  differ : Differ Tabled s t
  right : ∀ v, P v → CoversUnder σ s a v → Q v ∧ CoversUnder σ t a v
  left : ∀ v, Q v → CoversUnder σ t a v → P v ∧ CoversUnder σ s a v

namespace Beside

variable {P Q : SValuation → Prop} {s t : State σ} {a b : ArrivalAt σ}

theorem refl (P : SValuation → Prop) (s : State σ) (a : ArrivalAt σ) : Beside P P s s a :=
  ⟨⟨.refl s, fun _ _ => Iff.rfl⟩, fun _ h c => ⟨h, c⟩, fun _ h c => ⟨h, c⟩⟩

theorem symm (h : Beside P Q s t a) : Beside Q P t s a := ⟨h.differ.symm, h.left, h.right⟩

private theorem along (laws : StateLaws σ) (h : Beside P Q s t a) (wf : t.WellFormed = true) {act : Act σ}
    (site : PlainSite act) (formed : act.formedIn s = true) {w : SValuation} (from_ : FromAct s act a b P w)
    (covers : CoversUnder σ (s.perform act) b w) :
    FromAct t act a b Q w ∧ CoversUnder σ (t.perform act) b w := by
  obtain ⟨v, batch, holds, covered, fresh, one, out⟩ := from_
  obtain ⟨holds', covered'⟩ := h.right v holds covered
  have next := (h.differ.perform act).facts
  have fresh' : ∀ n ∈ t.nodes, batch.lookup n.name = none := by
    rw [h.differ.facts.nodes]
    exact fresh
  have one' := h.differ.taken site one
  have out' := (h.differ.facts.output_eq next _ w).mpr out
  have formed' : act.formedIn t = true := (h.differ.facts.formedIn act).trans formed
  exact ⟨⟨v, batch, holds', covered', fresh', one', out'⟩, next.covers covers
    (facts_of_output laws wf formed' (coversUnder_supply batch fresh' covered') one' out' covers.1)⟩

/-- **The ordinary step of an act keeps them so.** -/
theorem step (laws : StateLaws σ) (h : Beside P Q s t a) (wf : s.WellFormed = true) (wf' : t.WellFormed = true)
    {act : Act σ} (site : PlainSite act) (formed : act.formedIn s = true) :
    Beside (FromAct s act a b P) (FromAct t act a b Q) (s.perform act) (t.perform act) b :=
  ⟨h.differ.perform act, fun _ from_ covers => h.along laws wf' site formed from_ covers,
    fun _ from_ covers => h.symm.along laws wf site ((h.differ.facts.formedIn act).trans formed) from_ covers⟩

/-- Where the one is taken at an act the other is, with the same new values. -/
theorem takes (h : Beside P Q s t a) {act : Act σ} (site : PlainSite act)
    (one : ∀ v, P v → CoversUnder σ s a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ s.nodes, batch.lookup n.name = none) ∧ ActTaken σ s (v.supply batch) a b act) :
    ∀ v, Q v → CoversUnder σ t a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ t.nodes, batch.lookup n.name = none) ∧ ActTaken σ t (v.supply batch) a b act := by
  intro v holds covers
  obtain ⟨holds, covers⟩ := h.left v holds covers
  obtain ⟨batch, fresh, taken⟩ := one v holds covers
  refine ⟨batch, ?_, h.differ.taken site taken⟩
  rw [h.differ.facts.nodes]
  exact fresh

end Beside

end StateProof
end Kernel
