module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.RootTypes.Calls
public import Whitefoot.DescribeProof.Forms.Taken

/-!
# Values kept for another row of a statement (#2124)

The slot is not a state root. Its value comes from the call's result entry
or from an act that made a fresh value. Follow the name in the symbolic run,
including changes of valuation. The result applies to every admitted valuation
so another strand changing the arrival cannot invalidate it.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof.RootTypes StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting}

/-- Each admitted valuation gives the name a content of its node's type.
The predicate records what the producer guarantees about this content.
A call returns an owned value. For a fresh node, NewNodesTaken alone
only guarantees a typed content. -/
def SlotValueWith (P : Held → Prop) (st : State σ) (inputs : SValuation → Prop) (x : String) : Prop :=
  ∀ v, inputs v → ∃ h, P h ∧ contentIn (evalAll σ v st) (st.canon x) = some h ∧ ValueTyped st v x

abbrev SlotValue (st : State σ) (inputs : SValuation → Prop) (x : String) :=
  SlotValueWith (fun _ => True) st inputs x

namespace SlotValueWith

variable {P : Held → Prop} {st T : State σ} {inputs out : SValuation → Prop} {x : String}
  {a b : ArrivalAt σ} {info : CallInfo σ}

/-- A transfer keeps the old node and its canonical name. Its output
valuation agrees on all the old nodes with an admitted input. -/
theorem along (value : SlotValueWith P st inputs x) (wf : WF st) (more : AddsWF st T)
    (names : KeepsNames st T) (back : ∀ w, out w → ∃ v, inputs v ∧ KeepsInputs st v w) :
    SlotValueWith P T out x := by
  intro w hw
  obtain ⟨v, hv, kept⟩ := back w hw
  obtain ⟨h, keep, content, typed⟩ := value v hv
  obtain ⟨ty, type⟩ := tyOf_of_node (node_of_content content)
  have next := Keeps.value (st := st) (T := T) ⟨more.1.kept, names⟩ (x := x) type
  refine ⟨h, keep, valued_at ?_ next (typed h ty content type)⟩
  obtain ⟨n, mem, eq⟩ := node_of_content content
  rw [names.canon (known_of_content content), ← eq,
    content_sub w wf.wellFormed more.2.wellFormed more.1.nodes n mem, ← kept n mem, eq]
  exact content

theorem acts (laws : StateLaws σ) {xs : List (Act σ)} (taken : ActsTaken σ st xs a b inputs out)
    (wf : WF st) (formed : st.actsFormed xs = true) (value : SlotValueWith P st inputs x) :
    SlotValueWith P (st.applyAll xs) out x := by
  induction xs generalizing st a inputs with
  | nil =>
    cases taken
    exact value
  | cons act xs ih =>
    obtain ⟨mid, held, one, rest⟩ := taken_split [act] (ys := xs) taken
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have more := perform_addsWF laws wf act formed.1
    refine ih (st := st.perform act) rest more.2 formed.2
      (value.along wf more (keepsNames_act laws wf.wellFormed formed.1) ?_)
    intro w hw
    obtain ⟨v, hv, _, kept⟩ := fromAct_keeps (from_one one w hw)
    exact ⟨v, hv, kept⟩

theorem measures (laws : StateLaws σ) (wf : WF st) (read : Measured st T)
    (value : SlotValueWith P st inputs x) : SlotValueWith P T inputs x := by
  refine (read (fun s => WF s ∧ SlotValueWith P s inputs x) ?_ ⟨wf, value⟩).2
  rintro s ⟨w, h⟩
  have grown := readMeasures_more laws w
  exact ⟨grown.wf, h.along w ⟨grown.quiet.adds, grown.wf⟩ (keepsNames_readMeasures s)
    (fun v hv => ⟨v, hv, fun _ _ => rfl⟩)⟩

/-- Earlier elements of a returned list survive a later call. -/
theorem through_call (laws : StateLaws σ) (wf : WF st) (formed : info.formedIn st = true)
    (value : SlotValueWith P st inputs x) (result : Held) :
    SlotValueWith P (callContinuation σ st info) (FromCall st info a b result inputs) x := by
  refine value.along wf (callContinuation_wf laws wf formed) (keepsNames_call st info) ?_
  rintro w ⟨⟨v, hv, _, kept⟩, _⟩
  exact ⟨v, hv, kept⟩

/-- The result entry gives the type of the returned value. The continuation
gives the same type to the node that holds it. -/
theorem result (owns : ∀ u, P (.owned u)) (laws : StateLaws σ) (wf : WF st) (formed : info.formedIn st = true)
    {r : RootEntry σ.toRelSetting} (entry : ResultEntry σ info r) :
    SlotValueWith P (callContinuation σ st info) (FromCall st info a b r.held inputs) info.result := by
  intro v hv
  obtain ⟨_, _, u, held, typed⟩ := entry
  have content := hv.2.1
  have has := has_iff.2 (node_of_content content)
  have canon := (callContinuation_wf laws wf formed).2.canon has
  rw [held] at content
  refine ⟨.owned u, owns u, valued_at ?_ (callContinuation_value laws wf formed) (typedHeld_of_typed laws typed)⟩
  rwa [canon]

/-- A fresh node has its type under the prepared valuation. ActOutput
carries its content to the valuation the next act receives. -/
theorem fresh (laws : StateLaws σ) (wf : WF st) {act : Act σ} (formed : act.formedIn st = true)
    {sv : SVal} {ty : σ.Ty} (made : st.perform act = st.addValue x sv ty) (newName : st.has x = false)
    (all : ∀ h, P h) (produces : ∀ v, ActTaken σ st v a b act → NewNodesTaken σ st v act) :
    SlotValueWith P (st.perform act) (FromAct st act a b inputs) x := by
  rintro w ⟨v, batch, _, _, _, taken, _, output⟩
  have mem : (⟨x, .val sv, ty⟩ : SNode σ) ∈ (st.perform act).nodes := by
    rw [made, addValue_new_nodes st x sv ty newName]
    exact List.mem_cons_self
  have after := (perform_addsWF laws wf act formed).2
  have canon : (st.perform act).canon x = x := after.canon (has_of_mem mem)
  have type : (st.perform act).tyOf ((st.perform act).canon x) = some ty := by
    rw [canon]
    exact tyOf_of_mem after.nodup mem
  obtain ⟨present, typed⟩ := produces _ taken _ mem newName
  obtain ⟨h, content⟩ := Option.isSome_iff_exists.1 present
  refine ⟨h, all h, valued_at ?_ type (typed h content)⟩
  rw [canon, ← output x (after.isVal_of_kind mem rfl)]
  exact content

theorem own (all : ∀ h, P h) (laws : StateLaws σ) (wf : WF st) {ty : σ.Ty}
    (formed : (Act.own x ty : Act σ).formedIn st = true) :
    SlotValueWith P (st.perform (.own x ty)) (FromAct st (.own x ty) a b inputs) x := by
  have newName : st.fresh x = true := formed
  exact fresh laws wf formed (sv := .own) (ty := ty) rfl (fresh_name newName).new all fun _ h => h.2

/-- The acts before a handle is made can change the input valuation. Start
the proof at the act itself and carry the result over the remaining acts. -/
theorem made (all : ∀ h, P h) (laws : StateLaws σ) (wf : WF st) {ty : σ.Ty} {xs : List (Act σ)}
    (formed : st.actsFormed xs = true) (taken : ActsTaken σ st xs a b inputs out)
    (mem : Act.own x ty ∈ xs) : SlotValueWith P (st.applyAll xs) out x := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  obtain ⟨_, _, _, rest⟩ := taken_split pre taken
  obtain ⟨_, _, one, after⟩ := taken_split [.own x ty] (ys := post) rest
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨before, tail⟩ := formed
  have there := applyAll_wf laws wf before
  rw [State.actsFormed, Bool.and_eq_true] at tail
  rw [State.applyAll_append]
  change SlotValueWith P (((st.applyAll pre).perform (.own x ty)).applyAll post) out x
  refine acts laws after (perform_wf laws there tail.1) tail.2 ?_
  intro w hw
  exact own all laws there tail.1 w (from_one one w hw)

end SlotValueWith

/-- How a name reaches a slot at a later point of this statement. A call
or an object operation supplies a new value. A step or another call can
intervene between making that value and using it. -/
inductive SlotOrigin (P : Held → Prop) (c : SrcCode σ) (x : String) : Into σ SPt → Prop where
  | result {p before} {info : CallInfo σ} {after} : info.result = x → SlotOrigin P c x (.continuation p before info after)
  | made {p} {xs : List (Act σ)} {ty} : (∀ h, P h) → Act.own x ty ∈ xs → SlotOrigin P c x (.step p xs)
  | step {p xs} : SlotOrigin P c x (SymCode.into c p) → SlotOrigin P c x (.step p xs)
  | call {p before info after} : SlotOrigin P c x (SymCode.into c p) →
      SlotOrigin P c x (.continuation p before info after)

/-- Follow a name back through the actual transfers of a symbolic run.
The state at a point can have additional reads of measures. -/
theorem SlotOrigin.value {P : Held → Prop} (owns : ∀ u, P (.owned u))
    {c : SrcCode σ} {derives : State σ → Obligation → Bool} {good : SPt → ArrivalAt σ → (SValuation → Prop) → Prop}
    (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (states : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    {p : SPt} {a : ArrivalAt σ} {inputs : SValuation → Prop} {x : String}
    (run : SymRun σ c derives good p a inputs) (T : State σ)
    (state : stateAt c derives p = some T) (source : SlotOrigin P c x (SymCode.into c p)) :
    SlotValueWith P T inputs x := by
  have from_ := fun q t h => (code_induction formed (fun _ s => WF s)
    (fun y _ s at_ _ => wellFormed_iff.1 (states y s at_)) q t h).2.1
  revert state source
  induction run generalizing T with
  | entry _ _ _ into | join _ _ _ _ _ _ _ _ _ _ _ _ into
  | headerEnter _ _ _ _ _ _ _ _ _ into | headerNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ into
  | invariant _ _ _ _ _ _ _ _ _ _ into =>
    intro _ source
    rw [into] at source
    cases source
  | others _ _ _ _ _ _ _ _ _ ih => exact ih T
  | step p q xs st a b prior out into at_ _ taken ih =>
    intro state source
    have came := from_ q T state
    rw [into] at came source
    obtain ⟨s, hs, wf, ok, read⟩ := came
    obtain rfl := Option.some.inj (hs.symm.trans at_)
    refine SlotValueWith.measures laws (applyAll_wf laws wf ok) read ?_
    cases source with
    | made all mem => exact SlotValueWith.made all laws wf ok taken mem
    | step prev => exact SlotValueWith.acts laws taken wf ok (ih _ at_ prev)
  | continuation q p a a1 a2 b prior args out _ back ih =>
    cases back with
    | mk _ _ before after info st _ _ _ _ _ _ _ params r _ into at_ pre _ entry _ _ post =>
      intro state source
      have came := from_ q T state
      rw [into] at came source
      obtain ⟨s, hs, wf, ok, call, tail, read⟩ := came
      obtain rfl := Option.some.inj (hs.symm.trans at_)
      have argWF := applyAll_wf laws wf ok
      have callWF := (callContinuation_wf laws argWF call).2
      refine SlotValueWith.measures laws (applyAll_wf laws callWF tail) read (SlotValueWith.acts laws post callWF tail ?_)
      cases source with
      | result eq =>
        rw [← eq]
        exact SlotValueWith.result owns laws argWF call entry
      | call prev =>
        exact SlotValueWith.through_call laws argWF call (SlotValueWith.acts laws pre wf ok (ih _ at_ prev)) r.held

end Kernel.FormsProof
