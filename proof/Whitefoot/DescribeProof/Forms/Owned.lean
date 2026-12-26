import Whitefoot.DescribeProof.Forms.Held

/-!
# A value of its own that an edge makes (part L8, #2123)

The edge of an object's creation or share names the handle by a value of its
own (`Act.own`), and the root that holds it is declared after it. `own_open`
says that no run takes these two acts where the type has two values: the run
admits every value of the type for the name, and the store holds one.
-/

namespace Kernel

namespace FormsProof

open StateProof Growing

variable {σ : StateSetting}

/-- A value of its own has the content a run supplies for it, where the content
is of its type. -/
theorem own_content {st : State σ} {name : String} {ty : σ.Ty} (unmade : st.has name = false) (v : SValuation) {h : Held}
    (typed : typedHeld σ h ty = true) :
    contentIn (evalAll σ (v.supply [(name, some h)]) (st.perform (.own name ty))) name = some h := by
  have nodes : (st.perform (.own name ty)).nodes = ⟨name, .val .own, ty⟩ :: st.nodes :=
    addValue_new_nodes st name .own ty unmade
  have range : inTypeRange σ h ty = true := (Bool.and_eq_true_iff.1 typed).1
  rw [evalAll_eq, nodes, foldMemo_cons]
  show contentIn ((name, _) :: _) name = some h
  rw [contentIn_cons_self]
  exact supplied_read v (by simp) (st.perform (.own name ty)) _ ty range

/-- The act that makes a value of its own is taken with any content of its
type. -/
theorem own_taken {st : State σ} {name : String} {ty : σ.Ty} (unmade : st.has name = false) (v : SValuation) {h : Held}
    (typed : typedHeld σ h ty = true) (a : ArrivalAt σ) :
    ActTaken σ st (v.supply [(name, some h)]) a a (.own name ty) := by
  refine ⟨rfl, fun n mem new => ?_⟩
  have nodes : (st.perform (.own name ty)).nodes = ⟨name, .val .own, ty⟩ :: st.nodes :=
    addValue_new_nodes st name .own ty unmade
  rw [nodes] at mem
  rcases List.mem_cons.1 mem with rfl | old
  · have content := own_content unmade v typed
    refine ⟨?_, fun h' eq => ?_⟩
    · show (contentIn _ name).isSome = true
      rw [content]
      rfl
    · have eq : contentIn _ name = some h' := eq
      rw [content] at eq
      cases eq
      exact typed
  · rw [has_of_mem old] at new
    cases new

theorem supply_unmade {st : State σ} {name : String} (unmade : st.has name = false) (h : Option Held) :
    ∀ n ∈ st.nodes, ([(name, h)] : List (String × Option Held)).lookup n.name = none := by
  intro n mem
  have ne : n.name ≠ name := ValueActs.not_named unmade mem
  simp [List.lookup, beq_eq_false_iff_ne.2 ne]

/-- No run that admits a valuation makes a value of its own and declares a root
that holds it, where the value's type has two contents: the declaration is to
hold of both, in one store. -/
theorem own_open (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name y root ver : String} {ty : σ.Ty}
    (formed : (Act.own name ty).formedIn st = true) {a b : ArrivalAt σ} {prior out : SValuation → Prop} {v : SValuation}
    (holds : prior v) (covers : CoversUnder σ st a v) {g h : Held} (two : g ≠ h) (typedG : typedHeld σ g ty = true)
    (typedH : typedHeld σ h ty = true) :
    ¬ ActsTaken σ st [.own name ty, .declare y root name ver] a b prior out := by
  intro taken
  have fresh : st.fresh name = true := formed
  obtain ⟨unmade, unaliased, _, _⟩ := fresh_parts fresh
  cases taken with
  | cons _ _ _ _ a' _ _ _ here rest =>
    cases rest with
    | cons _ _ _ _ c _ _ _ next _ =>
      obtain ⟨_, _, same, _⟩ := here v holds covers
      subst same
      have each : ∀ w : Held, typedHeld σ w ty = true → ∃ p, c.place root = some p ∧ c.store.get? p = some w := by
        intro w typed
        have one := own_taken unmade v typed a'
        have covered := coversUnder_supply _ (supply_unmade unmade (some w)) covers
        obtain ⟨u, covers', output⟩ := act_covered laws wf formed covered one
        obtain ⟨batch, free, p, place, put, _⟩ :=
          next u ⟨v, _, holds, covers, supply_unmade unmade (some w), one, output⟩ covers'
        refine ⟨p, place, ?_⟩
        have canon : (st.perform (.own name ty)).canon name = name := by
          refine ValueActs.canon_unaliased ?_
          show (st.addValue name .own ty).aliases.lookup name = none
          rw [addValue_aliases]
          exact Option.isNone_iff_eq_none.1 unaliased
        have value : (st.perform (.own name ty)).isVal name = true :=
          Extend.addValue_isVal fun made => by rw [unmade] at made; cases made
        rw [canon, evalAll_supply u _ batch free, ← output.2 name value, own_content unmade v typed] at put
        exact get?_put_self put
      obtain ⟨p, place, one⟩ := each g typedG
      obtain ⟨q, place', other⟩ := each h typedH
      rw [place] at place'
      cases place'
      rw [one] at other
      exact two (Option.some.inj other)

end FormsProof

end Kernel
