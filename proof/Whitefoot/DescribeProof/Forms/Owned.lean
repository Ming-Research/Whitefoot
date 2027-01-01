module

public import Whitefoot.DescribeProof.Forms.Held

/-!
# A value of its own that an edge makes (part L8, #2123)

The edge of an object's creation or share names the handle by a value of its
own (`Act.own`), which can have any content of its type (`own_taken`). A run
takes the act with the handle its row made (`taken_own`), and each valuation it
admits from there on has that content (`own_known`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof Growing

variable {σ : StateSetting}

/-- A value of its own has the content a run supplies for it, where the content
is of its type. -/
theorem own_content {st : State σ} {name : String} {ty : σ.Ty} (unmade : st.has name = false) (v : SValuation)
    {h : Held}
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

/-- A run makes a value of its own with a content it knows, one of the value's
type. -/
theorem taken_own {st : State σ} {name : String} {ty : σ.Ty} (formed : (Act.own name ty).formedIn st = true) {h : Held}
    (typed : typedHeld σ h ty = true) (a : ArrivalAt σ) (prior : SValuation → Prop) :
    ActsTaken σ st [.own name ty] a a prior (FromKnown st (.own name ty) a a prior name h) := by
  have fresh : st.fresh name = true := formed
  have unmade := (fresh_parts fresh).1
  have value : (st.perform (.own name ty)).isVal name = true :=
    Extend.addValue_isVal fun made => by rw [unmade] at made; cases made
  exact .known st _ [] a a a prior name h _ (permit := .ordinary trivial) value
    (fun v _ _ => ⟨_, supply_unmade unmade (some h), own_taken unmade v typed a, own_content unmade v typed⟩)
    (.nil _ a _)

/-- The value has that content under each valuation the run then admits. -/
theorem own_known {st : State σ} {name : String} {ty : σ.Ty} (formed : (Act.own name ty).formedIn st = true) {h : Held}
    {a : ArrivalAt σ} {prior : SValuation → Prop} {w : SValuation}
    (from_ : FromKnown st (.own name ty) a a prior name h w) :
    contentIn (evalAll σ w (st.perform (.own name ty))) ((st.perform (.own name ty)).canon name) = some h := by
  have fresh : st.fresh name = true := formed
  have canon : (st.perform (.own name ty)).canon name = name := by
    refine ValueActs.canon_unaliased ?_
    show (st.addValue name .own ty).aliases.lookup name = none
    rw [addValue_aliases]
    exact Option.isNone_iff_eq_none.1 (fresh_parts fresh).2.1
  rw [canon]
  exact from_.2

end FormsProof

end Kernel
