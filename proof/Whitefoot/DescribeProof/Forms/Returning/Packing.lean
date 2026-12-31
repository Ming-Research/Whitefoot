module

public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.Forms.NamesKept
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Identities
public import Whitefoot.StateProof.Values

/-! # Constructing a result from the values of its fields (#2124) -/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing

section Construct

variable {σ : StateSetting}

/-- Where a second reading gives what the first does, so it is of a list. -/
theorem mapM_given {α β : Type} {g g' : α → Option β} : ∀ {l : List α} {r : List β},
    (∀ x ∈ l, ∀ y, g x = some y → g' x = some y) → l.mapM g = some r → l.mapM g' = some r
  | [], r, _, h => by
    rw [List.mapM_nil] at h ⊢
    exact h
  | x :: l, r, same, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, one, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, more, h⟩ := Option.bind_eq_some_iff.1 h
    rw [List.mapM_cons, same x List.mem_cons_self y one, mapM_given (fun z mem => same z (List.mem_cons_of_mem _ mem)) more]
    exact h

/-- The new value has the content its fields' values make, where that is of the
type the act gives it. -/
theorem construct_content (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name : String} {tag : Nat}
    {fields : List (SStep × String)} {ty : σ.Ty}
    (formed : (Act.construct name tag fields ty : Act σ).formedIn st = true) {ws : List Owned}
    (typed : σ.typed (.agg false tag (Parts.ofList (ws.map some))) ty = true) {v : SValuation}
    (values : (fields.map fun f => st.canon f.2).mapM (contentValue (evalAll σ v st)) = some ws) :
    contentIn (evalAll σ v (st.perform (.construct name tag fields ty))) name =
      some (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
  have formed' : (st.fresh name && fields.all fun f => st.readsVal f.2) = true := formed
  have fresh : st.fresh name = true := (Bool.and_eq_true_iff.1 formed').1
  have wf' := (ValueActs.perform_wf transfersExtend laws wf formed).2
  have nodes : (st.perform (.construct name tag fields ty)).nodes =
      ⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ :: st.nodes :=
    addValue_new_nodes st name _ ty (fresh_parts fresh).1
  have mem : (⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ : SNode σ) ∈
      (st.perform (.construct name tag fields ty)).nodes := by
    rw [nodes]
    exact List.mem_cons_self
  have later : (fields.map fun f => st.canon f.2).mapM
      (contentValue (evalAll σ v (st.perform (.construct name tag fields ty)))) = some ws := by
    refine mapM_given (fun x _ w value => ?_) values
    have value := contentValue_some value
    obtain ⟨n, there, eq⟩ := node_of_content value
    refine contentValue_of ?_
    rw [← eq] at value ⊢
    rw [content_sub v wf wf' (fun n mem => by rw [nodes]; exact List.mem_cons_of_mem _ mem) n there]
    exact value
  rw [node_content wf' v mem, evalNode_val rfl]
  have names : ((fields.map fun (s, x) => (s, st.canon x)).map (·.2)) = fields.map fun f => st.canon f.2 := by
    rw [List.map_map]
    rfl
  have content : nodeContent σ v (evalAll σ v (st.perform (.construct name tag fields ty)))
      (st.perform (.construct name tag fields ty)).tyOf
      ⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ =
        some (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
    have reading : nodeContent σ v (evalAll σ v (st.perform (.construct name tag fields ty)))
        (st.perform (.construct name tag fields ty)).tyOf
        ⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ =
          (((fields.map fun (s, x) => (s, st.canon x)).map (·.2)).mapM
            (contentValue (evalAll σ v (st.perform (.construct name tag fields ty))))).map
              fun ws => Held.owned (.agg false tag (Parts.ofList (ws.map some))) := rfl
    rw [reading, names, later]
    rfl
  have range : inTypeRange σ (.owned (.agg false tag (Parts.ofList (ws.map some)))) ty = true :=
    inTypeRange_of_typed laws typed
  rw [content]
  simp only [Option.filter_some, range, ↓reduceIte]

/-- **The act that makes one value of several is taken**, and its name has the
value. -/
theorem construct_taken (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name : String} {tag : Nat}
    {fields : List (SStep × String)} {ty : σ.Ty}
    (formed : (Act.construct name tag fields ty : Act σ).formedIn st = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {ws : List Owned}
    (typed : σ.typed (.agg false tag (Parts.ofList (ws.map some))) ty = true)
    (values : ∀ v, prior v → CoversUnder σ st a v →
      (fields.map fun f => st.canon f.2).mapM (contentValue (evalAll σ v st)) = some ws) :
    ActsTaken σ st [.construct name tag fields ty] a a prior (FromAct st (.construct name tag fields ty) a a prior) ∧
      ∀ v, FromAct st (.construct name tag fields ty) a a prior v →
        contentIn (evalAll σ v (st.perform (.construct name tag fields ty)))
          ((st.perform (.construct name tag fields ty)).canon name) =
            some (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
  have formed' : (st.fresh name && fields.all fun f => st.readsVal f.2) = true := formed
  have fresh : st.fresh name = true := (Bool.and_eq_true_iff.1 formed').1
  have parts := fresh_parts fresh
  have nodes : (st.perform (.construct name tag fields ty)).nodes =
      ⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ :: st.nodes :=
    addValue_new_nodes st name _ ty parts.1
  have canon : (st.perform (.construct name tag fields ty)).canon name = name :=
    addValue_canon_self (Option.isNone_iff_eq_none.1 parts.2.1) _ ty
  constructor
  · refine taken_here fun v holds covers => ?_
    have content := construct_content laws wf formed typed (values v holds covers)
    refine ⟨rfl, fun n mem new => ?_⟩
    rw [nodes] at mem
    rcases List.mem_cons.1 mem with rfl | mem
    · refine ⟨by rw [content]; rfl, fun h is => ?_⟩
      rw [content] at is
      obtain rfl := Option.some.inj is
      show (inTypeRange σ _ ty && σ.typed _ ty) = true
      rw [inTypeRange_of_typed laws typed]
      exact typed
    · rw [has_of_mem mem] at new
      cases new
  · intro v from_
    rw [canon]
    obtain ⟨u, holds, covers, keeps⟩ := fromAct_keeps from_
    refine construct_content laws wf formed typed (mapM_given (fun x _ w value => ?_) (values u holds covers))
    have value := contentValue_some value
    obtain ⟨n, there, eq⟩ := node_of_content value
    refine contentValue_of ?_
    rw [← eq] at value ⊢
    rw [← keeps n there]
    exact value

end Construct

end FormsProof

end Kernel
