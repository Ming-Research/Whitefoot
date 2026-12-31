module

public import Whitefoot.DescribeProof.Forms.AtomicNodes
public import Whitefoot.StateProof.ReadMap

/-!
# The facts an atomic entry adds (part L8, #2123)

An entry adds the facts of the state's type and the invariants that type
carries, both over the whole read. The invariants hold of the object's
content in a frame with one root, the invariant's binder. Their rewrite
reads that content by the name of the whole read.
-/

@[expose] public section


namespace Kernel.FormsProof

open StateProof Growing

variable {σ : StateSetting} {st : State σ} {root ver site : String} {ty : σ.Ty}

/-- The map from an invariant's binder to the value it is read over. -/
def binderMap (binder value : String) : ReadMap :=
  { name := fun y => if y == binder then some value else none }

/-- The frame in which an object's content stands for an invariant's binder. -/
abbrev binderFrame (σ : StateSetting) (now : Store) (history : σ.History) (binder : String) (r : Root) (w : Owned)
    (ty : σ.Ty) : RelFrame σ.toRelSetting :=
  { entry := now, now := now, history, roots := [{ name := binder, root := r, held := .owned w, ty }] }

private theorem invariant_parts {value binder : String} {s body : Stated} {c : σ.Carried}
    (clause : σ.carriedClause c = (binder, s)) (made : State.atomicInvariant? σ ty value c = some body) :
    (∃ ctx, statedFailure σ.toRelSetting ctx .typeInvariant s = none) ∧
      s.checkedValues σ (binderMap binder value) = some body := by
  unfold State.atomicInvariant? at made
  rw [clause] at made
  obtain ⟨_, passed, checked⟩ := rel_bind_some made
  refine ⟨?_, checked⟩
  by_cases formed : carriedFormed σ { consts := s.names } ty c = true
  · unfold carriedFormed at formed
    rw [clause] at formed
    exact ⟨_, Option.isNone_iff_eq_none.1 formed⟩
  · exfalso
    have failed : (if carriedFormed σ { consts := s.names } ty c = true then pure () else failure : Option Unit) =
        some _ := passed
    rw [ite_eq_right formed] at failed
    cases failed

/-- The one root of an invariant's frame and the whole read hold the same
content. No other read of the clause is mapped, so each is a named constant. -/
private theorem binder_agrees {t : State σ} (after : t.WellFormed = true) {memo : List (String × Option Held)}
    {value binder : String} {s body : Stated} {w : Owned} {r : Root} {sv : SVal}
    (node : (⟨value, .val sv, ty⟩ : SNode σ) ∈ t.nodes) (content : contentIn memo value = some (.owned w))
    (typed : typedHeld σ (.owned w) ty = true) {entry seen now : Store} {history old : σ.History}
    (constants : ConstantsKept σ.toRelSetting entry seen) (same : ConstantsKept σ.toRelSetting seen now)
    (checked : s.checkedValues σ (binderMap binder value) = some body) :
    ReadMapAgrees σ (binderMap binder value) s (binderFrame σ seen old binder r w ty)
      (frameOf σ t memo entry now history) := by
  have names := (wf_parts after).1
  refine ⟨rfl, rfl, fun u mem => ?_⟩
  have choice := checked_reads checked u mem
  cases sel : u.selection with
  | some b =>
    exfalso
    have unmapped : u.mapped (binderMap binder value) = none := by
      cases b <;> simp [ReadUse.mapped, sel, binderMap]
    rcases choice with some_ | ⟨direct, _⟩
    · rw [unmapped] at some_
      cases some_
    · rw [sel] at direct
      cases direct
  | none =>
    by_cases other : u.root = binder
    · have mapped : u.mapped (binderMap binder value) = some value := by
        simp [ReadUse.mapped, sel, binderMap, other]
      have there : (frameOf σ t memo entry now history).lookup value =
          some { name := value, root := .binding ([], 0) value, held := .owned w, ty } := by
        have found : t.node? value = some ⟨value, .val sv, ty⟩ := node?_of_mem names node
        rw [frame_lookup _ _ _ _ names, found]
        simp [frameEntry, frameHeld, content]
      unfold ReadUse.Agrees
      rw [sel, mapped]
      exact ⟨{ name := binder, root := r, held := .owned w, ty }, _,
        by rw [other]; simp [RelFrame.lookup], there, rfl, rfl, typed⟩
    · have unmapped : u.mapped (binderMap binder value) = none := by
        simp [ReadUse.mapped, sel, binderMap, other]
      have const : (σ.constant u.root).isSome = true := by
        rcases choice with some_ | ⟨_, _, const⟩
        · rw [unmapped] at some_
          cases some_
        · exact const
      obtain ⟨⟨cty, k⟩, known⟩ := Option.isSome_iff_exists.1 const
      have stands := constants u.root cty k known
      unfold ReadUse.Agrees
      rw [sel, unmapped]
      refine ⟨const, by simp [RelFrame.lookup, Ne.symm other], ?_, ?_, ?_⟩
      · rw [frame_lookup _ _ _ _ names]
        cases there : t.has u.root with
        | true =>
          obtain ⟨n, hn, eq⟩ := node_of_has there
          have free := (wf_parts after).2.2.1 n hn
          rw [eq] at free
          rw [Option.isNone_iff_eq_none.1 free] at const
          cases const
        | false =>
          rw [node?_none_of_has there]
          rfl
      · show seen.get? ⟨.constant u.root, []⟩ = now.get? ⟨.constant u.root, []⟩
        simp only [Store.get?]
        exact same u.root cty k known
      · show seen.get? ⟨.constant u.root, []⟩ = entry.get? ⟨.constant u.root, []⟩
        simp only [Store.get?]
        exact stands.symm

/-- Each fact the entry adds holds of the content the object has, where that
is of its type and meets the invariants the type carries. An invariant reads no
reference, so the history it held under (`old`) can be another, and so can the
store (`seen`), where the two agree on the constants. -/
theorem atomic_facts (laws : StateLaws σ) (well : st.WellFormed = true)
    (after : (st.perform (.atomic root ver ty site)).WellFormed = true)
    (formed : (Act.atomic root ver ty site : Act σ).formedIn st = true) (v : SValuation) {w : Owned}
    (typed : typedHeld σ (.owned w) ty = true) {r : Root} {entry seen now : Store}
    {history old : σ.History}
    (constants : ConstantsKept σ.toRelSetting entry seen) (same : ConstantsKept σ.toRelSetting seen now)
    (meets : ∀ k ∈ σ.carries ty, Holds σ.toRelSetting
      (binderFrame σ seen old (σ.carriedClause k).1 r w ty) (σ.carriedClause k).2) :
    let t := st.perform (.atomic root ver ty site)
    ∀ fact ∈ t.facts, st.facts.all (·.id != fact.id) = true →
      Holds σ.toRelSetting (frameOf σ t (evalAll σ (v.supply [(ver, some (.owned w))]) t) entry now history)
        fact.stated := by
  intro t fact mem new
  have shape := atomic_shape well formed
  have ne := (atomic_fresh formed).2
  have content := (atomic_contents shape ne v typed).2
  have node : (⟨versionReadName ver [], .val (.read ver []), ty⟩ : SNode σ) ∈ t.nodes := by
    show _ ∈ (st.perform (.atomic root ver ty site)).nodes
    rw [shape.nodes]
    exact List.mem_cons_self
  rcases shape.facts fact mem with old | ⟨_, ⟨_, type⟩ | ⟨_, k, carried, made⟩⟩
  · have off := List.all_eq_true.1 new fact old
    simp at off
  · exact typeFacts_hold laws after _ entry now history node rfl fact.stated type
  · have holds := meets k carried
    rcases clause : σ.carriedClause k with ⟨binder, s⟩
    rw [clause] at holds
    obtain ⟨⟨ctx, formed'⟩, checked⟩ := invariant_parts clause made
    exact (readMapMeans σ ctx .typeInvariant (binderMap binder (versionReadName ver [])) s fact.stated [] _ _ laws
      (.inl formed') checked (binder_agrees after node content typed constants same checked)).1 holds

end Kernel.FormsProof
