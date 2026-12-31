module

public import Whitefoot.SiteHeld
public import Whitefoot.CertProofs
public import Whitefoot.StateProof.Bounds.Contents
public import Whitefoot.StateProof.JoinStages
public import Whitefoot.StateProof.ReadMap

/-!
# What a type range supplies at a separation step

The launch selects candidates. The proof uses the plain fact in the
state that actually consumes the step and the versions bound there.
The path's extra bound variables and guards stay in that fact.
-/

@[expose] public section


namespace Kernel.LaunchRange

open StateProof

variable {σ : StateSetting} {st : State σ} {f : RelFrame σ.toRelSetting}
  {w : SValuation} {g : Fact}

theorem plain_in_state (hp : factPresent st g = true) :
    g ∈ st.facts ∧ g.cond = [] ∧ g.route = none := by
  obtain ⟨hp, _⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨plain, existsFact⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨other, mem, eq⟩ := List.any_eq_true.mp existsFact
  rw [JoinStages.fact_same_eq other g eq] at mem
  exact ⟨mem, by simpa [Fact.plain] using plain⟩

theorem held_in_values (hp : factPresent st g = true) (model : ModelsUnder σ st f w) :
    Holds σ.toRelSetting (frameOf σ st (evalAll σ w st) f.entry f.now f.history) g.stated := by
  obtain ⟨mem, hc, hr⟩ := plain_in_state hp
  have facts : FactsHold σ st w f.entry f.now f.history := model.2.2.2.2.2.2
  exact (facts g mem (by rw [hc]; rfl)).1 (by unfold Fact.Selected; rw [hr]; trivial)

/-- Every root installed for a captured read has the content and type of
that read in the frame of values. No default value stands for the read. -/
theorem captured_read (laws : StateLaws σ) (wf : st.WellFormed = true) (model : ModelsUnder σ st f w)
    (hp : factPresent st g = true) {x : String} (hx : x ∈ g.stated.names)
    {e : RootEntry σ.toRelSetting} (look : f.lookup (heldName x) = some e) :
    ∃ a, (frameOf σ st (evalAll σ w st) f.entry f.now f.history).lookup x = some a ∧
      e.held = a.held ∧ e.ty = a.ty ∧ typedHeld σ a.held a.ty = true := by
  have mem : e ∈ f.roots := List.mem_of_find?_eq_some look
  have found : (e.name == heldName x) = true := List.find?_some
    (p := fun a : RootEntry σ.toRelSetting => a.name == heldName x) look
  have name := eq_of_beq found
  obtain ⟨r, ver, root, version, content, ty⟩ := model.2.2.1 e mem
  rw [name] at root
  have typed := model.2.2.2.1 e mem
  have hv := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 x hx)).2
  have read : st.valueOf ver = some x := by
    have eq := eq_of_beq hv
    rw [root, Option.bind_some, State.rootVer, version, Option.bind_some] at eq
    exact eq
  obtain ⟨n, hn, nx, ⟨sv, kind⟩, ht, hw⟩ := Bounds.reads_value laws w wf
    (p := []) (y := x) (Or.inl ⟨rfl, read⟩) ty
  have typeEq : e.ty = n.ty := Option.some.inj ht
  have same : contentIn (evalAll σ w st) x = some e.held := by
    change _ = Option.filter _ (contentIn (evalAll σ w st) ver) at hw
    rw [content, ← typeEq] at hw
    simpa [Option.filter, inTypeRange_of_typedHeld typed] using hw
  refine ⟨{ name := x, root := .binding ([], 0) x, held := e.held, ty := e.ty }, ?_, rfl, rfl, typed⟩
  have node := node?_of_mem (wf_parts wf).1 hn
  rw [nx] at node
  rw [frame_lookup _ _ _ _ (wf_parts wf).1, node]
  simp [frameEntry, kind, frameHeld, nx, same, typeEq]

/-- The only coverage premise is that the captured reads are direct and
have bindings in the consuming frame. Their agreement follows from the
model of the state, independently of how the two members reached it. -/
def FactReads (σ : StateSetting) (f : RelFrame σ.toRelSetting) (g : Fact) : Prop :=
  ∀ u ∈ g.stated.readUses, u.selection = none ∧ u.root ∈ g.stated.names ∧
    ∃ e, f.lookup (heldName u.root) = some e

theorem agrees (laws : StateLaws σ) (wf : st.WellFormed = true) (model : ModelsUnder σ st f w)
    (hp : factPresent st g = true) (reads : FactReads σ f g) :
    ReadMapAgrees σ saved g.stated (frameOf σ st (evalAll σ w st) f.entry f.now f.history) f := by
  refine ⟨rfl, model.2.1, ?_⟩
  intro u hu
  obtain ⟨direct, hx, e, look⟩ := reads u hu
  obtain ⟨a, ha, hv, ht, typed⟩ := captured_read laws wf model hp hx look
  have mapped : u.mapped saved = some (heldName u.root) := by
    simp [ReadUse.mapped, direct, saved]
  unfold ReadUse.Agrees
  rw [direct, mapped]
  exact ⟨a, e, ha, look, hv, ht, typed⟩

theorem saved_holds (laws : StateLaws σ) (wf : st.WellFormed = true) (model : ModelsUnder σ st f w)
    (hp : factPresent st g = true) (reads : FactReads σ f g) (shape : ReadMapProof.StatedShaped g.stated)
    {actual : RangeClause} (savedAt : savedFact σ g = some actual) :
    holdsRange σ.toRelSetting f actual := by
  have checked : g.stated.checkedValues σ saved = some (.range actual) := by
    unfold savedFact at savedAt
    split at savedAt
    · rename_i c eq
      cases savedAt
      exact eq
    · cases savedAt
  exact (ReadMapProof.means_shaped laws shape checked (agrees laws wf model hp reads)).mp
    (held_in_values hp model)

def BoundReads (σ : StateSetting) (f : RelFrame σ.toRelSetting) (h : LaunchRange) : Prop :=
  FactReads σ f h.fact

variable {h : LaunchRange}

/-- Formation and integer evaluation apply to the full lifted range.
Its path arguments precede the written bound values. -/
def InstanceInputs (σ : StateSetting) (f : RelFrame σ.toRelSetting) (c : RangeClause)
    (vs : List Term) : Prop :=
  (∃ ctx, rangeFailure σ.toRelSetting ctx .localInvariant [] c = none) ∧
  (c.binders.map (·.var)).Nodup ∧ ∀ v ∈ vs, ∃ z, evalInt σ.toRelSetting f v = some z

theorem instance_holds (laws : StateLaws σ) (ints : σ.toRelSetting.IntsHaveNoParts)
    (wf : st.WellFormed = true) (model : ModelsUnder σ st f w)
    (reads : BoundReads σ f h) (shape : ReadMapProof.StatedShaped h.fact.stated)
    {owner : MT} {b : String} {c : RangeClause} {v : Term} {args : List Term} {s : Stated}
    (inputs : ∀ subs actual, h.indices st v = some subs → h.savedRange σ = some actual →
      InstanceInputs σ f actual (subs ++ args))
    (got : h.instanceOf st owner b c v args = some s) : Holds σ.toRelSetting f s := by
  unfold instanceOf at got
  split at got
  · rename_i tests
    obtain ⟨subs, path, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨actual, savedAt, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨ctx, form⟩, distinct, values⟩ := inputs subs actual path savedAt
    have held := saved_holds laws wf model (Bool.and_eq_true_iff.mp tests).2 reads shape savedAt
    change (if (subs ++ args).length == actual.binders.length then
      some (rangeInstance actual [] (subs ++ args)) else none) = some s at got
    split at got
    · rename_i count
      cases got
      exact formedRangeInstanceSound _ f ctx .localInvariant actual (subs ++ args)
        (by decide) form ints distinct (eq_of_beq count) values held
    · cases got
  · cases got

end Kernel.LaunchRange
