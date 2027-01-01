module

public import Whitefoot.DescriptorFormation
public import Whitefoot.DescribeProof.Expressions.LaterUses
public import Whitefoot.DescribeProof.Expressions.RunParts
public import Whitefoot.DescribeProof.Forms.Owned

/-! # Taking the two acts of a descriptor borrow -/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.ValueActs StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {name root i : String}
  {path : SPath} {ty : σ.Ty} {sel : RunSelector} {prior : SValuation → Prop}

def extentAct (σ : StateSetting) (name : String) : Act σ :=
  .own (name ++ " extent") (σ.int 64 false)

def captureAct (name root : String) (path : SPath) (ty : σ.Ty) (sel : RunSelector) (i : String) : Act σ :=
  .formRange name (name ++ " length") root path ty (sel.capture i) (.name (name ++ " extent"))

/-- State checks at the cut after naming the extent. The range and its
length are computed from the machine slots, independently of the state. -/
def CaptureChecks (st : State σ) (a : ArrivalAt σ) (name root : String) (path : SPath)
    (ty : σ.Ty) (sel : RunSelector) (i : String) (b : RunBase) (es keys : List Place)
    (v : SValuation) : Prop :=
  let h := Held.range b es keys
  let w := v.supply [(name, some h)]
  DescriptorFormation.descriptorAt σ st w a name root path ty sel i (st.canonTerm (.name (name ++ " extent"))) = true ∧
    (∀ t, st.versionType root path = some t → ∃ value, σ.typed value t = true) ∧
    TakesSlots σ (st.versionType root path) (some ty) (some h) ∧
    leadsAlike σ st w a root path = true ∧ runInVersion σ st w a root (some h) = true ∧
    PathCounted σ st w path

/-- The slots named by the machine are all below the storage owner.
This uses the layout of a slot, never the size of a page. -/
theorem descriptor_slots {base el target : σ.Ty} (storage : st.versionType root path = some base)
    (slots : σ.slotsPath base = [Layout.slots]) (elements : σ.element base = some el)
    (ref : σ.referent ty = some target) (same : σ.element target = some el)
    (p : Place) (sub : Subscript) (h c lo hi : Nat) (keys : List Place) :
    TakesSlots σ (st.versionType root path) (some ty)
      (some (.range (p.run.advance lo) (slotPlaces sub p h c (offsets lo hi)) keys)) := by
  refine ⟨base,el,p.run.advance lo,_,keys,storage,elements,?_,rfl,?_⟩
  · rw [Option.bind_some,ref,Option.bind_some,same]
  · intro e mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    refine ⟨sub.slot h c j,?_⟩
    unfold RelSetting.slotPath
    rw [show σ.toRelSetting.slotsPath base = [Layout.slots] from slots]
    rfl

theorem capture_taken (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : (captureAct name root path ty sel i).formedIn st = true)
    {b : RunBase} {es keys : List Place}
    (count : σ.typed (.int 64 false es.length) (σ.int 64 false) = true)
    (each : ∀ v, prior v → CoversUnder σ st a v → CaptureChecks st a name root path ty sel i b es keys v) :
    RunFormed st [captureAct name root path ty sel i] name (.range b es keys) a prior := by
  let act : Act σ := captureAct name root path ty sel i
  let h := Held.range b es keys
  have parts := formed
  simp only [captureAct, Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨fresh, freshLen⟩, apart⟩, _⟩, _⟩, _⟩, _, ends⟩ := parts
  have step : ∀ v, prior v → CoversUnder σ st a v →
      let w := v.supply [(name, some h)]
      ActTaken σ st w a a act ∧
      contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some h ∧
      (st.perform act).isVal ((st.perform act).canon name) = true := by
    intro v held cov
    let w := v.supply [(name, some h)]
    have covered := coversUnder_supply _ (own_fresh fresh h) cov
    obtain ⟨valid, holds, slots, leads, within, indexed⟩ := each v held cov
    obtain ⟨target, tc, ref, cells, _, _, ranged⟩ := DescriptorFormation.kind valid
    obtain ⟨base, _, _, _, _, type, _⟩ := slots
    obtain ⟨ver, t0, atVer, typeVer, pathType⟩ := versionType_spec type
    have here : ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some base := by
      rw [typeVer, Option.bind_some, pathTy_canonical]
      exact pathType
    obtain ⟨g, own', fits⟩ := rangeAt_fits laws covered atVer
      (fun _ => by cases sel <;> exact ends) (fun _ bt type' => holds bt (type.trans (here.symm.trans type')))
      (fun _ => leads) ranged
    have own : w.own name = some (.range b es keys) := own_given _ _ _
    rw [own] at own'
    cases own'
    obtain ⟨nodes, content, isVal⟩ := run_formed laws well
      (e := st.canonTerm (.name (name ++ " extent")))
      (ts := [⟨[], root, ver, path.canonical st.canon, (sel.capture i).canonical st.canon,
        st.projectionOf root, none, false, false, (st.formal? root).isNone⟩]) (by
        unfold captureAct
        show st.formRange name _ root path ty _ _ = _
        unfold State.formRange
        rw [atVer]) formed fresh freshLen (bne_iff_ne.1 apart) ref (List.find?_cons_of_pos rfl)
        (by cases sel <;> rfl) own fits count
    refine ⟨⟨rfl,nodes,ranged,fun _ => ?_,indexed⟩,content,isVal⟩
    rw [own]
    exact ⟨(each v held cov).2.2.1,leads,within⟩
  constructor
  · show (st.formRange name _ root path ty _ _).roots = _
    unfold State.formRange
    split
    · rfl
    · simp only [addFact_roots, addValue_roots]
  by_cases known : (st.perform act).isVal ((st.perform act).canon name) = true
  · refine ⟨_, .known st act [] a a a prior _ h _ (permit := .ordinary trivial) known ?_ (.nil ..), fun _ from_ _ => from_.2⟩
    intro v hv cov
    exact ⟨_,own_fresh fresh h,(step v hv cov).1,(step v hv cov).2.1⟩
  · refine ⟨_, .cons st act [] a a a prior _ (permit := .ordinary trivial) ?_ (.nil ..), ?_⟩
    · exact fun v hv cov => False.elim (known (step v hv cov).2.2)
    · rintro w ⟨v,_,hv,cov,_⟩ _
      exact False.elim (known (step v hv cov).2.2)

end Kernel.DescribeProof
