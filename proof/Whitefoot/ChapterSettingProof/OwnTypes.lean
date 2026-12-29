import Whitefoot.ChapterSettingProof.Parts
import Whitefoot.TypeProof.RootFields
import Whitefoot.TypeProof.ModuleFields
import Whitefoot.OwnTypes
import Whitefoot.StartTyped
import Whitefoot.DescribeProof.ClauseReads.Shape

/-! # One type for ownership and the state

A run may be a reference's referent. It cannot itself be stored in an
element or field [TYPE-8]. Keeping that distinction makes every element
chapter 7 can select available to the state, even for an empty range.
-/

namespace Kernel
namespace ChapterInput

open L3

def runFree (t : Ty) : Bool :=
  t.withArgs.all fun x => match x with
    | .run .. => false
    | _ => true

theorem runFree_iff (t : Ty) :
    runFree t = true ↔ ∀ p e, Ty.run p e ∉ t.withArgs := by
  rw [runFree, List.all_eq_true]
  constructor
  · intro h p e mem
    exact Bool.noConfusion (h _ mem)
  · intro h x mem
    cases x with
    | run p e => exact (h p e mem).elim
    | _ => rfl

def ownable : Ty → Bool
  | .run _ e => runFree e
  | t => runFree t

def ownType : MT → Option Ty
  | .owned t => if ownable t then some t else none
  | _ => none

theorem ownType_some {t : MT} {s : Ty} (h : ownType t = some s) :
    t = .owned s ∧ ownable s = true := by
  cases t with
  | owned u =>
    simp only [ownType] at h
    split at h <;> cases h
    exact ⟨rfl, by assumption⟩
  | _ => cases h

private theorem part_free {s : Ty} (h : runFree s = true) :
    partMode s = some (.owned s) ∧ ownType (.owned s) = some s := by
  cases s with
  | run p e => exact ((runFree_iff _).mp h p e List.mem_cons_self).elim
  | _ => exact ⟨rfl, if_pos h⟩

private theorem mapped {s : Ty} {u : MT} (h : runFree s = true) (m : partMode s = some u) :
    ownType u = some s := by
  rw [(partMode_some m).1]
  exact (part_free h).2

def FieldsRunFree (inv : Inventory) : Prop :=
  ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields, runFree f.ty = true

private theorem fixed_free : (Prelude.decls ++ Host.decls).all
    (fun q => q.2.allFields.all fun f => runFree f.ty) = true := by rfl

theorem fieldsRunFree_ofProgram {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (reports : ∀ m ∈ p.unitModules, ModuleReports pr l3 p m) :
    FieldsRunFree (Inventory.ofProgram pr l3 p) := by
  intro id d hd f hf
  unfold Inventory.ofProgram Inventory.ofNominals at hd
  rcases List.mem_append.mp hd with fixed | own
  · exact List.all_eq_true.mp (List.all_eq_true.mp fixed_free _ fixed) _ hf
  obtain ⟨⟨m, file, view⟩, src, eq⟩ := List.mem_filterMap.mp own
  dsimp only at eq
  split at eq <;> cases eq
  obtain ⟨hm, mem, _⟩ := PartTypes.nominal_source.mp src
  let sc := NameScope.of pr l3 p m file view
  obtain ⟨x, hx, _, he⟩ := PartTypes.written_field (sc := sc) hf
  rw [he]
  unfold elabTy!
  cases e : elabTy sc none default x.ty with
  | error => rfl
  | ok t =>
    apply (runFree_iff t).mpr
    intro b u hu
    exact noReferenceStored sc _ ((reports m hm).declarations file view mem).typing x hx _
      (elabTy_at_site e x.site) _ hu b u (same_type _)

variable {I : ChapterInput} {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}

private theorem arg_free (h : ownable (.named id ts cs fs) = true) {a : Ty} (ha : a ∈ ts) :
    runFree a = true := by
  apply (runFree_iff a).mpr
  intro p e mem
  exact (runFree_iff (.named id ts cs fs)).mp h p e (RootFields.arg_node ha mem)

private theorem subst_free {t : Ty} (free : runFree t = true)
    (h : ownable (.named id ts cs fs) = true) : runFree (t.subst ts cs fs) = true := by
  apply (runFree_iff _).mpr
  intro p e mem
  rcases RootFields.subst_node ts cs fs t _ mem with ⟨j, _, hj⟩ | ⟨y, hy, np, eq⟩
  · by_cases lt : j < ts.length
    · exact (runFree_iff (.named id ts cs fs)).mp h p e (RootFields.arg_node (getD_mem lt _) hj)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt lt), Ty.withArgs] at hj
  · cases y with
    | param j => exact np j rfl
    | run b u => exact (runFree_iff _).mp free b u hy
    | _ => cases eq

private theorem field_free (fields : FieldsRunFree I.inv) {d : Decl} (hd : I.inv.find? id = some d)
    (h : ownable (.named id ts cs fs) = true) {as : List Field}
    (sub : ∀ f ∈ as, f ∈ d.allFields) {s : Ty}
    (mem : s ∈ as.map fun f => f.ty.subst ts cs fs) : runFree s = true := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp mem
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact subst_free (fields q.1 q.2 (List.mem_of_find?_eq_some hq) f (sub f hf)) h

private theorem slot_free {t s : Ty} (h : ownable t = true) (slot : I.cells.elem t = some s) :
    runFree s = true := by
  change L3.slotType I.inv t = some s at slot
  unfold L3.slotType elementType at slot
  split at slot
  · cases slot
    have free := arg_free h List.mem_cons_self
    simpa [runFree, Ty.option, Ty.prelude, Ty.withArgs, Ty.withArgsList] using free
  · cases slot
    have free := arg_free h List.mem_cons_self
    simpa [runFree, Ty.option, Ty.prelude, Ty.withArgs, Ty.withArgsList] using free
  · split at slot
    · cases slot
      exact arg_free h List.mem_cons_self
    · cases slot
      exact h
    · cases slot

def stateOf (I : ChapterInput) : MT → Option MT
  | .owned t => (I.cells.state t).bind partMode
  | _ => none

private theorem state_free {t s : Ty} (h : ownable t = true) (state : I.cells.state t = some s) :
    runFree s = true := by
  unfold TypeCells.state at state
  change (match L3.objectType I.inv t with
    | some (.shared, u) => some u
    | _ => none) = some s at state
  unfold L3.objectType at state
  split at state <;> cases state
  exact arg_free h List.mem_cons_self

private theorem fields_free (fields : FieldsRunFree I.inv) {t s : Ty}
    (h : ownable t = true) (mem : s ∈ I.cells.fields t) : runFree s = true := by
  change s ∈ L3.fieldTypes I.inv t at mem
  unfold L3.fieldTypes at mem
  cases t with
  | named d ts cs fs =>
    cases hd : I.inv.declOf (.named d ts cs fs) with
    | none =>
      rw [hd] at mem
      split at mem
      · exact arg_free h (List.mem_of_mem_take mem)
      · cases mem
    | some decl =>
      rw [hd] at mem
      have sub : ∀ f ∈ decl.fields, f ∈ decl.allFields := fun _ hf => List.mem_append_left _ hf
      split at mem <;> first
        | exact arg_free h (List.mem_of_mem_take mem)
        | exact field_free fields (id := d) hd h sub mem
        | cases mem
  | _ => simp at mem

private theorem payload_free (fields : FieldsRunFree I.inv)
    (h : ownable (.named id ts cs fs) = true) {d : Decl} (hd : I.inv.find? id = some d)
    (parts : (rowOf I.inv (.named id ts cs fs)).parts = .payloadFieldsOwned)
    {k i : Nat} {s : Ty}
    (get : ((I.cells.variants (.named id ts cs fs))[k]?).bind (·[i]?) = some s) :
    runFree s = true := by
  change ((L3.payloadTypes I.inv (.named id ts cs fs))[k]?).bind (·[i]?) = some s at get
  simp only [L3.payloadTypes, parts, Inventory.declOf, hd] at get
  obtain ⟨us, hu, hs⟩ := Option.bind_eq_some_iff.mp get
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hu)
  exact field_free fields hd h (fun _ hf => List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v, Decl.mem_variantsByTag hv, hf⟩)) (List.mem_of_getElem? hs)

theorem typesMatch (fields : FieldsRunFree I.inv) {sp : SourceStateParams I.chapterSetting}
    (same : ∀ t, sp.stateOf t = I.stateOf t) :
    TypesMatch sp I.cells ownType where
  invariants t u _ ht hu := by
    have eq : t = u := (ownType_some ht).1.trans (ownType_some hu).1.symm
    subst u
    exact fun _ _ _ _ h => h
  typed := by
    intro t u s ht hu
    have eq : t = u := (ownType_some ht).1.trans (ownType_some hu).1.symm
    subst u
    exact fun _ h => h
  states t u s ht hu := by
    obtain ⟨rfl, h⟩ := ownType_some ht
    rw [same] at hu
    obtain ⟨v, hv, hm⟩ := Option.bind_eq_some_iff.mp
      (show (I.cells.state s).bind partMode = some u from hu)
    exact ⟨v, mapped (state_free (I := I) h hv) hm, hv⟩
  fields t u s name i ht hu := by
    obtain ⟨rfl, h⟩ := ownType_some ht
    obtain ⟨_, _, _, get⟩ := field_spec (I := I) (t := s) (f := name) (i := i) (m := u) hu
    obtain ⟨v, hv, hm⟩ := Option.bind_eq_some_iff.mp get
    exact ⟨v, mapped (fields_free fields h (List.mem_of_getElem? hv)) hm, hv⟩
  payloads t u s names vn name k i ht hn hk hu := by
    obtain ⟨rfl, h⟩ := ownType_some ht
    obtain ⟨vs, j, _, hvs, hj, _, _, get⟩ :=
      payload_spec (I := I) (t := s) (vn := vn) (f := name) (i := i) (m := u) hu
    change (I.tagged (.owned s)).map (·.map (·.name)) = some names at hn
    rw [hvs, Option.map_some] at hn
    cases hn
    rw [hj] at hk
    cases hk
    obtain ⟨parts, id, ts, cs, fs, d, rfl, hd, _⟩ := tagged_spec hvs
    obtain ⟨v, hv, hm⟩ := Option.bind_eq_some_iff.mp get
    exact ⟨v, mapped (payload_free fields h hd parts hv) hm, hv⟩
  elements t u s ht hu := by
    obtain ⟨rfl, h⟩ := ownType_some ht
    obtain ⟨_, v, hv, hm⟩ := element_spec (I := I) (t := s) (el := u) hu
    exact ⟨v, mapped (slot_free (I := I) h hv) hm, hv⟩
  ranges t s e ht he := by
    obtain ⟨rfl, h⟩ := ownType_some ht
    unfold TypeCells.rangeElem? at he
    split at he
    · cases he
    · rename_i no
      have nk : I.cells.keyed s ≠ true := fun k => no (.inr k)
      change (I.element (.owned s)).isSome = true
      rw [element, if_neg nk, he, Option.bind_some, (part_free (slot_free (I := I) h he)).1]
      rfl

theorem typed_own (I : ChapterInput) {t : MT} {s : Ty} (h : ownType t = some s) (w : Owned) :
    I.chapterSetting.typed w t = fitsTy I.cells s w := by
  rw [(ownType_some h).1]
  rfl

end ChapterInput

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {own : σ.Ty → Option T}

/-- The range and tag checks on held values follow from the setting's laws. -/
theorem typedValuesMatch_of_fit (laws : StateLaws σ)
    (fit : ∀ t s, own t = some s → ∀ w, σ.typed w t = fitsTy tc s w) :
    TypedValuesMatch σ own := by
  intro t u s ht hu w hw
  have value := StateProof.typed_of_typedHeld hw
  apply StateProof.typedHeld_of_typed laws
  rw [fit u s hu, ← fit t s ht]
  exact value

theorem typedHeld_of_startValue [DecidableEq T] (laws : StateLaws σ)
    (fit : ∀ t s, own t = some s → ∀ w, σ.typed w t = fitsTy tc s w)
    {objects : List StartObject} {objectTy : Nat → T} {s : T} {v : Owned} {t : σ.Ty}
    (start : startValue tc objects objectTy s v = true) (ht : own t = some s) :
    typedHeld σ (.owned v) t = true := by
  apply StateProof.typedHeld_of_typed laws
  rw [fit t s ht]
  exact (Bool.and_eq_true_iff.mp start).1

end Kernel
