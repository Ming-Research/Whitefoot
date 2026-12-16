import Whitefoot.TypeProof.Typing
import Whitefoot.TypeProof.PartTypes
import Whitefoot.StatementsL3

/-! # The types in a declaration's scope (piece 11, part 5) -/

namespace Kernel.L3

variable {inv : Inventory} {ctx : List Bound} {nc : Nat} {t : Ty}

theorem ArgumentType.unit : ArgumentType inv ctx nc .unit := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs]

theorem ArgumentType.u64 : ArgumentType inv ctx nc Ty.u64 := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.u64, Ty.paramsIn, Ty.namedIn, Ty.withArgs] <;> rfl

theorem ArgumentType.param {k : Nat} (hk : k < ctx.length) : ArgumentType inv ctx nc (.param k) := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, hk]

theorem ArgumentType.named {id : DeclId} {ts : List Ty} {cs : List CArg}
    (arity : Arity inv id ts cs) (args : ∀ u ∈ ts, ArgumentType inv ctx nc u)
    (consts : ∀ a ∈ cs, ConstScoped nc a) : ArgumentType inv ctx nc (.named id ts cs) :=
  ⟨applied_named.mpr ⟨arity, fun u hu => (args u hu).1⟩,
    scoped_named.mpr ⟨fun u hu => (args u hu).2, consts⟩⟩

theorem ArgumentType.bool (program : ProgramInventory inv) : ArgumentType inv ctx nc Ty.bool := by
  obtain ⟨own, eq⟩ := program
  let d : Decl := { kind := .enum, variants := [{ name := "True" }, { name := "False" }] }
  refine ArgumentType.named ⟨d, ?_, rfl, .inl rfl⟩ (by simp) (by simp)
  unfold Inventory.find?
  rw [eq]
  rfl

theorem ArgumentType.run {b : Bool} : ArgumentType inv ctx nc (.run b t) ↔ ArgumentType inv ctx nc t :=
  and_congr applied_run scoped_run

theorem ArgumentType.element (h : ArgumentType inv ctx nc t) :
    ArgumentType inv ctx nc ((elementType inv t).getD .unit) := by
  unfold elementType
  split
  · exact ⟨(applied_named.mp h.1).2 _ List.mem_cons_self,
      (scoped_named.mp h.2).1 _ List.mem_cons_self⟩
  · exact ArgumentType.run.mp h
  · exact ArgumentType.unit

namespace Scope

open Modules (Param)

/-! ## Projections -/

private theorem capacityForm {id : DeclId} (h : RuntimeForm id) :
    id = .prelude "Array" ∨ id = .prelude "Slots" ∨ id = .prelude "Ring" := by
  obtain ⟨r, s, hr, hs, place, storage⟩ := h
  unfold namedRow at hr
  split at hr <;> (try split at hr) <;> cases hr
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr rfl)
    | exact absurd place (by decide)
    | rw [namedRow] at hs
      cases hs
      exact absurd storage (by decide)

/-- A runtime capacity is absent from the arguments. Its fields can
nevertheless be selected by name. They are all u64 measures. -/
private theorem runtimeField {id : DeclId} {d : Decl} {f : Field}
    (program : ProgramInventory inv) (form : RuntimeForm id) (hd : inv.find? id = some d)
    (hf : f ∈ d.allFields) : f.ty = Ty.u64 := by
  have fields : (inv.find? id).map (fun x => x.allFields.map (·.ty)) =
      some (List.replicate d.allFields.length Ty.u64) := by
    obtain ⟨own, eq⟩ := program
    have same : (inv.find? id).map (fun x => x.allFields.map (·.ty)) =
        (inv.find? id).map (fun x => List.replicate x.allFields.length Ty.u64) := by
      unfold Inventory.find?
      rw [eq]
      rcases capacityForm form with rfl | rfl | rfl <;> rfl
    rw [same, hd]
    rfl
  rw [hd, Option.map_some] at fields
  have mem : f.ty ∈ d.allFields.map (·.ty) := List.mem_map.mpr ⟨f, hf, rfl⟩
  rw [Option.some.inj fields] at mem
  exact (List.mem_replicate.mp mem).2

theorem field {name : String} {variant : Option String} {u : Ty} {ro : Bool} {owner : DeclId}
    (decls : Declarations inv) (h : ArgumentType inv ctx nc t)
    (get : fieldOf inv t name variant = some (u, ro, owner)) : ArgumentType inv ctx nc u := by
  cases t with
  | named id ts cs =>
    obtain ⟨⟨d, hd, nt, hc⟩, args⟩ := applied_named.mp h.1
    obtain ⟨types, consts⟩ := scoped_named.mp h.2
    simp only [fieldOf, hd, Option.bind_some] at get
    obtain ⟨f, found, e⟩ := Option.map_eq_some_iff.mp get
    cases e
    have hf : f ∈ d.allFields := by
      have mem := List.mem_of_find?_eq_some found
      rw [Decl.allFields, List.mem_append]
      cases variant with
      | none => exact .inl mem
      | some v =>
        cases ev : d.variants.find? (fun x => x.name == v) with
        | none => simp [ev] at mem
        | some x =>
          exact .inr (List.mem_flatMap.mpr ⟨x, List.mem_of_find?_eq_some ev, by simpa [ev] using mem⟩)
    rcases hc with count | ⟨rfl, form⟩
    · obtain ⟨ap, scope⟩ := decls.2.2.2 id d (find_mem hd) f hf
      rw [← nt, ← count] at scope
      exact ⟨ap.subst args cs, scope.subst types consts⟩
    · rw [runtimeField decls.1 form hd hf]
      exact ArgumentType.u64
  | _ => cases get

/-- Include the referent while following a reference. A referent can
become the type of a value through a place step. -/
def Mode (inv : Inventory) (ctx : List Bound) (nc : Nat) : MT → Prop
  | .owned u | .ref (.one u) | .ref (.run _ u) => ArgumentType inv ctx nc u

theorem paramMode {sc : NameScope} {x : Param}
    (h : ArgumentType inv ctx nc (elabTy! sc none x.ty)) : Mode inv ctx nc (paramMT sc x) := by
  unfold paramMT
  generalize elabTy! sc none x.ty = u at *
  split
  · cases u <;> first | exact h | exact ArgumentType.run.mp h
  · exact h

variable {ts : List Ty} {cs : List CArg}

theorem modeSubst {m : MT} {src : List Bound} {n : Nat} (h : Mode inv src n m)
    (nt : src.length = ts.length) (nconst : n = cs.length)
    (args : ∀ u ∈ ts, ArgumentType inv ctx nc u) (consts : ∀ a ∈ cs, ConstScoped nc a) :
    Mode inv ctx nc (m.subst ts cs) := by
  have sub (u : Ty) (hu : ArgumentType inv src n u) : ArgumentType inv ctx nc (u.subst ts cs) := by
    have scoped := hu.2
    rw [nt, nconst] at scoped
    exact ⟨hu.1.subst (fun x hx => (args x hx).1) cs, scoped.subst (fun x hx => (args x hx).2) consts⟩
  cases m with
  | owned u => exact sub u h
  | ref k => cases k <;> exact sub _ h

theorem signatureMode {pr : Modules.Params} {l3 : L3Params} {n : String} {sig : Modules.Sig}
    (h : SignatureTypes inv pr l3 n sig) (x : Param) (hx : x ∈ sig.params ++ sig.results) :
    let sc := preludeScope pr l3 n sig
    Mode inv (boundsOf sc sc.d) (constBinders sig.generics).length (paramMT sc x) := by
  obtain ⟨u, ok, hu⟩ := h x hx
  apply paramMode
  simp only [elabTy!, ok]
  exact hu

/-! ## TYPE-9 -/

theorem placements (decides : PlacementDecides) (decls : Declarations inv) {sc : NameScope} {cx : TCtx}
    (values : ∀ u, ValueType cx u → ArgumentType inv ctx nc u)
    (fields : ∀ f ∈ sc.d.fields, ArgumentType inv ctx nc (elabTy! sc none f.ty))
    (clear : ∀ q s, (q, s) ∈ type9Questions sc cx → (judgeType9 inv [q]).toRejection s = none) :
    ∀ q s, (q, s) ∈ type9Questions sc cx → ∀ u, q.placed = .value u →
      ArgumentType inv ctx nc u ∧ PlacementHolds inv u q.site := by
  intro q s mem u eq
  have ok := clear q s mem
  have valid : ArgumentType inv ctx nc u := by
    simp only [type9Questions, List.mem_append, List.mem_flatMap] at mem
    rcases mem with ⟨f, hf, ask⟩ | ⟨⟨v, site⟩, hv, ask⟩
    · have h := fields f hf
      generalize elabTy! sc none f.ty = v at ask h
      split at ask
      · contradiction
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp ask)
        cases eq
        exact h
    · have h := values v (.inl ⟨site, hv⟩)
      split at ask
      · contradiction
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp ask)
        cases eq
        exact h
  refine ⟨valid, ((decides inv decls).2 u q.site valid.1).mp ?_⟩
  cases e : (placeSumAt inv u q.site).refused with
  | none => simp [decidePlacement, e]
  | some v =>
    obtain ⟨x, site⟩ := v
    simp [judgeType9, firstReject, eq, e, Verdict.toRejection] at ok

end Scope
end Kernel.L3
