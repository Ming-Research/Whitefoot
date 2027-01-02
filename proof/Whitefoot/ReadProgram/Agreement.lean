module

public import Whitefoot.ReadProgram.HostWrites
public import Whitefoot.ReadProgram.Distinct
public import Whitefoot.SuppliedConditions

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- Assemble both lookups at the same source offset. `declarations_agree`
supplies the conditions on formation and range kinds, the scope of invariants
after a close, and the contents of standard host interfaces. -/
theorem declaration_agreement (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    {d : DeclaredFn ((reader g std).setting p)}
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    (decl : ((reader g std).stateParams p).declared t.name = some d)
    (formed : sig.formed = true)
    (ranges : ∀ q ∈ t.params, (sig.ranges.lookup q.1).isSome = (q.2 == .rangeRef))
    (close : t.closes = true → ∀ i state, ((reader g std).setting p).payloadField ty "Some" "value" = some (i,state) →
      carriedUnformed ((reader g std).setting p) state = [] ∧
      ∀ c ∈ ((reader g std).setting p).carries state,
        let clause := ((reader g std).setting p).carriedClause c
        RelSubst.StatedOver (fun y => y = clause.1 ∨ y ≠ "closed state" ∧ y ≠ sig.contract.result) clause.2)
    (host : ∀ fn writes ends, t.kind = .host fn writes ends →
      (∀ w ∈ ((reader g std).setting p).rowWrites t.name, w.2 = { path := [] }) ∧
      ∀ e ∈ sig.contract.ensures, ∀ u ∈ (e.atResult sig.contract.result).1.readUses, u.selection = none)
    (stable : ∀ fn writes ends, t.kind = .host fn writes ends →
      ∀ e ∈ sig.contract.ensures, (e.atResult sig.contract.result).1.stable = true) :
    DeclarationAgrees (reader g std) p t sig ty written d := by
  obtain ⟨name,types,result,ctx⟩ := declaration_types ok found read decl
  obtain ⟨_,supplied,one,_⟩ := declaration_supplied ok read
  obtain ⟨_,hit,_,contract⟩ := selected_contract ok found read
  rw [decl] at hit
  cases hit
  refine ⟨formed,declaration_plain ok found,name,declaration_params ok found read decl,
    (selected_modes ok found read).2,declaration_referents ok read,ranges,
    ⟨result,Or.inl (ctx ▸ one)⟩,types,?_,ctx ▸ supplied,contract,
    fun h i s hs => (close h i s hs).2,fun h i s hs => (close h i s hs).1,
    fun _ k => supplied_entry ok found k,declaration_rows ok found read,?_,
    stable,fun _ _ _ kind => host_no_row ok found kind⟩
  · rw [ctx]
    exact fun _ => Iff.rfl
  · intro fn writes ends kind
    obtain ⟨_,_,_,_,_,same,no,_⟩ := host_lookup ok found kind
    exact ⟨same,no,host_writes ok found kind,host _ _ _ kind⟩

/-- The declaration a selected target finds passes the reader's check. -/
theorem declaration_fit (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written)) :
    declarationFit t sig ty = true := by
  let r := project g p
  have listed : ∃ k, ((caller,off),k) ∈ r.outer.names r.built := by
    have h := found
    rw [target_read ok] at h
    unfold rowInputs Prelude.linkedParams at h
    dsimp only at h
    cases key : ((project g p).outer.names (project g p).built).lookup (caller,off) with
    | none =>
      rw [key] at h
      change (none : Option CallTarget) = some t at h
      cases h
    | some k => exact ⟨k,ReadRecords.mem_of_lookup key⟩
  obtain ⟨k,mem⟩ := listed
  have fit := List.all_eq_true.mp (declarations_fit ok) _ mem
  dsimp only at fit
  rw [show (project g p).code.base.params.target caller off = some t from found] at fit
  dsimp only at fit
  rw [show declarationOf? (project g p).built (project g p).outer (project g p).input.chapterSetting some t.name =
    some (sig,ty,written) from read] at fit
  exact fit

/-- What the check says of a host declaration. -/
theorem host_fit (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    {fn : String} {writes : List String} {ends : Bool} (kind : t.kind = .host fn writes ends) :
    (∀ w ∈ ((reader g std).setting p).rowWrites t.name, w.2 = { path := [] }) ∧
      (∀ e ∈ sig.contract.ensures, ∀ u ∈ (e.atResult sig.contract.result).1.readUses, u.selection = none) ∧
      (∀ e ∈ sig.contract.ensures, (e.atResult sig.contract.result).1.stable = true) ∧
      ((((reader g std).setting p).rowWrites t.name).map Prod.fst).Pairwise
        fun x _ => (sig.ranges.lookup x).isSome = false := by
  have fit := declaration_fit ok found read
  unfold declarationFit at fit
  rw [kind] at fit
  have fit : hostFit ((reader g std).setting p) sig t.name = true := (Bool.and_eq_true_iff.mp fit).2
  unfold hostFit at fit
  obtain ⟨fit,_⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨whole,last⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨whole,stable⟩ := Bool.and_eq_true_iff.mp whole
  obtain ⟨whole,posts⟩ := Bool.and_eq_true_iff.mp whole
  refine ⟨fun w mem => of_decide_eq_true (List.all_eq_true.mp whole w mem),fun e he u hu => ?_,
    fun e he => List.all_eq_true.mp stable e he,of_decide_eq_true last⟩
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp (List.all_eq_true.mp posts e he) u hu)

/-- Each postcondition of a host compares two bounds. -/
theorem host_bounds (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    {fn : String} {writes : List String} {ends : Bool} (kind : t.kind = .host fn writes ends) :
    ∀ e ∈ sig.contract.ensures, boundClause sig e = true := by
  have fit := declaration_fit ok found read
  unfold declarationFit at fit
  rw [kind] at fit
  have fit : hostFit ((reader g std).setting p) sig t.name = true := (Bool.and_eq_true_iff.mp fit).2
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp fit).2

/-- Every write of a host before its last names a parameter that is no
reference to a run, under the name of the signature. -/
theorem host_ranges_last (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    {fn : String} {writes : List String} {ends : Bool} (kind : t.kind = .host fn writes ends) :
    ((((reader g std).setting p).rowWrites sig.fn).map Prod.fst).Pairwise
      fun x _ => (sig.ranges.lookup x).isSome = false := by
  rw [(declaration_supplied ok read).1]
  exact (host_fit ok found read kind).2.2.2

private theorem close_names {σ : StateSetting} {sig : EntrySig σ} {ty : σ.Ty}
    (fit : closeFit σ sig ty = true) {i : Nat} {state : σ.Ty}
    (some' : σ.payloadField ty "Some" "value" = some (i,state)) :
    carriedUnformed σ state = [] ∧ ∀ c ∈ σ.carries state,
      let clause := σ.carriedClause c
      RelSubst.StatedOver (fun y => y = clause.1 ∨ y ≠ "closed state" ∧ y ≠ sig.contract.result) clause.2 := by
  unfold closeFit at fit
  rw [some'] at fit
  obtain ⟨formed,free⟩ := Bool.and_eq_true_iff.mp fit
  have formed := List.isEmpty_iff.mp formed
  refine ⟨formed,fun c mem => ?_⟩
  have free : (σ.constant "closed state").isNone = true ∧ (σ.constant sig.contract.result).isNone = true := by
    rcases Bool.or_eq_true_iff.mp free with none | both
    · rw [List.isEmpty_iff.mp none] at mem
      cases mem
    · exact Bool.and_eq_true_iff.mp both
  have each : statedFailure σ.toRelSetting
      { consts := (σ.carriedClause c).2.names, binder := some ((σ.carriedClause c).1,state) }
      .typeInvariant (σ.carriedClause c).2 = none := by
    unfold carriedUnformed at formed
    have empty := Option.toList_eq_nil_iff.mp (List.map_eq_nil_iff.mp formed)
    exact List.findSome?_eq_none_iff.mp empty c mem
  refine RelSubst.statedOver_of_formed rfl (fun B y h => ?_) _ each
  rcases RelSubst.rootTy_binder (q0 := ((σ.carriedClause c).1,state)) rfl h with inside | is | const
  · exact .inl inside
  · exact .inr (.inl is)
  · refine .inr (.inr ⟨?_,?_⟩) <;> rintro rfl
    · rw [Option.isNone_iff_eq_none.mp free.1] at const
      cases const
    · rw [Option.isNone_iff_eq_none.mp free.2] at const
      cases const

/-- Both declarations of every target a call selects agree. -/
theorem declarations_agree (ok : (reader g std).Accepts p) : DeclarationsAgree (reader g std) p := by
  intro caller off t found
  obtain ⟨sig,ty,written,d,read,decl⟩ := declarations ok found
  have fit := declaration_fit ok found read
  unfold declarationFit at fit
  obtain ⟨fit,_⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨fit,close⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨formed,ranges⟩ := Bool.and_eq_true_iff.mp fit
  refine ⟨sig,ty,written,d,read,decl,declaration_agreement ok found read decl formed
    (fun q mem => eq_of_beq (List.all_eq_true.mp ranges q mem)) (fun closes i state some' => ?_)
    (fun _ _ _ kind => ⟨(host_fit ok found read kind).1,(host_fit ok found read kind).2.1⟩)
    (fun _ _ _ kind => (host_fit ok found read kind).2.2.1)⟩
  rw [closes] at close
  exact close_names (by simpa using close) some'

end Kernel.ReadProgram
