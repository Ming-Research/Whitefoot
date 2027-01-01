module

public import Whitefoot.SiteStates

/-! # A site's parameters with the separation certificates of the source

`siteStateParams` gives no loop a separation certificate, since the member's
judgment is asked at two iterations by itself (`CertifiedAt.judge`). The
reading of a program's states (`StateReading`) wants each certificate the
source writes, so in a program with one those parameters do not read the
source. `siteSourceParams` are the same parameters with the certificates in.

The certificates decide what an arrival at a header reads of the store and
nothing else: `settledFn_separation` shows that the two parameters give one
function the same points, edges and headers. What is proved with the
parameters that read the source thus speaks of the edges of `soloCode`. -/

@[expose] public section

namespace Kernel

section Any

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {g : SourceFn → SPos → Option SeparationCertificate}

/-- The parameters with other separation certificates. -/
def SourceStateParams.withSeparation (sp : SourceStateParams σ)
    (g : SourceFn → SPos → Option SeparationCertificate) : SourceStateParams σ :=
  { sp with separation := g }

namespace Separation

theorem entry_eq : (sp.withSeparation g).entry = sp.entry := rfl
theorem declared_eq : (sp.withSeparation g).declared = sp.declared := rfl
theorem litTy_eq : (sp.withSeparation g).litTy = sp.litTy := rfl
theorem exprTy_eq : (sp.withSeparation g).exprTy = sp.exprTy := rfl
theorem refOf_eq : (sp.withSeparation g).refOf = sp.refOf := rfl
theorem stateOf_eq : (sp.withSeparation g).stateOf = sp.stateOf := rfl
theorem headerInvariants_eq : (sp.withSeparation g).headerInvariants = sp.headerInvariants := rfl
theorem localInvariant_eq : (sp.withSeparation g).localInvariant = sp.localInvariant := rfl

theorem exprActs_eq : exprActs prm (sp.withSeparation g) = exprActs prm sp := by
  funext src rd truth fuel name e
  unfold exprActs
  rw [declared_eq]

theorem declaredCall_eq : declaredCall? prm (sp.withSeparation g) = declaredCall? prm sp := by
  funext src caller e
  unfold declaredCall?
  rw [declared_eq]

theorem declaredTail_eq : declaredTail? prm (sp.withSeparation g) = declaredTail? prm sp := by
  funext src f e
  unfold declaredTail?
  rw [declared_eq]

theorem listResults_eq : listResults prm (sp.withSeparation g) = listResults prm sp := by
  funext src caller e
  unfold listResults
  rw [declared_eq]

theorem startCall_eq : startCall prm (sp.withSeparation g) = startCall prm sp := by
  funext src caller rd fuel e launch result site
  unfold startCall
  rw [declared_eq]

theorem listedValues_eq : listedValues prm (sp.withSeparation g) = listedValues prm sp := by
  funext src caller pos scope es
  unfold listedValues
  rw [declaredCall_eq]

theorem guardReadsAt_eq : guardReadsAt (sp.withSeparation g) = guardReadsAt sp := by
  funext f pos s rd
  unfold guardReadsAt
  rw [exprTy_eq]

theorem stateBinds_eq : stateBinds (sp.withSeparation g) = stateBinds sp := by
  funext rd nm xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨target, x, binder⟩, i⟩ := x
    simp only [stateBinds, ih, refOf_eq, stateOf_eq]

theorem stmtEdges_eq : stmtEdges prm (sp.withSeparation g) = stmtEdges prm sp := by
  funext src f pt s rd fuel
  unfold stmtEdges
  rw [declared_eq, litTy_eq, refOf_eq, declaredCall_eq, declaredTail_eq, startCall_eq, listResults_eq, exprActs_eq,
    listedValues_eq, guardReadsAt_eq, stateBinds_eq]

theorem listEdges_eq : listEdges prm (sp.withSeparation g) = listEdges prm sp := by
  funext src f pt rd fuel es i second
  unfold listEdges
  rw [declaredCall_eq, exprActs_eq]

theorem symEdgesOf_eq : symEdgesOf prm (sp.withSeparation g) = symEdgesOf prm sp := by
  funext src f pt
  unfold symEdgesOf
  rw [litTy_eq, exprTy_eq, listEdges_eq, stmtEdges_eq]

theorem fnEdges_eq : fnEdges prm (sp.withSeparation g) = fnEdges prm sp := by
  funext src f
  unfold fnEdges
  rw [symEdgesOf_eq]

theorem referentRoots_eq : referentRoots (sp.withSeparation g) = referentRoots sp := by
  funext f q
  unfold referentRoots
  rw [exprTy_eq]

theorem headerOf_eq : headerOf prm (sp.withSeparation g) = headerOf prm sp := by
  funext src f q head edges
  unfold headerOf
  rw [referentRoots_eq, headerInvariants_eq]

theorem headerPartOf_eq : headerPartOf prm (sp.withSeparation g) = headerPartOf prm sp := by
  funext src f settled edges chains q
  unfold headerPartOf
  rw [localInvariant_eq, headerOf_eq]

theorem buildFn_eq (f : SourceFn) (settled : List (SPt × HeaderInfo)) :
    ∃ arrivals, buildFn prm (sp.withSeparation g) src f settled =
      { buildFn prm sp src f settled with arrivals } := by
  unfold buildFn
  rw [entry_eq, localInvariant_eq, fnEdges_eq, headerPartOf_eq]
  cases sp.entry f with
  | none => exact ⟨[], rfl⟩
  | some sig => exact ⟨_, rfl⟩

set_option smartUnfolding false in
/-- Settling the headers reads the points and the edges, not the arrivals. -/
theorem settle_eq (c : FnCode σ) (arrivals : List ((SourcePt × SourcePt) × List (Arrive σ))) : FnCode.settle { c with arrivals } = c.settle := rfl

end Separation

open Separation in
/-- **The certificates change no edge.** They change what the arrivals list
alone. -/
theorem settledFn_separation (steps : Nat) (f : SourceFn) :
    ∃ arrivals, settledFn prm (sp.withSeparation g) src steps f = { settledFn prm sp src steps f with arrivals } := by
  obtain ⟨arrivals, first⟩ := buildFn_eq (prm := prm) (sp := sp) (src := src) (g := g) f []
  unfold settledFn
  dsimp only
  rw [first, settle_eq]
  dsimp only
  split
  · exact ⟨arrivals, rfl⟩
  · cases (buildFn prm sp src f).settle steps with
    | none => exact ⟨arrivals, rfl⟩
    | some hs => exact buildFn_eq f hs

theorem separationNameTy_eq : separationNameTy src prm (sp.withSeparation g) = separationNameTy src prm sp := rfl

end Any

/-! ## The parameters that read the source -/

/-- `siteStateParams` with the certificate each loop writes, its measures read
by the types of the names in scope there (`SeparationsRead`). -/
def siteSourceParams (src : Source) (prm : RowParams := secondCaseParams) : SourceStateParams (siteStateSetting src) :=
  let base := siteStateParams src prm
  base.withSeparation fun f pos => (stmtAt f.body pos).bind fun s =>
    ((s.stmt.kids.find? (·.prod == "apart_clause")).bind RelRead.apartClause).map fun c =>
      c.measures (siteStateSetting src).toRelSetting (separationNameTy src prm base f pos s c)

/-- They give each function the points, the edges and the headers of `siteSym`. -/
theorem siteSym_source (prm : RowParams) (src : Source) (f : SourceFn) :
    let c := settledFn prm (siteSourceParams src prm) src (stepBound f) f
    c.table = (siteSym prm src f).table ∧ c.nexts = (siteSym prm src f).nexts ∧
      c.starts = (siteSym prm src f).starts := by
  obtain ⟨_, same⟩ := settledFn_separation (prm := prm) (sp := siteStateParams src prm) (src := src)
    (g := (siteSourceParams src prm).separation) (stepBound f) f
  have eq : siteSourceParams src prm = (siteStateParams src prm).withSeparation (siteSourceParams src prm).separation := rfl
  rw [eq]
  dsimp only
  rw [same]
  exact ⟨rfl, rfl, rfl⟩

/-- The certificates of these parameters are read once each written one is. -/
theorem separationsRead {prm : RowParams} {src : Source}
    (written : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, ∀ n ∈ x.2.stmt.kids, n.prod = "apart_clause" →
      (RelRead.apartClause n).isSome = true) : SeparationsRead src prm (siteSourceParams src prm) := by
  intro f hf q hq
  have at_ : stmtAt f.body q.1 = some q.2 := by
    obtain ⟨pos, _, h⟩ := List.mem_filterMap.mp hq
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ht
  have read : (siteSourceParams src prm).separation f q.1 =
      (q.2.stmt.kids.find? (·.prod == "apart_clause")).bind fun n => (RelRead.apartClause n).map fun c =>
        c.measures (siteStateSetting src).toRelSetting
          (separationNameTy src prm (siteSourceParams src prm) f q.1 q.2 c) := by
    change ((stmtAt f.body q.1).bind fun s =>
      ((s.stmt.kids.find? (·.prod == "apart_clause")).bind RelRead.apartClause).map fun c =>
        c.measures (siteStateSetting src).toRelSetting
          (separationNameTy src prm (siteStateParams src prm) f q.1 s c)) = _
    rw [at_, Option.bind_some]
    cases q.2.stmt.kids.find? (·.prod == "apart_clause") <;> rfl
  rw [read]
  split
  · rename_i n hn
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (written f hf q hq n (List.mem_of_find?_eq_some hn)
      (eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == "apart_clause") hn)))
    exact ⟨c, hc, by rw [hn]; simp [hc]⟩
  · rename_i hn
    rw [hn]
    rfl

/-- **What a member's evaluation reads of the source.** It is a premise about
the site setting and the source, of no run (#2448). -/
abbrev SiteReads (src : Source) (prm : RowParams) (bound : List (String × Owned)) : Prop :=
  StateReading src prm (siteSourceParams src prm) bound

#print axioms settledFn_separation
#print axioms siteSym_source
#print axioms separationsRead

end Kernel
