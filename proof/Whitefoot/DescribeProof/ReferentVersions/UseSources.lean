module

public import Whitefoot.DescribeProof.LedCode
public import Whitefoot.DescribeProof.CalleeEnds.EntryRecord
public import Whitefoot.DescribeProof.ReferentVersions.Remaining

/-! # Recovering a direct use from the listed transfer (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.KnownReferents StateProof

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {p : SPt}
  {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
  {r : String} {d : FormalReads}

/-- The use can still be in the future. Only its symbolic prefix is
needed to identify the parameter. The chain of copies ends at a source
destination even if the immediate holder was a local. -/
theorem direct_source (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (member : fn ∈ (R.source src).fns) (name : p.fn = fn.name)
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (formal : (st.applyAll pre).formal? r = some d) :
    d.parameter ∈ fn.params ∧ KnownReferents.Walks (sourceFixes (R.params src) (R.source src) (R.stateParams src) fn) (pre ++ post) ∧
    ∀ act ∈ post, ∀ path, act.place? = some ⟨.root r, path⟩ →
      SourceDestination R src p r := by
  obtain ⟨⟨wf, good⟩, walk⟩ := walked_along (G := sourceFixes (R.params src) (R.source src) (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) member p st _ pre post listed name rfl
  rw [formal_known wf, good.known] at formal
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws member
  obtain ⟨param, root⟩ := KnownReferents.known_param reads member entry (RootTypes.entry_formed placed entry)
    (r, d) (mem_of_lookup _ formal)
  refine ⟨param, walk, ?_⟩
  intro act mem path use
  have sources := LedAlike.transfer_sources reads laws member listed name
  have inside := List.mem_append_right pre mem
  have direct : act.writes = false := by
    have names := walks_names walk act inside
    cases act with
    | write =>
      cases use
      exact False.elim ((show _ ∧ _ from names).1 d.parameter root)
    | through => cases use
    | _ => rfl
  obtain ⟨_, points⟩ := (sources act inside r path use d.parameter param root).1 (.inr direct)
  exact ⟨fn, member, name, (KnownReferents.origin points).2⟩

/-- Check a single selected through-write. The filter equation in
ActTaken rules out any other selected target, including at a fresh batch. -/
theorem spare_selected {σ : StateSetting} {S : State σ} {v : SValuation} {a b : ArrivalAt σ}
    {ref ver x : String} {path : SPath} {wk : WriteKind} {q : Place} {h : Held}
    (taken : ActTaken σ S v a b (.through ref path wk ver))
    (safe : ∃ t ∈ S.targetsOf S.nodes.length ref, t.selected v (evalAll σ v S) = true ∧
      ∃ z, throughPlace σ S v a.store ref t path = some z ∧
        q ≠ z ∧ h.endedBy (wk.event z) = false) :
    SparesBinding S a b v x q h (.through ref path wk ver) := by
  obtain ⟨one, _, _, _, _, only, _⟩ := taken
  have unique : ∀ t ∈ S.targetsOf S.nodes.length ref, t.selected v (evalAll σ v S) = true → t = one := by
    intro t mem selected
    apply List.mem_singleton.mp
    rw [← only]
    exact List.mem_filter.mpr ⟨mem, selected⟩
  obtain ⟨t, mem, selected, z, found, spared⟩ := safe
  intro other member active dest atDest
  rw [unique t mem selected] at found
  rw [unique other member active] at atDest
  cases Option.some.inj (found.symm.trans atDest)
  exact spared

/-- A leave in the prefix can affect the support of a reference but
cannot itself remove the parameter binding. -/
theorem spare_leave {a b : ArrivalAt (R.setting src)} {v : SValuation} {q : Place} {h : Held}
    {x : String} (param : d.parameter ∈ fn.params)
    (walk : KnownReferents.Walks (sourceFixes (R.params src) (R.source src) (R.stateParams src) fn) (pre ++ post))
    (mem : Act.leave x ∈ pre) (safe : h.endedBy (.scopeEnd (a.leaving x)) = false) :
    SparesBinding st a b v d.parameter q h (.leave x) := by
  refine ⟨?_, safe⟩
  intro eq
  exact (walk.spares _ (List.mem_append_left _ mem)).2 d.parameter (.inl param) (by rw [eq])

/-- At both kinds of edge origin the source alone fixes the holder of
a direct use including a bare root. No valuation of the suffix is used. -/
theorem fixed_direct (covered : RunsCovered) (formed : AcceptedCodeFormed) :
    EveryDescribed fun R src _ _ m prior =>
      ∀ s f st a inputs, EdgeFrom R src m prior s f st a inputs →
      ∀ pre post : List (Act (R.setting src)),
      (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
      ∀ act ∈ post, ∀ r path, act.place? = some ⟨.root r, path⟩ →
      ∀ d, (st.applyAll pre).formal? r = some d →
        SourceDestination R src (SPt.of f.point) r ∧ FixedUse (R := R) (src := src) st pre r d := by
  intro reader w permits prog env start received h free m prior so s f initial a inputs edge
    before after listed act mem root path use desc formal
  have origin : Origin reader prog m prior s f.readAct (SPt.of f.point) initial a inputs :=
    .inr ⟨f, rfl, rfl, edge⟩
  obtain ⟨g, member, name, _⟩ := origin_row h covered free so origin
  have dest := (direct_source h.accepts h.reads h.laws member name listed formal).2.2 act mem path use
  have know := FormalsApart.runsKnown covered formed h.static
  exact ⟨dest, (dest.use know h.accepts listed formal).fixed know h.accepts listed formal⟩

end Kernel.ReferentVersions
