module

public import Whitefoot.DescribeProof.ReferentVersions.ArgumentCuts
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows
public import Whitefoot.DescribeProof.Forms.EdgeRoots

/-! # Reading the declared writes at loop entry (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {body : Body R.BodyTy} {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {st : State (R.setting src)} {r : String} {d : FormalReads}
    {decl : Tree} {tokens : List String}

/-- The entering transfer and the signature that gives the parameter. -/
theorem header_formal (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d) :
    (e, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) ∧
    ∃ sig, (R.stateParams src).entry g = some sig ∧ sig.fn = g.name ∧
      ∃ x ty rty, (x, ty, true) ∈ sig.params ∧ (R.setting src).referent ty = some rty ∧
        d = formalReads (R.setting src) sig x := by
  have listed : (e, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    have state : (statesOf (R.symbolic src) (R.derives src)).lookup e = some st := entry
    rw [List.append_nil, ← state]
    exact DescribeProof.Formed.listed_transfer _ _ (.inl ⟨(q, .header e acts h),
      DescribeProof.into_mem into (fun _ _ eq => by cases eq), List.mem_singleton.2 rfl⟩)
  obtain ⟨wf, known⟩ := known_along_static H hg listed name
  have lookup := formal
  rw [KnownReferents.formal_known wf, known] at lookup
  have member := StateProof.mem_of_lookup _ lookup
  obtain ⟨sig, initial, named, _⟩ := H.reads.entry g hg
  have formed := EntryRows.entry_formed H.accepts H.reads hg initial
  have here : knownOf R src g = (entryRoots (R.setting src) sig).known :=
    (KnownReferents.source_entry H.reads hg initial).known
  rw [here] at member
  exact ⟨listed, sig, initial, named, EntryArguments.known_param formed member⟩

/-- The entry transfer identifies the formal by the function signature.
The writing statement itself need not have a symbolic edge. Keep the
region with its original tokens, including any offsets. -/
theorem FnRow.header_region
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (mem : decl ∈ (R.source src).decls) (kind : decl.prod = "fn_decl") (fn : readFn decl = g)
    (written : (d.parameter, tokens) ∈ writtenEffects decl "writes") :
    ∃ region ∈ d.writes, region.rowTokens = some tokens ∧
      ∃ b ∈ body.row, b.cat = .writes ∧ b.path.param = d.parameter ∧
        (d.mode.isSome = true → b.path.steps = [] ∨
          ∃ m rest, region.region (fun _ => some 0) = .measure m :: rest) := by
  letI := R.bodyTypes src
  obtain ⟨listed, sig, initial, named, x, xty, ty, param, referent, rfl⟩ :=
    header_formal H hg name into entry formal
  obtain ⟨i, j, f, b, n, o, node, code, view, same⟩ := row
  obtain ⟨_, _, regions⟩ := H.entries (entryOf g) sig
    (List.mem_filterMap.2 ⟨g, hg, by simp only [initial, Option.map_some]⟩) i j node body f b n o code view
    x xty ty param referent (H.ends e st acts [] listed r _ formal)
  have rows := H.reads.rows.writes decl mem kind
  rw [fn, ← named] at rows
  have hit : (x, some tokens) ∈ ((R.setting src).rowWrites sig.fn).map
      (fun w => (w.1, w.2.rowTokens)) := by
    rw [rows]
    exact List.mem_map.mpr ⟨(x, tokens), written, rfl⟩
  obtain ⟨⟨y, region⟩, found, eq⟩ := List.mem_map.mp hit
  change (y, region.rowTokens) = (x, some tokens) at eq
  obtain ⟨key, spelling⟩ := Prod.mk.inj eq
  subst y
  have part : region ∈ (formalReads (R.setting src) sig x).writes := by
    refine List.mem_filterMap.mpr ⟨(x, region), found, ?_⟩
    simp
  obtain ⟨cut, hc, cat, root, projected, _⟩ := signature_written same regions part
  exact ⟨region, part, spelling, cut, hc, cat, root, projected⟩

/-- The declaration supplies a write even if no value reaches its path. -/
theorem FnRow.header_declaration
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (mem : decl ∈ (R.source src).decls) (kind : decl.prod = "fn_decl") (fn : readFn decl = g)
    (written : (d.parameter, tokens) ∈ writtenEffects decl "writes") :
    ∃ region ∈ d.writes, region.rowTokens = some tokens ∧
      ∃ b ∈ body.row, b.cat = .writes ∧ b.path.param = d.parameter := by
  obtain ⟨region, part, spelling, cut, hc, cat, root, _⟩ :=
    row.header_region H hg name into entry formal mem kind fn written
  exact ⟨region, part, spelling, cut, hc, cat, root⟩

/-- A structural write identifies a specific region at the loop entry,
even when its target disappears from the final symbolic join. -/
theorem FnRow.contribution_region
    {path : CodePath}
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (root : path.root = .refParam d.parameter)
    (source : ∀ i j f b n o, w.nodeOf.node (entryOf g) = some (i, j) →
      (R.bodies src)[i]? = some body →
      viewAt (R.functions src) (R.nodeStates src) w.views i j = some (f, b, n, o) →
      ∃ k < b.nodes.length, (⟨true, path⟩ : PathAccess) ∈ nodeContributes (R.functions src) b k) :
    ∃ region ∈ d.writes, ∃ steps, writtenAs region steps = true ∧ staticSteps steps <+: staticSteps path.steps := by
  letI := R.bodyTypes src
  obtain ⟨i, j, f, b, n, o, node, code, view, _⟩ := row
  obtain ⟨k, bound, member⟩ := source i j f b n o node code view
  obtain ⟨hf, hb, _⟩ := ViewsProof.viewAt_some view
  have eff := (ViewsProof.accepted_function H.accepts.calls (ViewsProof.fn_name hf).1 hb).2.2
  obtain ⟨cut, mem, write, key, pre⟩ := contribution_entry eff bound member root
  obtain ⟨region, rowMem, written⟩ := boundary_region H hg node view mem write
  obtain ⟨_, sig, _, named, x, _, _, _, _, rfl⟩ := header_formal H hg name into entry formal
  have kept : staticSteps cut.steps <+: staticSteps path.steps := by
    have full : staticSteps cut.steps <+: staticSteps (b.rowSteps k ⟨true, path⟩) :=
      ViewsProof.takeWhile_prefix RStep.isStatic pre
    rw [ViewsProof.row_static] at full
    exact full
  refine ⟨region, ?_, cut.steps, written, kept⟩
  change cut.root = x at key
  rw [key, ← named] at rowMem
  exact List.mem_filterMap.mpr ⟨_, rowMem, by simp⟩

end Kernel.ReferentVersions
