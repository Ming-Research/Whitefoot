module

public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.DescribeProof.ReferentVersions.HeaderChoices
public import Whitefoot.DescribeProof.StartedCalls

/-! # Matching temporary and program transfers at a summary input (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions.HeaderOrigins

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
  {src : Source} {f : SourceFn} {hs result : List (SPt × HeaderInfo)} {p : SPt}
  {i : Into σ SPt}

def Matches (a b : Into σ SPt) : Prop :=
  a = b ∨ ∃ e acts h h', a = .header e acts h ∧ b = .header e acts h'

private theorem part_matches {pos : SPos} {part : HeaderPart σ}
    (found : fnHeaderPart prm sp src f hs pos = some part) (mem : (p, i) ∈ part.1) :
    ∃ other, fnHeaderPart prm sp src f result pos = some other ∧
      ∃ j, (p, j) ∈ other.1 ∧ Matches i j := by
  unfold fnHeaderPart headerPartOf at found ⊢
  dsimp only at found ⊢
  split at found
  · rename_i e _ entering _ _ _
    cases opened : Kernel.headerOf prm sp src f pos e.dst (liveEdges prm sp src f) with
    | none => rw [opened] at found; cases found
    | some o =>
      rw [opened] at found
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at found
      cases found
      refine ⟨_, rfl, ?_⟩
      rcases List.mem_append.mp mem with first | last
      · rcases List.mem_cons.mp first with eq | rest
        · cases eq
          exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..),
            .inr ⟨entering.1, entering.2, _, _, rfl, rfl⟩⟩
        · exact ⟨i, List.mem_append_left _ (List.mem_cons_of_mem _ rest), .inl rfl⟩
      · exact ⟨i, List.mem_append_right _ last, .inl rfl⟩
  · cases found

private theorem table_matches {sig : EntrySig σ} (entry : sp.entry f = some sig)
    (mem : (p, i) ∈ (buildFn prm sp src f hs).table) :
    ∃ j, (p, j) ∈ (buildFn prm sp src f result).table ∧ Matches i j := by
  rw [buildFn_table _ _ _ _ hs entry] at mem
  rw [buildFn_table _ _ _ _ result entry]
  simp only [List.mem_append] at mem ⊢
  rcases mem with ((early | pieces) | joined) | exit
  · exact ⟨i, .inl (.inl (.inl early)), .inl rfl⟩
  · obtain ⟨part, member, point⟩ := List.mem_flatMap.mp pieces
    obtain ⟨pos, loop, found⟩ := List.mem_filterMap.mp member
    obtain ⟨other, built, j, taken, same⟩ := part_matches (result := result) found point
    exact ⟨j, .inl (.inl (.inr (List.mem_flatMap.mpr
      ⟨other, List.mem_filterMap.mpr ⟨pos, loop, built⟩, taken⟩))), same⟩
  · exact ⟨i, .inl (.inr joined), .inl rfl⟩
  · exact ⟨i, .inr exit, .inl rfl⟩

def replaceInfo (hs : List (SPt × HeaderInfo)) (x : SPt × Into σ SPt) : SPt × Into σ SPt :=
  (x.1, match x.2 with
    | .header e acts h => .header e acts ((hs.lookup x.1).getD h)
    | i => i)

def temporary (c : FnCode σ) (hs : List (SPt × HeaderInfo)) : SrcCode σ :=
  let table := c.table.map (replaceInfo hs)
  { table, nexts := c.nexts, order := topo table, arrivals := [] }

/-- A successful lookup already supplies every dependency. No claim
about the points missing from the temporary order is needed. -/
private theorem input_made {c : SrcCode σ} (order : c.order = topo c.table)
    (keys : (c.table.map (·.1)).Nodup) {st : State σ}
    (state : stateAt c (fun _ _ => false) p = some st) :
    (p, SymCode.into c p) ∈ c.table ∧
      transfer σ (fun _ _ => false) (stateAt c (fun _ _ => false)) (SymCode.into c p) = some st := by
  obtain ⟨here, deps⟩ := states_fed c _ _ _ state
  obtain ⟨one, sub, splitAt, _⟩ := topo_spec c.table keys
  rw [← order] at one sub splitAt
  obtain ⟨⟨q, a⟩, listed, eq⟩ := List.mem_map.mp (sub p here)
  change q = p at eq
  subst q
  refine ⟨by rw [into_entry keys listed]; exact listed, FormsProof.state_made_at one ?_ state⟩
  intro pre post split_ d hd
  obtain ⟨j, mem, waits⟩ := splitAt pre p post split_
  have known := sub d (deps d hd)
  rw [into_entry keys mem] at hd
  exact (waits d hd).resolve_right (fun no => no known)

theorem paired_input {R : Reader} {src : SourceProgram} {f : SourceFn} {p : SPt}
    {hs : List (SPt × HeaderInfo)} {st : State (R.setting src)}
    (accepts : R.Accepts src) (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (atInput : ((buildFn (R.params src) (R.stateParams src) (R.source src) f []).statesWith hs).lookup p =
      some st) :
    ∃ actual, R.stateAt src p = some actual ∧ ∃ i,
      transfer (R.setting src) (fun _ _ => false)
        (fun q => ((buildFn (R.params src) (R.stateParams src) (R.source src) f []).statesWith hs).lookup q)
        i = some st ∧
      (i = SymCode.into (R.symbolic src) p ∨ ∃ e acts h h',
        i = .header e acts h ∧ SymCode.into (R.symbolic src) p = .header e acts h') := by
  let c := buildFn (R.params src) (R.stateParams src) (R.source src) f []
  obtain ⟨result, sig, entry, table, _⟩ := part_built R src reads f hf
  have keys : ((temporary c hs).table.map (·.1)).Nodup := by
    change ((c.table.map (replaceInfo hs)).map (·.1)).Nodup
    rw [List.map_map]
    exact (fn_nodup (R.params src) (R.stateParams src) (R.source src) f [] entry).1
  obtain ⟨mem, made⟩ := input_made (c := temporary c hs) (p := p) rfl keys (st := st) atInput
  obtain ⟨⟨q, a⟩, old, eq⟩ := List.mem_map.mp (show
    (p, SymCode.into (temporary c hs) p) ∈ c.table.map (replaceInfo hs) from mem)
  have pos : q = p := congrArg Prod.fst eq
  subst q
  obtain ⟨j, inPart, same⟩ := table_matches (result := result) entry old
  have listed : (p, j) ∈ (R.symbolic src).table := by
    rw [symbolic_table]
    refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
    rw [table]
    exact inPart
  obtain ⟨actual, state⟩ := accepted_stated R src accepts reads p (table_listed R src accepts reads _ listed)
  refine ⟨actual, state, _, made, ?_⟩
  have rule : (replaceInfo hs (p, a)).2 = SymCode.into (temporary c hs) p := congrArg Prod.snd eq
  rw [into_entry (table_nodup R src reads) listed, ← rule]
  rcases same with direct | ⟨e, acts, h, h', rfl, rfl⟩
  · subst j
    cases a
    all_goals first | exact .inl rfl | exact .inr ⟨_, _, _, _, rfl, rfl⟩
  · exact .inr ⟨e, acts, _, h', rfl, rfl⟩

/-- Compare the two states in program order. The temporary transfer
supplies states for all join arms, including arms dropped by the final
derivation. The header step gets the two summaries separately. -/
theorem paired_induction {R : Reader} {program : SourceProgram}
    (accepts : R.Accepts program) (reads : R.Reads program) (hf : f ∈ (R.source program).fns)
    (hs : List (SPt × HeaderInfo)) (P : SPt → State (R.setting program) → State (R.setting program) → Prop)
    (step : ∀ p i a b,
      let lookup := fun q =>
        ((buildFn (R.params program) (R.stateParams program) (R.source program) f []).statesWith hs).lookup q
      lookup p = some a → R.stateAt program p = some b →
      transfer (R.setting program) (fun _ _ => false) lookup i = some a →
      transfer (R.setting program) (R.derives program) (R.stateAt program)
        (SymCode.into (R.symbolic program) p) = some b →
      (i = SymCode.into (R.symbolic program) p ∨ ∃ e acts h h',
        i = .header e acts h ∧ SymCode.into (R.symbolic program) p = .header e acts h') →
      (∀ d ∈ i.deps, ∃ t u, lookup d = some t ∧ R.stateAt program d = some u ∧ P d t u) → P p a b) :
    ∀ p a, ((buildFn (R.params program) (R.stateParams program) (R.source program) f []).statesWith hs).lookup p =
      some a → ∃ b, R.stateAt program p = some b ∧ P p a b := by
  let lookup := fun q =>
    ((buildFn (R.params program) (R.stateParams program) (R.source program) f []).statesWith hs).lookup q
  let holds := fun p => ∀ a, lookup p = some a → ∃ b, R.stateAt program p = some b ∧ P p a b
  have order := ordered R program accepts reads
  have all : ∀ (post pre : List SPt), SymCode.order (R.symbolic program) = pre ++ post →
      (∀ p ∈ pre, holds p) → ∀ p ∈ SymCode.order (R.symbolic program), holds p := by
    intro post
    induction post with
    | nil =>
      intro pre eq prior
      rw [eq, List.append_nil]
      exact prior
    | cons p tail ih =>
      intro pre eq prior
      refine ih (pre ++ [p]) (by rw [eq]; simp) ?_
      intro q mem
      rcases List.mem_append.mp mem with early | here
      · exact prior q early
      have equal : q = p := List.mem_singleton.mp here
      subst p
      intro a atInput
      obtain ⟨b, atPoint, i, made, same⟩ := paired_input (hs := hs) accepts reads hf atInput
      have final := FormsProof.state_made (derives := R.derives program) (p := q) order atPoint
      refine ⟨b, atPoint, step _ _ _ _ atInput atPoint made final same ?_⟩
      intro d dep
      obtain ⟨t, atDep⟩ := transfer_inputs made d dep
      have old : d ∈ (SymCode.into (R.symbolic program) q).deps := by
        rcases same with direct | ⟨e, acts, h, h', first, second⟩
        · rw [← direct]; exact dep
        rw [first] at dep
        rw [second]
        exact dep
      obtain ⟨u, found, ok⟩ := prior d (order.2.1 pre q tail eq d old) t atDep
      exact ⟨t, u, atDep, found, ok⟩
  intro p a atInput
  obtain ⟨b, atPoint, _⟩ := paired_input (hs := hs) accepts reads hf atInput
  have here := (states_fed (R.symbolic program) (R.derives program) p b atPoint).1
  exact all _ [] rfl (by simp) p here a atInput

end Kernel.ReferentVersions.HeaderOrigins
