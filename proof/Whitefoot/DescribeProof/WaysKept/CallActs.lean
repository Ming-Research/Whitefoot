import Whitefoot.DescribeProof.ClauseReads.RootsCounter

/-!
# The acts before a call evaluate its arguments (#2136)

A call's continuation starts from the state after the acts that evaluate its
arguments, which read values and move values out and do nothing else to the
store (`Operands`). `stmtEdges_read` says so of each edge of a statement's row
that makes a call, and `call_operands` of each continuation the symbolic code
has.
-/

namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {pt : SourcePt} {rd : ActReads σ} {acts : List (Act σ)} {info : CallInfo σ} {result site : String}

/-- The acts of each edge that makes a call are its arguments' evaluation. -/
def CallsRead (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, ∀ c, e.call = some c → Operands e.acts

theorem reads_nil : CallsRead ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem reads_both {xs ys : List (SymEdge σ)} (h : CallsRead xs) (h' : CallsRead ys) : CallsRead (xs ++ ys) :=
  fun e he => (List.mem_append.1 he).elim (h e) (h' e)

theorem reads_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (each : ∀ x, CallsRead (F x)) :
    CallsRead (l.flatMap F) := fun e he => by
  obtain ⟨x, _, he⟩ := List.mem_flatMap.1 he
  exact each x e he

theorem reads_map {es : List (SymEdge σ)} (F : SymEdge σ → SymEdge σ) (same : ∀ e, (F e).call = e.call ∧ (F e).acts = e.acts)
    (h : CallsRead es) : CallsRead (es.map F) := fun e he c called => by
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  rw [(same e0).2]
  exact h e0 he0 c ((same e0).1.symm.trans called)

theorem made_reads {established : List String} {k : Nat} {q : Option Arrival} {call : Option (SymCall σ)}
    {owns : List (String × String)} (h : ∀ c, call = some c → Operands acts) :
    CallsRead (mkEdge f pt established k q acts call owns) := by
  intro e he c called
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
  cases call with
  | none =>
    have called : (none : Option (SymCall σ)) = some c := called
    cases called
  | some c' => exact h c' rfl

/-! ## What a call is given -/

theorem info_operands {value : String → Tree → Option (List (Act σ) × String)}
    (each : ∀ name a, Gives (value name a) fun x => Operands x.1) {dc : DeclaredCall σ} {nm : String → String}
    (h : callInfoBy value dc nm result site = some (acts, info)) : Operands acts := by
  unfold callInfoBy at h
  obtain ⟨parts, made, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  have all := gives_mapM (P := fun y : String × List (Act σ) × String × Bool => Operands y.2.1) dc.args
    (fun x _ => gives_bind (gives_any _) fun _ _ => gives_bind (each _ _) fun _ h' => gives_some h') parts made
  exact operands_flat all

theorem given_operands {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : Operands acts :=
  info_operands (fun name a => (walks_operands rd fuel).atom name a) h

theorem update_operands {fuel : Nat} {dc : DeclaredCall σ} {u : UpdateCall} {nm : String → String} {ver : String}
    {put : Act σ} (h : updateActs rd fuel dc u nm result site ver = some (acts, info, put)) : Operands acts := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  have given : ∀ {take : Act σ} (old : String), operand take = true → ∀ name a,
      Gives (if name == old then some (as ++ [take], old) else atomActs rd name fuel a) fun x => Operands x.1 := by
    intro take old still name a
    split
    · exact gives_some (operands_append ((walks_operands rd fuel).place _ _ _ hp) (operands_one still))
    · exact (walks_operands rd fuel).atom _ _
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨take, put'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases made
  all_goals
    obtain ⟨⟨acts', info'⟩, called, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact info_operands (given _ rfl) called

/-! ## The edges of a point -/

set_option maxHeartbeats 4000000 in
theorem stmtEdges_read (s : Tree) (fuel : Nat) : CallsRead (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  have hEdge : ∀ (k : Nat) q acts owns, CallsRead (edge k q acts none owns) :=
    fun _ _ _ _ => made_reads fun _ h => by cases h
  have hJoin : ∀ (k : Nat) q call owns, CallsRead (edge k q [] (some call) owns) :=
    fun _ _ _ _ => made_reads fun _ _ => operands_nil
  have hUpdate : ∀ (k : Nat) q dc u acts info put owns,
      updateActs rd fuel dc u nm (nm0 "result") (nm0 "call") (nm "written") = some (acts, info, put) →
      CallsRead (edge k q acts (some { info, after := [put] }) owns) :=
    fun _ _ _ _ _ _ _ _ h => made_reads fun _ _ => update_operands h
  have hWith : ∀ est (k : Nat) q dc after holder, CallsRead (callEdgeWith est k q dc after holder) := by
    intro est k q dc after holder
    simp only [callEdgeWith]
    split
    · next made => exact made_reads fun _ _ => given_operands made
    · exact reads_nil
  have hCall : ∀ (k : Nat) q dc after holder, CallsRead (callEdge k q dc after holder) := hWith []
  have hBranches : ∀ acts c, CallsRead (branches acts c) := fun _ _ => reads_both (hEdge _ _ _ _) (hEdge _ _ _ _)
  have hArms : ∀ acts after v m, CallsRead (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact reads_flat fun ⟨⟨_, _⟩, _⟩ => made_reads fun _ h => by cases h
  have hEnding : ∀ (k : Nat) acts call, (∀ c, call = some c → Operands acts) → CallsRead (ending k acts call) := by
    intro k acts call h e he c called
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    exact h c called
  have hReturning : ∀ (k : Nat) acts, CallsRead (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _ fun _ h => by cases h
    · exact reads_flat fun ⟨_, _⟩ => hEdge _ _ _ _
  have hReturningCall : ∀ (k : Nat) dc after holder, CallsRead (returningCall k dc after holder) := by
    intro k dc after holder
    simp only [returningCall]
    split
    · split
      · next made => exact hEnding _ _ _ fun _ _ => given_operands made
      · exact reads_nil
    · exact reads_flat fun ⟨_, _⟩ => hCall _ _ _ _ _
  have hObject : ∀ q e name holder after, CallsRead (objectEdge q e name holder after) := by
    intro q e name holder after
    simp only [objectEdge]
    split
    · split
      · exact reads_map _ (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _)
      · exact reads_nil
    · exact reads_nil
  have hStart : ∀ q e, CallsRead (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact reads_map _ (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _)
    · exact reads_nil
  have hApart : ∀ es, apart = some es → CallsRead es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact reads_nil
        | exact hEdge _ _ _ _
        | split
        | (dsimp only)
    · cases h
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding
  split
  · exact hEdge _ _ _ _
  generalize (testKind? s).getD s.prod = d
  generalize pt.phase = phase
  split
  all_goals
    with_reducible repeat' first
      | exact reads_nil
      | exact hBranches _ _
      | exact hArms _ _ _ _
      | (refine reads_flat fun _ => hWith _ _ _ _ _ _)
      | exact hEnding _ _ _ fun _ h => by cases h
      | exact hReturning _ _
      | exact hReturningCall _ _ _ _
      | exact hEdge _ _ _ _
      | exact hUpdate _ _ _ _ _ _ _ _ (by assumption)
      | exact hJoin _ _ _ _
      | exact hCall _ _ _ _ _
      | exact hObject _ _ _ _ _
      | exact hStart _ _
      | exact hApart _ rfl
      | exact hApart _ (by assumption)
      | (refine reads_both ?_ ?_)
      | split
      | (dsimp only)

theorem listEdges_read (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    CallsRead (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, CallsRead (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · exact reads_map _ (fun _ => ⟨rfl, rfl⟩) (made_reads fun _ h => by cases h)
      · exact reads_nil
    · exact reads_nil
    · split
      · exact made_reads fun _ h => by cases h
      · exact reads_nil
  split
  · exact reads_nil
  · split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact made_reads fun _ h => by cases h
        · exact reads_nil

theorem symEdges_read : CallsRead (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact reads_nil
  · dsimp only
    split
    · exact listEdges_read _ _ _ _
    · split
      · exact stmtEdges_read _ _
      · split
        · split
          · intro e he c called
            cases List.mem_singleton.1 he
            cases called
          · exact reads_nil
        · split
          · intro e he c called
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
            cases at_ : e0.call with
            | none =>
              rw [at_] at called
              dsimp only at called
              rw [at_] at called
              cases called
            | some c0 =>
              have := stmtEdges_read _ _ e0 he0 c0 at_
              dsimp only
              exact this
          · exact stmtEdges_read _ _

/-! ## The continuations of the code -/

/-- A continuation on an edge's walk is that of its call. -/
theorem chain_call {inv : SPos → Option LocalInvariant} {e : SymEdge σ} {y p : SPt} {before after : List (Act σ)}
    (mem : (y, .continuation p before info after) ∈ (chainOf f inv e).2.1) :
    ∃ c, e.call = some c ∧ before = e.acts := by
  unfold chainOf at mem
  cases called : e.call with
  | none =>
    rw [called] at mem
    rcases chain_kinds f inv _ _ _ _ _ _ _ mem with h | ⟨_, _, _, _, eq⟩
    · cases h
    · cases eq
  | some c =>
    rw [called] at mem
    rcases chain_kinds f inv _ _ _ _ _ _ _ mem with h | ⟨_, _, _, _, eq⟩
    · cases List.mem_singleton.1 h
      exact ⟨c, rfl, rfl⟩
    · cases eq

theorem table_operands {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {y p : SPt} {before after : List (Act σ)}
    (mem : (y, .continuation p before info after) ∈ (buildFn prm sp src f settled).table) : Operands before := by
  have edge : ∀ {e : SymEdge σ}, e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f) → ∀ {c}, e.call = some c →
      Operands e.acts := by
    intro e he c called
    obtain ⟨pt, _, he⟩ := List.mem_flatMap.1 he
    exact symEdges_read e he c called
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | ⟨e, he, mem⟩ | ⟨q, part, hq, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, he, ⟨_, c, _, called, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f)
      { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2
      ({ fn := f.name, pos := [], tag := "entry" }, []) _ mem
    cases eq
  · cases eq
  · obtain ⟨c, called, rfl⟩ := chain_call mem
    exact edge (live_edge he).1 called
  · obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · cases eq
    exact edge (exit_edge he).1 called
  · cases eq

/-- The acts before each call of the code only read values and move values
out. -/
theorem call_operands {R : Reader} {src : SourceProgram} (reads : R.Reads src) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) : Operands before := by
  have mem := into_listed reads into fun eq => by cases eq
  rw [symbolic_table] at mem
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [table] at mem
  exact table_operands entry mem

end Kernel.WaysKept
