module

public import Whitefoot.DescribeProof.ReferentVersions.HeaderOrigins
public import Whitefoot.DescribeProof.KnownReferents.Places

/-! # Writes from statements with no symbolic edge (#2263)

A partial change attributed to a statement with no edge has a source
place. In particular, neither an unresolved place nor a call contribution
can supply a partial change at such a position.
-/

@[expose] public section


namespace Kernel.ReferentVersions.HeaderOrigins

open DescribeProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {pos q : SPos} {head : SourcePt}
  {edges : List (SymEdge σ)} {r : String} {p : Tree} {path : SPath}

/-- Retain the assignment or the exact exchange operand. -/
def Destination (prm : RowParams) (src : Source) (s p : Tree) : Prop :=
  (s.prod = "set_stmt" ∧ s.kids.find? (·.prod == "place") = some p) ∨
    ∃ e ∈ rowExprs s, ∃ ck a b, e.kids = [.node "call" ck] ∧
      resolveCall prm src (.node "call" ck) = .exchange ∧ exchangedPlaces ck = some (a, b) ∧
      (p = a ∨ p = b)

theorem statement_place (hit : some (r, path) ∈ stmtWrites prm src f pos) :
    ∃ s, stmtAt f.body pos = some s ∧ ∃ p, Destination prm src s.stmt p ∧
      writtenPlace f pos p = some (r, path) := by
  unfold stmtWrites at hit
  cases found : stmtAt f.body pos with
  | none => rw [found] at hit; cases hit
  | some s =>
    rw [found] at hit
    refine ⟨s, rfl, ?_⟩
    simp only [Option.map_some] at hit
    rcases List.mem_append.mp hit with assigned | exchanged
    · obtain ⟨p, mem, eq⟩ := List.mem_map.mp assigned
      split at mem
      · rename_i kind
        exact ⟨p, .inl ⟨eq_of_beq kind, Option.mem_toList.mp mem⟩, eq⟩
      · cases mem
    obtain ⟨e, mem, expr⟩ := List.mem_flatMap.mp exchanged
    split at expr
    · rename_i ck kids
      split at expr
      · rename_i a b call pair
        rcases List.mem_cons.mp expr with first | second
        · exact ⟨a, .inr ⟨e, mem, ck, a, b, kids, call, pair, .inl rfl⟩, first.symm⟩
        · exact ⟨b, .inr ⟨e, mem, ck, a, b, kids, call, pair, .inr rfl⟩,
            (List.mem_singleton.mp second).symm⟩
      · cases List.mem_singleton.mp expr
      · cases expr
    · cases expr

/-- Even without a transfer, a known write rooted at a formal referent
must dereference a stable source binding. Its prefix is the one found
by following that binding, including any earlier projections. -/
theorem formal_place (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
    (hit : writtenPlace f pos p = some (referentName r, path)) :
    ∃ x step rest base place tail,
      p.kids = .node "pbase" [.leaf x] :: step :: rest ∧
      (scopeAt f pos).lookup x.text = some base ∧ isReferentStep step = true ∧
      KnownReferents.Stable f base ∧ referentPlaceAt f pos base = some place ∧
      place.root = referentName r ∧ wildPath rest = some tail ∧ place.path ++ tail = path := by
  unfold writtenPlace at hit
  split at hit
  · rename_i x steps kids
    obtain ⟨base, named, hit⟩ := Option.bind_eq_some_iff.mp hit
    have apart := KnownReferents.scope_apart reads hf named r
    cases steps with
    | nil =>
      have eq : (base, ([] : SPath)) = (referentName r, path) := Option.some.inj hit
      exact False.elim (apart (congrArg Prod.fst eq))
    | cons step rest =>
      dsimp only at hit
      split at hit
      · rename_i through
        obtain ⟨place, found, hit⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨tail, suffix, eq⟩ := Option.bind_eq_some_iff.mp hit
        have parts : (place.root, place.path ++ tail) = (referentName r, path) := Option.some.inj eq
        have stable := found
        unfold referentPlaceAt referentWithin at stable
        refine ⟨x, step, rest, base, place, tail, kids, named, through, ?_, found,
          (Prod.mk.inj parts).1, suffix, (Prod.mk.inj parts).2⟩
        simpa [KnownReferents.Stable] using (RootTypes.guarded stable).1
      · obtain ⟨tail, _, eq⟩ := Option.bind_eq_some_iff.mp hit
        have parts : (base, tail) = (referentName r, path) := Option.some.inj eq
        exact False.elim (apart (Prod.mk.inj parts).1)
  · cases hit

/-- Contribution of one position, before merging it with other positions
in the loop. -/
def atPosition (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos)
    (body : List (SymEdge σ)) (back : List SourcePt) : List (HeaderWrite σ) :=
  let through := (body.filter fun e => e.src.pos == pos && back.contains e.dst).flatMap SymEdge.throughs
  (stmtWrites prm src f pos).flatMap fun
    | some (root, steps) => [.known root { path := steps }]
    | none => if through.isEmpty then [.anywhere] else through

theorem no_edge {write : HeaderWrite σ}
    (absent : ∀ e ∈ edges, e.src.pos ≠ pos)
    (mem : write ∈ atPosition prm src f pos (headerReach q head edges).1 (headerReach q head edges).2) :
    write = .anywhere ∨ ∃ root steps, some (root, steps) ∈ stmtWrites prm src f pos ∧
      write = .known root { path := steps } := by
  have empty : ((headerReach q head edges).1.filter fun e =>
      e.src.pos == pos && (headerReach q head edges).2.contains e.dst) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨body, ok⟩ := List.mem_filter.mp he
    exact absent e (List.mem_filter.mp body).1 (eq_of_beq (Bool.and_eq_true_iff.mp ok).1)
  unfold atPosition at mem
  dsimp only at mem
  rw [empty] at mem
  obtain ⟨target, listed, hit⟩ := List.mem_flatMap.mp mem
  cases target with
  | none => exact .inl (List.mem_singleton.mp hit)
  | some pair =>
    obtain ⟨root, steps⟩ := pair
    exact .inr ⟨root, steps, listed, List.mem_singleton.mp hit⟩

private theorem generated {o : OpenHeader σ}
    (opened : Kernel.headerOf prm sp src f q head edges = some o) :
    o.written = writesIn prm src f q head edges ++ continuingCallChanges f q head edges := by
  unfold Kernel.headerOf at opened
  split at opened
  · dsimp only at opened
    split at opened
    · cases opened; rfl
    · split at opened
      · split at opened
        · cases opened; rfl
        · cases opened
      · cases opened
  · cases opened

/-- A statement giving a partial formal write without a symbolic edge.
The test for absence ranges over all edges of the function passed to
the header, not only the paths returning to the loop. -/
def WithoutEdge (prm : RowParams) (src : Source) (f : SourceFn) (q : SPos)
    (edges : List (SymEdge σ)) (r : String) (change : ChangedPlace) : Prop :=
  ∃ ss pos s p x step rest base place tail,
    blockAt f.body (q ++ [0]) = some ss ∧
    pos ∈ positionsIn ((f.body.map (·.tokens.length)).sum + 1) ss (q ++ [0]) ∧
    (∀ e ∈ edges, e.src.pos ≠ pos) ∧ stmtAt f.body pos = some s ∧
    Destination prm src s.stmt p ∧ p.kids = .node "pbase" [.leaf x] :: step :: rest ∧
    (scopeAt f pos).lookup x.text = some base ∧ isReferentStep step = true ∧
    KnownReferents.Stable f base ∧ referentPlaceAt f pos base = some place ∧
    place.root = referentName r ∧ wildPath rest = some tail ∧
    change = { path := place.path ++ tail }

/-- Keep the actual source edge for the remaining cases. -/
def OnEdge (prm : RowParams) (src : Source) (f : SourceFn) (q : SPos) (head : SourcePt)
    (edges : List (SymEdge σ)) (write : HeaderWrite σ) : Prop :=
  let reach := headerReach q head edges
  ∃ e ∈ reach.1, e.dst ∈ reach.2 ∧
    (write ∈ atPosition prm src f e.src.pos reach.1 reach.2 ∨
      ∃ ref row target, ((ref, row), target) ∈ e.changes f ∧
        write = match target with
          | some (root, c) => .known root { c with path := c.path.anyOffsets }
          | none => .through (SPt.of e.src, e.acts) ref row)

theorem classify {o : OpenHeader σ} (reads : StateReading src prm sp consts)
    (hf : f ∈ src.fns) (opened : Kernel.headerOf prm sp src f q head edges = some o)
    {write : HeaderWrite σ} (mem : write ∈ o.written) {change : ChangedPlace}
    (kind : write = .known (referentName r) change ∨ ∃ i x row, write = .through i x row) :
    OnEdge prm src f q head edges write ∨
      write = .known (referentName r) change ∧ WithoutEdge prm src f q edges r change := by
  rw [generated opened] at mem
  rcases List.mem_append.mp mem with stmt | call
  · unfold writesIn at stmt
    dsimp only at stmt
    split at stmt
    · cases stmt
    · rename_i ss block
      obtain ⟨pos, listed, hit⟩ := List.mem_flatMap.mp stmt
      obtain ⟨inside, condition⟩ := List.mem_filter.mp listed
      change write ∈ atPosition prm src f pos (headerReach q head edges).1
        (headerReach q head edges).2 at hit
      rcases Bool.or_eq_true_iff.mp condition with returns | missing
      · obtain ⟨e, body, ok⟩ := List.any_eq_true.mp returns
        obtain ⟨same, back⟩ := Bool.and_eq_true_iff.mp ok
        rw [← eq_of_beq same] at hit
        exact .inl ⟨e, body, List.contains_iff_mem.mp back, .inl hit⟩
      have absent : ∀ e ∈ edges, e.src.pos ≠ pos := by
        intro e he eq
        have yes : edges.any (fun edge => edge.src.pos == pos) = true :=
          List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr eq⟩
        rw [yes] at missing
        cases missing
      rcases no_edge absent hit with anywhere | ⟨root, steps, fromStmt, eq⟩
      · subst write
        rcases kind with bad | ⟨_, _, _, bad⟩ <;> cases bad
      subst write
      rcases kind with known | ⟨_, _, _, bad⟩
      · cases known
        obtain ⟨s, atPos, p, dest, target⟩ := statement_place fromStmt
        obtain ⟨x, step, rest, base, place, tail, kids, named, through, stable, found, formal, suffix, pathEq⟩ :=
          formal_place reads hf target
        exact .inr ⟨rfl, ss, pos, s, p, x, step, rest, base, place, tail, block, inside, absent,
          atPos, dest, kids, named, through, stable, found, formal, suffix, by rw [pathEq]⟩
      · cases bad
  · unfold continuingCallChanges at call
    dsimp only at call
    obtain ⟨e, selected, hit⟩ := List.mem_flatMap.mp call
    obtain ⟨body, back⟩ := List.mem_filter.mp selected
    obtain ⟨⟨⟨ref, row⟩, target⟩, listed, eq⟩ := List.mem_map.mp hit
    refine .inl ⟨e, body, List.contains_iff_mem.mp back, .inr ⟨ref, row, target, listed, ?_⟩⟩
    cases target with
    | none => exact eq.symm
    | some pair =>
      obtain ⟨root, part⟩ := pair
      exact eq.symm

/-- Separate the case needing a source-only argument from the cases
with a continuing edge. A resolved write retains the same input,
reference, location and final round. -/
theorem partial_formal {R : Reader} {program : SourceProgram} (reads : R.Reads program)
    {y e : SPt} {acts : List (Act (R.setting program))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic program) y = .header e acts h)
    {change : ChangedPlace} (mem : (referentName r, change) ∈ h.writes)
    (part : change.whole = false) :
    ∃ f ∈ (R.source program).fns, y.fn = f.name ∧
      let es := Formed.liveEdges (R.params program) (R.stateParams program) (R.source program) f
      let c := buildFn (R.params program) (R.stateParams program) (R.source program) f []
      WithoutEdge (R.params program) (R.source program) f y.pos es r change ∨
      ∃ head, OnEdge (R.params program) (R.source program) f y.pos head es
          (.known (referentName r) change) ∨
        ∃ i x row hs, OnEdge (R.params program) (R.source program) f y.pos head es (.through i x row) ∧
          FinalRound c (stepBound f) hs ∧ Located c hs i x row (referentName r, change) := by
  obtain ⟨f, hf, name, head, o, opened, origin⟩ := partial_write reads into mem part
  refine ⟨f, hf, name, ?_⟩
  rcases origin with known | ⟨i, x, row, hs, _, through, finalRound, _, _, locatedAt⟩
  · rcases classify (r := r) (change := change) reads hf opened known (.inl rfl) with edge | source
    · exact .inr ⟨head, .inl edge⟩
    · exact .inl source.2
  · rcases classify (r := r) (change := change) reads hf opened through
      (.inr ⟨i, x, row, rfl⟩) with edge | source
    · exact .inr ⟨head, .inr ⟨i, x, row, hs, edge, finalRound, locatedAt⟩⟩
    · cases source.1

end Kernel.ReferentVersions.HeaderOrigins
