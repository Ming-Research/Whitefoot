module

public import Whitefoot.StateReading
public import Whitefoot.Calls
public import Whitefoot.RelLink

/-!
# The two views of a call read one source (parts L6 and L8)

Acceptance judges EFF-5 of a call on chapter 9's boundary of the callee
(`Reader.functions`), and an activation's first arrival asks the same of the
store over the symbolic code's signature and rows (`comparedApart`). Each view
is a parameter of the reader, so nothing relates them by itself: a reader
whose boundary leaves out a write accepts a call the states' comparison
refuses (`Fixtures/CallViews.lean`).

`CallReading` says that the boundaries are read from the source, as
`StateReading` says it of the symbolic code. `stateCallsAgree` gives from the
two that both views name the same parameters, row entries and regions, and contract reads
that agree.
The paths of the two are compared by the tokens that write them, as `RowsRead`
compares the rows, and the entries also by what each selects.
A contract's reads agree up to what EFF-5's path covers: a state also reads the length
that a subscript is below, and of a value whose variant a carried invariant tests the tag
alone (`contractsAgree`).
-/

@[expose] public section


namespace Kernel

/-! ## Paths by the tokens that write them -/

/-- The tokens that write a suffix of an effect path [EFF-1]. -/
def EffStep.rowTokens : EffStep → List String
  | .dot f => [".", f]
  | .payload v f => [".", v, ".", f]
  | .index i => ["[", i, "]"]
  | .range lo hi => ["[", lo, "..", hi, "]"]

/-- The tokens that write the steps of a path of chapter 9's. -/
def stepTokens (steps : List RStep) : List String :=
  (steps.flatMap RStep.spell).flatMap EffStep.rowTokens

/-- EFF-1 compares reads at the descriptor word supporting the measure.
The original region still gives the spelling and the value of a page count. -/
def RowRegion.readWord (r : RowRegion) : RowRegion :=
  if r.selection = .measure "pages.len" then { r with selection := .measure "len" } else r

namespace Boundary

variable {T K : Type}

/-- The entries of one category of a boundary's row, in order, each its
parameter and the tokens after it (`Entry.spell`), as `writtenEffects` reads a
declaration. -/
def rowEntries (b : Boundary T K) (cat : Cat) : List (String × List String) :=
  (b.row.filter (·.cat == cat)).map fun e => (e.root, e.spell.suffixes.flatMap EffStep.rowTokens)

/-- The same entries, each its parameter and its steps. -/
def entriesOf (b : Boundary T K) (cat : Cat) : List (String × List RStep) :=
  (b.row.filter (·.cat == cat)).map fun e => (e.root, e.steps)

/-- Whether the regions the setting gives the function `name` are the entries of
its row, in order: those read below each reference parameter, and those written,
each with its parameter. -/
def regionsRead (σ : StateSetting) (name : String) (b : Boundary T K) : Bool :=
  (b.refParams.all fun x => regionsWritten (((σ.rowPaths name x).map RowRegion.readWord).map (x, ·)) ((b.entriesOf .reads).filter (·.1 == x))) &&
    regionsWritten (σ.rowWrites name) (b.entriesOf .writes)

def contractPaths [TypeSys T] [ContractReads K] (b : Boundary T K) (x : String) :
    List (Bool × List String) :=
  b.contractReads.filterMap fun r =>
    if r.read.param == x then
      some (r.read.isCapturedLength b.params, stepTokens (keepOrWiden r.read.steps))
    else none

end Boundary

/-! ## The contract reads of the states' view -/

section Reads

variable {σ : StateSetting}

/-- The clause an invariant position is, where it is at the parameter `x` and
of the kind `k`: over `x`'s referent [REL-3]. -/
def carriedAt (σ : StateSetting) (x : String) (k : PlaceKind) (p : String × σ.Carried × PlaceKind) : Option Stated :=
  if p.1 == x && p.2.2 == k then
    some ((σ.carriedClause p.2.1).2.substMany [((σ.carriedClause p.2.1).1, .deref (.name x))])
  else none

/-- The reads below the reference parameter `x` of the clauses `ss` of one
kind and of the invariants its type carries, and the values the clauses `ss` test. -/
def clauseReads (σ : StateSetting) (ctx : PlaceCtx σ.toRelSetting) (x : String) (k : PlaceKind) (ss : List Stated) :
    List ReadUse :=
  ((ss ++ (invariantPositions σ.toRelSetting ctx).filterMap (carriedAt σ x k)).flatMap Stated.readUses ++
    ss.flatMap Stated.testedUses).filter fun u => u.root == x && u.selection.isSome

theorem formalReads_requirements (sig : EntrySig σ) (x : String) :
    (formalReads σ sig x).requirements = clauseReads σ sig.ctx x .requirement sig.contract.requires := rfl

theorem formalReads_postconditions (sig : EntrySig σ) (x : String) :
    (formalReads σ sig x).postconditions = clauseReads σ sig.ctx x .postcondition
      (sig.contract.ensures.map fun e => (e.atResult sig.contract.result).1) := rfl

/-- What EFF-5 reads of a position of a contract read, as the states' view
decides whether to keep it (`ReadUse.keepPosition`). -/
def ReadUse.position (σ : StateSetting) (d : FormalReads) (req : Bool) (u : ReadUse) (t : Term) : PosFacts :=
  { values := [t], boundOrResult := t.names.any fun x => x == d.result || u.scope.any (·.var == x),
    inRequirement := req, closedArithmetic := t.positionArithmetic σ d.byValue }

/-- A position is kept in one view exactly where it is in the other. -/
theorem ReadUse.position_kept (d : FormalReads) (req : Bool) (u : ReadUse) (t : Term) :
    u.keepPosition σ d req t = (!(u.position σ d req t).boundOrResult &&
      ((u.position σ d req t).inRequirement || (u.position σ d req t).closedArithmetic)) := rfl

/-- The tokens of a contract read's path, ending before its first widened
position. -/
def ReadUse.tokens (σ : StateSetting) (d : FormalReads) (req : Bool) (u : ReadUse) : List String :=
  stepTokens (keepOrWiden (u.term.footSteps (u.position σ d req)))

/-- The paths below a reference parameter that the states compare as contract
reads (`FormalReads.regions`), by their tokens. -/
def EntrySig.contractPaths (sig : EntrySig σ) (x : String) :
    List (Bool × List String) :=
  let d := formalReads σ sig x
  let path := fun (req : Bool) (u : ReadUse) =>
    (u.term.directLength?.isSome && sig.captures x, u.tokens σ d req)
  d.requirements.map (path true) ++ d.postconditions.map (path false)

/-- Fewer invariants at a parameter give fewer reads. -/
theorem clauseReads_mono {ctx ctx' : PlaceCtx σ.toRelSetting} {x : String} {k : PlaceKind} {ss : List Stated}
    (h : ∀ c, (x, c, k) ∈ invariantPositions σ.toRelSetting ctx → (x, c, k) ∈ invariantPositions σ.toRelSetting ctx') :
    ∀ u ∈ clauseReads σ ctx x k ss, u ∈ clauseReads σ ctx' x k ss := by
  intro u hu
  obtain ⟨hu, hx⟩ := List.mem_filter.mp hu
  refine List.mem_filter.mpr ⟨?_, hx⟩
  rcases List.mem_append.mp hu with hu | tested
  case inr => exact List.mem_append_right _ tested
  obtain ⟨s, hs, hus⟩ := List.mem_flatMap.mp hu
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, ?_, hus⟩)
  rcases List.mem_append.mp hs with hs | hs
  · exact List.mem_append_left _ hs
  · obtain ⟨⟨y, c, kind⟩, hp, he⟩ := List.mem_filterMap.mp hs
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(y, c, kind), ?_, he⟩)
    by_cases hk : (y == x && kind == k) = true
    · obtain ⟨hy, hkind⟩ := Bool.and_eq_true_iff.mp hk
      have ey : y = x := eq_of_beq hy
      have ek : kind = k := eq_of_beq hkind
      subst ey
      subst ek
      exact h c hp
    · have none_ : carriedAt σ x k (y, c, kind) = none := ite_eq_right hk
      rw [none_] at he
      exact absurd he (by simp)

/-- Two signatures with the same parameters and contract, the first with fewer
invariants at `x`: its contract paths are among the other's. -/
theorem EntrySig.contractPaths_mono {sig sig' : EntrySig σ} {x : String}
    (contract : sig.contract = sig'.contract)
    (params : sig.params = sig'.params)
    (h : ∀ c k, (x, c, k) ∈ invariantPositions σ.toRelSetting sig.ctx →
      (x, c, k) ∈ invariantPositions σ.toRelSetting sig'.ctx) :
    ∀ p ∈ sig.contractPaths x, p ∈ sig'.contractPaths x := by
  have tokens : ∀ (req : Bool) (u : ReadUse),
      u.tokens σ (formalReads σ sig x) req = u.tokens σ (formalReads σ sig' x) req := by
    intro req u
    have result : (formalReads σ sig x).result = (formalReads σ sig' x).result := by
      show sig.contract.result = sig'.contract.result
      rw [contract]
    have values : (formalReads σ sig x).byValue = (formalReads σ sig' x).byValue :=
      congrArg (fun l => (l.filter fun p => !p.2.2).map (·.1)) params
    unfold ReadUse.tokens ReadUse.position
    rw [result, values]
  have kinds : sig.captures x = sig'.captures x := by
    unfold EntrySig.captures
    rw [params]
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    refine List.mem_append_left _ (List.mem_map.mpr ⟨u, ?_, Prod.ext (congrArg (fun k => u.term.directLength?.isSome && k) kinds.symm) (tokens true u).symm⟩)
    have hu : u ∈ clauseReads σ sig.ctx x .requirement sig.contract.requires := hu
    show u ∈ clauseReads σ sig'.ctx x .requirement sig'.contract.requires
    rw [← contract]
    exact clauseReads_mono (fun c => h c _) u hu
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    refine List.mem_append_right _ (List.mem_map.mpr ⟨u, ?_, Prod.ext (congrArg (fun k => u.term.directLength?.isSome && k) kinds.symm) (tokens false u).symm⟩)
    have hu : u ∈ clauseReads σ sig.ctx x .postcondition
        (sig.contract.ensures.map fun e => (e.atResult sig.contract.result).1) := hu
    show u ∈ clauseReads σ sig'.ctx x .postcondition
      (sig'.contract.ensures.map fun e => (e.atResult sig'.contract.result).1)
    rw [← contract]
    exact clauseReads_mono (fun c => h c _) u hu

end Reads

/-! ## The condition -/

section Reading

variable {σ : StateSetting} {T K : Type}

/-- A function's signature with the invariants its parameters take: each
parameter's type gives a requirement, and a postcondition where the row writes
its referent [REL-3]. -/
def writtenSig (d : Tree) (sig : EntrySig σ) : EntrySig σ :=
  { sig with ctx := writtenCtx d sig }

/-- A path `q` of the states' that reads a value's tag alone: a variant's name with no
field after it (`Rel.readUses`). -/
def tagPath (q : List String) : Bool := q.getLast? == some ""

/-- Whether a write that spares what chapter 9 compares along `p` spares what a state
reads along `q`: the paths are one; or `q` reads a length or a tag at or below `p`; or
`p` goes on into the payload whose tag `q` reads. A length that chapter 9 takes as
captured, so that it compares no write with it, is one the state takes so. -/
def comparedAlong (p q : Bool × List String) : Bool :=
  (!p.1 || q.1) && (p.2 == q.2 || ((q.2.getLast? == some "len" || tagPath q.2) && p.2.isPrefixOf q.2) ||
    (tagPath q.2 && q.2.dropLast.isPrefixOf p.2))

/-- Whether a state that reads along `q` reads what chapter 9 compares along `p`: the
paths are one, with the length captured in both or in neither, or `q` reads the tag of
the value at `p`, which is all a test of a variant reads of it. -/
def readAlong (q p : Bool × List String) : Bool :=
  p == q || (!p.1 && tagPath q.2 && p.2.isPrefixOf q.2 && q.2.length == p.2.length + 4)

/-- The contract reads `qs` of the states and `ps` of chapter 9 name one another. -/
def contractsAgree (qs ps : List (Bool × List String)) : Bool :=
  (qs.all fun q => ps.any fun p => comparedAlong p q) && ps.all fun p => qs.any fun q => readAlong q p

/-- Whether a state takes the parameter `p` for a reference to a run: one of
TYPE-8's range kinds, or a reference to the entries of a map that a key set
selects, a referent like any other in chapter 9, whose elements a state reaches
by their numbers [REF-4, PRE-1]. -/
def BoundaryParam.overRun (σ : StateSetting) (tyOf : T → σ.Ty) (p : BoundaryParam T) : Bool :=
  p.mode == .rangeRef || p.mode == .ref && (σ.entryElement (tyOf p.type)).isSome

/-- How a call passes the argument of `p`: a run wherever a state takes one. -/
def BoundaryParam.passed (σ : StateSetting) (tyOf : T → σ.Ty) (p : BoundaryParam T) : PassMode :=
  if p.overRun σ tyOf then .rangeRef else p.mode

theorem BoundaryParam.passed_range (tyOf : T → σ.Ty) (p : BoundaryParam T) :
    (p.passed σ tyOf == .rangeRef) = p.overRun σ tyOf := by
  unfold passed
  cases h : p.overRun σ tyOf with
  | true => rfl
  | false =>
    have no : (p.mode == .rangeRef) = false := (Bool.or_eq_false_iff.mp h).1
    exact no

theorem BoundaryParam.passed_owned (tyOf : T → σ.Ty) (p : BoundaryParam T) :
    (p.passed σ tyOf != .owned) = (p.mode != .owned) := by
  unfold passed
  cases h : p.overRun σ tyOf with
  | true =>
    have ref : p.mode ≠ .owned := by
      intro e
      simp [overRun, e] at h
    exact (bne_iff_ne.mpr ref).symm
  | false => rfl

/-- Two lists of paths with the same members. -/
def samePaths (ps qs : List (Bool × List String)) : Bool :=
  ps.all qs.contains && qs.all ps.contains

/-- One function's boundary in chapter 9's view is what its declaration `d`
writes, `sig` being the signature by which the symbolic code enters it, whose
parameters' types and contract are the source's (`TypesRead.signatures`,
`StateReading.contract`), and `tyOf` giving for a type of chapter 9's the
setting's.

- `params`, `modes`, `types`: the parameters are the declaration's, each by
  value, a reference or a reference to a run (`BoundaryParam.overRun`) as it is
  written [FN-1, REF-4],
  and of its type, a reference's its referent's.
- `captures`, `captured`: the length of a parameter is captured where its type is
  written as a run or a slice [REF-4], and a state takes no other length so.
- `reads`, `writes`: the row's entries of each category are those written, in
  order [EFF-1].
- `regions`: each of those entries selects what the setting's region for it
  does, a field, a measure, a part of a window, an element or a run of them
  (`Boundary.regionsRead`), which their tokens do not tell apart. No region has
  two selections, so none stands for `s[i].len`, `p.pages[k].len`,
  `part[lo..hi].last` or a part inside a part, and none is written as the page
  count `p.pages.len`, whose word is the length's. No setting's rows are read
  from a declaration with such an entry (`RowsRead`), though EFF-2 asks a
  function that reads the length of a segment for `reads(s[i].len)`. The reading
  of a program owes the clause (#762).
- `contract`: below each reference parameter the paths EFF-5 compares as
  contract reads are those of the clauses the declaration writes and of the
  invariants its parameters take. Beside those a state reads only the lengths and the
  tags on the way to them, and of a value whose variant a carried invariant tests the tag alone
  (`contractsAgree`). -/
structure BoundaryRead [TypeSys T] [ContractReads K] (d : Tree) (sig : EntrySig σ) (tyOf : T → σ.Ty) (b : Boundary T K) : Prop where
  params : b.params.map (·.name) = (readFn d).params
  modes : ∀ p ∈ b.params, (p.mode != .owned) = (readFn d).refParams.contains p.name ∧
    p.overRun σ tyOf = (writtenRanges d).any (·.1 == p.name)
  captures : ∀ p ∈ b.params, p.capturesLength = writtenCapturedLength d p.name
  captured : ∀ p ∈ b.params, sig.captures p.name = true → p.mode = .rangeRef
  types : ∀ p ∈ b.params, ∀ q ∈ sig.params, q.1 = p.name →
    (if q.2.2 then σ.referent q.2.1 else some q.2.1) = some (tyOf p.type)
  reads : b.rowEntries .reads = writtenEffects d "reads"
  writes : b.rowEntries .writes = writtenEffects d "writes"
  regions : b.regionsRead σ (readFn d).name = true
  contract : ((readFn d).refParams.all fun x =>
    contractsAgree ((writtenSig d sig).contractPaths x) (b.contractPaths x)) = true

instance [TypeSys T] [ContractReads K] [DecidableEq σ.Ty] (d : Tree) (sig : EntrySig σ) (tyOf : T → σ.Ty) (b : Boundary T K) :
    Decidable (BoundaryRead d sig tyOf b) :=
  decidable_of_iff
    ((b.params.map (·.name) = (readFn d).params) ∧
      (∀ p ∈ b.params, (p.mode != .owned) = (readFn d).refParams.contains p.name ∧
        p.overRun σ tyOf = (writtenRanges d).any (·.1 == p.name)) ∧
      (∀ p ∈ b.params, p.capturesLength = writtenCapturedLength d p.name) ∧
      (∀ p ∈ b.params, sig.captures p.name = true → p.mode = .rangeRef) ∧
      (∀ p ∈ b.params, ∀ q ∈ sig.params, q.1 = p.name →
        (if q.2.2 then σ.referent q.2.1 else some q.2.1) = some (tyOf p.type)) ∧
      (b.rowEntries .reads = writtenEffects d "reads") ∧ (b.rowEntries .writes = writtenEffects d "writes") ∧
      (b.regionsRead σ (readFn d).name = true) ∧
      ((readFn d).refParams.all fun x =>
        contractsAgree ((writtenSig d sig).contractPaths x) (b.contractPaths x)) = true)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
      fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

/-- The boundaries chapter 9 judges a program's calls by are those its source
writes: each function of the source has one there, read from its declaration
(`BoundaryRead`). It says nothing of a body, a point or an execution. A reading
of a program gives it (#762). -/
structure CallReading [TypeSys T] [ContractReads K] (src : Source) (sp : SourceStateParams σ) (tyOf : T → σ.Ty)
    (functions : Prog T K) : Prop where
  once : ∀ f ∈ src.fns, (functions.filter (·.name == f.name)).length = 1
  boundary : ∀ d ∈ src.decls, d.prod = "fn_decl" → ∀ sig, sp.entry (readFn d) = some sig →
    ∀ b, boundaryOf functions (readFn d).name = some b → BoundaryRead d sig tyOf b

/-- `CallReading`, decided. -/
def callReading [TypeSys T] [ContractReads K] [DecidableEq σ.Ty] (src : Source) (sp : SourceStateParams σ) (tyOf : T → σ.Ty)
    (functions : Prog T K) : Bool :=
  (src.fns.all fun f => (functions.filter (·.name == f.name)).length == 1) &&
    src.decls.all fun d => d.prod != "fn_decl" || (sp.entry (readFn d)).all fun sig =>
      (boundaryOf functions (readFn d).name).all fun b => decide (BoundaryRead d sig tyOf b)

theorem callReading_sound [TypeSys T] [ContractReads K] [DecidableEq σ.Ty] {src : Source} {sp : SourceStateParams σ}
    {tyOf : T → σ.Ty} {functions : Prog T K} (h : callReading src sp tyOf functions = true) :
    CallReading src sp tyOf functions := by
  obtain ⟨once, all⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun f hf => eq_of_beq (List.all_eq_true.mp once f hf), fun d hd hp sig he b hb => ?_⟩
  have at_ := List.all_eq_true.mp all d hd
  rw [he, hb, hp] at at_
  simpa using at_

/-! ## The two views agree -/

/-- Chapter 9's boundary `b` of a function and the states' signature `sig` of
it name the same parameters, row entries, regions and contract reads. `contract` is
stated in the direction EFF-5's judgment is used in: what the states compare,
chapter 9 compared. -/
structure CallViewsAgree [TypeSys T] [ContractReads K] (name : String) (sig : EntrySig σ) (tyOf : T → σ.Ty) (b : Boundary T K) :
    Prop where
  params : sig.params.map (·.1) = b.params.map (·.name)
  modes : ∀ q ∈ sig.params, ∀ p ∈ b.params, q.1 = p.name → q.2.2 = (p.mode != .owned)
  types : ∀ q ∈ sig.params, ∀ p ∈ b.params, q.1 = p.name →
    (if q.2.2 then σ.referent q.2.1 else some q.2.1) = some (tyOf p.type)
  reads : ∀ x, (σ.rowPaths name x).map RowRegion.rowTokens =
    ((b.rowEntries .reads).filter (·.1 == x)).map fun e => some e.2
  writes : (σ.rowWrites name).map (fun w => (w.1, w.2.rowTokens)) =
    (b.rowEntries .writes).map fun e => (e.1, some e.2)
  regions : b.regionsRead σ name = true
  captured : ∀ p ∈ b.params, sig.captures p.name = true → p.mode = .rangeRef
  contract : ∀ p ∈ b.params, p.mode ≠ .owned → ∀ path ∈ sig.contractPaths p.name,
    ∃ compared ∈ b.contractPaths p.name, comparedAlong compared path = true

theorem EntrySig.formed_refs {sig : EntrySig σ} (h : sig.formed = true) :
    ∀ q ∈ sig.params, (σ.referent q.2.1).isSome = q.2.2 := by
  rintro ⟨x, ty, isRef⟩ hq
  unfold EntrySig.formed at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, all⟩, _⟩, _⟩ := h
  have at_ := List.all_eq_true.mp all (x, ty, isRef) hq
  exact eq_of_beq (Bool.and_eq_true_iff.mp at_).2

section Agree

variable [TypeSys T] [ContractReads K] {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {tyOf : T → σ.Ty} {functions : Prog T K}

/-- A signature with a function's parameters and contract, whose invariants at
the parameters are those the source gives, agrees with chapter 9's boundary. -/
private theorem agree_of {d : Tree} (hd : d ∈ src.decls) (hp : d.prod = "fn_decl")
    (reading : StateReading src prm sp bound)
    {sig : EntrySig σ} (he : sp.entry (readFn d) = some sig) (mem : readFn d ∈ src.fns)
    {b : Boundary T K} (at_ : BoundaryRead d sig tyOf b) {sig' : EntrySig σ}
    (params : sig'.params = sig.params) (contract : sig'.contract = sig.contract)
    (positions : ∀ x ∈ (readFn d).params, ∀ c k, (x, c, k) ∈ invariantPositions σ.toRelSetting sig'.ctx →
      (x, c, k) ∈ invariantPositions σ.toRelSetting (writtenCtx d sig)) :
    CallViewsAgree (readFn d).name sig' tyOf b := by
  obtain ⟨s, hs, _, names, refs⟩ := reading.entry (readFn d) mem
  rw [he] at hs
  cases hs
  have mode : ∀ p ∈ b.params, (p.mode != .owned) = (readFn d).refParams.contains p.name := fun p hp => (at_.modes p hp).1
  refine
    { params := ?_, modes := ?_, types := ?_, reads := ?_, writes := ?_, regions := at_.regions, captured := ?_, contract := ?_ }
  · rw [params, names, at_.params]
  · intro q hq p hp' e
    rw [params] at hq
    rw [refs q hq, mode p hp', e]
  · intro q hq p hp' e
    rw [params] at hq
    exact at_.types p hp' q hq e
  · intro x
    rw [at_.reads]
    exact reading.rows.reads d hd hp x
  · rw [at_.writes]
    exact reading.rows.writes d hd hp
  · intro p hp' length
    refine at_.captured p hp' ?_
    unfold EntrySig.captures at length ⊢
    rw [params] at length
    exact length
  · intro p hp' notOwned path hpath
    have isRef : p.name ∈ (readFn d).refParams := by
      have e := mode p hp'
      have : (p.mode != .owned) = true := bne_iff_ne.mpr notOwned
      rw [this] at e
      exact List.contains_iff_mem.mp e.symm
    have isParam : p.name ∈ (readFn d).params := by
      rw [← at_.params]
      exact List.mem_map.mpr ⟨p, hp', rfl⟩
    have same := List.all_eq_true.mp at_.contract p.name isRef
    have sub := (Bool.and_eq_true_iff.mp same).1
    have inWritten : path ∈ (writtenSig d sig).contractPaths p.name :=
      EntrySig.contractPaths_mono (sig := sig') (sig' := writtenSig d sig) contract
        params (positions p.name isParam) path hpath
    exact List.any_eq_true.mp (List.all_eq_true.mp sub path inWritten)

/-- Chapter 9's boundary of a function agrees with the signature the symbolic
code enters it by, and with the one its calls are compared by. -/
theorem stateCallsAgree (reading : StateReading src prm sp bound) (calls : CallReading src sp tyOf functions)
    {f : SourceFn} (hf : f ∈ src.fns) {b : Boundary T K}
    (hb : boundaryOf functions f.name = some b) :
    ∃ sig, sp.entry f = some sig ∧ CallViewsAgree f.name sig tyOf b ∧
      ∀ d, sp.declared f.name = some d → sig.formed = true → CallViewsAgree f.name (d.sig f.name) tyOf b := by
  obtain ⟨d, hd, hp, rfl⟩ := reading.functions f hf
  obtain ⟨sig, he, _⟩ := reading.entry (readFn d) hf
  have at_ := calls.boundary d hd hp sig he b hb
  refine ⟨sig, he, agree_of hd hp reading he hf at_ rfl rfl
    fun x hx c k h => (reading.rows.atParameters d hd hp sig he).1 x hx c k h, fun g hg formed => ?_⟩
  obtain ⟨s, hs, _, contract, params, _⟩ := reading.declared (readFn d) hf g hg
  rw [he] at hs
  cases hs
  refine agree_of hd hp reading he hf at_ (sig' := g.sig (readFn d).name) ?_ contract
    fun x hx c k h => (reading.rows.atParameters d hd hp sig he).2 g hg x hx c k h
  show g.ctx.params.map (fun (x, ty) => (x, ty, (σ.referent ty).isSome)) = sig.params
  rw [params, List.map_map]
  refine (List.map_congr_left fun q hq => ?_).trans (List.map_id _)
  show (q.1, q.2.1, (σ.referent q.2.1).isSome) = q
  rw [EntrySig.formed_refs formed q hq]

end Agree

end Reading

end Kernel
