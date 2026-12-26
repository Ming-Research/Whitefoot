import Whitefoot.StateReading
import Whitefoot.Calls
import Whitefoot.RelLink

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
two that both views name the same parameters, row entries, regions and contract
reads.
The paths of the two are compared by the tokens that write them, as `RowsRead`
compares the rows, and the entries also by what each selects.

`LookupLengthsRead` is a limit and no condition of a reading: it leaves out
the functions of which `PlaceApart` is false though EFF-5 accepts their calls:
those that read a window part, a page or a segment beside a measure another
parameter writes, or an element beside such a measure that is no length. #2070
removes it.
-/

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

namespace Boundary

variable {T K : Type}

/-- The entries of one category of a boundary's row, in order, each its
parameter and the tokens after it, as `writtenEffects` reads a declaration. -/
def rowEntries (b : Boundary T K) (cat : Cat) : List (String × List String) :=
  (b.row.filter (·.cat == cat)).map fun e => (e.root, stepTokens e.steps)

/-- The same entries, each its parameter and its steps. -/
def entriesOf (b : Boundary T K) (cat : Cat) : List (String × List RStep) :=
  (b.row.filter (·.cat == cat)).map fun e => (e.root, e.steps)

/-- Whether the regions the setting gives the function `name` are the entries of
its row, in order: those read below each reference parameter, and those written,
each with its parameter. -/
def regionsRead (σ : StateSetting) (name : String) (b : Boundary T K) : Bool :=
  (b.refParams.all fun x => regionsWritten ((σ.rowPaths name x).map (x, ·)) ((b.entriesOf .reads).filter (·.1 == x))) &&
    regionsWritten (σ.rowWrites name) (b.entriesOf .writes)

/-- The paths below the parameter `x` a contract's reads are compared by, each
ending before the first position EFF-5 widens [EFF-5]. -/
def contractSteps [ContractReads K] (b : Boundary T K) (x : String) : List (List RStep) :=
  ((b.requires ++ b.ensures).flatMap ContractReads.reads).filterMap fun r =>
    if r.param == x then some (keepOrWiden r.steps) else none

/-- The same paths by their tokens. -/
def contractPaths [ContractReads K] (b : Boundary T K) (x : String) : List (List String) :=
  (b.contractSteps x).map stepTokens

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
kind and of the invariants its type carries. -/
def clauseReads (σ : StateSetting) (ctx : PlaceCtx σ.toRelSetting) (x : String) (k : PlaceKind) (ss : List Stated) :
    List ReadUse :=
  ((ss ++ (invariantPositions σ.toRelSetting ctx).filterMap (carriedAt σ x k)).flatMap Stated.readUses).filter
    fun u => u.root == x && u.selection.isSome

theorem formalReads_requirements (sig : EntrySig σ) (x : String) :
    (formalReads σ sig x).requirements = clauseReads σ sig.ctx x .requirement sig.contract.requires := rfl

theorem formalReads_postconditions (sig : EntrySig σ) (x : String) :
    (formalReads σ sig x).postconditions = clauseReads σ sig.ctx x .postcondition
      (sig.contract.ensures.map fun e => (e.atResult sig.contract.result).1) := rfl

/-- What EFF-5 reads of a position of a contract read, as the states' view
decides whether to keep it (`ReadUse.keepPosition`). -/
def ReadUse.position (σ : StateSetting) (d : FormalReads) (req : Bool) (u : ReadUse) (t : Term) : PosFacts :=
  { values := [termKey t], boundOrResult := t.names.any fun x => x == d.result || u.scope.any (·.var == x),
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
def EntrySig.contractPaths (sig : EntrySig σ) (x : String) : List (List String) :=
  let d := formalReads σ sig x
  d.requirements.map (ReadUse.tokens σ d true) ++ d.postconditions.map (ReadUse.tokens σ d false)

/-- Fewer invariants at a parameter give fewer reads. -/
theorem clauseReads_mono {ctx ctx' : PlaceCtx σ.toRelSetting} {x : String} {k : PlaceKind} {ss : List Stated}
    (h : ∀ c, (x, c, k) ∈ invariantPositions σ.toRelSetting ctx → (x, c, k) ∈ invariantPositions σ.toRelSetting ctx') :
    ∀ u ∈ clauseReads σ ctx x k ss, u ∈ clauseReads σ ctx' x k ss := by
  intro u hu
  obtain ⟨hu, hx⟩ := List.mem_filter.mp hu
  obtain ⟨s, hs, hus⟩ := List.mem_flatMap.mp hu
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s, ?_, hus⟩, hx⟩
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
    (byValue : (sig.params.filter fun p => !p.2.2).map (·.1) = (sig'.params.filter fun p => !p.2.2).map (·.1))
    (h : ∀ c k, (x, c, k) ∈ invariantPositions σ.toRelSetting sig.ctx →
      (x, c, k) ∈ invariantPositions σ.toRelSetting sig'.ctx) :
    ∀ p ∈ sig.contractPaths x, p ∈ sig'.contractPaths x := by
  have tokens : ∀ (req : Bool) (u : ReadUse),
      u.tokens σ (formalReads σ sig x) req = u.tokens σ (formalReads σ sig' x) req := by
    intro req u
    have result : (formalReads σ sig x).result = (formalReads σ sig' x).result := by
      show sig.contract.result = sig'.contract.result
      rw [contract]
    have values : (formalReads σ sig x).byValue = (formalReads σ sig' x).byValue := byValue
    unfold ReadUse.tokens ReadUse.position
    rw [result, values]
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    refine List.mem_append_left _ (List.mem_map.mpr ⟨u, ?_, (tokens true u).symm⟩)
    have hu : u ∈ clauseReads σ sig.ctx x .requirement sig.contract.requires := hu
    show u ∈ clauseReads σ sig'.ctx x .requirement sig'.contract.requires
    rw [← contract]
    exact clauseReads_mono (fun c => h c _) u hu
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    refine List.mem_append_right _ (List.mem_map.mpr ⟨u, ?_, (tokens false u).symm⟩)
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

/-- Two lists of paths with the same members. -/
def samePaths (ps qs : List (List String)) : Bool :=
  ps.all qs.contains && qs.all ps.contains

/-- One function's boundary in chapter 9's view is what its declaration `d`
writes, `sig` being the signature by which the symbolic code enters it, whose
parameters' types and contract are the source's (`TypesRead.signatures`,
`StateReading.contract`), and `tyOf` giving for a type of chapter 9's the
setting's.

- `params`, `modes`, `types`: the parameters are the declaration's, each by
  value, a reference or a reference to a run as it is written [FN-1, REF-4],
  and of its type, a reference's its referent's.
- `reads`, `writes`: the row's entries of each category are those written, in
  order [EFF-1].
- `regions`: each of those entries selects what the setting's region for it
  does, a field, a measure, a part of a window, an element or a run of them
  (`Boundary.regionsRead`), which their tokens do not tell apart. No region has
  two selections, so none stands for `s[i].len`, `p.pages[k].len`,
  `part[lo..hi].last` or a part inside a part, and no setting's rows are read
  from a declaration with such an entry (`RowsRead.placed`), though EFF-2 asks a
  function that reads the length of a segment for `reads(s[i].len)`. The reading
  of a program owes the clause (#762).
- `contract`: below each reference parameter the paths EFF-5 compares as
  contract reads are those of the clauses the declaration writes and of the
  invariants its parameters take. -/
structure BoundaryRead [ContractReads K] (d : Tree) (sig : EntrySig σ) (tyOf : T → σ.Ty) (b : Boundary T K) : Prop where
  params : b.params.map (·.name) = (readFn d).params
  modes : ∀ p ∈ b.params, (p.mode != .owned) = (readFn d).refParams.contains p.name ∧
    (p.mode == .rangeRef) = (writtenRanges d).any (·.1 == p.name)
  types : ∀ p ∈ b.params, ∀ q ∈ sig.params, q.1 = p.name →
    (if q.2.2 then σ.referent q.2.1 else some q.2.1) = some (tyOf p.type)
  reads : b.rowEntries .reads = writtenEffects d "reads"
  writes : b.rowEntries .writes = writtenEffects d "writes"
  regions : b.regionsRead σ (readFn d).name = true
  contract : ((readFn d).refParams.all fun x =>
    samePaths ((writtenSig d sig).contractPaths x) (b.contractPaths x)) = true

instance [ContractReads K] [DecidableEq σ.Ty] (d : Tree) (sig : EntrySig σ) (tyOf : T → σ.Ty) (b : Boundary T K) :
    Decidable (BoundaryRead d sig tyOf b) :=
  decidable_of_iff
    ((b.params.map (·.name) = (readFn d).params) ∧
      (∀ p ∈ b.params, (p.mode != .owned) = (readFn d).refParams.contains p.name ∧
        (p.mode == .rangeRef) = (writtenRanges d).any (·.1 == p.name)) ∧
      (∀ p ∈ b.params, ∀ q ∈ sig.params, q.1 = p.name →
        (if q.2.2 then σ.referent q.2.1 else some q.2.1) = some (tyOf p.type)) ∧
      (b.rowEntries .reads = writtenEffects d "reads") ∧ (b.rowEntries .writes = writtenEffects d "writes") ∧
      (b.regionsRead σ (readFn d).name = true) ∧
      ((readFn d).refParams.all fun x =>
        samePaths ((writtenSig d sig).contractPaths x) (b.contractPaths x)) = true)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- The boundaries chapter 9 judges a program's calls by are those its source
writes: each function of the source has one there, read from its declaration
(`BoundaryRead`). It says nothing of a body, a point or an execution. A reading
of a program gives it (#762). -/
structure CallReading [ContractReads K] (src : Source) (sp : SourceStateParams σ) (tyOf : T → σ.Ty)
    (functions : Prog T K) : Prop where
  once : ∀ f ∈ src.fns, (functions.filter (·.name == f.name)).length = 1
  boundary : ∀ d ∈ src.decls, d.prod = "fn_decl" → ∀ sig, sp.entry (readFn d) = some sig →
    ∀ b, boundaryOf functions (readFn d).name = some b → BoundaryRead d sig tyOf b

/-- `CallReading`, decided. -/
def callReading [ContractReads K] [DecidableEq σ.Ty] (src : Source) (sp : SourceStateParams σ) (tyOf : T → σ.Ty)
    (functions : Prog T K) : Bool :=
  (src.fns.all fun f => (functions.filter (·.name == f.name)).length == 1) &&
    src.decls.all fun d => d.prod != "fn_decl" || (sp.entry (readFn d)).all fun sig =>
      (boundaryOf functions (readFn d).name).all fun b => decide (BoundaryRead d sig tyOf b)

theorem callReading_sound [ContractReads K] [DecidableEq σ.Ty] {src : Source} {sp : SourceStateParams σ}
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
structure CallViewsAgree [ContractReads K] (name : String) (sig : EntrySig σ) (tyOf : T → σ.Ty) (b : Boundary T K) :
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
  contract : ∀ p ∈ b.params, p.mode ≠ .owned → ∀ path ∈ sig.contractPaths p.name, path ∈ b.contractPaths p.name

/-- The signature by which a call of a declared function is compared
(`callCompared`). -/
def DeclaredFn.callSig (d : DeclaredFn σ) (name : String) : EntrySig σ :=
  { fn := name, contract := d.contract, ctx := d.ctx,
    params := d.ctx.params.map fun (x, ty) => (x, ty, (σ.referent ty).isSome) }

theorem EntrySig.formed_refs {sig : EntrySig σ} (h : sig.formed = true) :
    ∀ q ∈ sig.params, (σ.referent q.2.1).isSome = q.2.2 := by
  rintro ⟨x, ty, isRef⟩ hq
  unfold EntrySig.formed at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, all⟩, _⟩, _⟩ := h
  have at_ := List.all_eq_true.mp all (x, ty, isRef) hq
  exact eq_of_beq (Bool.and_eq_true_iff.mp at_).2

section Agree

variable [ContractReads K] {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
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
    { params := ?_, modes := ?_, types := ?_, reads := ?_, writes := ?_, regions := at_.regions, contract := ?_ }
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
        (congrArg (fun l => (l.filter fun p => !p.2.2).map (·.1)) params) (positions p.name isParam) path hpath
    exact List.contains_iff_mem.mp (List.all_eq_true.mp sub path inWritten)

/-- Chapter 9's boundary of a function agrees with the signature the symbolic
code enters it by, and with the one its calls are compared by. -/
theorem stateCallsAgree (reading : StateReading src prm sp bound) (calls : CallReading src sp tyOf functions)
    {f : SourceFn} (hf : f ∈ src.fns) {b : Boundary T K}
    (hb : boundaryOf functions f.name = some b) :
    ∃ sig, sp.entry f = some sig ∧ CallViewsAgree f.name sig tyOf b ∧
      ∀ d, sp.declared f.name = some d → sig.formed = true → CallViewsAgree f.name (d.callSig f.name) tyOf b := by
  obtain ⟨d, hd, hp, rfl⟩ := reading.functions f hf
  obtain ⟨sig, he, _⟩ := reading.entry (readFn d) hf
  have at_ := calls.boundary d hd hp sig he b hb
  refine ⟨sig, he, agree_of hd hp reading he hf at_ rfl rfl
    fun x hx c k h => (reading.rows.atParameters d hd hp sig he).1 x hx c k h, fun g hg formed => ?_⟩
  obtain ⟨s, hs, _, contract, params, _⟩ := reading.declared (readFn d) hf g hg
  rw [he] at hs
  cases hs
  refine agree_of hd hp reading he hf at_ (sig' := g.callSig (readFn d).name) ?_ contract
    fun x hx c k h => (reading.rows.atParameters d hd hp sig he).2 g hg x hx c k h
  show g.ctx.params.map (fun (x, ty) => (x, ty, (σ.referent ty).isSome)) = sig.params
  rw [params, List.map_map]
  refine (List.map_congr_left fun q hq => ?_).trans (List.map_id _)
  show (q.1, q.2.1, (σ.referent q.2.1).isSome) = q
  rw [EntrySig.formed_refs formed q hq]

end Agree

end Reading

/-! ## The limit on lookups beside a measure -/

section Limit

variable {T K : Type}

/-- Whether a step's lookup is compared by the value of the measure `m`: a
window part's, a page's and a segment's by every measure, an element's and a
run's by each but the length, of which only whether it admits the position is
taken (`lookupOf`) [REF-4, WIN-1, WIN-2]. A step does not say whether its index
selects a segment: `segment` does. -/
def RStep.looksUp (m : String) (segment : Bool) : RStep → Bool
  | .part _ | .page _ => true
  | .index _ => segment || m != "len"
  | .range _ _ => m != "len"
  | .field _ | .payload _ _ | .measure _ | .below _ _ => false

/-- The places a path looks something up in by the measure `m`, each by the
steps to it, `segment` being the places of which an index selects a segment. -/
def lookupBases (m : String) (segment : List RStep → Bool) (steps : List RStep) : List (List RStep) :=
  (List.range steps.length).filterMap fun k =>
    if (steps[k]?).any (RStep.looksUp m (segment (steps.take k))) then some (steps.take k) else none

/-- Whether an entry of `fn`'s row selects a segment of the place `steps` of
the parameter `x`, which the setting's rows tell by the place's type
(`SRowSelection.SelectsAt`). -/
def segmentAt (σ : StateSetting) (fn x : String) (steps : List RStep) : Bool :=
  (σ.rowPaths fn x ++ ((σ.rowWrites fn).filter (·.1 == x)).map (·.2)).any fun r => match r.selection with
    | .segment _ => r.path.flatMap SStep.rowTokens == stepTokens steps
    | _ => false

/-- The measures a row writes through the parameter `y` [MSR-1]. -/
def Boundary.measuresWritten (b : Boundary T K) (y : String) : List String :=
  b.row.filterMap fun e =>
    if e.cat == .writes && e.root == y then
      match e.steps.getLast? with
      | some (.measure m) => some m
      | _ => none
    else none

/-- Whether each lookup through one reference parameter reads openly the
measures another one's row may write: for each measure `m` written through
another parameter, and each place `p` a path of `x` that EFF-5 compares looks
something up in by `m`, `x` has a compared path that is `p.m`, or `p` or a place
around it as a whole. A call that passes one window for both is then refused
by EFF-5 [EFF-5]. `segment` says of which places of a parameter an index
selects a segment. -/
def Boundary.lengthsRead [ContractReads K] (b : Boundary T K)
    (segment : String → List RStep → Bool := fun _ _ => false) : Bool :=
  b.refParams.all fun x => b.refParams.all fun y => x == y || (b.measuresWritten y).all fun m =>
    let paths := (b.row.filter (·.root == x)).map (·.steps) ++ b.contractSteps x
    (paths.flatMap (lookupBases m (segment x))).all fun p => paths.any fun q => q.isPrefixOf p || q == p ++ [.measure m]

/-- The limit until #2070: every function of the source reads openly the
measure its lookups are compared by where another parameter's row may write it.
`PlaceApart` refuses a write of a measure beside a window part, a page or a
segment another root shows, and of a measure but the length beside an element,
though the two overlap nowhere [WIN-2], so of a function outside the limit the
store after a call is not described. Only the proof of `CallWritesApart`
(#1993) may use it. -/
def LookupLengthsRead [ContractReads K] (σ : StateSetting) (src : Source) (functions : Prog T K) : Bool :=
  src.fns.all fun f => (boundaryOf functions f.name).all fun b => b.lengthsRead (segmentAt σ f.name)

end Limit

end Kernel
