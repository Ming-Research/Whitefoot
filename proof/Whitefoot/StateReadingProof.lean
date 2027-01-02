module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Whitefoot.ArrayRows
public import Whitefoot.ReadTreesProof
public import Whitefoot.SourceRowsProof.Operands
public import Whitefoot.StateReading
public import Whitefoot.DescribeProof.MeasureCells
public import Whitefoot.StateTypesProof
public import Whitefoot.StatePlacesProof
public import Whitefoot.StateRowsProof
public import Whitefoot.TypeProof.Storage
public import Whitefoot.FirstCaseState
public import Whitefoot.SecondCaseState
public import Whitefoot.FirstCaseProof.Parses
public import Whitefoot.SecondCaseProof.Parses

/-!
# The readings of the two whole programs are true of them

`FirstCaseState.lean` and `SecondCaseState.lean` read each whole program's
types, declarations, contracts and operation table from its derivation tree.
`firstCaseReading` and `secondCaseReadingTrue` prove `StateReading` of them,
the condition a proof about a program's states takes of its reading. The types
are `StateTypesProof.lean`'s, the places `StatePlacesProof.lean`'s and the rows
`StateRowsProof.lean`'s. Neither program writes an invariant or a named
constant and neither has a range parameter, so those conjuncts say that the
readings give none.
-/

@[expose] public section


namespace Kernel

/-! ## Reading a source from its tree -/

theorem readSource_derived {kind : RecordKind} {bs : Bytes} {tree : Tree} {toks : List Tok}
    (h : judgeRecord kind bs = .derived tree toks) :
    ∀ d ∈ (readSource tree).decls, d.Readable := by
  intro d hd
  have hd' : d ∈ tree.kids.filterMap fun item => (item.kids.filter (·.prod != "")).head? := hd
  obtain ⟨item, hi, he⟩ := List.mem_filterMap.mp hd'
  obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp he
  have hm : d ∈ item.kids.filter (·.prod != "") := by rw [hr]; exact List.mem_cons_self
  obtain ⟨hk, node⟩ := List.mem_filter.mp hm
  exact ReadTrees.readable_of_derived h hi hk (by simpa using node)

theorem readSource_functions (tree : Tree) :
    ∀ f ∈ (readSource tree).fns, ∃ d ∈ (readSource tree).decls, d.prod = "fn_decl" ∧ readFn d = f := by
  intro f hf
  have hf' : f ∈ ((readSource tree).decls.filter (·.prod == "fn_decl")).map readFn := hf
  obtain ⟨d, hd, he⟩ := List.mem_map.mp hf'
  obtain ⟨hd, hp⟩ := List.mem_filter.mp hd
  exact ⟨d, hd, eq_of_beq hp, he⟩

/-- A function's declaration is the one found by its name, where no two
functions have one name. -/
theorem findDecl : ∀ {ds : List Tree} {d : Tree},
    ((ds.filter (·.prod == "fn_decl")).map fun e => (readFn e).name).Nodup → d ∈ ds → d.prod = "fn_decl" →
    ds.find? (fun e => e.prod == "fn_decl" && (readFn e).name == (readFn d).name) = some d
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | e :: ds, d, nd, h, hp => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [hp]
    · by_cases he : e.prod = "fn_decl"
      · have hf : (e :: ds).filter (·.prod == "fn_decl") = e :: ds.filter (·.prod == "fn_decl") := by
          simp [he]
        rw [hf, List.map_cons, List.nodup_cons] at nd
        have hne : (readFn e).name ≠ (readFn d).name := fun eq =>
          nd.1 (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨h, by simp [hp]⟩, eq.symm⟩)
        rw [List.find?_cons_of_neg (by simp [hne])]
        exact findDecl nd.2 h hp
      · have hf : (e :: ds).filter (·.prod == "fn_decl") = ds.filter (·.prod == "fn_decl") := by
          simp [he]
        rw [hf] at nd
        rw [List.find?_cons_of_neg (by simp [he])]
        exact findDecl nd h hp

/-! ## What the kernel decides of a source without invariants -/

section Facts

variable {σ : StateSetting} [DecidableEq σ.Ty]

/-- Whether an entry has a function's name, its parameters and which of them
are references, and each parameter's name is neither a referent's nor one a
statement declares. -/
def entryRead (sp : SourceStateParams σ) (f : SourceFn) : Bool :=
  (sp.entry f).any fun sig => sig.fn == f.name && sig.params.map (·.1) == f.params &&
    (sig.params.all fun p => p.2.2 == f.refParams.contains p.1) &&
    f.params.all fun x => (referentBinding x).isNone && !declaredInBody x

/-- Whether a call of a function reads its entry's parameters, and its
result's type once. -/
def declaredRead (sp : SourceStateParams σ) (f : SourceFn) : Bool :=
  match sp.declared f.name, sp.entry f with
  | some d, some sig => decide (d.params = f.params) &&
      decide (d.ctx.params = sig.params.map fun (x, ty, _) => (x, ty)) &&
      decide (d.ctx.results.map (·.2) = [d.resultTy])
  | some _, none => false
  | none, _ => true

/-- Whether a token that is a literal is a value of the type it is given. -/
def literalRead (sp : SourceStateParams σ) (t : Tok) : Bool :=
  match literalValue t with
  | .ok v => (sp.litTy v).all fun ty => σ.typed v ty
  | .error _ => true

/-- Whether an expression that calls a source function writes one argument for
each parameter. -/
def argumentsRead (prm : RowParams) (src : Source) (e : Tree) : Bool :=
  match e.kids with
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .function name => (src.fn? name).all fun g => (callArgs ck).length == g.params.length
    | _ => true
  | _ => true

/-- Whether the key of the row an expression calls, if it calls one, reads back
as the row and the call's type arguments. -/
def rowKeyRead (prm : RowParams) (src : Source) (e : Tree) : Bool :=
  match e.kids with
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .operation row => rowKeyParts (rowKeyOf row (callTargs ck)) == (row, callTargs ck)
    | _ => true
  | _ => true

/-- Whether an expression takes the value of no borrow of a place. -/
def borrowsPlain (prm : RowParams) (src : Source) (e : Tree) : Bool :=
  (valueOperands prm src e).all fun a => (borrowedOutright (atomExpr a)).isNone

/-- Whether no expression of the function's returns borrows a place. -/
def returnsOwned (f : SourceFn) : Bool :=
  (statementsOf f).all fun x => x.2.stmt.prod != "return_stmt" ||
    (x.2.stmt.kids.filter (·.prod == "expr")).all fun e => (borrowedOutright e).isNone

/-- Whether an expression that constructs a value without a field writes none. -/
def nullaryRead (prm : RowParams) (src : Source) (e : Tree) : Bool :=
  match e.kids with
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .construction _ [] => (callArgs ck).isEmpty
    | _ => true
  | _ => true

/-- Whether a source moves each part of a binding as an operand, out of no
element. -/
def partsDirect (src : Source) : Bool :=
  src.fns.all fun f => (fnPositions f).all fun pos =>
    match stmtAt f.body pos with
    | some s0 => (rowExprs s0.stmt).all fun e => ((operandsOf e).drop (updateOperands s0.stmt)).all directPart
    | none => true

theorem partsDirect_iff {src : Source} : PartsMovedDirectly src ↔ partsDirect src = true := by
  constructor
  · intro direct
    refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun pos here => ?_
    cases stands : stmtAt f.body pos with
    | none => rfl
    | some s0 =>
      exact List.all_eq_true.mpr fun e he => List.all_eq_true.mpr fun a ha => direct f hf pos here s0 stands e he a ha
  · intro all f hf pos here s0 stands e he a ha
    have at_ := List.all_eq_true.mp (List.all_eq_true.mp all f hf) pos here
    rw [stands] at at_
    exact List.all_eq_true.mp (List.all_eq_true.mp at_ e he) a ha

/-- What a reading must establish for a source without invariants or
separation certificates, including the layout of its range parameters. -/
structure ReadingFacts (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop where
  names : (src.fns.map (·.name)).Nodup
  roots : ∀ f ∈ src.fns, (bindingRoots f).Nodup
  entries : (src.fns.all (entryRead sp)) = true
  calls : (src.fns.all (declaredRead sp)) = true
  listed : ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig → sig.formed = true → sig.ListsRuns
  literals : (src.decls.all fun d => d.tokens.all (literalRead sp)) = true
  rowKeys : (src.fns.all fun f => (typedExprs f).all fun p => rowKeyRead prm src p.2) = true
  borrows : (src.fns.all fun f => (typedExprs f).all fun p => borrowsPlain prm src p.2) = true
  returned : src.fns.all returnsOwned = true
  nullary : (src.fns.all fun f => (typedExprs f).all fun p => nullaryRead prm src p.2) = true
  parts : partsDirect src = true
  copied : src.fns.all referencesCopied = true
  stored : (src.fns.all fun f => (typedExprs f).all fun x => borrowsStorage prm src f x.1 x.2) = true
  noHeader : (src.fns.all fun f => (statementsOf f).all fun x =>
    (x.2.stmt.kids.filter (·.prod == "header_invariant")).isEmpty) = true
  noLocal : (src.fns.all fun f => (statementsOf f).all fun x => x.2.stmt.prod != "invariant_stmt") = true
  noSeparation : (src.fns.all fun f => (statementsOf f).all fun x =>
    (x.2.stmt.kids.find? (·.prod == "apart_clause")).isNone) = true
  noCarried : (src.decls.all fun d => (d.kids.filter (·.prod == "type_invariant")).isEmpty) = true
  arguments : (src.fns.all fun f => (statementsOf f).all fun x =>
    (rowExprs x.2.stmt).all (argumentsRead prm src)) = true

/-- The two whole programs resolve calls in the source or the operation
table. Neither maps a call position to a supplied instance. -/
theorem noInstances {src : Source} {prm : RowParams}
    (empty : ∀ caller offset, prm.target caller offset = none) : InstanceArgumentsWritten src prm := by
  intro pt f pi marked e t as _ _ _ inst
  obtain ⟨offset, found⟩ := instanceOf?_target inst
  rw [empty] at found
  cases found

omit [DecidableEq σ.Ty] in
theorem noInstanceResults {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (empty : ∀ caller offset, prm.target caller offset = none) : InstanceResultsRead src prm sp := by
  intro f _ x _ t as d inst
  obtain ⟨offset, found⟩ := instanceOf?_target inst
  rw [empty] at found
  cases found

omit [DecidableEq σ.Ty] in
/-- A signature without range parameters owes no projected slot equations. -/
theorem listsRuns_of_empty {src : Source} {sp : SourceStateParams σ}
    (empty : (src.fns.all fun f => (sp.entry f).all fun sig => sig.ranges.isEmpty) = true)
    {f : SourceFn} (hf : f ∈ src.fns) {sig : EntrySig σ} (entered : sp.entry f = some sig) :
    sig.ListsRuns := by
  intro x t ty _ ranged
  have none := List.all_eq_true.mp empty f hf
  rw [entered, Option.all_some, List.isEmpty_iff] at none
  rw [none] at ranged
  cases ranged

/-- What the kernel decides, and what holds of a reading at every state,
value and type, make a reading that is true of a source without invariants
or separation certificates. -/
theorem StateReading.of_facts {tree : Tree} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (facts : ReadingFacts (readSource tree) prm sp)
    (instances : InstanceArgumentsWritten (readSource tree) prm)
    (instanceResults : InstanceResultsRead (readSource tree) prm sp)
    (parses : ∃ (kind : RecordKind) (bs : Bytes) (toks : List Tok), judgeRecord kind bs = .derived tree toks)
    (table : ∀ (row : String) (targs : List String) (ws : List Owned) (o : Op),
      OpFamily.ofSpelling? row = some (.op o) → prm.operation row targs ws = tableOperation row targs ws)
    (operation : ∀ (r : String) (ws : List Owned),
      σ.apply r ws = (prm.operation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption)
    (total : ∀ (path : List String) (row : String), prm.callee (readSource tree) path = .operation row →
      (sp.declared row).isSome = true → ∀ (targs : List String) (ws : List Owned) (why : String),
        prm.operation row targs ws = .error why → stuckOwner why ≠ some .operations)
    (occurrence : ∃ ownTy : σ.Ty → Option Ty,
      (∀ (t : σ.Ty) (bits : Nat) (signed : Bool) (w : Owned), ownTy t = some (.int bits signed) →
        σ.typed w t = true → ∃ z, w = .int bits signed z) ∧
      QueriesRead σ.toRelSetting ownTy ∧
      ∀ (st : State σ) (r : String) (args : List String) (inv : Inventory) (bounds : List Bound) (occ : Occurrence),
        sp.rowReading st r args = some (.occurrence inv bounds occ) →
        ∃ raw, readOccurrence ownTy st r args = some raw ∧ (occ = raw ∨ occ = withIntervals st args raw))
    (always : ∀ (st : State σ) (r : String) (args : List String), sp.rowReading st r args = some .always →
      ∀ ws : List Owned, ws.length = args.length →
        (∀ x w, (x, w) ∈ args.zip ws → ∃ t, st.tyOf (st.canon x) = some t ∧ σ.typed w t = true) →
        (σ.apply r ws).isSome = true)
    (lengths : ∀ (n : Nat) (z : Int) (ty : σ.Ty), σ.typed (.int 64 false z) ty = true → (n : Int) ≤ z →
      typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true)
    (contract : ∀ d ∈ (readSource tree).decls, d.prod = "fn_decl" → (readFn d).results.length = 1 →
      (sp.entry (readFn d)).map (·.contract) = readContract sp d ∧ (writtenContract d).isSome = true ∧
        (sp.declared (readFn d).name).isSome = true)
    (called : ∀ f ∈ (readSource tree).fns, ∀ d sig, sp.declared f.name = some d → sp.entry f = some sig →
      d.params = f.params → d.contract = sig.contract)
    (types : TypesRead (readSource tree) prm sp) (places : PlacesRead (readSource tree) prm sp)
    (rows : RowsRead (readSource tree) prm sp)
    (released : ∀ f ∈ (readSource tree).fns, ∀ (pt : SourcePt) (gone : List String), pt.fn = f.name →
      ∀ r ∈ releasedRoots prm pt gone, knownReference f r = false)
    (references : ∀ t u : σ.Ty, sp.refOf t = some u → σ.referent u = some t)
    (states : ∀ t u : σ.Ty, sp.stateOf t = some u → ∀ w, σ.typed w t = true → ∃ o, w = .handle o)
    (carries : ∀ t : σ.Ty, σ.carries t = []) (headers : ∀ f pos, sp.headerInvariants f pos = [])
    (locals : ∀ f pos, sp.localInvariant f pos = none) (separations : ∀ f pos, sp.separation f pos = none)
    (constants : ∀ x, σ.constant x = none)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    (words : ∀ z : Int, σ.typed (.int 64 false z) (σ.int 64 false) = true → inRange 64 false z = true)
    (step : sp.litTy (.int 64 false 1) = some (σ.int 64 false))
    (integers : ∀ (bits : Nat) (signed : Bool) (z : Int) (ty : σ.Ty), σ.typed (.int bits signed z) ty = true →
      ty = σ.int bits signed)
    (unmeasured : ∀ (bits : Nat) (signed : Bool) (m : String) (w : Owned),
      σ.measure (σ.int bits signed) m w = none)
    (cells : StateProof.SourceCells σ) (least : σ.theorySup = ObligationProblem.sup σ.toRelSetting)
    (direct : ∀ caller start, sp.formal caller start = none := by intros; rfl) :
    StateReading (readSource tree) prm sp bound where
  operationsDirect := fun e _ _ _ _ _ _ caller => DescribeProof.formalOf_empty direct caller e
  formalRows := by
    intro caller e name d found
    rw [DescribeProof.formalOf_empty direct caller e] at found
    cases found
  direct := DescribeProof.formalOf_empty direct
  table := table
  operation := operation
  instanceArguments := instances
  instanceResults := instanceResults
  parts := partsDirect_iff.2 facts.parts
  rowKeys := by
    intro f hf p hp ck row kids target
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.rowKeys f hf) p hp
    unfold rowKeyRead at h
    rw [kids] at h
    have h : (match resolveCall prm (readSource tree) (.node "call" ck) with
        | .operation row => rowKeyParts (rowKeyOf row (callTargs ck)) == (row, callTargs ck)
        | _ => true) = true := h
    rw [target] at h
    exact eq_of_beq h
  borrows := by
    intro f hf x hx a ha
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.borrows f hf) x hx
    unfold borrowsPlain at h
    exact Option.isNone_iff_eq_none.1 (List.all_eq_true.1 h a ha)
  returned := by
    intro f hf x hx kind e he
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.returned f hf) x hx
    rw [kind, bne_self_eq_false, Bool.false_or, List.all_eq_true] at h
    exact Option.isNone_iff_eq_none.1 (h e he)
  nullary := by
    intro f hf x hx ck tag kids target
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.nullary f hf) x hx
    unfold nullaryRead at h
    rw [kids] at h
    have h : (match resolveCall prm (readSource tree) (.node "call" ck) with
        | .construction _ [] => (callArgs ck).isEmpty
        | _ => true) = true := h
    rw [target] at h
    exact List.isEmpty_iff.1 h
  total := total
  occurrence := occurrence
  always := always
  lengths := lengths
  derived := by
    obtain ⟨_, _, _, h⟩ := parses
    exact readSource_derived h
  functions := readSource_functions tree
  functionKeys := facts.names
  keys := facts.roots
  entry := by
    intro f hf
    have h := List.all_eq_true.mp facts.entries f hf
    unfold entryRead at h
    cases he : sp.entry f with
    | none => rw [he] at h; exact absurd h (by simp)
    | some sig =>
      rw [he] at h
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      exact ⟨sig, rfl, h.1.1.1, h.1.1.2, h.1.2⟩
  contract := contract
  declared := by
    intro f hf d hd
    have h := List.all_eq_true.mp facts.calls f hf
    unfold declaredRead at h
    cases he : sp.entry f with
    | none => rw [hd, he] at h; exact absurd h (by simp)
    | some sig =>
      rw [hd, he] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨sig, rfl, h.1.1, called f hf d sig hd he h.1.1, h.1.2, h.2⟩
  listed := facts.listed
  routeNames := by
    intro _ _ _ _ _ _ _ b _
    rw [constants b.bound]
    rfl
  literals := by
    intro d hd t ht v ty hv hty
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.literals d hd) t ht
    unfold literalRead at h
    rw [hv] at h
    simp only [hty, Option.all_some] at h
    exact h
  types := types
  places := places
  rows := rows
  known := ⟨List.all_eq_true.mp facts.copied, released,
    fun f hf => List.all_eq_true.mp (List.all_eq_true.mp facts.stored f hf)⟩
  references := references
  states := states
  carried := by
    have none : ∀ d ∈ (readSource tree).decls, writtenInvariants d = some [] := by
      intro d hd
      have h := List.all_eq_true.mp facts.noCarried d hd
      unfold writtenInvariants
      rw [List.isEmpty_iff.mp h]
      rfl
    exact ⟨fun d hd => by rw [none d hd]; rfl, fun _ => carries⟩
  carriers := fun t bare => absurd (carries t) bare
  headers := by
    unfold HeadersRead
    intro f hf x hx
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.noHeader f hf) x hx
    refine ⟨[], ?_, headers f x.1⟩
    rw [List.isEmpty_iff.mp h]
    rfl
  locals := by
    unfold LocalsRead
    intro f hf x hx
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.noLocal f hf) x hx
    have hne : x.2.stmt.prod ≠ "invariant_stmt" := by simpa using h
    rw [ite_eq_right hne]
    exact locals f x.1
  separations := by
    unfold SeparationsRead
    intro f hf x hx
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.noSeparation f hf) x hx
    rw [Option.isNone_iff_eq_none.mp h]
    exact separations f x.1
  constants := by
    intro x ty k h
    rw [constants x] at h
    exact absurd h (by simp)
  counts := counts
  words := words
  step := step
  arguments := by
    intro f hf x hx e he ck kids name g callee found
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp facts.arguments f hf) x hx) e he
    simp only [argumentsRead, kids, callee, found, Option.all_some, beq_iff_eq] at h
    exact h
  integers := integers
  unmeasured := unmeasured
  cells := cells
  least := least
  parameters := by
    intro f hf x hx
    have h := List.all_eq_true.mp facts.entries f hf
    unfold entryRead at h
    cases he : sp.entry f with
    | none => rw [he] at h; exact absurd h (by simp)
    | some sig =>
      rw [he] at h
      simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true] at h
      have own := h.2 x hx
      simp only [Bool.not_eq_true', Option.isNone_iff_eq_none] at own
      exact own
  required := by
    intro f _ sig d _ _ x c h
    -- No type carries an invariant, so there is no position of a requirement.
    unfold invariantPositions at h
    dsimp only at h
    exfalso
    rcases List.mem_append.1 h with h | h
    · split at h
      · cases h
      · obtain ⟨⟨_, ty⟩, _, h⟩ := List.mem_flatMap.1 h
        obtain ⟨_, h, _⟩ := List.mem_map.1 h
        rcases List.mem_append.1 h with h | h
        · have h : _ ∈ σ.carries ty := h
          rw [carries ty] at h
          cases h
        · cases hr : σ.toRelSetting.referent ty with
          | none =>
            rw [hr] at h
            cases h
          | some t =>
            rw [hr] at h
            have h : _ ∈ σ.carries t := h
            rw [carries t] at h
            cases h
    · split at h
      · cases h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_flatMap.1 h
          obtain ⟨_, _, same⟩ := List.mem_map.1 h
          cases same
        · obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_flatMap.1 h
          dsimp only at h
          split at h
          · obtain ⟨_, _, same⟩ := List.mem_map.1 h
            cases same
          · cases h

end Facts

/-! ## The two settings' types -/

/-- A value of a `Shared` type is a handle. -/
theorem mtTyped_shared {w : Owned} {t : List Ty} {c : List CArg} {f : List FnTy}
    (h : mtTyped w (.owned (.named (.prelude "Shared") t c f)) = true) : ∃ o, w = .handle o := by
  unfold mtTyped at h
  split at h
  · rename_i heq
    cases heq
  · rename_i k t' heq
    cases heq
    exact absurd h (by simp [show (Ty.named (.prelude "Shared") t c f == Ty.bool) = false from rfl])
  · rename_i heq
    cases heq
  · rename_i o _ _ _ _
    exact ⟨o, rfl⟩
  · rename_i t' heq
    cases heq
    exact absurd h (by simp [show (Ty.named (.prelude "Shared") t c f == exitStatusTy) = false from rfl])
  · exact absurd h (by simp)

/-- Each value of `u64` is a value of the type. -/
theorem mtTyped_u64 {z : Int} (h : inRange 64 false z = true) :
    mtTyped (.int 64 false z) (.owned (.int 64 false)) = true := by
  simp [inRange] at h
  simp [mtTyped, MT.range]
  omega

/-- A value of the type is one of `u64`. -/
theorem mtTyped_inRange {z : Int} (h : mtTyped (.int 64 false z) (.owned (.int 64 false)) = true) :
    inRange 64 false z = true :=
  (inRange_iff IntTy.u64 z).2 (mtTyped_word.1 h)

/-- An integer is a value of its own type alone. -/
theorem mtTyped_integer {bits : Nat} {signed : Bool} {z : Int} {t : MT}
    (h : mtTyped (.int bits signed z) t = true) : t = .owned (.int bits signed) := by
  unfold mtTyped at h
  split at h
  · rename_i b s z' t u heq
    cases heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, _⟩ := h
    rfl
  · rename_i heq
    cases heq
  · rename_i heq
    cases heq
  · rename_i heq
    cases heq
  · rename_i heq
    cases heq
  · exact absurd h (by simp)

theorem secondCaseTyped_integer {bits : Nat} {signed : Bool} {z : Int} {t : MT}
    (h : secondCaseTyped (.int bits signed z) t = true) : t = .owned (.int bits signed) := by
  unfold secondCaseTyped at h
  split at h
  · exact absurd h (by simp [Owned.arraySlots])
  · exact mtTyped_integer h

theorem secondCase_unmeasured {bits : Nat} {signed : Bool} {m : String} {w : Owned} :
    secondCaseRelSetting.measure (.owned (.int bits signed)) m w = none := by
  show (if (m == "len") = true then (lengthOf? (.owned (.int bits signed)) w).map Int.ofNat else none) = none
  split <;> rfl

theorem ownedTy_some {t : MT} {u : Ty} (h : t.ownedTy? = some u) : t = .owned u := by
  cases t with
  | owned t => exact congrArg MT.owned (Option.some.inj h)
  | ref k => exact absurd h (by simp [MT.ownedTy?])
  | unread r => exact absurd h (by simp [MT.ownedTy?])

theorem isInt_eq {t : MT} {bits : Nat} {signed : Bool} (h : t.isInt bits signed = true) :
    t = .owned (.int bits signed) := by
  unfold MT.isInt at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · exact absurd h (by simp)

theorem firstCaseRefOf_some {t u : MT} (h : firstCaseRefOf t = some u) : ∃ s, t = .owned s ∧ u = .ref (.one s) := by
  cases t with
  | owned s => exact ⟨s, rfl, (Option.some.inj h).symm⟩
  | ref k => exact absurd h (by simp [firstCaseRefOf])
  | unread r => exact absurd h (by simp [firstCaseRefOf])

theorem occurrence_of_map {σ : StateSetting} {ownTy : σ.Ty → Option Ty} {st : State σ} {r : String}
    {args : List String} {inv : Inventory} {bounds : List Bound} {occ : Occurrence}
    (h : (readOccurrence ownTy st r args).map (RowReading.occurrence (Inventory.of []) []) = some (RowReading.occurrence inv bounds occ)) :
    readOccurrence ownTy st r args = some occ := by
  obtain ⟨o, ho, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact ho

theorem not_always_of_map {σ : StateSetting} {ownTy : σ.Ty → Option Ty} {st : State σ} {r : String}
    {args : List String}
    (h : (readOccurrence ownTy st r args).map (RowReading.occurrence (Inventory.of []) []) = some RowReading.always) : False := by
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
  cases he

theorem firstCaseStateOf_handle {t u : MT} (h : firstCaseStateOf t = some u) {w : Owned} (hw : mtTyped w t = true) :
    ∃ o, w = .handle o := by
  unfold firstCaseStateOf at h
  split at h
  · exact mtTyped_shared hw
  · exact absurd h (by simp)

/-! ## The operation table's queries -/

local instance suffixDecEq : DecidableEq Ty := Ty.decEq

theorem intSuffixes_named : ∀ e ∈ intSuffixes, numTyNamed? e.1 = some (.int e.2.1 e.2.2) := by
  decide +kernel

theorem named_suffix {n : String} {T : MT} {t : Ty}
    (h : ((intSuffixes.find? (·.1 == n)).map fun (_, bits, signed) => MT.owned (.int bits signed)) = some T)
    (ht : T.ownedTy? = some t) : numTyNamed? n = some t := by
  obtain ⟨⟨m, b, s⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  dsimp only at he
  subst he
  cases ht
  have hn : m = n := by simpa using List.find?_some hf
  subst hn
  exact intSuffixes_named _ (List.mem_of_find?_eq_some hf)

theorem rowValue_back {q : String} {ts tys : List MT} {vs : List Val} {v : Val}
    (h : (match ts.mapM MT.ownedTy?, tys.mapM MT.ownedTy? with
      | some ts, some us => opRowValue q ts us vs
      | _, _ => none) = some v) :
    ∃ ts' tys', ts.mapM MT.ownedTy? = some ts' ∧ tys.mapM MT.ownedTy? = some tys' ∧
      opRowValue q ts' tys' vs = some v := by
  split at h
  · rename_i a b h1 h2
    exact ⟨a, b, h1, h2, h⟩
  · exact absurd h (by simp)

theorem firstCaseQueries : QueriesRead firstCaseRelSetting MT.ownedTy? where
  ints _ _ := rfl
  named h ht := named_suffix h ht
  value h := rowValue_back h

theorem secondCaseQueries : QueriesRead secondCaseRelSetting MT.ownedTy? where
  ints _ _ := rfl
  named h ht := named_suffix h ht
  value h := rowValue_back h

theorem mtTyped_count {n : Nat} {z : Int} {t : MT} (h : mtTyped (.int 64 false z) t = true) (hn : (n : Int) ≤ z) :
    mtTyped (.int 64 false n) (.owned (.int 64 false)) = true := by
  refine mtTyped_word.2 (IntTy.mem_iff.2 ?_)
  have hz : z ≤ (2 : Int) ^ 64 - 1 := by
    unfold mtTyped at h
    split at h
    · rename_i b s z' t u heq
      cases heq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hr⟩ := h
      have hr' : (decide ((0 : Int) ≤ z) && decide (z ≤ (2 : Int) ^ 64 - 1)) = true := hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
      exact hr'.2
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
    · exact absurd h (by simp)
  have l : IntTy.u64.lo = 0 := rfl
  have u : IntTy.u64.hi = (2 : Int) ^ 64 - 1 := rfl
  rw [l, u]
  exact ⟨Int.natCast_nonneg n, Int.le_trans hn hz⟩

theorem firstCase_lengths (n : Nat) (z : Int) (t : MT) (h : mtTyped (.int 64 false z) t = true) (hn : (n : Int) ≤ z) :
    typedHeld firstCaseStateSetting (.owned (.int 64 false n)) (MT.owned (.int 64 false)) = true := by
  have hw := mtTyped_count h hn
  have hr : inTypeRange firstCaseStateSetting (.owned (.int 64 false n)) (MT.owned (.int 64 false)) = true := by
    have h1 : (decide ((0 : Int) ≤ n) && decide ((n : Int) ≤ (2 : Int) ^ 64 - 1)) = true := hw
    exact h1
  unfold typedHeld
  rw [hr, Bool.true_and]
  exact hw

theorem secondCase_lengths (n : Nat) (z : Int) (t : MT) (h : secondCaseTyped (.int 64 false z) t = true)
    (hn : (n : Int) ≤ z) :
    typedHeld secondCaseStateSetting (.owned (.int 64 false n)) (MT.owned (.int 64 false)) = true := by
  have hw : mtTyped (.int 64 false n) (.owned (.int 64 false)) = true := by
    unfold secondCaseTyped at h
    split at h
    · exact absurd h (by simp [Owned.arraySlots])
    · exact mtTyped_count h hn
  have hr : inTypeRange secondCaseStateSetting (.owned (.int 64 false n)) (MT.owned (.int 64 false)) = true := by
    have h1 : (decide ((0 : Int) ≤ n) && decide ((n : Int) ≤ (2 : Int) ^ 64 - 1)) = true := hw
    exact h1
  unfold typedHeld
  rw [hr, Bool.true_and]
  exact hw

/-! ## The operations a call of either program resolves to -/

/-- The operation table gives the host function no row, so an application of
it that the host's own row does not take stops for a name of no row. -/
theorem exitStatus_total {targs : List String} {ws : List Owned} {why : String}
    (h : tableOperation "std::process::exit_status" targs ws = .error why) : stuckOwner why ≠ some .operations := by
  have e : tableOperation "std::process::exit_status" targs ws =
      .error s!"{"std::process::exit_status"} names no row of the operation table" := by
    unfold tableOperation
    rw [spelled_exit]
  rw [e] at h
  injection h with h
  subst h
  decide +kernel

theorem arrayFilled_total {targs : List String} {ws : List Owned} {why : String}
    (h : arrayFilledRow targs ws = .error why) : stuckOwner why ≠ some .operations := by
  unfold arrayFilledRow at h
  split at h
  · split at h
    · split at h
      · cases h
      · injection h with h; subst h; decide +kernel
    · injection h with h; subst h; decide +kernel
  · injection h with h; subst h; decide +kernel

/-! ## The bindings an edge releases -/

theorem released_place {prm : RowParams} {pt : SourcePt} {gone : List String} {r : String}
    (h : r ∈ releasedRoots prm pt gone) :
    ∃ act w, (Place.binding act r, w) ∈ prm.release pt ([], 0) gone := by
  unfold releasedRoots at h
  obtain ⟨⟨⟨root, path⟩, w⟩, mem, e⟩ := List.mem_filterMap.1 h
  dsimp only at e
  split at e
  · next a r' =>
    cases e
    exact ⟨a, w, mem⟩
  · cases e

/-! ## The first case -/

private theorem firstCase_total (path : List String) (row : String)
    (hc : firstCaseParams.callee firstCaseSource path = .operation row) (targs : List String) (ws : List Owned)
    (why : String) (h : firstCaseParams.operation row targs ws = .error why) : stuckOwner why ≠ some .operations := by
  have hr : row = "std::process::exit_status" := by
    unfold firstCaseParams at hc
    dsimp only at hc
    split at hc
    · split at hc
      · cases hc
      · split at hc <;> cases hc
    · cases hc; rfl
    · cases hc
  subst hr
  unfold firstCaseParams at h
  dsimp only at h
  split at h <;> first | exact exitStatus_total h | cases h

theorem firstCaseReadingFacts :
    ReadingFacts firstCaseSource firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) where
  names := by decide +kernel
  roots := by decide +kernel
  entries := by decide +kernel
  calls := by decide +kernel
  listed := fun _ hf _ entered _ => listsRuns_of_empty
    (src := firstCaseSource) (sp := stateParamsOf firstCaseParams firstCaseSource) (by decide +kernel) hf entered
  literals := by decide +kernel
  rowKeys := by decide +kernel
  borrows := by decide +kernel
  returned := by decide +kernel
  nullary := by decide +kernel
  parts := by decide +kernel
  copied := by decide +kernel
  stored := by decide +kernel
  noHeader := by decide +kernel
  noLocal := by decide +kernel
  noSeparation := by decide +kernel
  noCarried := by decide +kernel
  arguments := by decide +kernel

/-- No function of the first case writes a contract, and each has the one
result its entry names. -/
private theorem firstCase_noContract : ∀ d ∈ firstCaseSource.decls, d.prod = "fn_decl" →
    (d.kids.find? (·.prod == "contract_block")).isNone = true ∧
      (readFn d).results = [((firstCaseResult firstCaseSource (readFn d).name).map Prod.fst).getD ""] := by
  decide +kernel

private theorem firstCase_noHostName : ∀ f ∈ firstCaseSource.fns, f.name ≠ "std::process::exit_status" := by
  decide +kernel

private theorem firstCase_called : ∀ d ∈ firstCaseSource.decls, d.prod = "fn_decl" →
    (firstCaseDeclared firstCaseSource (readFn d).name).isSome = true := by
  decide +kernel

/-- An edge releases no reference of the first case that the source fixes the
referent of. -/
private theorem firstCase_released : ∀ f ∈ firstCaseSource.fns, ∀ (pt : SourcePt) (gone : List String),
    pt.fn = f.name → ∀ r ∈ releasedRoots firstCaseParams pt gone, knownReference f r = false := by
  intro f hf pt gone here r hr
  obtain ⟨act, w, hp⟩ := released_place hr
  have hp : (Place.binding act r, w) ∈ releasesOf firstCaseLive pt ([], 0) gone := hp
  unfold releasesOf at hp
  obtain ⟨b, _, h⟩ := List.mem_filterMap.1 hp
  obtain ⟨⟨k, t⟩, found, e⟩ := Option.map_eq_some_iff.1 h
  have same : Root.binding ([], 0) b = Root.binding act r := congrArg (fun x => x.1.root) e
  cases same
  have key : k = (pt.fn, r) := eq_of_beq (by have is := List.find?_some found; exact is)
  subst key
  have all : (firstCaseSource.fns.all fun f => firstCaseLive.all fun x =>
      x.1.1 != f.name || !knownReference f x.1.2) = true := by decide +kernel
  have h := List.all_eq_true.1 (List.all_eq_true.1 all f hf) _ (List.mem_of_find?_eq_some found)
  simpa [here] using h

/-- The reading of the first case is true of it. -/
theorem firstCaseReading (bound : List (String × Owned)) :
    StateReading firstCaseSource firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) bound := by
  refine StateReading.of_facts (tree := firstCaseTree) firstCaseReadingFacts
    (noInstances (fun _ _ => rfl)) (noInstanceResults (fun _ _ => rfl)) ?_ firstCase_table (fun _ _ => rfl)
    (fun path row hc _ => firstCase_total path row hc) ?_ ?_ firstCase_lengths ?_ ?_ firstCaseTypes_read firstCasePlaces_read firstCaseRows_read firstCase_released ?_ ?_
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => mtTyped_u64) (fun _ => mtTyped_inRange) rfl
    (fun _ _ _ _ => mtTyped_integer) (fun _ _ _ _ => rfl) StateProof.firstCaseCells rfl
  · obtain ⟨toks, h⟩ := firstCaseParses
    exact ⟨_, _, toks, h⟩
  · refine ⟨MT.ownedTy?, ?_, firstCaseQueries, fun _ _ _ _ _ occ h => ⟨occ, occurrence_of_map h, .inl rfl⟩⟩
    intro t bits signed w ht hw
    cases ownedTy_some ht
    exact mtTyped_int hw
  · exact fun _ _ _ h => (not_always_of_map h).elim
  · intro d hd hp _
    obtain ⟨hn, hr⟩ := firstCase_noContract d hd hp
    have hw : writtenContract d = some
        { params := (readFn d).params,
          result := ((firstCaseResult firstCaseSource (readFn d).name).map Prod.fst).getD "",
          requires := [], ensures := [] } := by
      unfold writtenContract
      rw [Option.isNone_iff_eq_none.mp hn]
      simp [hr]
    exact ⟨by unfold readContract; rw [hw]; rfl, by rw [hw]; rfl, firstCase_called d hd hp⟩
  · intro f hf d sig hd he hp
    have hd' : firstCaseDeclared firstCaseSource f.name = some d := hd
    unfold firstCaseDeclared at hd'
    rw [ite_eq_right (by simpa using firstCase_noHostName f hf)] at hd'
    split at hd'
    · rename_i g r t _ hres
      cases hd'
      cases he
      have hp' : g.params = f.params := hp
      show ({ params := g.params, result := r, requires := [], ensures := [] } : Contract) =
        { params := f.params, result := ((firstCaseResult firstCaseSource f.name).map Prod.fst).getD "",
          requires := [], ensures := [] }
      rw [hres, hp']
      rfl
    · exact absurd hd' (by simp)
  · intro t u h
    obtain ⟨s, rfl, rfl⟩ := firstCaseRefOf_some h
    rfl
  · intro t u h w hw
    exact firstCaseStateOf_handle h hw

/-! ## The second case -/

private theorem secondCase_total (path : List String) (row : String)
    (hc : secondCaseParams.callee secondCaseSource path = .operation row) (targs : List String) (ws : List Owned)
    (why : String) (h : secondCaseParams.operation row targs ws = .error why) : stuckOwner why ≠ some .operations := by
  have hr : row = "std::process::exit_status" ∨ row = "array_filled" := by
    unfold secondCaseParams at hc
    dsimp only at hc
    split at hc
    · split at hc
      · cases hc
      · split at hc
        · cases hc; exact Or.inr rfl
        · cases hc
    · cases hc; exact Or.inl rfl
    · cases hc
  rcases hr with rfl | rfl
  · unfold secondCaseParams at h
    dsimp only at h
    split at h <;> first | exact exitStatus_total h | exact arrayFilled_total h | cases h
  · exact arrayFilled_total h

theorem secondCaseReadingFacts :
    ReadingFacts secondCaseSource secondCaseParams (secondCaseStateParams secondCaseSource) where
  names := by decide +kernel
  roots := by decide +kernel
  entries := by decide +kernel
  calls := by decide +kernel
  listed := fun _ hf _ entered _ => listsRuns_of_empty
    (src := secondCaseSource) (sp := secondCaseStateParams secondCaseSource) (by decide +kernel) hf entered
  literals := by decide +kernel
  rowKeys := by decide +kernel
  borrows := by decide +kernel
  returned := by decide +kernel
  nullary := by decide +kernel
  parts := by decide +kernel
  copied := by decide +kernel
  stored := by decide +kernel
  noHeader := by decide +kernel
  noLocal := by decide +kernel
  noSeparation := by decide +kernel
  noCarried := by decide +kernel
  arguments := by decide +kernel

private theorem secondCase_names :
    ((secondCaseSource.decls.filter (·.prod == "fn_decl")).map fun e => (readFn e).name).Nodup := by
  decide +kernel

private theorem secondCase_contracts : ∀ d ∈ secondCaseSource.decls, d.prod = "fn_decl" →
    (writtenContract d).isSome = true := by
  decide +kernel

private theorem secondCase_noHostName : ∀ f ∈ secondCaseSource.fns, f.name ≠ "std::process::exit_status" := by
  decide +kernel

private theorem secondCase_called : ∀ d ∈ secondCaseSource.decls, d.prod = "fn_decl" →
    (secondCaseDeclared secondCaseSource (readFn d).name).isSome = true := by
  decide +kernel

private theorem secondCase_noHostDecl : ∀ d ∈ secondCaseSource.decls, d.prod = "fn_decl" →
    ((readFn d).name == "std::process::exit_status") = false := by
  decide +kernel

/-- A declared function's result has the type the source names. -/
private theorem secondCase_resultTy {name : String} (hn : (name == "std::process::exit_status") = false)
    {c : Contract} (hc : secondCaseContract secondCaseSource name = some c) :
    (secondCaseDeclared secondCaseSource name).map (·.resultTy) =
      (secondCaseResult secondCaseSource name).map fun (_, t) => MT.owned t := by
  unfold secondCaseDeclared
  rw [hn, ite_eq_right Bool.false_ne_true, hc]
  cases secondCaseResult secondCaseSource name with
  | none => rfl
  | some _ => rfl

private theorem secondCase_entryContract (f : SourceFn) :
    ((secondCaseStateParams secondCaseSource).entry f).map (·.contract) =
      secondCaseContract secondCaseSource f.name := by
  show ((secondCaseContract secondCaseSource f.name).bind _).map _ = _
  cases secondCaseContract secondCaseSource f.name with
  | none => rfl
  | some _ => rfl

/-- An edge releases no reference of the second case that the source fixes the
referent of. -/
private theorem secondCase_released : ∀ f ∈ secondCaseSource.fns, ∀ (pt : SourcePt) (gone : List String),
    pt.fn = f.name → ∀ r ∈ releasedRoots secondCaseParams pt gone, knownReference f r = false := by
  intro f hf pt gone here r hr
  obtain ⟨act, w, hp⟩ := released_place hr
  have hp : (Place.binding act r, w) ∈ (gone.filter fun b => secondCaseLive.contains (pt.fn, b)).map fun b =>
    (Place.binding ([], 0) b, secondCaseWalk) := hp
  obtain ⟨b, hb, e⟩ := List.mem_map.1 hp
  have same : Root.binding ([], 0) b = Root.binding act r := congrArg (fun x => x.1.root) e
  cases same
  have live : (pt.fn, r) ∈ secondCaseLive := List.contains_iff_mem.1 (List.mem_filter.1 hb).2
  have all : (secondCaseSource.fns.all fun f => secondCaseLive.all fun x =>
      x.1 != f.name || !knownReference f x.2) = true := by decide +kernel
  have h := List.all_eq_true.1 (List.all_eq_true.1 all f hf) _ live
  simpa [here] using h

/-- The reading of the second case is true of it. -/
theorem secondCaseReadingTrue (bound : List (String × Owned)) :
    StateReading secondCaseSource secondCaseParams (secondCaseStateParams secondCaseSource) bound := by
  refine StateReading.of_facts (tree := secondCaseTree) secondCaseReadingFacts
    (noInstances (fun _ _ => rfl)) (noInstanceResults (fun _ _ => rfl)) ?_ secondCase_table
    (fun _ _ => rfl) (fun path row hc _ => secondCase_total path row hc) ?_ ?_
    secondCase_lengths ?_ ?_ secondCaseTypes_read secondCasePlaces_read secondCaseRows_read secondCase_released ?_ ?_
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => mtTyped_u64) (fun _ => mtTyped_inRange) rfl
    (fun _ _ _ _ => secondCaseTyped_integer) (fun _ _ _ _ => secondCase_unmeasured)
    StateProof.secondCaseCells rfl
  · obtain ⟨toks, h⟩ := secondCaseParses
    exact ⟨_, _, toks, h⟩
  · refine ⟨MT.ownedTy?, ?_, secondCaseQueries, ?_⟩
    · intro t bits signed w ht hw
      cases ownedTy_some ht
      exact mtTyped_int hw
    · intro st r args inv bounds occ h
      have h' : secondCaseRowReading st r args = some (.occurrence inv bounds occ) := h
      unfold secondCaseRowReading at h'
      split at h'
      · split at h' <;> exact absurd h' (by simp)
      · exact ⟨occ, occurrence_of_map h', .inl rfl⟩
  · intro st r args h ws hl hw
    have h' : secondCaseRowReading st r args = some .always := h
    unfold secondCaseRowReading at h'
    split at h'
    · rename_i hrow
      split at h'
      · rename_i hreads
        unfold arrayFilledReads at hreads
        split at hreads
        · rename_i t n x ty htargs hty
          obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
          have hty : st.tyOf (st.canon x) = some ty := hty
          obtain ⟨ty', hty', hw'⟩ := hw x w (by simp)
          rw [hty] at hty'
          cases hty'
          split at hreads
          · rename_i b s count hsuffix hcount
            have htyEq : ty = .owned (.int b s) := isInt_eq hreads
            subst htyEq
            obtain ⟨z, rfl⟩ := mtTyped_int hw'
            show ((secondCaseParams.operation (rowKeyParts r).1 (rowKeyParts r).2 [.int b s z]).toOption).isSome = true
            rw [eq_of_beq hrow, htargs]
            show ((arrayFilledRow [t, n] [.int b s z]).toOption).isSome = true
            unfold arrayFilledRow
            simp [hsuffix, hcount, Except.toOption]
          · exact absurd hreads (by simp)
        · exact absurd hreads (by simp)
      · exact absurd h' (by simp)
    · exact (not_always_of_map h').elim
  · intro d hd hp _
    refine ⟨?_, secondCase_contracts d hd hp, secondCase_called d hd hp⟩
    obtain ⟨c, hw⟩ := Option.isSome_iff_exists.mp (secondCase_contracts d hd hp)
    have hc : secondCaseContract secondCaseSource (readFn d).name = some (c.measures secondCaseRelSetting
        ((secondCaseParamTys secondCaseSource (readFn d).name).map fun (x, ty, _) => (x, ty))
        ((secondCaseResult secondCaseSource (readFn d).name).map fun (_, t) => MT.owned t)) := by
      unfold secondCaseContract secondCaseDecl
      rw [findDecl secondCase_names hd hp, Option.bind_some, hw, Option.map_some]
    have he : (secondCaseStateParams secondCaseSource).entry (readFn d) =
        (secondCaseContract secondCaseSource (readFn d).name).bind fun contract =>
          some { fn := (readFn d).name, params := secondCaseParamTys secondCaseSource (readFn d).name, contract,
                 ctx := {} } := rfl
    have hr : ((secondCaseStateParams secondCaseSource).declared (readFn d).name).map (·.resultTy) =
        (secondCaseResult secondCaseSource (readFn d).name).map fun (_, t) => MT.owned t :=
      secondCase_resultTy (secondCase_noHostDecl d hd hp) hc
    unfold readContract
    rw [hw, he, hc]
    exact congrArg (fun r => some (c.measures secondCaseRelSetting
      ((secondCaseParamTys secondCaseSource (readFn d).name).map fun (x, ty, _) => (x, ty)) r)) hr.symm
  · intro f hf d sig hd he _
    have hc : (some sig).map (·.contract) = secondCaseContract secondCaseSource f.name := by
      rw [← secondCase_entryContract f, he]
    have hd' : secondCaseDeclared secondCaseSource f.name = some d := hd
    unfold secondCaseDeclared at hd'
    rw [ite_eq_right (by simpa using secondCase_noHostName f hf), ← hc] at hd'
    cases hr : secondCaseResult secondCaseSource f.name with
    | none => rw [hr] at hd'; exact absurd hd' (by simp)
    | some rt =>
      rw [hr] at hd'
      cases hd'
      rfl
  · intro t u h
    obtain ⟨s, rfl, rfl⟩ := firstCaseRefOf_some h
    rfl
  · exact fun _ _ h => absurd h (by simp [secondCaseStateParams])

end Kernel
