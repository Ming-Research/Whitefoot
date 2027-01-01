module

public import Whitefoot.StateTypes
public import Whitefoot.StateCode
public import Whitefoot.Places
public import Whitefoot.Interfaces

/-!
# The effect rows and calls a reading gives are those the source writes

A call changes what its callee's row writes and tells its caller what the
callee's contract promises [CALL-6, EFF-5]. Part L8 takes both from the
setting (`rowWrites`, `rowPaths`, `rowOp`, `component`) and from the reader
(`declared`), so a proof that a call's continuation describes its return takes
that they are the program's. `RowsRead` ties each function's row to the
effects its declaration writes, entry by entry. It ties a component to the
calls the bodies make. What a declaration outside the source promises has no
body to check, so it holds of what the rows return (`supplied`).

An entry is compared by the tokens that write it. The same tokens write
several selections: a step in brackets an element or a segment, and a step
after a dot a field, a measure, a part of a window or a page. The type of what
the step is taken from says which one it is, by the cells REF-4 resolves a
selection with (`σ.rangeCells`), so `RowRegion.Selects` asks for the one that
type has, and that the setting's `rowSlots` give the slots those cells do.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-! ## The row of a statement -/

/-- What the row of a statement evaluates at a point (`sourceRowWith`): the
statement, restricted to the current expression at a result list's stage
(`listRow`), over held values where it moved a part first; and where it calls the guard of
an atomic statement, the test of what the guard returns. The scope and fuel
are those the row gives its walks. -/
def statementRead (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) :
    Option (Tree × List (String × String) × Nat) := do
  let pi ← posInfo f pt.pos
  match if pt.phase = guardCallPhase ∧ pi.stmt.prod = "atomic_stmt" then guardCall? prm src pt.fn pi.stmt else none with
  | some g => return (guardTest g, guardScope pi pt, pi.fuel)
  | none =>
  let stmt ← match listStage? prm src pt.fn pi.stmt pt.phase with
    | some (es, i, _) => es[i]?.map fun e => Tree.node "return_stmt" [e]
    | none => some pi.stmt
  match partMove? pi.scope stmt with
  | none => return (stmt, pi.scope, pi.fuel)
  | some m => return (m.stmt, m.names pt.pos ++ pi.scope, pi.fuel)

/-- Where a point's row calls no guard it evaluates the statement or the
expression of its stage. -/
theorem statementRead_plain {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {pi : PosInfo}
    (info : posInfo f pt.pos = some pi) (other : pt.phase = guardCallPhase → pi.stmt.prod ≠ "atomic_stmt") :
    statementRead prm src f pt = (do
      let stmt ← match listStage? prm src pt.fn pi.stmt pt.phase with
        | some (es, i, _) => es[i]?.map fun e => Tree.node "return_stmt" [e]
        | none => some pi.stmt
      match partMove? pi.scope stmt with
      | none => return (stmt, pi.scope, pi.fuel)
      | some m => return (m.stmt, m.names pt.pos ++ pi.scope, pi.fuel)) := by
  have off : ¬ (pt.phase = guardCallPhase ∧ pi.stmt.prod = "atomic_stmt") := fun h => other h.1 h.2
  unfold statementRead
  rw [info, Option.bind_eq_bind, Option.bind_some, ite_eq_right off]

/-- Where it calls a guard it evaluates the guard's test. -/
theorem statementRead_guard {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {pi : PosInfo} {g : Tree}
    (info : posInfo f pt.pos = some pi) (phase : pt.phase = guardCallPhase) (kind : pi.stmt.prod = "atomic_stmt")
    (call : guardCall? prm src pt.fn pi.stmt = some g) :
    statementRead prm src f pt = some (guardTest g, guardScope pi pt, pi.fuel) := by
  unfold statementRead
  rw [info, Option.bind_eq_bind, Option.bind_some, ite_eq_left ⟨phase, kind⟩, call]
  rfl

/-- The signature of a declared function, as a call of it reads it
(`CallInfo.sig`) and is compared by (`callCompared`): a parameter is a
reference where its type has a referent. -/
def DeclaredFn.sig (d : DeclaredFn σ) (fn : String) : EntrySig σ :=
  { fn, contract := d.contract, ctx := d.ctx,
    params := d.ctx.params.map fun (x, ty) => (x, ty, (σ.referent ty).isSome) }

/-! ## An effect row -/

/-- The tokens that write a step of an effect path [EFF-1]. -/
def SStep.rowTokens : SStep → List String
  | .field f => [".", f]
  | .payload v f => [".", v, ".", f]
  | .index i => ["[", i, "]"]

/-- The tokens that write a row's selection, where a row can write it: no
effect path names every element by a step. -/
def SRowSelection.rowTokens : SRowSelection → Option (List String)
  | .whole => some []
  | .measure "pages.len" => some [".", "pages", ".", "len"]
  | .measure m => some [".", m]
  | .interval lo hi => some ["[", lo, "..", hi, "]"]
  | .page i => some [".", "pages", "[", i, "]"]
  | .segment i => some ["[", i, "]"]
  | .window p => some [".", p]
  | .all => none

/-- The tokens that write a region after its parameter. -/
def RowRegion.rowTokens (r : RowRegion) : Option (List String) :=
  r.selection.rowTokens.map fun s => r.path.flatMap SStep.rowTokens ++ s ++ r.suffix.flatMap SStep.rowTokens

/-! ### A region as chapter 9 writes it -/

/-- The number a part of a value holds, as `wordAt` reads it in the store. -/
def wordIn (a : Owned) (i : Nat) : Option Nat :=
  match a.at? [i] with
  | some (.int _ _ n) => some n.toNat
  | _ => none

/-- The word that writes a window part [WIN-2]. -/
def partWord : WinPart → String
  | .next => "next"
  | .last => "last"
  | .filled => "filled"
  | .free => "free"

/-- A step of chapter 9's as the states declare it; none for the unknown
descendant of a loop-header summary, which no source writes [EFF-1]. -/
def declaredStep : RStep → Option DeclaredStep
  | .field f => some (.inl (.field f))
  | .payload v f => some (.inl (.payload v f))
  | .index i => some (.inl (.index i))
  | .measure m => some (.inr (.measure m))
  | .part w => some (.inr (.window (partWord w)))
  | .page k => some (.inr (.page k))
  | .range lo hi => some (.inr (.interval lo hi))
  | .below _ _ => none

theorem partWord_injective {v w : WinPart} (h : partWord v = partWord w) : v = w := by
  cases v <;> cases w <;> first | rfl | (exact absurd h (by decide))

theorem declaredStep_injective {a b : RStep} (written : (declaredStep a).isSome = true)
    (h : declaredStep a = declaredStep b) : a = b := by
  cases a <;> cases b <;> simp_all [declaredStep]
  exact partWord_injective h

/-- Whether a region is the declared path `p`. Tokens do not tell a field from a
measure or a part of a window, nor an element from a run of them. The steps of
`p` do, and the region with this path selects as they say. A segment is the one
selection a path writes as another: as an element (`SRowSelection.declared`). -/
def writtenAs (d : RowRegion) (p : List RStep) : Bool := decide (p.map declaredStep = d.declared.map some)

/-- Whether regions, each with its parameter, are these paths, each with its
own, in order. -/
def regionsWritten : List (String × RowRegion) → List (String × List RStep) → Bool
  | [], [] => true
  | (x, d) :: ds, (y, p) :: ps => x == y && writtenAs d p && regionsWritten ds ps
  | _, _ => false

theorem regionsWritten_left : ∀ {ds : List (String × RowRegion)} {ps : List (String × List RStep)},
    regionsWritten ds ps = true → ∀ {x : String} {d : RowRegion}, (x, d) ∈ ds → ∃ p, (x, p) ∈ ps ∧ writtenAs d p = true
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], h, _, _, _ => by simp [regionsWritten] at h
  | (y, e) :: ds, (z, q) :: ps, h, x, d, hd => by
    simp only [regionsWritten, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨same, here⟩, rest⟩ := h
    rcases List.mem_cons.mp hd with e' | hd
    · cases e'
      exact ⟨q, by rw [same]; exact List.mem_cons_self, here⟩
    · obtain ⟨p, hp, hw⟩ := regionsWritten_left rest hd
      exact ⟨p, List.mem_cons_of_mem _ hp, hw⟩

theorem regionsWritten_right : ∀ {ds : List (String × RowRegion)} {ps : List (String × List RStep)},
    regionsWritten ds ps = true → ∀ {x : String} {p : List RStep}, (x, p) ∈ ps →
      ∃ d, (x, d) ∈ ds ∧ writtenAs d p = true
  | _, [], _, _, _, h => absurd h List.not_mem_nil
  | [], _ :: _, h, _, _, _ => by simp [regionsWritten] at h
  | (y, e) :: ds, (z, q) :: ps, h, x, p, hp => by
    simp only [regionsWritten, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨same, here⟩, rest⟩ := h
    rcases List.mem_cons.mp hp with e' | hp
    · cases e'
      exact ⟨e, by rw [← same]; exact List.mem_cons_self, here⟩
    · obtain ⟨d, hd, hw⟩ := regionsWritten_right rest hp
      exact ⟨d, List.mem_cons_of_mem _ hd, hw⟩

/-- The entries of one category that a declaration's effect row writes, in
order, each its parameter and the tokens after it [EFF-1]. -/
def writtenEffects (decl : Tree) (category : String) : List (String × List String) :=
  match decl.kids.find? (·.prod == "effects") with
  | some es => (es.kids.filter fun e => e.prod == "effect" && hasLeaf e.kids category).filterMap fun e =>
      (e.kids.find? (·.prod == "effect_path")).bind fun p =>
        match p.tokens.map (·.text) with
        | x :: rest => some (x, rest)
        | [] => none
  | none => []

/-- The parameters a declaration writes as references to runs, each with its
kind: `&[T]` a contiguous one, `&Run<T>` one that may cross pages, and keyed selections [REF-4, PRE-1]. -/
def writtenRanges (decl : Tree) : List (String × RangeMode) :=
  (writtenParams decl).filterMap fun (x, n, kids) =>
    if hasLeaf kids "&" then
      if hasLeaf kids "[" then some (x, .contiguous)
      else if n.tokens.head?.any (fun t => t.text == "Run" || t.text == "Entries") then some (x, .run)
      else none
    else none

/-- Only the two REF-4 spellings capture a count. The shared run mode
of `writtenRanges` also represents the ordered entries selected by a key set. -/
def writtenCapturedLength (decl : Tree) (name : String) : Bool :=
  (writtenParams decl).any fun (x, n, kids) =>
    x == name && hasLeaf kids "&" &&
      (hasLeaf kids "[" || n.tokens.head?.any (·.text == "Run"))

/-! ## The selection an entry writes -/

/-- The part of a window a name after a dot writes [WIN-2]. -/
def windowPart? : String → Option WinPart
  | "next" => some .next
  | "last" => some .last
  | "filled" => some .filled
  | "free" => some .free
  | _ => none

/-- The setting's slots of a selection are those the type's cells give, in
every value of the type: `offs` gives the logical offsets from the value, its
length and its capacity. A selection of no element has no slot, and an
answer. -/
def SlotsGiven (σ : StateSetting) (tc : TypeCells σ.Ty) (t : σ.Ty) (sel : SRowSelection) (idx : String → Option Int)
    (offs : Owned → Nat → Nat → List Nat) : Prop :=
  ∀ w, σ.typed w t = true → ∃ n h c : Nat, w.at? [Layout.len] = some (.int 64 false n) ∧
    w.at? [Layout.head] = some (.int 64 false h) ∧ w.at? [Layout.cap] = some (.int 64 false c) ∧
    σ.rowSlots t w sel idx = some ((offs w n c).map ((tc.subscript t).slot h c))

/-- A selection is one its tokens write at the type `t`: a segment where a
subscript of `t` selects one, a page where `t` is paged, a window's part where
`t` is a window, and a name after a dot no field, a part no measure either.
The slots of the last three are those the cells give, at any positions that
are offsets. An interval takes offsets, and no path names every element by a
step. -/
def SRowSelection.SelectsAt (σ : StateSetting) (t : σ.Ty) : SRowSelection → Prop
  | .whole | .interval .. => True
  | .measure m => σ.field t m = none
  | .segment i => ∃ tc, σ.rangeCells = some tc ∧ tc.segmented t = true ∧
      ∀ (idx : String → Option Int) (k : Nat), idx i = some (k : Int) → SlotsGiven σ tc t (.segment i) idx fun w _ _ =>
        ((tc.segmentExtent t w k).map fun (a, b) => offsets a b).getD []
  | .page i => ∃ tc, σ.rangeCells = some tc ∧ 0 < tc.pageSize t ∧ σ.field t "pages" = none ∧
      ∀ (idx : String → Option Int) (k : Nat), idx i = some (k : Int) → SlotsGiven σ tc t (.page i) idx fun _ n _ =>
        offsets (k * tc.pageSize t) (min ((k + 1) * tc.pageSize t) n)
  | .window p => ∃ tc part, σ.rangeCells = some tc ∧ tc.window t = true ∧ σ.field t p = none ∧
      σ.hasMeasure t p = false ∧ windowPart? p = some part ∧
      ∀ idx, SlotsGiven σ tc t (.window p) idx fun _ n c => partOffsets part n c
  | .all => False

/-- Each subscript of a path from the type `t` selects an element, and so is
taken from a type whose subscript selects no segment. -/
def SubscriptsElements (σ : StateSetting) : σ.Ty → SPath → Prop
  | _, [] => True
  | t, s :: rest => (∀ i, s = .index i → ∀ tc, σ.rangeCells = some tc → tc.segmented t = false) ∧
      ∀ u, pathTy σ t [s] = some u → SubscriptsElements σ u rest

/-- An entry's steps and its selection are the ones its tokens write at the
types they are taken from, `t` being its parameter's referent's. -/
def RowRegion.Selects (σ : StateSetting) (r : RowRegion) (t : σ.Ty) : Prop :=
  SubscriptsElements σ t r.path ∧ ∀ base, pathTy σ t r.path = some base → r.selection.SelectsAt σ base ∧
    match r.selection with
    | .whole | .measure _ => SubscriptsElements σ base r.suffix
    | _ => ∀ el, σ.element base = some el → SubscriptsElements σ el r.suffix

/-- An entry that names a whole place below no subscript is read one way. -/
theorem RowRegion.selects_plain {σ : StateSetting} {r : RowRegion} (whole : r.selection = .whole)
    (path : r.path.subscripts = []) (suffix : r.suffix.subscripts = []) (t : σ.Ty) : r.Selects σ t := by
  have plain : ∀ (p : SPath) (t : σ.Ty), p.subscripts = [] → SubscriptsElements σ t p := by
    intro p
    induction p with
    | nil => exact fun _ _ => trivial
    | cons s rest ih =>
      intro t h
      cases s with
      | field f => exact ⟨fun _ e => (nomatch e), fun u _ => ih u h⟩
      | payload v f => exact ⟨fun _ e => (nomatch e), fun u _ => ih u h⟩
      | index i => exact absurd h (by simp [SPath.subscripts])
  obtain ⟨p, sel, s⟩ := r
  cases whole
  exact ⟨plain p t path, fun base _ => ⟨trivial, plain s base suffix⟩⟩

/-! ## The call graph -/

/-- The functions of the source a function's statements call or start. -/
def calledFns (prm : RowParams) (src : Source) (f : SourceFn) : List String :=
  (statementsOf f).flatMap fun (_, s) =>
    (ownNodes true ((s.tokens.length + 1) * 128) s).filterMap fun n =>
      if n.prod == "call" then
        match resolveCall prm src n with
        | .function g => some g
        | _ => none
      else none

/-- One function of the source calls another. -/
def SourceCalls (prm : RowParams) (src : Source) (a b : String) : Prop :=
  ∃ f ∈ src.fns, f.name = a ∧ b ∈ calledFns prm src f

/-! ## The condition -/

/-- The place context of a function's parameters as the source writes it: their
types, and those whose referent the declared row writes. -/
def writtenCtx (decl : Tree) (sig : EntrySig σ) : PlaceCtx σ.toRelSetting :=
  { params := sig.params.map fun p => (p.1, p.2.1), written := (writtenEffects decl "writes").map (·.1) }

/-- The operands of a declared operation carried out by the row. The machine
uses every written operand by position [OP-17]. The reading keeps them all,
in the order of the value parameters. A named argument supplies its own
name [GRAM-8], a positional operand gets one from the declaration. -/
structure InPlaceOperands (dc : DeclaredCall σ) (ck : List Tree) : Prop where
  operands : dc.args.map (·.2) = (callArgs ck).map (·.2)
  order : dc.args.map (·.1) = dc.decl.ctx.params.map (·.1)
  values : ∀ p ∈ dc.decl.ctx.params, σ.referent p.2 = none

/-- The rows, the call graph and the promises a reading gives are the
source's.

- `writes`, `reads`: a function's row writes and reads what its declaration
  writes, entry by entry [EFF-1].
- `placed`: each entry selects a place of the type its reference parameter
  refers to, by the selection its tokens write at that type, and the setting
  gives that selection's slots (`RowRegion.Selects`).
- `source`: a function of the source is no row of the operation table.
- `ranges`: a parameter is entered as a reference to a run exactly where it is
  written as one, and of the kind written [REF-4].
- `component`: a function's component is itself with each function that calls
  it and that it calls, through any number of calls [CALL-6].
- `entered`, `called`: the type invariants an entry takes as requirements are
  those of its parameters' types, and a call of the function owes them and
  gives those of what the row writes [REL-3].
- `atParameters`: at a parameter, an entry and a call name no other invariant
  than those of its type, a postcondition only where the row writes its
  referent [REL-3].
- `supplied`: where the rows carry out a declared function that is no
  function of the source, what its contract and its types promise holds of the
  result they return, wherever its requirements hold [CALL-6, HOST-1].
- `inPlace`: a declared function whose call a statement's row carries out where
  it stands is no function of the source, its signature is formed as a source
  function's is [REL-1], the reading preserves its operands (`InPlaceOperands`),
  and at operands of its parameters' types the call gives
  a value of the declared result's type [TYPE-5]. -/
structure RowsRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop where
  writes : ∀ d ∈ src.decls, d.prod = "fn_decl" →
    (σ.rowWrites (readFn d).name).map (fun w => (w.1, w.2.rowTokens)) =
      (writtenEffects d "writes").map fun w => (w.1, some w.2)
  reads : ∀ d ∈ src.decls, d.prod = "fn_decl" → ∀ x,
    (σ.rowPaths (readFn d).name x).map RowRegion.rowTokens =
      ((writtenEffects d "reads").filter (·.1 == x)).map fun w => some w.2
  placed : ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig → ∀ x r,
    ((x, r) ∈ σ.rowWrites f.name ∨ r ∈ σ.rowPaths f.name x) →
      ∃ p ∈ sig.params, p.1 = x ∧ p.2.2 = true ∧ ∃ t, σ.referent p.2.1 = some t ∧ r.typedAt σ t = true ∧
        r.Selects σ t
  source : ∀ f ∈ src.fns, σ.rowOp f.name = none
  ranges : ∀ d ∈ src.decls, d.prod = "fn_decl" → ∀ sig, sp.entry (readFn d) = some sig →
    sig.ranges = writtenRanges d
  component : ∀ f ∈ src.fns, ∀ g, g ∈ σ.component f.name ↔
    g = f.name ∨ (Relation.TransGen (SourceCalls prm src) f.name g ∧ Relation.TransGen (SourceCalls prm src) g f.name)
  entered : ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig →
    (invariantPositions σ.toRelSetting sig.ctx).filter (·.2.2 == .requirement) =
      (invariantPositions σ.toRelSetting { params := sig.params.map fun p => (p.1, p.2.1) }).filter
        (·.2.2 == .requirement)
  called : ∀ f ∈ src.fns, ∀ d, sp.declared f.name = some d →
    invariantPositions σ.toRelSetting d.ctx =
      invariantPositions σ.toRelSetting
        { d.ctx with written := (σ.rowWrites f.name).map (·.1), supplied := false }
  atParameters : ∀ d ∈ src.decls, d.prod = "fn_decl" → ∀ sig, sp.entry (readFn d) = some sig →
    (∀ x ∈ (readFn d).params, ∀ c k, (x, c, k) ∈ invariantPositions σ.toRelSetting sig.ctx →
      (x, c, k) ∈ invariantPositions σ.toRelSetting (writtenCtx d sig)) ∧
    ∀ g, sp.declared (readFn d).name = some g → ∀ x ∈ (readFn d).params, ∀ c k,
      (x, c, k) ∈ invariantPositions σ.toRelSetting g.ctx →
        (x, c, k) ∈ invariantPositions σ.toRelSetting (writtenCtx d sig)
  supplied : ∀ (info : CallInfo σ) (d : DeclaredFn σ), sp.declared info.callee = some d →
    src.fn? info.callee = none → info.contract = d.contract → info.ctx = d.ctx → info.resultTy = d.resultTy →
    ∀ (targs : List String) (ws : List Owned) (r : Owned) (params : List (RootEntry σ.toRelSetting))
      (result : RootEntry σ.toRelSetting) (store : Store) (history : σ.History),
      prm.operation info.callee targs ws = .ok r →
      params.map (fun e => (e.name, e.ty)) = d.ctx.params → params.map (·.held) = ws.map Held.owned →
      (∀ e ∈ params, typedHeld σ e.held e.ty = true) →
      ResultEntry σ info result → result.held = .owned r →
      ConstantsInStore σ.toRelSetting (returnFrame σ params result store store history) →
      (∀ s ∈ d.contract.requires,
        Holds σ.toRelSetting { returnFrame σ params result store store history with roots := params } s) →
      (∀ x c, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting d.ctx →
        Holds σ.toRelSetting { returnFrame σ params result store store history with roots := params }
          ((σ.carriedClause c).2.substMany [((σ.carriedClause c).1, .name x)])) →
      PostconditionsAtReturn σ info (returnFrame σ params result store store history) ∧
        InvariantsAtReturn σ info (returnFrame σ params result store store history) ∧
        rowExecuted σ info.callee params result store store = true
  inPlace : ∀ f ∈ src.fns, ∀ (pt : SourcePt) (stmt : Tree) (scope : List (String × String)) (fuel : Nat) (e : Tree)
      (dc : DeclaredCall σ) (ck : List Tree),
    statementRead prm src f pt = some (stmt, scope, fuel) → (rowExprs stmt).head? = some e →
    declaredCall? prm sp src pt.fn e = some dc → dc.endsRow = false → e.kids = [.node "call" ck] →
    src.fn? dc.callee = none ∧ (dc.decl.sig dc.callee).formed = true ∧ InPlaceOperands dc ck ∧
      ∀ (ws : List Owned) (r : Owned), TypedAs σ (dc.decl.ctx.params.map (·.2)) ws →
        prm.operation dc.callee (callTargs ck) ws = .ok r → σ.typed r dc.decl.resultTy = true

end Kernel
