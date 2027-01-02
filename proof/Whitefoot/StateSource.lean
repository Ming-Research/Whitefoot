module

public import Whitefoot.StateCode
public import Whitefoot.Rows
public import Whitefoot.OpJudgments

/-!
# What the symbolic code of a source reads, and the acts of its expressions

Part L8's symbolic code of a `Source` (`StateSourceCode.lean`) reads the
source's derivation tree beside the construct table's rows
(`Whitefoot/Rows.lean`). What the parts that type it, resolve its calls and
read its relations give it comes in as `SourceStateParams`, beside the rows'
own `RowParams`. This file gives those parameters and the acts that put the value
of an atom, a place or an expression in the state, in the order the rows make
their steps (`withAtom`, `withPlace`, `withSteps`, `withExpr`): a literal, the
read of a place, its subscript offsets first, field and payload steps being
steps of its path, a consuming read, a reference's
formation, to a place or to a run of elements after both its endpoints [REF-4], an operation row named by its spelling with the type arguments its
call writes, and a construction from its fields' values. A place reached through a
reference binding whose referent root the code knows reads that root. Through
any other reference it is read, and referred to again, by the reference's
value. A write of either is a write through the reference (`Act.through`).
-/

@[expose] public section


namespace Kernel

/-- A function a call names, as the call reads it [CALL-6]: its parameters in
order, its contract, its result's type, and the place context REL-3's rows
read of it, from which the type invariants it gives as postconditions come. -/
structure DeclaredFn (σ : StateSetting) where
  params : List String
  contract : Contract
  resultTy : σ.Ty
  ctx : PlaceCtx σ.toRelSetting := {}

/-- What the operation table (L5) says of an application a row's act makes:
an occurrence of one of its value rows, which OP-17 judges under the
nominal types and the type parameters' bounds in scope, or a row whose Domain
is always, for which it judges nothing. -/
inductive RowReading where
  | occurrence (inv : Inventory) (bounds : List Bound) (occ : Occurrence)
  | always

/-- What the symbolic code of a source reads from the parts that type its
expressions, resolve its calls and read its relations: what each function's
entry is given [STATE-6]; each function a call may name, by the name its
callee resolves to, a function of the source or a function a declaration
names that the rows carry out as an operation [CALL-6] (L6, L13); the type of
a literal's value, of an expression at a position, of a reference to a value
of a type, and of the state of the object a handle of a type names [SHARE-1]
(L3); each loop's header invariants, each invariant statement and each counted
loop's separation certificate, their measures read (L7); and what OP-17 judges of an operation (L5).

`formal` gives, for a call in a function that passes through one of its function
formals, the name of the formal's declaration, by the offset of the callee's
first token as `RowParams.target` has it. The caller is judged by that
declaration, while the function that runs is the one the instance binds [FN-4,
REL-6]. A call of a function by its own name has none. -/
structure SourceStateParams (σ : StateSetting) where
  entry : SourceFn → Option (EntrySig σ)
  declared : String → Option (DeclaredFn σ)
  litTy : Owned → Option σ.Ty
  exprTy : SourceFn → SPos → Tree → Option σ.Ty
  refOf : σ.Ty → Option σ.Ty
  stateOf : σ.Ty → Option σ.Ty
  headerInvariants : SourceFn → SPos → List HeaderInvariant
  localInvariant : SourceFn → SPos → Option LocalInvariant
  separation : SourceFn → SPos → Option SeparationCertificate
  /-- What the operation table says of a row's act in the state before it, by
  the act's row and operands. Acceptance refuses an act it does not read. -/
  rowReading : State σ → String → List String → Option RowReading
  formal : String → Nat → Option String := fun _ _ => none

/-! ## Rows by their names -/

/-- The name an act gives an operation row: the row's spelling or name, then
the type arguments its call writes [OP-17]. -/
def rowKeyOf (row : String) (targs : List String) : String := " ".intercalate (row :: targs)

/-- A text's characters split at each space, as `String.splitOn " "` splits
it, by structural recursion, so that the kernel reduces it. -/
def splitAtSpaces : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitAtSpaces cs with
    | w :: ws => if c == ' ' then [] :: w :: ws else (c :: w) :: ws
    | [] => [[c]]

/-- The row and the type arguments of a name `rowKeyOf` gives. -/
def rowKeyParts (r : String) : String × List String :=
  match (splitAtSpaces r.toList).map String.ofList with
  | row :: targs => (row, targs)
  | [] => (r, [])

/-- The occurrence a row's name (`rowKeyOf`) and the operands `args` make in a
state: the operands' types by `ownTy`, and each operand's value where the state
holds it as one value. An operand's interval is that value or none, so a
Domain judged by intervals is derived of constants only [OP-18]. -/
def readOccurrence {σ : StateSetting} (ownTy : σ.Ty → Option Ty) (st : State σ) (r : String)
    (args : List String) : Option Occurrence := do
  let (row, written) := rowKeyParts r
  let some (.op op) := OpFamily.ofSpelling? row | none
  let targs ← written.mapM numTyNamed?
  let tys ← args.mapM fun x => (st.tyOf (st.canon x)).bind ownTy
  let consts := args.map fun x =>
    match st.node? (st.canon x) with
    | some ⟨_, .val (.lit w), _⟩ => some w
    | _ => none
  let itvs := consts.map fun
    | some (.int _ _ z) => some ⟨z, z⟩
    | _ => none
  let floats := consts.map fun
    | some (.float _ b) => some b
    | _ => none
  return { op, targs, tys, consts, ctx := { tys, targs, itvs, floats } }

/-- The comparison a comparison row states of its two operands, by its
spelling [OP-17]. -/
def cmpOfRow : String → Option Cmp
  | "==" => some .eq
  | "!=" => some .ne
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | _ => none

/-- The truth row a row is, by its name [OP-17]. -/
def truthOfRow : String → Option TruthRow
  | "band" => some .band
  | "bor" => some .bor
  | "bxor" => some .bxor
  | "bnot" => some .bnot
  | _ => none

/-- A row's result facts: the exact `+` and `-` give that the result is the
sum or the difference of the operands, and the exact `*` with a constant
operand that it is that multiple of the other [OP-17]. -/
def exactRowFacts : String → List Term → Term → List Rel
  | "+", [a, b], r => [.cmp .eq r (.add a b)]
  | "-", [a, b], r => [.cmp .eq r (.sub a b)]
  | "*", [.lit b s c, x], r | "*", [x, .lit b s c], r => [.cmp .eq r (.mul (.lit b s c) x)]
  | _, _, _ => []

/-- The row whose two operands may stand in either order for its results to be
one value: the exact multiplication [STATE-3] (`tableOperation_mul_comm`). -/
def exactRowCommutes (r : String) : Bool := r == "*"

/-! ## Acts -/

/-- Where a point's acts read: each name in scope with its root; each
reference binding whose referent root the code knows, with that root, and
the place each refers to where the code knows it; the
type of a literal's value; the type of an expression there; and, for a place
that ends in a measure, the base it is taken of and how it is read
(`measured?`) [MSR-1]; how a subscript selects of a map (`RowParams.key`)
[OP-4]; and whether a root is a reference binding whose referent the source fixes
(`knownReference`). -/
structure ActReads (σ : StateSetting) where
  names : List (String × String)
  referent : String → Option String := fun _ => none
  place : String → Option ReferentPlace := fun _ => none
  litTy : Owned → Option σ.Ty
  exprTy : Tree → Option σ.Ty
  measure : Tree → Option (Tree × MeasureRead) := fun _ => none
  key : Tree → Option KeyOffset := fun _ => none
  storage : Tree → Option SelectorCells := fun _ => none
  fixed : String → Bool := fun _ => false

/-- A place as acts reach it: its root, the path below the root, and the
name of the reference value it is reached through, where its first step
selects a reference binding's referent or an earlier range step formed a run,
with the place that reference refers to where the code knows it. -/
structure PlaceAt where
  root : Option String
  path : SPath
  through : Option String := none
  referent : Option ReferentPlace := none

/-- What a run of elements is formed from [REF-4]: the root and the path of
the storage it lies in, where the code knows them, the kind of reference its
formation gives, and, for a part of another run or where the code does not know
them, the reference value its base is reached through, whose paths give the
place. The base is then at `below` from what that reference names. -/
structure RunSource where
  place : Option (String × SPath)
  mode : RangeMode
  parent : Option String := none
  below : SPath := []

/-- What the run a borrow of type `ty` names is formed from, its base being
at `q`. The root and the path of a run taken of another, or below a
reference whose referent is no whole root, are those of the place the
reference binding refers to, known where they name no wildcard, which is no
value of the state. Where they are not known, as below an element of a run,
the run is taken of the one place the reference value names. -/
def runSource {σ : StateSetting} (rd : ActReads σ) (run : RunBorrow) (q : PlaceAt) (ty : σ.Ty) :
    Option RunSource := do
  let baseTy ← rd.exprTy (.node "expr" [.node "atom" [run.base]])
  let mode ← (← σ.rangeCells).rangeKind baseTy
  let known := q.referent.filter fun r => !r.path.contains (.index "*")
  if (σ.referent ty).any (σ.sameTy baseTy) then
    guard q.path.isEmpty
    return { place := known.map fun r => (r.root, r.path), mode, parent := some (← q.through) }
  else
    match q.root with
    | some root => return { place := some (root, q.path), mode }
    | none =>
      match known.filter (!·.run) with
      | some r => return { place := some (r.root, r.path ++ q.path), mode }
      | none => return { place := none, mode, parent := some (← q.through), below := q.path }

/-- The number of selected entries belongs to the capture. Even when
the root is known, its ordinary field path cannot recover the selection, so
the reference to it is formed through the holder. -/
def PlaceAt.formationRoot (q : PlaceAt) (how : Option (Tree × MeasureRead)) : Option String :=
  match how with
  | some (_, .entries) => if q.path.isEmpty then q.root else none
  | _ => q.root

theorem PlaceAt.formationRoot_known {q : PlaceAt} {how : Option (Tree × MeasureRead)} {r : String}
    (h : q.formationRoot how = some r) : q.root = some r := by
  unfold formationRoot at h
  split at h
  · split at h
    · exact h
    · cases h
  · exact h

/-- The act that forms a reference to the place, of the type `ty`. -/
def PlaceAt.forming {σ : StateSetting} (q : PlaceAt) (name : String) (ty : σ.Ty)
    (how : Option (Tree × MeasureRead) := none) : Option (Act σ) :=
  match q.formationRoot how with
  | some root => some (.form name root q.path ty none)
  | none => q.through.map fun ref => .refPart name ref q.path ty

/-- The act that reads the place, named `name`: a read of its root, or, where
the code does not know that, a read through the reference. -/
def PlaceAt.reading {σ : StateSetting} (q : PlaceAt) (name : String) : Option (Act σ) :=
  match q.root with
  | some root => some (.read name root q.path)
  | none => q.through.map fun ref => .readThrough name ref q.path

/-- The act that writes the value `v` to the place, its version named `ver`:
through the reference it is reached through, whose value gives the root, or
of its root [STATE-3]. -/
def PlaceAt.writing {σ : StateSetting} (q : PlaceAt) (v ver : String) : Option (Act σ) :=
  match q.through with
  | some r => some (.through r q.path (.value v) ver)
  | none => q.root.map fun root => .write root q.path (.value v) ver

/-- A place step as a step of a symbolic path, a subscript or a range
standing for any value [STATE-5]: a field step `. IDENT`, an enum payload
step `. TYPEID . IDENT` or a subscript `[ atom ]`. A reference's referent step
has none: it leaves the root the path is below. -/
def wildStep (s : Tree) : Option SStep :=
  match s.kids with
  | [.leaf o, .leaf f] => if o.text == "." then some (.field f.text) else none
  | [.leaf o, .leaf v, .leaf o', .leaf f] =>
    if o.text == "." && o'.text == "." then some (.payload v.text f.text) else none
  | .leaf o :: _ => if o.text == "[" then some (.index "*") else none
  | _ => none

/-- The steps of a place below its base as a symbolic path with each
subscript standing for any offset [STATE-5], or nothing where a step is a
reference's referent step. A range step selects no place of its own: a
subscript of the run it forms selects one of the elements the run is of
[REF-4]. -/
def wildPath (steps : List Tree) : Option SPath :=
  (steps.filter fun s => !hasNode s.kids "range_tail").mapM wildStep

/-- After a range, only an element subscript resumes the ordinary place
walk (`withElement`). A terminal re-slice is handled by the borrow itself. -/
def runElementStep (s : Tree) : Bool :=
  match s.kids with
  | .leaf o :: a :: tail => o.text == "[" && a.prod == "atom" && !hasNode tail "range_tail"
  | _ => false

/-- Split a continuation at its last range. Each intervening run must
start its continuation with a relative subscript. The last run may end
the place, as when the place is itself a base to be typed. -/
def laterRun? (formed : Tree) (rest : List Tree) : Option (Tree × List Tree) := do
  let i ← ((List.range rest.length).reverse.find? fun i =>
    rest[i]?.any fun step => hasNode step.kids "range_tail")
  guard (rest.head?.any runElementStep)
  guard ((List.range i).all fun j =>
    !(rest[j]?.any fun step => hasNode step.kids "range_tail") || rest[j + 1]?.any runElementStep)
  let last := Tree.node formed.prod (formed.kids ++ rest.take (i + 1))
  return (last, rest.drop (i + 1))

/-- Starting at the first range of a place, return the borrow used for
its final selection and the steps relative to that borrow. -/
def runSuffix? (first : Tree) (rest : List Tree) : Option (Tree × List Tree) :=
  if rest.any (fun s => hasNode s.kids "range_tail") then laterRun? first rest
  else some (first, rest)

/-- The chosen borrow is a prefix of the same place, ending at a range.
The remaining steps have neither been skipped nor copied. -/
theorem runSuffix_parts {pr : String} {priorSteps rest tail : List Tree} {s last : Tree}
    (cut : runSuffix? (.node pr (priorSteps ++ [s])) rest = some (last, tail)) :
    ∃ mid t, s :: rest = mid ++ t :: tail ∧ last = .node pr ((priorSteps ++ mid) ++ [t]) ∧
      (hasNode s.kids "range_tail" = true → hasNode t.kids "range_tail" = true) := by
  unfold runSuffix? at cut
  split at cut
  · unfold laterRun? at cut
    obtain ⟨i, found, cut⟩ := Option.bind_eq_some_iff.1 cut
    have chosen : (rest[i]?.any fun step => hasNode step.kids "range_tail") = true := by
      have := List.find?_some found
      exact this
    obtain ⟨t, atI, ranged⟩ : ∃ t, rest[i]? = some t ∧ hasNode t.kids "range_tail" = true := by
      cases h : rest[i]? with
      | none => rw [h] at chosen; cases chosen
      | some t => rw [h] at chosen; exact ⟨t, rfl, chosen⟩
    obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp atI
    obtain ⟨_, _, cut⟩ := Option.bind_eq_some_iff.1 cut
    obtain ⟨_, _, cut⟩ := Option.bind_eq_some_iff.1 cut
    cases cut
    refine ⟨s :: rest.take i, t, ?_, ?_, fun _ => ranged⟩
    · have whole := List.take_append_drop i rest
      rw [List.drop_eq_getElem_cons lt, get] at whole
      exact congrArg (s :: ·) whole.symm
    · simp only [Tree.prod, Tree.kids, List.take_add_one, atI, Option.toList_some,
        List.append_assoc, List.cons_append, List.nil_append]
  · cases cut
    exact ⟨[], s, rfl, by rw [List.append_nil], id⟩

/-- Put the split back in the coordinates of the original place. -/
theorem placeSuffix_parts {p s last : Tree} {x : Tok} {steps rest tail : List Tree} {f : Tree → Bool}
    (kids : p.kids = .node "pbase" [.leaf x] :: steps)
    (after : steps.drop (steps.takeWhile f).length = s :: rest)
    (cut : runSuffix? (.node p.prod (p.kids.take ((steps.takeWhile f).length + 1) ++ [s])) rest =
      some (last, tail)) :
    ∃ above t, steps = above ++ t :: tail ∧
      last = .node p.prod ((.node "pbase" [.leaf x] :: above) ++ [t]) ∧
      (hasNode s.kids "range_tail" = true → hasNode t.kids "range_tail" = true) := by
  obtain ⟨mid, t, eq, shape, ranged⟩ := runSuffix_parts cut
  refine ⟨steps.take (steps.takeWhile f).length ++ mid, t, ?_, ?_, ranged⟩
  · rw [List.append_assoc, ← eq, ← after, List.take_append_drop]
  · rw [shape, kids, List.take_succ_cons, List.cons_append]

/-- The expression that borrows a place: the source's types give its type, a
reference to the place or to the run of elements it ends in. -/
def borrowOf (p : Tree) : Tree := .node "expr" [.node "atom" [.node "borrow_expr" [wordLeaf "&", p]]]

/-- The acts that select the entries of the map at `p` by the key set at `q`, a
reference value named `name` of the type of the borrow `e`, once the acts `as`
and `bs` have evaluated the two places: a reference to the map, a reference to
the set, the number of keys the set holds, read once, and the selection
[OP-4, PRE-1]. `m` and `set` are the places' trees, whose borrows give the
references' types. No name of the source stands for the two references. A set
is no reference binding, which cannot be borrowed itself [REF-1]. -/
def selectingActs {σ : StateSetting} (rd : ActReads σ) (name : String) (m set e : Tree)
    (as : List (Act σ)) (p : PlaceAt) (bs : List (Act σ)) (q : PlaceAt) : Option (List (Act σ)) := do
  guard !(q.through.isNone && q.root.any rd.fixed)
  let map ← p.forming (name ++ " map") (← rd.exprTy (borrowOf m))
  let keys ← q.forming (name ++ " set") (← rd.exprTy (borrowOf set))
  let ty ← rd.exprTy e
  return as ++ [map] ++ (bs ++ [keys]) ++ [.measureThrough (name ++ " count") (name ++ " set") [] "len",
    .entries name (name ++ " length") (name ++ " map") (name ++ " set") ty (.name (name ++ " count"))]

/-- The entries length takes precedence, as in the machine reader. -/
def ActReads.descriptorFor {σ : StateSetting} (rd : ActReads σ) (p : Tree) : Option DescriptorBorrow :=
  match rd.measure p with
  | some (_, .entries) => none
  | _ => descriptorBorrow? rd.storage p

/-- The place walk already evaluated the subscript. Take its value name
from the path, removing the selector from the storage path. -/
def RunSelector.target (path : SPath) : RunSelector → Option (SPath × String)
  | .segment => do
    let .index i ← path.getLast? | none
    return (path.dropLast, i)
  | .all => do
    guard (path.getLast? == some (.field "all"))
    return (path.dropLast, "")
  | .page _ => do
    let .index i ← path.getLast? | none
    guard (path.dropLast.getLast? == some (.field "pages"))
    return (path.dropLast.dropLast, i)

/-- A known storage root, including a known part reached through a
binding. An unresolved wildcard cannot supply a captured offset. -/
def PlaceAt.storageRoot (q : PlaceAt) : Option (String × SPath) :=
  match q.root with
  | some r => some (r, q.path)
  | none => do
    let rp ← q.referent
    guard (!rp.run && !rp.path.contains (.index "*"))
    return (rp.root, rp.path ++ q.path)

/-- The descriptor supplies a value at formation. The check in
`rangeAt` equates it with the number of initialized positions selected
in this store. It is never read again from a later version. -/
def descriptorActs {σ : StateSetting} (name root : String) (path : SPath) (ty : σ.Ty)
    (sel : RunSelector) (i : String) : List (Act σ) :=
  [.own (name ++ " extent") (σ.int 64 false),
   .formRange name (name ++ " length") root path ty (sel.capture i) (.name (name ++ " extent"))]

mutual
/-- The acts that put an atom's value in the state, named `name`, with the
value's name: a literal; a borrow, the formation of a reference to its place,
below another reference where that is how it is reached, or of a reference to
a run of its elements, after both endpoints' values [REF-4], or to the entries
of a map that a key set selects, after both their places (`selectingActs`);
a `move`'s read, which then leaves its binding without a value; a measure's
read (`measureActs`); a place's read. A `move` out of a proper part of a binding has none here: a read and a
consumption of the part leave the root, at the next arrival, a value with a
part missing, which is no value of its version's type (`storeTyped`). In an
in-place update the owner stays and the call's result fills the part [OP-12]
(`updateActs`); elsewhere the move ends the whole owner before the
statement's second row [WIN-3] (`partMoveActs`). -/
def atomActs {σ : StateSetting} (rd : ActReads σ) (name : String) : Nat → Tree → Option (List (Act σ) × String)
  | 0, _ => none
  | fuel + 1, a =>
    match a.kids with
    | [.leaf t] =>
      match literalValue t with
      | .ok v => (rd.litTy v).map fun ty => ([.lit name v ty], name)
      | .error _ => none
    | [.node "borrow_expr" [_, p]] =>
      match runBorrow? p with
      | some run => (runActs rd name fuel run (.node "expr" [a])).map fun (as, _) => (as, name)
      | none =>
        match entriesBorrow? rd.key p with
        | some (m, set) => do
          let (as, p) ← placeActs rd (name ++ " map") fuel m
          let (bs, q) ← placeActs rd (name ++ " set") fuel set
          return (← selectingActs rd name m set (.node "expr" [a]) as p bs q, name)
        | none => do
          let (as, q) ← placeActs rd name fuel p
          let ty ← rd.exprTy (.node "expr" [a])
          match rd.descriptorFor p with
          | some d =>
            let (root, path) ← q.storageRoot
            let (base, i) ← d.selector.target path
            return (as ++ descriptorActs name root base ty d.selector i, name)
          | none =>
            let form ← q.forming name ty (rd.measure p)
            return (as ++ [form], name)
    | [.node "borrow_expr" _] => none
    | [.leaf _, p] =>
      (placeActs rd name fuel p).bind fun (as, q) =>
        match q.root, q.through with
        | some root, none =>
          if q.path.isEmpty then some (as ++ [.read name root [], .write root [] .consumed (name ++ " consumed")], name)
          else none
        | _, _ => none
    | [p] =>
      match rd.measure p with
      | some (b, how) => (measureActs rd name fuel p b how).map fun as => (as, name)
      | none => do
        let (as, q) ← placeActs rd name fuel p
        return (as ++ [← q.reading name], name)
    | _ => none

/-- The acts that form the run of elements `run` names, a reference value
named `name` of the type of the borrow `e`, with what it is formed from: its
base's, both endpoints' values, then the formation [REF-4]. A base below what a
reference names, whose place the code does not know, is named first by a
reference of its own. The reserved `%` prefix separates its name from
the activation's bindings, and the operand name distinguishes nested
projections and siblings. -/
def runActs {σ : StateSetting} (rd : ActReads σ) (name : String) : Nat → RunBorrow → Tree → Option (List (Act σ) × RunSource)
  | 0, _, _ => none
  | fuel + 1, run, e => do
    let (as, q) ← placeActs rd name fuel run.base
    let (ls, lo) ← atomActs rd (name ++ " lower") fuel run.lo
    let (us, hi) ← atomActs rd (name ++ " upper") fuel run.hi
    let ty ← rd.exprTy e
    let src ← runSource rd run q ty
    let extent := Term.sub (.name hi) (.name lo)
    let form ← match src.place, src.parent with
      | some (root, path), _ =>
        some [Act.formRange (σ := σ) name (name ++ " length") root path ty (.interval src.mode lo hi src.parent) extent]
      | none, some parent =>
        if src.below.isEmpty then some [.slice name (name ++ " length") parent src.mode lo hi ty extent]
        else (rd.exprTy (borrowOf run.base)).map fun baseTy =>
          [.refPart ("%" ++ name ++ " base") parent src.below baseTy,
            .slice name (name ++ " length") ("%" ++ name ++ " base") src.mode lo hi ty extent]
      | none, none => none
    return (as ++ ls ++ us ++ form, src)

/-- The acts that read the measure a place `p` ends in, named `name`, its base
being `b`: the length of a run or of selected entries, of the reference to it, which a range step forms
first [REF-4]; a stored measure, of the place [OP-15], or of
what the reference value it is reached through gives. -/
def measureActs {σ : StateSetting} (rd : ActReads σ) (name : String) : Nat → Tree → Tree → MeasureRead → Option (List (Act σ))
  | 0, _, _, _ => none
  | fuel + 1, _, b, .elements | fuel + 1, _, b, .entries =>
    match runBorrow? b with
    | some run => (runActs rd (name ++ " run") fuel run (borrowOf b)).map fun (as, _) => as ++ [.lengthOf name (name ++ " run")]
    | none => do
      let (as, q) ← placeActs rd name fuel b
      guard q.path.isEmpty
      return as ++ [.lengthOf name (← q.through)]
  | fuel + 1, p, b, _ => do
    let m ← p.tokens.getLast?
    let (as, q) ← placeActs rd name fuel b
    match q.root with
    | some root => return as ++ [.measureAt name root q.path m.text]
    | none => return as ++ [.measureThrough name (← q.through) q.path m.text]

/-- The acts that evaluate a place's steps, with the place they reach: its
base binding's root, or the read of the reference binding and its root
when known; then its subscript offsets. The last range forms a reference
through which the remaining steps are reached. Its base is evaluated by
`runActs` before either endpoint, including any earlier runs [OP-4, REF-4]. -/
def placeActs {σ : StateSetting} (rd : ActReads σ) (name : String) : Nat → Tree → Option (List (Act σ) × PlaceAt)
  | 0, _ => none
  | fuel + 1, p =>
    match p.kids with
    | .node "pbase" [.leaf x] :: steps =>
      (List.lookup x.text rd.names).bind fun r =>
        let above := steps.takeWhile fun s => !hasNode s.kids "range_tail"
        match steps.drop above.length with
        | s :: rest => do
          let first := Tree.node p.prod (p.kids.take (above.length + 1) ++ [s])
          let (formed, tail) ← runSuffix? first rest
          let run := name ++ " run"
          let (as, src) ← runActs rd run fuel (← runBorrow? formed) (borrowOf formed)
          let (bs, path) ← stepsActs rd name fuel steps.length tail
          return (as ++ bs, { root := none, path, through := some run,
                              referent := src.place.map fun (root, path) => { root, path, run := true, elements := true } })
        | [] =>
        match steps with
        | s :: rest =>
          if isReferentStep s then
            let refName := name ++ " reference"
            (stepsActs rd name fuel 0 rest).map fun (as, path) =>
              (Act.read refName r [] :: as,
                ({ root := rd.referent r, path, through := some refName, referent := rd.place r } : PlaceAt))
          else (stepsActs rd name fuel 0 steps).map fun (as, path) => (as, ({ root := some r, path } : PlaceAt))
        | [] => some ([], ({ root := some r, path := [] } : PlaceAt))
    | _ => none

/-- The acts of a place's steps from the `j`th, with their path: a
subscript, whose offset is an atom, or a field or payload step, which reads
nothing. A reference's referent step below another step has none, and neither
has a range step, which `placeActs` takes. -/
def stepsActs {σ : StateSetting} (rd : ActReads σ) (name : String) : Nat → Nat → List Tree →
    Option (List (Act σ) × SPath)
  | 0, _, _ => none
  | _ + 1, _, [] => some ([], [])
  | fuel + 1, j, s :: rest =>
    match s.kids with
    | .leaf o :: a :: more =>
      if o.text == "[" && a.prod == "atom" && !hasNode more "range_tail" then
        match rd.key s with
        | some _ => none
        | none =>
          match atomActs rd s!"{name} offset {j}" fuel a, stepsActs rd name fuel (j + 1) rest with
          | some (as, i), some (bs, path) => some (as ++ bs, SStep.index i :: path)
          | _, _ => none
      else
        match wildStep s with
        | some (.index _) | none => none
        | some step => (stepsActs rd name fuel (j + 1) rest).map fun (as, path) => (as, step :: path)
    | _ => none
end

/-- The first row of a statement that moves a part, `holdRow`: each held
atom's value, named by the binding that holds it from there on, a moved part
read where it stands; then the end of each owner, which leaves its root
without a value once what is left of it is released [WIN-3, STATE-3]. A move of
a measure has none: a measure is a `u64`, and a value whose type may be copied
is not moved [OP-15, OWN-16], while the row would take the place's last step for
a field of its base. -/
def partMoveActs {σ : StateSetting} (rd : ActReads σ) (fuel : Nat) (pos : SPos) (m : PartMove) (nm : String → String) :
    Option (List (Act σ)) := do
  let holds ← m.held.mapM fun (x, a) => do
    let taken := if (movedPart? a).isSome then Tree.node a.prod (a.kids.drop 1) else a
    guard !((movedPart? a).isSome && taken.kids.any fun p => (rd.measure p).isSome)
    let (acts, v) ← atomActs rd (nm x) fuel taken
    return acts ++ [Act.declare x (binderName x pos) v (nm s!"{x} version")]
  return holds.flatten ++ m.ended.map fun r => .write r [] .consumed (nm s!"{r} ended")

/-- The binding a node moves whole, where it is an atom that does. -/
def movedWhole? (p : String) (kids : List Tree) : Option String :=
  match p, kids with
  | "atom", [.leaf _, .node "place" [.node "pbase" [.leaf x]]] => some x.text
  | _, _ => none

mutual
/-- A tree of the second row of a statement that moves a part, with the atoms
the first row evaluated in place of the moves of their values: the source's
own tree, which part L3 types. A callee holds no operand. -/
def PartMove.written (m : PartMove) : Tree → Tree
  | .leaf t => .leaf t
  | .node p kids =>
    match movedWhole? p kids with
    | some x => (m.held.lookup x).getD (.node p kids)
    | none => if p == "callee" then .node p kids else .node p (m.writtenAll kids)

/-- The same of a list of trees. -/
def PartMove.writtenAll (m : PartMove) : List Tree → List Tree
  | [] => []
  | k :: ks => m.written k :: m.writtenAll ks
end

/-- The step that selects a field of a value a construction makes: a
struct's field, or the payload field of the variant the callee names. -/
def constructedStep {σ : StateSetting} (ty : σ.Ty) (variant f : String) : Option SStep :=
  if (σ.field ty f).isSome then some (.field f)
  else (σ.payloadField ty variant f).map fun _ => .payload variant f

/-- The last name of a call's callee, a variant's in its construction. -/
def calleeVariant (ck : List Tree) : String :=
  (((ck.find? (·.prod == "callee")).map fun c => calleePath (c.tokens.length * 4 + 8) c).bind List.getLast?).getD ""

/-- The place an atom that gives a reference refers to: the place it borrows,
or the referent of the reference variable it names [REF-1]. -/
def referredPlace? (a : Tree) : Option Tree :=
  match a.kids with
  | [.node "borrow_expr" [_, p]] => some p
  | [.node "place" [base]] => some (.node "place" [base, .node "psuffix" [wordLeaf "^"]])
  | _ => none

/-- The two places an exchange's operands refer to, `ck` its call's trees
[OP-11]. -/
def exchangedPlaces (ck : List Tree) : Option (Tree × Tree) :=
  match (callArgs ck).mapM fun (_, a) => referredPlace? a with
  | some [p, q] => some (p, q)
  | _ => none

/-- The acts of the exchange of two places, with the name of its result, unit:
both places' subscript offsets, the read of each place's value, and the write
of each value to the other place [OP-11]. Both values are read before either
place changes. -/
def exchangeActs {σ : StateSetting} (rd : ActReads σ) (fuel : Nat) (name : String) (first second : Tree) :
    Option (List (Act σ) × String) := do
  let x := s!"{name} operand 0"
  let y := s!"{name} operand 1"
  let (as, p) ← placeActs rd x fuel first
  let (bs, q) ← placeActs rd y fuel second
  let ty ← rd.litTy .unit
  return (as ++ bs ++ [← p.reading x, ← q.reading y, ← p.writing y s!"{name} first written",
    ← q.writing x s!"{name} second written", .lit name .unit ty], name)

/-- The acts that put the value of an expression that enters no function in
the state, named `name`, with the value's name, in the order `withExpr` makes
its steps: an atom; an infix operation over its two atoms; a truth
application or an operation row's call over its atoms by position; an
exchange (`exchangeActs`); a construction over its atoms as written, each
field then read at its own step of the type [GRAM-8]. A truth application's result is a truth value
of type `truth`. A call of a function a declaration names is a call, whose
result `callResult` gives, a table row's value or one of its own [STATE-3],
and has no acts here, even where the rows carry it out where it stands
(`declaredCall?`). An object a prelude
function makes is no row's value either and has none. -/
def exprActs {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (truth : σ.Ty) (fuel : Nat) (name : String) (e : Tree) : Option (List (Act σ) × String) :=
  let spelled := fun (n : Tree) => String.join (n.tokens.map (·.text))
  let operands := fun (as : List Tree) =>
    (as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a
  match e.kids with
  | [a, .node "infix_tail" [op, b]] => do
    let (as, x) ← atomActs rd s!"{name} lhs" fuel a
    let (bs, y) ← atomActs rd s!"{name} rhs" fuel b
    let ty ← rd.exprTy e
    pure (as ++ bs ++ [.row name (rowKeyOf (spelled op) []) [x, y] ty], name)
  | [.node "atom" ak] => atomActs rd name fuel (.node "atom" ak)
  | [.node "truth_apply" (row :: rest)] => do
    let parts ← operands (rest.filter (·.prod == "atom"))
    pure (parts.flatMap (·.1) ++ [.row name (rowKeyOf (spelled row) []) (parts.map (·.2)) truth], name)
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .operation row =>
      if (sp.declared row).isSome then none
      else do
        let parts ← operands ((callArgs ck).map (·.2))
        let ty ← rd.exprTy e
        pure (parts.flatMap (·.1) ++ [.row name (rowKeyOf row (callTargs ck)) (parts.map (·.2)) ty], name)
    | .exchange => (exchangedPlaces ck).bind fun (p, q) => exchangeActs rd fuel name p q
    | .construction tag [] => do
      let ty ← rd.exprTy e
      pure ([.lit name (Owned.agg false tag (Parts.ofList [])) ty], name)
    | .construction tag fields => do
      let args := callArgs ck
      let parts ← operands (args.map (·.2))
      let ty ← rd.exprTy e
      let named := (args.map (·.1)).zip (parts.map (·.2))
      let values ← fields.mapM fun f => do
        let step ← constructedStep ty (calleeVariant ck) f
        let (_, x) ← named.find? (·.1 == some f)
        return (step, x)
      pure (parts.flatMap (·.1) ++ [.construct name tag values ty], name)
    | _ => none
  | _ => none

/-- The write a `set` target makes of the value `v`: of its root along its
path, or through the reference it is reached through, whose value gives the
root [STATE-3]. -/
def targetActs {σ : StateSetting} (rd : ActReads σ) (fuel : Nat) (name v : String) (p : Tree) : Option (List (Act σ)) :=
  do
    let (as, q) ← placeActs rd name fuel p
    return as ++ [← q.writing v name]

/-! ## Calls -/

/-- How the rows carry out a call of a declared function: they enter the body of
a function of the source; they call the instance of a library or host function
the call names (`RowParams.target`); or they carry it out where the call stands,
as an operation. -/
inductive CallWay where
  | body
  | target (t : CallTarget)
  | inPlace (key : String)

/-- A call of a declared function: its name, an instance's own for a library or
host function (`CallTarget.name`), what the function declares, its named
arguments, and how the rows carry it out. -/
structure DeclaredCall (σ : StateSetting) where
  callee : String
  decl : DeclaredFn σ
  args : List (String × Tree)
  way : CallWay

/-- The operation and its written type arguments when the row applies it. -/
def DeclaredCall.applies {σ : StateSetting} (dc : DeclaredCall σ) : Option String :=
  match dc.way with
  | .inPlace key => some key
  | _ => none

/-- The name of a call's first argument, `param` where it has none. -/
def DeclaredCall.firstParam {σ : StateSetting} (dc : DeclaredCall σ) (param : String) : String :=
  (dc.args.head?.map (·.1)).getD param

/-- Whether the row that makes the call ends with it, so that a later row takes
the result: every call but one carried out where it stands (`callsFunction`). -/
def DeclaredCall.endsRow {σ : StateSetting} (dc : DeclaredCall σ) : Bool :=
  dc.applies.isNone

/-- The function formal a call node of the function `caller` goes through, with
its declaration. -/
def SourceStateParams.formalAt {σ : StateSetting} (sp : SourceStateParams σ) (caller : String) (call : Tree) :
    Option (String × DeclaredFn σ) :=
  ((call.kids.find? (·.prod == "callee")).bind fun c => c.tokens.head?).bind fun t =>
    (sp.formal caller t.start).bind fun name => (sp.declared name).map fun d => (name, d)

/-- The function formal the call an expression is goes through. -/
def SourceStateParams.formalOf {σ : StateSetting} (sp : SourceStateParams σ) (caller : String) (e : Tree) :
    Option (String × DeclaredFn σ) :=
  match e.kids with
  | [call] => sp.formalAt caller call
  | _ => none

/-- A formal has no operation-table row, even when it binds a supplied function. -/
def SourceStateParams.FormalRows {σ : StateSetting} (sp : SourceStateParams σ) : Prop :=
  ∀ caller e name d, sp.formalOf caller e = some (name, d) → σ.rowOp name = none

/-- The name a call is judged by: its formal's, or else the function's own. -/
def SourceStateParams.judgedName {σ : StateSetting} (sp : SourceStateParams σ) (caller : String) (e : Tree)
    (name : String) : String :=
  ((sp.formalOf caller e).map (·.1)).getD name

theorem SourceStateParams.FormalRows.target {σ : StateSetting} {sp : SourceStateParams σ}
    (rows : sp.FormalRows) {caller : String} {e : Tree} {name target : String}
    (judged : name = sp.judgedName caller e target) (op : σ.rowOp name ≠ none) : name = target := by
  unfold SourceStateParams.judgedName at judged
  cases found : sp.formalOf caller e with
  | none => rw [found] at judged; exact judged
  | some pair =>
    obtain ⟨formal, d⟩ := pair
    rw [found] at judged
    have same : name = formal := judged
    exact (op (same.symm ▸ rows caller e formal d found)).elim

/-- The name a call node of the function `caller` is judged by, `name` being that
of the function it names. -/
def SourceStateParams.judgedCall {σ : StateSetting} (sp : SourceStateParams σ) (caller : String) (call : Tree)
    (name : String) : String :=
  ((sp.formalAt caller call).map (·.1)).getD name

/-- The declaration a call is judged by. -/
def SourceStateParams.judgedDecl {σ : StateSetting} (sp : SourceStateParams σ) (caller : String) (e : Tree)
    (d : DeclaredFn σ) : DeclaredFn σ :=
  ((sp.formalOf caller e).map (·.2)).getD d

/-- The arguments under other names, in their order. An argument with no name
left to take keeps its own. -/
def namedByOrdinal : List String → List (String × Tree) → List (String × Tree)
  | n :: ns, (_, a) :: as => (n, a) :: namedByOrdinal ns as
  | _, as => as

/-- The named arguments a call is judged with: a formal's parameters name them by
their ordinal, as the formal and the function bound to it may name theirs
differently [FN-4]. -/
def SourceStateParams.judgedArgs {σ : StateSetting} (sp : SourceStateParams σ) (caller : String) (e : Tree)
    (args : List (String × Tree)) : List (String × Tree) :=
  match sp.formalOf caller e with
  | some (_, d) => namedByOrdinal (d.ctx.params.map (·.1)) args
  | none => args

/-- The declared function an expression of the function `caller` calls without a
marker, with its named arguments: a function of the source, the instance of a
library or host function, whose arguments stand for its parameters in order, or a
function a declaration names that the rows carry out where the call stands
[CALL-6]. A call whose instance or whose declaration is not known is none.

A call through a function formal is judged by the formal: its name, its
declaration and the names of its parameters. Only `way` says what runs. -/
def declaredCall? {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (caller : String) (e : Tree) : Option (DeclaredCall σ) :=
  match callOf prm src e, instanceOf? prm src caller none e with
  | some (g, as), _ =>
    (sp.declared g.name).map fun d =>
      ({ callee := sp.judgedName caller e g.name, decl := sp.judgedDecl caller e d, args := sp.judgedArgs caller e as,
         way := .body } : DeclaredCall σ)
  | none, some (t, as) =>
    (sp.declared t.name).map fun d =>
      ({ callee := sp.judgedName caller e t.name, decl := sp.judgedDecl caller e d,
         args := sp.judgedArgs caller e ((t.params.map (·.1)).zip as), way := .target t } : DeclaredCall σ)
  | none, none =>
    match e.kids with
    | [.node "call" ck] =>
      if hasLeaf ck "musttail" || hasLeaf ck "spawn" then none
      else
        let inPlace := fun (name : String) (d : DeclaredFn σ) =>
          ({ callee := sp.judgedName caller e name, decl := sp.judgedDecl caller e d,
             way := .inPlace (rowKeyOf name (callTargs ck)),
             args := sp.judgedArgs caller e
               (((callArgs ck).zip d.params).map fun ((_, a), p) => (p, a)) } : DeclaredCall σ)
        match resolveCall prm src (.node "call" ck) with
        | .operation row => (sp.declared row).map (inPlace row)
        | _ => none
    | _ => none

/-- Only the sole expression of a return outside an atomic statement
can use this projection. Resolve it by the machine's self-call rule,
retaining explicit labels and filling positional names as in callOf.
Check both lengths so a zip cannot discard an operand. -/
def declaredTail? {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (src : Source) (f : SourceFn) (e : Tree) : Option (DeclaredCall σ) :=
  (tailArgs prm src f e).bind fun operands =>
  (sp.declared f.name).bind fun d =>
  let names := ((callArgs (e.kids.flatMap Tree.kids)).zip f.params).map fun ((n, _), p) => n.getD p
  if names = f.modes.map (·.1) ∧ names.length = operands.length then
    some { callee := f.name, decl := d, args := names.zip operands, way := .body }
  else none

/-- The names of the results of a call that a result list is bound from [FN-1]: as
the source gives them, or as the declaration of a library or host function does.
Through a function formal they are the same, since FN-4 gives the function that
runs as many results (`slotNames`). -/
def listResults {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String)
    (e : Tree) : Option (List String) :=
  match callOf prm src e with
  | some (g, _) => some g.results
  | none => (instanceOf? prm src caller none e).bind fun (t, _) =>
      (sp.declared t.name).map fun d => d.ctx.results.map (·.1)

/-- What the starting call an expression of the function `caller` is calls, with
its named arguments: a function of the source, or the instance of a library
function [WAIT-3]. -/
def startedCall? (prm : RowParams) (src : Source) (caller : String) (e : Tree) :
    Option (String × List (String × Tree)) :=
  match spawnOf prm src e with
  | some (g, as) => some (g.name, as)
  | none => (instanceOf? prm src caller (some "spawn") e).map fun (t, as) => (t.name, (t.params.map (·.1)).zip as)

/-- The in-place update a `set` statement of the function `caller` makes by a
call that ends its row [OP-12]: the callee's first parameter, and the updated
place. -/
def updatedBy? (prm : RowParams) (src : Source) (caller : String) (s : Tree) : Option (String × Tree) :=
  match updateOf prm src s with
  | some u => some (u.param, u.place)
  | none => (targetUpdateOf? prm src caller s).bind fun u => u.target.params.head?.map fun p => (p.1, u.place)

/-- What a declared call is given, each argument evaluated by `value` under
the name `nm` gives it, its result named `result` and its site `site`. The
formal's type determines the argument mode. Both a borrow and a bare
reference variable pass a reference [REF-1, CALL-6]. -/
def callInfoBy {σ : StateSetting} (value : String → Tree → Option (List (Act σ) × String)) (dc : DeclaredCall σ)
    (nm : String → String) (result site : String) : Option (List (Act σ) × CallInfo σ) :=
  let parts? : Option (List (String × List (Act σ) × String × Bool)) :=
    dc.args.mapM fun (n, a) => do
      let ty ← dc.decl.ctx.params.lookup n
      let (acts, v) ← value (nm s!"argument {n}") a
      return (n, acts, v, (σ.referent ty).isSome)
  parts?.map fun parts =>
    (parts.flatMap (·.2.1),
     ({ callee := dc.callee, contract := dc.decl.contract,
        values := parts.filterMap fun (n, _, v, b) => if b then none else some (n, v),
        refs := parts.filterMap fun (n, _, v, b) => if b then some (n, v) else none,
        result, resultTy := dc.decl.resultTy, ctx := dc.decl.ctx, site } : CallInfo σ))

/-- What a declared call is given, its arguments evaluated as atoms. -/
def callInfoOf {σ : StateSetting} (rd : ActReads σ) (fuel : Nat) (dc : DeclaredCall σ) (nm : String → String)
    (result site : String) : Option (List (Act σ) × CallInfo σ) :=
  callInfoBy (fun name a => atomActs rd name fuel a) dc nm result site

/-- What an in-place update's call is given, and the write of its result. The
first argument is a read of the target, which keeps its version until the
result replaces it: no point lies between the taking of the value and the
write [OP-12]. The write goes to the place that read located. -/
def updateActs {σ : StateSetting} (rd : ActReads σ) (fuel : Nat) (dc : DeclaredCall σ) (param : String)
    (place : Tree) (nm : String → String) (result site ver : String) : Option (List (Act σ) × CallInfo σ × Act σ) := do
  let old := nm s!"argument {param}"
  let (as, q) ← placeActs rd old fuel place
  let (take, put) ← match q.root, q.through with
    | some root, none => some (Act.read (σ := σ) old root q.path, Act.write root q.path (.value result) ver)
    | some root, some r => some (.read old root q.path, .through r q.path (.value result) ver)
    | none, some r => some (.readThrough old r q.path, .through r q.path (.value result) ver)
    | none, none => none
  let (acts, info) ← callInfoBy (fun name a =>
    if name == old then some (as ++ [take], old) else atomActs rd name fuel a) dc nm result site
  return (acts, info, put)

/-! ## Roots the code knows -/

/-- The statement positions of a function's body, each before the positions
in its own blocks. -/
def fnPositions (f : SourceFn) : List SPos :=
  bodyPositions f.body

/-- Where the reference binding `r` gets its reference, and the place that
refers to, with the payload step below it an arm's binder takes. A `let`
borrows a place or copies another reference, which is then the place that
one refers to; an arm's binder refers to a payload of the place its `match`
selects through a reference [REF-1, OWN-13]. -/
def referenceSource (f : SourceFn) (positions : List SPos) (r : String) : Option (SPos × Tree × SPath) :=
  positions.findSome? fun pos => do
    let s := (← stmtAt f.body pos).stmt
    let ofLet : Option (SPos × Tree × SPath) := do
      guard (s.prod == "let_stmt")
      let _ :: .leaf x :: _ := s.kids | none
      guard (binderName x.text pos == r)
      let rhs ← s.kids.find? (·.prod == "ordinary_let_rhs")
      let e ← rhs.kids.find? (·.prod == "expr")
      match e.kids with
      | [.node "atom" ak] => (referredPlace? (.node "atom" ak)).map (pos, ·, [])
      | _ => none
    let ofArm : Option (SPos × Tree × SPath) := do
      let e ← ((valueForm? s).getD s).kids.find? (·.prod == "expr")
      let p ← scrutineeThrough? e
      (armsOf s).zipIdx.findSome? fun (a, k) => do
        let v ← firstLeaf? a.kids
        let (field, _) ← (armBinders a).find? fun (_, b) => binderName b (pos ++ [k]) == r
        return (pos, p, [.payload v.text field])
    ofLet <|> ofArm

/-- An assignment to a reference variable can change its target.
A write through it changes only the contents [REF-1, STATE-3]. -/
def rebindsRoot (f : SourceFn) (positions : List SPos) (r : String) : Bool :=
  positions.any fun pos =>
    match stmtAt f.body pos with
    | some s =>
      s.stmt.prod == "set_stmt" &&
        match (s.stmt.kids.find? (·.prod == "place")).map Tree.kids with
        | some [.node "pbase" [.leaf x]] => (scopeAt f pos).lookup x.text == some r
        | _ => false
    | none => false

/-- The reference bindings in scope at a position whose referent root the
code introduces separately: each reference parameter, whose referent is the root `x^`
[STATE-6], and the binding of each atomic statement whose block holds the
position, whose referent is the statement's state, a root of its own
[STATE-3]. -/
def staticRefs (f : SourceFn) (pos : SPos) : List (String × String) :=
  f.refParams.map (fun x => (x, referentName x)) ++
    (enclosing pos).flatMap fun q =>
      match stmtAt f.body q with
      | some s =>
        if s.stmt.prod == "atomic_stmt" && inBlock (q ++ [0]) pos then
          (atomicTargets s).map fun (x, _) =>
            let b := binderName x (q ++ [0])
            (b, referentName b)
        else []
      | none => []

/-- The place the reference binding `r` refers to at a position, over at most
`n` references, each formed from a strictly earlier one. It is known only if
every reference on the way is stable. -/
def referentWithin (f : SourceFn) (positions : List SPos) : Nat → SPos → String → Option ReferentPlace
  | 0, _, _ => none
  | n + 1, atPos, r => do
    guard !(rebindsRoot f positions r)
    match (staticRefs f atPos).lookup r with
    | some root => return { root }
    | none =>
      let (formed, p, payload) ← referenceSource f positions r
      let .node "pbase" [.leaf y] :: steps := p.kids | none
      let base ← (scopeAt f formed).lookup y.text
      let (above, below) : ReferentPlace × List Tree ← match steps with
        | s :: rest =>
          if isReferentStep s then (referentWithin f positions n formed base).map (·, rest)
          else some ({ root := base }, steps)
        | [] => some ({ root := base }, [])
      let (ranges, selected) := below.partition fun s => hasNode s.kids "range_tail"
      let path ← wildPath selected
      -- Only a borrow that ends in a range step refers to the elements; a
      -- subscript after one selects an element [OP-4, REF-4].
      let ends := below.getLast?.any fun s => hasNode s.kids "range_tail"
      return { above with
        path := above.path ++ path ++ payload, run := above.run || !ranges.isEmpty,
        elements := payload.isEmpty && (ends || (below.isEmpty && above.elements)) }

/-- The place the reference binding `r` refers to at a position. There are at
most as many references on the way as statements, then a parameter or an
atomic binding. -/
def referentPlaceAt (f : SourceFn) (pos : SPos) (r : String) : Option ReferentPlace :=
  referentWithin f (fnPositions f) ((fnPositions f).length + 1) pos r

theorem take_drop_sub {a b path : SPath} {k : Nat} (h : a ⊆ path.take k) (t : b ⊆ path.drop k) : a ++ b ⊆ path := by
  intro x mem
  rw [← List.take_append_drop k path]
  exact List.mem_append.mpr ((List.mem_append.mp mem).imp (fun m => h m) (fun m => t m))

/-- Correct the owner at each binding in turn. The suffix below a
dereference belongs to the current formation. Only the preceding path
comes from the earlier reference. Intervals contribute no wildcard step. An
arm's binder refers to a payload, which is no descriptor. -/
def bindingOwner (storage : Tree → Option SelectorCells) (f : SourceFn) :
    Nat → String → (path : SPath) → Option ({p : SPath // p ⊆ path} × Bool)
  | 0, _, _ => none
  | n+1, r, path => do
    let (pos, p, payload) ← referenceSource f (fnPositions f) r
    let .node "pbase" [.leaf y] :: steps := p.kids | none
    let through := steps.head?.any isReferentStep
    let below := if through then steps.drop 1 else steps
    let suffix ← wildPath below
    let split := path.length - (suffix.length + payload.length)
    let prior := if through then
        ((scopeAt f pos).lookup y.text).bind fun base => bindingOwner storage f n base (path.take split)
      else none
    let d := if payload.isEmpty then descriptorBorrow? storage p else none
    guard (prior.isSome || d.isSome)
    let head := prior.map Prod.fst |>.getD ⟨path.take split, fun _ h => h⟩
    let tail : {t : SPath // t ⊆ path.drop split} := match d.map DescriptorBorrow.selector with
      | none => ⟨_,fun _ h => h⟩
      | some (.page _) => ⟨_,List.Subset.trans (List.dropLast_subset _) (List.dropLast_subset _)⟩
      | some _ => ⟨_,List.dropLast_subset _⟩
    let ends := below.getLast?.any fun s => hasNode s.kids "range_tail"
    let elements := payload.isEmpty && (d.isSome || ends || (below.isEmpty && prior.any Prod.snd))
    return (⟨head.val ++ tail.val, take_drop_sub head.property tail.property⟩, elements)

/-- Use the stable root and retain every ordinary step along its path. -/
def selectedReferent (storage : Tree → Option SelectorCells) (f : SourceFn) (pos : SPos) (r : String) :
    Option ReferentPlace :=
  (referentPlaceAt f pos r).map fun rp =>
    match bindingOwner storage f ((fnPositions f).length + 1) r rp.path with
    | none => rp
    | some (path,elements) => { rp with path := path.val, run := true, elements }

theorem selectedReferent_source {storage : Tree → Option SelectorCells} {f : SourceFn} {pos : SPos}
    {r : String} {rp : ReferentPlace} (h : selectedReferent storage f pos r = some rp) :
    ∃ old, referentPlaceAt f pos r = some old ∧ old.root = rp.root ∧ rp.path ⊆ old.path := by
  obtain ⟨old, hit, eq⟩ := Option.map_eq_some_iff.mp h
  refine ⟨old, hit, ?_⟩
  split at eq
  · cases eq; exact ⟨rfl, fun _ mem => mem⟩
  · rename_i path elements _
    cases eq
    exact ⟨rfl,path.property⟩

/-- The root the reference binding `r` refers to at a position, where it
refers to the whole of one: a path below the reference is then the same path
below the root. -/
def referentAt (f : SourceFn) (pos : SPos) (r : String) : Option String :=
  (referentPlaceAt f pos r).bind fun p => if p.path.isEmpty && !p.run then some p.root else none

/-- Whether the source fixes, wherever in the body the binding `r` is read,
what it refers to: it is an atomic statement's binding that is assigned no other
reference, or one `referentPlaceAt` gives a place at the body's own level, where
the atomic statements' bindings alone have none. No statement changes which
reference such a binding holds: a write through it changes only what it refers
to [REF-1]. -/
def knownReference (f : SourceFn) (r : String) : Bool :=
  let positions := fnPositions f
  let atomic := positions.any fun q => (stmtAt f.body q).any fun s =>
    s.stmt.prod == "atomic_stmt" && (atomicTargets s).any fun (x, _) => binderName x (q ++ [0]) == r
  (atomic && !rebindsRoot f positions r) || (referentPlaceAt f [] r).isSome

/-- The bindings whose values an edge from a point releases [STOR-3], by
their roots: those of the places part L4 gives (`RowParams.release`) that are
whole bindings. -/
def releasedRoots (prm : RowParams) (pt : SourcePt) (gone : List String) : List String :=
  (prm.release pt ([], 0) gone).filterMap fun (p, _) =>
    match p.root, p.path with
    | .binding _ r, [] => some r
    | _, _ => none

/-- The phase at which an activation goes on once the row at `pt` of the
statement `s`, a return's or a failed propagation's, has the value it returns. Inside an atomic
block it first completes the atomic statement (phases 12 and 13) [SHARE-2,
SHARE-3], then joins the calls the activation started (phase 14) where the
function starts a call as a whole statement [WAIT-3], and returns from phase 9.
Outside the block the same join goes from phase 14 to phase 9. The return
goes to phase 4 where it releases a value [STOR-3], one of the bindings
`taken` the row's own value came through among them (`takenAt`). It is
none where the row returns at once. -/
def leavesVia (prm : RowParams) (f : SourceFn) (s : Tree) (pt : SourcePt) (taken : List String) : Option Nat :=
  let released : Option Nat :=
    if (prm.release pt ([], 0) (returnScope posInfo f s pt.pos pt.phase taken)).isEmpty then none else some 4
  match pt.phase with
  | 12 => some 13
  | 13 => some (if startsWhole f.body then 14 else 9)
  | 14 => some 9
  | 9 => released
  | _ => routeReturn f.body pt.pos some some released

end Kernel
