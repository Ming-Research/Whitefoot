module

public import Whitefoot.TypingWalk
public import Whitefoot.RowPoints
public import Whitefoot.Front
public import Whitefoot.ContextParts

/-!
# Why no row is stuck on a type or on its form (parts L2 and L3)

`stopTable` gives chapter 6 the reasons a row is stuck for where a value is
not of the type its form asks, and the grammar and names those where the row
does not know its tree. This file states the two exclusions apart from any
run.

- `TypedRowsEnd` (#1926): a row whose walk (`codeWalk`) finds no fault, and
  whose reads give what the walk took them to give, is stuck for no reason of
  chapter 6's; the same of the guard of an atomic statement and of the operand
  a match or a forwarding construct dispatches on, whose value is then of the
  kind the walk gives.
- `FormedRowsEnd` (#1927): in a source the grammar derives and chapter 4's
  rules place, with every overlap site formed and permitted, no row at a point the code
  reaches is stuck for a reason of its form, whatever its reads give.

`SourceTyped` and `SourceFormed` are what a program owes them. Both are read
of the source and the views, and speak of no run. That a reached row's reads
give what the walk takes is part L4's (`readsTyped_of`).
-/

@[expose] public section


namespace Kernel

/-! ## A key before expansion [OP-4] -/

/-- The point includes the phase. The ordinal counts preceding key formations,
including those that read no bytes. The operand retains its token spans. -/
structure KeyFormation where
  point : SourcePt
  ordinal : Nat
  operand : Tree
  base : RunBase
  places : List Place
  selectors : List Place

/-- Replay an evaluation with the answers its reads had. Finishing with an extra answer or running out
before the end gives no range. A write supplies no input. -/
def KeySite.replay : Row Held → List Held → Option Held
  | .read _ k, h :: rest | .consume _ k _, h :: rest => replay (k h) rest
  | .write _ _ row, hs => replay row hs
  | .finish (.goto h), [] => some h
  | _, _ => none

/-- Expand a source offset using the widths of earlier formations, those
inside the current operand included. -/
def KeySite.offset (prior : List (Nat × Nat)) (n : Nat) : Nat :=
  prior.foldl (fun count entry => if entry.1 < n then count - 1 + entry.2 else count) n

/-- The operand's real answers determine the range, including the order of
places. A partial prefix can stop inside the operand. -/
def KeySite.formation (site : KeySite) (pt : SourcePt) (act : ActId)
    (prior : List (Nat × Nat)) (answers : List Held) : Option KeyFormation := do
  let stop := offset prior site.stop
  guard (stop ≤ answers.length)
  let .range b ps deps ← replay (site.evaluate act) (answers.take stop) | none
  return ⟨pt, prior.length, site.operand, b, ps, deps⟩

/-- Visit sites in evaluation order. The first unformed key ends the
prefix. Two consecutive empty keys advance the ordinal twice. -/
def KeySite.formations (pt : SourcePt) (act : ActId) (answers : List Held) :
    List KeySite → List (Nat × Nat) → List (Nat × KeyFormation)
  | [], _ => []
  | site :: rest, prior =>
    match site.formation pt act prior answers with
    | none => []
    | some block =>
      (offset prior site.stop, block) ::
        formations pt act answers rest (prior ++ [(site.stop, block.places.length)])

namespace KeyFormation

/-- Observe the result of the atom in the byte branch of `withSteps`.
The continuation takes the captured value, even if the range later changes. -/
def afterAtom {P : Type} (pt : SourcePt) (ordinal : Nat) (operand : Tree)
    (observe : KeyFormation → (Prelude.MapKey → Row P) → Row P)
    (k : Prelude.MapKey → Row P) : Held → Row P
  | .range b ps deps => observe ⟨pt, ordinal, operand, b, ps, deps⟩ k
  | _ => .outside "a map subscript needs a map and a byte range"

/-- Forget the source boundary, retaining just the machine reads. -/
def erase {P : Type} (block : KeyFormation) (k : Prelude.MapKey → Row P) : Row P :=
  Row.readKeyBytes block.places k

/-- The observation belongs between evaluation of the atom and evaluation
of the suffix. This equation also applies inside an operand continuation. -/
theorem erase_steps {P : Type} (pt : SourcePt) (ordinal : Nat) (prm : RowParams)
    (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)
    (p : KeyedPlace) (s : Tree) (rest : List Tree) (k : KeyedPlace → Row P)
    (l r : Tok) (args : List Tree)
    (kids : s.kids = [.leaf l, .node "atom" args, .leaf r]) (bytes : prm.key src s = some .bytes) :
    withSteps prm src act scope (fuel + 1) p (s :: rest) k =
      withAtom prm src act scope fuel (.node "atom" args)
        (afterAtom pt ordinal (.node "atom" args) erase fun key =>
          withSteps prm src act scope fuel { p with place := p.place.entry key } rest k) := by
  rw [withSteps, kids]
  have noRange : hasNode [.leaf r] "range_tail" = false := rfl
  simp only [noRange, Bool.false_eq_true, ↓reduceIte, bytes]
  apply congrArg (withAtom prm src act scope fuel (.node "atom" args))
  funext h
  cases h <;> rfl

/-- Compare the occurrence in the ordered byte captures of this point with
the range resolved there. A zero width still requires a capture. -/
def aligned (block : KeyFormation) (captures : List (Sym × SPos × Nat × Tree))
    (resolveRange : Sym → Option Held) (kw : KeyWidths) : Prop :=
  ∃ i, captures[block.ordinal]? = some (i, block.point.pos, block.point.phase, block.operand) ∧
    resolveRange i = some (.range block.base block.places block.selectors) ∧
    kw i = block.places.length

/-- A byte access keeps its ordinal within the capture even when another
key is read immediately after it. -/
def byteAccess {T : Type} (x : Option String) (i : Sym) (locs : List (Loc T)) (n : Nat) : SAccess T :=
  ⟨.read, locs, false, none, some (.key ⟨x, i, some n⟩)⟩

/-- The accesses of one capture after the operand has supplied the range. -/
def expansion {T : Type} (block : KeyFormation) (x : Option String) (i : Sym) (locs : List (Loc T)) :
    List (SAccess T) :=
  (List.range block.places.length).map (byteAccess x i locs)

/-- A prefix of the machine accesses of a key. This compares each actual
place, including redirection, without asking for a later byte to be read. -/
def prefixReads (block : KeyFormation) (r : StrandReach) (seen : List Access) : Prop :=
  seen = (block.places.take seen.length).map fun p =>
    { kind := .read, place := p.redirectBy r.redirect }

theorem prefix_bound {block : KeyFormation} {r : StrandReach} {seen : List Access}
    (h : block.prefixReads r seen) : seen.length ≤ block.places.length := by
  have count := congrArg List.length h
  rw [List.length_map, List.length_take] at count
  exact Nat.le_trans (Nat.le_of_eq count) (Nat.min_le_right _ _)

/-- The byte at each reached position is the corresponding ownership
access, and the full expansion has exactly the selected width. -/
theorem byte_at {T : Type} {block : KeyFormation} {r : StrandReach} {seen : List Access}
    (h : block.prefixReads r seen) (x : Option String) (i : Sym) (locs : List (Loc T))
    (n : Nat) (reached : n < seen.length) :
    (block.expansion x i locs)[n]? = some (byteAccess x i locs n) ∧
    seen[n]? = block.places[n]?.map (fun p => { kind := .read, place := p.redirectBy r.redirect }) := by
  have lt := Nat.lt_of_lt_of_le reached (prefix_bound h)
  constructor
  · rw [expansion, List.getElem?_map, List.getElem?_range lt]
    rfl
  · conv => lhs; rw [h]
    rw [List.getElem?_map, List.getElem?_take_of_lt reached]

/-- A named key reads the binding exactly once before the expansion. -/
theorem saved_expansion {T : Type} [DecidableEq T] (block : KeyFormation)
    (b : Body T) (st : AState T) (i : Sym) (x : String) (kw : KeyWidths)
    (name : b.keyVar? i = some x) (width : kw i = block.places.length) :
    keyAccesses ⟨kw, false⟩ b st i =
      ⟨.read, [bindingLoc x], false, none, some (.key ⟨some x, i, none⟩)⟩ ::
      block.expansion (some x) i (resolve st (keyPlace x)) := by
  simp only [keyAccesses, name, width]
  rfl

theorem tape_expansion {T : Type} [DecidableEq T] (block : KeyFormation)
    (x : Option String) (i : Sym) (locs : List (Loc T)) (c : Ctx T) (runs : String → Option Bool)
    (rest : List (SAccess T)) :
    tapeOf c runs (block.expansion x i locs ++ rest) =
      List.replicate block.places.length (some .keyByte) ++ tapeOf c runs rest := by
  suffices ∀ ns : List Nat, tapeOf c runs (ns.map (byteAccess x i locs) ++ rest) =
      List.replicate ns.length (some .keyByte) ++ tapeOf c runs rest by
    simpa only [expansion, List.length_range] using this (List.range block.places.length)
  intro ns
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append]
    exact congrArg (List.cons (some Kind.keyByte)) ih

end KeyFormation

/-! ## Rows followed by what their reads give -/

section
variable {T P : Type} [DecidableEq T]

/-- Every way a row can end, where its reads and consumptions give values of
the kinds of a tape, in order, is a control or a text that is none of chapter
6's. A row that reads past the tape is no such row. -/
inductive Goes (tc : TypeCells T) : Tape T → Row P → Prop where
  | read (κ : Option (Kind T)) (tape : Tape T) (p : Place) (k : Held → Row P) :
      (∀ h, Kind.admitsAt tc κ h → Goes tc tape (k h)) → Goes tc (κ :: tape) (.read p k)
  | consume (κ : Option (Kind T)) (tape : Tape T) (p : Place) {mark : Bool} (k : Held → Row P) :
      (∀ h, Kind.admitsAt tc κ h → Goes tc tape (k h)) → Goes tc (κ :: tape) (.consume p k mark)
  | write (tape : Tape T) (p : Place) (v : Held) (n : Row P) : Goes tc tape n → Goes tc tape (.write p v n)
  | outside (tape : Tape T) (why : String) : stuckOwner why ≠ some .typing → Goes tc tape (.outside why)
  | finish (tape : Tape T) (ctl : Control P) : Goes tc tape (.finish ctl)

omit [DecidableEq T] in
/-- Reading a captured key consumes one typed byte per selected place.
The continuation sees the untouched suffix, even for an empty key. -/
theorem Goes.readKeyBytes {tc : TypeCells T} {tape : Tape T} (ps : List Place)
    (k : Prelude.MapKey → Row P) (next : ∀ key, key.length = ps.length → Goes tc tape (k key)) :
    Goes tc (List.replicate ps.length (some .keyByte) ++ tape) (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact next [] rfl
  | cons p ps ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append, Row.readKeyBytes]
    apply Goes.read
    intro h ok
    cases h with
    | ref | range => cases ok
    | owned v =>
      change (Prelude.KeySet.byte (some v)).isSome = true at ok
      obtain ⟨b, eq⟩ := Option.isSome_iff_exists.mp ok
      simp only [eq]
      apply ih
      intro key len
      exact next (b :: key) (congrArg Nat.succ len)

/-- `Goes` of a guard's test. -/
inductive TestGoes (tc : TypeCells T) : Tape T → Test → Prop where
  | read (κ : Option (Kind T)) (tape : Tape T) (p : Place) (k : Held → Test) :
      (∀ h, Kind.admitsAt tc κ h → TestGoes tc tape (k h)) → TestGoes tc (κ :: tape) (.read p k)
  | outside (tape : Tape T) (why : String) : stuckOwner why ≠ some .typing → TestGoes tc tape (.outside why)
  | result (tape : Tape T) (b : Bool) : TestGoes tc tape (.result b)

/-- An evaluation, a row built around whatever continuation it is given,
hands that continuation a value `ok` admits, or ends with a text that is none
of chapter 6's, where its reads give values of the kinds of a tape. The
accesses it makes are the same for each continuation, so the value it hands
on is one of the store (`Passes`). -/
inductive Hands {α : Type} (tc : TypeCells T) (ok : α → Prop) : Tape T → ((α → Row P) → Row P) → Prop where
  | here (tape : Tape T) (a : α) : ok a → Hands tc ok tape fun k => k a
  | read (κ : Option (Kind T)) (tape : Tape T) (p : Place) (ev : Held → (α → Row P) → Row P) :
      (∀ h, Kind.admitsAt tc κ h → Hands tc ok tape (ev h)) →
      Hands tc ok (κ :: tape) fun k => .read p fun h => ev h k
  | consume (κ : Option (Kind T)) (tape : Tape T) (p : Place) {mark : Bool} (ev : Held → (α → Row P) → Row P) :
      (∀ h, Kind.admitsAt tc κ h → Hands tc ok tape (ev h)) →
      Hands tc ok (κ :: tape) fun k => .consume p (fun h => ev h k) mark
  | write (tape : Tape T) (p : Place) (v : Held) (ev : (α → Row P) → Row P) :
      Hands tc ok tape ev → Hands tc ok tape fun k => .write p v (ev k)
  | outside (tape : Tape T) (why : String) :
      stuckOwner why ≠ some .typing → Hands tc ok tape fun _ => .outside why

omit [DecidableEq T] in
/-- A guard observes the same range before conversion to a test. -/
theorem TestGoes.readKeyBytes {tc : TypeCells T} {tape : Tape T} (ps : List Place)
    (k : Prelude.MapKey → Row Bool)
    (next : ∀ key, key.length = ps.length → TestGoes tc tape (rowTest (k key))) :
    TestGoes tc (List.replicate ps.length (some .keyByte) ++ tape) (rowTest (Row.readKeyBytes ps k)) := by
  induction ps generalizing k with
  | nil => exact next [] rfl
  | cons p ps ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append, Row.readKeyBytes, rowTest]
    apply TestGoes.read
    intro h ok
    cases h with
    | ref | range => cases ok
    | owned v =>
      change (Prelude.KeySet.byte (some v)).isSome = true at ok
      obtain ⟨b, eq⟩ := Option.isSome_iff_exists.mp ok
      simp only [eq]
      apply ih
      intro key len
      exact next (b :: key) (congrArg Nat.succ len)

omit [DecidableEq T] in
/-- Reading a key in a dispatch operand leaves every choice of the dispatch
continuation the same suffix. -/
theorem Hands.readKeyBytes {α : Type} {tc : TypeCells T} {tape : Tape T} {ok : α → Prop}
    (ps : List Place) (ev : Prelude.MapKey → (α → Row P) → Row P)
    (next : ∀ key, key.length = ps.length → Hands tc ok tape (ev key)) :
    Hands tc ok (List.replicate ps.length (some .keyByte) ++ tape)
      (fun k => Row.readKeyBytes ps fun key => ev key k) := by
  induction ps generalizing ev with
  | nil => exact next [] rfl
  | cons p ps ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append]
    simp only [Row.readKeyBytes]
    apply Hands.read
    intro h admits
    cases h with
    | ref | range => cases admits
    | owned v =>
      change (Prelude.KeySet.byte (some v)).isSome = true at admits
      obtain ⟨b, eq⟩ := Option.isSome_iff_exists.mp admits
      simp only [eq]
      exact ih (fun key => ev (b :: key)) fun key len =>
        next (b :: key) (congrArg Nat.succ len)

/-- What a row's reads and consumptions give where it executes in a store is
of the kinds of a tape, in order. -/
def RowAnswers (tc : TypeCells T) (r : StrandReach) : Row P → Tape T → Store → Prop
  | .read p k, κ :: tape, s =>
    ∀ h, Access.defined { kind := .read, place := p.redirectBy r.redirect } s r.holding = true →
      s.get? (p.redirectBy r.redirect) = some h → Kind.admitsAt tc κ h ∧ RowAnswers tc r (k h) tape s
  | .consume p k u, κ :: tape, s =>
    ∀ h s', Access.defined { kind := .consume, place := p.redirectBy r.redirect, updateTarget := u } s
        r.writeHolding = true →
      s.get? (p.redirectBy r.redirect) = some h → s.put (p.redirectBy r.redirect) none = some s' →
      Kind.admitsAt tc κ h ∧ RowAnswers tc r (k h) tape s'
  | .write p v n, tape, s =>
    ∀ s', Access.defined { kind := .write, place := p.redirectBy r.redirect } s r.writeHolding = true →
      s.put (p.redirectBy r.redirect) (some v) = some s' → RowAnswers tc r n tape s'
  | _, _, _ => True

/-- `RowAnswers` of a guard's test, for a statement that holds `holding`. No
guard reads a one-word cell in its test (`evalTest`). -/
def TestAnswers (tc : TypeCells T) (holding : List ObjId) : Test → Tape T → Store → Prop
  | .read p k, κ :: tape, s =>
    ∀ h, (∀ w, p.root ≠ .word w) → Access.defined { kind := .read, place := p } s holding = true → s.get? p = some h →
      Kind.admitsAt tc κ h ∧ TestAnswers tc holding (k h) tape s
  | _, _, _ => True

/-- A walk over a tape finds no typing fault. -/
def Walk.sound {α : Type} (w : Walk T α) (tape : Tape T) : Bool :=
  match Walk.run w tape with
  | .error .fault => false
  | _ => true

end

/-! ## The types of rows -/

/-- Representation facts used by the row walk. A construction is checked
at the tag chosen by the same callee lookup as the row. Its fields must
form a complete value, including the allocation flag and the tag. -/
structure RowTypeTables {T : Type} (x : SourceTypes T) (tc : TypeCells T)
    (prm : RowParams) (src : Source) : Prop where
  primitive : ∀ t, tc.primitive t = true → tc.handle t = false ∧ tc.keySet t = false
  keys : ∀ t v, tc.keySet t = true → fitsTy tc t v = true → (Prelude.KeySet.ofOwned v).isSome = true
  construction : ∀ ck tag fields t ts,
    resolveCall prm src (.node "call" ck) = .construction tag fields →
    x.construction (.node "call" ck) = some t → fieldTypes tc t tag = some ts →
    (tc.variants t = [] → tag = 0) ∧
    ∀ vs, allFit tc ts vs = true → fitsTy tc t (.agg false tag (Parts.ofList (vs.map some))) = true

/-- What chapters 3 to 6 judged of a program, as its rows read it: the walk
of each row whose point is at a node chapter 7 analyses finds no fault over
what that node's accesses give, however many bytes its keys have; nor does
that of the guard, where the node begins an atomic statement; and the operand
of a node chapter 9 dispatches at is of the type its view gives. A row of a
form the construct table does not step yet ends its walk without a fault, as
its text is no part's of these. -/
structure SourceTyped {T K : Type} [DecidableEq T] (x : SourceTypes T) (code : SiteCode) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (nodeOf : SourcePt → Option (Nat × Nat))
    (fns : Prog T K) (site : SourcePt → Option (String × Nat)) : Prop where
  sound : x.Sound tc code.base.params code.base.source
  tables : RowTypeTables x tc code.base.params code.base.source
  rows : ∀ (pt : SourcePt) (act : ActId) (fn j : Nat) (c : Ctx T) (a : AState T) (node : Node T),
    nodeOf pt = some (fn, j) → nodeAt? tc bodies pr fn j = some (c, a, node) →
    (codeWalk x tc code pt act).sound (nodeTape sourceWidths c (x.runs fn) a node) = true
  guards : ∀ (pt : SourcePt) (fn j : Nat) (c : Ctx T) (a : AState T) (node : Node T),
    nodeOf pt = some (fn, j) → nodeAt? tc bodies pr fn j = some (c, a, node) → node.beginsAtomic = true →
    (headerWalk x tc code pt).sound (guardTape sourceWidths c (x.runs fn) a node) = true
  operands : ∀ (pt : SourcePt) (fn j : Nat) (c : Ctx T) (a : AState T) (node : Node T)
    (name : String) (i : Nat) (f : Fn T K) (b : BodyView T) (t : T),
    nodeOf pt = some (fn, j) → nodeAt? tc bodies pr fn j = some (c, a, node) →
    site pt = some (name, i) → fns.fn? name = some f → f.body = some b → i ≠ b.normalExit → i ≠ b.returnSink →
    operandType (b.node i) = some t →
    match Walk.run (operandWalk x tc code pt) (nodeTape sourceWidths c (x.runs fn) a node) with
    | .ok (κ, _) => κ = .value t
    | .error e => e = .stops

/-- The answers actually supplied before the row stops or finishes. Writes
advance the store but take no place on the typing tape. -/
def Row.keyInputs {P : Type} (r : StrandReach) : Row P → Store → List (Access × Held)
  | .read p k, s =>
    let a : Access := { kind := .read, place := p.redirectBy r.redirect }
    match a.defined s r.holding, s.get? a.place with
    | true, some h => (a, h) :: keyInputs r (k h) s
    | _, _ => []
  | .consume p k u, s =>
    let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := u }
    match a.defined s r.writeHolding, s.get? a.place, s.put a.place none with
    | true, some h, some t => (a, h) :: keyInputs r (k h) t
    | _, _, _ => []
  | .write p v n, s =>
    let a : Access := { kind := .write, place := p.redirectBy r.redirect }
    match a.defined s r.writeHolding, s.put a.place (some v) with
    | true, some t => keyInputs r n t
    | _, _ => []
  | _, _ => []

/-- The same projection for a test. A word is refused before it supplies
an answer, as in `evalTest`. -/
def Test.keyInputs (holding : List ObjId) : Test → Store → List (Access × Held)
  | .read p k, s =>
    let a : Access := { kind := .read, place := p }
    match p.root, a.defined s holding, s.get? p with
    | .word _, _, _ => []
    | _, true, some h => (a, h) :: keyInputs holding (k h) s
    | _, _, _ => []
  | _, _ => []

/-- Expand each block once. Missing or surplus widths have no expansion,
including when the missing width would have been zero. -/
def expandBlocks {T : Type} : Tape T → List Nat → Option (Tape T)
  | [], [] => some []
  | [], _ :: _ => none
  | some .keyByte :: _, [] => none
  | some .keyByte :: tape, n :: ns =>
    (expandBlocks tape ns).map (List.replicate n (some .keyByte) ++ ·)
  | κ :: tape, ns => (expandBlocks tape ns).map (κ :: ·)

/-- The tape expands with one width per key. Only formations reached by replay of
the enclosing evaluation constrain the corresponding widths. -/
structure KeyExpansion {T : Type} (pt : SourcePt) (act : ActId) (sites : List KeySite)
    (inputs : List (Access × Held)) (tape flat : Tape T) (widths : List Nat) : Prop where
  expands : expandBlocks tape widths = some flat
  reached : ∀ n block, (n, block) ∈ KeySite.formations pt act (inputs.map Prod.snd) sites [] →
    widths[block.ordinal]? = some block.places.length

theorem KeyExpansion.plain {T : Type} {pt : SourcePt} {act : ActId} {sites : List KeySite}
    {inputs : List (Access × Held)} {tape flat : Tape T} {widths : List Nat}
    (exp : KeyExpansion pt act sites inputs tape flat widths) (noKeys : some .keyByte ∉ tape) :
    flat = tape := by
  have eq := exp.expands
  clear exp
  induction tape generalizing flat with
  | nil => cases widths <;> simp_all [expandBlocks]
  | cons κ tape ih =>
    have ne : κ ≠ some .keyByte := fun e => noKeys (List.mem_cons.mpr (.inl e.symm))
    have step : expandBlocks (κ :: tape) widths = (expandBlocks tape widths).map (κ :: ·) := by
      cases κ with
      | none => rfl
      | some k => cases k <;> first | rfl | exact absurd rfl ne
    rw [step] at eq
    obtain ⟨tail, h, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact congrArg (κ :: ·) (ih (fun m => noKeys (List.mem_cons_of_mem _ m)) h)

/-- The typing contract is per execution prefix. In particular an admitted
range of a different length in another store induces another expansion. -/
def TypedRowEnds {T : Type} [DecidableEq T] (x : SourceTypes T) (tc : TypeCells T) (code : SiteCode)
    (pt : SourcePt) (act : ActId) (tape : Tape T) : Prop :=
  ((codeWalk x tc code pt act).sound tape = true →
    ∀ r s flat widths,
      KeyExpansion pt act (Walk.sites (codeWalk x tc code pt act) tape)
        (Row.keyInputs r (code.rowAt pt act) s) tape flat widths →
      RowAnswers tc r (code.rowAt pt act) flat s →
      ∀ acc why, execRow r (code.rowAt pt act) s acc = .stuck why → stuckOwner why ≠ some .typing) ∧
  ((headerWalk x tc code pt).sound tape = true →
    ∀ (o : ObjId) (h : Atomic) (n : SourcePt) (seen : List Held),
      (code.rowAt pt act).MayFinish (.atomicBegin o h n) →
      ∀ s flat widths,
        KeyExpansion pt act (Walk.sites (headerWalk x tc code pt) tape)
          (Test.keyInputs (h.held o) (h.test seen) s) tape flat widths →
        TestAnswers tc (h.held o) (h.test seen) flat s →
        ∀ acc why, evalTest (h.held o) (h.test seen) s acc = .error why → stuckOwner why ≠ some .typing) ∧
  ∀ κ : Kind T,
    (match Walk.run (operandWalk x tc code pt) tape with
      | .ok (κ', _) => κ' = κ
      | .error e => e = .stops) →
    let ev := sourceOperand code pt act
    ∀ k₀ r s flat widths,
      KeyExpansion pt act (Walk.sites (operandWalk x tc code pt) tape)
        (Row.keyInputs r (ev k₀) s) tape flat widths →
      RowAnswers tc r (ev k₀) flat s →
      ∀ acc, (∃ a : Option Place × Held, κ.admits tc a.2 ∧ ∃ middle events, ∀ k,
        execRow r (ev k) s acc = execRow r (k a) middle events) ∨
        ∃ why, ∀ k, execRow r (ev k) s acc = .stuck why

/-- TYPE rules: over reads that give what its walk takes them to, each row of a
source's code goes on by its types (`TypedRowEnds`), at an ordinary point, at a
site's launch, at a member's call and at its return. -/
def TypedRowsEnd : Prop :=
  ∀ (T : Type) [DecidableEq T] (x : SourceTypes T) (tc : TypeCells T) (code : SiteCode) (pt : SourcePt)
    (act : ActId) (tape : Tape T),
    x.Sound tc code.base.params code.base.source → RowTypeTables x tc code.base.params code.base.source →
    TypedRowEnds x tc code pt act tape

/-- Every read of a row an execution reaches, and of the guard a strand
evaluates once no other holds an object it names, gives a value of the kind chapter
7's view gives its place (`readsTyped_of`). -/
def FlatReadsTyped {T C P : Type} [DecidableEq T] [Code C P] (c : C) (env : Env) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (nodeOf : P → Option (Nat × Nat))
    (runs : Nat → String → Option Bool) (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (x : Strand P) (f : Frame P) (fs : List (Frame P)),
    Reaches c env (Machine.start c) m → m.ended = none → m.strand? s = some x → x.completed = false → x.pending = [] →
    x.frames = f :: fs →
    (x.mode = .run → ∃ fn j cx a node, nodeOf f.point = some (fn, j) ∧
      nodeAt? tc bodies pr fn j = some (cx, a, node) ∧
      RowAnswers tc x.reach (Code.rowAt c f.point f.act) (nodeTape (keyWidths (val m f)).key cx (runs fn) a node) m.store) ∧
    ∀ o h seen next, x.mode = .atomic o h seen next → h.words.length ≤ seen.length →
      (h.held o).any (fun i => m.strands.any fun y => y.id != x.id && y.holding.contains i) = false →
      ∃ fn j cx a node, nodeOf f.point = some (fn, j) ∧ nodeAt? tc bodies pr fn j = some (cx, a, node) ∧
        node.beginsAtomic = true ∧ TestAnswers tc (h.held o) (h.test (seen.map (·.1))) (guardTape (keyWidths (val m f)).key cx (runs fn) a node) m.store


/-- Chapter 7's source captures per function, and their resolution at a
reached read offset (in the row or in the guard). -/
structure KeyOrigins where
  captures : Nat → List (Sym × SPos × Nat × Tree)
  rangeAt : Machine SourcePt → Frame SourcePt → Bool → Nat → Sym → Option Held

/-- The symbols at the block positions of the source list. -/
def keySymbols {T : Type} (accesses : List (SAccess T)) : List Sym :=
  accesses.filterMap fun a =>
    match a.subject with
    | some (.key ⟨_, i, some _⟩) => some i
    | _ => none

/-- Correspondence at every reached formation. The byte suffix is fixed even
when the machine stops before reading all of it. Only the reached accesses
are compared with the machine. No condition on the values' types is used. -/
structure KeysAligned {T : Type} [DecidableEq T] (origins : KeyOrigins)
    (m : Machine SourcePt) (f : Frame SourcePt) (fn : Nat) (guarded : Bool) (r : StrandReach)
    (c : Ctx T) (runs : String → Option Bool) (kw : KeyWidths)
    (source actual : List (SAccess T)) (sites : List KeySite) (inputs : List (Access × Held)) : Prop where
  expansion : KeyExpansion f.point f.act sites inputs (tapeOf c runs source) (tapeOf c runs actual)
    ((keySymbols source).map kw)
  matchesCapture : ∀ n block, (n, block) ∈ KeySite.formations f.point f.act (inputs.map Prod.snd) sites [] →
    let syms := keySymbols source
    let captures := (origins.captures fn).filter fun e => syms.contains e.1
    block.aligned captures (origins.rangeAt m f guarded n) kw ∧
    block.prefixReads r (((inputs.drop n).take block.places.length).map Prod.fst) ∧
    ∃ i x locs tail, syms[block.ordinal]? = some i ∧
      captures[block.ordinal]? = some (i, block.point.pos, block.point.phase, block.operand) ∧
      ((actual.filter (·.kind != .write)).drop n) = block.expansion x i locs ++ tail

/-- Replace one source marker by its bytes, keeping all ordinary events. -/
def AccessBlocks.materialize {T : Type} (widths : KeyWidths) (a : SAccess T) : List (SAccess T) :=
  match a.subject with
  | some (.key ⟨x, i, some _⟩) =>
    (List.range (widths i)).map (KeyFormation.byteAccess x i a.locs)
  | _ => [a]

/-- At a reached occurrence the source marker, its capture and the machine
prefix agree. The actual access list and its typing tape are conclusions. -/
def KeyCaptures {T : Type} (origins : KeyOrigins) (m : Machine SourcePt) (f : Frame SourcePt)
    (fn : Nat) (guarded : Bool) (r : StrandReach) (kw : KeyWidths) (source : List (SAccess T))
    (sites : List KeySite) (inputs : List (Access × Held)) : Prop :=
  ∀ n block, (n, block) ∈ KeySite.formations f.point f.act (inputs.map Prod.snd) sites [] →
      let syms := keySymbols source
      let captures := (origins.captures fn).filter fun e => syms.contains e.1
      block.prefixReads r (((inputs.drop n).take block.places.length).map Prod.fst) ∧
      ∃ i x locs pre post,
        source = pre ++ KeyFormation.byteAccess x i locs 0 :: post ∧
        block.ordinal = (keySymbols pre).length ∧
        n = ((pre.flatMap (AccessBlocks.materialize kw)).filter (·.kind != .write)).length ∧
        captures[block.ordinal]? = some (i, block.point.pos, block.point.phase, block.operand) ∧
        origins.rangeAt m f guarded n i = some (.range block.base block.places block.selectors) ∧
        kw i = block.places.length

/-- The construct table's L2 obligation at reached frames, with the same
valuation as the ordinary attempted accesses. A dispatch uses the prefix
of its enclosing row up to the selected continuation. -/
def KeyChecksAt {T : Type} [DecidableEq T]
    (checks : KeyOrigins → Machine SourcePt → Frame SourcePt → Nat → Bool → StrandReach →
      Ctx T → (String → Option Bool) → KeyWidths → List (SAccess T) → List (SAccess T) →
      List KeySite → List (Access × Held) → Prop)
    (b : Started SiteCode) (env : Env)
    (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T)
    (nodeOf : SourcePt → Option (Nat × Nat)) (types : SourceTypes T)
    (val : Machine SourcePt → Frame SourcePt → Valuation) (origins : KeyOrigins) : Prop :=
  ∀ (m : Machine SourcePt) s (x : Strand SourcePt) (f : Frame SourcePt) fs fn j c a node,
    Reaches b env (Machine.start b) m → m.ended = none → m.strand? s = some x → x.completed = false → x.pending = [] →
    x.frames = f :: fs → nodeOf f.point = some (fn, j) → nodeAt? tc bodies pr fn j = some (c, a, node) →
    let widths := keyWidths (val m f)
    let runs := types.runs fn
    (x.mode = .run →
      let source := nodeAccesses ⟨sourceWidths, false⟩ c a node.evs
      let actual := nodeAccesses widths c a node.evs
      let tape := tapeOf c runs source
      let row := b.code.rowAt f.point f.act
      let check := checks origins m f fn false x.reach c runs widths.key source actual
      check (Walk.sites (codeWalk types tc b.code f.point f.act) tape) (Row.keyInputs x.reach row m.store) ∧
      ∀ k, row = sourceOperand b.code f.point f.act k →
        check (Walk.sites (operandWalk types tc b.code f.point) tape) (Row.keyInputs x.reach row m.store)) ∧
    ∀ o h seen next, x.mode = .atomic o h seen next → h.words.length ≤ seen.length →
      (h.held o).any (fun i => m.strands.any fun y => y.id != x.id && y.holding.contains i) = false →
      let source := guardReads ⟨sourceWidths, false⟩ c a node
      checks origins m f fn true { holding := h.held o } c runs widths.key source
        (guardReads widths c a node) (Walk.sites (headerWalk types tc b.code f.point) (tapeOf c runs source))
        (Test.keyInputs (h.held o) (h.test (seen.map (·.1))) m.store)

abbrev CapturesFollowTheirNode {T : Type} [DecidableEq T] :=
  KeyChecksAt (T := T) fun origins m f fn guarded r _ _ kw source _ =>
    KeyCaptures origins m f fn guarded r kw source

abbrev KeysFollowTheirNode {T : Type} [DecidableEq T] :=
  KeyChecksAt (T := T) KeysAligned

/-- The ownership answers and key correspondence use the very same
valuation, even when different widths give the same flat tape. -/
def ReadsTyped {T : Type} [DecidableEq T] (b : Started SiteCode) (env : Env) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (nodeOf : SourcePt → Option (Nat × Nat))
    (types : SourceTypes T) : Prop :=
  ∃ val origins, FlatReadsTyped b env tc pr bodies nodeOf types.runs val ∧
    KeysFollowTheirNode b env tc pr bodies nodeOf types val origins

/-! ## The form of rows -/

/-- Whether a statement at a position is one its rows know beyond what the
grammar derives: a delivery stands in a value initializer [GIVE-1]; a break
or a continue in its loop [GRAM-13]; an atomic statement names a handle
[SHARE-2]; and its own executable nodes begin each place at a binding and
write literals that have a value [FORM-5]. -/
def statementPlaced (f : SourceFn) (pos : SPos) (s : Tree) : Bool :=
  (match s.prod with
    | "give_stmt" => (enclosingInit f.body pos).isSome
    | "break_stmt" | "continue_stmt" => (enclosingLoop f.body pos (labelOf s.kids)).isSome
    | "atomic_stmt" => !(atomicTargets s).isEmpty
    | _ => true) &&
    (ownNodes true ((s.tokens.length + 1) * 128) s).all fun n =>
      match n with
      | .node "pbase" [.leaf _] => true
      | .node "pbase" _ => false
      | .node "atom" [.leaf t] =>
        match literalValue t with
        | .ok _ => true
        | .error why => stuckOwner why != some .form
      | _ => true

/-- What chapters 2 to 5 judged of a source, as its rows read it.

- `derived`, `functions`: each declaration is an item of a tree its record
  derives [GRAM-2], and each function a declaration's reading.
- `main`: the entry is a function of the source [PROG-3].
- `placed`: each statement of a function's body stands where its rows know
  it (`statementPlaced`).
- `callee`, `operation`, `outcome`: what the rows' parameters give is no
  reason of the grammar's.
- `supplied`: the entry they give for a supplied definition is a point of no
  function of the source and of no member, so the code's own row there says
  only that it links none (`whyUnlinked`) [PRE-1]. -/
structure SourceFormed (prm : RowParams) (src : Source) : Prop where
  derived : ∀ d ∈ src.decls, ∃ (kind : RecordKind) (bs : Bytes) (tree : Tree) (toks : List Tok),
    judgeRecord kind bs = .derived tree toks ∧ ∃ item ∈ tree.kids, d ∈ item.kids
  functions : ∀ f ∈ src.fns, ∃ d ∈ src.decls, d.prod = "fn_decl" ∧ readFn d = f
  main : (src.fn? "main").isSome = true
  placed : ∀ f ∈ src.fns, ∀ pos ∈ bodyPositions f.body,
    (stmtAt f.body pos).all (fun s => statementPlaced f pos s.stmt) = true
  callee : ∀ (path : List String) (why : String), prm.callee src path = .unresolved why → stuckOwner why ≠ some .form
  operation : ∀ (row : String) (targs : List String) (vs : List Owned) (why : String),
    prm.operation row targs vs = .error why → stuckOwner why ≠ some .form
  outcome : ∀ (v : Owned) (why : String), prm.outcome src v = .error why → stuckOwner why ≠ some .form
  supplied : ∀ (caller : String) (offset : Nat) (t : CallTarget) (entry : SourcePt),
    prm.target caller offset = some t → t.kind = .supplied entry → entry.fn = suppliedFn ∧ entry.caller = none

/-- What `FormedRowsEnd` says of the row at one point: whatever its reads
give, it is stuck for no reason of its form, nor is the guard of an atomic
statement it begins. -/
def FormedRowEnds (code : SiteCode) (pt : SourcePt) (act : ActId) : Prop :=
  RowEnds (fun _ => True) (fun why => stuckOwner why ≠ some .form) (code.rowAt pt act) ∧
  ∀ (o : ObjId) (h : Atomic) (n : SourcePt) (seen : List Held),
    (code.rowAt pt act).MayFinish (.atomicBegin o h n) →
    TestEnds (fun why => stuckOwner why ≠ some .form) (h.test seen)

/-- Each site actually used has the permission the source judgment checks.
The reader can choose fewer sites, including none. -/
def SitesPermitted (code : SiteCode) : Prop :=
  ∀ s ∈ code.sites, sitePermitted code.base.params code.base.source s = true

theorem sitesPermitted_empty (base : SourceCodeK) : SitesPermitted ⟨base, []⟩ :=
  fun _ h => absurd h List.not_mem_nil

/-- GRAM rules: in a source the grammar derives and chapter 4 places
(`SourceFormed`), with structurally formed and permitted sites [PAR-1, PAR-2], no row at a point
the code leads to is stuck for a reason of its form (`FormedRowEnds`). -/
def FormedRowsEnd : Prop :=
  ∀ (code : SiteCode) (pt : SourcePt) (act : ActId),
    SourceFormed code.base.params code.base.source → SitesFormed code → SitesPermitted code →
    Arrives code pt → FormedRowEnds code pt act

end Kernel
