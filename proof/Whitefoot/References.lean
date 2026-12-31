module

public import Whitefoot.Ownership

/-!
# References and the ownership analysis of a body (REF-1, REF-2, REF-3, REF-4, OWN-8)

A reference variable names a set of locations; a place written through it
resolves to them. Its validity ends at the events of REF-2, which
`invalidates` reads over any kind of place: the static locations here, and the
machine's places in `Interface/Relations.lean`, so that both read one
predicate. `analyzeBody` runs the judgments of chapter 7 over a body in one
forward pass in source order, repeated until each loop header's summary of
its reference variables settles.
-/

@[expose] public section


namespace Kernel

/-- An event that may end a reference's validity [REF-2], over places of kind
`α` and roots of kind `ρ`: a write, a consumption or release, roots leaving
scope, or a window-selection invalidation that [OP-10] states, given by the
places it reaches. -/
inductive InvEv (α ρ : Type) where
  | write (w : α)
  | consume (c : α)
  | scopeEnd (roots : List ρ)
  | other (hit : α → Bool)

/-- The relations REF-2's events are read through for one kind of place:
whether one may be a proper prefix of another, whether one may be another or a
prefix of it, and whether a place's ultimate root is a root. -/
structure PlaceRel (α ρ : Type) where
  properPrefix : α → α → Bool
  prefixOrSelf : α → α → Bool
  rootIs : α → ρ → Bool

-- spec REF-2 14f9ab8f58be506b
-- spec REF-2 21c00b61246747d3
/-- Whether an event ends the validity of a reference whose selected path is
`t`: a write of a proper prefix of it, a consumption or release of it or of a
prefix, its ultimate root leaving scope, or a window-selection invalidation.
A write at `t` or below it is a content write and ends nothing. -/
def invalidates {α ρ : Type} (rel : PlaceRel α ρ) : InvEv α ρ → α → Bool
  | .write w, t => rel.properPrefix w t
  | .consume c, t => rel.prefixOrSelf c t
  | .scopeEnd rs, t => rs.any (rel.rootIs t)
  | .other hit, t => hit t

variable {Ty : Type} [DecidableEq Ty]

/-- Whether the enclosing row shows that a write of `w` is above no place `t`
selects, the two rooted at two reference parameters: an entry of the row
names a place at or below `t`, and the caller compared `w` with it [EFF-5].
A place above `t` would be above that place too. The row says nothing of a
path no entry reaches, where the model ends more references than [REF-2]
does; a cover is left to `mayProperPrefix`. -/
def reachedApart (c : Ctx Ty) : Loc Ty → Loc Ty → Bool
  | .path w, .path t =>
    (match w.root with
     | .refParam x => t.root != .refParam x
     | _ => false) &&
      c.body.row.any fun e => t.root == .refParam e.path.param &&
        t.steps.isPrefixOf (e.path.place (Ty := Ty)).steps && c.proves (.apart w e.path.place)
  | _, _ => false

/-- Whether a write of `w` may be above a place `t` selects, in the body `c`
judges: `mayProperPrefix`, unless the row's entries exclude it. -/
def mayProperPrefixAt (c : Ctx Ty) (w t : Loc Ty) : Bool :=
  mayProperPrefix c.tc c.proves w t && !reachedApart c w t

-- spec REF-2 0e55d6ddd158e1a6
/-- REF-2's relations over static locations, judged by [OWN-7] in the state
at the node: two index positions on one storage overlap unless proved
distinct, and an unknown tail proves no absence of a destructive prefix. A
location rooted at an object's state is rooted at the atomic statement's
binding that names the state, whose root leaves scope with it [SHARE-2]. -/
def staticRel (c : Ctx Ty) : PlaceRel (Loc Ty) String where
  properPrefix := mayProperPrefixAt c
  prefixOrSelf := mayPrefixOrSelf c.tc c.proves
  rootIs l x :=
    match l.root with
    | .binding y => y == x
    | .state y => y == x
    | _ => false

-- spec REF-1 f7daa95bdb8910ec
-- spec REF-1 0c710c9e211d0625
/-- The reference variable a written place reads through: its root, when the
root is a reference variable followed by the referent step. A reference
variable holds no storage of its own, and the storage it names is reached only
through that step. -/
def holderOf (c : Ctx Ty) (p : RPlace Ty) : Option String :=
  match p.root, p.steps with
  | .binding r, .deref :: _ => if c.body.isRef r then some r else none
  | _, _ => none

/-- The steps a written place writes below the reference variable it reads
through, if any, with the number of steps before them. -/
def writtenSteps (c : Ctx Ty) (p : RPlace Ty) : Nat × List (StepR Ty) :=
  match holderOf c p, p.steps with
  | some _, _ :: rest => (1, rest)
  | _, s => (0, s)

-- spec REF-1 b72da3c31497e2c3
-- spec REF-1 141a985dbf0207e8
/-- The locations a written place resolves to: the referent step through a
reference variable is replaced by each location the variable names, and the
steps after it are appended. A path starts at a binding, a parameter, a named
constant or the state of an atomic statement's target (`SRoot`); a reference
parameter names its own target, `SRoot.refParam`. -/
def resolve (st : AState Ty) (p : RPlace Ty) : List (Loc Ty) :=
  match p.root, p.steps with
  | .binding r, .deref :: rest =>
    match st.holders.find? (·.name == r) with
    | some h => h.targets.map (·.extend rest)
    | none => [.path p]
  | _, _ => [.path p]

/-- A projection extends the selected target but leaves its selectors
fixed at formation. A rebinding therefore cannot change existing aliases. -/
def dependenciesOf (st : AState Ty) (p : RPlace Ty) : List (SelectionDep Ty) :=
  match p.root, p.steps with
  | .binding r, .deref :: rest =>
    match st.holders.find? (·.name == r) with
    | some h => h.dependencies.map fun d => { d with target := d.target.extend rest }
    | none => []
  | _, _ => []

/-- Whether a written place names a window's part. -/
def namesPart (p : RPlace Ty) : Bool :=
  p.steps.any fun
    | .part .. => true
    | _ => false

-- spec REF-2 df4c334b022e463d
-- spec REF-2 3b5a5265c981b1af
-- spec REF-2 901c3b6dca889f0b
-- spec REF-2 cea28c7132a78fdc
-- spec WIN-2 87c9582c0942b3e7
/-- The judgments of the place an access is written at, apart from the keys
its steps read (`keyRejection`): a use of an invalid
reference is [REF-2]'s rejection, with the invalidating event as its payload;
the validity is the analysis's own record (`Holder.invalid`), a judgment of
ownership and no fact of the state the derivation reads. A place that names a
window's part is no program's to read, write or reference [TYPE-10]. A use of
a dead binding is [OWN-17]'s. -/
def placeRejection (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option OwnRejection :=
  if namesPart p then some (c.reject "TYPE-10" "a program names a window's part") else
  match holderOf c p with
  | some r =>
    match st.holders.find? (·.name == r) with
    | some h =>
      match h.invalid with
      | some why => some (c.reject "REF-2" s!"a use of the invalid reference {r}: {why}")
      | none => none
    | none => some (c.reject "REF-2" s!"a use of the reference {r}, which names no path here")
  | none => deadUseRejection c st p

/-- The bytes that the reference variable `k` names: the operand of a map's
subscript [OP-4]. -/
def keyPlace (k : String) : RPlace Ty := ⟨.binding k, [.deref]⟩

/-- The reference variable a key step's symbol is captured from. -/
def Body.keyVar? (b : Body Ty) (i : Sym) : Option String :=
  (b.syms.find? (·.1 == i)).map (·.2)

/-- The byte range of this occurrence. The saved case reads through the
reference binding. The direct case keeps the written range steps. -/
def Body.keyOperand? (b : Body Ty) (i : Sym) : Option (RPlace Ty) :=
  match b.keyVar? i with
  | some x => some (keyPlace x)
  | none => b.directKeys.lookup i

/-- Interpret direct operands in capture order. Each definition sees
the interpretation of the preceding definitions only. The caller
supplies the leaves and chooses what to compute at each use. -/
def foldKeyOrigins {α : Type} (make : (Sym → α) → Sym → RPlace Ty → α) :
    List (Sym × RPlace Ty) → (Sym → α) → Sym → α
  | [], env => env
  | (i, p) :: rest, env =>
    foldKeyOrigins make rest fun j => if j = i then make env i p else env j

/-- Check each immediate operand and the dependencies of that operand.
Saved references have no written steps below their holder. -/
def checkKeySteps (c : Ctx Ty) (st : AState Ty) (inner : Sym → Option OwnRejection)
    (p : RPlace Ty) : Option OwnRejection :=
  (writtenSteps c p).2.findSome? fun
    | .key i => ((c.body.keyOperand? i).bind (placeRejection c st)).or (inner i)
    | _ => none

/-- The judgment of the keys a written place reads. Check the current
holders and live bindings even for an empty key [OP-4, REF-2]. Only
definitions reached from this place contribute rejections. -/
def keyRejection (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option OwnRejection :=
  checkKeySteps c st (foldKeyOrigins (fun earlier _ q => checkKeySteps c st earlier q)
    c.body.directKeys (fun _ => none)) p

theorem checkKeySteps_at {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {i : Sym}
    {inner : Sym → Option OwnRejection} (clean : checkKeySteps c st inner p = none)
    (step : .key i ∈ (writtenSteps c p).2) :
    (c.body.keyOperand? i).bind (placeRejection c st) = none ∧ inner i = none := by
  apply Option.or_eq_none_iff.mp
  exact List.findSome?_eq_none_iff.mp clean (.key i) step

theorem key_operand_valid {c : Ctx Ty} {st : AState Ty} {p q : RPlace Ty} {i : Sym}
    (clean : keyRejection c st p = none) (step : .key i ∈ (writtenSteps c p).2)
    (origin : c.body.keyOperand? i = some q) : placeRejection c st q = none := by
  unfold keyRejection at clean
  have valid := (checkKeySteps_at clean step).1
  rw [origin] at valid
  exact valid

/-- The judgments of an access to a written place: of the place itself
(`placeRejection`) and of the keys it reads (`keyRejection`). -/
def accessRejection (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option OwnRejection :=
  (placeRejection c st p).or (keyRejection c st p)

theorem access_placed {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    (h : accessRejection c st p = none) : placeRejection c st p = none :=
  (Option.or_eq_none_iff.mp h).1

-- spec PRE-1 55d6688b3ba9e87f
/-- In addition to the ordinary prefix rule for targets, any write of
the selecting set itself ends a borrow, even if the keys stay equal. -/
def Holder.endedBy (h : Holder Ty) (c : Ctx Ty) (e : InvEv (Loc Ty) String) : Bool :=
  let rel := staticRel c
  h.targets.any (invalidates rel e) ||
    h.dependencies.any fun d =>
      invalidates { rel with properPrefix := rel.prefixOrSelf } e d.selector

/-- The state with every reference whose locations an event reaches made
invalid, recording the event. -/
def AState.invalidate (c : Ctx Ty) (st : AState Ty) (e : InvEv (Loc Ty) String) (why : String) :
    AState Ty :=
  { st with holders := st.holders.map fun h =>
      if h.invalid.isNone && h.endedBy c e then { h with invalid := some why }
      else h }

def AState.recordWrite (st : AState Ty) (targets : List (Loc Ty)) : AState Ty :=
  { st with boundWrites := .write targets :: st.boundWrites }

-- spec REF-2 5af961cdd2b75e9e
/-- A write of a written place: a structural write invalidates every
reference that it may be a proper prefix of, a summarized location's witness
included unless the write is proved at or below its captured target or
disjoint from its cover (`mayProperPrefixAt`). An ordinary store to a primitive
leaf cannot remove a selected path, so it preserves every witness; a read
through it afterwards reads the write's new version, and facts about the old
contents stay facts about the old values [STATE-3]. -/
def writeEffect (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : AState Ty :=
  let ws := resolve st p
  let out := if ((c.body.placeTy c.tc p).map c.tc.primitive).getD false then st
    else ws.foldl (fun s w => s.invalidate c (.write w) "a write of a proper prefix of its path") st
  out.recordWrite ws

-- spec REF-2 447e62c73a11532a
/-- A consumption of a written place. Rooted in an own-mode binding, the
consumption ends the whole owner: every reference into it becomes invalid and
the binding dies; a reference formed from it is never re-rooted into the
place that received the value. Otherwise it invalidates the references into
the places it consumes. -/
def consumeEffect (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : AState Ty :=
  match ownRoot c p with
  | some x =>
    let w := Loc.path (wholeOf x)
    ((st.invalidate c (.consume w) s!"a consumption of {x} or a part of it").kill x).recordWrite [w]
  | none =>
    let ws := resolve st p
    let out := ws.foldl (fun s l => s.invalidate c (.consume l) "a consumption of a prefix of its path") st
    out.recordWrite ws

/-- A use of an operand: a copy of a bare place, or a consumption. -/
def useLeaf (c : Ctx Ty) (st : AState Ty) : Leaf Ty → AState Ty × List OwnRejection
  | .lit _ => (st, [])
  | .use p sp =>
    match accessRejection c st p with
    | some r => (st, [r])
    | none =>
      match sp with
      | .bare => (st, (spellingRejection c p .bare).toList)
      | .move =>
        match consumeRejection c p, countedRejection c c.counted ((resolve st p).map Loc.root) with
        | some r, _ => (st, [r])
        | none, some r => (st, [r])
        | none, none => (consumeEffect c st p, [])

/-- The uses of every operand, in order. -/
def useLeaves (c : Ctx Ty) (st : AState Ty) (ls : List (Leaf Ty)) : AState Ty × List OwnRejection :=
  ls.foldl (fun (s, rs) l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')) (st, [])

/-- The operands of a computed value. -/
def Src.leaves : Src Ty → List (Leaf Ty)
  | .leaf l => [l]
  | .agg _ _ ps => ps
  | .op _ ps => ps

-- spec REF-1 9f62f0068c7b9130
/-- A newly written payload step needs the state's current variant fact
[STATE-2]: each payload step of a formed place, on each location it resolves
to, asks whether the enum before it holds that variant, and a step whose
variant is not proved is REF-1's rejection, the rule that owns the
obligation. A payload step the location had before, selected by an arm or
written at an earlier formation, remains that place and asks nothing [REF-2].
A summarized location has no path for its enum, so a step newly written
below it asks about the written place before the step. -/
def payloadRejection (c : Ctx Ty) (ls : List (Loc Ty)) (p : RPlace Ty) : Option OwnRejection :=
  let dw : Nat × List (StepR Ty) :=
    match p.steps with
    | .deref :: rest => (1, rest)
    | s => (0, s)
  let d : Nat := dw.1
  let written : List (StepR Ty) := dw.2
  let missing := ls.any fun l =>
    match l with
    | .path k =>
      let first := k.steps.length - written.length
      (List.range k.steps.length).any fun n =>
        match k.steps[n]? with
        | some (.payload v _) => decide (first ≤ n) && !c.proves (.variant (k.take n) v)
        | _ => false
    | .cover _ _ suf _ =>
      let first := suf.length - written.length
      (List.range suf.length).any fun n =>
        match suf[n]? with
        | some (.payload v _) => decide (first ≤ n) && !c.proves (.variant (p.take (d + (n - first))) v)
        | _ => false
  if missing then some (c.reject "REF-1" "a payload step without the state's current variant fact") else none

-- spec REF-1 d12bff70b29c58ed
-- spec REF-1 57a887e1916c3e22
/-- A reference formed to a reference variable, the variable written with no
referent step, is the rejection: it names a path and is not storage. -/
def refToRefRejection (c : Ctx Ty) (p : RPlace Ty) : Option OwnRejection :=
  match p.root, p.steps with
  | .binding r, [] => if c.body.isRef r then some (c.reject "REF-1" s!"a reference formed to the reference variable {r}") else none
  | _, _ => none

/-- Subjects of length proofs, paired with the resolved alternatives. A
held page gets its length from the capture at entry, or from the subject
its earlier binding recorded. A cover uses the subject for its unknown
target with the written steps appended. A new exact page uses the path of
the window selected at formation. -/
def lengthSubjects (st : AState Ty) (p : RPlace Ty) : List (Loc Ty × RPlace Ty) :=
  match p.root, p.steps with
  | .binding r, .deref :: rest =>
    match st.holders.find? (·.name == r) with
    | none => [(.path p, p)]
    | some h =>
      let known := (st.refSubjects.lookup r).map RefSubjects.places |>.getD []
      h.targets.map fun l =>
        let target := l.extend rest
        let captured := (known.lookup l).getD ⟨.binding r, [.deref]⟩
        let subject := match target with
          | .path k =>
            if rest.isEmpty && k.steps.getLast?.any StepR.isPage then captured else k
          | .cover .. => captured.extend rest
        (target, subject)
  | _, _ => [(.path p, p)]

def captureOf (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option (BoundCapture Ty) :=
  (holderOf c p).map fun r => ⟨r, st.refSubjects.countP (·.1 == r), p.steps.drop 1⟩

def boundOperand (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : BoundOperand Ty :=
  ⟨lengthSubjects st p, captureOf c st p⟩

/-- The suffix below a definite target, through a path or one captured
target. A cover alone does not identify the target. -/
def boundSuffix (target place : Loc Ty) : Option (List (StepR Ty)) :=
  match target, place with
  | .path a, .path b =>
    if a.root == b.root && a.steps.isPrefixOf b.steps then some (b.steps.drop a.steps.length) else none
  | .cover a i s _, .cover b j t _ =>
    if a == b && i == j && s.isPrefixOf t then some (t.drop s.length) else none
  | _, _ => none

/-- A storage length depends on its length word and on the selections
leading to it. An index uses its base's descriptor, and a segment can
depend on the shape of its entire base. -/
def boundSupport (place : Loc Ty) : List (Loc Ty) :=
  let (root, steps) := match place with
    | .path p => (Loc.path { p with steps := [] }, p.steps)
    | .cover a i s measured => (Loc.cover a i [] measured, s)
  let (_, supports) := steps.foldl (fun ((base, acc) : Loc Ty × List (Loc Ty)) step =>
    let acc := match step with
      | .index .. => base.extend [.measure Layout.len] :: base.extend [.measure Layout.head] ::
          base.extend [.measure Layout.cap] :: acc
      | .segment .. | .segAll .. | .part .. => base :: acc
      | .range .. | .page .. => base.extend [.measure Layout.len] :: acc
      | _ => acc
    (base.extend [step], acc)) (root, [])
  (if steps.getLast?.any StepR.selectsElems then place else place.extend [.measure Layout.len]) :: supports

def fixedPrefix (p : RPlace Ty) : RPlace Ty :=
  { p with steps := p.steps.takeWhile fun
      | .field .. | .payload .. | .measure .. => true
      | _ => false }

/-- Captured offsets and fixed projections of entry targets keep their
identities during the row. A separation there also separates descendants. -/
def boundSeparation (c : Ctx Ty) : Query Ty → Bool
  | .apart a b =>
    match a.root, b.root with
    | .refParam _, .refParam _ | .refParam _, .constant _ | .constant _, .refParam _ =>
      !a.hasDeref && !b.hasDeref &&
        (c.proves (.apart (fixedPrefix a) (fixedPrefix b)) || c.proves (.apart (a.take 0) (b.take 0)))
    | _, _ => false
  | .ne a b => c.proves (.ne a b)
  | .lt a b => c.proves (.lt a b)
  | .le a b => c.proves (.le a b)
  | _ => false

def boundApart (c : Ctx Ty) (place write : Loc Ty) : Bool :=
  (boundSupport place).all fun q => !overlapsLoc c.tc (boundSeparation c) q write

def exchangeSubject (c : Ctx Ty) (place : Loc Ty) (capture : Option (BoundCapture Ty))
    (target donor : BoundOperand Ty) : Option ((Loc Ty × RPlace Ty) × Option (BoundCapture Ty)) := do
  let [source] := donor.subjects | none
  let separate := fun dest => judgeLoc c.tc (boundSeparation c) dest source.1 != .overlap
  let suffix ← match target.subjects with
    | [dest] => if separate dest.1 then boundSuffix dest.1 place else none
    | _ => do
      let current ← capture
      let written ← target.capture
      guard (current.holder == written.holder && current.generation == written.generation &&
        written.suffix.isPrefixOf current.suffix && target.subjects.all (fun p => separate p.1))
      some (current.suffix.drop written.suffix.length)
  guard (!suffix.contains .deref)
  return ((source.1.extend suffix, source.2.extend suffix),
    donor.capture.map fun origin => { origin with suffix := origin.suffix ++ suffix })

/-- Follow a length to its predecessor, recording whether the exchange
changed its source. Each bound follows at most one predecessor per write. -/
def boundBefore (c : Ctx Ty) (subject : Loc Ty × RPlace Ty)
    (capture : Option (BoundCapture Ty)) (exchanged : Bool) :
    BoundWrite Ty → Option ((Loc Ty × RPlace Ty) × Option (BoundCapture Ty) × Bool)
  | .write ws => if ws.all (boundApart c subject.1) then some (subject, capture, exchanged) else none
  | .exchange left right =>
    let same := match left.subjects, right.subjects with
      | [p], [q] => p.1 == q.1
      | _, _ => left.capture.isSome && left.capture == right.capture
    if same then some (subject, capture, exchanged)
    else if let some (source, origin) := exchangeSubject c subject.1 capture left right then
      some (source, origin, true)
    else if let some (source, origin) := exchangeSubject c subject.1 capture right left then
      some (source, origin, true)
    else if left.subjects.all (fun w => boundApart c subject.1 w.1) &&
            right.subjects.all (fun w => boundApart c subject.1 w.1) then
      some (subject, capture, exchanged)
    else none

/-- Whether the row has written anything before the step. The entry answer
about a length speaks of the row's entry, so a row with an earlier write, an
exchange or an overwrite or a call that writes the length included, reads it
only through the history. -/
def AState.hasWrites (st : AState Ty) : Bool := !st.boundWrites.isEmpty

def capturedLength (st : AState Ty) (capture : BoundCapture Ty) : Option (CapturedLength Ty) := do
  guard capture.suffix.isEmpty
  let holder ← st.holders.find? (·.name == capture.holder)
  guard (holder.invalid.isNone && holder.capturedRange)
  if capture.generation == 0 then
    let base : RPlace Ty := ⟨.binding capture.holder, [.deref]⟩
    some ⟨⟨holder.targets.map (fun l => (l, base)), some capture⟩, 0⟩
  else (st.refSubjects.lookup capture.holder).bind (·.lengthOrigin)

def provesBoundBefore (c : Ctx Ty) (writes : List (BoundWrite Ty))
    (subject : Loc Ty × RPlace Ty) (capture : Option (BoundCapture Ty))
    (query : RPlace Ty → Query Ty) (needsBound : Bool) : Bool :=
  let source : Option ((Loc Ty × RPlace Ty) × Option (BoundCapture Ty) × Bool) :=
    writes.foldlM (fun (s, origin, changed) w => boundBefore c s origin changed w) (subject, capture, false)
  source.any fun (entry, _, changed) => !(needsBound || changed) || c.proves (query entry.2)

def boundAtFormation (c : Ctx Ty) (st : AState Ty) (base : RPlace Ty)
    (query : RPlace Ty → Query Ty) (onlyExchanged : Bool := false) : Bool :=
  let capture := captureOf c st base
  let needsBound := !onlyExchanged || capture.any (·.generation != 0)
  let written := st.hasWrites
  let capturedProof := if written then capture.bind fun r => do
    let origin ← capturedLength st r
    let writesAtCapture := st.boundWrites.drop (st.boundWrites.length - origin.writeCount)
    let proved := origin.operand.subjects.all fun subject =>
      provesBoundBefore c writesAtCapture subject origin.operand.capture query true
    if r.generation != 0 || proved then some proved else none
  else none
  match capturedProof with
  | some proved => proved
  | none => (lengthSubjects st base).all fun subject =>
      if written then
        -- An exact entry page keeps its captured length. A page prefix may
        -- also describe a descendant with a length of its own.
        let heldPage := match subject.1 with
          | .path p => p.steps.getLast?.any StepR.isPage && subject.2.steps == [StepR.deref]
          | .cover .. => false
        if heldPage then !needsBound || c.proves (query subject.2)
        else provesBoundBefore c st.boundWrites subject capture query needsBound
      else onlyExchanged || c.proves (query subject.2)

/-- The obligations of each range step a formation newly writes, over the
locations of the place before the step: the base type's reference-origin
column gives a range kind, the contiguous kind or the run kind, and `lo <= hi`
and `hi <= len` are proved in the state before the step [DER-1]; a step that
fails either is REF-4's rejection, the rule that owns them. The `len` is
that of the base's subject (`lengthSubjects`): the place the base's reference
variable holds in the state before the step, so a variable bound earlier in
the node is read at its binding. -/
def rangeRejection (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option OwnRejection :=
  let d : Nat := (writtenSteps c p).1
  let written : List (StepR Ty) := (writtenSteps c p).2
  (List.range written.length).findSome? fun (n : Nat) =>
    match (written[n]? : Option (StepR Ty)) with
    | some (.range t lo hi) =>
      match c.tc.rangeKind t with
      | none => some (c.reject "REF-4" "a range step over a base whose row gives no range kind")
      | some _ =>
        let base : RPlace Ty := p.take (d + n)
        let bounded := boundAtFormation c st base (.leLen hi)
        if c.proves (.le lo hi) && bounded then none
        else some (c.reject "REF-4" "the range obligation lo <= hi <= len is not proved")
    | _ => none

-- spec REF-4 5d122c11425c4d49
-- spec REF-4 7eab24e2fdbcf082
/-- The bases of each segment index, selector `all` and page selection a
formation newly writes: a segment index and `all` go over a run of segments
(`segmented`), and a page selection over paged storage (a positive
`pageSize`); a step over any other base is REF-4's rejection. -/
def selectorRejection (c : Ctx Ty) (p : RPlace Ty) : Option OwnRejection :=
  (writtenSteps c p).2.findSome? fun
    | .segment t _ | .segAll t =>
      if c.tc.segmented t then none
      else some (c.reject "REF-4" "a segment index or `all` over a base that is no run of segments")
    | .page t _ =>
      if 0 < c.tc.pageSize t then none
      else some (c.reject "REF-4" "a page selection over a base that is not paged")
    | _ => none

/-- The element and page bounds whose proof source may change inside the row
[OP-4]: an exchange moves it, and an overwrite or a call that writes the length
ends it. A bound the row's entry gives is asked of the entry only through the
row's earlier writes (`boundAtFormation`). -/
def indexAtFormationRejection (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option OwnRejection :=
  let (d, steps) := writtenSteps c p
  (List.range steps.length).findSome? fun n =>
    let base := p.take (d + n)
    let query : Option (RPlace Ty → Query Ty) := match steps[n]? with
      | some (.index _ i) | some (.segment _ i) => some (.ltLen i)
      | some (.page t i) => some (.ltPageCount t i)
      | _ => none
    if query.any (fun q => !boundAtFormation c st base q true) then
      some (c.reject "OP-4" "the subscript's bound at formation is not proved")
    else none

/-- The checks of a formation of a reference to a written place, made
wherever the formation is written, a call argument included [REF-4]: it names
no reference variable as storage, its holder is valid and its root live, each
newly written payload step has its variant fact, each newly written range
step its obligations, and each newly written segment index, `all` and page
selection a base of its kind. A bare reference variable written with its
referent step, which passes that reference, is the formation of the same
path. -/
def formationRejection (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option OwnRejection :=
  match refToRefRejection c p with
  | some x => some x
  | none =>
    match accessRejection c st p with
    | some x => some x
    | none =>
      match payloadRejection c (resolve st p) p with
      | some x => some x
      | none =>
        match rangeRejection c st p with
        | some x => some x
        | none => (selectorRejection c p).orElse fun _ => indexAtFormationRejection c st p

/-- The state with a reference variable bound to locations, valid. -/
def AState.bindRef (st : AState Ty) (r : String) (ls : List (Loc Ty))
    (subjects : RefSubjects Ty := {}) (capturedRange : Bool := false)
    (dependencies : List (SelectionDep Ty) := []) : AState Ty :=
  { st with holders := st.holders.filter (·.name != r) ++
              [{ name := r, targets := ls, capturedRange, dependencies }],
            refSubjects := (r, subjects) :: st.refSubjects }

def formationCapturesRange (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Bool :=
  match (writtenSteps c p).2.getLast? with
  | some step => step.selectsElems
  | none => (holderOf c p).any fun r => (st.holders.find? (·.name == r)).any (·.capturedRange)

def formationSubjects (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : RefSubjects Ty :=
  let operand := boundOperand c st p
  let lengthOrigin := match (writtenSteps c p).2.getLast? with
    | some step =>
      if step.selectsElems then some ⟨operand, st.boundWrites.length⟩ else none
    | none => operand.capture.bind (capturedLength st)
  { places := operand.subjects, lengthOrigin }

-- spec PRE-1 55d6688b3ba9e87f
/-- The selection path and selector are resolved in the same input state.
The selector can itself be named through a reference. The entries step
selects elements, so the formation captures their range and its length as
any formation whose last step selects elements does. -/
def AState.bindEntries (st : AState Ty) (c : Ctx Ty) (r : String) (map keys : RPlace Ty) (i : Sym) :
    AState Ty :=
  let place := map.extend [.keys i]
  let targets := (resolve st map).map (·.extend [.keys i])
  let sets := resolve st keys ++ (dependenciesOf st keys).map (·.selector)
  let fresh := targets.flatMap fun t => sets.map fun k => SelectionDep.mk t k
  st.bindRef r targets (formationSubjects c st place) (formationCapturesRange c st place)
    (dependenciesOf st place ++ fresh).eraseDups

-- spec REF-1 defaa6c7f111bee1
-- spec REF-1 9ec65e18f02968c4
-- spec REF-1 809e2642c03e579d
-- spec REF-1 a8db0b47240e80ae
-- spec REF-2 48267279994ea202
/-- A reference formation bound to `r`: a `let` whose initializer forms a
reference, a binder that therefore takes a reference kind, or an assignment to
a reference variable whose right-hand side forms one, which rebinds the name
and writes no storage. Binding to `q^` makes `r` an alias of `q`'s path. The
captured symbols of the formed path keep the values formation read, so a
later write of the bindings they came from changes no location. Formation
checks that the selected place exists (`formationRejection`): its holder is
valid, its root live, each newly written payload step has its variant fact
and each newly written range step its obligations. -/
def formRef (c : Ctx Ty) (st : AState Ty) (r : String) (p : RPlace Ty) : AState Ty × List OwnRejection :=
  match formationRejection c st p with
  | some x => (st, [x])
  | none => (st.bindRef r (resolve st p) (formationSubjects c st p) (formationCapturesRange c st p)
      (dependenciesOf st p), [])

-- spec REF-4 2e05072e12a54198
-- spec REF-4 255041a4e4ba6297
-- spec REF-4 13ab8ad45b19a481
-- spec REF-4 24d878c64e78a798
-- spec REF-4 6ccf32465baa3c50
/-- A range formation `&b[lo..hi]` bound to `r`: it forms a range reference
exactly when the base type's reference-origin column gives a range kind, the
contiguous kind or the run kind, and is the rejection otherwise; a range over
a range reference's referent has its origin's type and so its kind. Its
obligation `lo <= hi` and `hi <= b.len` must be proved in the state before
the step [DER-1], and one that is not proved is REF-4's rejection, the rule
that owns it (`rangeRejection`). The formation, wherever it is written,
captures its endpoints once as symbols, and its location is the base extended
by the range step: it is the formation of that place, checked as every
formation is. -/
def formRange (c : Ctx Ty) (st : AState Ty) (r : String) (b : RPlace Ty) (lo hi : Sym) :
    AState Ty × List OwnRejection :=
  match c.body.placeTy c.tc b with
  | none => (st, [c.reject "REF-4" "a range step over a base of no known type"])
  | some t => formRef c st r (b.extend [.range t lo hi])

-- spec REF-3 45227286d0030ef0
-- spec REF-3 fabaf8bf6eb4638b
-- spec REF-3 10782ef7ee5a5009
-- spec REF-3 63794645548ae135
-- spec REF-3 087836e4a446122b
/-- A reference stored into an aggregate or returned is the rejection: a
reference never escapes the function that formed or received it. No function
value exists that could capture a reference [FN-5], so a body has no capture
event to judge. A function that finds something returns owned data, such as
an index, and its caller forms the reference. -/
def escapeRejection (c : Ctx Ty) (r : String) (whereTo : String) : OwnRejection :=
  c.reject "REF-3" s!"the reference {r} escapes: {whereTo}"

-- spec OWN-13 d26f8c32c86cf44c
/-- The binders of an arm through a reference: each names the scrutinee's
path extended by its payload step, so sibling binders select different
fields of one variant and [OWN-7] separates them. The selected place stays
valid after the arm ends: only an event of REF-2 ends it. -/
def selectRef (st : AState Ty) (p : RPlace Ty) (v : Nat) (bs : List (String × Nat)) : AState Ty :=
  bs.foldl (fun s (x, i) =>
    let step := [.payload v i]
    s.bindRef x ((resolve st p).map (·.extend step)) { places := lengthSubjects st (p.extend step) } false
      (dependenciesOf st (p.extend step))) st

/-- The type of an operand, when it is a place. -/
def leafTy (c : Ctx Ty) : Leaf Ty → Option Ty
  | .lit _ => none
  | .use p _ => c.body.placeTy c.tc p

/-- Whether an operand is consumed. -/
def Leaf.consumes : Leaf Ty → Bool
  | .use _ .move => true
  | _ => false

/-- Whether a reference's location `t` may lie in the slots of the window at
`x`, of type `w`: it overlaps the window's filled slots, as every element,
range and page reference into the window does [WIN-2], and `x` may be a proper
prefix of it. A reference `x` cannot be a proper prefix of stays valid
[OP-10]: it names a window itself, a place above one, or a place the operation
does not reach, since two places of one root at one depth are one place or
disjoint [OWN-7], whether or not their indices are proved equal. -/
def intoWindow (c : Ctx Ty) (w : Ty) (x t : Loc Ty) : Bool :=
  overlapsLoc c.tc c.proves t (x.extend [.part w .filled]) && mayProperPrefixAt c x t

-- spec OP-10 a7dbd24cf201b6ba
/-- The bounds a reference into the window at `x` was formed under. Its
location cut at the depth of `x` in storage (`takeLevels`) is the window it was
formed into: the window at `x`, or a place the call does not reach, since two
places of one root at one depth are one place or disjoint [OWN-7]. So
`x[lo..hi][i]` beside `x[j]` is cut below its index. An element, a range or a
page step follows: `i < len`, `hi <= len` [REF-4], or that the part of the page
it selects is filled, each asked of the reference's own window. A page
reference selects the extent its formation captured, the one each valid
variable at the location holds in state `st`. An element or a range below a
page is formed under its own offsets in the page. Any other reference has no
bound here.

A location stands here for one formation, whose extent every variable at that
location holds: each formation captures its own symbols, and a loop head gives
each variable its own identities (`Sym`). A lowering that gave two equal
literals one symbol would put two formations of one page at one location, and
the larger extent would end both references, which is more than [OP-10] ends. -/
def windowBounds (st : AState Ty) (x t : Loc Ty) : List (Query Ty) :=
  match x, t with
  | .path q, .path p =>
    if p.root == q.root then
      let own : RPlace Ty := { p with steps := takeLevels p.steps (levelsOf q.steps) }
      match p.steps.drop own.steps.length with
      | .index _ i :: _ => [.ltLen i own]
      | .range _ _ hi :: _ => [.leLen hi own]
      | [.page u k] => (st.holders.filter fun h => h.invalid.isNone && h.targets.contains t).map fun h =>
          .pageFilled u k (.whole ⟨.binding h.name, [.deref]⟩) own
      | .page u k :: .index _ i :: _ => [.pageFilled u k (.index i) own]
      | .page u k :: .range _ _ hi :: _ => [.pageFilled u k (.upto hi) own]
      | _ => []
    else []
  | _, _ => []

/-- The state with every reference into the window at the written place `x`,
of type `w`, made invalid, except where `keeps` keeps it [OP-10]. -/
def endWindowRefs (c : Ctx Ty) (st : AState Ty) (x : RPlace Ty) (w : Ty)
    (keeps : Loc Ty → Loc Ty → Bool) : AState Ty :=
  let ws := resolve st x
  let out := ws.foldl (fun s xl =>
    s.invalidate c (.other fun t => intoWindow c w xl t && !keeps xl t) "a window operation ended its bound") st
  out.recordWrite ws

/-- What a call's substituted row may do to the filled slots of a window
whose `len` it writes [WIN-2]: remove elements, or insert them among the
filled ones. `callKeeps` says which references into the window stay. -/
inductive WindowChange where
  | removes
  | inserts
  deriving DecidableEq, Repr

/-- Whether a call keeps a reference at `t` into the window at `x` whose
filled slots it may change as `k` says. A window row that removes elements,
applied itself (`Body.rowCalls`), ends every reference, whatever bound still
holds after it; a split and the call of a function whose row may remove them
keep the references whose bound the state after them proves, as `insert_at`'s
and a function's insertion do. A reference with no bound here (`windowBounds`)
ends. -/
def callKeeps (c : Ctx Ty) (st : AState Ty) (k : WindowChange) (x t : Loc Ty) : Bool :=
  let bounds := windowBounds st x t
  (k != .removes || !c.body.rowCalls.contains c.node) && !bounds.isEmpty && bounds.all c.after

/-- The windows whose filled slots a call's substituted row may change, with
their types and how. A row that writes a window's `len` and its part `last`,
which stands for every slot the callee's removals from the end reach, may
take back elements; one that writes `len` and `filled` without `next` or
`free` may remove an element at an index or every element, as the rows of
`take_back`, `remove_at`, `clear` and the source of `append` and `split_off`
do. A row that writes `len`, `filled` and `next` or `free` may insert among
the filled slots, as `insert_at`'s does. A row that writes `len` with only
`next` or `free` places elements at the end and changes no filled slot. -/
def windowChanges (c : Ctx Ty) (writes : List (RPlace Ty)) : List (RPlace Ty × Ty × WindowChange) :=
  writes.filterMap fun v =>
    match v.steps.getLast? with
    | some (.measure m) =>
      let x : RPlace Ty := { v with steps := v.steps.dropLast }
      let writesPart : WinPart → Bool := fun w => writes.any fun u =>
        u.root == x.root && u.steps.dropLast == x.steps &&
          (match u.steps.getLast? with
           | some (.part _ w') => w' == w
           | _ => false)
      let change : Option WindowChange :=
        if writesPart .last then some .removes
        else if writesPart .filled then
          if writesPart .next || writesPart .free then some .inserts else some .removes
        else none
      match c.body.placeTy c.tc x, change with
      | some t, some k => if m == Layout.len && c.tc.window t then some (x, t, k) else none
      | _, _ => none
    | _ => none

-- spec OP-10 ed74d12699b464b8
-- spec REF-1 19eaeb6f1ea9abc7
/-- A call's events: its owned operands are used in order and its reference
arguments are resolved and checked, a bare reference variable passing that
reference and any other place forming one there, with every check of a
formation (`formationRejection`); a reference has no permission marker, and
what the callee may write is its effect row's `writes`, with the actual paths
substituted, each a write that invalidates the references it may be a proper
prefix of, another argument's included. A counted binder the row writes,
directly or through a reference to it, is [OWN-11]'s rejection. Where the row
may remove elements of a window or insert them among its filled slots
(`windowChanges`), a reference into the window stays valid only where the
state the call leaves proves the bound it was formed under, its
postconditions or a split's result facts included, as `insert_at`'s are; where
the call applies another window row itself that removes elements, every
reference into the window ends, as at an end take (`popStep`); a row that only
places elements at the end keeps it [OP-10]. `callKeeps` decides this for a
reference that may lie in the window's slots (`intoWindow`). Each result, in
order, binds its binding of `dests`, a write of the whole binding. -/
def callStep (c : Ctx Ty) (st : AState Ty) (args : List (Arg Ty)) (writes : List (RPlace Ty))
    (dests : List String) : AState Ty × List OwnRejection :=
  let (st, rs) := args.foldl (fun (s, rs) a =>
    match a with
    | .own l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')
    | .ref p => (s, rs ++ (formationRejection c s p).toList)) (st, [])
  let rs := rs ++ (countedRejection c c.counted ((writes.flatMap (resolve st)).map Loc.root)).toList
  let st := writes.foldl (writeEffect c) st
  let st := (windowChanges c writes).foldl (fun s (x, w, k) =>
    endWindowRefs c s x w fun xl t => callKeeps c s k xl t) st
  (dests.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) st, rs)

-- spec REF-4 f43cf7e603628def
/-- A window operation that removes the last element of `b` into `x`, an end
take: every reference into the window becomes invalid, whatever bound it was
formed under, a range or page reference like any other, while a reference to
the window itself names the window and stays valid [OP-10]; the removed element
is written whole into `x`. -/
def popStep (c : Ctx Ty) (st : AState Ty) (b : RPlace Ty) (x : String) : AState Ty × List OwnRejection :=
  match accessRejection c st b with
  | some r => (st, [r])
  | none =>
    match c.body.placeTy c.tc b with
    | some w => ((writeEffect c (endWindowRefs c st b w fun _ _ => false) (wholeOf x)).bind x, [])
    | none =>
      let hit := fun t => (resolve st b).any (overlapsLoc c.tc c.proves t)
      let st := (st.recordWrite (resolve st b)).invalidate c (.other hit) "a window operation destroyed its selection"
      ((writeEffect c st (wholeOf x)).bind x,
        [])

/-- An exchange operand forms its place in the state before either write. -/
def swapOperandRejection (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option OwnRejection :=
  (accessRejection c st p).orElse fun _ =>
    (rangeRejection c st p).orElse fun _ => indexAtFormationRejection c st p

theorem swapOperandAccess {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    (h : swapOperandRejection c st p = none) : accessRejection c st p = none := by
  cases he : accessRejection c st p with
  | none => rfl
  | some r => simp [swapOperandRejection, he] at h

/-- The bindings an event begins an atomic statement with, in written order. -/
def Ev.begun : Ev Ty → List String
  | .atomicBegin x h g => (g.named x h).map (·.1)
  | _ => []

/-- The state after an atomic statement's bindings `ns` are bound, each to its
object's whole state [SHARE-2]. -/
def AState.bindStates (a : AState Ty) (ns : List (String × RPlace Ty)) : AState Ty :=
  ns.foldl (fun s y => s.bindRef y.1 [.path ⟨.state y.1, []⟩]) a

/-- The bindings of the atomic statement whose target's binding is `x`. -/
def Body.statementBinders (b : Body Ty) (x : String) : List String :=
  x :: b.nodes.flatMap fun node => node.evs.flatMap fun
    | .atomicBegin y _ g => if y == x then g.beside.map (·.1) else []
    | _ => []

-- spec OWN-1 21ecc9441b4e2467
-- spec OWN-13 a2309c4330f73041
/-- The judgments and the effect of one event. A binding an event
initializes, a `let`'s, a binder's, a call's destination, an end take's or a
creation's, is written whole, which ends every reference below it as a
structural write of a proper prefix does [REF-2]. An exchange consumes nothing:
it writes both places and leaves both roots live. A struct destructuring
binds its named fields to fresh binders of the enclosing block, each owned, as
an own-place arm binds a payload. An atomic update's target must be live and
valid; its other arguments are judged as a call's, and once more after the
take of the target (`laterArgumentRejections`), the target must still be
live after them, since its owner receives the result, and the commit is a
write of the target, which ends every reference below it [OP-12]. Whether an
argument reaches a place another argument consumes, the update's target
included, is [EFF-5]'s comparison of the call's accesses, part L6's. A
starting call's arguments are moved or copied into the call, as a call's
owned arguments are, and its binding stays dead until its join, which writes
it whole: the binding holds the call's result from the join on [WAIT-3]. An
input's binding is written whole in the same way. A
further handle reads the handle it shares and writes its binding whole
[EXEC-2]. An atomic statement reads its handle once, as it begins, and binds
its binding to a reference to the whole state, a root of its own that the
handle forms no path to, so nothing the block does with the handle's place
reaches it; its guard reads through that binding [SHARE-2]. Its completion
ends every reference rooted at the state, the binding's included: the
statement's exclusive access ends there [SHARE-3], and the object may end its
life with it, where the statement was the last of its handles [EXEC-2]. A close
consumes the binding that holds the handle and binds its result, as an
initialization from that binding does; the value its row writes is its own
(`evWrites`). A read or a claim of a decision cell's word reads the cell's
handle; the word is a root of its own that the handle forms no path to, so no
reference ends and no binding changes [SHARE-3]. -/
def evStep (c : Ctx Ty) (st : AState Ty) : Ev Ty → AState Ty × List OwnRejection
  | .init x s => let (st, rs) := useLeaves c st s.leaves; ((writeEffect c st (wholeOf x)).bind x, rs)
  | .assign p s =>
    let (st, rs) := useLeaves c st s.leaves
    let held := if (holderOf c p).isSome then accessRejection c st p else keyRejection c st p
    match held with
    | some r => (st, rs ++ [r])
    | none =>
      match targetJudgment c st p with
      | .rejected r => (st, rs ++ [r])
      | .reinit x => (writeEffect c (st.bind x) p, rs)
      | _ => (writeEffect c st p, rs)
  | .update p _ args writes =>
    match accessRejection c st p with
    | some r => (st, [r])
    | none =>
      let (st, rs) := callStep c st args writes []
      match accessRejection c st p with
      | some r => (st, rs ++ [r])
      | none => (writeEffect c st p, rs)
  | .swap p q =>
    match swapOperandRejection c st p, swapOperandRejection c st q with
    | some r, _ => (st, [r])
    | none, some r => (st, [r])
    | none, none =>
      let out := writeEffect c (writeEffect c st p) q
      ({ out with boundWrites := .exchange (boundOperand c st p) (boundOperand c st q) :: st.boundWrites }, [])
  | .read p => (st, (accessRejection c st p).toList)
  | .formRef r p => formRef c st r p
  | .formRange r b lo hi => formRange c st r b lo hi
  | .formEntries r m keys i =>
    match formationRejection c st m, formationRejection c st keys with
    | none, none => (st.bindEntries c r m keys i, [])
    | some err, _ | _, some err => (st, [err])
  | .test p _ => (st, (accessRejection c st p).toList)
  | .selectRef p v bs =>
    match accessRejection c st p with
    | some r => (st, [r])
    | none => (selectRef st p v bs, [])
  | .select l v bs cov =>
    let (st, rs) := useLeaf c st l
    let fieldTys := ((leafTy c l).bind fun t => (c.tc.variants t)[v]?).getD []
    let rs := rs ++ (if l.consumes then (coveredRejection c fieldTys cov).toList else [])
    (bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) st, rs)
  | .destructure l bs cov =>
    let (st, rs) := useLeaf c st l
    let fieldTys := ((leafTy c l).map c.tc.fields).getD []
    let rs := rs ++ (if l.consumes then (coveredRejection c fieldTys cov).toList else [])
    (bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) st, rs)
  | .call _ args writes dests _ => callStep c st args writes dests
  | .ret ss r =>
    let (st, rs) := useLeaves c st (ss.flatMap Src.leaves)
    match r with
    | some _ => (st, rs ++ [escapeRejection c "the result" "returned"])
    | none => (st, rs)
  | .storeRef r _ => (st, [escapeRejection c r "stored into an aggregate"])
  | .pop b x => popStep c st b x
  | .share x s _ => let (st, rs) := useLeaves c st s.leaves; ((writeEffect c st (wholeOf x)).bind x, rs)
  | .scopeExit scopes =>
    let names := scopes.flatten
    (((st.invalidate c (.scopeEnd names) "its root left scope")).exit names, scopeExitRejections c st names)
  | .branch p => (st, (accessRejection c st p).toList)
  | .start _ args _ => useLeaves c st args
  | .join => (st, [])
  | .joinOne x | .input x _ => ((writeEffect c st (wholeOf x)).bind x, [])
  | .handle x h => ((writeEffect c st (wholeOf x)).bind x, (accessRejection c st h).toList)
  | .close x y =>
    let (st, rs) := useLeaves c st [.use (wholeOf y) .move]
    ((writeEffect c st (wholeOf x)).bind x, rs)
  | .atomicBegin x h g =>
    let st' := st.bindStates (g.named x h)
    (st', (g.named x h).filterMap (fun y => accessRejection c st y.2) ++ g.guard.filterMap (accessRejection c st'))
  | .atomicEnd x =>
    (st.invalidate c (.other fun t => (c.body.statementBinders x).any fun y => t.root == .state y)
      "its atomic statement completed", [])
  | .decide h _ => (st, (accessRejection c st h).toList)

/-! ## The pass over a body -/

/-- The forward predecessors of node `j`. -/
def preds (b : Body Ty) (j : Nat) : List Nat :=
  (List.range j).filter fun i => ((b.nodes[i]?).map (·.succ.contains j)).getD false

/-- The nodes whose backedge returns to `h`. -/
def backPreds (b : Body Ty) (h : Nat) : List Nat :=
  (List.range b.nodes.length).filter fun i => ((b.nodes[i]?).map (·.back == some h)).getD false

/-- The loop heads. -/
def heads (b : Body Ty) : List Nat :=
  (List.range b.nodes.length).filter fun h => !(backPreds b h).isEmpty

/-- The counted binders of the loops whose body holds node `j`. -/
def countedAt (b : Body Ty) (j : Nat) : List String :=
  (heads b).filterMap fun h =>
    match (b.nodes[h]?).bind (·.counted) with
    | some x => if (backPreds b h).any (fun e => decide (h < j) && decide (j ≤ e)) then some x else none
    | none => none

/-- The state at the entry: own-mode parameters live, and each reference
parameter naming its own target. -/
def entryState (b : Body Ty) : AState Ty :=
  b.params.foldl (fun st (x, _, m) =>
    match m with
    | .own => st.bind x
    | .ref => st.bindRef x [.path ⟨.refParam x, []⟩]) {}

/-- Two descriptions of one reference variable joined. -/
def mergeHolder (a b : Holder Ty) : Holder Ty :=
  { a with targets := (a.targets ++ b.targets).eraseDups,
           dependencies := (a.dependencies ++ b.dependencies).eraseDups,
           capturedRange := a.capturedRange && b.capturedRange,
           invalid := match a.invalid with
             | some w => some w
             | none => b.invalid }

/-- A reference variable's description on an edge into a join that does not
bind it: no longer valid, since that edge gives it no reference. -/
def unboundOnEdge (h : Holder Ty) : Holder Ty :=
  { h with capturedRange := false,
           invalid := match h.invalid with
             | some w => some w
             | none => some "an incoming edge does not bind it" }

-- spec REF-1 18dc0d42088d4b7f
-- spec OWN-13 f98dfad96a3f4c32
/-- At a control-flow join, the join of a value selection's delivering arms
included, a reference variable's target is the union of the path sets its
incoming edges may name, and it is valid only where every incoming edge has
it valid, so every check on it holds for every member. An edge that does not
bind the variable has it not valid (`unboundOnEdge`). -/
def joinHolders (xs ys : List (Holder Ty)) : List (Holder Ty) :=
  xs.map (fun h =>
    match ys.find? (·.name == h.name) with
    | some g => mergeHolder h g
    | none => unboundOnEdge h) ++
    (ys.filter fun g => !xs.any (·.name == g.name)).map unboundOnEdge

/-- The descriptions the edges into a join give, joined: the first edge's,
joined with each other edge's in turn (`joinHolders`). -/
def joinEdges : List (List (Holder Ty)) → List (Holder Ty)
  | [] => []
  | hs :: rest => rest.foldl joinHolders hs

/-- The longest common prefix of identical steps. -/
def commonPrefix : List (StepR Ty) → List (StepR Ty) → List (StepR Ty)
  | a :: as, b :: bs => if a == b then a :: commonPrefix as bs else []
  | _, _ => []

-- spec REF-1 0cf440c725fd4c9a
-- spec REF-1 b8289ea7315928aa
-- spec REF-1 dbeb98a099542fcd
/-- A step as the description of reference variable `g` at loop head `h`
holds it, `pre` the kinds of the steps before it in a path rooted at `root`:
each captured value is the header's opaque identity, one for each loop,
variable, root, endpoint and sequence of step kinds down to the step, in place
of the symbol the formation that delivered it captured. Alternatives of `g`
that share the root and these kinds share the identity [REF-1]. -/
def StepR.atHeader (h : Nat) (g : String) (root : SRoot) (pre : List StepTag) : StepR Ty → StepR Ty
  | .key _ => .key (.header h g root (pre ++ [.key]) 0)
  | .keys _ => .keys (.header h g root (pre ++ [.keys]) 0)
  | .index t _ => .index t (.header h g root (pre ++ [.index]) 0)
  | .segment t _ => .segment t (.header h g root (pre ++ [.segment]) 0)
  | .range t _ _ => .range t (.header h g root (pre ++ [.range]) 0) (.header h g root (pre ++ [.range]) 1)
  | .page t _ => .page t (.header h g root (pre ++ [.page]) 0)
  | s => s

/-- Steps as a header's description holds them (`StepR.atHeader`), `pre` the
kinds of the steps before them. -/
def headerSteps (h : Nat) (g : String) (root : SRoot) : List StepTag → List (StepR Ty) → List (StepR Ty)
  | _, [] => []
  | pre, s :: rest => s.atHeader h g root pre :: headerSteps h g root (pre ++ [s.tag]) rest

/-- A place as the description of reference variable `g` at loop head `h`
holds it: its static path shape with opaque captured offsets. -/
def RPlace.atHeader (h : Nat) (g : String) (p : RPlace Ty) : RPlace Ty :=
  ⟨p.root, headerSteps h g p.root [] p.steps⟩

/-- A location as the description of a reference variable `g` that the loop
of head `h` may rebind holds it: a static path shape with opaque captured
offsets, and a cover as the holder's own, at its anchor with the target
identity `(h, g)` and no suffix, which keeps whether it crossed a measure
[REF-1]. -/
def Loc.atHeader (h : Nat) (g : String) : Loc Ty → Loc Ty
  | .path p => .path (p.atHeader h g)
  | .cover a t suf measured => .cover (a.atHeader h g) (h, g) [] (Loc.cover a t suf measured).throughMeasure

/-- A reference variable as loop head `h` takes it from an edge into the head:
a variable of `rebound`, one a continuing path of the loop may rebind, with its
locations as the header's description holds them (`Loc.atHeader`), each once,
and any other as it is [REF-1]. -/
def Holder.atHeader (h : Nat) (rebound : List String) (x : Holder Ty) : Holder Ty :=
  if rebound.contains x.name then
    { x with targets := (x.targets.map (Loc.atHeader h x.name)).eraseDups
             dependencies := (x.dependencies.map fun d =>
               SelectionDep.mk (d.target.atHeader h x.name)
                 (d.selector.atHeader h ("$keys" ++ x.name))).eraseDups }
  else x

theorem Holder.atHeader_name (h : Nat) (rebound : List String) (x : Holder Ty) :
    (x.atHeader h rebound).name = x.name := by
  unfold Holder.atHeader
  split <;> rfl

theorem Holder.atHeader_invalid (h : Nat) (rebound : List String) (x : Holder Ty) :
    (x.atHeader h rebound).invalid = x.invalid := by
  unfold Holder.atHeader
  split <;> rfl

/-- A state as loop head `h` takes it from an edge into the head: its
reference variables as the head takes them (`Holder.atHeader`). -/
def AState.atHeader (h : Nat) (rebound : List String) (a : AState Ty) : AState Ty :=
  { a with holders := a.holders.map (Holder.atHeader h rebound) }

/-- The reference variables an event binds. -/
def Ev.boundRefs : Ev Ty → List String
  | .formRef r _ | .formRange r .. | .formEntries r .. => [r]
  | .selectRef _ _ bs => bs.map (·.1)
  | _ => []

/-- One round of `continuing`: nodes at or after the head that are in
`acc` or have an edge into it. An inner backedge may follow the last
`continue` to the outer loop and still lead to it. -/
def continuingStep (b : Body Ty) (h : Nat) (acc : List Nat) : List Nat :=
  (List.range b.nodes.length).filter fun j =>
    decide (h ≤ j) &&
      (acc.contains j ||
        match b.nodes[j]? with
        | some nd => nd.succ.any acc.contains || (nd.back.map acc.contains).getD false
        | none => false)

/-- The nodes of the loop of head `h` from which one of its backedges is
reached by edges within the loop: the nodes of its structurally continuing
body paths. Each round adds the nodes with an edge into one found, and there
are no more rounds than nodes. -/
def continuing (b : Body Ty) (h : Nat) : List Nat :=
  (List.range b.nodes.length).foldl
    (fun acc _ => continuingStep b h acc) (backPreds b h)

-- spec REF-1 186c25fe6f793740
/-- The reference variables a structurally continuing body path of the loop
of head `h` may rebind: those an event of a node of `continuing` binds. A
node that is no loop head rebinds none. -/
def reboundAt (b : Body Ty) (h : Nat) : List String :=
  if (heads b).contains h then
    (continuing b h).flatMap fun j => ((b.nodes[j]?).map fun nd => nd.evs.flatMap Ev.boundRefs).getD []
  else []

/-- A location as a header's description takes it for a root it does not
hold: a path as it is delivered, and a cover as the holder's own, at its
anchor with the target identity `tgt` and no suffix, which keeps whether it
crossed a measure [REF-1]. -/
def Loc.asOwn (tgt : Nat × String) : Loc Ty → Loc Ty
  | .cover a t suf measured => .cover a tgt [] (Loc.cover a t suf measured).throughMeasure
  | l => l

-- spec REF-1 0cf440c725fd4c9a
-- spec REF-1 3f5b9ed83ebd7953
/-- One incoming location joined into a header's description of one
reference variable, `tgt` naming the header and the variable. A shape already
in the description keeps it; a location of a root the description does not
hold adds the root, a path as it is delivered and a cover as the holder's own
(`Loc.asOwn`), since each rebound header holder has a target identity of its
own [REF-1]; otherwise the alternatives of that root become one cover
`R.**` whose known prefix is the longest common identical prefix of them and
the incoming location, which an existing cover's prefix only shortens and
further descent leaves as it is. A cover holds no nested `**`, and it crossed
a measure where an alternative it stands for did. -/
def contribute (tgt : Nat × String) (cur : List (Loc Ty)) (l : Loc Ty) : List (Loc Ty) :=
  if cur.contains l then cur else
  let r := l.root
  let same := cur.filter (·.root == r)
  if same.isEmpty then cur ++ [l.asOwn tgt] else
  let pre := same.foldl (fun acc x => commonPrefix acc x.known.steps) l.known.steps
  let cov : Loc Ty := .cover ⟨r, pre⟩ tgt [] (l.throughMeasure || same.any Loc.throughMeasure)
  if same == [cov] then cur else cur.filter (·.root != r) ++ [cov]

/-- The location a group with common roots retains for one side of
a target and selector pair. -/
def summarizePart (t : Nat × String) (same : List (Loc Ty)) (loc : Loc Ty) : Loc Ty :=
  if same.isEmpty then loc.asOwn t
  else if same.all (· == loc) then loc
  else
    let pre := same.foldl (fun p x => commonPrefix p x.known.steps) loc.known.steps
    .cover ⟨loc.root, pre⟩ t [] (loc.throughMeasure || same.any Loc.throughMeasure)

def SelectionDep.matchesRoots (d x : SelectionDep Ty) : Bool :=
  x.target.root == d.target.root && x.selector.root == d.selector.root

def SelectionDep.summary (d : SelectionDep Ty) (h : Nat) (name : String)
    (same : List (SelectionDep Ty)) : SelectionDep Ty :=
  ⟨summarizePart (h, name) (same.map (·.target)) d.target,
    summarizePart (h, "$keys" ++ name) (same.map (·.selector)) d.selector⟩

/-- Backedges contribute to a pair of roots at a time. Shorten a target's
and its selector's common prefixes independently, keeping the pair together.
As for targets, an unchanged cover stays in its original position. -/
def contributeDep (h : Nat) (name : String) (cur : List (SelectionDep Ty))
    (d : SelectionDep Ty) : List (SelectionDep Ty) :=
  if cur.contains d then cur else
  let same := cur.filter d.matchesRoots
  let pair := d.summary h name same
  if same == [pair] then cur else cur.filter (fun x => !d.matchesRoots x) ++ [pair]

/-- A reference variable of `rebound` as it enters loop head `h` from all the
entering edges together, one description for each root [REF-1]: each of
its locations is a contribution (`contribute`), as each location a backedge
delivers is. Any other variable is as it is. The key sets it depends on are
joined once the backedges' are there too (`Holder.joinKeySets`). -/
def Holder.joinEntering (h : Nat) (rebound : List String) (x : Holder Ty) : Holder Ty :=
  if rebound.contains x.name then
    { x with targets := x.targets.foldl (contribute (h, x.name)) [] }
  else x

theorem Holder.joinEntering_name (h : Nat) (rebound : List String) (x : Holder Ty) :
    (x.joinEntering h rebound).name = x.name := by
  unfold Holder.joinEntering
  split <;> rfl

theorem Holder.joinEntering_invalid (h : Nat) (rebound : List String) (x : Holder Ty) :
    (x.joinEntering h rebound).invalid = x.invalid := by
  unfold Holder.joinEntering
  split <;> rfl

theorem Holder.joinEntering_dependencies (h : Nat) (rebound : List String) (x : Holder Ty) :
    (x.joinEntering h rebound).dependencies = x.dependencies := by
  unfold Holder.joinEntering
  split <;> rfl

/-- Pairs of a target and a key set with one place for each root of a key
set, whichever targets it selects: the join of every such place of the pairs
(`contribute`), `t` naming its identity. -/
def joinSelectors (t : Nat × String) (ds : List (SelectionDep Ty)) : List (SelectionDep Ty) :=
  let sets := (ds.map (·.selector)).foldl (contribute t) []
  (ds.flatMap fun d => (sets.filter (·.root == d.selector.root)).map (SelectionDep.mk d.target)).eraseDups

-- spec REF-1 0dd716cc64917268
/-- A reference variable of `rebound` at loop head `h` with the key sets it
depends on described as its targets are, one description for each root
[REF-1, PRE-1]. Any other variable is as it is. -/
def Holder.joinKeySets (h : Nat) (rebound : List String) (x : Holder Ty) : Holder Ty :=
  if rebound.contains x.name then
    { x with dependencies := joinSelectors (h, "$keys" ++ x.name) x.dependencies }
  else x

theorem Holder.joinKeySets_name (h : Nat) (rebound : List String) (x : Holder Ty) :
    (x.joinKeySets h rebound).name = x.name := by
  unfold Holder.joinKeySets
  split <;> rfl

theorem Holder.joinKeySets_invalid (h : Nat) (rebound : List String) (x : Holder Ty) :
    (x.joinKeySets h rebound).invalid = x.invalid := by
  unfold Holder.joinKeySets
  split <;> rfl

theorem Holder.joinKeySets_targets (h : Nat) (rebound : List String) (x : Holder Ty) :
    (x.joinKeySets h rebound).targets = x.targets := by
  unfold Holder.joinKeySets
  split <;> rfl

/-- The contribution of one backedge to one holder's summary. -/
def addBack (g : Holder Ty) (h : Nat) (acc : Holder Ty) (s : AState Ty) : Holder Ty :=
  let b := (s.holders.find? (·.name == g.name)).getD (unboundOnEdge { name := g.name, targets := [] })
  { acc with targets := (b.targets.filter fun l => !g.targets.contains l).foldl (contribute (h, g.name)) acc.targets,
             dependencies := (b.dependencies.filter fun d => !g.dependencies.contains d).foldl
               (contributeDep h g.name) acc.dependencies,
             capturedRange := acc.capturedRange && b.capturedRange,
             invalid := match acc.invalid, g.invalid with
               | some w, _ => some w
               | none, none => b.invalid
               | none, some _ => none }

/-- Update the previous summary at the name of a holder at this head. -/
def summarizeHolder (old : List (Holder Ty)) (h : Nat) (backs : List (AState Ty)) (g : Holder Ty) :=
  let was : Holder Ty := (old.find? (·.name == g.name)).getD
    { name := g.name, targets := [], capturedRange := true }
  backs.foldl (addBack g h) was

-- spec REF-1 186c25fe6f793740
-- spec REF-1 21d4358c077a9688
-- spec REF-2 ad60202307824531
/-- What the backedges of loop head `h` add to the description `cur` the head
holds in this round, joined into what they added in the rounds before,
`old`: for each reference variable in scope at the head, the locations a
structural backedge delivers after its scope-exit invalidations that the
head's description does not hold, each a contribution (`contribute`), and the
validity a backedge ends of a variable the head holds valid. A backedge whose
state does not bind the variable delivers no location and has it not valid
(`unboundOnEdge`). A variable no continuing path of the loop rebinds is
delivered as the head holds it and adds no location, so only a rebound
variable has a description here. A rebound variable's cover has the current
target identity `(h, name)`, distinct for the arbitrary iteration; equal
covers alone establish neither equal nor disjoint targets. -/
def headerHolders (old cur : List (Holder Ty)) (h : Nat) (backs : List (AState Ty)) : List (Holder Ty) :=
  cur.map (summarizeHolder old h backs)

/-- The states before and after each node of one pass, and its rejections. -/
structure PassOut (Ty : Type) where
  ins : List (Option (AState Ty))
  outs : List (Option (AState Ty))
  rejections : List OwnRejection

/-- Whether locations include one rooted at a local binding that `live`
does not hold. -/
def namesDeadLocal (live : List String) (ls : List (Loc Ty)) : Bool :=
  ls.any fun l =>
    match l.root with
    | .binding y => !live.contains y
    | _ => false

-- spec REF-1 4c5acd2ba36e1d9a
-- spec PRE-1 55d6688b3ba9e87f
/-- The description on entry to loop head `h` of each reference variable in
scope on its entering edges: what the entering edges deliver in this round,
the seed, joined with what the header's backedges added in the rounds before,
`summary`'s, each location a contribution (`contribute`); it is valid where
the entering edges hold it valid, no backedge ended it, and the summary names
no local binding the head does not hold live (`live`) [REF-1]. A reference to
a key set rooted there would not be valid at the head either, so the summary
also depends on no such set [PRE-1]. The entering
description is read anew in every round, so what an earlier or an enclosing
loop's summary changes of it reaches the header [REF-1], and a location a
round before delivered that the entering edges no longer deliver is not
kept: a variable the loop does not rebind holds at the head what enters. -/
def enterHolders (h : Nat) (live : List String) (enter : List (Holder Ty)) (summary : List (Holder Ty)) :
    List (Holder Ty) :=
  enter.map fun e =>
    match summary.find? (·.name == e.name) with
    | some g =>
      { e with targets := g.targets.foldl (contribute (h, e.name)) e.targets,
               dependencies := g.dependencies.foldl (contributeDep h e.name) e.dependencies,
               capturedRange := e.capturedRange && g.capturedRange,
               invalid := match e.invalid with
                 | some w => some w
                 | none =>
                   match g.invalid with
                   | some w => some w
                   | none =>
                     if namesDeadLocal live g.targets then
                       some "its loop header summary names a binding not live at the header"
                     else if namesDeadLocal live (g.dependencies.map (·.selector)) then
                       some "its loop header summary depends on a key set not live at the header"
                     else none }
    | none => e

/-- A header's summary after a round: what the round's backedges added to
each variable the head held (`headerHolders`), and, as it was, the summary of
each variable the head did not hold in this round. None is dropped, so a
round adds a variable, adds a root to one, turns a root's shape into a cover,
shortens a cover, ends a validity or loses the guarantee of a captured range.
It does not narrow what the backedges added [REF-1]. -/
def keepHolders (old new : List (Holder Ty)) : List (Holder Ty) :=
  old.map (fun g => (new.find? (·.name == g.name)).getD g) ++ new.filter fun n => !old.any (·.name == n.name)

/-- The summary of one head, empty before its first contribution. -/
def summaryAt (extra : List (Nat × List (Holder Ty))) (j : Nat) : List (Holder Ty) :=
  ((extra.find? (·.1 == j)).map (·.2)).getD []

/-- A node's state joins its forward
predecessors' (`joinLive`, `joinEdges`), whose disagreement is LIV-1's
rejection at every join, a loop head included; a loop head takes its entering
edges' joined liveness, judged against the backedges by `loopAgreement`, and
for its reference variables the entering edges' descriptions, each variable
the loop may rebind with opaque captured offsets (`Holder.atHeader`,
`reboundAt`) and one description for each root (`Holder.joinEntering`), joined
with what the summary holds of its backedges (`enterHolders`), its key sets
last (`Holder.joinKeySets`). The entry node's state is the entry state, which is what
enters a loop whose head it is: its reference variables' descriptions are
joined with that header's summary in the same way. -/
def passInput (c : Ctx Ty) (ps : List (AState Ty)) (summary : List (Holder Ty)) :
    AState Ty × List OwnRejection :=
  if c.node == 0 then
    let s := entryState c.body
    ({ s with holders := (enterHolders c.node s.live
                           ((s.holders.map (Holder.atHeader c.node (reboundAt c.body c.node))).map
                             (Holder.joinEntering c.node (reboundAt c.body c.node))) summary).map
                           (Holder.joinKeySets c.node (reboundAt c.body c.node)), refSubjects := [], boundWrites := [] }, [])
  else
    let joined := joinEdges (ps.map (·.holders))
    let live := joinLive c ps
    let hs := if (heads c.body).contains c.node then
        (enterHolders c.node live.1.live
          ((joined.map (Holder.atHeader c.node (reboundAt c.body c.node))).map
            (Holder.joinEntering c.node (reboundAt c.body c.node))) summary).map
          (Holder.joinKeySets c.node (reboundAt c.body c.node))
      else joined
    ({ live.1 with holders := hs, refSubjects := [], boundWrites := [] }, live.2)

/-- The state and rejections after the events of one node. -/
def passEvents (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) : AState Ty × List OwnRejection :=
  es.foldl (fun acc e =>
    let next := evStep c acc.1 e
    (next.1, acc.2 ++ next.2)) (a, [])

/-- One node of the forward pass, reading the outputs of earlier nodes. -/
def passStep (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : List (Nat × List (Holder Ty))) (acc : PassOut Ty) (j : Nat) : PassOut Ty :=
  let c : Ctx Ty := { tc, pr, body := b, node := j, counted := countedAt b j }
  let ps := (preds b j).filterMap fun i => (acc.outs[i]?).bind id
  let input := passInput c ps (summaryAt extra j)
  let node : Node Ty := (b.nodes[j]?).getD {}
  let output := passEvents c input.1 node.evs
  { ins := acc.ins.set j (some input.1), outs := acc.outs.set j (some output.1),
    rejections := acc.rejections ++ input.2 ++ output.2 }

/-- One forward pass in source order. -/
def runPass (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : List (Nat × List (Holder Ty))) : PassOut Ty :=
  (List.range b.nodes.length).foldl (passStep tc pr b extra)
    { ins := List.replicate b.nodes.length none, outs := List.replicate b.nodes.length none, rejections := [] }

/-- The loop-head agreement of every backedge. -/
def loopRejections (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) (po : PassOut Ty) :
    List OwnRejection :=
  (List.range b.nodes.length).flatMap fun e =>
    match (b.nodes[e]?).bind (·.back) with
    | some h =>
      match (po.ins[h]?).bind id, (po.outs[e]?).bind id with
      | some enter, some back => loopAgreement { tc, pr, body := b, node := h } enter back
      | _, _ => []
    | none => []

/-- The places used to compute a value, in operand order. -/
def Src.places (s : Src Ty) : List (RPlace Ty) :=
  s.leaves.filterMap fun | .use p _ => some p | .lit _ => none

/-- The places an event names, including those used to compute its values,
each judged in the state before the event: an atomic statement's handle, and
not its guard's places, which read through the binding it makes. -/
def Ev.places : Ev Ty → List (RPlace Ty)
  | .init _ s | .share _ s _ => s.places
  | .assign p s => p :: s.places
  | .update p _ args ws => p :: ws ++ args.filterMap fun | .ref q => some q | .own (.use q _) => some q | _ => none
  | .swap p q => [p, q]
  | .read p => [p]
  | .formRef _ p => [p]
  | .formRange _ p _ _ => [p]
  | .formEntries _ p keys _ => [p, keys]
  | .test p _ => [p]
  | .selectRef p _ _ => [p]
  | .select (.use p _) _ _ _ => [p]
  | .destructure (.use p _) _ _ => [p]
  | .call _ args ws _ _ => ws ++ args.filterMap fun | .ref p => some p | .own (.use p _) => some p | _ => none
  | .ret ss r => ss.flatMap Src.places ++ r.toList
  | .pop p _ => [p]
  | .branch p => [p]
  | .start _ args _ => args.filterMap fun | .use p _ => some p | .lit _ => none
  | .handle _ h | .decide h _ => [h]
  | .atomicBegin x h g => (g.named x h).map (·.2)
  | .close _ y => [wholeOf y]
  | _ => []

omit [DecidableEq Ty] in
/-- The places of a list of values are those of their operands. -/
theorem Src.mem_places {ss : List (Src Ty)} {p : RPlace Ty} :
    p ∈ ss.flatMap Src.places ↔
      p ∈ (ss.flatMap Src.leaves).filterMap (fun | .use p _ => some p | .lit _ => none) := by
  constructor
  · intro h
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp h
    exact List.mem_filterMap.mpr ⟨l, List.mem_flatMap.mpr ⟨s, hs, hl⟩, he⟩
  · intro h
    obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp h
    obtain ⟨s, hs, hl⟩ := List.mem_flatMap.mp hl
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr ⟨l, hl, he⟩⟩

/-- The reference variables an event can bind, the root its locations can
have besides those of the variables it reads through, and the most steps by
which a location it binds is longer than the longest the state held. Only a
formation, a range formation, an arm through a reference and an atomic
statement's begin, which binds its binding to the state's root, bind one. -/
def Ev.refBounds : Ev Ty → List String × List SRoot × Nat
  | .formRef r p => ([r], [p.root], p.steps.length)
  | .formRange r p _ _ => ([r], [p.root], p.steps.length + 1)
  | .formEntries r p keys _ => ([r], [p.root, keys.root], p.steps.length + 1 + keys.steps.length)
  | .selectRef p _ bs => (bs.map (·.1), [p.root], bs.length * (p.steps.length + 1))
  | .atomicBegin x h g => ((g.named x h).map (·.1), (g.named x h).map (.state ·.1), 0)
  | _ => ([], [], 0)

-- spec REF-1 23cf75bd3b605832
/-- A bound on the rounds the header summaries need, from the body as
written. A header's summary holds what its backedges added for each of at
most `names` reference variables, the reference parameters and the names the
events bind, with locations of at most `roots` roots, the reference
parameters' targets and the roots the binding events write. Each holder has
one slot per root and two per pair of target and selector roots.
A round that changes a summary adds a
variable, ends a validity, loses the guarantee of a captured range,
adds a root to a description, turns a root's shape
into a cover once, shortens a cover's prefix, or marks a cover once as one
that crossed a measure. A location a pass delivers
is at most `grow` steps longer than the longest location of the summaries the
pass started from, a shape enters a summary only where a root is added, a
cover entering where a root is added keeps the anchor of the delivered cover,
which is no longer than that location, and any other cover's prefix is a
prefix of a shape it replaces, so no prefix is longer than
`grow * (slots + 1)`. The procedure therefore ends without a pass count,
timeout or budget that could decide a verdict. -/
def summaryFuel (b : Body Ty) : Nat :=
  let evs := b.nodes.flatMap (·.evs)
  let names := (b.params.filter (·.2.2 == .ref)).length + (evs.map fun e => e.refBounds.1.length).foldl (· + ·) 0
  let roots := (b.params.filter (·.2.2 == .ref)).length + (evs.map fun e => e.refBounds.2.1.length).foldl (· + ·) 0
  let grow := (evs.map fun e => e.refBounds.2.2).foldl (· + ·) 0
  -- For each pair of target and selector roots two more prefixes can
  -- grow and shorten, each bounded by the same argument as a target.
  let slots := b.nodes.length * names * (roots + 2 * roots * roots)
  3 * b.nodes.length * names + slots * (grow * (slots + 1) + 3) + 2

/-- The contribution of a pass to each head's summary: what each backedge's
state delivers, each variable the loop may rebind with opaque captured
offsets (`AState.atHeader`, `reboundAt`). -/
def nextSummaries (b : Body Ty) (po : PassOut Ty) (extra : List (Nat × List (Holder Ty))) :=
  (heads b).map fun h =>
    let cur := (((po.ins[h]?).bind id).map (·.holders)).getD []
    let old := summaryAt extra h
    (h, keepHolders old (headerHolders old cur h
      (((backPreds b h).filterMap fun e => (po.outs[e]?).bind id).map (AState.atHeader h (reboundAt b h)))))

/-- Passes until every header's summary settles: the last pass, the settled
summaries, and whether they settled within `fuel` rounds. A header's summary
holds what its backedges added to the descriptions its head held: each round
joins into it what the pass's backedges deliver beyond the head's description
(`headerHolders`) and keeps the rest (`keepHolders`), and the next pass joins
it with what then enters the head (`enterHolders`). -/
def settle (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) :
    Nat → List (Nat × List (Holder Ty)) → PassOut Ty × List (Nat × List (Holder Ty)) × Bool
  | 0, extra => (runPass tc pr b extra, extra, false)
  | n + 1, extra =>
    let po := runPass tc pr b extra
    let extra' := nextSummaries b po extra
    if extra' == extra then (po, extra, true) else settle tc pr b n extra'

/-- The analysis of a body: its settled pass, its rejections and whether the
summaries settled. -/
structure Analysis (Ty : Type) where
  pass : PassOut Ty
  rejections : List OwnRejection
  converged : Bool

/-- The analysis of one body. -/
def analyzeBody (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) : Analysis Ty :=
  let (po, _, conv) := settle tc pr b (summaryFuel b) []
  { pass := po, rejections := po.rejections ++ loopRejections tc pr b po, converged := conv }

/-- Whether a body's effect row writes a path of parameter `x`. -/
def Body.writesParam (b : Body Ty) (x : String) : Bool :=
  b.row.any fun e => e.path.param == x && e.cat == .writes

/-- Whether a reference at location `l` of body `b` may select a descriptor
word: its path crossed a measure, or it starts at what an argument selects and
the row of `b` writes nothing through that parameter. A written parameter
receives no reference to a word, for the judgment refuses such an argument
[TYPE-2]. -/
def Loc.mayWord (b : Body Ty) (l : Loc Ty) : Bool :=
  l.throughMeasure ||
    match l.known.root with
    | .refParam y => !b.writesParam y
    | _ => false

/-- Whether an event writes a place that may be a descriptor word or lie
through one, in the state before it: the target of an assignment or an
in-place update, either operand of an exchange, or a reference argument at a
parameter for which the callee's row has a `writes` entry. Each member of the
target's set is judged [REF-1]. A window operation writes its measures itself,
and a row may name one among its writes [EFF-2], so neither is judged here;
the storage passed to such a row is no measure. -/
def writesMeasure (prog : OwnProgram Ty) (st : AState Ty) (e : Ev Ty) : Bool :=
  let through := fun (p : RPlace Ty) => (resolve st p).any Loc.throughMeasure
  let passed := fun (f : Nat) (args : List (Arg Ty)) (off : Nat) =>
    (List.range args.length).any fun i =>
      match args[i]?, prog[f]? with
      | some (.ref p), some cb =>
        (match cb.params[i + off]? with
         | some (x, _) => cb.writesParam x && through p
         | none => false)
      | _, _ => false
  match e with
  | .assign p _ => through p
  | .swap p q => through p || through q
  | .update p f args _ => through p || passed f args 1
  | .call f args _ _ _ => passed f args 0
  | _ => false

-- spec TYPE-2 295ad915c2692abb
-- spec TYPE-2 b8996b0a79ecfaca
-- spec REF-1 21d4358c077a9688
/-- The writes of descriptor words a body makes [TYPE-2, condition 3], each at
the state its event is reached in, over the settled pass: a loop head's
summary keeps whether a location crossed a measure (`Loc.cover`). A declared
field's `readonly` has no mark in this view: no write to one can break
storage, and chapter 6 judges it. -/
def measureRejections (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (prog : OwnProgram Ty) (b : Body Ty)
    (po : PassOut Ty) : List OwnRejection :=
  (List.range b.nodes.length).flatMap fun j =>
    match (po.ins[j]?).bind id, b.nodes[j]? with
    | some st, some node =>
      let c : Ctx Ty := { tc, pr, body := b, node := j, counted := countedAt b j }
      (node.evs.foldl (fun (acc : List OwnRejection × AState Ty) e =>
        (acc.1 ++ (if writesMeasure prog acc.2 e then [c.reject "TYPE-2" "a write to or through a measure"] else []),
          (evStep c acc.2 e).1)) ([], st)).1
    | _, _ => []

/-- The state a relation is judged in, from the state on entry to its node:
after the events before it, and after the ends of the scopes of the node's
exit that end before it (`ClauseRead`). -/
def clauseState (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) (r : ClauseRead Ty) : AState Ty :=
  let here := (evs.take r.after).foldl (fun s e => (evStep c s e).1) st
  match r.left, evs[r.after]? with
  | n + 1, some (.scopeExit scopes) => (evStep c here (.scopeExit (scopes.take (n + 1)))).1
  | _, _ => here

-- spec REF-2 901c3b6dca889f0b
-- spec OWN-17 6e670303949d3738
/-- The reads that the relations of a body make of a dead binding or through
an invalid reference, each judged as any access is (`accessRejection`) in the
state of its relation, over the settled pass. At a loop's head that state is
the summary, which covers the arrival on entry and each repetition, so a step
of a separation certificate is refused where any iteration ends what it reads
through. The relation's instance is derived elsewhere [REL-6]; whether the reference is
valid is a judgment of ownership and no fact of the state [REF-2]. -/
def clauseRejections (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) (po : PassOut Ty) :
    List OwnRejection :=
  (List.range b.nodes.length).flatMap fun j =>
    match (po.ins[j]?).bind id, b.nodes[j]? with
    | some st, some node =>
      let c : Ctx Ty := { tc, pr, body := b, node := j, counted := countedAt b j }
      node.reads.filterMap fun r => accessRejection c (clauseState c st node.evs r) r.place
    | _, _ => []

/-- Whether an atomic update's first argument consumes its target: it does
unless the target's type has copy, when the spelling reads it [OP-12,
OWN-16]. -/
def targetConsumed (c : Ctx Ty) (p : RPlace Ty) : Bool :=
  !((c.body.placeTy c.tc p).map c.tc.copy).getD false

/-- What an access reads of the key a map's subscript names [OP-4]: the
binding of the saved reference or one byte of the captured operand.
A direct slice has no holder, even if its base is itself a reference. -/
structure KeyRead where
  var : Option String
  sym : Sym
  byte : Option Nat
  deriving DecidableEq

/-- What a static access with no written place of its own is of, where its
locations do not say: a read of a map's key, or the one access of the word of
the one-word cell that the handle at `handle` names, a claim where `claim`
says so [SHARE-3]. -/
inductive Subject (Ty : Type) where
  | key (read : KeyRead)
  | word (handle : RPlace Ty) (claim : Bool)
  deriving DecidableEq

/-- One access a node's step makes: its kind and the locations its place may
be, with the first consumption of an in-place update identified [OP-12], and
the written place it is at, which the step resolves when it makes the access
(`accessHeld`); `none` for an access of a whole binding, whose place the
locations give, for a read of a key's byte and for the access of a cell's
word, whose places `subject` gives. The word is at no location, since a
location is a path of the storage a handle is in and no path reaches a word
[EXEC-2]: what judges an event's locations, an effect row's cover first,
judges the read of its handle and not the word [SHARE-3]. -/
structure SAccess (Ty : Type) where
  kind : AccessKind
  locs : List (Loc Ty)
  updateTarget : Bool
  place : Option (RPlace Ty)
  subject : Option (Subject Ty)

/-- Whether an access is of a cell's word. -/
def SAccess.isWord (s : SAccess Ty) : Bool :=
  match s.subject with
  | some (.word ..) => true
  | _ => false

/-- The location of a binding's whole value. -/
def bindingLoc (x : String) : Loc Ty := .path ⟨.binding x, []⟩

/-- A read of the binding a captured symbol is taken from. -/
def symRead (b : Body Ty) (i : Sym) : List (SAccess Ty) :=
  match b.syms.find? (·.1 == i) with
  | some (_, x) => [⟨.read, [bindingLoc x], false, none, none⟩]
  | none => []

/-- What a list of accesses holds of the two reads that the source and a step
count differently: the number of reads each key's bytes take, and whether the
length a range reference captured (`isCapturedLength`) is read at all. -/
structure ReadWidths where
  key : Sym → Nat
  length : Bool

/-- One read for each key and for each captured length: the list the source
alone gives, by which an effect row is judged (`rowsCover`). A key that turns
out empty is listed too. -/
def oneRead : ReadWidths := ⟨fun _ => 1, true⟩

/-- The reads of the key a map's subscript names [OP-4]: the binding its
symbol is captured from, then the bytes the reference there names, in order,
`kw.key i` of them. -/
def keyAccesses (kw : ReadWidths) (b : Body Ty) (st : AState Ty) (i : Sym) : List (SAccess Ty) :=
  match b.keyVar? i with
  | some k =>
    ⟨.read, [bindingLoc k], false, none, some (.key ⟨some k, i, none⟩)⟩ ::
      (List.range (kw.key i)).map fun n => ⟨.read, resolve st (keyPlace k), false, none, some (.key ⟨some k, i, some n⟩)⟩
  | none => []

/-- Whether a location selects a range's elements rather than one place. -/
def Loc.elems (l : Loc Ty) : Bool :=
  let last :=
    match l with
    | .path p => p.steps.getLast?
    | .cover a _ suf _ => (a.steps ++ suf).getLast?
  match last with
  | some (.keys _) | some (.range ..) | some (.page ..) | some (.segAll _) | some (.segment ..) => true
  | _ => false

/-- A read of descriptor word `w` of the storage the locations select, the
storage written place `p` names. -/
def wordRead (ls : List (Loc Ty)) (p : RPlace Ty) (w : Nat) : SAccess Ty :=
  ⟨.read, ls.map (·.extend [.measure w]), false, some (p.extend [.measure w]), none⟩

/-- The reads resolving a written place makes, in order: the reference
variable it reads through, or the atomic statement's binding whose reference
names the state it is rooted at [SHARE-2], then, step by step, the binding each
captured symbol is read from, and the descriptor words a subscript, range,
page or part step reads from the storage before it. A key step takes its reads from `keys`; a segment step reads its index.

A segment index or `all` as the last written step is the formation of the
reference, for OP-4 admits a run selector only there, below its length and
below a further subscript, and it then reads what determines the length the
reference captures [REF-4]. `all` reads the element total, and a segment index
the run's boundaries (`Layout.bounds`), which are one part of the storage: the
model has no separate word for `s[i].len`, so this part stands for it. Only a
write of the whole run changes either, as in the specification. No row names these
words, a ring's `head` or a segment's boundaries: each is one of
`Loc.positionReads` of a location the place resolves to
(`resolveAccesses_position`), so a row that covers a read of the location
covers them. The `len` a page or a window part reads is not, and a path names
it. -/
def resolveWithKeys (keys : Sym → List (SAccess Ty)) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty)
    (offsets : Sym → List (SAccess Ty) := symRead c.body) : List (SAccess Ty) :=
  let head : List (SAccess Ty) :=
    match holderOf c p, p.root with
    | some r, _ => [⟨.read, [bindingLoc r], false, none, none⟩]
    | none, .state x => [⟨.read, [bindingLoc x], false, none, none⟩]
    | none, _ => []
  let (d, written) := writtenSteps c p
  head ++ (List.range written.length).flatMap fun n =>
    let base := p.take (d + n)
    let pre := resolve st base
    let one := !pre.any Loc.elems
    let last := n + 1 == written.length
    let reads := fun (t : Ty) =>
      if one && (c.tc.subscript t).reads then [wordRead pre base Layout.head, wordRead pre base Layout.cap] else []
    match written[n]? with
    | some (.index t i) => offsets i ++ reads t
    | some (.key i) => keys i
    | some (.segment _ i) => offsets i ++ (if last then [wordRead pre base Layout.bounds] else [])
    | some (.segAll _) => if last then [wordRead pre base Layout.cap] else []
    | some (.range t lo hi) => offsets lo ++ offsets hi ++ reads t
    | some (.page t k) => offsets k ++ [wordRead pre base Layout.len] ++ reads t
    | some (.part _ _) =>
      [wordRead pre base Layout.len, wordRead pre base Layout.head, wordRead pre base Layout.cap]
    | _ => []

/-- Resolve the operand against the prior captures, then read its
bytes. The static list uses the same operation at width one. -/
def directAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty)
    (prior : Sym → List (SAccess Ty)) (i : Sym) (p : RPlace Ty) : List (SAccess Ty) :=
  resolveWithKeys prior c st p ++ (List.range (kw.key i)).map fun n =>
    ⟨.read, resolve st p, false, none, some (.key ⟨none, i, some n⟩)⟩

def originAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) : Sym → List (SAccess Ty) :=
  foldKeyOrigins (directAccesses kw c st) c.body.directKeys (keyAccesses kw c.body st)

/-- Whether a written place is the length of the run of elements a reference
variable names, `r^.len`: the count the reference captured when it was formed,
which no place holds. -/
def isCapturedLength (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) : Bool :=
  match p.root, p.steps with
  | .binding r, [.deref, .measure w] =>
    w == Layout.len &&
      match b.decl? r with
      | some (t, .ref) => tc.run t
      | _ => false
  | _, _ => false

/-- Whether a list with the widths `kw` holds no read at `p` itself. -/
def lengthOmitted (kw : ReadWidths) (c : Ctx Ty) (p : RPlace Ty) : Bool :=
  !kw.length && isCapturedLength c.tc c.body p

/-- The read of a written place by value, after those that resolve it: none
where it is a captured length the list leaves out, for reading a measure reads
only the storage that holds it [OP-15], here the reference. -/
def valueRead (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : List (SAccess Ty) :=
  if lengthOmitted kw c p then [] else [⟨.read, resolve st p, false, some p, none⟩]

/-- At a computed offset, replay the earlier offsets used to locate
its place, then read the value. A key can contain offsets and an
offset can itself contain a key. -/
def resolveInputs (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) : RPlace Ty → List (SAccess Ty) :=
  let expand := fun offsets =>
    let keys := foldKeyOrigins (fun prior i p =>
      resolveWithKeys prior c st p offsets ++ (List.range (kw.key i)).map fun n =>
        ⟨.read, resolve st p, false, none, some (.key ⟨none, i, some n⟩)⟩)
      c.body.directKeys (keyAccesses kw c.body st)
    fun p => resolveWithKeys keys c st p offsets
  let offsets := foldKeyOrigins (fun prior _ p =>
    expand prior p ++ valueRead kw c st p) c.body.inlineOffsets (symRead c.body)
  expand offsets

/-- The places whose reads a resolution of `p` can include, one step at a
time. The step that selects a map's entries reads nothing itself. -/
def offsetSources (keys offsets : Sym → List (RPlace Ty)) (p : RPlace Ty) :=
  p.steps.flatMap fun
    | .key i => keys i
    | .keys _ => []
    | e => e.syms.flatMap offsets

def offsetInputs (b : Body Ty) (prior : Sym → List (RPlace Ty)) (p : RPlace Ty) :=
  let keys := foldKeyOrigins (fun earlier _ q => offsetSources earlier prior q) b.directKeys (fun _ => [])
  offsetSources keys prior p

def computedInputs (b : Body Ty) (defs : List (Sym × RPlace Ty)) (q : RPlace Ty) :=
  offsetInputs b (foldKeyOrigins (fun prior _ p => offsetInputs b prior p ++ [p]) defs (fun _ => [])) q

/-- A later argument reads each of its computed offsets when it is evaluated:
after the take, if the target is taken, and after the consumptions of the
arguments before it. Its place has to hold a value then [OWN-17, REF-2]. -/
def laterOffsetRejections (c : Ctx Ty) : AState Ty → List (Arg Ty) → List OwnRejection
  | _, [] => []
  | st, x :: rest =>
    (match x with
      | .ref q | .own (.use q _) => (computedInputs c.body c.body.inlineOffsets q).filterMap (accessRejection c st)
      | .own (.lit _) => []) ++
    laterOffsetRejections c (match x with | .own l => (useLeaf c st l).1 | .ref _ => st) rest

/-- No read of a later argument's resolution, a computed offset's included, is
of the taken target. This list is for the overlap comparison only. -/
def offsetChecks (c : Ctx Ty) (st : AState Ty) (target : RPlace Ty) (args : List (Arg Ty)) :=
  let apart := fun q => (resolveInputs oneRead c st q).all fun a =>
    (resolve st target).all fun l => a.locs.all fun r => !overlapsLoc c.tc c.proves l r
  args.all fun
    | .ref q | .own (.use q _) => apart q
    | .own (.lit _) => true

/-- A later argument can read a key before reaching its own place.
One symbolic range covers every byte read from that range. -/
def laterKeyReads (c : Ctx Ty) (st : AState Ty) (q : RPlace Ty) : List (SAccess Ty) :=
  (writtenSteps c q).2.flatMap fun
    | .key i => originAccesses oneRead c st i
    | _ => []

def laterKeysApart (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) (args : List (Arg Ty)) : Bool :=
  let free := fun q => (laterKeyReads c st q).all fun a =>
    (resolve st p).all fun l => a.locs.all fun r => !overlapsLoc c.tc c.proves l r
  offsetChecks c st p args && args.all fun
    | .ref q | .own (.use q _) => free q
    | .own (.lit _) => true

/-- What an in-place update's later arguments are judged by, in the state
before the update. Its first argument takes the target before they are
evaluated [OP-12], so a reference whose path or a prefix of it was taken is
invalid there [REF-2]: they are judged as a call's arguments after a
consumption of the target. The callee's result then goes to the target, so no
place holds no value after the update, and its effect on the state after it is
a write (`evStep`). A target whose type has copy is only read. Either way each
computed offset is judged where its argument is evaluated
(`laterOffsetRejections`). A key can also read a place the take emptied
without using a saved reference [OWN-17]. Compare the locations read to form
and use each key against the take [OWN-7]. -/
def laterArgumentRejections (c : Ctx Ty) (st : AState Ty) : Ev Ty → List OwnRejection
  | .update p _ args _ =>
    let first := if targetConsumed c p then
      (resolve st p).foldl (fun s l =>
        s.invalidate c (.consume l) "the update took its path or a prefix of it before this argument") st
      else st
    let errors := (if targetConsumed c p then (callStep c first args [] []).2 else []) ++
      laterOffsetRejections c first args
    if targetConsumed c p && errors.isEmpty && !laterKeysApart c st p args then
      [c.reject "OWN-17" "a later argument reads the taken target"]
    else errors
  | _ => []

theorem laterArgumentChecks {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    {f : Nat} {args : List (Arg Ty)} {ws}
    (take : targetConsumed c p = true)
    (ok : laterArgumentRejections c st (.update p f args ws) = []) :
    (callStep c ((resolve st p).foldl (fun s l =>
      s.invalidate c (.consume l) "the update took its path or a prefix of it before this argument") st)
      args [] []).2 = [] ∧ laterKeysApart c st p args = true := by
  simp only [laterArgumentRejections, take, ↓reduceIte, Bool.true_and] at ok
  split at ok
  · contradiction
  · rename_i h
    rw [ok] at h
    exact ⟨(List.append_eq_nil_iff.mp ok).1, by simpa using h⟩

/-- An accepted update's computed offsets are each judged in the state its
argument is evaluated in, whether or not the target is taken. -/
theorem laterOffsetsJudged {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    {f : Nat} {args : List (Arg Ty)} {ws}
    (ok : laterArgumentRejections c st (.update p f args ws) = []) :
    laterOffsetRejections c (if targetConsumed c p then
      (resolve st p).foldl (fun s l =>
        s.invalidate c (.consume l) "the update took its path or a prefix of it before this argument") st
      else st) args = [] := by
  cases take : targetConsumed c p with
  | true =>
    simp only [laterArgumentRejections, take, ↓reduceIte, Bool.true_and] at ok ⊢
    split at ok
    · contradiction
    · exact (List.append_eq_nil_iff.mp ok).2
  | false =>
    simpa only [laterArgumentRejections, take, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
      List.nil_append] using ok

/-- The rejections of the later arguments of a body's in-place updates, each
at the state its event is reached in, over the settled pass. -/
def updateArgumentRejections (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (po : PassOut Ty) : List OwnRejection :=
  (List.range b.nodes.length).flatMap fun j =>
    match (po.ins[j]?).bind id, b.nodes[j]? with
    | some st, some node =>
      let c : Ctx Ty := { tc, pr, body := b, node := j, counted := countedAt b j }
      (node.evs.foldl (fun (acc : List OwnRejection × AState Ty) e =>
        (acc.1 ++ laterArgumentRejections c acc.2 e, (evStep c acc.2 e).1)) ([], st)).1
    | _, _ => []

/-- The rejections of a program's bodies, each function's derivation given
by `pr`. -/
def checkOwnership (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) :
    List OwnRejection :=
  (List.range prog.length).flatMap fun f =>
    match prog[f]? with
    | some b =>
      let an := analyzeBody tc (pr f) b
      an.rejections ++ measureRejections tc (pr f) prog b an.pass ++ updateArgumentRejections tc (pr f) b an.pass ++
        clauseRejections tc (pr f) b an.pass
    | none => []

-- spec OWN-8 84435b1d7435c227
/-- A program is accepted by this chapter exactly when no judgment rejects
it: every judgment that asks the state a question it cannot prove rejects,
which is no defect for a sound but unprovable program, and each rejection
names its rule. The judgments read each loop head's settled summary, so a
body whose summaries did not settle within `summaryFuel` is not accepted;
`HeaderSummaryConverges` states that every body's do. -/
def accepted (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  (checkOwnership tc pr prog).isEmpty &&
    (List.range prog.length).all fun f =>
      match prog[f]? with
      | some b => (analyzeBody tc (pr f) b).converged
      | none => true

/-- Whether the static judgment holds reference variable `r` valid on entry
to node `j` of a body. -/
def staticValid (an : Analysis Ty) (j : Nat) (r : String) : Bool :=
  match (an.pass.ins[j]?).bind id with
  | some st =>
    match st.holders.find? (·.name == r) with
    | some h => h.invalid.isNone
    | none => false
  | none => false

end Kernel
