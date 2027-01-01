module

public import Whitefoot.Interface.Relations
public import Whitefoot.PointReading
public import Whitefoot.Release

/-!
# Code that realizes a checked program

The statements of this part speak of any code of the machine that realizes
an accepted program: each step at a point of a function's node makes exactly
the accesses the node's events make, at the machine's places its static
locations select, in order, and ends with the control the node's events give:
the releases `edgeReleases` derives on each edge that leaves scopes, with the
walk of each released place's type, a call that starts its callee's entry,
and a creation that carries its content type's walk. The code the construct
table produces (part L2) is such code; this file defines the relation, not a
translation into code.
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-- What an access reads of the key a map's subscript names [OP-4]: the
binding of the reference variable `var`, from which the key step's symbol
`sym` is captured, or byte `byte` of the bytes it names. -/
structure KeyRead where
  var : String
  sym : Sym
  byte : Option Nat
  deriving DecidableEq

/-- What the locations of a static access alone do not say: a read of a map's key, or the one access of the word of
the one-word cell that the handle at `handle` names, a claim where `claim`
says so [SHARE-3], or the operand and step that require a handle read. -/
inductive Subject (Ty : Type) where
  | crossing (operand : RPlace Ty) (index : Nat)
  | preparation (name : String)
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

/-- The reads a step makes under a valuation: as many of a key as it is long,
an entry's identity being the encoding of its key (`Sparse.index`), and none
of a captured length, which the read of the reference already gives [OP-15]. -/
def keyWidths (val : Valuation) : ReadWidths := ⟨fun i => (Sparse.bytes (val i)).length, false⟩

/-- The reads of the key a map's subscript names [OP-4]: the binding its
symbol is captured from, then the bytes the reference there names, in order,
`kw.key i` of them. -/
def keyAccesses (kw : ReadWidths) (b : Body Ty) (st : AState Ty) (i : Sym) : List (SAccess Ty) :=
  match b.keyVar? i with
  | some k =>
    ⟨.read, [bindingLoc k], false, none, some (.key ⟨k, i, none⟩)⟩ ::
      (List.range (kw.key i)).map fun n => ⟨.read, resolve st (keyPlace k), false, none, some (.key ⟨k, i, some n⟩)⟩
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

/-- Whether a list with the widths `kw` holds no read at `p` itself. -/
def lengthOmitted (kw : ReadWidths) (c : Ctx Ty) (p : RPlace Ty) : Bool :=
  !kw.length && isCapturedLength c.tc c.body p

/-- The read of a written place by value, after those that resolve it: none
where it is a captured length the list leaves out, for reading a measure reads
only the storage that holds it [OP-15], here the reference. -/
def valueRead (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : List (SAccess Ty) :=
  if lengthOmitted kw c p then [] else [⟨.read, resolve st p, false, some p, none⟩]

omit [DecidableEq Ty] in
theorem valueRead_cases (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    valueRead kw c st p = [] ∨ valueRead kw c st p = [⟨.read, resolve st p, false, some p, none⟩] := by
  unfold valueRead
  split
  · exact .inl rfl
  · exact .inr rfl

omit [DecidableEq Ty] in
theorem valueRead_mem {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}
    (h : sa ∈ valueRead kw c st p) : sa = ⟨.read, resolve st p, false, some p, none⟩ := by
  rcases valueRead_cases kw c st p with e | e
  · rw [e] at h
    cases h
  · rw [e] at h
    exact List.mem_singleton.mp h

omit [DecidableEq Ty] in
theorem valueRead_read {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}
    (h : sa ∈ valueRead kw c st p) : sa.kind = .read := by
  rw [valueRead_mem h]

omit [DecidableEq Ty] in
/-- The static list holds the read of every place read by value. -/
theorem valueRead_static (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    valueRead oneRead c st p = [⟨.read, resolve st p, false, some p, none⟩] := by
  simp [valueRead, lengthOmitted, oneRead]

/-- The reads resolving a written place makes, in order: the reference
variable it reads through, or the atomic statement's binding whose reference
names the state it is rooted at [SHARE-2], then, step by step, the operand of
each captured symbol, and the descriptor words a subscript, range,
page or part step reads from the storage before it. A key step reads the
binding of its reference and the bytes it names, as many as `kw` gives
(`keyAccesses`); a segment step reads its index. Each written content
step reads its handle at the prefix before that step. A reference already
captured inside the object has no such step in its written suffix.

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
def resolveWith (offset : Sym → List (SAccess Ty)) (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : List (SAccess Ty) :=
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
    | some .content => [⟨.read, pre, false, some base, some (.crossing p (d + n))⟩]
    | some (.index t i) => offset i ++ reads t
    | some (.key i) => keyAccesses kw c.body st i
    | some (.segment _ i) => offset i ++ (if last then [wordRead pre base Layout.bounds] else [])
    | some (.segAll _) => if last then [wordRead pre base Layout.cap] else []
    | some (.range t lo hi) => offset lo ++ offset hi ++ reads t
    | some (.page t k) => offset k ++ [wordRead pre base Layout.len] ++ reads t
    | some (.part _ _) =>
      [wordRead pre base Layout.len, wordRead pre base Layout.head, wordRead pre base Layout.cap]
    | _ => []

/-- Fold over an operand, using that same walk at every depth. Keep both
widths available so that the static and realized lists share one induction. -/
def nestedReads (c : Ctx Ty) (st : AState Ty) : Sym → ReadWidths → List (SAccess Ty) :=
  c.body.foldOffset (fun _ _ => []) fun p _ child kw =>
    resolveWith (fun i => symRead c.body i ++ child i kw) kw c st p ++ valueRead kw c st p

def offsetReads (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (i : Sym) : List (SAccess Ty) :=
  symRead c.body i ++ nestedReads c st i kw

def resolveAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : List (SAccess Ty) :=
  resolveWith (offsetReads kw c st) kw c st p

/-- Resolution without the reads contributed by composite operands. -/
def directAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : List (SAccess Ty) :=
  resolveWith (symRead c.body) kw c st p

omit [DecidableEq Ty] in
theorem nestedReads_induct {c : Ctx Ty} {st : AState Ty}
    (P : (ReadWidths → List (SAccess Ty)) → Prop)
    (empty : P (fun _ => []))
    (step : ∀ (p : RPlace Ty) (child : Sym → ReadWidths → List (SAccess Ty)), (∀ i, P (child i)) →
      P (fun kw => resolveWith (fun i => symRead c.body i ++ child i kw) kw c st p ++ valueRead kw c st p))
    (i : Sym) : P (nestedReads c st i) := by
  unfold nestedReads
  cases i with
  | header => rw [Body.foldOffset]; exact empty
  | «at» n =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Body.foldOffset]
      split
      · exact empty
      · apply step
        intro j
        cases j with
        | header => exact empty
        | «at» m =>
          dsimp only
          split
          · exact ih m (by assumption)
          · exact empty

/-- An integer operand and the descriptors needed to select it can only
read ordinary storage. -/
def SAccess.ordinaryRead (sa : SAccess Ty) : Bool :=
  sa.kind == .read && !sa.updateTarget && !sa.isWord

omit [DecidableEq Ty] in
private theorem resolveWith_reads {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    {offset : Sym → List (SAccess Ty)} (sym : ∀ i, (offset i).all SAccess.ordinaryRead = true) :
    (resolveWith offset kw c st p).all SAccess.ordinaryRead = true := by
  have key (i : Sym) : (keyAccesses kw c.body st i).all SAccess.ordinaryRead = true := by
    unfold keyAccesses
    split
    · refine List.all_eq_true.mpr fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        rfl
    · rfl
  unfold resolveWith
  generalize writtenSteps c p = w
  obtain ⟨d, written⟩ := w
  dsimp only
  rw [List.all_append, Bool.and_eq_true]
  constructor
  · split <;> rfl
  · refine List.all_eq_true.mpr fun sa mem => ?_
    obtain ⟨n, _, h⟩ := List.mem_flatMap.mp mem
    have reads {xs : List (SAccess Ty)} (mem : sa ∈ xs)
        (all : xs.all SAccess.ordinaryRead = true) : sa.ordinaryRead = true :=
      List.all_eq_true.mp all sa mem
    refine reads h ?_
    clear h
    split
    all_goals first
      | exact key _
      | rfl
      | (split <;> rfl)
      | (simp only [List.all_append, sym, Bool.true_and] <;> first | rfl | split <;> rfl)

omit [DecidableEq Ty] in
theorem offsetReads_ordinary (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (i : Sym) :
    (offsetReads kw c st i).all SAccess.ordinaryRead = true := by
  have sym (j : Sym) : (symRead c.body j).all SAccess.ordinaryRead = true := by
    unfold symRead
    split <;> rfl
  unfold offsetReads
  rw [List.all_append, sym, Bool.true_and]
  refine nestedReads_induct (c := c) (st := st)
    (fun f => (f kw).all SAccess.ordinaryRead = true) rfl ?_ i
  intro p child ih
  rw [List.all_append, Bool.and_eq_true]
  constructor
  · apply resolveWith_reads
    intro j
    rw [List.all_append, sym, ih, Bool.true_and]
  · unfold valueRead
    split <;> rfl

omit [DecidableEq Ty] in
theorem resolveAccesses_ordinary {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    {sa : SAccess Ty} (h : sa ∈ resolveAccesses kw c st p) :
    sa.kind = .read ∧ sa.updateTarget = false ∧ sa.isWord = false := by
  have ok := List.all_eq_true.mp (resolveWith_reads (kw := kw) (c := c) (st := st) (p := p)
    (offsetReads_ordinary kw c st)) sa h
  simpa [SAccess.ordinaryRead, and_assoc] using ok

omit [DecidableEq Ty] in
theorem resolveAccesses_read {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    {sa : SAccess Ty} (h : sa ∈ resolveAccesses kw c st p) : sa.kind = .read :=
  (resolveAccesses_ordinary h).1

omit [DecidableEq Ty] in
/-- A captured length is resolved by one read, of the reference. -/
theorem captured_resolve {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    (h : isCapturedLength c.tc c.body p = true) :
    p.steps.getLast? = some (.measure Layout.len) ∧
      ∃ r, resolveAccesses kw c st p = [⟨.read, [bindingLoc r], false, none, none⟩] := by
  unfold isCapturedLength at h
  split at h
  · rename_i r w root steps
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    have ref : c.body.isRef r = true := by
      split at h
      · rename_i t decl
        simp [Body.isRef, decl]
      · cases h
    have holder : holderOf c p = some r := by simp [holderOf, root, steps, ref]
    have parts : writtenSteps c p = (1, [.measure Layout.len]) := by simp only [writtenSteps, holder, steps]
    refine ⟨by simp [steps], r, ?_⟩
    unfold resolveAccesses resolveWith
    rw [parts, holder]
    rfl
  · cases h

/-- The accesses of an operand: its resolution, then a read of a bare place
(`valueRead`) or a consumption. -/
def leafAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) : Leaf Ty → List (SAccess Ty)
  | .lit _ => []
  | .use p .bare => resolveAccesses kw c st p ++ valueRead kw c st p
  | .use p .move => resolveAccesses kw c st p ++ [⟨.consume, resolve st p, false, some p, none⟩]

/-- The temporary a node's step puts a value in that its control releases. -/
def tempName (kind : String) (i : Nat) : String := s!"${kind}{i}"

/-- The temporary that holds field `i` which a consuming arm or destructuring,
the event at index `k` of its node, covers with `..`: one per event and field,
so two such events of one node fill two temporaries. -/
def coverName (k i : Nat) : String := tempName s!"cov{k}_" i

/-- The proper parts a consumption of an own-rooted place leaves, with their
types, and the owner's remaining node last: the owner ceases to exist and
each of its other owned parts takes its derived release [WIN-3], before the
value that holds it [STOR-3]. -/
def siblingReleases (c : Ctx Ty) (p : RPlace Ty) : List (Loc Ty × Ty) :=
  match ownRoot c p, p.root with
  | some x, .binding _ =>
    if p.steps.isEmpty then [] else
    match c.body.decl? x with
    | some (t, _) =>
      let rec go : Ty → List (StepR Ty) → List (StepR Ty) → List (Loc Ty × Ty)
        | _, _, [] => []
        -- The handle owns no part of its frozen value [OWN-15].
        | _, _, .content :: _ => []
        | u, pre, s :: rest =>
          let sib : List (Loc Ty × Ty) :=
            match s with
            | .field i =>
              (List.range (c.tc.fields u).length).filterMap fun k =>
                if k == i then none else ((c.tc.fields u)[k]?).map fun w => (.path ⟨.binding x, pre ++ [.field k]⟩, w)
            | .payload v i =>
              let fs := ((c.tc.variants u)[v]?).getD []
              (List.range fs.length).filterMap fun k =>
                if k == i then none else (fs[k]?).map fun w => (.path ⟨.binding x, pre ++ [.payload v k]⟩, w)
            | _ => []
          -- Descend where this field occurs in the enclosing walk [STOR-3].
          let i := match s with
            | .field i | .payload _ i => i
            | _ => 0
          match stepTy c.tc u s with
          | some w => sib.take i ++ go w (pre ++ [s]) rest ++ sib.drop i
          | none => sib
      go t [] p.steps ++ [(bindingLoc x, t)]
    | none => []
  | _, _ => []

/-- The parts the owner of a consumed operand leaves [WIN-3]. -/
def leafSiblings (c : Ctx Ty) : Leaf Ty → List (Loc Ty × Ty)
  | .use p .move => siblingReleases c p
  | _ => []

/-- The fields from which a consuming arm or destructuring selects its
covered temporaries [OWN-13]. Only an arm has a variant number. -/
def coveredTypes (c : Ctx Ty) (l : Leaf Ty) (variant : Option Nat) : List Ty :=
  match variant with
  | some v => ((leafTy c l).bind fun t => (c.tc.variants t)[v]?).getD []
  | none => ((leafTy c l).map c.tc.fields).getD []

-- spec WIN-4 56f19b02bc1b8760
/-- The releases a node's step owes besides an edge's: the parts a
consumption out of a field leaves, wherever the consumed operand is written,
an initializer, an assignment's right-hand side, an argument, a returned or
shared value, or a selection's or destructuring's operand [WIN-3]; the
displaced old value of an assignment [WIN-4]; and the fields a consuming
arm's or destructuring's `..` covers [OWN-13]; each with its type. The event
is the node's at index `k`, which names its temporaries, so no two events of
a node fill one. -/
def evTempReleases (c : Ctx Ty) (st : AState Ty) (k : Nat) : Ev Ty → List (Loc Ty × Ty)
  | .init _ s => s.leaves.flatMap (leafSiblings c)
  | .assign p s =>
    let st' := (useLeaves c st s.leaves).1
    let parts := s.leaves.flatMap (leafSiblings c)
    match targetJudgment c st' p, c.body.placeTy c.tc p with
    | .displaces, some t => parts ++ [(bindingLoc (tempName "old" k), t)]
    | _, _ => parts
  | .select l v _ cov =>
    let covered : List (Loc Ty × Ty) :=
      if l.consumes then
        let fs := coveredTypes c l (some v)
        cov.filterMap fun i => (fs[i]?).map fun t => (bindingLoc (coverName k i), t)
      else []
    leafSiblings c l ++ covered
  | .destructure l _ cov =>
    let covered : List (Loc Ty × Ty) :=
      if l.consumes then
        let fs := coveredTypes c l none
        cov.filterMap fun i => (fs[i]?).map fun t => (bindingLoc (coverName k i), t)
      else []
    leafSiblings c l ++ covered
  | .call _ args _ _ _ => args.flatMap fun
    | .own l => leafSiblings c l
    | .ref _ => []
  | .ret ss _ => (ss.flatMap Src.leaves).flatMap (leafSiblings c)
  | .share _ s _ => s.leaves.flatMap (leafSiblings c)
  | .update _ _ args _ => args.flatMap fun
    | .own l => leafSiblings c l
    | .ref _ => []
  | .start _ args _ => args.flatMap (leafSiblings c)
  | _ => []

omit [DecidableEq Ty] in
/-- A target its first argument reads (`targetConsumed`) has a type with copy. -/
theorem copied_target {c : Ctx Ty} {p : RPlace Ty} (h : targetConsumed c p = false) :
    ∃ t, c.body.placeTy c.tc p = some t ∧ c.tc.copy t = true := by
  unfold targetConsumed at h
  cases hp : c.body.placeTy c.tc p with
  | none => simp [hp] at h
  | some t => exact ⟨t, rfl, by simpa [hp] using h⟩

-- spec OP-4 1ef4cff8277c0fbb
-- spec WIN-4 56f19b02bc1b8760
/-- The accesses of one event, in the order its step makes them. An
assignment over a live owned place reads the old value into a temporary and
writes the new one over it, so the place never holds no value and a reference
to it stays valid [REF-2]; the node's control releases the temporary, not the
place. The read and the temporary are how the machine makes the one write of
the target that GRAM-13 lists [WIN-4], as an exchange's two reads are for its
two writes. An
atomic update's first argument consumes or reads its target, as its spelling
does, then the other arguments are evaluated; the callee's return writes its
result to the target [OP-12]. A self-tail call evaluates its arguments as
any other call does, and its control binds them in the activation that
replaces this one [FN-10]. A further handle reads
the handle it shares, and its control writes the binding [EXEC-2]. An end take
reads the window's length, head and capacity, consumes the last slot and writes
the length, and only then writes the result binding, as an assignment
evaluates its right side before its target [OP-10, SET-1]; the binding can lie
over the window. An atomic
statement reads its handle once and writes its binding the reference to the
object's state before it begins; its guard's reads, and its completion, are
steps of the statement and not of the node's row [SHARE-2, SHARE-3]. A read or
a claim of a one-word cell reads the cell's handle and then makes the one access of
its word [SHARE-3]. Forming
a map's entries reads the key set that selects them [OP-4]. A place read by
value is read as `valueRead` says. The event
is the node's at index `k`, which names its temporaries (`evTempReleases`). -/
def evAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (k : Nat) : Ev Ty → List (SAccess Ty)
  | .init x s => s.leaves.flatMap (leafAccesses kw c st) ++ [⟨.write, [bindingLoc x], false, none, none⟩]
  | .assign p s =>
    let st' := (useLeaves c st s.leaves).1
    let old : List (SAccess Ty) :=
      match targetJudgment c st' p with
      | .displaces =>
        [⟨.read, resolve st' p, false, some p, none⟩, ⟨.write, [bindingLoc (tempName "old" k)], false, none, none⟩]
      | _ => []
    s.leaves.flatMap (leafAccesses kw c st) ++ resolveAccesses kw c st' p ++ old ++ [⟨.write, resolve st' p, false, some p, none⟩]
  | .update p _ args _ =>
    let take := targetConsumed c p
    resolveAccesses kw c st p ++ [⟨if take then .consume else .read, resolve st p, take, some p, none⟩] ++
      args.flatMap fun
        | .own l => leafAccesses kw c st l
        | .ref q => resolveAccesses kw c st q
  | .swap p q =>
    resolveAccesses kw c st p ++ resolveAccesses kw c st q ++
      [⟨.read, resolve st p, false, some p, none⟩, ⟨.read, resolve st q, false, some q, none⟩,
       ⟨.write, resolve st p, false, some p, none⟩, ⟨.write, resolve st q, false, some q, none⟩]
  | .read p => resolveAccesses kw c st p ++ valueRead kw c st p
  | .prepareRef x => [⟨.read, [bindingLoc x], false, none, some (.preparation x)⟩]
  | .formRef r p => resolveAccesses kw c st p ++ [⟨.write, [bindingLoc r], false, none, none⟩]
  | .formEntries r m keys _ =>
    resolveAccesses kw c st m ++ resolveAccesses kw c st keys ++
      [⟨.read, resolve st keys, false, some keys, none⟩, ⟨.write, [bindingLoc r], false, none, none⟩]
  | .formRange r b lo hi =>
    match c.body.placeTy c.tc b with
    | some t => resolveAccesses kw c st (b.extend [.range t lo hi]) ++ [⟨.write, [bindingLoc r], false, none, none⟩]
    | none => []
  | .test p _ => resolveAccesses kw c st p ++ [⟨.read, resolve st p, false, some p, none⟩]
  | .branch p => resolveAccesses kw c st p ++ [⟨.read, resolve st p, false, some p, none⟩]
  | .selectRef p _ bs => resolveAccesses kw c st p ++ bs.map fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩
  | .select l _ bs cov =>
    leafAccesses kw c st l ++ bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ else [])
  | .destructure l bs cov =>
    leafAccesses kw c st l ++ bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ else [])
  | .call _ args _ _ _ =>
    args.flatMap fun
      | .own l => leafAccesses kw c st l
      | .ref p => resolveAccesses kw c st p
  | .ret ss _ => (ss.flatMap Src.leaves).flatMap (leafAccesses kw c st)
  | .storeRef _ _ => []
  | .pop b x =>
    let ls := resolve st b
    let t := c.body.placeTy c.tc b
    resolveAccesses kw c st b ++
      [wordRead ls b Layout.len, wordRead ls b Layout.head, wordRead ls b Layout.cap,
       ⟨.consume, (match t with
         | some t => ls.map (·.extend [.part t .last])
         | none => []), false, t.map fun t => b.extend [.part t .last], none⟩,
       ⟨.write, ls.map (·.extend [.measure Layout.len]), false, some (b.extend [.measure Layout.len]), none⟩,
       ⟨.write, [bindingLoc x], false, none, none⟩]
  | .share _ s _ => s.leaves.flatMap (leafAccesses kw c st)
  | .scopeExit _ => []
  | .start _ args _ => args.flatMap (leafAccesses kw c st)
  | .join => []
  | .joinOne _ | .input .. => []
  | .handle _ h => resolveAccesses kw c st h ++ [⟨.read, resolve st h, false, some h, none⟩]
  | .atomicBegin x h g =>
    ((g.named x h).flatMap fun y => resolveAccesses kw c st y.2 ++ [⟨.read, resolve st y.2, false, some y.2, none⟩]) ++
      (g.named x h).map fun y => ⟨.write, [bindingLoc y.1], false, none, none⟩
  | .close x _ => [⟨.write, [bindingLoc x], false, none, none⟩]
  | .atomicEnd _ => []
  | .decide h claim =>
    resolveAccesses kw c st h ++ [⟨.read, resolve st h, false, some h, none⟩,
      ⟨if claim then .write else .read, [], false, none, some (.word h claim)⟩]

/-- The accesses of a node's events from the one at index `k` on, each judged
in the state its predecessors leave. -/
def nodeAccessesFrom (kw : ReadWidths) (c : Ctx Ty) (k : Nat) (st : AState Ty) : List (Ev Ty) → List (SAccess Ty)
  | [] => []
  | e :: es => evAccesses kw c st k e ++ nodeAccessesFrom kw c (k + 1) (evStep c st e).1 es

/-- The accesses of a node's events, each judged in the state its
predecessors leave. -/
def nodeAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : List (SAccess Ty) :=
  nodeAccessesFrom kw c 0 st evs

/-- The releases a node's step owes from its event at index `k` on, in
order: each event's own, then, when its last event leaves scopes, the edge's
(`edgeReleases`), each with its type; and the bindings that leave scope
there. -/
def nodeReleasesFrom (c : Ctx Ty) (k : Nat) : AState Ty → List (Ev Ty) → List (Loc Ty × Ty) × List String
  | _, [] => ([], [])
  | st, [.scopeExit scopes] =>
    ((edgeReleases c.body st scopes).map fun (x, t) => (bindingLoc x, t), scopes.flatten)
  | st, e :: es =>
    let (rs, ends) := nodeReleasesFrom c (k + 1) (evStep c st e).1 es
    (evTempReleases c st k e ++ rs, ends)

/-- The releases a node's step owes, in order (`nodeReleasesFrom`), and the
bindings that leave scope there. -/
def nodeReleases (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : List (Loc Ty × Ty) × List String :=
  nodeReleasesFrom c 0 st evs

/-- Whether an event ends its node's step with a control of its own: a scope
exit, which also completes a self-tail call before it, a return, any other
call, an atomic update, an object's creation, a branch or variant test choosing
the successor, a starting call, a join, an input, a further handle, a close, or an atomic
statement's begin or end. -/
def Ev.endsStep : Ev Ty → Bool
  | .scopeExit _ | .ret .. | .update .. | .share .. | .branch _ | .test .. => true
  | .start .. | .join | .joinOne _ | .input .. => true
  | .handle .. | .close .. | .atomicBegin .. | .atomicEnd _ => true
  | .call _ _ _ _ tail => !tail
  | _ => false

/-- Whether a step whose node's last event is this one goes on at a
successor of the node, by a `goto` or a scope exit: an event that does not
end its step (`Ev.endsStep`), a branch or variant test choosing the
successor, or a scope exit. Every other event ends its step with a control
of its own, which `controlMatches` names. -/
def Ev.goesOn (e : Ev Ty) : Bool :=
  match e with
  | .branch _ | .test .. | .scopeExit _ => true
  | _ => !e.endsStep

/-- Whether an event is its node's only event: a join, or an
atomic statement's begin or end. A strand that joins waits at the join's node
after its row's step, and a strand that begins an atomic statement waits at
the begin's node until the statement takes effect [SHARE-3], so its frame is
judged against the node's entry state while it waits; the end leaves its
binding's scope to the scope exit that follows it (`atomicsFormed`). -/
def Ev.standsAlone : Ev Ty → Bool
  | .join | .joinOne _ | .atomicBegin .. | .atomicEnd _ => true
  | _ => false

omit [DecidableEq Ty] in
/-- Whether an event reads or claims a cell's word. -/
def Ev.decides : Ev Ty → Bool
  | .decide .. => true
  | _ => false

omit [DecidableEq Ty] in
/-- Whether an event is a self-tail call, whose arguments the activation that
replaces this one takes [FN-10]. -/
def Ev.isTailCall : Ev Ty → Bool
  | .call _ _ _ _ true => true
  | _ => false

omit [DecidableEq Ty] in
/-- Whether an event is a scope exit. -/
def Ev.isScopeExit : Ev Ty → Bool
  | .scopeExit _ => true
  | _ => false

omit [DecidableEq Ty] in
/-- Whether only scope exits come after the first self-tail call of a node's
events: a guaranteed self-tail call is the sole expression of a return, and
after its arguments are captured only the releases of the scopes it leaves run
before the activation that replaces this one starts [FN-10]. A scope exit ends
its step (`Ev.endsStep`), so at most one comes, and `Body.edgesFormed` asks for
it: one exit leaves every scope, since a node owes an edge's releases at its
last event only (`nodeReleasesFrom`). -/
def tailCallEnds (evs : List (Ev Ty)) : Bool :=
  match evs.findIdx? Ev.isTailCall with
  | none => true
  | some i => (evs.drop (i + 1)).all Ev.isScopeExit

/-- Whether an event starts or joins a strand [WAIT-3], shares or closes an
object's handle [EXEC-2], begins or ends an atomic statement [SHARE-2], or
reads or claims a one-word cell [SHARE-3]. -/
def Ev.concurrent : Ev Ty → Bool
  | .start .. | .join | .joinOne _ => true
  | .handle .. | .close .. | .atomicBegin .. | .atomicEnd _ | .decide .. => true
  | _ => false

/-- The callee and the substituted written paths of an event that calls a
function and resumes after it: a call that is not a self-tail transfer, or an
atomic update. -/
def Ev.callee : Ev Ty → Option (Nat × List (RPlace Ty))
  | .call f _ ws _ false => some (f, ws)
  | .update _ f _ ws => some (f, ws)
  | _ => none

/-- The owned operands of a call's arguments. -/
def ownOperands (args : List (Arg Ty)) : List (Leaf Ty) :=
  args.filterMap fun a =>
    match a with
    | .own l => some l
    | .ref _ => none

/-- The operands an event uses as values. -/
def Ev.operands : Ev Ty → List (Leaf Ty)
  | .init _ s | .assign _ s | .share _ s _ => s.leaves
  | .ret ss _ => ss.flatMap Src.leaves
  | .select l .. | .destructure l .. => [l]
  | .call _ args .. | .update _ _ args _ => ownOperands args
  | .start _ args _ => args
  | _ => []

/-- Whether an operand names a reference variable with no referent step. A
reference variable is not storage [REF-1], so the construct table writes a
use of one as a rebinding (`formRef` through it), a reference argument, a
returned reference or a stored one [REF-3], and never as a value. -/
def namesRefAsValue (c : Ctx Ty) : Leaf Ty → Bool
  | .use p _ =>
    match p.root, p.steps with
    | .binding r, [] => c.body.isRef r
    | _, _ => false
  | .lit _ => false

/-- The binding a place names whole: a binding with no step. -/
def RPlace.wholeBinding (p : RPlace Ty) : Option String :=
  match p.root, p.steps with
  | .binding x, [] => some x
  | _, _ => none

/-- The binding whose handle an event's control consumes: a close's. No access
of the event's row consumes it [EXEC-2]. -/
def Ev.closes : Ev Ty → List String
  | .close _ y => [y]
  | _ => []

/-- The bindings an event writes whole with a value: an initialization's, a
creation's, a further handle's, a close's and an end take's binding, the binders of an
own-place selection or a destructuring, a call's destinations, a joined binding,
an input's binding, and a target of an assignment, an exchange or an atomic
update written with no step. A formation, a selection through a reference and an atomic statement's
begin write a reference variable's binding with a reference; no
other event writes a binding whole. -/
def Ev.valueWrites : Ev Ty → List String
  | .init x _ | .share x _ _ | .pop _ x | .handle x _ | .close x _ => [x]
  | .select _ _ bs _ | .destructure _ bs _ => bs.map (·.1)
  | .call _ _ _ ds _ => ds
  | .assign p _ | .update p _ _ _ => p.wholeBinding.toList
  | .swap p q => p.wholeBinding.toList ++ q.wholeBinding.toList
  | .joinOne x | .input x _ => [x]
  | _ => []

/-- Search for a whole write of `x` without building the suffix's list of writes. -/
def writesBinding (events : List (Ev Ty)) (x : String) : Bool :=
  events.any fun e => e.valueWrites.contains x

omit [DecidableEq Ty] in
theorem writesBinding_iff (events : List (Ev Ty)) (x : String) :
    writesBinding events x = true ↔ (events.flatMap Ev.valueWrites).contains x = true := by
  simp only [writesBinding, List.any_eq_true, List.contains_iff_mem, List.mem_flatMap]

/-- A field move leaves the rest of its owner in place for the releases at
the end of this step. No event may fill that binding again in this step,
including the event whose operand moved the field. The construct table can
hold a right side in a fresh binding across the releases and reinitialize
the old binding in the following node [WIN-3, OWN-17, SET-1]. -/
def releasesBeforeReuse (c : Ctx Ty) : List (Ev Ty) → Bool
  | [] => true
  | e :: es =>
    (e.operands.all fun
      | .use p .move => p.steps.isEmpty || !(ownRoot c p).any (writesBinding (e :: es))
      | _ => true) && releasesBeforeReuse c es

/-- A place that binds a reference may have a referent step only through
the reference variable at its root [TYPE-7, REF-1]. Resolution replaces that
step with the variable's targets, so every remaining step stays under its
root [OWN-7]. -/
def Ev.referentFormed (c : Ctx Ty) : Ev Ty → Bool
  | .formEntries _ m ks _ => !(writtenSteps c m).2.contains .deref && !(writtenSteps c ks).2.contains .deref
  | .formRef _ p | .formRange _ p .. | .selectRef p .. => !(writtenSteps c p).2.contains .deref
  | _ => true

/-- A projection from a reference variable must start at its referent
[TYPE-7, REF-1]. A range, a payload selection and an end take project
from their base even when the base has no written steps. Passing a
reference variable as a reference argument projects nothing. -/
def Ev.projectionsFormed (b : Body Ty) (e : Ev Ty) : Bool :=
  let projectsBase := match e with
    | .formRange .. | .selectRef .. | .pop .. => true
    | _ => false
  e.places.all fun p =>
    match p.root with
    | .binding x =>
      (!projectsBase && p.steps.isEmpty) || !b.isRef x || p.steps.head? == some .deref
    | _ => true

/-- An assignment that displaces an old value gives its temporary the type
from which `evTempReleases` derives its walk [WIN-4, STOR-3]. -/
def Ev.temporariesTyped (c : Ctx Ty) (st : AState Ty) : Ev Ty → Bool
  | .assign p s =>
    match targetJudgment c (useLeaves c st s.leaves).1 p with
    | .displaces => (c.body.placeTy c.tc p).isSome
    | _ => true
  | _ => true

/-- Displacement depends on which bindings the preceding events left live. -/
def temporariesTyped (c : Ctx Ty) : AState Ty → List (Ev Ty) → Bool
  | _, [] => true
  | st, e :: es => e.temporariesTyped c st && temporariesTyped c (evStep c st e).1 es

/-- Whether a node's events can be the accesses and the control of one step
of the machine: an event that ends a step with a control of its own
(`Ev.endsStep`) is the node's last, and a node whose last event ends with a
control other than a scope exit owes no release, since a step releases only
through a scope-exit control. So every release a node owes, a scope exit's
included, is its step's (`nodeReleases`), and the construct table evaluates an
operand whose consumption leaves parts of its owner [WIN-3], or an assignment
that displaces a value [WIN-4], in a node before a return, a call, an update,
a creation or a branch. A reference variable is not storage
[REF-1], so no operand is one (`namesRefAsValue`). A projection through
one starts with a referent step (`Ev.projectionsFormed`). A path binding
a reference may have a referent step only where resolution replaces it
(`Ev.referentFormed`) [TYPE-7, REF-1]. The body declares as own
both every binding live on entry [OWN-17] and every binding an event writes
whole with a value (`Ev.valueWrites`). This includes a name first bound
in a return node, where there is no successor to check it on entry. A
field move's owner is not written again in its node, so its releases read
the old value (`releasesBeforeReuse`) [WIN-3]. An assignment that displaces
an old value has a type for its release (`temporariesTyped`) [WIN-4]. In the
node of a self-tail call only a scope exit comes after it (`tailCallEnds`): it is
the sole expression of a return, and after it captures its arguments only the
releases of the scopes it leaves run before the activation that replaces this
one starts [FN-10]. A join is its node's only event
(`Ev.standsAlone`): the strand waits at the join's node after the node's
step until the joined strands complete [WAIT-3], and while it waits its frame
is judged against the state on entry to the node, so no event of the node
may leave a value there before the join. So is an atomic statement's begin,
at whose node the strand waits until the statement takes effect [SHARE-3],
and its end, which `atomicsFormed` places before its binding's scope exit. -/
def nodeFormed (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : Bool :=
  let lastReleases : Bool :=
    match evs.getLast? with
    | some (.scopeExit _) | none => true
    | some e => !e.endsStep || (nodeReleases c st evs).1.isEmpty
  evs.dropLast.all (fun e => !e.endsStep) && lastReleases && tailCallEnds evs &&
    releasesBeforeReuse c evs &&
    temporariesTyped c st evs && evs.all (Ev.projectionsFormed c.body) &&
    (evs.all fun e => !(e.operands.any (namesRefAsValue c))) &&
    (evs.all fun e => e.valueWrites.all c.body.isOwn) &&
    (!evs.any Ev.standsAlone || evs.length == 1) &&
    evs.all (Ev.referentFormed c) &&
    st.live.all c.body.isOwn

/-- Whether every reached node of every function of a program is formed
(`nodeFormed`), judged in the state the analysis gives on entry to it, and
prepares references only where it does nothing else (`preparationsAlone`). -/
def programNodesFormed (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).all fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node =>
          nodeFormed { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } st node.evs &&
            preparationsAlone node.evs
        | _, _ => true

/-- The places a call's or an update's arguments supply, each with whether
its argument consumes it: an owned argument's place, consumed when written
`move`; a reference argument's target; and an update's target, its first
argument, consumed unless its type has copy (`targetConsumed`). -/
def Ev.argPlaces (c : Ctx Ty) (e : Ev Ty) : List (Bool × RPlace Ty) :=
  let ofArgs := fun (args : List (Arg Ty)) => args.filterMap fun
    | .own (.use q sp) => some (sp == .move, q)
    | .ref q => some (false, q)
    | .own (.lit _) => none
  match e with
  | .call _ args _ _ _ => ofArgs args
  | .update p _ args _ => (targetConsumed c p, p) :: ofArgs args
  | _ => []

/-- Every possible pair of an exchange's two targets, in the state before it
[OP-11]: each location the first operand may name with each the second may
name [REF-1]. -/
def exchangePairs (st : AState Ty) (p q : RPlace Ty) : List (Loc Ty × Loc Ty) :=
  (resolve st p).flatMap fun l => (resolve st q).map fun m => (l, m)

/-- Whether OWN-7 shows every possible pair equal or disjoint, so that
neither target is possibly a proper ancestor of the other [OP-11]. -/
def exchangeTargetsApart (c : Ctx Ty) (st : AState Ty) (p q : RPlace Ty) : Bool :=
  (exchangePairs st p q).all fun x => exchangeVerdict c.tc c.proves x.1 x.2 != .overlap

/-- Whether an exchange's targets are equal or disjoint in every possible pair
[OP-11]. Chapter 7 judges both operands of an exchange in the state before it
(`evStep`). Every other event passes. -/
def exchangeKept (c : Ctx Ty) (st : AState Ty) : Ev Ty → Bool
  | .swap p q => exchangeTargetsApart c st p q
  | _ => true

/-- EFF-5.2 compares each later by-value selector read with the
consumption at argument zero, retaining its original argument index. -/
def updateValuesApart (c : Ctx Ty) (st : AState Ty) : Ev Ty → Bool
  | .update p _ args _ =>
    if targetConsumed c p then
      args.all fun
        | .own (.use q _) => (updateSources c q).all fun u =>
          (resolve st p).all fun l => (resolve st u).all fun m => !overlapsLoc c.tc c.proves l m
        | _ => true
    else true
  | _ => true

/-- Whether every argument of an event that consumes its place is apart, by
the one overlap judgment [OWN-7], from every other argument's place or
target, each resolved in the state before the event, and whether an exchange's
targets are equal or disjoint (`exchangeKept`). -/
def argumentsApart (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) : Bool :=
  let sel : List (Bool × List (Loc Ty)) := (e.argPlaces c).map fun (k, q) => (k, resolve st q)
  let pairApart := fun (i j : Nat) =>
    match sel[i]?, sel[j]? with
    | some (true, ls), some (_, ms) => ls.all fun l => ms.all fun m => !overlapsLoc c.tc c.proves l m
    | _, _ => true
  ((List.range sel.length).all fun i => (List.range sel.length).all fun j => i == j || pairApart i j) &&
    (exchangeKept c st e && updateValuesApart c st e)

/-- Whether the arguments of every call and update of a node's events are
apart and the targets of every exchange are equal or disjoint
(`argumentsApart`). -/
def nodeArgsApart (c : Ctx Ty) : AState Ty → List (Ev Ty) → Bool
  | _, [] => true
  | st, e :: es => argumentsApart c st e && nodeArgsApart c (evStep c st e).1 es

/-- Whether every call and update of every reached node of a program keeps
each argument that consumes its place apart from the places and targets of
its other arguments, and every possible pair of an exchange's targets is equal
or disjoint. The first is the part of
[EFF-5]'s comparison of a call's accesses in pairs, a consumption counting as
a write [EXEC-3], that a run needs: an argument consuming a place another
argument reads or names leaves that argument, or the callee through it, a
place that holds no value, an update's target included, whose old value its
first argument takes [OP-12]. It also compares a reference argument whose
parameter the callee's row does not name, which EFF-5 does not; #2047 takes
that out. The second is [OP-11]'s exclusion of a possible
ancestor exchanged with its descendant: a first write above the second target
would remove the place the second write goes to. It is a premise of `RealizesProgram`. Where
chapter 9's view describes the same program (`ViewsAgree`), the first follows
from EFF-5's judgment (part L6's `eff5Check`) within `coarseCallsOk`; the
second is what `programOp11` finds where it admits every exchange
(`programArgs_of_views`). -/
def programArgsApart (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).all fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node =>
          nodeArgsApart { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } st node.evs
        | _, _ => true

/-- Whether a name is one the machine gives a binding of its own: the binding
that keeps a reference parameter's entry target (`entryName`), a node's
temporary (`tempName`, `coverName`) or an overlapped member's copy of a cell
(`copyPlace`), each beginning with `$` or `%`. -/
def machineName (x : String) : Bool := x.startsWith "$" || x.startsWith "%"

/-- Whether a captured symbol is the opaque identity a loop head gives a
value inside a key set a reference depends on (`SelectionDep.summary`,
`Holder.atHeader`): the head names it with the machine name `$keys` before the
reference variable's name, which no captured symbol of a location uses. -/
def Sym.keyed : Sym → Bool
  | .at _ => false
  | .header _ g _ _ _ => machineName g

/-- A valuation that agrees with `val` but on the identities loop heads give
the values inside key sets (`Sym.keyed`). A loop head describes every key set
one reference depends on by one identity per position, so two key sets of one
reference may need two values for it: each key set is read under a valuation
of its own [PRE-1, REF-1]. -/
def KeyVals (val v : Valuation) : Prop := ∀ i : Sym, i.keyed = false → v i = val i

theorem KeyVals.refl (val : Valuation) : KeyVals val val := fun _ _ => rfl

/-- The binding a root names: a binding, a reference parameter, or the atomic
statement's binding that names an object's state; a named constant is no
binding. -/
def SRoot.name? : SRoot → Option String
  | .binding x => some x
  | .refParam x => some x
  | .state x => some x
  | .constant _ => none

/-- The binding names an operand names. -/
def Leaf.names : Leaf Ty → List String
  | .use p _ => p.root.name?.toList
  | .lit _ => []

/-- The binding names an argument names. -/
def Arg.names : Arg Ty → List String
  | .own l => l.names
  | .ref p => p.root.name?.toList

/-- The binding names an event names: the roots of its places, operands and
arguments, and the names it binds, initializes, receives into or ends. -/
def Ev.names : Ev Ty → List String
  | .init x s => x :: s.leaves.flatMap Leaf.names
  | .assign p s => p.root.name?.toList ++ s.leaves.flatMap Leaf.names
  | .update p _ args ws =>
    p.root.name?.toList ++ args.flatMap Arg.names ++ ws.flatMap fun q => q.root.name?.toList
  | .swap p q => p.root.name?.toList ++ q.root.name?.toList
  | .read p => p.root.name?.toList
  | .prepareRef x => [x]
  | .formRef r p => r :: p.root.name?.toList
  | .formRange r b _ _ => r :: b.root.name?.toList
  | .formEntries r m ks _ => r :: (m.root.name?.toList ++ ks.root.name?.toList)
  | .test p _ => p.root.name?.toList
  | .selectRef p _ bs => p.root.name?.toList ++ bs.map (·.1)
  | .select l _ bs _ => l.names ++ bs.map (·.1)
  | .destructure l bs _ => l.names ++ bs.map (·.1)
  | .call _ args ws dests _ => args.flatMap Arg.names ++ (ws.flatMap fun q => q.root.name?.toList) ++ dests
  | .ret ss r => (ss.flatMap Src.leaves).flatMap Leaf.names ++ ((r.map fun q => q.root.name?.toList).getD [])
  | .storeRef r into => r :: into.root.name?.toList
  | .pop b x => x :: b.root.name?.toList
  | .share x s _ => x :: s.leaves.flatMap Leaf.names
  | .scopeExit scopes => scopes.flatten
  | .branch p => p.root.name?.toList
  | .start _ args dest => args.flatMap Leaf.names ++ dest.toList
  | .join => []
  | .joinOne x | .input x _ => [x]
  | .handle x h => x :: h.root.name?.toList
  | .atomicBegin x h g =>
    ((g.named x h).flatMap fun y => y.1 :: y.2.root.name?.toList) ++ g.guard.flatMap fun q => q.root.name?.toList
  | .close x y => [x, y]
  | .atomicEnd x => [x]
  | .decide h _ => h.root.name?.toList

/-- The reference variables whose loop-head identities (`Sym.header`) the
places an event writes name. The construct table writes only values the source
captures, so an event names none; `namesFormed` requires of any it names what
it requires of a source name. -/
def Ev.headNames (e : Ev Ty) : List String :=
  let captured := match e with
    | .formRange _ _ lo hi => [lo, hi]
    | .formEntries _ _ _ i => [i]
    | _ => []
  (e.places.flatMap (·.steps.flatMap StepR.syms) ++ captured).filterMap fun
    | .at _ => none
    | .header _ g _ _ _ => some g

/-- Whether no name a body of the program declares, reads a captured symbol
from or names in an event is a name the machine gives a binding of its own
(`machineName`): a path rooted at a reference parameter's target reads the
parameter's entry binding (`rootSel`), and a node's step writes its
temporaries, so a body that named one of them would read or overwrite what
the machine keeps there. A source name is of a name class that begins with
neither character [FORM-3], so the construct table gives every name a body
declares or names this form. Each call binds distinct names [TYPE-6]:
parameters have distinct names and `entryName` prefixes the reference
parameters' names with `$in`. Otherwise binding one argument can overwrite
another before the callee starts. -/
def namesFormed (prog : OwnProgram Ty) : Bool :=
  prog.all fun b =>
    decide b.boundNames.Nodup &&
      ((b.params ++ b.locals).map (·.1) ++ (b.syms.map (·.2) ++ b.nodes.flatMap (·.evs.flatMap Ev.headNames)) ++
        b.nodes.flatMap (·.evs.flatMap Ev.names)).all
        fun x => !machineName x

/-- Whether a place's last step forms a range reference [REF-4]: a range, a
page, a segment or the selector `all`. -/
def RPlace.formsRange (p : RPlace Ty) : Bool :=
  match p.steps.getLast? with
  | some (.range ..) | some (.page ..) | some (.segment ..) | some (.segAll _) => true
  | _ => false

/-- A reference formation or argument agrees with its declaration [TYPE-8].
A page, segment or slice retains the base type in `stepTy`, so even equal
types must pass the range check when the place forms a range [REF-4]. -/
def tyAgrees (tc : TypeCells Ty) (p : RPlace Ty) (tp tk : Ty) : Bool :=
  if p.formsRange then (tc.entryView tk).isNone && (tc.elem tp).isSome && tc.elem tp == tc.rangeElem? tk
  else tp == tk

/-- The root of a path selecting slots, and of a reference formation's or a
selection's place [REF-1]. A written reference goes through its binding. A
direct entry target requires a parameter reached by the row [EFF-1]. Its mode
must come from the same first declaration as its type in `Body.placeTy`. -/
def slotRootTyped (b : Body Ty) (p : RPlace Ty) : Bool :=
  match p.root with
  | .binding x => b.isOwn x || (b.isRef x && p.steps.head? == some .deref)
  | .refParam x => b.inRow x && (b.params.find? (·.1 == x)).map (·.2.2) == some .ref
  | .constant x => b.consts.any (·.1 == x)
  | .state _ => false

/-- A field of a struct, or a payload field of the selected variant,
with a declared type [TYPE-2]. -/
def fieldStepTyped (tc : TypeCells Ty) (t : Ty) (s : StepR Ty) : Bool :=
  (tc.elem t).isNone && (stepTy tc t s).isSome &&
    match s with
    | .field _ => (tc.variants t).isEmpty
    | .payload .. => true
    | _ => false

/-- Whether `path` leads from a value of type `t` to one of its descriptor
words, which a program may read and take a reference to, and never write
[TYPE-2]: `len`, `cap` or `head` of a storage [MSR-1], but of no map, whose row
gives it no measure [TYPE-12]; a number of a map that is a `u64`, which is the
length of as many of its entries (`Layout.lengths`); or `len` or `bytes`
of a key set, whose third word is its allocation and no measure. A key set has
no elements and shows no fields. -/
def wordPath (tc : TypeCells Ty) (t : Ty) : Path → Bool
  | [i] => !(tc.primitive t || tc.handle t) &&
      ((!tc.keyed t && (tc.elem t).isSome && decide (i < Layout.slots)) ||
        ((tc.elem t).isNone && tc.keySet t && (tc.fields t).isEmpty && (tc.variants t).isEmpty &&
          decide (i < 2)))
  | [i, n] => !(tc.primitive t || tc.handle t) && (tc.elem t).isSome && tc.keyed t && i == Layout.lengths &&
      decide (n < 2 ^ 64)
  | _ => false

/-- A measure step at a place of type `t`: one of its descriptor words, and
the place's last step [TYPE-2]. -/
def measureStepTyped (tc : TypeCells Ty) (t : Ty) (m : Nat) (last : Bool) : Bool :=
  wordPath tc t [m] && last

/-- The step at offset `n` in a path selecting slots [OP-4, TYPE-12].
A page, segment or window part needs its own storage descriptor
[REF-4, TYPE-10]. Within elements already selected an index or a new
range uses offsets alone [TYPE-8]. At a run of segments itself a subscript
selects a segment and `all` every element, so no element index, range or
page steps from it [TYPE-12, REF-4]. -/
def slotStepTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) (n : Nat) : Bool :=
  let base := p.take n
  match b.placeTy tc base, p.steps[n]? with
  | some t, some s =>
    let descriptor (u : Ty) (supported : Bool) :=
      (tc.elem t).isSome && t == u && (supported && !base.steps.getLast?.any StepR.selectsElems)
    match s with
    | .deref => n == 0 && (match p.root with | .binding x => b.isRef x | _ => false)
    | .field _ | .payload .. => fieldStepTyped tc t s
    | .measure m => measureStepTyped tc t m (n + 1 == p.steps.length)
    | .index u _ => (tc.elem t).isSome && (base.formsRange || (t == u && (!tc.segmented t && !tc.keyed t)))
    | .key _ => tc.keyed t && (tc.elem t).isSome && !base.formsRange
    -- Only formEntries introduces this resolved step. A written place
    -- must also supply its selector operand.
    | .keys _ => false
    | .range u .. => (tc.elem t).isSome &&
        (base.formsRange || (t == u && (!tc.segmented t && !tc.keyed t && (tc.entryView t).isNone)))
    | .page u _ => descriptor u (decide (0 < tc.pageSize t) && !tc.segmented t)
    | .segAll u | .segment u _ => descriptor u (tc.segmented t)
    | .part u _ => descriptor u (tc.window t)
    | .content => (stepTy tc t s).isSome && !base.formsRange
  | _, _ => false

/-- A slot or frozen content step needs a typed path to its base,
including the position of the leading reference step. -/
def stepsTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) : Bool :=
  !(p.steps.any StepR.isSlot || p.steps.contains .content) ||
    (slotRootTyped b p && (List.range p.steps.length).all (slotStepTyped tc b p))

/-- A measure named by a call names a descriptor word of its base
[MSR-1], and the integer in the word must fit the word type. Which measures a
source type declares as fields is checked by source typing. That nothing
writes the word through the argument is the judgment's (`writesMeasure`). -/
def argumentMeasuresTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) : Bool :=
  (List.range p.steps.length).all fun n =>
    match p.steps[n]? with
    | some (.measure i) =>
      (b.placeTy tc (p.take n)).any fun t => wordPath tc t [i] && tc.primitive tc.word
    | _ => true

/-- On a reference argument or update target, an ordinary field must
use the struct fields in `fitsF` [TYPE-2, OP-12]. A payload's active tag
requires a separate check. Neither kind of field can select a storage
descriptor word or the slots [TYPE-12]. The shared `stepsTyped` check supplies
the element type at each slot prefix, even for an empty range or a
slice of a captured range [TYPE-8, REF-4]. No field, payload or element step
leaves a primitive, which has no parts, or a handle, whose parts are reached
through its object [TYPE-12]. -/
def argumentLayoutTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) : Bool :=
  (List.range p.steps.length).all fun n =>
    match p.steps[n]? with
    | some (.field _) =>
      (b.placeTy tc (p.take n)).any fun t =>
        !tc.primitive t && !tc.handle t && (tc.elem t).isNone && (tc.variants t).isEmpty
    | some (.payload ..) =>
      (b.placeTy tc (p.take n)).any fun t => !tc.primitive t && !tc.handle t && (tc.elem t).isNone
    | some (.index ..) | some (.key _) | some (.keys _) | some (.range ..) | some (.page ..)
    | some (.segment ..) | some (.segAll _) | some (.part ..) =>
      (b.placeTy tc (p.take n)).any fun t => !tc.primitive t && !tc.handle t
    | _ => true

/-- A written reference argument follows a reference binding exactly once
at the root [TYPE-7, REF-1]. This includes forwarding the reference itself.
The saved target of a parameter (`refParam`) belongs to resolved locations
and cannot stand for the current binding after rebinding. -/
def argumentReferentTyped (b : Body Ty) (p : RPlace Ty) : Bool :=
  match p.root, p.steps with
  | .binding r, .deref :: rest => b.isRef r && !rest.contains .deref
  | .binding x, _ => b.isOwn x && !p.hasDeref
  | .refParam _, _ => false
  | .constant _, _ | .state _, _ => !p.hasDeref

/-- Whether each step of place `p` is of the layout its base's type has
[TYPE-2]: a field step at a struct and a payload step at an enum, each a
declared field (`fieldStepTyped`), and a measure, as the last step, at a
type with that word (`measureStepTyped`). The other steps are judged where the place
selects slots (`stepsTyped`). A prefix with no type, one rooted at an object's
state, is not judged: a statement's state is written only within it. -/
def layoutTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) : Bool :=
  (List.range p.steps.length).all fun n =>
    match b.placeTy tc (p.take n), p.steps[n]? with
    | some t, some s =>
      match s with
      | .field _ | .payload .. => fieldStepTyped tc t s
      | .measure m => measureStepTyped tc t m (n + 1 == p.steps.length)
      | _ => true
    | _, _ => true

/-- Whether a call's arguments are one for each parameter of the callee's
body `cb` from parameter `off` on, each of the parameter's mode, a reference
argument following its root's binding mode (`argumentReferentTyped`),
using typed slots and range elements (`stepsTyped`), borrowing only
descriptor words as measures (`argumentMeasuresTyped`), selecting
fields of the right layout (`argumentLayoutTyped`) and naming a place
of a type the parameter takes (`tyAgrees`). -/
def argsTyped (tc : TypeCells Ty) (b cb : Body Ty) (args : List (Arg Ty)) (off : Nat) : Bool :=
  args.length + off == cb.params.length &&
    (List.range args.length).all fun i =>
      match args[i]?, cb.params[i + off]? with
      | some (.ref p), some (_, tk, .ref) =>
        argumentReferentTyped b p && stepsTyped tc b p &&
        argumentMeasuresTyped tc b p && argumentLayoutTyped tc b p &&
        (match b.placeTy tc p with
         | some tp => tyAgrees tc p tp tk
         | none => false)
      | some (.own _), some (_, _, .own) => true
      | _, _ => false

/-- An arm or destructuring names distinct binders and lists its fields
once each in declaration order [GRAM-8, TYPE-6]. -/
def fieldBindersFormed (bs : List (String × Nat)) : Bool :=
  decide (bs.map Prod.fst).Nodup && decide ((bs.map Prod.snd).Pairwise (· < ·))

/-- Whether a selection's or a destructuring's operand `l` has the fields its
binders and covered indices name: the fields of variant `v` of the operand's
type, no storage, for a selection, or, for a destructuring (`v` none), of the struct the
operand's type is [OWN-13, TYPE-8]. A struct's cells are those of a type with
no variant, no element and no release action of its own that is neither a
handle nor primitive; a box, whose release frees its cell, is not one.
Each binder owns its field's type, and the covered indices name exactly
the fields left out [GRAM-8]. A literal operand has no type here. -/
def armFieldsTyped (tc : TypeCells Ty) (b : Body Ty) (l : Leaf Ty) (v : Option Nat)
    (bs : List (String × Nat)) (cov : List Nat) : Bool :=
  let fields : Option (List Ty) :=
    match l with
    | .use q _ =>
      (b.placeTy tc q).bind fun t =>
        match v with
        | some v => if (tc.elem t).isNone then (tc.variants t)[v]? else none
        | none =>
          if (tc.elem t).isNone && (tc.variants t).isEmpty && !tc.releaseAction t && !tc.handle t &&
              !tc.primitive t then some (tc.fields t) else none
    | .lit _ => none
  match fields with
  | none => false
  | some fs =>
    fieldBindersFormed bs &&
      bs.all (fun (x, i) =>
        match b.decl? x with
        | some (t, .own) => fs[i]? == some t
        | _ => false) &&
      cov.all (· < fs.length) &&
      (List.range fs.length).all fun i => (bs.any (·.2 == i)) != cov.contains i

/-- Whether an operand gives a value of type `t` [TYPE-5]: a literal of `t`'s
shape (`fitsTy`), or a use of a place of type `t` (`Body.placeTy`). -/
def leafTyped (tc : TypeCells Ty) (b : Body Ty) (t : Ty) : Leaf Ty → Bool
  | .lit v => fitsTy tc t v
  | .use p _ => b.placeTy tc p == some t

/-- The value of an operand that is a literal. -/
def Leaf.lit? : Leaf Ty → Option Owned
  | .lit v => some v
  | .use .. => none

/-- Whether the operands of an aggregate written at a storage type `t` of
element type `e` give a value of `t`'s shape [WIN-1]. The model writes such
an aggregate where a source program calls a window's constructor, which the
specification gives no syntax: literal descriptor words `len`, `cap` and
`head` of the word's type (`wordsFit`) and, with the parts after the slots, of
`t` (`headerFits`), at most `cap` filled offsets (`filledEnd`), literal parts after the
slots of `t`'s kind (`afterSlots`), and slots that are either one literal,
the whole value then of `t`'s shape (`fitsTy`), or a struct of `cap` fields
of type `e`, every one of its `cap` slots then holding a value, so the
subscript cell must count each of them filled. -/
def storagePartsTyped (tc : TypeCells Ty) (b : Body Ty) (t e : Ty) : List (Leaf Ty) → Bool
  | .lit (.int w₁ s₁ len) :: .lit (.int w₂ s₂ cap) :: .lit (.int w₃ s₃ head) :: sl :: rest =>
    let after := rest.filterMap Leaf.lit?
    let filled := (offsets 0 (filledEnd tc t len.toNat cap.toNat)).map
      ((tc.subscript t).slot head.toNat cap.toNat)
    after.length == rest.length &&
      (wordsFit tc (Parts.ofList ([.int w₁ s₁ len, .int w₂ s₂ cap, .int w₃ s₃ head].map some)) &&
        headerFits tc t (.full (.int w₁ s₁ len) (.full (.int w₂ s₂ cap) (.full (.int w₃ s₃ head)
          (.full (.agg false 0 .nil) (Parts.ofList (after.map some))))))) &&
      afterSlots tc t len cap (Parts.ofList (after.map some)) &&
      decide (filledEnd tc t len.toNat cap.toNat ≤ cap.toNat) &&
      match sl with
      | .lit v =>
        fitsTy tc t (.agg false 0
          (Parts.ofList ((Owned.int w₁ s₁ len :: .int w₂ s₂ cap :: .int w₃ s₃ head :: v :: after).map some)))
      | .use p _ =>
        match b.placeTy tc p with
        | some u =>
          (tc.variants u).isEmpty && (tc.elem u).isNone && !tc.primitive u && (!tc.handle u && (!tc.releaseAction u && !tc.cell u)) &&
            !tc.keySet u && tc.fields u == List.replicate cap.toNat e && (List.range cap.toNat).all filled.contains
        | none => false
  | _ => false

-- spec TYPE-5 3cf191879aa21a64
-- spec SET-1 d5d10a360727253f
/-- Whether what a node computes is a value of type `t`, the declared type of
the place it is stored at [TYPE-5, SET-1]: an operand of type `t`
(`leafTyped`); an aggregate, whose type is neither primitive nor a handle, nor
a map, a key set or an entries view, whose values only the prelude's own
bodies make [PRE-1], of a storage type, as a window's constructor gives one
(`storagePartsTyped`), or of a struct, or of the variant of an enum its tag
names, each operand of its field's type; or an operation of result type `t`, whose value realization checks is of `t`'s
shape (`writesMatchSources`). An aggregate's heap flag and tag are its type's
(`flagsFit`). -/
def srcTyped (tc : TypeCells Ty) (b : Body Ty) (t : Ty) : Src Ty → Bool
  | .leaf l => leafTyped tc b t l
  | .op u _ => u == t
  | .agg heap tag parts =>
    !tc.primitive t && !tc.handle t && (tc.entryView t).isNone && !tc.keyed t &&
    (!tc.keySet t && flagsFit tc t heap tag) &&
    match tc.elem t with
    | some e => storagePartsTyped tc b t e parts
    | none =>
      let fields : Option (List Ty) :=
        match tc.variants t with
        | [] => some (tc.fields t)
        | vs => if heap then none else vs[tag]?
      match fields with
      | some fs => parts.length == fs.length && (parts.zip fs).all fun (l, f) => leafTyped tc b f l
      | none => false

/-- Whether the bindings `ds` take values of the types `ts`: distinct own-mode
bindings, one for each type, in order [FN-1, TYPE-5]. -/
def resultsTyped (b : Body Ty) (ds : List String) (ts : List Ty) : Bool :=
  decide ds.Nodup && decide (ds.map b.decl? = ts.map fun t => some (t, BindMode.own))

/-- Whether `t` is the read-only handle type `shared_read` gives of an object
whose writable handle has type `h`: `SharedRead<T>` for `Shared<T>`
[SHARE-1]. -/
def readOnlyHandleOf (tc : TypeCells Ty) (t h : Ty) : Bool :=
  tc.handle t && tc.readOnly t && !tc.readOnly h && tc.object t == tc.object h

/-- A further handle names an object of the same kind and content type. -/
theorem further_object {tc : TypeCells Ty} {t h : Ty} (typed : (t == h || readOnlyHandleOf tc t h) = true) :
    tc.object t = tc.object h := by
  rcases Bool.or_eq_true_iff.mp typed with same | read
  · rw [eq_of_beq same]
  · exact eq_of_beq (Bool.and_eq_true_iff.mp read).2

/-- A further handle gives the state type the handle it reads gives. -/
theorem further_state {tc : TypeCells Ty} {t h : Ty} (typed : (t == h || readOnlyHandleOf tc t h) = true) :
    tc.state t = tc.state h := by
  simp only [TypeCells.state, further_object typed]

/-- A further handle's binding has a handle type. -/
theorem further_handle {tc : TypeCells Ty} {t h : Ty} (handle : tc.handle h = true ∧ (tc.object h).isSome = true)
    (typed : (t == h || readOnlyHandleOf tc t h) = true) : tc.handle t = true := by
  rcases Bool.or_eq_true_iff.mp typed with same | read
  · rw [eq_of_beq same]
    exact handle.1
  · simp only [readOnlyHandleOf, Bool.and_eq_true] at read
    exact read.1.1.1

/-- The type of the word of the one-word cell the handle at `h` names, if its
type names one. -/
def Body.wordTy (tc : TypeCells Ty) (b : Body Ty) (h : RPlace Ty) : Option Ty :=
  (b.placeTy tc h).bind fun t =>
    match tc.object t with
    | some (.word, u) => if tc.handle t then some u else none
    | _ => none

/-- Whether `tx` is the type of the result of a close of a handle whose state
is of type `t`, the option of that type [PRE-1]: an enum of a variant with no
field and one whose field is of type `t`, and none of the types whose values
have another form (`fitsF`). -/
def closeResult (tc : TypeCells Ty) (tx t : Ty) : Bool :=
  tc.variants tx == [[], [t]] && flagsFit tc tx false 1 && !tc.primitive tx && !tc.handle tx && (tc.entryView tx).isNone &&
    (tc.elem tx).isNone

/-- Whether an event of function `fn`, whose body is `b`, is typed as its
callee's signature says: a call's arguments (`argsTyped`), a call's
destinations, where it has any, one for each of the callee's results in order
(`resultsTyped`), a self-tail call naming the function itself and no
destination, since nothing returns to it [FN-10], an update's
target with matching field layout and the type of the callee's one result
and first parameter, and, where the function declares results, a return of
one value for each, in order and of its type (`srcTyped`) [FN-1]; and as the reference
variables it binds are declared: a formation's place of the variable's type,
or a range of its element type (`tyAgrees`), and each binder of a selection
through a reference of its payload field's type [TYPE-8], with distinct
names in the same selection [GRAM-8, TYPE-6], the place of a formation or a
selection rooted as a slot path's (`slotRootTyped`), so a direct entry target
is one of a parameter the row reaches [REF-1, EFF-1]; a selection of an owned
operand naming a variant its type has, and a destructuring a struct, each
binder of its field's type and each covered index a field whose type gives
its release (`armFieldsTyped`) [OWN-13, TYPE-8]; a creation's
binding of a handle type whose object's content type is the type of the value
the object is created with, and a further handle's binding of the type of the
handle it shares or, of a writable one, of the read-only handle type of an
object of the same kind and content type (`readOnlyHandleOf`) [EXEC-2, SHARE-1]; a close's handle a whole binding of a
handle type that is not read-only, and its result another binding, of the
option of the handle's state type (`closeResult`) [PRE-1]; and an atomic statement's binding declared with the state
type of the handle it reads, the type of the place its path names, with its
guard's places typed as an event's are [SHARE-2]; and an exchange's two
places of one type [OP-11]. An end take names its window and implicitly selects
the last filled slot, as in `evAccesses` [WIN-2, OP-10, OP-17], and its binding
has the window's element type. A starting
call passes one argument for each parameter of its callee, every one a value
parameter; its callee has at most one result, since only a destructuring binding
takes several [FN-1]; its binding, for a binding statement, is an own-mode
binding of that result's type; and, as a whole statement, its callee's result type
has the drop property [WAIT-3]. Whether it is a waiting call [WAIT-1] is
part L6's. What an initialization, an assignment or a creation writes is a
value of its destination's declared type (`srcTyped`) [TYPE-5, SET-1,
EXEC-2], where the destination has one: a declared binding, or a place whose
root and steps give a type; realization checks that the row writes that
value, and what the other events write (`evWrites`). An assignment's target
names no part of a window, which only the implicit take of its last element
reaches [TYPE-10]. That an initialization's binding is declared and
of own mode is its node's form (`nodeFormed`); a place rooted at an object's
state has no type here, and a statement's state is written only within the
statement, through its binding. -/
def evTyped (tc : TypeCells Ty) (prog : OwnProgram Ty) (fn : Nat) (b : Body Ty) : Ev Ty → Bool
  | .prepareRef x => b.isRef x
  | .init x s =>
    match b.decl? x with
    | some (t, _) => srcTyped tc b t s
    | none => true
  | .assign p s =>
    !namesPart p &&
    match b.placeTy tc p with
    | some t => srcTyped tc b t s
    | none => true
  | .call f args _ dests tail =>
    match prog[f]? with
    | some cb =>
      argsTyped tc b cb args 0 && (!tail || f == fn) &&
        (dests.isEmpty || (resultsTyped b dests cb.results && !tail))
    | none => false
  | .update p f args _ =>
    match prog[f]?, b.placeTy tc p with
    | some cb, some tp =>
      argumentLayoutTyped tc b p && cb.results == [tp] &&
        ((cb.params[0]?).map (·.2.1)) == some tp && argsTyped tc b cb args 1
    | _, _ => false
  | .ret ss _ =>
    (b.results.isEmpty && decide (ss.length ≤ 1)) ||
      (ss.length == b.results.length && (ss.zip b.results).all fun (s, t) => srcTyped tc b t s)
  | .formRef r p =>
    match b.decl? r, b.placeTy tc p with
    | some (t, .ref), some tp => slotRootTyped b p && tyAgrees tc p tp t
    | _, _ => false
  | .formEntries r m ks _ =>
    match b.decl? r, b.placeTy tc m, b.placeTy tc ks with
    | some (t, .ref), some tm, some tk =>
      slotRootTyped b m && tc.keyed tm && tc.keySet tk && (tc.elem tm).isSome && tc.entryView t == tc.elem tm
    | _, _, _ => false
  | .formRange r base lo hi =>
    match b.decl? r, b.placeTy tc base with
    | some (t, .ref), some tb =>
      let p := base.extend [.range tb lo hi]
      stepsTyped tc b p && tyAgrees tc p tb t
    | _, _ => false
  | .pop base x =>
    match b.placeTy tc base with
    | some t =>
      stepsTyped tc b (base.extend [.part t .last]) &&
        (match b.decl? x with
         | some (tx, .own) => tc.elem t == some tx
         | _ => false)
    | none => false
  | .selectRef p v bs =>
    fieldBindersFormed bs &&
    match b.placeTy tc p with
    | some tp =>
      slotRootTyped b p && bs.all fun (x, i) =>
        match b.decl? x with
        | some (t, .ref) => stepTy tc tp (.payload v i) == some t
        | _ => false
    | none => false
  | .select l v bs cov => armFieldsTyped tc b l (some v) bs cov
  | .destructure l bs cov => armFieldsTyped tc b l none bs cov
  | .share x s t =>
    match b.decl? x with
    | some (tx, _) => tc.handle tx && ((tc.object tx).map (·.2) == some t && srcTyped tc b t s)
    | none => false
  | .input x t => b.decl? x == some (t, .own)
  | .handle x h =>
    match b.decl? x, b.placeTy tc h with
    | some (tx, .own), some th =>
      tc.handle th && (tc.object th).isSome && (tx == th || readOnlyHandleOf tc tx th)
    | _, _ => false
  | .close x y =>
    match b.decl? x, b.decl? y with
    | some (tx, .own), some (th, .own) =>
      tc.handle th && !tc.readOnly th && x != y &&
        (tc.state th).any fun t => closeResult tc tx t
    | _, _ => false
  | .atomicBegin x h g =>
    ((g.named x h).all fun y =>
      match b.decl? y.1, b.placeTy tc y.2 with
      | some (tx, .ref), some th => tc.handle th && tc.state th == some tx
      | _, _ => false) &&
      g.guard.all (stepsTyped tc b) && g.guard.all (layoutTyped tc b)
  | .start f args dest =>
    match prog[f]? with
    | some cb =>
      args.length == cb.params.length && cb.params.all (·.2.2 == .own) &&
        (match dest, cb.results with
         | some d, [r] =>
           (match b.decl? d with
            | some (t, .own) => t == r
            | _ => false)
         | none, [r] => tc.drop r
         | none, [] => true
         | _, _ => false)
    | none => false
  | .swap p q =>
    match b.placeTy tc p, b.placeTy tc q with
    | some t, some u => t == u
    | _, _ => false
  | .decide h _ => (b.wordTy tc h).isSome
  | _ => true

/-- The places an atomic statement's guard reads, through its binding. -/
def Ev.guardPlaces : Ev Ty → List (RPlace Ty)
  | .atomicBegin _ _ g => g.guard
  | _ => []

def Ev.endsOfRange : Ev Ty → List Sym
  | .formRange _ _ lo hi => [lo, hi]
  | _ => []

def Ev.operandPlaces (e : Ev Ty) (b : Body Ty) : List (RPlace Ty) :=
  e.places.flatMap (·.innerPlaces b) ++ e.endsOfRange.flatMap b.offsetPlaces

/-- Substituted effects use the values captured at the call. Only the
written arguments evaluate their operands. -/
def Ev.writtenEvent : Ev Ty → Ev Ty
  | .call f args _ dst tail => .call f args [] dst tail
  | .update p f args _ => .update p f args []
  | e => e

/-- A written byte-key step reads the range through its holder [OP-4].
The steps of the holder's captured target are never walked again. -/
def RPlace.keyOperands (p : RPlace Ty) (b : Body Ty) : List (RPlace Ty) :=
  p.steps.filterMap fun
    | .key i => (b.keyVar? i).map keyPlace
    | _ => none

def Ev.memberPlaces (e : Ev Ty) (b : Body Ty) : List (RPlace Ty) :=
  let written := e.writtenEvent
  let operands := written.operandPlaces b ++
    e.guardPlaces.flatMap fun p => p :: p.innerPlaces b
  e.places ++ operands ++ (written.places ++ operands).flatMap (·.keyOperands b)

/-- Whether the symbol of each key step a place writes is captured from a
declared reference to a range of primitive elements, the byte run a map's
subscript takes [OP-4]. Every other step takes no key. -/
def keysTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) : Bool :=
  p.steps.all fun
    | .key i =>
      match (b.keyVar? i).bind b.decl? with
      | some (t, .ref) => (tc.rangeElem? t).any tc.primitive
      | _ => false
    | _ => true

/-- Each event agrees with the callee's signature and the declarations of
its bindings (`evTyped`) [FN-1, FN-6, FN-10, OP-12, OWN-13, TYPE-8, EXEC-2].
Every slot path, including those in value operands, has a typed root and
the storage type required at each step (`stepsTyped`). Each step agrees
with its base type's layout (`layoutTyped`) [TYPE-2], and each key step
takes a reference to bytes (`keysTyped`) [OP-4], in a guard's places too. This also covers
the implicit range of a formation and the last slot of a pop.

`RealizesProgram` takes this premise over chapter 7's view. Where chapter 9's
view describes the same program (`ViewsAgree`), `callsTyped_of_views` gives
its conditions on calls, updates, starts and returns from the
written calls (`CallsRead`): GRAM-8 (L2's `namesFailures`) gives one argument
per parameter, L3's typing [TYPE-5] the arguments' modes and types and the
destinations' types, L5's `judgeOp12` that an update's first argument is also
its destination [OP-12], and L6's `returnCheck` and `fn10Check` the number of
values a return gives and the self-tail conditions [FN-1, FN-10]. The
written formations and selections through a reference (`FormationsRead`) give
the types of the references they bind [TYPE-8, OWN-13]. The rest is
`otherEventsTyped` (`ViewsTyped.lean`), of L3's typing: that each value a
return gives has the type its result declares, the types and layouts along slot
paths and the types of an owned selection's and a destructuring's binders and
of created handles, and the variant an owned selection names or the struct a
destructuring reads with the fields its binders and `..` name [OWN-13]. A formation or a selection at a parameter's target, as a slot
path there, names a parameter its row reaches [EFF-1]. -/
def callsTyped (tc : TypeCells Ty) (prog : OwnProgram Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | some b => b.nodes.all fun node => node.evs.all fun e =>
        evTyped tc prog fn b e && e.places.all (stepsTyped tc b) && e.places.all (layoutTyped tc b) &&
          (e.places ++ e.guardPlaces).all (keysTyped tc b)
    | none => true

/-- The event and each of its operands are typed at the same program point. -/
theorem callsTyped_at {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat}
    {b : Body Ty} {node : Node Ty} {e : Ev Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hn : node ∈ b.nodes) (he : e ∈ node.evs) :
    evTyped tc prog fn b e = true ∧ (∀ p ∈ e.places, stepsTyped tc b p = true) ∧
      ∀ p ∈ e.places, layoutTyped tc b p = true := by
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  unfold callsTyped at ht
  have h := List.all_eq_true.mp ht fn (List.mem_range.mpr hfn)
  simp only [hb, List.all_eq_true, Bool.and_eq_true] at h
  have hx := h node hn e he
  exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2⟩

/-- Each key step an event names takes a reference to bytes. -/
theorem keysTyped_at {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat}
    {b : Body Ty} {node : Node Ty} {e : Ev Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hn : node ∈ b.nodes) (he : e ∈ node.evs) {p : RPlace Ty} (hp : p ∈ e.places ++ e.guardPlaces) :
    keysTyped tc b p = true := by
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  unfold callsTyped at ht
  have h := List.all_eq_true.mp ht fn (List.mem_range.mpr hfn)
  simp only [hb] at h
  have hx := List.all_eq_true.mp (List.all_eq_true.mp h node hn) e he
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hx).2 p hp

/-- Whether a location names a place under a reference parameter's target. -/
def Loc.fromRefParam : Loc Ty → Bool
  | .path ⟨.refParam _, _⟩ => true
  | .cover ⟨.refParam _, _⟩ _ _ _ => true
  | _ => false

/-- Whether `ok` holds of every event of every reached node of every function
of a program, given the function, its body, the node's context and the
analysis's state just before the event. -/
def programEvsAll (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
    (ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).all fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node =>
          let c : Ctx Ty := { tc, pr := pr fn, body := b, node := j, counted := countedAt b j }
          (node.evs.foldl (fun (acc : Bool × AState Ty) e => (acc.1 && ok fn b c acc.2 e, (evStep c acc.2 e).1))
            (true, st)).1
        | _, _ => true

/-- Whether every reference argument of every self-tail call of a program
names, in the state before the call, only targets and selecting sets under
the function's reference parameters [FN-10, condition 2]:
the transfer ends the activation, and its storage with it. It is a premise of
`RealizesProgram`. Where chapter 9's view describes the same program
(`ViewsAgree`), it follows from FN-10's judgment (part L6's `fn10Check`,
`tailArgs_of_views`). -/
def tailArgsFromParams (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  programEvsAll tc pr prog fun _ _ _ st e =>
    match e with
    | .call _ args _ _ true =>
      args.all fun
        | .ref p => (resolve st p).all Loc.fromRefParam &&
            (dependenciesOf st p).all (fun d => d.selector.fromRefParam)
        | .own _ => true
    | _ => true

/-- Whether a node's events include a self-tail call. -/
def Node.tailCalls (node : Node Ty) : Bool :=
  node.evs.any Ev.isTailCall

/-- Whether every edge of a body is one of the structural graph part L2's
construct table lowers a body to: a successor is a later node of the body,
and a backedge returns to a node not after its own. The pass joins at a node
the states after its forward predecessors only (`preds`) and at a loop head
the states its backedges deliver (`backPreds`), so an edge of another kind
reaches a node whose state on entry is not judged against it. The node of a
self-tail call has neither, since another activation goes on, and ends in the
scope exit that leaves every scope of this one [FN-10]. -/
def Body.edgesFormed (b : Body Ty) : Bool :=
  (List.range b.nodes.length).all fun j =>
    match b.nodes[j]? with
    | some node =>
      node.succ.all (fun k => decide (j < k) && decide (k < b.nodes.length)) &&
        (match node.back with
         | some h => decide (h ≤ j)
         | none => true) &&
        (!node.tailCalls || (node.succ.isEmpty && node.back.isNone && node.evs.getLast?.any Ev.isScopeExit))
    | none => true

/-- Whether two states have one scope, as sets of bindings. -/
def AState.sameScope (s t : AState Ty) : Bool :=
  s.scope.all t.scope.contains && t.scope.all s.scope.contains

/-- Whether the scopes of every function's states agree where its edges meet,
which part L2's construct table owes, since it closes a binding's scope on the
edge that leaves it: the forward predecessors of a node have one scope; every
backedge leaves the scope its loop's head has where the loop is entered; and
after a self-tail call's node, whose activation ends, no own-mode binding but
one of a primitive type is live [FN-10]. The judgment agrees liveness at a join only over the bindings in scope in
every predecessor (`joinLive`) and at a loop head only over those in scope
where the loop is entered (`loopAgreement`), and judges nothing where a
self-tail call leaves its activation, so without this a binding live on one edge only is out of scope where the
edges meet and no scope exit releases it. -/
def scopesClosed (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      let outAt := fun (i : Nat) => (an.pass.outs[i]?).bind id
      (List.range b.nodes.length).all fun j =>
        let joins : Bool :=
          match (preds b j).filterMap outAt with
          | s :: rest => rest.all s.sameScope
          | [] => true
        let backs : Bool :=
          match (an.pass.ins[j]?).bind id with
          | some enter => (backPreds b j).all fun e => ((outAt e).map enter.sameScope).getD true
          | none => true
        let tail : Bool :=
          match b.nodes[j]?, outAt j with
          | some node, some o =>
            !node.tailCalls ||
              o.live.all fun x =>
                match b.decl? x with
                | some (t, .own) => tc.primitive t
                | _ => true
          | _, _ => true
        joins && backs && tail

/-- Whether every result a control writes, other than an update's, lands on a
place that owns nothing, which part L2's construct table owes, since
realization does not judge which values a step overwrites: the binding a
creation or a further handle writes its handle to, the binding an input's value goes to, each destination of a call
that is no self-tail call, and the binding a join writes a joined strand's
result to, is not live before the event or is of a primitive type; and the
binding a close's result goes to is not live before the event, whatever its
type. An update's target, which its callee's return writes,
asks nothing here: its first argument consumes it unless its type has copy
(`targetConsumed`), and what a copied target holds is checked where the
control leaves (`pendingFit`) [OP-12]. -/
def resultsLandDead (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  programEvsAll tc pr prog fun _ b _ st e =>
    let primitive := fun (x : String) =>
      match b.decl? x with
      | some (t, _) => tc.primitive t
      | none => false
    match e with
    | .share x _ _ | .handle x _ => !st.live.contains x || primitive x
    | .close x _ => !st.live.contains x
    | .call _ _ _ ds false => ds.all fun d => !st.live.contains d || primitive d
    | .joinOne x | .input x _ => !st.live.contains x || primitive x
    | _ => true

/-- Whether every entry of every body's effect row names a reference
parameter of the body: a row is declared only on reference parameters
[EFF-1], and each entry is read below the target its parameter was passed
(`entryName`), which a parameter of another mode has none of. Part L6 judges
EFF-1. -/
def rowsOnRefParams (prog : OwnProgram Ty) : Bool :=
  prog.all fun b => b.row.all fun e => b.params.any fun (x, _, m) => x == e.path.param && m == .ref

/-- Whether `x` is a reference parameter of the body. -/
def Body.isRefParam (b : Body Ty) (x : String) : Bool :=
  b.params.any fun (y, _, m) => y == x && m == .ref

/-- The bindings of a body's atomic statements. -/
def Body.atomicBinders (b : Body Ty) : List String :=
  b.nodes.flatMap fun node => node.evs.flatMap Ev.begun

/-- Whether a node's events are one scope exit that ends binding `x`. -/
def Node.exitsAlone (node : Node Ty) (x : String) : Bool :=
  match node.evs with
  | [.scopeExit scopes] => scopes.flatten.contains x
  | _ => false

/-- The atomic statement open after an event, given the one open before it,
or `none` where the event cannot stand there: a begin opens its statement
where none is open, an end completes the open statement, whose binding it
names [SHARE-3], and a return or a self-tail call leaves the activation where none
is open. An edge that leaves the block before its end has an end of its own,
followed as any other by the binding's scope exit [SHARE-2]. -/
def Ev.openAfter (o : Option String) : Ev Ty → Option (Option String)
  | .atomicBegin x _ _ => if o.isNone then some (some x) else none
  | .atomicEnd x => if o == some x then some none else none
  | .ret .. | .call _ _ _ _ true => if o.isNone then some none else none
  | _ => some o

/-- The atomic statement open after a node's events, given the one open on
entry, or `none` where an event cannot stand (`Ev.openAfter`). -/
def Node.openAfter (node : Node Ty) (o : Option String) : Option (Option String) :=
  node.evs.foldlM (fun o e => Ev.openAfter o e) o

/-- A body needs atomic pairing even if it contains only an end. -/
def Body.hasAtomic (b : Body Ty) : Bool :=
  b.nodes.any fun node => node.evs.any fun
    | .atomicBegin .. | .atomicEnd .. => true
    | _ => false

/-- One forward pass labels the entry with `some none` (closed) and each
later node with the first available output of a forward predecessor.
An absent label means the forward pass did not reach the node. -/
def Body.opensOnEntry (b : Body Ty) : List (Option (Option String)) :=
  (List.range b.nodes.length).foldl (fun acc j =>
    let into : Option (Option String) :=
      if j == 0 then some none
      else ((preds b j).filterMap fun i =>
        ((acc[i]?).bind id).bind fun o => (b.nodes[i]?).bind (·.openAfter o)).head?
    acc ++ [into]) []

/-- Each labelled node admits its events and all labelled forward
predecessors agree on its input. In a body with a begin or end, every
backedge from a labelled node must also reach a labelled node with the
same open statement (or both closed). This keeps a backedge from entering
an unchecked end that would release a caller's holding [SHARE-2, SHARE-3]. -/
def Body.atomicsClosed (b : Body Ty) : Bool :=
  let ins := b.opensOnEntry
  let atomic := b.hasAtomic
  let outAt := fun (i : Nat) => ((ins[i]?).bind id).bind fun o => (b.nodes[i]?).bind (·.openAfter o)
  let leaves := fun (o : Option String) (i : Nat) => ((ins[i]?).bind id).isNone || outAt i == some o
  (List.range b.nodes.length).all fun j =>
    match (ins[j]?).bind id with
    | none => true
    | some o =>
      match outAt j with
      | none => false
      | some out =>
        (preds b j).all (leaves o) &&
          match (b.nodes[j]?).bind (·.back) with
          | none => true
          | some k =>
            match (ins[k]?).bind id with
            | none => !atomic
            | some head => out == head

/-- Whether a body's atomic statements have the form the construct table gives
them. No place an event names or a guard reads is rooted at an object's state:
a source reaches the state only through the statement's binding, whose path
it is [SHARE-2]. Each binding is one statement's, no parameter, and no event
but its begin binds it, so it names the state of the object the statement
read its handle for from its begin to its scope's end. A block that rebinds
the source's name for the state keeps this binding beside a reference
variable formed from it at the block's start, which carries the name and may
be rebound as any other [REF-1]. The statement's end
stands in a node of its own, on no backedge, each of whose successors is a
node of the one scope exit that ends the binding; and a scope exit that ends
the binding stands alone in a node reached only from the statement's end: the
end, which ends every reference rooted at the state (`evStep`), comes before
the binding leaves scope, in the construct table's order. Every path closes
each statement it begins before it begins another or leaves the activation
(`Body.atomicsClosed`). A read or a claim of a cell's word, which is a whole
atomic statement [SHARE-3], is its node's first event, so no event of the node
moves the handle before it reads it. -/
def Body.atomicsFormed (b : Body Ty) : Bool :=
  let binders := b.atomicBinders
  decide binders.Nodup &&
    (binders.all fun x => !b.params.any (·.1 == x)) &&
    (b.nodes.all fun node => node.evs.all fun e =>
      ((e.places ++ e.guardPlaces).all fun p =>
        match p.root with
        | .state _ => false
        | _ => true) &&
      (e.boundRefs.all fun x => !binders.contains x)) &&
    b.atomicsClosed &&
    (List.range b.nodes.length).all fun j =>
      match b.nodes[j]? with
      | none => true
      | some node =>
        (match node.evs with
         | [.atomicEnd x] =>
           node.back.isNone && !node.succ.isEmpty &&
             node.succ.all fun k => (b.statementBinders x).all fun y => ((b.nodes[k]?).map (·.exitsAlone y)).getD false
         | evs => !evs.tail.any Ev.decides) &&
        binders.all fun x =>
          !node.evs.any (fun e =>
            match e with
            | .scopeExit scopes => scopes.flatten.contains x
            | _ => false) ||
          (node.exitsAlone x && (backPreds b j).isEmpty &&
            (preds b j).all fun i => ((b.nodes[i]?).map fun n => match n.evs with
              | [.atomicEnd y] => (b.statementBinders y).contains x
              | _ => false).getD false)

/-- Whether no `writes` entry of an effect row is a second one of its path or
is covered by another [EFF-1]. -/
def writesUncovered (row : List RowEntry) : Bool :=
  decide ((row.filter (·.cat == .writes)).Pairwise fun a b => a.path.param = b.path.param →
    a.path.steps.isPrefixOf b.path.steps = false ∧ b.path.steps.isPrefixOf a.path.steps = false)

/-- Whether the host functions of a program have the form of one and no
statement starts one: such a body has no node, since a host module has no
implementation record, declares one result type, since the host produces one
outcome for every call that completes [HOST-2], and has a row whose `writes`
entries name places apart from each other (`writesUncovered`), so that the
order in which the host writes them does not matter. No accepted program starts
a host function: [WAIT-3] starts a function that waits and takes values alone,
and every host function that waits takes a reference [PRE-2]. -/
def hostsFormed (prog : OwnProgram Ty) : Bool :=
  prog.all fun b =>
    (b.host.isNone || (b.nodes.isEmpty && (b.results.length == 1 && writesUncovered b.row))) &&
      b.nodes.all fun node => node.evs.all fun
        | .start f _ _ => (prog[f]?).all fun cb => cb.host.isNone
        | _ => true

/-- Whether a program has the form part L2's construct table gives it: every
reached node is formed (`programNodesFormed`), every edge of every body is the
structural graph's (`Body.edgesFormed`), its scopes agree where its edges meet
(`scopesClosed`), and every result a control writes, other than an update's,
lands on a place that owns nothing (`resultsLandDead`); a copied update target
is checked as the program runs (`pendingFit`); its rows name only reference parameters
(`rowsOnRefParams`), the form chapter 6 gives a row; its atomic statements
are formed (`Body.atomicsFormed`); and so are its host functions
(`hostsFormed`). -/
def programFormed (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  programNodesFormed tc pr prog && prog.all (·.edgesFormed) && scopesClosed tc pr prog &&
    resultsLandDead tc pr prog && (rowsOnRefParams prog && (prog.all (·.atomicsFormed) && hostsFormed prog))

/-- The entries of callee `cb`'s effect row at a call whose arguments `args`
are its parameters from `off` on: each with its argument's position, its
kind, and its path substituted with the argument's place [EFF-5]. An owned
parameter has no entry [EFF-1]. -/
def substRow (cb : Body Ty) (args : List (Arg Ty)) (off : Nat) : List (Nat × RowCat × RPlace Ty) :=
  (List.range args.length).flatMap fun (i : Nat) =>
    match (args[i]? : Option (Arg Ty)), cb.params[i + off]? with
    | some (Arg.ref p), some (x, _, _) =>
      (cb.row.filter (·.path.param == x)).map fun e => (i, e.cat, e.path.subst p)
    | _, _ => []

/-- The callee's substituted effect row and the written paths an event that
calls records: a call, a self-tail call included, or an atomic update, whose
arguments are its callee's parameters from the second on, its first being
the target. -/
def Ev.calledRow (prog : OwnProgram Ty) : Ev Ty → Option (List (Nat × RowCat × RPlace Ty) × List (RPlace Ty))
  | .call f args ws _ _ => (prog[f]?).map fun cb => (substRow cb args 0, ws)
  | .update _ f args ws => (prog[f]?).map fun cb => (substRow cb args 1, ws)
  | _ => none

/-- A single entry for parameter `x` covers this path by the same
prefix judgment used to attribute a body access to its row [EFF-2]. -/
def entryCovers (tc : TypeCells Ty) (pr : Query Ty → Bool) (x : String) (write : Bool)
    (p : RPlace Ty) (e : RowEntry) : Bool :=
  let w : RPlace Ty := e.path.place
  e.path.param == x && (!write || e.cat == .writes) && decide (w.steps.length ≤ p.steps.length) &&
    judge tc pr w (p.take w.steps.length) == .same

/-- For the word `cap` of a storage, the storage's `len`. -/
def RPlace.lengthBeside (p : RPlace Ty) : Option (RPlace Ty) :=
  match p.steps.getLast? with
  | some (.measure w) =>
    if w == Layout.cap then some { p with steps := p.steps.dropLast ++ [.measure Layout.len] } else none
  | _ => none

/-- `RPlace.lengthBeside` of a location: of a loop-header summary, by its suffix
below the same target. -/
def Loc.lengthBeside : Loc Ty → Option (Loc Ty)
  | .path p => p.lengthBeside.map .path
  | .cover a t suf crossed =>
    (RPlace.lengthBeside { a with steps := suf }).map fun p => .cover a t p.steps crossed

/-- Whether the path or cover anchor used for attribution is resolved
[REF-1, OWN-7] and, for a reference parameter, lies under an entry of that
parameter in the row, a `writes` entry where `write`. A remaining referent
step could select a different root from the one the row judges [EFF-2]. A
location rooted at a named constant is only read: no row writes a path rooted
at a const item [CONST-2], and such a place is never writable [SET-1], so a
write, a consumption, an update's target or a substituted `writes` entry there
is refused. -/
def underEntry (tc : TypeCells Ty) (pr : Query Ty → Bool) (row : List RowEntry) (write : Bool) (l : Loc Ty) :
    Bool :=
  !l.known.hasDeref &&
    match l.root with
    | .refParam x => row.any (entryCovers tc pr x write l.known)
    | .constant _ => !write
    | _ => true

/-- `underEntry`, where a read of the word `cap` also lies under an entry over
the `len` of the same storage. This holds of every access `rowsCover` accepts,
whatever the storage; `rowsCover` itself takes an entry over `len` for the word
`cap` of segmented storage only (`accessUnderRow`). -/
def underRow (tc : TypeCells Ty) (pr : Query Ty → Bool) (row : List RowEntry) (write : Bool) (l : Loc Ty) :
    Bool :=
  !l.known.hasDeref &&
    match l.root with
    | .refParam x =>
      (!write && l.known.lengthBeside.any fun p => row.any (entryCovers tc pr x false p)) ||
        row.any (entryCovers tc pr x write l.known)
    | .constant _ => !write
    | _ => true

/-- An entry over a location at a reference parameter, or over the length
beside the word it reads. -/
theorem underRow_param {tc : TypeCells Ty} {pr : Query Ty → Bool} {row : List RowEntry} {write : Bool} {l : Loc Ty}
    {x : String} (h : underRow tc pr row write l = true) (root : l.root = .refParam x) :
    (∃ e ∈ row, entryCovers tc pr x write l.known e = true) ∨
      write = false ∧ ∃ p, l.known.lengthBeside = some p ∧ ∃ e ∈ row, entryCovers tc pr x false p e = true := by
  unfold underRow at h
  have h := (Bool.and_eq_true_iff.mp h).2
  rw [root] at h
  rcases Bool.or_eq_true_iff.mp h with beside | own
  · obtain ⟨read, beside⟩ := Bool.and_eq_true_iff.mp beside
    cases hp : l.known.lengthBeside with
    | none => rw [hp] at beside; cases beside
    | some p =>
      rw [hp] at beside
      exact .inr ⟨(Bool.not_eq_true' _).mp read, p, rfl, List.any_eq_true.mp beside⟩
  · exact .inl (List.any_eq_true.mp own)

/-- An entry over a written location at a reference parameter. -/
theorem underRow_write {tc : TypeCells Ty} {pr : Query Ty → Bool} {row : List RowEntry} {l : Loc Ty} {x : String}
    (h : underRow tc pr row true l = true) (root : l.root = .refParam x) :
    ∃ e ∈ row, entryCovers tc pr x true l.known e = true :=
  (underRow_param h root).resolve_right fun read => Bool.noConfusion read.1

/-- A resolved location at a reference parameter is under the row where an
entry covers it, or, for a read, covers the length beside it. -/
theorem underRow_of {tc : TypeCells Ty} {pr : Query Ty → Bool} {row : List RowEntry} {write : Bool} {l : Loc Ty}
    {x : String} (resolved : l.known.hasDeref = false) (root : l.root = .refParam x)
    (h : (∃ e ∈ row, entryCovers tc pr x write l.known e = true) ∨
      write = false ∧ ∃ p, l.known.lengthBeside = some p ∧ ∃ e ∈ row, entryCovers tc pr x false p e = true) :
    underRow tc pr row write l = true := by
  unfold underRow
  rw [resolved, root, Bool.not_false, Bool.true_and]
  refine Bool.or_eq_true_iff.mpr ?_
  rcases h with own | ⟨rfl, p, hp, beside⟩
  · exact .inr (List.any_eq_true.mpr own)
  · refine .inl (Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩)
    rw [hp]
    exact List.any_eq_true.mpr beside

/-- A resolved location at a reference parameter is under an entry that covers
it. -/
theorem underEntry_of {tc : TypeCells Ty} {pr : Query Ty → Bool} {row : List RowEntry} {write : Bool} {l : Loc Ty}
    {x : String} (resolved : l.known.hasDeref = false) (root : l.root = .refParam x)
    (h : ∃ e ∈ row, entryCovers tc pr x write l.known e = true) : underEntry tc pr row write l = true := by
  unfold underEntry
  rw [resolved, root, Bool.not_false, Bool.true_and]
  exact List.any_eq_true.mpr h

theorem underRow_of_entry {tc : TypeCells Ty} {pr : Query Ty → Bool} {row : List RowEntry} {write : Bool}
    {l : Loc Ty} (h : underEntry tc pr row write l = true) : underRow tc pr row write l = true := by
  unfold underEntry at h
  obtain ⟨resolved, h⟩ := Bool.and_eq_true_iff.mp h
  cases root : l.root with
  | refParam x =>
    rw [root] at h
    exact underRow_of ((Bool.not_eq_true' _).mp resolved) root (.inl (List.any_eq_true.mp h))
  | constant c =>
    rw [root] at h
    unfold underRow
    rw [resolved, root]
    exact h
  | binding y => unfold underRow; rw [resolved, root]; rfl
  | state y => unfold underRow; rw [resolved, root]; rfl

/-- Whether an access is of the word `cap` of segmented storage. The word holds
the run's element total. Forming `&s^.all` reads it (`StepR.positionWords`), and
the specification counts that read as one of the run's `len` [REF-4], which is itself
the number of segments. The word `cap` of any other storage is its capacity,
which no read of `len` stands for. -/
def SAccess.ofTotal (c : Ctx Ty) (a : SAccess Ty) : Bool :=
  a.place.any fun p => p.lengthBeside.isSome &&
    (c.body.placeTy c.tc { p with steps := p.steps.dropLast }).any c.tc.segmented

/-- Whether each location of an access lies under an entry of the row
(`underEntry`), or, for a read of a run's element total (`SAccess.ofTotal`),
under one over the run's `len` [EFF-2]. -/
def accessUnderRow (c : Ctx Ty) (row : List RowEntry) (a : SAccess Ty) : Bool :=
  a.locs.all fun l => underEntry c.tc c.proves row (a.kind != .read) l ||
    (a.ofTotal c && underRow c.tc c.proves row (a.kind != .read) l)

theorem accessUnderRow_loc {c : Ctx Ty} {row : List RowEntry} {a : SAccess Ty} (h : accessUnderRow c row a = true)
    {l : Loc Ty} (hl : l ∈ a.locs) : underRow c.tc c.proves row (a.kind != .read) l = true := by
  unfold accessUnderRow at h
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h l hl) with own | total
  · exact underRow_of_entry own
  · exact (Bool.and_eq_true_iff.mp total).2

/-- No place `p` reaches lies strictly above an element whose length `q` takes
of what a reference parameter was passed. That length lies beside the
elements of a map (`Layout.lengths`), so the comparison of the two paths alone
does not say so. It excludes no accepted program: the only place above an
element and apart from its length is the part of a storage that holds the
elements, which has no type. -/
def clearOfLength (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (p q : RPlace Ty) : Bool :=
  match rootSel st act q.root, q.steps with
  | some (.elems _ es), .measure _ :: _ =>
    (concretize tc val st act p).all fun x => x.reach.all fun w => es.all fun z => !machineRel.properPrefix w z
  | _, _ => true

/-- The paths behind an answer must themselves select, including a
range's base when its element list is empty, and neither may reach above
elements whose length the other takes (`clearOfLength`). -/
def coveringPathsApart (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId)
    (p q : RPlace Ty) : Bool :=
  (concretize tc val st act p).isSome && (concretize tc val st act q).isSome &&
    (Query.apart p q).holds tc val st act &&
    (clearOfLength tc val st act p q && clearOfLength tc val st act q p)

/-- The caller compared the two covering entries [EFF-5]. For a constant
the written entry must be separate from the constant [CONST-2]. A reference
parameter of the body beside the state one of its atomic statements opens
needs no comparison and no row entry: no reference parameter names a state a
statement of the function opens [OWN-7, WAIT-1]. That is a fact of the run and
no part of a realized step (`parameterStateApart`). L4's
`RowStep` stops before positions and window parts. L6's `comparedCovers`
also includes contract reads and finer paths, so `apartGround_of_views`
takes that the row alone holds the two places apart (`RowAloneSeparates`,
#2018) and what the store owes to the covering entries (`CutEntriesApart`,
#2018 and #814). -/
def apartGround (tc : TypeCells Ty) (pr : Query Ty → Bool) (b : Body Ty)
    (val : Valuation) (st : Store) (act : ActId) (p q : RPlace Ty) : Bool :=
  let row := b.row
  let besideConst := fun x r c => row.any fun e =>
    entryCovers tc pr x true r e && coveringPathsApart tc val st act e.path.place ⟨.constant c, []⟩
  !p.hasDeref && !q.hasDeref &&
    match p.root, q.root with
    | .refParam x, .refParam y =>
      x != y && row.any fun e => entryCovers tc pr x false p e &&
        row.any fun f => entryCovers tc pr y false q f &&
          (e.cat == .writes || f.cat == .writes) && coveringPathsApart tc val st act e.path.place f.path.place
    | .refParam x, .constant c => besideConst x p c
    | .constant c, .refParam y => besideConst y q c
    | .refParam x, .state s | .state s, .refParam x => b.isRefParam x && b.atomicBinders.contains s
    | .state s, .state u => b.atomicBinders.contains s && b.atomicBinders.contains u && b.decl? s != b.decl? u
    | _, _ => false

/-- Whether a written path is structural: its place's declared type has
parts. A write there asks REF-2's prefix questions of the references into the
place, and a write to a primitive asks none (`writeEffect`). A path without a
type counts as structural. -/
def Body.structural (b : Body Ty) (tc : TypeCells Ty) (p : RPlace Ty) : Bool :=
  !((b.placeTy tc p).map tc.primitive).getD false

/-- A body with only the structural entries of its row. -/
def Body.structuralRow (b : Body Ty) (tc : TypeCells Ty) : Body Ty :=
  { b with row := b.row.filter fun e => b.structural tc e.path.place }

/-- Whether each structural written path of a program lies under a structural
`writes` entry of the row, wherever it resolves: the place of a write or a
consumption a node makes, a callee's substituted `writes` entry, an atomic
update's target and the window of an end take. The take consumes the window's
last slot and writes its length, whose types can both be primitive, and it
ends the references to the slot. A primitive has no parts [TYPE-12], so an entry at one
covers no structural path of the source: the check excludes no accepted
program. It rules out a table that types a resolved location otherwise than
the path it resolves. -/
def structuralWritesCovered (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) :
    Bool :=
  programEvsAll tc pr prog fun _ b c st e =>
    let under := fun (p : RPlace Ty) (ls : List (Loc Ty)) =>
      !b.structural tc p || ls.all (underRow c.tc c.proves (b.structuralRow tc).row true)
    (evAccesses oneRead c st 0 e).all (fun acc =>
      acc.kind == .read || (acc.place.map fun p => under p acc.locs).getD true) &&
    (match e.calledRow prog with
     | some (sub, _) => sub.all fun (_, k, p) => k != .writes || under p (resolve st p)
     | none => true) &&
    (match e with
     | .update p .. | .pop p _ => under p (resolve st p)
     | _ => true)

/-- The reads an atomic statement's guard makes at the statement's point, in
order: for each place it reads, those that resolve it, then its own, in the
state in which the statement's binding names the object's state [SHARE-2].
They are accesses of the statement and none of the row that begins it, so
`evAccesses` leaves them out. -/
def Ev.guardAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) : Ev Ty → List (SAccess Ty)
  | .atomicBegin x h g =>
    let inside := (evStep c st (.atomicBegin x h g)).1
    g.guard.flatMap fun p => resolveAccesses kw c inside p ++ valueRead kw c inside p
  | _ => []

/-- Whether every function's effect row covers what its body reaches through
its reference parameters [EFF-1, EFF-2]: every access a node makes there, a
write or a consumption under a `writes` entry; every entry of a callee's row,
substituted at the call, the callee's `writes` under a `writes` entry; an
atomic update's target, which its commit writes, under a `writes` entry; and
each read of an atomic statement's guard (`Ev.guardAccesses`), of which those
at its object's state need no entry [SHARE-2]. Also whether a structural
`writes` entry covers each of those writes at a structural path, and the
window of an end take, whose own accesses are only at its slot and its length
(`structuralWritesCovered`).
Each path or cover anchor must be resolved in the state before its event
[REF-1]. Where chapter 9's view describes the same program (`ViewsAgree`),
`rowsCover_of_views` derives this premise of `RealizesProgram` from part L6's
`eff1Check` and `eff2Check`, CONST-2's judgment and, for the last part, the
types of written places (`writtenStructural`). -/
def rowsCover (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  structuralWritesCovered tc pr prog && programEvsAll tc pr prog fun _ b c st e =>
    -- A node's temporaries are bindings, which no row covers, so their index does not matter.
    (evAccesses oneRead c st 0 e).all (accessUnderRow c b.row) &&
    (match e.calledRow prog with
     | some (sub, _) => sub.all fun (_, k, p) => (resolve st p).all (underEntry c.tc c.proves b.row (k == .writes))
     | none => true) &&
    (match e with
     | .update p .. => (resolve st p).all (underRow c.tc c.proves b.row true)
     | .atomicBegin x h g =>
       (Ev.guardAccesses oneRead c st (.atomicBegin x h g)).all (accessUnderRow c b.row)
     | _ => true)

/-- Whether every call and atomic update records as its written paths
exactly its callee's `writes` entries, substituted at the call [EFF-5]: the
paths the callee may write through its arguments, which the call's judgment
reads in place of the callee's body. It is a premise of `RealizesProgram`. No
judgment of chapter 9 speaks of the paths chapter 7's view records, so it is a
clause of `viewsAgree`, which the reading of a program proves (#762). -/
def writesFromRows (prog : OwnProgram Ty) : Bool :=
  prog.all fun b => b.nodes.all fun node => node.evs.all fun e =>
    match e.calledRow prog with
    | some (sub, ws) =>
      let want := sub.filterMap fun (_, k, p) => if k == .writes then some p else none
      ws.all (want.contains ·) && want.all (ws.contains ·)
    | none => true

/-- An update whose first argument copies its target compares that read
with every substituted write [EFF-5, OP-12]. A consumption already compares
the whole argument places in `argumentsApart`. -/
def copyTargetApart (c : Ctx Ty) (st : AState Ty) (e : Ev Ty)
    (sub : List (Nat × RowCat × RPlace Ty)) : Bool :=
  match e with
  | .update p .. =>
    targetConsumed c p ||
      (resolve st p).all fun l => sub.all fun (_, k, q) =>
        k != .writes || (resolve st q).all fun r => !overlapsLoc c.tc c.proves l r
  | _ => true

/-- The places of a call's or an update's reference arguments. -/
def Ev.refArgs : Ev Ty → List (RPlace Ty)
  | .call _ args .. | .update _ _ args _ => args.filterMap fun
    | .ref p => some p
    | .own _ => none
  | _ => []

/-- Whether each key set a reference argument depends on, and each handle it
reaches a frozen value through, is apart, by the one
overlap judgment [OWN-7] in the state before the event, from every place the
substituted row writes and every argument the call consumes, the argument's
own effects included [EFF-5, PRE-1]. An entry an argument reaches may hold the
set that selects it. Of an argument the row names, the comparison of the row's
entries already keeps the handle, a prefix of its path, apart. Of one the row
does not name, EFF-5 compares nothing, and this is a limit of what is proved
(`handlesKept`): the callee holds the argument's reference as valid. -/
def argSetsApart (c : Ctx Ty) (st : AState Ty) (e : Ev Ty)
    (sub : List (Nat × RowCat × RPlace Ty)) : Bool :=
  let ends := (sub.filterMap fun (_, k, p) => if k == .writes then some p else none) ++
    (e.argPlaces c).filterMap fun (k, p) => if k then some p else none
  e.refArgs.all fun q => (supportsOf st q).all fun k =>
    ends.all fun p => (resolve st p).all fun l => !overlapsLoc c.tc c.proves l k

/-- Whether every call and atomic update keeps each `writes` entry of its
callee's row apart from every entry of another reference parameter, each
substituted at the call, by the one overlap judgment [OWN-7] in the state
before the event [EFF-5], including the first argument of a copying update
(`copyTargetApart`), and keeps each key set and handle a reference argument depends on
apart from every write and consumption of the call (`argSetsApart`). Two
places rooted at two reference parameters of the caller
are apart where the caller's state answers that they are (`Query.apart`).
It is a premise of `RealizesProgram`. Where chapter 9's view describes the same
program (`ViewsAgree`), it follows from EFF-5's judgment (part L6's
`eff5Check`) within `coarseCallsOk` (`refArgs_of_views`). -/
def refArgsApart (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  programEvsAll tc pr prog fun _ _ c st e =>
    match e.calledRow prog with
    | some (sub, _) =>
      argSetsApart c st e sub && copyTargetApart c st e sub &&
        sub.all fun (i, k, p) => k != .writes || sub.all fun (i', _, q) => i == i' ||
          (resolve st p).all fun l => (resolve st q).all fun m => !overlapsLoc c.tc c.proves l m
    | none => true

/-- The state before a node's last event. -/
def stateBeforeLast (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : AState Ty :=
  evs.dropLast.foldl (fun s e => (evStep c s e).1) st

/-- A static parameter root names the reference passed on entry even when
the parameter has been rebound. Its descriptor words, like those of other
roots, come from the store at formation [REF-1]. -/
def formationStore (entry now : Store) (act : ActId) : SRoot → Store
  | .refParam x =>
    let r := Root.binding act (entryName x)
    now.setRoot r (entry.root? r)
  | _ => now

/-- Whether an access is of the whole word of a one-word cell. -/
def Access.atWord (a : Access) : Bool :=
  match a.place with
  | ⟨.word _, []⟩ => true
  | _ => false

/-- The concrete access realizes one static access: a marked take at the
control's sole destination [OP-12], and the place a location selects, with its subscript
bounds, in the store `now` the step's accesses before it leave, as the step
makes the access [EXEC-5]; a reference parameter's root is the target the
store `entry` the step starts from holds, as at a formation
(`formationStore`). A write or a take lands in storage a write may reach
(`Loc.stored`). The access of a cell's word is at a whole word and is a claim
exactly where its event claims [SHARE-3]; which cell's it is, `accessHeld`
says. -/
def accessMatches (tc : TypeCells Ty) (val : Valuation) (entry now : Store) (act : ActId)
    (dests : List Place) (a : Access) (s : SAccess Ty) : Bool :=
  a.kind == s.kind && a.updateTarget == s.updateTarget && (!a.updateTarget || dests == [a.place]) &&
    match s.subject with
    | some (.word _ claim) =>
      s.locs.isEmpty && a.claim == claim && a.kind == (if claim then .write else .read) && a.atWord
    | _ => s.locs.any (fun l =>
      concretizesB tc val (formationStore entry now act l.known.root) act l a.place &&
        (l.boundedAt tc val (formationStore entry now act l.known.root) act &&
          (a.kind == .read || l.stored tc val (formationStore entry now act l.known.root) act a.place)))

/-- An access of a cell's whole word is at that word. -/
theorem Access.word_of {a : Access} (h : a.atWord = true) : ∃ o, a.place = ⟨.word o, []⟩ := by
  unfold Access.atWord at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h

/-- An access at another root than a cell's word is not of a word. -/
theorem Access.off_word {a : Access} (h : ∀ o, a.place.root ≠ .word o) : a.atWord = false :=
  Bool.eq_false_iff.mpr fun word => by
    obtain ⟨o, eq⟩ := Access.word_of word
    exact h o (by rw [eq])

/-- An access at a place inside a root is not of a word. -/
theorem Access.off_below {a : Access} (h : a.place.path ≠ []) : a.atWord = false :=
  Bool.eq_false_iff.mpr fun word => by
    obtain ⟨o, eq⟩ := Access.word_of word
    exact h (by rw [eq])

/-- An access in a binding is not of a word. -/
theorem Access.off_binding {a : Access} {act : ActId} {x : String} (h : a.place.root = .binding act x) :
    a.atWord = false :=
  Access.off_word fun o eq => by
    rw [h] at eq
    cases eq

omit [DecidableEq Ty] in
/-- An access that realizes one of a cell's word is at the word, and it writes
exactly where it claims. -/
theorem matched_word {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {a : Access} {s : SAccess Ty} (h : accessMatches tc val entry now act dests a s = true) (word : s.isWord = true) :
    s.locs = [] ∧ a.atWord = true ∧ a.kind = (if a.claim then .write else .read) := by
  unfold SAccess.isWord at word
  split at word
  · rename_i handle claim eq
    simp only [accessMatches, eq, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨_, ⟨⟨none_, rfl⟩, kind⟩, at_⟩ := h
    exact ⟨none_, at_, kind⟩
  · cases word

omit [DecidableEq Ty] in
/-- An access that realizes one of storage is at a place one of its locations
selects. -/
theorem matched_storage {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {a : Access} {s : SAccess Ty} (h : accessMatches tc val entry now act dests a s = true) (plain : s.isWord = false) :
    s.locs.any (fun l =>
      concretizesB tc val (formationStore entry now act l.known.root) act l a.place &&
        (l.boundedAt tc val (formationStore entry now act l.known.root) act &&
          (a.kind == .read || l.stored tc val (formationStore entry now act l.known.root) act a.place))) = true := by
  have last := (Bool.and_eq_true_iff.mp h).2
  unfold SAccess.isWord at plain
  split at last
  · rename_i eq
    simp [eq] at plain
  · exact last

omit [DecidableEq Ty] in
/-- An access realizes one of a cell's word, at the word and at no location,
or one of storage, at a place one of its locations selects. -/
theorem matched_cases {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {a : Access} {s : SAccess Ty} (h : accessMatches tc val entry now act dests a s = true) :
    (s.isWord = true ∧ s.locs = [] ∧ a.atWord = true ∧ a.kind = (if a.claim then .write else .read)) ∨
      (s.isWord = false ∧ s.locs.any (fun l =>
        concretizesB tc val (formationStore entry now act l.known.root) act l a.place &&
          (l.boundedAt tc val (formationStore entry now act l.known.root) act &&
            (a.kind == .read || l.stored tc val (formationStore entry now act l.known.root) act a.place))) = true) := by
  cases word : s.isWord
  · exact .inr ⟨rfl, matched_storage h word⟩
  · exact .inl ⟨rfl, matched_word h word⟩

omit [DecidableEq Ty] in
/-- An access that realizes one with a location realizes one of storage. -/
theorem matched_plain {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {a : Access} {s : SAccess Ty} (h : accessMatches tc val entry now act dests a s = true) (some_ : s.locs ≠ []) :
    s.isWord = false :=
  Bool.eq_false_iff.mpr fun word => some_ (matched_word h word).1

omit [DecidableEq Ty] in
/-- A consumption realizes an access of storage. -/
theorem matched_consume {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {a : Access} {s : SAccess Ty} (h : accessMatches tc val entry now act dests a s = true) (kind : a.kind = .consume) :
    s.isWord = false :=
  Bool.eq_false_iff.mpr fun word => by
    have made := (matched_word h word).2.2
    rw [kind] at made
    split at made <;> cases made

omit [DecidableEq Ty] in
/-- An access that is not of a cell's whole word realizes one of storage. -/
theorem matched_off {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {a : Access} {s : SAccess Ty} (h : accessMatches tc val entry now act dests a s = true)
    (off : a.atWord = false) : s.isWord = false :=
  Bool.eq_false_iff.mpr fun word => by
    have at_ := (matched_word h word).2.1
    rw [off] at at_
    cases at_

omit [DecidableEq Ty] in
/-- An access has the kind and the update mark of the one it realizes. -/
theorem matched_kind {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {a : Access} {s : SAccess Ty} (h : accessMatches tc val entry now act dests a s = true) :
    a.kind = s.kind ∧ a.updateTarget = s.updateTarget := by
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  simpa only [Bool.and_eq_true, beq_iff_eq] using first

/-- Whether the machine's accesses of a step are, in order, the node's: of
the same kind and update mark, a marked access at the pending destination
[OP-12], at a place one of the node's locations selects in the store before
that access (`before`, by the number of accesses before it). On the exact
path or cover anchor, `Loc.boundedAt` checks each subscript below its
base's `len` and each range's end at most it [OP-4, REF-4]. -/
def accessesMatch (tc : TypeCells Ty) (val : Valuation) (entry : Store) (before : Nat → Option Store)
    (act : ActId) (dests : List Place) : List Access → List (SAccess Ty) → Bool
  | [], [] => true
  | a :: as, s :: ss =>
    (before 0).any (fun now => accessMatches tc val entry now act dests a s) &&
      accessesMatch tc val entry (fun n => before (n + 1)) act dests as ss
  | _, _ => false

/-- A check that holds of what an option holds holds of something it holds:
of a store `before` gives, for an access (`accessesMatch`). -/
theorem any_witness {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => simp [Option.any] at h
  | some x => exact ⟨x, rfl, h⟩

/-- Whether the releases a scope exit carries are, in order, the node's: at
a place the node's location selects, each with the walk of the location's
type on the value it holds. -/
def releasesMatch (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) :
    List (Loc Ty × Ty) → List (Place × (Owned → List ObjId)) → Bool
  | [], [] => true
  | (l, t) :: ls, (q, w) :: rs =>
    concretizesB tc val st act l q &&
      (match st.get? q with
       | some (.owned v) => w v == releaseWalk tc t v
       | _ => true) &&
      releasesMatch tc val st act ls rs
  | _, _ => false

/-- The ownership declaration and the exact point of a linked definition.
Only its entry can carry a creation of a declared kind and content type. -/
structure SuppliedPoint (Ty : Type) where
  fn : Nat
  instanceIndex : Nat
  entry : Bool
  creation : Option (String × Ty) := none

/-- Where the points of a code stand in a program's bodies, with what no body
declares: the types of the bindings of the entry's caller that the start holds
(`EntryStart.caller`), by name, and of the states of the objects that exist
before the entry starts, by number [PROG-3]. -/
structure NodeMap (P Ty : Type) where
  node : P → Option (Nat × Nat)
  supplied : P → Option (SuppliedPoint Ty) := fun _ => none
  /-- A member's empty return runs no statement. Its state is the input
  of the statement following the member, even while its callee runs. -/
  memberEnd : P → Option (Nat × Nat) := fun _ => none
  caller : String → Option Ty := fun _ => none
  object : Nat → Option Ty := fun _ => none

instance {P Ty : Type} : CoeFun (NodeMap P Ty) fun _ => P → Option (Nat × Nat) := ⟨NodeMap.node⟩

/-- The declaration of an activation. A definition's private continuation
has the same declaration as its entry, without a source node at either. -/
def NodeMap.functionAt {P Ty : Type} (points : NodeMap P Ty) (p : P) : Option Nat :=
  match points.node p with
  | some (fn, _) => some fn
  | none => (points.supplied p).map (·.fn)

/-- An entering edge needs the first point of its declaration. A source
node and a supplied mark at the same point would give conflicting origins. -/
def NodeMap.entryFunction {P Ty : Type} (points : NodeMap P Ty) (p : P) : Option Nat :=
  match points.node p, points.supplied p with
  | some (fn, 0), none => some fn
  | none, some a => if a.entry then some a.fn else none
  | _, _ => none

omit [DecidableEq Ty] in
theorem NodeMap.entryFunction_source {P : Type} {points : NodeMap P Ty} {p : P} {fn actual : Nat}
    (source : points p = some (fn, 0)) (entry : points.entryFunction p = some actual) :
    fn = actual := by
  unfold NodeMap.entryFunction at entry
  rw [source] at entry
  cases mark : points.supplied p with
  | none => rw [mark] at entry; exact Option.some.inj entry
  | some a => rw [mark] at entry; cases entry

/-- A map of the points alone, for an entry that receives nothing. -/
instance {P Ty : Type} : Coe (P → Option (Nat × Nat)) (NodeMap P Ty) := ⟨fun f => { node := f }⟩

/-- The node whose input describes the bindings at this point. Only a
member's end has a state but executes no node. -/
def NodeMap.stateNode {P Ty : Type} (nodes : NodeMap P Ty) (pt : P) : Option (Nat × Nat) :=
  nodes pt <|> nodes.memberEnd pt

/-- The points a control goes on at in the same activation: each `next` and
`resume`. A call, a start and a self-tail transfer also name an entry, which
`NodeRealized` ties to the callee's (`Realization.entry`), and an overlapped
run its members' entries (`memberEntries`); a return and the end of the
execution go on nowhere. Each constructor of `Control` has its case, so a
new one does not build without one. -/
def Control.continuations {P : Type} : Control P → List P
  | .goto next => [next]
  | .call _ _ _ resume => [resume]
  | .ret _ => []
  | .tail _ _ _ => []
  | .start _ _ _ next _ => [next]
  | .join next => [next]
  | .joinOne _ next => [next]
  | .overlap _ _ next => [next]
  | .create _ _ _ _ next => [next]
  | .share _ _ next => [next]
  | .close _ _ next => [next]
  | .scopeExit _ _ next => [next]
  | .atomicBegin _ _ next => [next]
  | .atomicEnd next => [next]
  | .host _ _ _ _ _ next => [next]
  | .input _ next => [next]
  | .endExecution _ _ _ _ => []

/-- Whether places are pairwise distinct. -/
def distinctPlaces : List Place → Bool
  | [] => true
  | e :: es => !es.contains e && distinctPlaces es

/-- Whether a root's entry holds no range reference, or one whose elements
are distinct slots of its base. -/
def rangeHeldOk : Root × Held → Bool
  | (_, .range b es _) => es.all (fun e => e == b.below [Layout.slots, e.path.getLastD 0]) && distinctPlaces es
  | _ => true

/-- Whether two held values are the same reference: the same targets and
range base and key sets. -/
def Held.sameRef (a b : Held) : Bool :=
  a.selectors == b.selectors && a.targets.isSome && a.targets == b.targets && a.base == b.base

theorem Held.sameRef_eq {v w : Held} (h : v.sameRef w = true) :
    v = w ∧ v.targets.isSome = true := by
  cases v <;> cases w <;> simp [Held.sameRef, Held.targets, Held.base, Held.selectors] at h ⊢ <;> grind

namespace MemberControl

variable {P : Type} [PointReading P]

/-- An edge of the launching body. A call that ends a loop's body can
return to the head on the last edge of a group. -/
def follows (b : Body Ty) (fn : Nat) (nodes : NodeMap P Ty) (prev : Node Ty) (pt : P) : Bool :=
  (nodes.memberEnd pt).isNone && (nodes pt).any fun (g, j) =>
    g == fn && decide (j < b.nodes.length) && (prev.succ.contains j || prev.back == some j)

/-- Private names point to whole bindings. A declared reference must
match its own holder in the store, including its base and selecting keys. -/
def arguments (store : Store) (b : Body Ty) (starter : ActId) (args : List (String × Held)) : Bool :=
  decide (args.map Prod.fst).Nodup && args.all fun (x, h) =>
    if b.isRef x then
      rangeHeldOk (.binding starter x, h) &&
        (store.root? (.binding starter x)).any (fun old => h.sameRef old)
    else
      (b.decl? x).isNone && match h with
      | .ref ⟨.binding a y, []⟩ [] => a == starter && (b.decl? y).isSome
      | _ => false

/-- The member's statement calls a function and binds no result. -/
def callNode (node : Node Ty) : Bool :=
  match node.evs.getLast? with
  | some (.call _ _ _ [] false) => true
  | _ => false

/-- Follow the source edges from the launch through the call nodes to
`next`. Both scheduling choices give member number `k` the same activation
(`inOrderMembers`, `startMembers`). Each call reads the starter's bindings. -/
def chain (store : Store) (b : Body Ty) (fn : Nat) (nodes : NodeMap P Ty) (starter : Frame P) (next : P) :
    Node Ty → Nat → List (P × List (String × Held)) → Bool
  | prev, _, [] =>
    follows b fn nodes prev next && ({ starter with point := next } : Frame P).readAct == starter.act
  | prev, k, (pt, args) :: rest =>
    let child := starter.origin ++ [k]
    let member : Frame P := { point := pt, origin := child, act := (child, 0) }
    follows b fn nodes prev pt && member.readAct == starter.act && arguments store b starter.act args &&
      match (nodes pt).bind (fun p => b.nodes[p.2]?) with
      | some node => callNode node && chain store b fn nodes starter next node (k + 1) rest
      | none => false

/-- A launch only changes control. Its successor is the first member. No
member's node is a loop head, which a run reaches only by an edge of its
loop: the symbols the launch leaves are those the first member finds. -/
def launch (store : Store) (b : Body Ty) (fn : Nat) (nodes : NodeMap P Ty) (starter : Frame P) (started : Nat)
    (node : Node Ty) (members : List (P × List (String × Held))) (next : P) : Bool :=
  starter.readAct == starter.act &&
    (node.evs.isEmpty && members.all fun (pt, _) => !(nodes pt).any fun p => (heads b).contains p.2) &&
    !members.isEmpty &&
    chain store b fn nodes starter next node started members

/-- The point where a member returns and the frame it exposes describe
the same state of the same activation. The return itself has no node. -/
def resumes (nodes : NodeMap P Ty) (member below : Frame P) : Bool :=
  (nodes member.point).isNone && member.act != member.readAct && member.readAct == below.readAct &&
    (nodes.memberEnd member.point).any fun p => nodes below.point == some p && (nodes.memberEnd below.point).isNone

/-- A member ends without executing an event or returning a value. -/
def ends (nodes : NodeMap P Ty) (member below : Frame P) (row : Row P) : Bool :=
  match row with
  | .finish (.ret []) => resumes nodes member below
  | _ => false

/-- The control as seen by the single frame of the launching activation.
The machine executes the original row. The ownership check uses the edge to
the first member and, for each call, the successor exposed by its return. -/
def read (store : Store) (b : Body Ty) (fn : Nat) (nodes : NodeMap P Ty) (f : Frame P) (rest : List (Frame P))
    (started : Nat) (node : Node Ty) (ctl : Control P) : Option (Control P) :=
  match ctl with
  | .overlap ms _ next =>
    match ms with
    | [] => none
    | (pt, _) :: _ => if launch store b fn nodes f started node ms next then some (.goto pt) else none
  | _ =>
    if f.readAct == f.act then some ctl else
    match ctl, rest with
    | .call entry args [] resume, below :: _ =>
      let returning := { f with point := resume }
      if returning.readAct == f.readAct && resumes nodes returning below then
        some (.call entry args [] below.point)
      else none
    | _, _ => none

end MemberControl

section
variable {P : Type} [PointReading P]

/-- Frame `f` above frames already read. A member takes the place of the
frame of the activation it is a statement of, at its own point or, where it has
ended, at the point of the frame its return exposes. -/
def readOver (n : NodeMap P Ty) (f : Frame P) : List (Frame P) → List (Frame P)
  | [] => [f]
  | g :: rest =>
    if f.act != f.readAct && f.readAct == g.act then
      { g with point := if (n.memberEnd f.point).isSome then g.point else f.point, origin := f.origin } :: rest
    else f :: g :: rest

/-- A strand's frames with its members read as statements of the activation
that reached their group: one frame for each activation, at the point whose
input state its bindings have. -/
def readFrames (n : NodeMap P Ty) (fs : List (Frame P)) : List (Frame P) := fs.foldr (readOver n) []

/-- The frames of a strand that speak for the activations they are read in:
of those read in one, the topmost. -/
def speakers (fs : List (Frame P)) : List (Frame P) :=
  fs.foldr (fun f gs =>
    match gs with
    | [] => [f]
    | g :: rest => if f.act != f.readAct && f.readAct == g.readAct then f :: rest else f :: g :: rest) []

/-- Entries of fresh activations interpret names in that activation. -/
def EntryReadsOwn : Control P → Prop
  | .call p .. | .tail p .. | .start p .. => ∀ a, PointReading.act p a = a
  | _ => True

/-- What a row makes of its control, as the frame of the activation it is read
in sees it (`MemberControl.read`). A row without a result has none. -/
def seenResult (b : Body Ty) (fn : Nat) (nodeOf : NodeMap P Ty) (f : Frame P)
    (rest : List (Frame P)) (started : Nat) (node : Node Ty) : RowResult P → Option (RowResult P)
  | .ok store evs ctl => (MemberControl.read store b fn nodeOf f rest started node ctl).map (.ok store evs)
  | .stuck why => some (.stuck why)

/-- The points a row of frame `f` goes on at read the activation the frame
does, and a function's entry reads its own. -/
def PointsStay (f : Frame P) : RowResult P → Prop
  | .ok _ _ ctl => EntryReadsOwn ctl ∧
      (f.readAct = f.act → ∀ p ∈ ctl.continuations, ({ f with point := p } : Frame P).readAct = f.act)
  | .stuck _ => True

end

/-- The type of a root of the entry's caller. -/
def NodeMap.callerTy {P Ty : Type} (nodeOf : NodeMap P Ty) : Root → Option Ty
  | .binding a x => if a = ([], 0) then nodeOf.caller x else none
  | _ => none

/-- The walk a start takes from the type of the resolved callee's one result
(`evTyped`). A bound start delivers its result to the starter [WAIT-3]. -/
def startResultWalk (tc : TypeCells Ty) (callee : Option (Body Ty)) (bound : Bool) :
    Option (Owned → List ObjId) :=
  if bound then none else (callee.bind (·.results.head?)).map (releaseWalk tc)

/-- A start must identify an entry even when no binding receives the
result [WAIT-3]. Compare the walk as a function at that declaration. -/
def StartWalkAgrees {P : Type} (tc : TypeCells Ty) (prog : OwnProgram Ty)
    (nodeOf : NodeMap P Ty) : Control P → Prop
  | .start entry _ dest _ walk =>
    ∃ fn, nodeOf.entryFunction entry = some fn ∧
      walk = startResultWalk tc prog[fn]? dest.isSome
  | _ => True

/-- Whether function `f` is the host function a host call names, which waits
or not as the call does [HOST-2, WAIT-2]. -/
def hostCallee (prog : OwnProgram Ty) (f : Nat) (name : String) (waits : Bool) : Bool :=
  (prog[f]?).any fun cb => cb.host == some ⟨name, waits⟩

/-- The control a node's events end with, going on at a successor of the
node or at the loop head its backedge returns to; a call binds the names
`Body.boundNames` gives and has one destination for each of its event's
bindings, and a return carries as many values as its node's returns. A starting call starts a strand at its callee's entry,
binding the callee's parameters and naming its binding, if any, as the place
the joined result goes to; a join of every started strand, or of the one
whose result goes to a binding, joins there [WAIT-3]. A creation makes an
object of the kind its binding's declared type gives, with a value that fits
that type's content and its walk [EXEC-2, SHARE-1]. A further handle names
the object the handle it reads names, and writes the handle to its binding
[EXEC-2]. An atomic statement begins on the object the handle it reads names,
with its binding holding the reference to that object's whole state, the path
the binding names [SHARE-2]; and its end completes it [SHARE-3]. A close
consumes its event's handle binding and names its result's as the receiver of
the state [EXEC-2, PRE-1]. A host call
ends a call or an update of a host function of its name that waits or not as
the call does (`hostCallee`), and writes its outcome to the call's binding or
to the update's target, as a call's return does [HOST-2, OP-12]; what it
passes and the places the host writes are `callArgsMatch`'s. The host makes an
outcome for every call that completes, so a call with no binding is refused.
An input goes to its event's binding [EXEC-7]. A host call that ends the
execution ends a call of a host function of its name that waits [HOST-2], and
names the call's binding, if any, though nothing is written there: the program
goes on to use that binding, and only this execution stops before it. An end
at an update is refused: an update's callee takes the target's value first
[OP-12], and `exit_now`, the one function that ends the execution (appendix
B), a reference. Each control but a scope
exit and a `goto` names the last event it ends; those two go on only after an
event that goes on (`Ev.goesOn`), and a `goto` only where no binding leaves scope, so a step cannot leave out the start, join, call,
return, creation, further handle, close or atomic begin or end its node ends with,
or the end of a scope. A self-tail transfer ends the node of a self-tail call,
and no other control does, since that node has no successor and no backedge
(`Body.edgesFormed`): it goes to the function's own entry, binds the names
`Body.boundNames` gives, and carries the releases of every scope it leaves,
which run before the activation it replaces ends [FN-10]; the arguments it
passes are `callArgsMatch`'s. -/
def controlMatches {P : Type} (c : Ctx Ty) (fn : Nat) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Valuation) (st0 : AState Ty) (evs : List (Ev Ty)) (store : Store) (act : ActId)
    (ctl : Control P) : Bool :=
  let next := fun (p : P) => match nodeOf p with
    | some (f, k) => f == fn && (((c.body.nodes[c.node]?).map fun nd => nd.succ.contains k || nd.back == some k).getD false)
    | none => false
  let handleNames := fun (o : ObjId) (h : RPlace Ty) =>
    (resolve (stateBeforeLast c st0 evs) h).any fun l =>
      match concretize c.tc val store act l.known with
      | some (.one q) => store.get? q == some (.owned (.handle o))
      | _ => false
  let (rels, ends) := nodeReleases c st0 evs
  match ctl with
  | .scopeExit es rs n =>
    es == ends && (releasesMatch c.tc val store act rels rs && evs.getLast?.all Ev.goesOn) &&
      next n
  | .call entry args dests resume =>
    let params := fun (f : Nat) => ((prog[f]?).map Body.boundNames).getD []
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.call f _ _ ds false) =>
       nodeOf entry == some (f, 0) && args.map (·.1) == params f &&
         dests == ds.map (Place.binding act) && next resume
     | some (.update p f _ _) =>
       nodeOf entry == some (f, 0) && args.map (·.1) == params f && next resume &&
         (match dests with
          | [q] => (resolve (stateBeforeLast c st0 evs) p).any fun l =>
              concretizesB c.tc val store act l q && l.stored c.tc val store act q
          | _ => false)
     | _ => false)
  | .ret r =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.ret ss _) => r.length == ss.length
     | _ => false)
  | .create k w v dest n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.share x _ t) =>
       (c.body.decl? x).any (fun d => (c.tc.object d.1).any (·.1 == k)) && w v == releaseWalk c.tc t v && fitsTy c.tc t v && dest == Place.binding act x && next n
     | _ => false)
  | .start entry args dest n walk =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.start f _ d) =>
       nodeOf entry == some (f, 0) &&
         (args.map (·.1) == ((prog[f]?).map Body.boundNames).getD [] &&
           walk.isSome == (startResultWalk c.tc prog[f]? d.isSome).isSome) &&
         dest == d.map (Place.binding act) && next n
     | _ => false)
  | .join n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some .join => next n
     | _ => false)
  | .joinOne dest n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.joinOne x) => dest == Place.binding act x && next n
     | _ => false)
  | .share o dest n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.handle x h) => dest == Place.binding act x && handleNames o h && next n
     | _ => false)
  | .close h d n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.close x y) => h == Place.binding act y && d == Place.binding act x && next n
     | _ => false)
  | .atomicBegin o hd n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.atomicBegin x h g) =>
       (store.root? (.binding act x) == some (.ref ⟨.state o, []⟩) && handleNames o h &&
         (g.beside.length == hd.beside.length && (g.beside.zip hd.beside).all fun ((y, q), i) =>
           store.root? (.binding act y) == some (.ref ⟨.state i, []⟩) && handleNames i q)) && next n
     | _ => false)
  | .atomicEnd n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.atomicEnd _) => next n
     | _ => false)
  | .input dest n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.input x _) => dest == Place.binding act x && next n
     | _ => false)
  | .endExecution name _ _ dest =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.call f _ _ ds false) => hostCallee prog f name true && dest.toList == ds.map (Place.binding act)
     | _ => false)
  | .host name _ waits dest _ n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.call f _ _ [x] false) =>
       hostCallee prog f name waits && dest == Place.binding act x && next n
     | some (.update p f _ _) =>
       hostCallee prog f name waits && next n &&
         (resolve (stateBeforeLast c st0 evs) p).any fun l =>
           concretizesB c.tc val store act l dest && l.stored c.tc val store act dest
     | _ => false)
  | .goto n =>
    rels.isEmpty && ((evs.getLast?.all Ev.goesOn && ends.isEmpty) && next n)
  | .tail entry args rel =>
    releasesMatch c.tc val store act rels rel &&
    (match evs.getLast? with
     | some (.scopeExit _) =>
       evs.any Ev.isTailCall && (nodeOf entry == some (fn, 0) && args.map (·.1) == c.body.boundNames)
     | _ => false)
  | _ => false

/-- Whether a reference with targets `ts` and range base `base` is one that a
location selects in a store: the place or range a path selects, allowing a
held page's original prefix, or places under a cover's anchor, with a range's base under the
anchor too or, where the anchor is itself a range, that range's base, which a
range formed again below the anchor's elements keeps (`selStep`). -/
def locSelects (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty)
    (ts : List Place) (base : Option RunBase) : Bool :=
  match l with
  | .path p =>
    match concretize tc val st act p with
    | some walk => walk.matchesCapture p.steps ts base
    | none => false
  | .cover a _ _ _ =>
    ts.all (concretizesB tc val st act l) &&
      (match base with
       | some b =>
         concretizesB tc val st act l b ||
           (match concretize tc val st act a with
            | some (.elems b' _) => b'.toPlace == b.toPlace && b'.keyed == b.keyed
            | _ => false)
       | none => true)

/-- Whether a reference with targets `ts` and range base `base` is one that a
location selects in a store (`locSelects`), with its known prefix bounded
there (`Loc.boundedAt`) [OP-4, REF-4]. A ring can map an offset past its
capacity to the same slot as an offset below it, so the places alone do
not establish the bound. A segment checks its index against the count
and its extent against the element total. -/
def locHolds (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty)
    (ts : List Place) (base : Option RunBase) : Bool :=
  locSelects tc val st act l ts base && l.boundedAt tc val st act

/-- The locations of the last of a node's events that binds reference
variable `x`, in the state just after it. -/
def boundTargets (c : Ctx Ty) (x : String) : AState Ty → List (Ev Ty) → Option (List (Loc Ty))
  | _, [] => none
  | st, e :: es =>
    let st' := (evStep c st e).1
    match boundTargets c x st' es with
    | some ls => some ls
    | none => if e.boundRefs.contains x then (st'.holders.find? (·.name == x)).map (·.targets) else none

/-- The first self-tail call among a node's events, with the state before it. -/
def tailCallArgs (c : Ctx Ty) : AState Ty → List (Ev Ty) → Option (AState Ty × List (Arg Ty))
  | _, [] => none
  | st, .call _ args _ _ true :: _ => some (st, args)
  | st, e :: es => tailCallArgs c (evStep c st e).1 es

/-- Resolution replaces the referent step through a reference variable
[REF-1]. A further referent step has no reference to select [TYPE-7].
For a cover the argument appends its written steps to the suffix, which
the bound check on the anchor does not inspect. A location that crosses no
measure and enters no frozen value selects storage a write may reach
(`Loc.stored`): one that does is no argument the callee writes through
(`writesMeasure`, `writesFrozen`). -/
def argLocHolds (tc : TypeCells Ty) (val : Valuation) (store : Store) (act : ActId)
    (l : Loc Ty) (ts : List Place) (base : Option RunBase) : Bool :=
  !l.known.hasDeref &&
    (match l with
     | .path _ => true
     | .cover _ _ suf _ => !suf.contains .deref) &&
    (l.throughMeasure || l.throughContent || ts.all (l.stored tc val store act)) &&
    locHolds tc val store act l ts base

-- A new capture through a holder inherits its already resolved keys.
-- A binding made earlier in this row shadows the entry store.
def pathSelectors (st : Store) (act : ActId) (prior : String → Option (List Place))
    (p : RPlace Ty) : List Place :=
  match p.root, p.steps with
  | .binding r, .deref :: _ =>
    match prior r with
    | some keys => keys
    | none => ((st.root? (.binding act r)).map Held.selectors).getD []
  | .refParam r, _ => ((st.root? (.binding act (entryName r))).map Held.selectors).getD []
  | _, _ => []

/-- A parameter can bring in dependencies the callee cannot name. Read
those from its original binding, even if the source variable was rebound. -/
def inheritedSelector (entry : Store) (act : ActId) (q : Place) : SRoot → Bool
  | .refParam x => (entry.root? (.binding act (entryName x))).any (fun h => h.selectors.contains q)
  | _ => false

/-- Whether `q` is a place of the handle through which location `l` enters a
frozen object's value (`Loc.handlePart`), judged as an argument's targets are. -/
def selectorCrossed (tc : TypeCells Ty) (val : Valuation) (entry now : Store) (act : ActId) (q : Place)
    (l : Loc Ty) : Bool :=
  l.handlePart.any fun k => argLocHolds tc val (formationStore entry now act k.known.root) act k [q] none

/-- Just as the argument's targets have to realize a resolved location,
each recorded key set or handle must come from the parameter behind the
argument, from a handle that path crosses, or from a selector on it. A selector can itself be reached through
an incoming reference with key sets of its own. The formation check fixes
the actual list, including its order, among the alternatives of a join.
This checks the lowering of ordinary and self calls alike [REF-1, PRE-1]. -/
def argSelectorsMatch (tc : TypeCells Ty) (val : Valuation) (entry now : Store)
    (act : ActId) (sa : AState Ty) (p : RPlace Ty) (selectors : List Place) : Bool :=
  selectors.all fun q =>
    (resolve sa p).any (fun l => inheritedSelector entry act q l.root || selectorCrossed tc val entry now act q l) ||
    (dependenciesOf sa p).any fun d =>
      inheritedSelector entry act q d.selector.root ||
      argLocHolds tc val (formationStore entry now act d.selector.known.root) act d.selector [q] none ||
      selectorCrossed tc val entry now act q d.selector

/-- The selection a reference holds: its place, or its base and elements. -/
def Held.sel? : Held → Option Sel
  | .ref q _ => some (.one q)
  | .range b es _ => some (.elems b es)
  | _ => none

/-- Resolve a written place [REF-1] with earlier bindings of this node,
newest first. A binding captures its selection, including a range's base
and ordered elements. A name absent from the list reads the supplied
store. An earlier binding whose resolution failed shadows that reference too. -/
def resolvePlaceWith (step : Sel → StepR Ty → Option Sel) (b : Body Ty) (st : Store) (act : ActId)
    (refs : List (String × Option Sel)) (p : RPlace Ty) : Option Sel :=
  let visit := fun (acc : Option Sel) s => acc.bind fun sel => step sel s
  let direct := fun (q : RPlace Ty) => q.steps.foldl visit (rootSel st act q.root)
  match p.root, p.steps with
  | .binding r, .deref :: rest =>
    if b.isRef r then
      let start : Option Sel :=
        match refs.lookup r with
        | some sel => sel
        | none => (st.root? (.binding act r)).bind Held.sel?
      rest.foldl visit start
    else direct p
  | _, _ => direct p

/-- The run-time resolution of a written place in the given store [REF-1].
A referent step through a reference variable uses its captured selection.
Only the remaining steps evaluate their own symbols under `val`. -/
def resolvePlace (tc : TypeCells Ty) (b : Body Ty) (val : Valuation) (st : Store) (act : ActId)
    (p : RPlace Ty) : Option Sel :=
  resolvePlaceWith (selStep tc val st) b st act [] p

/-- The place of the first handle through which written place `p` enters a
frozen object's value, where it does so from outside every such value
[SHARE-1]. A place that starts in one stands on the handles recorded for its
start (`pathSelectors`). Its root is read in `st` and its steps in `s`. -/
def crossedHandle (tc : TypeCells Ty) (b : Body Ty) (val : Valuation) (st s : Store) (act : ActId)
    (refs : List (String × Option Sel)) (p : RPlace Ty) : List Place :=
  match (beforeContent p.steps).bind fun ss => resolvePlaceWith (selStep tc val s) b st act refs ⟨p.root, ss⟩ with
  | some (.one q) => if q.root.isFrozen then [] else [q]
  | _ => []

/-- The key sets and handles a reference formed at `p` in store `s` depends on,
in the order it records them (`Held`): those of the reference it starts from,
then the handle it crosses. -/
def formedSelectors (tc : TypeCells Ty) (b : Body Ty) (val : Valuation) (s : Store) (act : ActId) (p : RPlace Ty) :
    List Place :=
  pathSelectors s act (fun _ => none) p ++ crossedHandle tc b val s s act [] p


/-- The key sets and handles the reference variables of activation `act` depend
on after the records `prior` of a row, each as its last record gives them. -/
def boundSelectors (act : ActId) (prior : List RowEvent) (r : String) : Option (List Place) :=
  prior.reverse.findSome? fun
    | .refBind (.binding a x) _ support => if a == act && x == r then some support.selectors else none
    | _ => none

/-- The selection a record `refBind` of a reference with targets `ts` and
range base `base` gives: what `Held.sel?` gives of the reference recorded. -/
def recordSel (ts : List Place) (base : Option RunBase) : Option Sel :=
  match base, ts with
  | some b, es => some (.elems b es)
  | none, [q] => some (.one q)
  | none, _ => none

/-- The selections the reference variables of activation `act` hold after
the records `prior` of a row, newest first: each record `refBind` of a
reference written into a binding of the activation, as `resolvePlaceWith`
reads the bindings of a node. -/
def boundSoFar (act : ActId) (prior : List RowEvent) : List (String × Option Sel) :=
  prior.foldl (fun acc e =>
    match e with
    | .refBind (.binding a x) ts base => if a == act then (x, recordSel ts base.base) :: acc else acc
    | _ => acc) []

/-- A binding takes its type from its frame's own-mode declaration, whose
point `nodeOf` maps to a node of a body of the program, one of the entry's
caller, which no frame of the stack runs, from `nodeOf` (`NodeMap.callerTy`),
and a constant from its declaration. For an object, search the stack for a statement binding that
still stores a reference to its whole state and take that binding's declared
type [SHARE-2]. A record can outlast its scope, so a match does not establish
that the strand still holds the object. At each begin, `beginAtType` checks
every matching declaration against the creation, including declarations in
callers and closed scopes. -/
def stackRootTy {P : Type} (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (frames : List (Frame P))
    (store : Store) : Root → Option Ty
  | .binding a x =>
    match frames.find? (·.act == a) with
    | some h =>
      match ((nodeOf h.point).bind fun (fn, _) => prog[fn]?).bind fun b => b.decl? x with
      | some (t, .own) => some t
      | _ => none
    | none => nodeOf.callerTy (.binding a x)
  | .state o =>
    frames.findSome? fun h =>
      ((nodeOf h.point).bind fun (fn, _) => prog[fn]?).bind fun b =>
        (b.atomicBinders.find? fun x => store.root? (.binding h.act x) == some (.ref ⟨.state o, []⟩)).bind
          fun x =>
            match b.decl? x with
            | some (t, .ref) => some t
            | _ => none
  | .constant x => prog.findSome? fun b => (b.consts.find? (·.1 == x)).map Prod.snd
  | .word _ | .frozen _ => none

/-- Whether a selection lies in the value of a frozen object [SHARE-1]. -/
def Sel.inFrozen (x : Sel) : Bool := x.storage.root.isFrozen
/-- A captured selection has the same distinct slots as a stored range. -/
def Sel.wellFormed : Sel → Bool
  | .one _ => true
  | .elems b es => rangeHeldOk (b.root, .range b es)

namespace RowEdit

/-- Walk a physical address from a declared root. Only the parents of
fields are read, so the destination of a take can be vacant. Storage
has elements at two components of address depth. -/
def route (tc : TypeCells Ty) (s : Store) (q : Place) (t : Ty) : Path → Option Ty
  | [] => some t
  | i :: rest =>
    if tc.primitive t || tc.handle t then none else
    match tc.elem t with
    | none =>
      match s.get? q with
      | some (.owned v) => (partTy tc t v i).bind fun a => route tc s (q.below [i]) a rest
      | _ => none
    | some e =>
      match rest with
      | [] => none
      | j :: tail =>
        if i == Layout.slots then route tc s (q.below [i, j]) e tail else none
termination_by structural path => path

/-- Address typing reads the current parents but does not require the
last position to be occupied. -/
def addressTy (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) : Option Ty :=
  (rt q.root).bind fun t => route tc s ⟨q.root, []⟩ t q.path

/-- The object of the handle of a frozen object at place `q`, with the type its
type names for the value. -/
def handleHead (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) : Option (ObjId × Ty) :=
  match s.get? q, (addressTy tc s rt q).bind tc.frozenType with
  | some (.owned (.handle x)), some u => some (x, u)
  | _, _ => none

/-- The types of roots `rt` gives, and those of the frozen values reached from
the handles at the places `hs` [SHARE-1]. A frozen value has no declared root:
its type is the one the type of a handle of it names, for the objects of `hs`
and, walking their values, for those of the handles inside (`contentTy`). Every
handle of an object names the type it was created at, so the first found is the
type, and a chain that meets no object twice is within the bound, the number of
frozen values, which no access of a row changes. -/
def reachTy (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (hs : List Place) : Root → Option Ty
  | .frozen o => contentTy tc s (s.frozenRoots.length + 1) (hs.filterMap (handleHead tc s rt)) o
  | r => rt r

omit [DecidableEq Ty] in
/-- A frozen root's type has every property of the recorded handles' object
types that following a handle in a frozen value preserves. The property can
relate both the object and its type to a creation on the execution's path. -/
theorem reachTy_induction {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {hs : List Place} {o : ObjId} {T : Ty} (A : ObjId → Ty → Prop)
    (first : ∀ q ∈ hs, ∀ x t u, s.get? q = some (.owned (.handle x)) →
      addressTy tc s rt q = some t → tc.frozenType t = some u → A x u)
    (next : ∀ x t, A x t → ∀ v, s.root? (.frozen x) = some (.owned v) →
      ∀ l y e u, v.at? l = some (.handle y) → typeAtPath tc t v l = some e →
        tc.frozenType e = some u → A y u)
    (found : reachTy tc s rt hs (.frozen o) = some T) : A o T := by
  have follow : ∀ (n : Nat) (xs : List (ObjId × Ty)), (∀ p ∈ xs, A p.1 p.2) → contentTy tc s n xs o = some T → A o T := by
    intro n
    induction n with
    | zero => intro _ _ eq; cases eq
    | succ n ih =>
      intro xs valid eq
      rw [contentTy] at eq
      obtain ⟨left, ⟨x, t⟩, right, parts, hit, _⟩ := List.findSome?_eq_some_iff.mp eq
      have start : A x t := valid (x, t) (by rw [parts]; simp)
      dsimp only at hit
      split at hit
      · rename_i same
        obtain rfl := eq_of_beq same
        obtain rfl := Option.some.inj hit
        exact start
      split at hit
      · rename_i v root
        refine ih _ (fun p hp => ?_) hit
        obtain ⟨l, _, entry⟩ := List.mem_filterMap.mp hp
        split at entry
        · rename_i y u get typed
          obtain rfl := Option.some.inj entry
          obtain ⟨e, loc, object⟩ := Option.bind_eq_some_iff.mp typed
          exact next x t start v root l y e u get loc object
        · cases entry
      · cases hit
  refine follow (s.frozenRoots.length + 1) (hs.filterMap (handleHead tc s rt)) (fun p hp => ?_) found
  obtain ⟨q, hq, entry⟩ := List.mem_filterMap.mp hp
  unfold handleHead at entry
  split at entry
  · rename_i x u get typed
    obtain rfl := Option.some.inj entry
    obtain ⟨t, loc, object⟩ := Option.bind_eq_some_iff.mp typed
    exact first q hq x t u get loc object
  · cases entry

/-- Every finite typed route from a declared handle. Two paths to the same
object can impose separate fit obligations, even when lookup visits only one. -/
inductive FrozenOccurrence (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) :
    ObjId → Ty → Prop where
  | head {q o t} : handleHead tc s rt q = some (o, t) → FrozenOccurrence tc s rt o t
  | nested {x t v l y e u} : FrozenOccurrence tc s rt x t →
      s.root? (.frozen x) = some (.owned v) → v.at? l = some (.handle y) →
      typeAtPath tc t v l = some e → tc.frozenType e = some u → FrozenOccurrence tc s rt y u

omit [DecidableEq Ty] in
theorem FrozenOccurrence.of_reachTy {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {hs : List Place} {o : ObjId} {T : Ty}
    (found : reachTy tc s rt hs (.frozen o) = some T) : FrozenOccurrence tc s rt o T := by
  refine reachTy_induction (FrozenOccurrence tc s rt) ?_ ?_ found
  · intro q _ x a w get addr ty
    exact .head (q := q) (by simp [handleHead, get, addr, ty])
  · intro _ _ prior _ root _ _ _ _ get addr ty
    exact .nested prior root get addr ty

omit [DecidableEq Ty] in
theorem FrozenOccurrence.prove {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {o : ObjId} {T : Ty} (A : ObjId → Ty → Prop)
    (first : ∀ q x t u, s.get? q = some (.owned (.handle x)) →
      addressTy tc s rt q = some t → tc.frozenType t = some u → A x u)
    (next : ∀ x t, A x t → ∀ v, s.root? (.frozen x) = some (.owned v) →
      ∀ l y e u, v.at? l = some (.handle y) → typeAtPath tc t v l = some e →
        tc.frozenType e = some u → A y u)
    (found : FrozenOccurrence tc s rt o T) : A o T := by
  induction found with
  | @head q o t h =>
    unfold handleHead at h
    split at h
    · rename_i x u get typed
      obtain ⟨a, addr, ty⟩ := Option.bind_eq_some_iff.mp typed
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact first q _ a _ get addr ty
    · cases h
  | nested _ root get addr ty ih => exact next _ _ ih _ root _ _ _ _ get addr ty

/-- Candidate typing paths in the reserved caller activation. The current
lookup and its declared type are checked by handleHead. This list gives
neither permission to use a reference nor evidence of its origin. -/
def callerPaths (s : Store) : List Place :=
  s.roots.flatMap fun
    | (.binding ([], 0) x, .owned v) => v.handlePaths.map fun path => ⟨.binding ([], 0) x, path⟩
    | _ => []

/-- Inspect only the inherited selection, before any written crossing.
An earlier binding (including a failed selection) shadows the store. For
an empty range the selection's storage is still its captured base. -/
def inheritedFrozen (st : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty) : Bool :=
  match p.root, p.steps with
  | .binding x, .deref :: _ =>
    match refs.lookup x with
    | some sel => sel.any Sel.inFrozen
    | none => ((st.root? (.binding act x)).bind Held.sel?).any Sel.inFrozen
  | .refParam x, _ => (rootSel st act (.refParam x)).any Sel.inFrozen
  | _, _ => false

/-- The ordered handle candidates of a written place, including the
caller paths available to an inherited frozen selection. With no external
caller the entry itself occupies ([], 0). Its local handles can be moved
by a later argument, so only recorded paths may name them in that frame. -/
def writtenHeads (c : Ctx Ty) (val : Valuation) (entry now : Store) (act : ActId)
    (refs : List (String × Option Sel)) (prior : String → Option (List Place)) (p : RPlace Ty) : List Place :=
  let from_ := formationStore entry now act p.root
  pathSelectors from_ act prior p ++ crossedHandle c.tc c.body val from_ now act refs p ++
    if act ≠ ([], 0) ∧ inheritedFrozen from_ act refs p = true then callerPaths now else []

/-- The types of roots a written place is judged at (`reachTy`): the declared
ones, and those of the frozen values reached from the key sets and handles of
the reference it starts from, as the bindings made earlier in the row (`prior`)
or else the store give them, and from the handle it crosses. For a reference
already in frozen storage also consult the caller after the recorded paths.
These paths never enter the machine selector list. -/
def writtenTy (c : Ctx Ty) (val : Valuation) (entry now : Store) (rt : Root → Option Ty) (act : ActId)
    (refs : List (String × Option Sel)) (prior : String → Option (List Place)) (p : RPlace Ty) : Root → Option Ty :=
  reachTy c.tc now rt (writtenHeads c val entry now act refs prior p)

/-- Only a storage has a slots component. Its elements may be vacant. -/
def storageAt (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) : Option Ty :=
  (addressTy tc s rt q).bind fun t =>
    if tc.primitive t || tc.handle t then none else (tc.elem t).map fun _ => t

/-- Check the base even for an empty selection. An Entries view requires
a map, while an ordinary range may have the very same element type. -/
def selectionTyped (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (want : Ty) : Sel → Bool
  | .one q => addressTy tc s rt q == some want
  | .elems q es =>
    (storageAt tc s rt q).any (fun t =>
      tc.elem t == tc.rangeElem? want && tc.keyed t == (tc.entryView want).isSome) &&
      rangeHeldOk (q.root, .range q es)

/-- Whether a place is a descriptor word of an addressed place above it
(`wordPath`). No part of a type is a word (`addressTy`), so only a read
reaches one, directly or through a reference to it [TYPE-2]. -/
def wordPos (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) : Bool :=
  (List.range q.path.length).any fun n =>
    (addressTy tc s rt ⟨q.root, q.path.take n⟩).any fun t => wordPath tc t (q.path.drop n)

/-- Whether a place is the length of as many selected entries of a map as the
number there says: place `n` of the map's table of numbers, holding `n`, which
is a `u64`. -/
def lengthPlace (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) : Bool :=
  match q.path.reverse with
  | n :: i :: above =>
    i == Layout.lengths && (storageAt tc s rt ⟨q.root, above.reverse⟩).any tc.keyed &&
      decide (n < 2 ^ 64) && s.get? q == some (.owned (.int 64 false n))
  | _ => false

/-- What a reference to `want` may select: a part of that type, or a
descriptor word where `want` is the type of a word [REF-1, WIN-1]. -/
def selectionPlaced (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (want : Ty) (sel : Sel) : Bool :=
  selectionTyped tc s rt want sel ||
    match sel with
    | .one q => want == tc.word && wordPos tc s rt q
    | .elems .. => false

/-- The actual base at a slot step. Offsets within an already selected
range read no descriptor. A byte key or key set addresses a map directly,
and only a map's selected entries keep their length in a place. -/
def slotBase (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (z : Sel) (a : StepR Ty) : Bool :=
  match a with
  | .key _ | .keys _ =>
    match z with
    | .one q => (storageAt tc s rt q).any tc.keyed
    | .elems .. => false
  | .measure _ =>
    match z with
    | .one _ => true
    | .elems q _ => (storageAt tc s rt q).any tc.keyed
  | .content =>
    match z with
    | .one q => (addressTy tc s rt q).any fun t => tc.handle t && (stepTy tc t (.content : StepR Ty)).isSome
    | .elems .. => false
  | _ =>
    match a.baseTy? with
    | none => true
    | some t =>
      match z with
      | .one q => storageAt tc s rt q == some t
      | .elems q _ => (storageAt tc s rt q).any fun u =>
        tc.elem u == tc.elem t && tc.keyed u == (tc.entryView t).isSome

/-- A newly written field step depends on the current parent. Captured
projections use formationStep without repeating the arm check [REF-1]. The
length of selected entries is at a place that holds their number [OP-15]. A
content step leaves a place that holds a handle of a frozen object, of a type of
such handles [SHARE-1]. -/
def parentFits (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (z : Sel) (a : StepR Ty) : Bool :=
  match z, a with
  | .one q, .field i | .one q, .payload _ i =>
    match addressTy tc s rt q, s.get? q with
    | some t, some (.owned v) =>
      !(tc.primitive t || tc.handle t) && (tc.elem t).isNone && fieldStepTyped tc t a &&
        partTy tc t v i == stepTy tc t a &&
        match a, v with
        | .payload k _, .agg _ tag _ => k == tag
        | .field _, .agg .. => true
        | _, _ => false
    | _, _ => false
  | .one q, .measure i => ((addressTy tc s rt q).any fun t => wordPath tc t [i]) ||
    (storageAt tc s rt q).any fun t => tc.boundsPart t i
  | .elems q es, .measure _ => lengthPlace tc s rt (q.below [Layout.lengths, es.length])
  | .one q, .content =>
    ((addressTy tc s rt q).any fun t => tc.handle t && (stepTy tc t (.content : StepR Ty)).isSome) &&
      match s.get? q with
      | some (.owned (.handle _)) => true
      | _ => false
  | .elems .., .content => false
  | _, .deref => false
  | _, _ => slotBase tc s rt z a

def freshStep (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (z : Sel) (a : StepR Ty) : Option Sel :=
  if parentFits tc s rt z a then formationStep tc val s z a else none

/-- The resolution of the written part starts with the earlier bindings.
The entry target of a parameter is fixed, its contents are current. -/
def fresh (c : Ctx Ty) (val : Valuation) (entry now : Store) (rt : Root → Option Ty) (act : ActId)
    (refs : List (String × Option Sel)) (p : RPlace Ty) : Option Sel :=
  resolvePlaceWith (freshStep c.tc val now rt) c.body (formationStore entry now act p.root) act refs p

/-- An access of an ordinary position is at an address of the written
place's type: an edit has the type used by writeEffect, and a read finds a
value of the type its node is judged at (`leafTyped`), so a place that names
a range reads none of its elements as a value of the storage's type. A read
of a descriptor word is at a word of the place it steps from
(`parentFits`), and a read through a reference may find one (`wordPos`). A
pop edits the length word of a storage directly after consuming the last
slot. -/
def editTyped (c : Ctx Ty) (now : Store) (rt : Root → Option Ty) (a : Access) (p : RPlace Ty) : Bool :=
  if a.kind == .read then
    match p.steps.getLast? with
    | some (.measure _) => true
    | _ => (c.body.placeTy c.tc p).any fun t => selectionPlaced c.tc now rt t (.one a.place)
  else
  match p.steps.getLast? with
  | some (.measure i) => a.kind == .write && i == Layout.len &&
      (storageAt c.tc now rt ⟨a.place.root, a.place.path.dropLast⟩).isSome
  | _ => (c.body.placeTy c.tc p).any fun t => addressTy c.tc now rt a.place == some t

end RowEdit

/-- Check storage bases during replay. The actual parent of a new
payload step is checked only at formation. Replay reads the captured
offset and leaves bounds and existence to the selection judgment. -/
def basesTyped (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) :
    Option Sel → List (StepR Ty) → Bool
  | _, [] => true
  | none, _ :: _ => false
  | some z, a :: rest =>
    RowEdit.slotBase tc s rt z a && basesTyped tc val s rt (selStep tc val s z a) rest

def Loc.knownTyped (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (l : Loc Ty) : Bool :=
  basesTyped tc val s rt (rootSel s act l.known.root) l.known.steps

/-- A holder's physical destination has the type of its declaration,
including the base and element type of a range of length zero. It may be a
descriptor word, where the declaration refers to a word's type and one of the
holder's locations may name one (`Loc.mayWord`). -/
def Held.qualified (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (b : Body Ty) (h : Holder Ty) (held : Held) : Bool :=
  match b.decl? h.name, held.sel? with
  | some (t, .ref), some sel =>
    RowEdit.selectionTyped tc s rt t sel ||
      (h.targets.any (Loc.mayWord b) && RowEdit.selectionPlaced tc s rt t sel)
  | _, _ => false

/-- Whether access `a`, a read of the key `r` names [OP-4], is of the key
whose entry the step selects. The reference then names a range of exactly as
many places as the key of the symbol's value has bytes; its binding's read
checks this once for each key step, of a key without bytes too, whose row
makes no other read. The read of byte `n` is at place `n` of the range, and a
value that place holds is byte `n` of that key. Whether it holds one is not
asked here, as it is of no other access. -/
def keyHeld (c : Ctx Ty) (val : Valuation) (entry now : Store) (rt : Root → Option Ty) (act : ActId)
    (prior : List RowEvent) (a : Access) (r : KeyRead) : Bool :=
  let key := Sparse.bytes (val r.sym)
  let rt := RowEdit.writtenTy c val entry now rt act (boundSoFar act prior) (boundSelectors act prior) (keyPlace r.var)
  match RowEdit.fresh c val entry now rt act (boundSoFar act prior) (keyPlace r.var), r.byte with
  | some (.elems _ ps), none => ps.length == key.length
  | some (.elems _ ps), some n =>
    key[n]?.any fun byte => ps[n]? == some a.place &&
      match now.get? a.place with
      | none => true
      | some (.owned v) => Prelude.KeySet.byte (some v) == some byte
      | some _ => false
  | _, _ => false

/-- Whether access `a` is of the word of the one-word cell whose handle the
place `h` holds [SHARE-3]: the one place it selects, resolved as the step
makes the access, has a cell's handle type and holds a handle, and the access
is at that object's word. -/
def wordHeld (c : Ctx Ty) (val : Valuation) (entry now : Store) (rt : Root → Option Ty) (act : ActId)
    (prior : List RowEvent) (a : Access) (h : RPlace Ty) : Bool :=
  match RowEdit.fresh c val entry now rt act (boundSoFar act prior) h with
  | some (.one q) =>
    match now.get? q with
    | some (.owned (.handle o)) =>
      a.place == ⟨.word o, []⟩ && (RowEdit.addressTy c.tc now rt q).any c.tc.namesWord
    | _ => false
  | _ => false

/-- What the access at index `n` of the row found at its place: the value
there in the store just before it. -/
def foundAt (before : Nat → Option Store) (accs : List Access) (n : Nat) : Option Held := do
  let a ← accs[n]?
  let s ← before n
  s.get? a.place

/-- The attempted address ends at the handle. Checking its declared type
does not inspect the value that the read is about to fetch. -/
def crossingAddress (c : Ctx Ty) (p : RPlace Ty) (i : Nat) : Bool :=
  p.steps[i]? == some .content &&
    ((c.body.placeTy c.tc (p.take i)).bind c.tc.frozenType).isSome

/-- A successful resolution read returns a handle. If the next selection
uses this crossing, compare the object at this step, even when a later
crossing selects another object. A stop owes only the read result. -/
def crossingResult (c : Ctx Ty) (p : RPlace Ty) (i : Nat) (result : Option Held)
    (selected : Option Sel) : Bool :=
  crossingAddress c p i &&
    match result with
    | some (.owned (.handle o)) => selected.all fun
      | .one q => q == ⟨.frozen o, []⟩
      | .elems .. => false
    | _ => false

/-- The last placed read before a dependent access. A key or symbol read
may intervene. The index belongs to the original access list. -/
def previousPlaced (prior : List (SAccess Ty)) : Option (SAccess Ty × Nat) :=
  prior.zipIdx.reverse.find? fun a => a.1.place.isSome || a.1.kind != .read

/-- Associate the dependency at this cut with the handle already read.
Only the steps through this crossing are needed, even on a nested path. -/
def crossingUse (c : Ctx Ty) (val : Valuation) (entry : Store) (act : ActId)
    (prior : List (SAccess Ty)) (next : Option (SAccess Ty)) (now : Option Store)
    (result : Nat → Option Held) : Bool :=
  match next.bind (·.place) with
  | none => true
  | some q =>
    match previousPlaced prior with
    | some (⟨_, _, _, _, some (.crossing p i)⟩, k) =>
      if q.take (i + 1) == p.take (i + 1) then
        now.any fun s =>
          let st := formationStore entry s act p.root
          (resolvePlaceWith (selStep c.tc val s) c.body st act [] (p.take (i + 1))).any fun z =>
            crossingResult c p i (result k) (some z)
      else true
    | _ => true

/-- A cut checks only strictly earlier results. The current read has
a result to check separately only when it has succeeded. -/
def crossingAt (c : Ctx Ty) (val : Valuation) (entry : Store)
    (before : Nat → Option Store) (act : ActId) (accs : List Access)
    (ss : List (SAccess Ty)) (n : Nat) (now : Option Store) : Bool :=
  crossingUse c val entry act (ss.take n) ss[n]? now
    (fun k => if k < n then foundAt before accs k else none)

def completedCrossings (c : Ctx Ty) (val : Valuation) (entry : Store)
    (before : Nat → Option Store) (act : ActId) (accs : List Access)
    (ss : List (SAccess Ty)) (attempt : Option Store) : Bool :=
  ((List.range accs.length).all fun n =>
    crossingAt c val entry before act accs ss n (before n) &&
      match ss[n]?.bind (·.subject) with
      | some (.crossing p i) => crossingResult c p i (foundAt before accs n) none
      | _ => true) &&
    attempt.all fun now => crossingAt c val entry before act accs ss accs.length (some now)

/-- A crossing reads one handle at its declared address. Neither the value
there nor the destination of the crossing is needed for this attempt. -/
def handleAddress (c : Ctx Ty) (now : Store) (rt : Root → Option Ty) (p : RPlace Ty)
    (sel : Sel) (q : Place) : Bool :=
  match sel with
  | .one w => w == q && (c.body.placeTy c.tc p).any fun t =>
      c.tc.handle t && RowEdit.addressTy c.tc now rt q == some t
  | .elems .. => false

/-- Whether an access a step makes after the records `prior` of its row is
at the written place of the static access it realizes, resolved as the step
makes it [REF-1, EXEC-5]: a referent step through a reference variable reads
what the variable holds then, the reference a record of the row bound it to
or, with none, the one it held on entry (`boundSoFar`, `resolvePlaceWith`),
and every other step reads the store `now` the accesses before it leave, a
reference parameter's root the target the store `entry` the step starts from
holds, as `accessMatches` does.
Each step owes what a formation checks (`formationStep`) in `now`: a subscript
below, and a range's end at most, the `len` of what it steps from [OP-4], and
the shape conditions of `Sel.stepShaped` there: a slot selected by length
under a descriptor whose `len` is at most its `cap`, a range's ends in order, a
positive page size, and a segment's extent ordered within the element total. A step
written below a reference variable carried around a loop lies in its cover's
suffix, which no `Loc.boundedAt` reads, and a ring's slot map takes a
subscript past its length to the slot of one below it.
A location of the access may be a loop head's cover, which selects every
place under its anchor, a storage's descriptor words included; this asks for
the place the variable's reference selects. The fresh steps check the physical
parents and current variants, and the address of each edit and of each read
but a descriptor word's has the written place's type (`editTyped`). A read is
at a place one of its locations could be written at (`Loc.stored`), or at the
length of selected entries, where it finds their number, or in a frozen
value one of them enters [SHARE-1]. The types of roots are those the written
place is judged at (`RowEdit.writtenTy`). A whole binding has no written place, and its locations give its place. A
read of a key has none either, and owes what `keyHeld` asks, and the access of
a cell's word what `wordHeld` asks. -/
def accessHeld (c : Ctx Ty) (val : Valuation) (entry now : Store) (rt : Root → Option Ty) (act : ActId) (prior : List RowEvent)
    (a : Access) (s : SAccess Ty) : Bool :=
  match s.place with
  | some p =>
    let rt := RowEdit.writtenTy c val entry now rt act (boundSoFar act prior) (boundSelectors act prior) p
    match RowEdit.fresh c val entry now rt act (boundSoFar act prior) p with
    | some sel => sel.places.contains a.place && RowEdit.editTyped c now rt a p &&
        (match s.subject with
        | some (.crossing operand i) => a.kind == .read && p == operand.take i && crossingAddress c operand i &&
            handleAddress c now rt p sel a.place
        | _ => true) &&
        (a.kind != .read || RowEdit.lengthPlace c.tc now rt a.place ||
          s.locs.any fun l =>
            l.stored c.tc val (formationStore entry now act l.known.root) act a.place ||
              (a.place.root.isFrozen && l.throughContent &&
                concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place))
    | none => false
  | none => s.subject.all fun
    | .preparation x => c.body.isRef x && a.place == Place.binding act x &&
        (now.root? (.binding act x)).all fun v => v.sel?.isSome
    | .key r => keyHeld c val entry now rt act prior a r
    | .word h _ => wordHeld c val entry now rt act prior a h
    | .crossing .. => false

/-- `accessHeld` of each access among a row's records `es`, each with the
records before it, `prior` and those of `es` before it, in the store before
it (`before`, by the number of accesses among `prior`), against the static
accesses `ss` in order. Where the static accesses run out, `accessesMatch`
judges the step. -/
def accessesHeldFrom (c : Ctx Ty) (val : Valuation) (entry : Store) (before : Nat → Option Store)
    (rt : Store → Root → Option Ty) (act : ActId) : List RowEvent → List RowEvent → List (SAccess Ty) → Bool
  | _, [], _ => true
  | prior, .refBind r ts base :: es, ss =>
    accessesHeldFrom c val entry before rt act (prior ++ [.refBind r ts base]) es ss
  | prior, .access a v :: es, s :: ss =>
    (before (RowEvent.accesses prior).length).any (fun now => accessHeld c val entry now (rt now) act prior a s) &&
      accessesHeldFrom c val entry before rt act (prior ++ [.access a v]) es ss
  | _, .access _ _ :: _, [] => true

/-- Whether each access of a row's records is at the written place of its
static access, resolved as the step makes it (`accessHeld`). -/
def accessesHeld (c : Ctx Ty) (val : Valuation) (entry : Store) (before : Nat → Option Store)
    (rt : Store → Root → Option Ty) (act : ActId) (evs : List RowEvent) (ss : List (SAccess Ty)) : Bool :=
  accessesHeldFrom c val entry before rt act [] evs ss &&
    completedCrossings c val entry before act (RowEvent.accesses evs) ss none

/-- The place an event forms for reference variable `x` it binds: a
formation's place, a range formation's base extended by its range step, or a
selection's payload field. -/
def Ev.formedPlace (c : Ctx Ty) (x : String) : Ev Ty → Option (RPlace Ty)
  | .formRef r p => if r == x then some p else none
  | .formEntries r m _ i => if r == x then some (m.extend [.keys i]) else none
  | .formRange r b lo hi =>
    if r == x then (c.body.placeTy c.tc b).map fun t => b.extend [.range t lo hi] else none
  | .selectRef p v bs => (bs.find? (·.1 == x)).map fun (_, i) => p.extend [.payload v i]
  | _ => none

/-- Resolve a reference formation, including a reference argument [REF-4].
Named bindings supply the selections made earlier in the node. At a call
the store already holds those bindings, so the argument uses an empty list. -/
def resolveFormation (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId)
    (refs : List (String × Option Sel)) : RPlace Ty → Option Sel :=
  resolvePlaceWith (formationStep c.tc val st) c.body st act refs

/-- Stop before access `n`, retaining the original continuations up to
that point. Executing this prefix with `execRow` gives the store in
which the operand is taken, even after writes in the same row. -/
def Row.beforeAccess {P : Type} (point : P) : Nat → Row P → Row P
  | 0, _ => .finish (.goto point)
  | n + 1, .read p k => .read p fun v => beforeAccess point n (k v)
  | n + 1, .consume p k mark => .consume p (fun v => beforeAccess point n (k v)) mark
  | n + 1, .write p v next => .write p v (beforeAccess point n next)
  | n + 1, .claim p u k => .claim p u fun v => beforeAccess point n (k v)
  | _ + 1, row => row

/-- The store after the first `n` accesses of this frame's row [EXEC-5]. -/
def rowStoreBefore {C P : Type} [Code C P] (code : C) (m : Machine P) (st : Strand P)
    (f : Frame P) (n : Nat) : Option Store :=
  if n == 0 then some m.store
  else
    let prefixRow := Row.beforeAccess f.point n (Code.rowAt code f.point f.act)
    match execRow st.reach prefixRow m.store [] with
    | .ok s _ _ => some s
    | .stuck _ => none

/-- The reads that determine the length a selected run captures [REF-4]: a
written page step reads the selected owner's length after evaluating its
index; a segment index that is the last step, and so forms the reference,
reads the run's boundaries after evaluating its index; and `all` as the last
step reads the element total. Count from the event's first access, including
the reads to resolve the step's base. A run already held by a reference has no
such written step and makes no new read. -/
def runLenReads (c : Ctx Ty) (val : Valuation) (s : Store) (act : ActId)
    (a : AState Ty) (n : Nat) (p : RPlace Ty) : Option (List (Nat × Place)) := do
  let (d, written) := writtenSteps c p
  let mut reads : List (Nat × Place) := []
  for i in [:written.length] do
    let last := i + 1 == written.length
    let word : Option (Nat × Nat) :=
      match written[i]? with
      | some (.page _ k) => some ((offsetReads (keyWidths val) c a k).length, Layout.len)
      | some (.segment _ k) => if last then some ((offsetReads (keyWidths val) c a k).length, Layout.bounds) else none
      | some (.segAll _) => if last then some (0, Layout.cap) else none
      | _ => none
    if let some (index, w) := word then
      let base := p.take (d + i)
      let some (.one q) := resolvePlace c.tc c.body val s act base | none
      let j := n + (resolveAccesses (keyWidths val) c a base).length + index
      reads := (j, q.below [w]) :: reads
  return reads.reverse

/-- Each selected run reads its own storage's length, even if another
operand or an earlier event reads one with the same value. -/
def runReadsMatch (accs : List Access) (reads : List (Nat × Place)) : Bool :=
  reads.all fun (i, q) => accs[i]?.any fun a => a.kind == .read && a.place == q

/-- Arguments are evaluated in order [GRAM-13, FN-10]. An owned place
has one access after resolution, a reference only its resolution accesses.
A bare reference has no written step and forms no run [REF-1, REF-4]. -/
def argRunReadsMatch (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId)
    (accs : List Access) (a : AState Ty) (start : Nat) (args : List (Arg Ty)) : Bool := Id.run do
  let mut n := start
  for arg in args do
    match arg with
    | .own (.lit _) => pure ()
    | .own (.use p _) | .ref p =>
      if !(runLenReads c val store act a n p).any (runReadsMatch accs) then return false
      n := n + (resolveAccesses (keyWidths val) c a p).length + (match arg with | .own _ => 1 | .ref _ => 0)
  return true

/-- Use the call store for argument resolution as in `argsMatch`. An
update evaluates its target as its first argument
[OP-12]. A self-tail call can precede the scope exit of its node. -/
def callRunReadsMatch (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId)
    (accs : List Access) : AState Ty → Nat → Nat → List (Ev Ty) → Bool
  | _, _, _, [] => true
  | a, k, n, e :: es =>
    let check := argRunReadsMatch c val store act accs a n
    let ok := match e with
      | .call _ args .. => check args
      | .update p _ args _ =>
        check (.own (.use p (if targetConsumed c p then .move else .bare)) :: args)
      | _ => true
    ok && (es.isEmpty || callRunReadsMatch c val store act accs
      (evStep c a e).1 (k + 1) (n + (evAccesses (keyWidths val) c a k e).length) es)

/-- One source binding, with the static targets just after its event,
the formation store, the selection, the required length reads and the
resolved key sets the selection depends on. -/
structure RefCapture (Ty : Type) where
  name : String
  targets : List (Loc Ty)
  formed : Option (Store × Sel × List (Nat × Place))
  selectors : List Place

/-- The state before the next event, with captures newest first. The
access count locates the descriptor store in the actual row. Earlier
bindings supply the selections required by the source, even when a
changed row wrote another selection [REF-1, REF-4]. -/
structure CaptureState (Ty : Type) where
  input : AState Ty
  index : Nat
  accesses : Nat
  rev : List (RefCapture Ty)

def CaptureState.refs (s : CaptureState Ty) : List (String × Option Sel) :=
  s.rev.map fun b => (b.name, b.formed.map fun (_, sel, _) => sel)

/-- The key sets and handles each binding made earlier in the node depends on. -/
def CaptureState.selectors (s : CaptureState Ty) (r : String) : Option (List Place) :=
  (s.rev.find? (·.name == r)).map (·.selectors)

/-- What the reference event `e` forms for `x` depends on, in the order it is
recorded (`Held`). -/
def captureSelectors (c : Ctx Ty) (val : Valuation) (act : ActId) (s : CaptureState Ty)
    (snapshot : Option Store) (e : Ev Ty) (x : String) : List Place :=
  match snapshot, e.formedPlace c x with
  | some now, some p =>
    let supports := fun q => pathSelectors now act s.selectors q ++ crossedHandle c.tc c.body val now now act s.refs q
    match e with
    | .formEntries _ _ keys _ =>
      match resolveFormation c val now act s.refs keys with
      | some (.one q) => supports p ++ supports keys ++ [q]
      | _ => []
    | _ => supports p
  | _, _ => []

-- spec PRE-1 55d6688b3ba9e87f
/-- Resolve the selecting set in the same snapshot as the map. The
capture symbol must encode exactly the keys at the recorded read. -/
def formationReads (c : Ctx Ty) (val : Valuation) (act : ActId) (s : CaptureState Ty)
    (now : Store) (e : Ev Ty) (p : RPlace Ty) : Option (List (Nat × Place)) := do
  let reads ← runLenReads c val now act s.input s.accesses p
  let .formEntries _ m keys i := e | return reads
  let .one q ← resolveFormation c val now act s.refs keys | none
  let .owned v ← now.get? q | none
  let set ← Prelude.KeySet.ofOwned v
  guard (val i == set.capture)
  let n := s.accesses + (resolveAccesses (keyWidths val) c s.input m).length
  let extra ← runLenReads c val now act s.input n keys
  return reads ++ extra ++ [(n + (resolveAccesses (keyWidths val) c s.input keys).length, q)]

def captureSelection (c : Ctx Ty) (val : Valuation) (act : ActId) (s : CaptureState Ty)
    (snapshot : Option Store) (e : Ev Ty) (x : String) :
    Option (Store × Sel × List (Nat × Place)) := do
  let now ← snapshot
  let p ← e.formedPlace c x
  let sel ← resolveFormation c val now act s.refs p
  let reads ← formationReads c val act s now e p
  return (now, sel, reads)

/-- All binders of the event share one snapshot and the same prior bindings. -/
def captureEvent (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store)
    (s : CaptureState Ty) (e : Ev Ty) : CaptureState Ty :=
  let after := (evStep c s.input e).1
  let snapshot := if e.boundRefs.isEmpty then none else before s.accesses
  let bs := e.boundRefs.map fun x =>
    let targets := ((after.holders.find? (·.name == x)).map (·.targets)).getD []
    (⟨x, targets, captureSelection c val act s snapshot e x, captureSelectors c val act s snapshot e x⟩ : RefCapture Ty)
  ⟨after, s.index + 1, s.accesses + (evAccesses (keyWidths val) c s.input s.index e).length, bs.reverse ++ s.rev⟩

def capturesThrough (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store)
    (a : AState Ty) (evs : List (Ev Ty)) : CaptureState Ty :=
  evs.foldl (captureEvent c val act before) ⟨a, 0, 0, []⟩

def nodeCaptures (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store)
    (a : AState Ty) (evs : List (Ev Ty)) : List (RefCapture Ty) :=
  (capturesThrough c val act before a evs).rev.reverse

/-- A static join or cover can admit several places. Check the actual
selection as well, including the base of an empty range [REF-1, REF-4]. -/
def RefCapture.matchesRecord (b : RefCapture Ty) (tc : TypeCells Ty) (val : Valuation) (st : Store)
    (act : ActId) (ts : List Place) (support : RefSupport) : Bool :=
  match b.formed with
  | none => false
  | some (now, selected, _) =>
    (b.targets.any fun l => locHolds tc val (formationStore st now act l.known.root) act l ts support.base) &&
      support.selectors == b.selectors &&
      match selected with
      | .one q => ts == [q] && support.base.isNone
      | .elems q es => ts == es && support.base == some q

/-- Consume one record per source binding. Only an atomic statement's begin
can account for a record between source bindings [SHARE-2]. -/
def matchRefRecords (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId)
    (begun : Root → List Place → RefSupport → Bool) : List (RefCapture Ty) → List RowEvent → Bool
  | bs, [] => bs.isEmpty
  | bs, .access .. :: rows => matchRefRecords tc val st act begun bs rows
  | [], .refBind r ts base :: rows =>
    begun r ts base && matchRefRecords tc val st act begun [] rows
  | b :: bs, .refBind r ts base :: rows =>
    if r == .binding act b.name then
      b.matchesRecord tc val st act ts base && matchRefRecords tc val st act begun bs rows
    else begun r ts base && matchRefRecords tc val st act begun (b :: bs) rows

/-- Whether a record of a reference written to a whole binding is an atomic
statement's begin writing its binding: the node's last event begins the
statement, the record names the statement's binding in this activation, and
the reference is to an object's whole state, the object `controlMatches`
compares with the handle the statement read [SHARE-2]. -/
def atomicBindMatches (act : ActId) (evs : List (Ev Ty)) (r : Root) (ts : List Place) (base : RefSupport) :
    Bool :=
  match evs.getLast? with
  | some (.atomicBegin x h g) =>
    ((g.named x h).any fun y => r == .binding act y.1) && base == ⟨none, []⟩ &&
      (match ts with
       | [⟨.state _, []⟩] => true
       | _ => false)
  | _ => false

/-- An atomic begin stands alone and binds each of its states anew [SHARE-2],
even when the store still holds the same reference from an earlier visit, and
what it records of a binding is what the row leaves there (`store`). These
bindings have no written formation path in the source captures. -/
def atomicBindingRecorded (act : ActId) (evs : List (Ev Ty)) (store : Store) (rows : List RowEvent) : Bool :=
  match evs with
  | [.atomicBegin x h g] =>
    ((g.named x h).all fun y => rows.any fun
      | .refBind r ts base => r == .binding act y.1 && atomicBindMatches act evs r ts base
      | .access .. => false) &&
    rows.all fun
      | .refBind r ts _ => store.root? r == ts.head?.map (.ref ·)
      | .access .. => true
  | _ => true

/-- Every record names a binding of this activation [REF-3]. Source
bindings must appear in order even if only the last survives in the store.
Equal page lengths can hide a read of the other arm of a join [REF-4]. -/
def refBindsMatch (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId) (st0 : AState Ty)
    (evs : List (Ev Ty)) (rows : List RowEvent) (captures : List (RefCapture Ty)) : Bool :=
  let accs := RowEvent.accesses rows
  atomicBindingRecorded act evs store rows &&
  (captures.all fun b => b.formed.any fun (_, _, reads) => runReadsMatch accs reads) &&
  (!evs.any (fun e => match e with | .call .. | .update .. => true | _ => false) ||
    callRunReadsMatch c val store act accs st0 0 0 evs) &&
  matchRefRecords c.tc val st act
    (atomicBindMatches act evs) captures rows

/-- Whether a held reference is the selection `sel`: a plain reference its
one place, a range reference its base and elements. -/
def Held.selects : Held → Sel → Bool
  | .ref q _, .one p => q == p
  | .range b es _, .elems b' es' => b == b' && es == es'
  | _, _ => false

/-- Every formation must succeed, including a re-slice whose result is
overwritten. The last binding of each name must still hold its selection
in the final store, with the bounds at formation [REF-1, REF-4]. -/
def boundRefsHeld (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId)
    (store : Store) : List (RefCapture Ty) → Bool
  | [] => true
  | b :: bs =>
    (match b.formed with
     | none => false
     | some (now, sel, _) =>
       bs.any (·.name == b.name) ||
         match store.root? (.binding act b.name) with
         | some h => h.selects sel && (h.selectors == b.selectors && h.targets.any fun ts =>
             b.targets.any fun l => locHolds tc val (formationStore st now act l.known.root) act l ts h.base)
         | none => false) &&
    boundRefsHeld tc val st act store bs

/-- Each key set or handle a holder's reference depends on is one a parameter
brings in, the handle one of its locations crosses, or lies at one of the holder's dependency locations, judged as its
targets are in the snapshot of its formation [REF-1, PRE-1]. -/
def heldSelectorsCovered (tc : TypeCells Ty) (val : Valuation) (st now : Store) (act : ActId)
    (h : Holder Ty) (selectors : List Place) : Bool :=
  selectors.all fun q =>
    h.targets.any (fun l => inheritedSelector st act q l.root || selectorCrossed tc val st now act q l) ||
    h.dependencies.any fun d =>
      inheritedSelector st act q d.selector.root ||
      argLocHolds tc val (formationStore st now act d.selector.known.root) act d.selector [q] none ||
      selectorCrossed tc val st now act q d.selector

/-- The key sets the last binding of each name holds are those the
analysis records for its holder after the node (`heldSelectorsCovered`),
as `boundRefsHeld` checks the selection against its locations. -/
def boundSelectorsCovered (tc : TypeCells Ty) (val : Valuation) (st store : Store) (act : ActId)
    (out : AState Ty) : List (RefCapture Ty) → Bool
  | [] => true
  | b :: bs =>
    (bs.any (·.name == b.name) ||
      match b.formed, store.root? (.binding act b.name), out.holders.find? (·.name == b.name) with
      | some (now, _, _), some held, some h => heldSelectorsCovered tc val st now act h held.selectors
      | _, _, _ => true) &&
    boundSelectorsCovered tc val st store act out bs

/-- Each payload step requires the variant of its own prefix [REF-1,
STATE-2]. With the state's answers this checks the available proofs.
With `Query.holds` it checks the variants present at selection. -/
def variantsProved (pr : Query Ty → Bool) (p : RPlace Ty) : Bool :=
  (List.range p.steps.length).all fun n =>
    match p.steps[n]? with
    | some (.payload v _) => pr (.variant (p.take n) v)
    | _ => true

/-- Events whose accesses must agree across different snapshots. -/
def Ev.checksSavedSelections : Ev Ty → Bool
  | .swap .. => true
  | _ => false

def sameAccessPlace (accs : List Access) (i j : Nat) : Bool :=
  match accs[i]?, accs[j]? with
  | some first, some later => first.place == later.place
  | _, _ => false

/-- An exchange writes the places its two operands read [OP-11]. A take needs no such
check: its length write names its place after the consumption, which leaves
the window it resolves to as it was (`RowPrefixWindows`) [OP-10]. -/
def eventSelectionsMatch (c : Ctx Ty) (val : Valuation) (accs : List Access) : AState Ty → Nat → Nat → List (Ev Ty) → Bool
  | _, _, _, [] => true
  | a, k, n, e :: es =>
    let stop := n + (evAccesses (keyWidths val) c a k e).length
    let ok := match e with
      | .swap p q =>
        let first := n + (resolveAccesses (keyWidths val) c a p).length + (resolveAccesses (keyWidths val) c a q).length
        sameAccessPlace accs first (first + 2) && sameAccessPlace accs (first + 1) (first + 3)
      | _ => true
    ok && (es.isEmpty || eventSelectionsMatch c val accs (evStep c a e).1 (k + 1) stop es)

/-- An owned argument fits its parameter's type. A reference argument must
match a resolved, bounded static location and hold the exact selection
at the call, including a range's base and ordered elements [REF-1, REF-4].
A cover can include storage and its elements, so the parameter must also
admit a range when one is passed [TYPE-7]. A join can give the argument
several locations. Check the location and the selection in the store the
row leaves, including earlier bindings and descriptor writes in the node.
Check the bounds and variants of the written steps there too [OP-4, REF-1].
A cover's suffix is outside the anchor's bound check, and an earlier event
can change a length or replace an enum. The call ends the row and
`programArgsApart` keeps consumed arguments apart from the reference. -/
def argsMatch (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId) (sa : AState Ty) :
    List Ty → List (Arg Ty) → List Held → Bool
  | [], [], [] => true
  | t :: ts, .own _ :: as, h :: hs =>
    (match h with
     | .owned v => fitsTy c.tc t v
     | _ => false) && argsMatch c val store act sa ts as hs
  | t :: ts, .ref p :: as, h :: hs =>
    (h.base.isNone || (c.tc.rangeElem? t).isSome) &&
    (match h.targets with
     | some ts' => (resolve sa p).any fun l => argLocHolds c.tc val store act l ts' h.base
     | none => false) &&
    boundedIn (fun q => q.holds c.tc val store act) p &&
    variantsProved (fun q => q.holds c.tc val store act) p &&
    ((resolveFormation c val store act [] p).any h.selects &&
      (h.selectors == formedSelectors c.tc c.body val store act p &&
       argSelectorsMatch c.tc val store store act sa p h.selectors)) &&
    argsMatch c val store act sa ts as hs
  | _, _, _ => false

/-- The declared types of a function's parameters. -/
def paramTys (prog : OwnProgram Ty) (f : Nat) : List Ty :=
  ((prog[f]?).map fun b => b.params.map (·.2.1)).getD []

/-- Whether the values bound past the parameters of `cb` are, in order, the
references its reference parameters take: each one's entry target
(`Body.boundNames`). -/
def entriesPaired (cb : Body Ty) (args : List (String × Held)) : Bool :=
  let n := cb.params.length
  let want := (cb.params.zip (args.take n)).filterMap fun (p, (_, h)) => if p.2.2 == .ref then some h else none
  let got := (args.drop n).map (·.2)
  got.length == want.length && (got.zip want).all fun (a, b) => a.sameRef b

/-- Whether a call binds its callee `cb`'s entry targets (`entriesPaired`). A
host function has no body that binds them, so no such call calls one. -/
def entryArgsMatch (cb : Body Ty) (args : List (String × Held)) : Bool :=
  cb.host.isNone && entriesPaired cb args

/-- The value taken at the marked access, even when the row changed
the target earlier. A consuming update passes exactly that value [OP-12]. -/
def updateArgMatches (rows : List RowEvent) (v : Owned) : Bool :=
  let taken : List (Option Held) := rows.filterMap fun
    | .access a old => if a.updateTarget then some old else none
    | .refBind .. => none
  match taken with
  | [some (.owned old)] => decide (v = old)
  | _ => false

/-- The first operand and the writeback name the place selected at the
call [OP-12]. A marked take records its old value and leaves a hole. A
copy leaves the value in place, since later consumptions are apart from
the target (`programArgsApart`). Its read follows the earlier events and
the accesses resolving the target, before any other argument's reads. -/
def updateMatches (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId) (st0 sa : AState Ty)
    (evs : List (Ev Ty)) (rows : List RowEvent) (p : RPlace Ty) (dests : List Place) (v : Owned) : Bool :=
  match resolvePlace c.tc c.body val store act p with
  | some (.one q) =>
    dests == [q] &&
      if targetConsumed c p then updateArgMatches rows v
      else
        let i := (nodeAccesses (keyWidths val) c st0 evs.dropLast).length + (resolveAccesses (keyWidths val) c sa p).length
        match (RowEvent.accesses rows)[i]?, store.get? q with
        | some a, some (.owned old) => a.kind == .read && a.place == q && decide (v = old)
        | _, _ => false
  | _ => false

/-- What a row step selects from a selection: a part of one place. A row
step projects nothing from elements: nothing writes the length of a view
[TYPE-2], so no entry's written place is one (`Loc.stored`). -/
def rowSel (o : Option Sel) (s : RowStep) : Option Sel :=
  match o with
  | some (.one q) => some (.one (q.below [s.part]))
  | _ => none

/-- What a row path's steps select from a selection. -/
def rowSels (steps : List RowStep) (o : Option Sel) : Option Sel := steps.foldl rowSel o

/-- The storage selected by an effect path [EFF-1]. The empty path
keeps all the elements of a range in order. Its captured length is
not stored inside any element. -/
def heldRowPlaces (path : RowPath) (held : Option Held) : List Place :=
  ((rowSels path.steps (held.bind Held.sel?)).map Sel.places).getD []

/-- The values a host call passes, one for each argument of its event in
order: an owned argument's is the next one the control carries, and a
reference argument's is the reference its place forms in the store the row
leaves, as an ordinary call's is. The control carries no reference
(`Control.host`), since a host function has no activation to bind one in. -/
def hostArgs (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId) :
    List (Arg Ty) → List Owned → Option (List Held)
  | [], [] => some []
  | .own _ :: as, v :: vs => (hostArgs c val store act as vs).map (Held.owned v :: ·)
  | .ref p :: as, vs =>
    match resolveFormation c val store act [] p, hostArgs c val store act as vs with
    | some z, some hs => some (z.capture (pathSelectors store act (fun _ => none) p) :: hs)
    | _, _ => none
  | _, _ => none

/-- The places the host writes at a call of host function `cb` that passes
`hs`, each with the type of what it takes: for each `writes` entry of its
effect row, in order, what the entry selects below the reference its parameter
is passed, a range's elements one by one [EFF-1, HOST-2]. -/
def hostWriteTargets (tc : TypeCells Ty) (cb : Body Ty) (hs : List Held) : List (Place × Option Ty) :=
  cb.row.flatMap fun e =>
    if e.cat == .writes then
      let held := (cb.params.findIdx? (·.1 == e.path.param)).bind (hs[·]?)
      let ty := match held with
        | some (.range ..) => (cb.placeTy tc e.path.place).bind tc.rangeElem?
        | _ => cb.placeTy tc e.path.place
      (heldRowPlaces e.path held).map (·, ty)
    else []

/-- The values a host call's last event `e` passes to its host function: a
call's arguments (`hostArgs`), or an update's target's value and its other
arguments [OP-12]. -/
def hostPassed (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId) (e : Ev Ty)
    (args : List Owned) : Option (List Held) :=
  match e, args with
  | .call _ eargs _ _ _, args => hostArgs c val store act eargs args
  | .update _ _ eargs _, v :: args => (hostArgs c val store act eargs args).map (Held.owned v :: ·)
  | _, _ => none

/-- Whether a value a place holds, or one the host or the
execution's inputs give, is owned and of type `t`'s shape. -/
def ownedFits (tc : TypeCells Ty) (t : Ty) : Held → Bool
  | .owned v => fitsTy tc t v
  | _ => false

/-- Whether each place function `cb`'s row lets the host write below a
reference that `held` passes is, in `store`, a place of the type the row's
entry names. An entry may pass through a payload, whose field a value of
another variant does not have, or has at another type, and the address alone
does not say which it is; a value of the entry's type written there would then
be of the wrong type for its place [EFF-1, STATE-2]. A length or another
measure is no place of the store, so an entry that writes one has none. The
declared type of a parameter passed a range has parts, its elements [TYPE-12],
which the type table alone does not say. -/
def hostWritesTyped (tc : TypeCells Ty) (cb : Body Ty) (store : Store) (held : List Held) : Bool :=
  cb.row.all fun e =>
    e.cat != .writes ||
      match (cb.params.findIdx? (·.1 == e.path.param)).bind (held[·]?) with
      | some (.ref r _) => (cb.decl? e.path.param).any fun (t, _) =>
          RowEdit.route tc store r t e.path.below == cb.placeTy tc e.path.place
      | some (.range ..) => !e.path.steps.isEmpty || cb.structural tc e.path.place
      | _ => true

/-- Whether a host call of function `f` that passes `passed` writes the places
`writes`, those its row's `writes` entries select, in their order
(`hostWriteTargets`), and each holds, in the store `store` the row leaves, an
owned value of the type of what it takes: the host writes over a value, never
over a reference or a place that holds none [HOST-2]. No two of them overlap,
so the order of the writes does not matter: two entries of one parameter name
places apart [EFF-1], and a written entry is apart from every other
parameter's [EFF-5]. Each is a place of the type its entry names
(`hostWritesTyped`). -/
def hostWritesMatch (tc : TypeCells Ty) (prog : OwnProgram Ty) (store : Store) (f : Nat) (passed : List Held)
    (writes : List Place) : Bool :=
  match prog[f]? with
  | some cb =>
    writes == (hostWriteTargets tc cb passed).map (·.1) &&
      ((hostWriteTargets tc cb passed).all fun (q, t) => t.any fun t => (store.get? q).any (ownedFits tc t)) &&
      placesApart writes && hostWritesTyped tc cb store passed
  | none => false

/-- Whether a call or update that resumes enters its callee and
the arguments it passes are its event's
(`argsMatch`), an update's first being its target's owned value, of the
callee's first parameter's type's shape, and each reference parameter's entry
target is the reference it takes (`entryArgsMatch`); and whether a starting
call passes the strand it starts an owned value of each parameter's type's
shape, one for each, every parameter being a value parameter [WAIT-3]; and
whether a host call passes its event's arguments (`hostPassed`) under the
same judgment, an update's first its target's value, and names the places its
row lets the host write, each of which holds a value of its type
(`hostWritesMatch`) [HOST-2]. A host call that ends
the execution writes nothing. A self-tail transfer checks argument shapes
and references in the state before the call event, and each reference
parameter's entry target is the reference it takes [FN-10]. `tailValuesMatch`
checks owned values against literals and the row's reads. Any other control
passes nothing. `controlMatches` checks that the node's last event gives the
step's control, a call's included. An update saves
exactly the place selected at the call (`updateMatches`), and its callee takes
the target's value as its first, value parameter [OP-12].
Different variants can share a field number, so check each newly selected
payload's tag in the same store, where the enclosing enum remains present
even after a take [STATE-2]. -/
def callArgsMatch {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (store : Store) (act : ActId)
    (st0 : AState Ty) (evs : List (Ev Ty)) (rows : List RowEvent) (ctl : Control P) : Bool :=
  let sa := stateBeforeLast c st0 evs
  let entries := fun (f : Nat) (args : List (String × Held)) =>
    match prog[f]? with
    | some cb => entryArgsMatch cb args
    | none => false
  match ctl, evs.getLast? with
  | .call _ args _ _, some (.call f eargs _ _ false) =>
    argsMatch c val store act sa (paramTys prog f) eargs ((args.take (paramTys prog f).length).map (·.2)) &&
      entries f args
  | .call _ args dests _, some (.update p f eargs _) =>
    (match paramTys prog f, args.take (paramTys prog f).length with
     | t :: ts, (_, .owned v) :: rest =>
       fitsTy c.tc t v && updateMatches c val store act st0 sa evs rows p dests v &&
         argsMatch c val store act sa ts eargs (rest.map (·.2))
     | _, _ => false) &&
      variantsProved (fun q => q.holds c.tc val store act) p &&
      entries f args
  | .call .., _ => false
  | .tail _ args _, _ =>
    (tailCallArgs c st0 evs).any fun (st, eargs) =>
      argsMatch c val store act st (c.body.params.map (·.2.1)) eargs
          ((args.take c.body.params.length).map (·.2)) &&
        entriesPaired c.body args
  | .start _ args _ _ _, some (.start f eargs _) =>
    argsMatch c val store act sa (paramTys prog f) (eargs.map Arg.own) (args.map (·.2))
  | .endExecution _ args _ _, some (.call f eargs _ _ false) =>
    (hostArgs c val store act eargs args).any fun hs => argsMatch c val store act sa (paramTys prog f) eargs hs
  | .host _ args _ _ writes _, some (.call f eargs _ _ false) =>
    (hostArgs c val store act eargs args).any fun hs =>
      argsMatch c val store act sa (paramTys prog f) eargs hs && hostWritesMatch c.tc prog store f hs writes
  | .host _ args _ dest writes _, some (.update p f eargs _) =>
    (match paramTys prog f, args with
     | t :: ts, v :: args =>
       fitsTy c.tc t v && updateMatches c val store act st0 sa evs rows p [dest] v &&
         (hostArgs c val store act eargs args).any fun hs =>
           argsMatch c val store act sa ts eargs hs && hostWritesMatch c.tc prog store f (.owned v :: hs) writes
     | _, _ => false) &&
      (variantsProved (fun q => q.holds c.tc val store act) p &&
        (prog[f]?).any fun cb => (cb.params[0]?).any (·.2.2 == .own))
  | _, _ => true

/-- The places a step's control leaves to be written by a later step: a
call's destinations, which its callee's return writes, an update's target,
which holds the target's value only once the update commits, where the
outcome of a host call goes, at either [HOST-2], a creation's or a further
handle's binding, which the step's control writes after its row [EXEC-2], the binding of an input, which its step writes after the row
[EXEC-7], and the binding of a join of one strand, which the join's step
writes [WAIT-3]. The binding of a host call that ends the execution is one
too: the state after its node has the binding live, and it holds no value,
since no step follows [HOST-2]. The places a host call lets the host write are none of them:
they hold their old values until it does. -/
def Control.pendingDest {P : Type} : Control P → List Place
  | .call _ _ dests _ => dests
  | .create _ _ _ dest _ => [dest]
  | .share _ dest _ => [dest]
  | .joinOne dest _ => [dest]
  | .input dest _ => [dest]
  | .host _ _ _ dest _ _ => [dest]
  | .endExecution _ _ _ dest => dest.toList
  | _ => []

/-- Whether the place `q` holds an owned value of type `t`'s shape, but at
the places of `holes` (`fitsTyExcept`, `exemptUnder`): a place at or under one
of `holes` may hold anything or nothing. -/
def holdsFitExcept (tc : TypeCells Ty) (store : Store) (t : Ty) (q : Place) (holes : List Place) : Bool :=
  let ps := exemptUnder q holes
  ps.contains [] ||
    (match store.get? q with
     | some (.owned v) => fitsTyExcept tc t v ps
     | _ => false)

/-- Whether a selection a reference of type `t` holds is of `t`'s shape but at
the places of `holes` (`holdsFitExcept`): a reference's place holds a value of
type `t`, and a range requires a type admitting selected elements
(`TypeCells.rangeElem?`) with a fitting value at each element. -/
def selFitsExcept (tc : TypeCells Ty) (store : Store) (holes : List Place) (t : Ty) : Option Sel → Bool
  | some (.one q) => holdsFitExcept tc store t q holes
  | some (.elems _ es) =>
    match tc.rangeElem? t with
    | some e => es.all fun q => holdsFitExcept tc store e q holes
    | none => false
  | none => false

/-- A selecting set has its own heap-backed descriptor, even when empty, and a
handle names a live object as long as it is held. Formation checks the
contents. Only the descriptor's allocation or the handle matters for liveness,
independently of the other fields of its owner. -/
def selectorBacked : Option Held → Bool
  | some (.owned (.agg true 0 _)) | some (.owned (.handle _)) => true
  | _ => false

/-- Whether a binding or a part of a value holds a handle. -/
def holdsHandle : Option Held → Bool
  | some (.owned (.handle _)) => true
  | _ => false

/-- The places a reference names: those it selects, the base of its range and
those it depends on. -/
def Held.named (h : Held) : List Place :=
  h.targets.getD [] ++ h.basePlace.toList ++ h.selectors

/-- The places the `writes` entries of body `b`'s row select through the
arguments of the start, as `writeEntryPlaces` reads them in a store. -/
def startWrites (b : Body Ty) (start : EntryStart) : List Place :=
  b.row.flatMap fun e =>
    if e.cat == .writes then heldRowPlaces e.path (start.args.lookup e.path.param) else []

/-- A handle of object `o` that no write to a place of `written` ends and the
entry does not own: one in a binding of the entry's caller, under none of
those places, or one in the value of a frozen object that such a handle
keeps, since nothing that value holds changes [SHARE-1]. -/
inductive HandleKept (start : EntryStart) (written : List Place) : ObjId → Prop where
  | caller {x : String} {v : Owned} {path : Path} {o : ObjId} : (x, v) ∈ start.caller →
      v.at? path = some (.handle o) → (∀ w ∈ written, w.covers ⟨.binding ([], 0) x, path⟩ = false) →
      HandleKept start written o
  | frozen {i : Nat} {z : StartObject} {o : ObjId} : HandleKept start written ([], i) →
      start.objects[i]? = some z → z.kind = .frozen → o ∈ z.value.handles → HandleKept start written o

/-- Whether the caller of the entry keeps a handle of frozen object `o` in
storage the entry's row does not write (`HandleKept`). A reference the caller
lends into such an object records no handle: the one it was formed through is
in a binding the caller did not pass. -/
noncomputable def lentObjects (b : Option (Body Ty)) (start : EntryStart) (o : ObjId) : Bool :=
  @decide (∃ body, b = some body ∧ HandleKept start (startWrites body start) o) (Classical.propDecidable _)

/-- Whether each place of a frozen value a reference names is in one that a
handle leads to which the reference records, and which lies outside every such
value, or in one of the objects `lent`, of which the entry's caller keeps a
handle (`lentObjects`) [SHARE-1]. Either handle keeps the values alive,
whichever path the reference was formed by. -/
def Held.anchored (lent : ObjId → Bool) (store : Store) (h : Held) : Bool :=
  h.named.all fun z =>
    match z.root with
    | .frozen o => lent o ||
        h.selectors.any fun q => !q.root.isFrozen && (holdsHandle (store.get? q) && q.enters store z)
    | _ => true

/-- Whether each key set and handle a reference depends on is held in the store,
and they, or the handles of the objects `lent`, hold each frozen value the
reference is into. -/
def selectorRootsLive (lent : ObjId → Bool) (store : Store) (h : Held) : Bool :=
  (h.selectors.all fun q => selectorBacked (store.get? q)) && h.anchored lent store

/-- `selectorRootsLive` as the support that the arguments of a call have,
whichever parameter takes them. -/
abbrev LiveSupport (lent : ObjId → Bool) (store : Store) : String → Held → Prop :=
  fun _ v => selectorRootsLive lent store v = true

/-- Live own-mode bindings have their declared shapes. -/
def liveFit (tc : TypeCells Ty) (store : Store) (b : Body Ty) (act : ActId) (holes : List Place) (a : AState Ty) :
    Bool :=
  a.live.all fun x =>
    match b.decl? x with
    | some (t, .own) => holdsFitExcept tc store t (Place.binding act x) holes
    | _ => true

/-- The reference parameters the row reaches select values of their types on entry. -/
def entryTargetsFit (tc : TypeCells Ty) (store : Store) (b : Body Ty) (act : ActId) (holes : List Place) : Bool :=
  b.params.all fun (x, t, m) =>
    m == .own || !b.inRow x || selFitsExcept tc store holes t (rootSel store act (.refParam x))

/-- Whether the values of activation `act` of body `b` are of their types'
shapes (`fitsTy`) against the analysis's state `a`, but at the places of
`holes`, which pending steps write: each own-mode binding `a` holds live holds
a value of its declared type; and the target each reference parameter the body's
row reaches (`Body.inRow`) was passed on entry is a place, or elements,
holding values of its referent or element type (`selFitsExcept`). No value holds a reference [EXEC-1], and a window's
shape is its whole state [WIN-1]. -/
def fitsIn (tc : TypeCells Ty) (store : Store) (b : Body Ty) (act : ActId) (holes : List Place) (a : AState Ty) :
    Bool :=
  liveFit tc store b act holes a && entryTargetsFit tc store b act holes

/-- Whether the values a step leaves are of their types' shapes (`fitsIn`),
against the state after the node's events, but at the places `holes` the
step's control writes later (`Control.pendingDest`). -/
def fitsAfter (c : Ctx Ty) (store : Store) (act : ActId) (st0 : AState Ty) (evs : List (Ev Ty))
    (holes : List Place) : Bool :=
  fitsIn c.tc store c.body act holes (evs.foldl (fun s e => (evStep c s e).1) st0)

/-- Whether each value a return carries is of the shape of the function's
result type at its place [FN-1]. -/
def retFits {P : Type} (c : Ctx Ty) (ctl : Control P) : Bool :=
  match ctl with
  | .ret vs => (vs.zip c.body.results).all fun (v, t) => fitsTy c.tc t v
  | _ => true

/-- The context, the analysis's state on entry and the node that a step of
a frame at node `j` of function `fn` is judged against. -/
def nodeAt? (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool) (fn j : Nat) :
    Option (Ctx Ty × AState Ty × Node Ty) :=
  match prog[fn]? with
  | none => none
  | some b =>
    match ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id, b.nodes[j]? with
    | some st0, some node => some ({ tc, pr := pr fn, body := b, node := j, counted := countedAt b j }, st0, node)
    | _, _ => none

/-- Whether a step's own actions are its node's accesses and control,
judged against the state `st0` on entry to the node. A claim [SHARE-3]
cannot write a reference, even if the binding leaves scope in this row.
It records no binding. A formation [REF-1] needs a new binding even if the
target stays the same.
Each access is at the written place of its node's access as the step
resolves it then (`accessesHeld`), and at a place its locations select
(`accessesMatch`), each in the store `before` gives for it, the store the
accesses before it leave. -/
def stepActs {P : Type} (c : Ctx Ty) (fn : Nat) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (frames : List (Frame P)) (val : Valuation) (st : Store) (act : ActId) (before : Nat → Option Store) (st0 : AState Ty) (node : Node Ty)
    (store : Store) (evs : List RowEvent) (ctl : Control P) : Bool :=
  (evs.all fun
    | .access a value =>
      !a.claim || ((value.bind Held.targets).isNone &&
        !node.evs.any (fun e => e.boundRefs.any fun x => a.place == Place.binding act x))
    | .refBind .. => true) &&
    accessesHeld c val st before (stackRootTy prog nodeOf frames) act evs (nodeAccesses (keyWidths val) c st0 node.evs) &&
    accessesMatch c.tc val st before act ctl.pendingDest (RowEvent.accesses evs) (nodeAccesses (keyWidths val) c st0 node.evs) &&
    controlMatches c fn prog nodeOf val st0 node.evs store act ctl

/-- Whether a value `v` of type `t` leaves nothing to release where `t` is
copied. Copying a value duplicates no owner, so a copied type's value holds no
heap object, no object handle and no referenced key set [OWN-1, TYPE-1]. The
type cells are given (`TypeCells`), so a value alone does not say so. -/
def copyOwnsNothing (tc : TypeCells Ty) (t : Ty) (v : Owned) : Bool :=
  !tc.copy t || !v.releaseWork

/-- A control's result may overwrite a live primitive binding because its old
value has primitive shape [TYPE-1]: a call's return, a creation's or a further
handle's handle, or a joined strand's result (`resultsLandDead`). It may
overwrite a copied update target because the old value has the target's shape
and owns nothing (`copyOwnsNothing`) [OP-12]. Check this even for a value
written earlier in this row, where the destination is exempt from
`fitsAfter`. A vacant place needs no value to fit. -/
def pendingFit (c : Ctx Ty) (store : Store) (st : AState Ty) (es : List (Ev Ty))
    (dests : List Place) : Bool :=
  let fit := fun t (ds : List Place) => !c.tc.primitive t ||
    ds.all fun q =>
      match store.get? q with
      | none => true
      | some (.owned v) => fitsTy c.tc t v
      | _ => false
  let bound := fun x ds => !(stateBeforeLast c st es).live.contains x || (c.body.decl? x).any fun d => fit d.1 ds
  match es.getLast? with
  | some (.call _ _ _ xs false) => (xs.zip dests).all fun (x, q) => bound x [q]
  | some (.share x _ _) | some (.handle x _) | some (.joinOne x) | some (.input x _) => bound x dests
  | some (.update p ..) =>
    targetConsumed c p || (c.body.placeTy c.tc p).any fun t =>
      dests.all fun q =>
        match store.get? q with
        | none => true
        | some (.owned v) => fitsTy c.tc t v && copyOwnsNothing c.tc t v
        | _ => false
  | _ => true

/-- Read the reference the statement bound. Once captured, the object
is independent of any move or replacement of its handle [SHARE-2]. -/
def boundState (s : Store) (act : ActId) (x : String) : Option Place :=
  match s.root? (.binding act x) with
  | some (.ref ⟨.state o, []⟩) => some ⟨.state o, []⟩
  | _ => none

/-- Which statement, if any, is open on entry to the node, by its target's
binding. -/
def Body.openBinder (b : Body Ty) (j : Nat) : Option String :=
  (b.opensOnEntry[j]?).join.join

/-- Every binding of the statement open on entry to the node, its target's
first [SHARE-2]. -/
def Body.openBinders (b : Body Ty) (j : Nat) : List String :=
  match b.openBinder j with
  | some x => b.statementBinders x
  | none => []

/-- The states of the statement open at entry, the only states the strand
holds during this row. Bindings that survive a scope exit do not put a state
in this list. -/
def Body.openState (b : Body Ty) (j : Nat) (s : Store) (act : ActId) : List Place :=
  (b.openBinders j).filterMap (boundState s act)

/-- At row exit check each captured state whole, allowing the actual
destination of a consuming update, which lies in the target's state, to await
its result [OP-12]. An end hands back complete values [SHARE-3]. -/
def openStateFit {P : Type} (c : Ctx Ty) (entry after : Store) (act : ActId)
    (node : Node Ty) (ctl : Control P) : Bool :=
  match c.body.openBinder c.node with
  | none =>
    match ctl with
    | .atomicEnd _ => false
    | _ => true
  | some x =>
    let holes := match node.evs.getLast?, ctl with
      | some (.update p ..), .call _ _ [d] _ | some (.update p ..), .host _ _ _ d _ _ =>
        if targetConsumed c p then [d] else []
      | _, _ => []
    (c.body.statementBinders x).all fun y =>
      match c.body.decl? y, boundState entry act y with
      | some (t, .ref), some q => holdsFitExcept c.tc after t q holes
      | _, _ => false

/-- What the access at index `n` of the row left at its place: the value
there in the store just after it. -/
def leftAt (before : Nat → Option Store) (accs : List Access) (n : Nat) : Option Held := do
  let a ← accs[n]?
  let s ← before (n + 1)
  s.get? a.place

/-- The length a range reference captured: the number of its elements, a
`u64` [REF-4]. A number that no `u64` holds is no value of the word, so a row
that reads it is not realized. -/
def capturedCount : Held → Option Held
  | .range _ es _ => if es.length < 2 ^ 64 then some (.owned (.int 64 false es.length)) else none
  | _ => none

/-- What a use gives of the value its last access found: the value, or where
the access read the reference a captured length is in, that length. -/
def givenBy (captured : Bool) (h : Option Held) : Option Held :=
  if captured then h.bind capturedCount else h

/-- The value an operand gives: a literal's own value, and a use's value as
the step's access to its place found it, the operand's last access [EXEC-5],
or, for a captured length whose read the list leaves out, the length of the
range the read of the reference found (`givenBy`).
`n` counts the accesses the row made before the operand's, each judged in
the event's state `st`, as `evAccesses` judges them. -/
def leafValue (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (before : Nat → Option Store) (accs : List Access) (n : Nat) :
    Leaf Ty → Option Held
  | .lit v => some (.owned v)
  | .use p m =>
    givenBy (m == .bare && lengthOmitted kw c p) (foundAt before accs (n + (leafAccesses kw c st (.use p m)).length - 1))

omit [DecidableEq Ty] in
theorem capturedCount_bound {h v : Held} (e : capturedCount h = some v) :
    ∃ n : Nat, n < 2 ^ 64 ∧ v = .owned (.int 64 false n) := by
  cases h with
  | range base es ks =>
    have e : (if es.length < 2 ^ 64 then some (Held.owned (.int 64 false es.length)) else none) = some v := e
    split at e
    · rename_i bound
      exact ⟨_, bound, (Option.some.inj e).symm⟩
    · cases e
  | _ => cases e

omit [DecidableEq Ty] in
theorem capturedCount_some {h v : Held} (e : capturedCount h = some v) : ∃ n, v = .owned (.int 64 false n) := by
  obtain ⟨n, _, eq⟩ := capturedCount_bound e
  exact ⟨n, eq⟩

omit [DecidableEq Ty] in
/-- A use makes the access at its place after those that resolve it, and gives
what that access found; or it is a captured length the list leaves out, which
the one read of the reference gives. -/
theorem leaf_split (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) (m : Spell) :
    (∃ kind, kind = (match m with | .bare => AccessKind.read | .move => .consume) ∧
      leafAccesses kw c st (.use p m) = resolveAccesses kw c st p ++ [⟨kind, resolve st p, false, some p, none⟩] ∧
      ∀ before accs n, leafValue kw c st before accs n (.use p m) =
        foundAt before accs (n + (resolveAccesses kw c st p).length)) ∨
    (m = .bare ∧ leafAccesses kw c st (.use p m) = resolveAccesses kw c st p ∧
      p.steps.getLast? = some (.measure Layout.len) ∧
      (∃ r, resolveAccesses kw c st p = [⟨.read, [bindingLoc r], false, none, none⟩]) ∧
      ∀ before accs n, leafValue kw c st before accs n (.use p m) = (foundAt before accs n).bind capturedCount) := by
  have use : ∀ before accs n, leafValue kw c st before accs n (.use p m) = givenBy (m == .bare && lengthOmitted kw c p)
      (foundAt before accs (n + (leafAccesses kw c st (.use p m)).length - 1)) := fun _ _ _ => rfl
  have made {kind : AccessKind}
      (eq : leafAccesses kw c st (.use p m) = resolveAccesses kw c st p ++ [⟨kind, resolve st p, false, some p, none⟩])
      (off : (m == .bare && lengthOmitted kw c p) = false) (before : Nat → Option Store) (accs : List Access) (n : Nat) :
      leafValue kw c st before accs n (.use p m) = foundAt before accs (n + (resolveAccesses kw c st p).length) := by
    have len : n + (leafAccesses kw c st (.use p m)).length - 1 = n + (resolveAccesses kw c st p).length := by
      rw [eq, List.length_append, List.length_singleton]
      omega
    rw [use, off, len]
    rfl
  cases m with
  | move => exact .inl ⟨.consume, rfl, rfl, made rfl rfl⟩
  | bare =>
    cases omitted : lengthOmitted kw c p with
    | false =>
      have eq : leafAccesses kw c st (.use p .bare) =
          resolveAccesses kw c st p ++ [⟨.read, resolve st p, false, some p, none⟩] := by
        simp [leafAccesses, valueRead, omitted]
      exact .inl ⟨.read, rfl, eq, made eq (by rw [omitted]; rfl)⟩
    | true =>
      have eq : leafAccesses kw c st (.use p .bare) = resolveAccesses kw c st p := by
        simp [leafAccesses, valueRead, omitted]
      obtain ⟨last, r, one⟩ := captured_resolve (kw := kw) (st := st) (Bool.and_eq_true_iff.mp omitted).2
      refine .inr ⟨rfl, eq, last, ⟨r, one⟩, fun before accs n => ?_⟩
      rw [use, omitted, eq, one]
      rfl

omit [DecidableEq Ty] in
/-- A use makes an access. -/
theorem leaf_pos (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) (m : Spell) :
    0 < (leafAccesses kw c st (.use p m)).length := by
  rcases leaf_split kw c st p m with ⟨_, _, eq, _⟩ | ⟨_, eq, _, ⟨_, one⟩, _⟩
  · rw [eq, List.length_append, List.length_singleton]
    omega
  · rw [eq, one]
    exact Nat.zero_lt_one

/-- The values a source's operands give, in order (`leafValue`). -/
def leafValues (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (before : Nat → Option Store) (accs : List Access) :
    Nat → List (Leaf Ty) → List (Option Held)
  | _, [] => []
  | n, l :: ls =>
    leafValue kw c st before accs n l :: leafValues kw c st before accs (n + (leafAccesses kw c st l).length) ls

/-- Each owned parameter takes its own operand's value [FN-10]. Count the
accesses of reference arguments too, in the order of `evAccesses`. The
references and the entry targets after the parameters are checked by
`callArgsMatch`. -/
def tailOperandsMatch (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (before : Nat → Option Store)
    (accs : List Access) : Nat → List (Arg Ty) → List (String × Held) → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | n, .own l :: args, (_, h) :: rest =>
    leafValue kw c st before accs n l == some h &&
      tailOperandsMatch kw c st before accs (n + (leafAccesses kw c st l).length) args rest
  | n, .ref p :: args, _ :: rest =>
    tailOperandsMatch kw c st before accs (n + (resolveAccesses kw c st p).length) args rest

/-- Start at the first access of the self-tail call. A move has already
emptied its source by the end of the row, so `leafValue` reads the snapshot
just before the access that supplied the argument. -/
def tailValuesMatch {P : Type} (kw : ReadWidths) (c : Ctx Ty) (before : Nat → Option Store)
    (accs : List Access) (st0 : AState Ty) (evs : List (Ev Ty)) : Control P → Bool
  | .tail _ bindings _ =>
    (tailCallArgs c st0 evs).any fun (st, args) =>
      let pre := evs.takeWhile fun e => !e.isTailCall
      tailOperandsMatch kw c st before accs (nodeAccesses kw c st0 pre).length args bindings
  | _ => true

/-- Whether `w` is the value source `s` gives from its operands' values
`vs` [SET-1, EXEC-1]: an operand's own value; an aggregate of the operands'
values, with the source's tag and heap flag; or, for an operation chapter 7
does not model, whose value the code supplies, a value of its result type's
shape (`fitsTy`). -/
def srcGives (tc : TypeCells Ty) (s : Src Ty) (vs : List (Option Held)) (w : Held) : Bool :=
  match s with
  | .leaf _ => vs == [some w]
  | .agg heap tag _ =>
    let owned : Option Held → Option Owned := fun
      | some (.owned v) => some v
      | _ => none
    match vs.mapM owned with
    | some os => w == .owned (.agg heap tag (Parts.ofList (os.map some)))
    | none => false
  | .op t _ =>
    match w with
    | .owned v => fitsTy tc t v
    | _ => false

/-- What a write of an event leaves at its place: the value a source gives
from its operands' values (`srcGives`); a value the step's code does not
choose, `none` where the row found none; a reference the node forms, which
`refBindsMatch` and `boundRefsHeld` judge; or a claim's word after the attempt. -/
inductive Written (Ty : Type) where
  | source (s : Src Ty) (vs : List (Option Held))
  | value (h : Option Held)
  | reference
  | word (t : Option Ty)

/-- Whether a write that left `h` at its place left what `Written` says. -/
def Written.leaves (tc : TypeCells Ty) (h : Option Held) : Written Ty → Bool
  | .source s vs => h.any (srcGives tc s vs)
  | .value v => v.isSome && h == v
  | .reference => true
  | .word t => match h with
    | some (.owned v) => t.any (fitsTy tc · v) && !v.releaseWork
    | _ => false

/-- Part `i` of the owned value an operand gave. -/
def heldPart (h : Option Held) (i : Nat) : Option Held :=
  match h with
  | some (.owned v) => (v.at? [i]).map .owned
  | _ => none

/-- The value one below the integer the length read found, of its width and
sign [OP-10]. -/
def heldPred : Option Held → Option Held
  | some (.owned (.int k s v)) => some (.owned (.int k s (v - 1)))
  | _ => none

/-- What each write of an event leaves at its place, one entry for each
access of `evAccesses` that writes, in order (`evWrites_length`), the event
being its node's at index `k`, judged in the state `st`, and the row having
made `n` accesses before it. An initialization and an assignment write their
source's value [SET-1, EXEC-2], an assignment that displaces a value first
the one it read there [WIN-4]; an exchange each operand's value at the other
[OP-11]; an end take the length less one and, at its binding, what its
consumption found [OP-10]; an owned selection and a destructuring each part
of their operand that a binder names or `..` covers [OWN-13]. The binding of a
formation, a selection through a reference and an atomic statement's begin
holds a reference. A claim leaves its cell's word with a value of the type the
cell holds. A close's row writes its binding the result of a close that is not
the last end of a handle, `None` [PRE-1]; the object's end of life writes the
whole of it again with the state it delivers [EXEC-2]. The other events write
nothing in their row: the value a
control writes later is the control's (`Control.pendingDest`). -/
def evWrites (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (before : Nat → Option Store) (accs : List Access) (k n : Nat)
    (e : Ev Ty) : List (Written Ty) :=
  let stop := n + (evAccesses kw c st k e).length
  let parts := fun (l : Leaf Ty) (bs : List (String × Nat)) (cov : List Nat) =>
    let part := fun i => Written.value (heldPart (leafValue kw c st before accs n l) i)
    bs.map (fun (_, i) => part i) ++ (if l.consumes then cov.map part else [])
  match e with
  | .init _ s => [.source s (leafValues kw c st before accs n s.leaves)]
  | .assign p s =>
    let old := match targetJudgment c (useLeaves c st s.leaves).1 p with
      | .displaces => [.value (foundAt before accs (stop - 3))]
      | _ => []
    old ++ [.source s (leafValues kw c st before accs n s.leaves)]
  | .swap _ _ => [.value (foundAt before accs (stop - 3)), .value (foundAt before accs (stop - 4))]
  | .pop _ _ => [.value (heldPred (foundAt before accs (stop - 6))), .value (foundAt before accs (stop - 3))]
  | .select l _ bs cov => parts l bs cov
  | .destructure l bs cov => parts l bs cov
  | .formRef _ _ | .formEntries _ _ _ _ => [.reference]
  | .formRange _ b _ _ => if (c.body.placeTy c.tc b).isSome then [.reference] else []
  | .selectRef _ _ bs => bs.map fun _ => .reference
  | .atomicBegin x h g => (g.named x h).map fun _ => .reference
  | .decide h claim => if claim then [.word (c.body.wordTy c.tc h)] else []
  | .close _ _ => [.value (some (.owned (.agg false 0 .nil)))]
  | .call _ _ _ _ _ | .update _ _ _ _ | .read _ | .prepareRef _ | .test _ _ | .branch _ | .ret _ _ | .storeRef _ _ | .share _ _ _
  | .scopeExit _ | .start _ _ _ | .join | .joinOne _ | .input _ _ | .handle _ _ | .atomicEnd _ => []

/-- Whether each writing access among `sas`, the first at index `n` of the
row, left what its entry of `ws` says, with one entry for each. -/
def writesHeld (tc : TypeCells Ty) (before : Nat → Option Store) (accs : List Access) :
    Nat → List (SAccess Ty) → List (Written Ty) → Bool
  | _, [], ws => ws.isEmpty
  | n, sa :: sas, ws =>
    if sa.kind == .write then
      match ws with
      | [] => false
      | w :: ws => w.leaves tc (leftAt before accs n) && writesHeld tc before accs (n + 1) sas ws
    else writesHeld tc before accs (n + 1) sas ws

/-- Whether an owned selection's operand is an aggregate of the variant the
event names, whether or not the arm binds a field: the branch that enters
the arm tested that variant [OWN-13, TYPE-8]. -/
def variantHeld (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (before : Nat → Option Store) (accs : List Access) (n : Nat) :
    Ev Ty → Bool
  | .select l v _ _ =>
    match leafValue kw c st before accs n l with
    | some (.owned (.agg _ tag _)) => tag == v
    | _ => false
  | _ => true

/-- Whether each access of a node that writes leaves at its place, in the
store just after it, what `evWrites` says of it, each owned selection's
operand holds its variant (`variantHeld`), and a creation's control creates
the object with its source's value (`srcGives`). Each event's accesses are
those `evAccesses` gives in the state its predecessors leave, counted from
the event at index `k` and the access `n`. -/
def writesMatchSourcesFrom {P : Type} (kw : ReadWidths) (c : Ctx Ty) (before : Nat → Option Store) (accs : List Access)
    (ctl : Control P) : Nat → Nat → AState Ty → List (Ev Ty) → Bool
  | _, _, _, [] => true
  | k, n, st, e :: es =>
    let created := match e with
      | .share _ s _ =>
        match ctl with
        | .create _ _ v _ _ => srcGives c.tc s (leafValues kw c st before accs n s.leaves) (.owned v)
        | _ => false
      | _ => true
    created && variantHeld kw c st before accs n e &&
      writesHeld c.tc before accs n (evAccesses kw c st k e) (evWrites kw c st before accs k n e) &&
      writesMatchSourcesFrom kw c before accs ctl (k + 1) (n + (evAccesses kw c st k e).length) (evStep c st e).1 es

/-- `writesMatchSourcesFrom` over a node's events from the first, in the
state on entry to the node. -/
def writesMatchSources {P : Type} (kw : ReadWidths) (c : Ctx Ty) (before : Nat → Option Store) (accs : List Access)
    (st0 : AState Ty) (evs : List (Ev Ty)) (ctl : Control P) : Bool :=
  writesMatchSourcesFrom kw c before accs ctl 0 0 st0 evs

/-- Whether what a step leaves is what its node gives: each exchange keeps
its destinations (`eventSelectionsMatch`),
the references it writes and passes are those the node forms (`refBindsMatch`,
`callArgsMatch`), each reference variable the node binds holding one
(`boundRefsHeld`) with the key sets its holder records (`boundSelectorsCovered`),
the values it leaves, passes and returns
are of their types' shapes (`callArgsMatch`, `fitsAfter`, `pendingFit`, `retFits`),
each self-tail transfer passes the owned values its operands give (`tailValuesMatch`), and
each access that writes leaves the value its event gives it (`writesMatchSources`).
The state a statement has open is no part of it: whether it fits its
type is a fact of the machines passed (`ContentsFit.openFit`). -/
def stepLeaves {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (st : Store) (act : ActId)
    (before : Nat → Option Store) (st0 : AState Ty) (node : Node Ty) (store : Store)
    (evs : List RowEvent) (ctl : Control P) : Bool :=
  let captures := nodeCaptures c val act before st0 node.evs
  (!node.evs.any Ev.checksSavedSelections ||
    eventSelectionsMatch c val (RowEvent.accesses evs) st0 0 0 node.evs) &&
    refBindsMatch c val st store act st0 node.evs evs captures &&
    boundRefsHeld c.tc val st act store captures &&
    boundSelectorsCovered c.tc val st store act (capturesThrough c val act before st0 node.evs).input
      captures &&
    callArgsMatch c prog val store act st0 node.evs evs ctl &&
    tailValuesMatch (keyWidths val) c before (RowEvent.accesses evs) st0 node.evs ctl &&
    fitsAfter c store act st0 node.evs ctl.pendingDest &&
    retFits c ctl &&
    pendingFit c store st0 node.evs ctl.pendingDest &&
    writesMatchSources (keyWidths val) c before (RowEvent.accesses evs) st0 node.evs ctl

/-- What a reference to `want` formed at the written place `p` may select. A
place written at the saved target of a parameter, which passes the parameter's
binding, selects a descriptor word only where it may name one
(`Loc.mayWord`). -/
def sourcePlaced (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (b : Body Ty) (p : RPlace Ty)
    (want : Ty) (sel : Sel) : Bool :=
  RowEdit.selectionTyped tc s rt want sel ||
    ((match p.root with
      | .refParam _ => (Loc.path p).mayWord b
      | _ => true) && RowEdit.selectionPlaced tc s rt want sel)

/-- At the boundary where a source is evaluated, check its actual route
and final selection, at the types of roots it is judged at
(`RowEdit.writtenTy`). All the binders of a selection share these inputs. -/
def sourceTyped (c : Ctx Ty) (val : Valuation) (entry now : Store) (rt : Root → Option Ty)
    (act : ActId) (refs : List (String × Option Sel)) (prior : String → Option (List Place)) (p : RPlace Ty) (t : Ty) :
    Bool :=
  let rt := RowEdit.writtenTy c val entry now rt act refs prior p
  (RowEdit.fresh c val entry now rt act refs p).any (sourcePlaced c.tc now rt c.body p t)

/-- Each argument is formed after the accesses of the preceding arguments.
For an update the target has already been read or taken [OP-12]. -/
def argumentSources (c : Ctx Ty) (val : Valuation) (entry : Store) (rt : Store → Root → Option Ty)
    (act : ActId) (before : Nat → Option Store) (s : CaptureState Ty) :
    Nat → List Ty → List (Arg Ty) → Bool
  | _, _, [] => true
  | n, _ :: ts, .own l :: args =>
    argumentSources c val entry rt act before s (n + (leafAccesses (keyWidths val) c s.input l).length) ts args
  | n, t :: ts, .ref p :: args =>
    (before n).any (fun now => sourceTyped c val entry now (rt now) act s.refs s.selectors p t) &&
      argumentSources c val entry rt act before s (n + (resolveAccesses (keyWidths val) c s.input p).length) ts args
  | _, [], _ :: _ => false

/-- What an event's sources are where it starts. A take changes the storage
whose length it reads first, so a location of its operand holds that storage
where a write may reach it [OP-10]. -/
def eventSources (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (entry : Store)
    (rt : Store → Root → Option Ty) (act : ActId) (before : Nat → Option Store)
    (s : CaptureState Ty) (e : Ev Ty) : Bool :=
  let args := argumentSources c val entry rt act before s
  match e with
  | .call f xs .. => args s.accesses (paramTys prog f) xs
  | .update p f xs _ =>
    args (s.accesses + (resolveAccesses (keyWidths val) c s.input p).length + 1) (paramTys prog f).tail xs
  | .pop p _ => (before s.accesses).any fun now =>
    match resolvePlaceWith (formationStep c.tc val now) c.body (formationStore entry now act p.root) act s.refs p with
    | some (.one q) => (resolve s.input p).any (·.stored c.tc val now act q)
    | _ => false
  | _ => e.boundRefs.all fun x =>
    match before s.accesses, e.formedPlace c x, c.body.decl? x with
    | some now, some p, some (t, .ref) =>
      let typed := sourceTyped c val entry now (rt now) act s.refs s.selectors
      typed p t &&
        match e with
        | .formEntries _ _ keys _ =>
          (c.body.placeTy c.tc keys).any fun tk => c.tc.keySet tk && typed keys tk
        | _ => true
    | _, _, _ => false

/-- Check every formation, including one a later event overwrites. -/
def rowSources (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (entry : Store)
    (rt : Store → Root → Option Ty) (act : ActId) (before : Nat → Option Store) :
    CaptureState Ty → List (Ev Ty) → Bool
  | _, [] => true
  | s, e :: es =>
    eventSources c prog val entry rt act before s e &&
      rowSources c prog val entry rt act before (captureEvent c val act before s e) es

/-- Inspect the object even for a reference to a part of its state.
A range names its base even when it has no elements. -/
def Held.allStates (h : Held) (test : ObjId → Bool) : Bool :=
  let check := fun p : Place => match p.root with
    | .state o => test o
    | _ => true
  h.basePlace.all check && (h.targets.getD []).all check

/-- A saved entry target cannot get its type from a statement binding
of this activation. Inspect the same whole-state references as
`stackRootTy`, including a binding still stored after a scope exit,
whatever key sets it depends on (`rootSel`). -/
def Body.stateApart (b : Body Ty) (act : ActId) (s : Store) (o : ObjId) : Bool :=
  b.atomicBinders.all fun x =>
    match s.root? (.binding act x) with
    | some (.ref ⟨.state o', []⟩ _) => o' != o
    | _ => true

/-- Whether this node begins an atomic statement. -/
def Node.beginsAtomic (node : Node Ty) : Bool :=
  node.evs.any fun
    | .atomicBegin .. => true
    | _ => false

/-- Whether activation `act` of body `b` holds no reference into state
among those it can still use: the entry of each reference parameter, whether
or not the row reaches it, and each reference variable `a` holds valid. A statement that waits begins
only where its strand holds no state, so nothing passed to the function
names one [SHARE-2, WAIT-1]. -/
def Body.refsOutsideState (b : Body Ty) (act : ActId) (a : AState Ty) (s : Store) : Bool :=
  let free := fun x => (s.root? (.binding act x)).all fun v => v.allStates fun _ => false
  ((List.range b.params.length).all fun k =>
    match b.params[k]? with
    | some (x, _, .ref) => free (entryName x)
    | _ => true) &&
    a.holders.all fun h => h.invalid.isSome || free h.name

/-- Whether each frame of `callers`, judged against the state on entry to
its node that `nodes` gives, holds no reference into state
(`Body.refsOutsideState`). A frame at no node fails. -/
def callersOutsideState {P : Type} (nodes : Nat → Nat → Option (Ctx Ty × AState Ty × Node Ty))
    (nodeOf : NodeMap P Ty) (callers : List (Frame P)) (s : Store) : Bool :=
  callers.all fun g =>
    match (nodeOf g.point).bind fun (fn, j) => nodes fn j with
    | some (c, a, _) => c.body.refsOutsideState g.act a s
    | none => false

/-- A statement cannot begin while a frame of its strand holds a
reference into state, the running one by `a` and those below it by
`callers` (`callersOutsideState`). A state passed at a reference parameter,
which the row need not reach, was opened by a statement of a caller that is
still open, so this activation opens none [WAIT-1]: it
excludes a begin. Compare its object with this activation's statement
bindings on both sides of the row, using the input selection both times:
no binding names it, so no access reaches it through one
(`StatesApart.at_access`, `WriteSource.write_origin`). A helper may still read or write through the
parameter [SHARE-2, WAIT-1]. -/
def atomicSources (c : Ctx Ty) (entry after : Store) (act : ActId) (a : AState Ty)
    (node : Node Ty) (callers : Bool) : Bool :=
  let lookup := fun x => entry.root? (.binding act x)
  (!node.beginsAtomic || (c.body.refsOutsideState act a entry && callers)) &&
    (c.body.params.all fun (x, _, m) => m != .ref || (lookup (entryName x)).all fun v =>
      v.allStates fun o =>
        !node.beginsAtomic && c.body.stateApart act entry o && c.body.stateApart act after o)

/-- Whether `test` holds of the object of every key set in state a held
reference depends on [PRE-1]. -/
def Held.selectorStates (h : Held) (test : ObjId → Bool) : Bool :=
  h.selectors.all fun p => match p.root with
    | .state o => test o
    | _ => true

/-- `atomicSources` for the key sets the selections depend on [PRE-1]. A
statement cannot begin while a valid reference of the frame depends on a key
set in state: the wait that precedes the begin may let another strand write
it. A state holding a key set an entry of this activation depends on excludes
a begin and a statement binding that names the state, as a state an entry
selects does [SHARE-2, WAIT-1]. -/
def atomicSelectors (c : Ctx Ty) (entry : Store) (act : ActId) (a : AState Ty) (node : Node Ty) : Bool :=
  (!node.beginsAtomic || a.holders.all fun h => h.invalid.isSome ||
    (entry.root? (.binding act h.name)).all fun v => v.selectorStates fun _ => false) &&
  c.body.params.all fun x => (entry.root? (.binding act (entryName x.1))).all fun v =>
    v.selectorStates fun o => !node.beginsAtomic && c.body.stateApart act entry o

/-- `atomicSources` and `atomicSelectors` of the row a running frame runs,
with the node and the state on entry to it given and `nodes` giving the same
for the frames below. A row without a result makes no claim. -/
def rowOutsideState {P : Type} (at? : Option (Ctx Ty × AState Ty × Node Ty))
    (nodes : Nat → Nat → Option (Ctx Ty × AState Ty × Node Ty)) (nodeOf : NodeMap P Ty)
    (st : Store) (act : ActId) (frames : List (Frame P)) (res : RowResult P) : Bool :=
  match at?, res with
  | some (c, a, node), .ok store _ _ =>
    atomicSources c st store act a node (callersOutsideState nodes nodeOf (frames.drop 1) st) &&
      atomicSelectors c st act a node
  | _, _ => true

/-- `openStateFit` of the row a running frame runs, with the node given. A row
without a result makes no claim. -/
def rowStateFit {P : Type} (at? : Option (Ctx Ty × AState Ty × Node Ty)) (st : Store) (act : ActId)
    (res : RowResult P) : Bool :=
  match at?, res with
  | some (c, _, node), .ok store _ ctl => openStateFit c st store act node ctl
  | _, _ => true

/-- The objects whose states the bindings `ys` name in a store, each with the
declaration of the binding. -/
def Body.statesNamed (b : Body Ty) (s : Store) (act : ActId) (ys : List String) :
    List (ObjId × Option (Ty × BindMode)) :=
  ys.filterMap fun y => match s.root? (.binding act y) with
    | some (.ref ⟨.state o, []⟩ _) => some (o, b.decl? y)
    | _ => none

/-- Whether the statement bindings of a running frame that name one object
are declared alike, those a begin writes among them: an object keeps the type
it was created with [SHARE-1], so states of different types that a statement
opens are of different objects. A row that begins no statement writes none. -/
def rowNamesAlike {P : Type} (at? : Option (Ctx Ty × AState Ty × Node Ty)) (st : Store) (act : ActId)
    (res : RowResult P) : Bool :=
  match at? with
  | some (c, _, node) =>
    let named := c.body.statesNamed st act c.body.atomicBinders ++
      match res with
      | .ok store _ (.atomicBegin ..) => c.body.statesNamed store act (node.evs.flatMap Ev.begun)
      | _ => []
    named.all fun p => named.all fun q => p.1 != q.1 || p.2 == q.2
  | none => true

/-- `stepRealizes` with the node and the state on entry to it given: what
`stepRealizes` asks once `nodeAt?` has given them. -/
def stepRealizesAt {P : Type} (at? : Option (Ctx Ty × AState Ty × Node Ty)) (val : Valuation)
    (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (fn : Nat) (st : Store) (act : ActId)
    (before : Nat → Option Store) (frames : List (Frame P)) (res : RowResult P) : Bool :=
  match at? with
  | none => false
  | some (c, st0, node) =>
    match res with
    | .ok store evs ctl =>
      stepActs c fn prog nodeOf frames val st act before st0 node store evs ctl &&
        stepLeaves c prog val st act before st0 node store evs ctl &&
        rowSources c prog val st (stackRootTy prog nodeOf frames) act before ⟨st0, 0, 0, []⟩ node.evs
    | .stuck _ => true

/-- A defined step of a frame at node `j` of function `fn` realizes the
node when its actions and results match (`stepActs`, `stepLeaves`) and
the sources of reference formations agree with the node (`rowSources`). An
undefined step makes no access. Where the frames of the strand may name state
is a fact of the machines passed (`MachineFacts.outsideState`). -/
def stepRealizes {P : Type} (tc : TypeCells Ty) (val : Valuation) (prog : OwnProgram Ty)
    (nodeOf : NodeMap P Ty) (pr : Nat → Nat → Query Ty → Bool) (fn j : Nat) (st : Store)
    (act : ActId) (before : Nat → Option Store) (frames : List (Frame P)) (res : RowResult P) : Bool :=
  stepRealizesAt (nodeAt? tc prog pr fn j) val prog nodeOf fn st act before frames res

/-- A frame of a strand runs a row at a point of the program, in an
execution that has not ended: the return that ends the execution leaves its
strand's frame at the return's node, past the step that ran it. -/
def RunningFrame {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) : Prop :=
  Reaches c env (Machine.start c) m ∧ m.ended = none ∧ m.strand? s = some st ∧ st.pending = [] ∧
    st.mode = .run ∧ ∃ rest, st.frames = f :: rest

/-- A frame runs a row in an execution that has taken no site. -/
def OrderedFrame {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) : Prop :=
  RunningFrame c env m s st f ∧ NoneTaken m

/-- `Reaches` of such an execution. -/
def OrderedAt {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  Reaches c env (Machine.start c) m ∧ NoneTaken m

/-- `frameRealizes` of the node `at?` gives. -/
def frameRealizesAt {P : Type} [PointReading P] (at? : Option (Ctx Ty × AState Ty × Node Ty)) (val : Valuation)
    (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (fn : Nat) (st : Store) (before : Nat → Option Store) (f : Frame P)
    (rest : List (Frame P)) (started : Nat) (res : RowResult P) : Bool :=
  at?.any fun at_ =>
    (seenResult at_.1.body fn nodeOf f rest started at_.2.2 res).any fun seen =>
      stepRealizesAt (some at_) val prog nodeOf fn st f.readAct before (readFrames nodeOf (f :: rest)) seen

/-- Whether a step of running frame `f`, above the frames `rest` of its strand,
realizes node `j` of function `fn`: `stepRealizesAt` in the activation the
frame is read in, of the control that activation sees. -/
def frameRealizes {P : Type} [PointReading P] (tc : TypeCells Ty) (val : Valuation) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (pr : Nat → Nat → Query Ty → Bool) (fn j : Nat) (st : Store) (before : Nat → Option Store) (f : Frame P)
    (rest : List (Frame P)) (started : Nat) (res : RowResult P) : Bool :=
  frameRealizesAt (nodeAt? tc prog pr fn j) val prog nodeOf fn st before f rest started res

/-- Whether a step of frame `f` of machine `m` that ends with a join of every
strand the frame started joins none whose result goes to a binding: a strand
a binding statement started is joined at the join [WAIT-3] places for its
binding (`Control.joinOne`), and a join of every strand writes each joined
result to the binding its strand names (`joinResults`), where the analysis
holds that binding dead. It is read of the machine, which records where each
strand's result goes (`Strand.resultTo`). -/
def joinsTakeUnboundStarts {P : Type} (m : Machine P) (f : Frame P) : RowResult P → Bool
  | .ok _ _ (.join _) => f.children.all fun i => ((m.strand? i).bind (·.resultTo)).isNone
  | _ => true

/-- Whether no body of a program starts or joins a strand, shares a handle or
runs an atomic statement (`Ev.concurrent`). -/
def OwnProgram.sequential (prog : OwnProgram Ty) : Bool :=
  prog.all fun b => b.nodes.all fun node => !node.evs.any Ev.concurrent

/-- Whether a place lies outside activation `act`: its root is no binding of
`act`. -/
def outsideAct (act : ActId) (q : Place) : Bool :=
  match q.root with
  | .binding a _ => a != act
  | _ => true

/-- A concrete write must miss the other entry's selection. Even if a
projection has no place, the reached parameter still needs typed targets.
Do not allow replacing a proper ancestor of any such target [REF-2]. Two
parameters may both reach the value of one frozen object, where nothing is
written [SHARE-1]. -/
def rowApartFrom (w : Place) (h : Option Held) (path : RowPath) : Bool :=
  w.root.isFrozen ||
    match h, path.steps with
    | some (.range _ es _), _ :: _ => es.all fun z => !machineRel.properPrefix w z
    | _, _ => (heldRowPlaces path h).all fun z => !w.overlaps z

/-- Whether, in activation `act` of body `b`, the places two different
reference parameters' entries of `b`'s effect row select are apart where one
entry writes: each `writes` entry of a parameter, read below the target that
parameter was passed on entry (`entryName`), selects no place that overlaps
one an entry of another parameter selects below its own. A projection
from captured elements also protects each slot from a write strictly
above it, even though it selects no storage. Of a place in the value of a
frozen object, which no frame writes, nothing is said (`rowApartFrom`). Every call
compared these entries, substituted with its arguments, before it was made
(`refArgsApart`) [EFF-5]. -/
def rowsApartHeld (store : Store) (b : Body Ty) (act : ActId) : Bool :=
  let held := fun (x : String) => store.root? (.binding act (entryName x))
  b.row.all fun e =>
    e.cat != .writes ||
      b.row.all fun e' =>
        e'.path.param == e.path.param ||
          (heldRowPlaces e.path (held e.path.param)).all fun w =>
            rowApartFrom w (held e'.path.param) e'.path


/-- The type of the part at place `q` under place `a` of type `t`, read from
the value `a` holds (`typeAtPath`); `a` itself is of type `t` and is read for
no value. -/
def typeUnder (tc : TypeCells Ty) (store : Store) (t : Ty) (a q : Place) : Option Ty :=
  if !a.covers q then none else
  let s := q.path.drop a.path.length
  if s.isEmpty then some t else
  match store.get? a with
  | some (.owned v) => typeAtPath tc t v s
  | _ => none

/-- Whether place `q` is a part of type `want` of the root it lies under: a
place of a named constant or, where its root has no declared type, of a frozen
object's value, which no step writes (`Access.admitted`) and whose type the
invariant leaves to others, the constants premise (`constantsHeld`) and the
handles a written place is reached through (`RowEdit.reachTy`); or a place under a
root of declared type `t` (`rootTy`) whose part at `q`'s path has type `want`
(`typeUnder`). A root itself is read for no value: while the callee of an
atomic update of a whole binding runs, the binding holds none. -/
def typedAt (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (want : Ty) (q : Place) : Bool :=
  match q.root with
  | .constant _ => true
  | .frozen o =>
    match rootTy (.frozen o) with
    | some t => typeUnder tc store t ⟨.frozen o, []⟩ q == some want
    | none => true
  | r =>
    match rootTy r with
    | some t => typeUnder tc store t ⟨r, []⟩ q == some want
    | none => false


/-- Whether place `q` is a descriptor word, of the type `want`, of a part of
the root it lies under (`wordPath`). No part of a type is a word, so
`typedAt` holds of none outside a constant. -/
def wordTyped (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (want : Ty) (q : Place) : Bool :=
  want == tc.word && (rootTy q.root).any fun t =>
    (List.range q.path.length).any fun n =>
      (typeUnder tc store t ⟨q.root, []⟩ ⟨q.root, q.path.take n⟩).any fun u =>
        wordPath tc u (q.path.drop n)

/-- Check a reference argument against the type of its root. A descriptor
word is available only to a parameter the row does not write through
[TYPE-2, TYPE-8]. The start supplies root types even for frozen objects. -/
abbrev argSelection (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (b : Body Ty)
    (x : String) (t : Ty) (z : Sel) : Bool :=
  RowEdit.selectionTyped tc store rootTy t z || (!b.writesParam x && RowEdit.selectionPlaced tc store rootTy t z)

/-- At a call the stack types omit frozen roots. The argument's source
is checked separately through its recorded handle [SHARE-1]. -/
def argPlaced (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (b : Body Ty)
    (x : String) (t : Ty) (z : Sel) : Bool :=
  z.storage.root.isFrozen || argSelection tc store rootTy b x t z

/-- The key set `q` selected the entries an argument of the activation
reaches: a parameter's entry binding holds it. -/
def EntryKey (s : Store) (b : Body Ty) (act : ActId) (q : Place) : Prop :=
  ∃ x ∈ b.params, ∃ e, s.root? (.binding act (entryName x.1)) = some e ∧ q ∈ e.selectors

/-- A key set that selected the entries an argument reaches lies outside the
activation, and no place a `writes` entry of the row selects covers it: the
call that began the activation compared each such key set, as a read of the
argument, with every write of the call [EFF-5]. -/
def entryKeysApart (s : Store) (b : Body Ty) (act : ActId) : Prop :=
  ∀ q, EntryKey s b act q → outsideAct act q = true ∧
    ∀ e ∈ b.row, e.cat = .writes →
      ∀ p ∈ heldRowPlaces e.path (s.root? (.binding act (entryName e.path.param))), p.covers q = false

/-- The places the `writes` entries of body `b`'s row select in activation
`act`, below the targets its entry bindings (`entryName`) hold: what a step
of the activation may write outside it. -/
def writeEntryPlaces (store : Store) (b : Body Ty) (act : ActId) : List Place :=
  b.row.flatMap fun e =>
    if e.cat == .writes then
      heldRowPlaces e.path (store.root? (.binding act (entryName e.path.param)))
    else []

/-- What a place a reference argument selects is as the call is made: it
exists, holds a value of type `t` and has that type in the root it lies
under. -/
structure TargetAt (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (t : Ty) (q : Place) : Prop where
  present : store.placeExists q = true
  fits : holdsFitExcept tc store t q [] = true
  typed : typedAt tc store rt t q = true

/-- The descriptor word a reference argument selects: it exists, holds a
value of the word's type and is a word of a storage that is a part of its
root. -/
structure WordAt (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (t : Ty) (q : Place) : Prop where
  present : store.placeExists q = true
  fits : holdsFitExcept tc store t q [] = true
  word : wordTyped tc store rt t q = true

/-- What a reference argument for a parameter of type `t` selects: such a
place or word, or distinct slots of one storage, each such a place of the
element type. -/
def ReferenceAt (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (t : Ty) : Held → Prop
  | .owned _ => False
  | .ref q _ => TargetAt tc store rt t q ∨ WordAt tc store rt t q
  | .range base es _ =>
    rangeHeldOk (base.root, .range base es) = true ∧
      ∃ e, tc.elem t = some e ∧ ∀ q ∈ es, TargetAt tc store rt e q

/-- What a call passes the parameters of body `b`: a value of the type of
each value parameter, and to each reference parameter a reference of its
type, whose key sets hold values. -/
structure ArgumentValues (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (b : Body Ty) (args : List (String × Held))
    (support : String → Held → Prop) : Prop where
  owned : ∀ x t, (x, t, BindMode.own) ∈ b.params →
    ∃ v, (x, Held.owned v) ∈ args ∧ fitsTy tc t v = true
  reference : ∀ x t, (x, t, BindMode.ref) ∈ b.params →
    ∀ v, (x, v) ∈ args → ReferenceAt tc store rt t v ∧
      (v.base.isNone || (tc.rangeElem? t).isSome) = true
  selectors : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ v, (x, v) ∈ args → support x v
  /-- What a parameter the row writes receives is no descriptor word. -/
  parts : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.writesParam x = true →
    ∀ q ks, (x, Held.ref q ks) ∈ args → TargetAt tc store rt t q

/-- What the call of the entry passes body `b` in store `s`, which holds the
arguments, whatever they permit the body to write: they are named as a call
names them, with the reference each reference parameter takes kept a second
time (`entriesPaired`), have the parameters' types, and a place one of them
writes is apart from what another reaches (`rowsApartHeld`) [EFF-5]. -/
structure EntryInputs (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (b : Body Ty) (act : ActId)
    (args : List (String × Held))
    (support : String → Held → Prop) : Prop where
  names : args.map Prod.fst = b.boundNames
  copies : entriesPaired b args = true
  selections : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ v, (x, v) ∈ args →
    ∃ z, v.sel? = some z ∧ argPlaced tc s rt b x t z = true
  values : ArgumentValues tc s rt b args support
  apart : rowsApartHeld s b act = true

/-- Such arguments where the body may write each place its row does: it is
apart from the key sets the arguments depend on (`entryKeysApart`), and is no
named constant's and in no frozen value [EFF-5, CONST-2, SHARE-1]. -/
structure EntryArguments (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (b : Body Ty) (act : ActId)
    (args : List (String × Held))
    (support : String → Held → Prop) : Prop
    extends EntryInputs tc s rt b act args support where
  keys : entryKeysApart s b act
  constants : ∀ q ∈ writeEntryPlaces s b act, ∀ x, q.root ≠ .constant x
  unfrozen : ∀ q ∈ writeEntryPlaces s b act, ∀ o, q.root ≠ .frozen o

/-! ## The types of the objects handles name -/

/-- The object of each handle a value of type `t` is or holds at a part of a
handle type, with the kind and content type that type names. Where the handle
names an object of another type, its own creation says so and not this list. -/
def typedHandles {Ty : Type} (tc : TypeCells Ty) (t : Ty) (v : Owned) : List (ObjId × ObjKind × Ty) :=
  v.handlePaths.filterMap fun l =>
    match v.at? l, typeAtPath tc t v l with
    | some (.handle o), some e => if tc.handle e then (tc.object e).map (o, ·) else none
    | _, _ => none

/-- `typedHandles` of a value a place holds. A reference holds none. -/
def Held.typedHandles {Ty : Type} (tc : TypeCells Ty) (t : Ty) : Held → List (ObjId × ObjKind × Ty)
  | .owned v => Kernel.typedHandles tc t v
  | _ => []

/-- The typed handles of a call's arguments, each at its parameter's type. -/
def handlesPassed (tc : TypeCells Ty) (prog : OwnProgram Ty) (f : Nat) (args : List (String × Held)) :
    List (ObjId × ObjKind × Ty) :=
  ((paramTys prog f).zip args).flatMap fun (t, _, h) => h.typedHandles tc t

/-- The initial creation records in object index order. An absent declaration
leaves a gap at that index. Entry realization supplies all declarations. -/
def EntryStart.creations (start : EntryStart) (decl : Nat → Option Ty) : List (ObjId × ObjKind × Ty) :=
  start.objects.zipIdx.filterMap fun x =>
    (decl x.2).map fun t => (([], x.2), x.1.kind, t)

/-- The handle and the declaration describe the same indexed object. -/
def EntryStart.Created (start : EntryStart) (decl : Nat → Option Ty) (o : ObjId) (u : ObjKind × Ty) : Prop :=
  ∃ i x, o = ([], i) ∧ start.objects[i]? = some x ∧ u.1 = x.kind ∧ decl i = some u.2

omit [DecidableEq Ty] in
theorem EntryStart.mem_creations {start : EntryStart} {decl : Nat → Option Ty} {o : ObjId} {u : ObjKind × Ty} :
    (o, u) ∈ start.creations decl ↔ start.Created decl o u := by
  unfold creations
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, i⟩, mem, eq⟩
    obtain ⟨t, typed, eq⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨i, x, rfl, List.mk_mem_zipIdx_iff_getElem?.mp mem, rfl, typed⟩
  · obtain ⟨k, t⟩ := u
    rintro ⟨i, x, rfl, get, (rfl : k = x.kind), typed⟩
    exact ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.mpr get,
      Option.map_eq_some_iff.mpr ⟨t, typed, rfl⟩⟩

abbrev StartedWith {C P : Type} [Code C P] (c : C) (nodeOf : NodeMap P Ty) (o : ObjId) (u : ObjKind × Ty) : Prop :=
  (Code.entryStart (P := P) c).Created nodeOf.object o u

/-- Object `o` exists before the entry starts, and `nodeOf` gives its state
type `t`. -/
abbrev StartedAs {C P : Type} [Code C P] (c : C) (nodeOf : NodeMap P Ty) (o : ObjId) (t : Ty) : Prop :=
  ∃ i x, o = ([], i) ∧ (Code.entryStart (P := P) c).objects[i]? = some x ∧ nodeOf.object i = some t

/-- The objects present at the entry call and the handles naming them
[PROG-3, EXEC-2]. Each value fits its declared type and uses its release
walk. A handle's own type names the kind and content type at its index. -/
structure EntryObjects {C P : Type} [Code C P] (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty)
    (nodeOf : NodeMap P Ty) : Prop where
  objects : ∀ i x, (Code.entryStart c).objects[i]? = some x →
    ∃ t, nodeOf.object i = some t ∧ fitsTy tc t x.value = true ∧ x.walk = releaseWalk tc t
  heldByCaller : ∀ x t v, nodeOf.caller x = some t → (x, v) ∈ (Code.entryStart c).caller →
    ∀ o u, (o, u) ∈ typedHandles tc t v → StartedWith c nodeOf o u
  heldByObjects : ∀ i t x, nodeOf.object i = some t → (Code.entryStart c).objects[i]? = some x →
    ∀ o u, (o, u) ∈ typedHandles tc t x.value → StartedWith c nodeOf o u
  heldByArgs : ∀ o u, (o, u) ∈ handlesPassed tc prog 0 (Code.entryStart c).args → StartedWith c nodeOf o u

/-- The declared types of the frozen objects present at the entry call. A
stack gives a frozen root no type, and at the start no row of the run has
formed a reference yet, so a reference the caller lends into a frozen object
is typed by the object's own declaration [PROG-3, SHARE-1]. -/
def startFrozenTy {P : Type} (nodeOf : NodeMap P Ty) : Root → Option Ty
  | .frozen ([], i) => nodeOf.object i
  | _ => none

/-- The ownership premises of the entry call [PROG-3]. The caller's
bindings have types and names distinct from machine bindings. The machine's
initial registry supplies the bounds for references into frozen objects, and
what a reference argument selects in one has its parameter's type there. -/
structure EntryRealized {C P : Type} [Code C P] (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty)
    (nodeOf : NodeMap P Ty) : Prop extends EntryObjects c tc prog nodeOf where
  typed : ∀ x t, nodeOf.caller x = some t → ∃ v, (x, v) ∈ (Code.entryStart c).caller
  caller : ∀ x v, (x, v) ∈ (Code.entryStart c).caller → ∃ t, nodeOf.caller x = some t ∧ fitsTy tc t v = true
  named : ∀ x v, (x, v) ∈ (Code.entryStart c).caller → machineName x = false
  args : ∀ b, prog[0]? = some b → EntryArguments tc (Machine.start c).store
    (stackRootTy prog nodeOf [] (Machine.start c).store) b (Code.entryStart c).act (Code.entryStart c).args
    (LiveSupport (lentObjects prog[0]? (Code.entryStart c)) (Machine.start c).store)
  frozen : ∀ b, prog[0]? = some b → ∀ x t h z, (x, t, BindMode.ref) ∈ b.params →
    (x, h) ∈ (Code.entryStart c).args → h.sel? = some z → z.inFrozen = true →
      RowEdit.selectionPlaced tc (Machine.start c).store (startFrozenTy nodeOf) t z = true

/-- An entry with no parameter that receives nothing meets it. -/
theorem EntryRealized.empty {C P : Type} [Code C P] {c : C} {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} (start : Code.entryStart c = {}) (untyped : ∀ x, nodeOf.caller x = none)
    (params : prog[0]?.all (·.params.isEmpty) = true) (rows : rowsOnRefParams prog = true) :
    EntryRealized c tc prog nodeOf where
  typed x t h := by rw [untyped x] at h; cases h
  caller x v h := by rw [start] at h; cases h
  named x v h := by rw [start] at h; cases h
  objects i x h := by rw [start] at h; simp at h
  heldByCaller x t v h := by rw [untyped x] at h; cases h
  heldByObjects i t x _ h := by rw [start] at h; simp at h
  heldByArgs o u h := by rw [start] at h; simp [handlesPassed] at h
  args b hb := by
    have none : b.params = [] := by simpa [hb] using params
    have row : b.row = [] := by
      have all := List.all_eq_true.mp rows b (List.mem_of_getElem? hb)
      cases h : b.row with
      | nil => rfl
      | cons e es => simp [h, none] at all
    rw [start]
    refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · simp [Body.boundNames, none]
    · simp [entriesPaired, none]
    · intro x t h; rw [none] at h; cases h
    · intro x t h; rw [none] at h; cases h
    · intro x t h; rw [none] at h; cases h
    · intro x t h; rw [none] at h; cases h
    · intro x t h; rw [none] at h; cases h
    · simp [rowsApartHeld, row]
    · rintro q ⟨x, h, _⟩; rw [none] at h; cases h
    · intro q h; simp [writeEntryPlaces, row] at h
    · intro q h; simp [writeEntryPlaces, row] at h
  frozen b hb x t h z param := by
    have none : b.params = [] := by simpa [hb] using params
    rw [none] at param
    cases param

/-- Original declaration before the linker renames its instance. -/
def ObjKind.creatorName : ObjKind → String
  | .word => "decision_cell_new"
  | .shared => "shared_new"
  | .frozen => "frozen_new"

/-- The type named by the creating event or linked definition. The row
judgment checks the release walk separately, including at a point whose
step has not yet been taken. -/
def NodeMap.creationType {P : Type} (points : NodeMap P Ty) (prog : OwnProgram Ty)
    (p : P) (kind : ObjKind) : Option Ty := do
  match points.node p with
  | some (fn, j) =>
    let b ← prog[fn]?
    let node ← b.nodes[j]?
    let .share _ _ t ← node.evs.getLast? | none
    return t
  | none =>
    let atPoint ← points.supplied p
    guard atPoint.entry
    let (op, t) ← atPoint.creation
    guard (op == kind.creatorName)
    return t

omit [DecidableEq Ty] in
theorem NodeMap.creationType_of_share {P : Type} {points : NodeMap P Ty} {prog : OwnProgram Ty}
    {p : P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {x : String} {src : Src Ty} {t : Ty}
    (point : points p = some (fn, j)) (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (share : node.evs.getLast? = some (.share x src t)) (kind : ObjKind) :
    points.creationType prog p kind = some t := by
  simp [NodeMap.creationType, point, body, atNode, share]

/-- Each creation at this machine uses the walk of its declared type. -/
abbrev CreationsWalkAt {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    OrderedFrame c env m s st f →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.create k w v d n) →
    ∃ t, nodeOf.creationType prog f.point k = some t ∧ w = releaseWalk tc t

/-- Every creation a step of a running frame makes carries, as a function,
the derived walk of its declared content type [STOR-3]: the
walk the object's end of life applies to whatever value the object then
holds. A function is no value a step can compare, so this is a premise of its
own beside `stepRealizes`, which compares the walk at the created value. -/
def CreationsWalkTheirType {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) : Prop :=
  ∀ (m : Machine P), CreationsWalkAt c env tc prog nodeOf m

/-- Whether what the environment gives the control a node ends with is of its
declared type's shape: the value of the next input of the frame's context is
of the type of the input's binding [EXEC-7]; and the outcome of the context's
next host call is of the host function's result type, and each value the host
writes is of the type of the place it goes to (`hostWriteTargets`) [HOST-2].
The host may give fewer values than places. -/
def controlValuesFit {P : Type} (env : Env) (c : Ctx Ty) (val : Valuation) (prog : OwnProgram Ty)
    (node : Node Ty) (store : Store) (m : Machine P) (f : Frame P) : Control P → Bool
  | .input _ _ =>
    match node.evs.getLast? with
    | some (.input _ t) => ownedFits c.tc t (env.inputs.inputValue f.origin (m.counts f.origin).inputs)
    | _ => true
  | .host _ args _ _ _ _ =>
    let k := (m.counts f.origin).hostCalls
    match node.evs.getLast? with
    | some e =>
      match e.callee.bind (fun x => prog[x.1]?), hostPassed c val store f.act e args with
      | some cb, some hs =>
        cb.results.head?.any (ownedFits c.tc · (env.inputs.hostOutcome f.origin k)) &&
          ((hostWriteTargets c.tc cb hs).zip (env.inputs.hostWrites f.origin k)).all fun ((_, t), v) =>
            t.any (ownedFits c.tc · v)
      | _, _ => true
    | none => true
  | _ => true

/-- The host values supplied to the rows running here have their declared shapes. -/
abbrev HostValuesFitAt {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P) (fn j : Nat) (b : Body Ty) (node : Node Ty),
    OrderedFrame c env m s st f → st.completed = false →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
    nodeOf f.point = some (fn, j) → prog[fn]? = some b → b.nodes[j]? = some node →
    controlValuesFit env { tc, pr := pr fn, body := b, node := j, counted := countedAt b j }
      (val m f) prog node store m { f with act := f.readAct } ctl = true

/-- Every value the environment gives a step of an execution is owned and of
its declared type's shape (`controlValuesFit`). The row's own checks
(`stepRealizes`) read no environment, so this is a premise beside them. It
follows from what the host and the inputs of an execution promise
(`HostMeets`, `Safety.lean`), which #1225 derives it from. That a value holds
no handle to a program's object is no part of it: a handle's type asks for a
handle. -/
def HostValuesFit {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m : Machine P), HostValuesFitAt c env tc pr prog nodeOf val m

/-- A creation that actually ran in this environment, identified by the
origin and its count before the step [EXEC-2], or one of an object that
exists before the entry starts, whose state's type `nodeOf` gives. The
continuation rules out creations on a branch that cannot lead to the machine
in question. -/
def CreatedAs {C P : Type} [Code C P] (c : C) (env : Env) (prog : OwnProgram Ty)
    (nodeOf : NodeMap P Ty) (m : Machine P) (o : ObjId) (t : Ty) : Prop :=
  StartedAs c nodeOf o t ∨
  ∃ (before next : Machine P) (s : StrandId) (st : Strand P) (f : Frame P)
    (store : Store) (es : List RowEvent) (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place)
    (n : P), RunningFrame c env before s st f ∧
    execRow st.reach (Code.rowAt c f.point f.act) before.store [] = .ok store es (.create k w v d n) ∧
    nodeOf.creationType prog f.point k = some t ∧
    o = (f.origin, (before.counts f.origin).creations) ∧ stepBy c env before s = some next ∧
    Reaches c env next m

omit [DecidableEq Ty] in
/-- A further step of the execution keeps what an object was created as. -/
theorem CreatedAs.later {C P : Type} [Code C P] {c : C} {env : Env} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {m m' : Machine P} {o : ObjId} {t : Ty} {src : StepSource}
    (h : CreatedAs c env prog nodeOf m o t) (step : stepAt c env m src = some m') :
    CreatedAs c env prog nodeOf m' o t := by
  rcases h with start | ⟨before, next, s, st, f, store, es, k, w, v, d, n, run, row, origin, key, taken, path⟩
  · exact .inl start
  · exact .inr ⟨before, next, s, st, f, store, es, k, w, v, d, n, run, row, origin, key, taken, path.tail step⟩

/-- At a begin, take the actual control's objects, its target and those
beside it, and the bindings in the store left by this row. The objects need
not be available yet. -/
def beginCapture {C P : Type} [Code C P] (c : C) (m : Machine P) (st : Strand P) :
    Option (Frame P × Store × List ObjId) :=
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok store _ (.atomicBegin o h _) => some (f, store, h.held o)
    | _ => none
  | _, _, _ => none

/-- The statement at the top frame's point: its bindings, each with the place
of its handle. -/
def statementAt {P : Type} (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (f : Frame P) :
    Option (Body Ty × List (String × RPlace Ty)) := do
  let (fn, j) ← nodeOf f.point
  let b ← prog[fn]?
  let node ← b.nodes[j]?
  let .atomicBegin x p g ← node.evs.getLast? | none
  return (b, g.named x p)

/-- For one object of a begin and a type it was created with, check that some
binding of the statement names the object, and the handle and the declaration
of each that does, and all declarations available to `stackRootTy`. A
representation or a release walk can fit several types. -/
def beginAtType {P : Type} (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (frames : List (Frame P)) (f : Frame P) (store : Store) (o : ObjId) (t : Ty) : Bool :=
  match statementAt prog nodeOf f with
  | none => false
  | some (b, named) =>
    (named.any fun (x, _) => boundState store f.act x == some ⟨.state o, []⟩) &&
    (named.all fun (x, p) => boundState store f.act x != some ⟨.state o, []⟩ ||
      (b.placeTy tc p).bind tc.state == some t && b.decl? x == some (t, .ref)) &&
    frames.all fun g =>
      ((nodeOf g.point).bind fun (fn, _) => prog[fn]?).all fun body =>
        body.atomicBinders.all fun y =>
          boundState store g.act y != some ⟨.state o, []⟩ || body.decl? y == some (t, .ref)

/-- The cut immediately before `atomicStep` calls `evalTest`, including
tests that are false and attempts that read the words again [SHARE-3].
Another holder can still be restoring a state while this strand waits. Each
state of the statement fits the type of a binding that names it. -/
def guardStateFit {P : Type} (tc : TypeCells Ty) (prog : OwnProgram Ty)
    (nodeOf : NodeMap P Ty) (m : Machine P) (st : Strand P) : Bool :=
  match st.pending, st.mode with
  | [], .atomic o h seen _ =>
    (h.words[seen.length]?).isSome || (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) ||
      match st.frames.head?.bind (statementAt prog nodeOf) with
      | some (b, named) =>
        (h.held o).all fun i => named.any fun (x, _) =>
          (st.frames.head?.bind fun f => boundState m.store f.act x) == some ⟨.state i, []⟩ &&
            match b.decl? x with
            | some (t, .ref) => holdsFitExcept tc m.store t ⟨.state i, []⟩ []
            | _ => false
      | none => false
  | _, _ => true

/-- Whether one of reference variable `g`'s locations selects, under a
valuation, the reference its binding holds in a store (`locHolds`): what a
frame's agreement asks of a variable the state holds valid (`frameAgrees`). -/
def holderSelected (tc : TypeCells Ty) (val : Valuation) (store : Store) (act : ActId) (g : Holder Ty) : Bool :=
  match store.root? (.binding act g.name) with
  | some held =>
    match held.targets with
    | some ts => g.targets.any fun l => locHolds tc val store act l ts held.base
    | none => false
  | none => false

/-- How the valuation `v'` a frame has after a step relates to the valuation
`v` the frame of its activation had before it, for the reference variables the
state `a` on entry to its node holds valid, in the store and activation the
frame agrees in. A variable of `rebound`, one the loop whose head the node is
may rebind, names opaque identities the head gives its captured offsets
[REF-1]: these take in each arrival the values of what the variable holds, so
`v'` makes one of its locations select what it holds wherever some valuation
does. Every other valid variable keeps the value its formation read for
each symbol in its locations [REF-1]. This includes a cover's anchor and
its suffix, which the target sharing invariant reads from the target, and the
symbols of each key set it depends on [PRE-1], but those a loop head gave a
key set, which a valuation of that key set's own reads (`KeyVals`).
`HeaderLayouts` checks the same substitution for typed known paths. -/
def CapturesCarried (tc : TypeCells Ty) (rebound : List String) (a : AState Ty) (v v' : Valuation)
    (store : Store) (act : ActId) : Prop :=
  ∀ g ∈ a.holders, g.invalid = none →
    (g.name ∈ rebound → (∃ w, holderSelected tc w store act g = true) → holderSelected tc v' store act g = true) ∧
    (g.name ∉ rebound → (∀ l ∈ g.targets, ∀ i ∈ l.syms, v' i = v i) ∧
      ∀ d ∈ g.dependencies, ∀ i ∈ d.selector.syms, i.keyed = false → v' i = v i)

/-- For a rebound variable the offsets must select its actual places
through compatible storage bases whenever some assignment of the
offsets does so. This condition reads only the known path in one
store, independently of any target identity or map. -/
def holderLocated (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (g : Holder Ty) : Bool :=
  match s.root? (.binding act g.name) with
  | some held =>
    match held.targets with
    | some ts => g.targets.any fun l =>
      locHolds tc val s act l ts held.base && l.knownTyped tc val s rt act
    | none => false
  | none => false

/-- Whether a reference selects places in the value of a frozen object
[SHARE-1]. -/
def Held.intoFrozen : Held → Bool
  | .ref q _ => q.root.isFrozen
  | .range b _ _ => b.root.isFrozen
  | .owned _ => false

/-- Whether a step can lie on a resolved location: no referent step and no
part of a window [REF-1, TYPE-10]. -/
def StepR.placed : StepR Ty → Bool
  | .deref | .part .. => false
  | _ => true

/-- Whether a reference may record a place of type `t` as one it depends on: a
key set [PRE-1], or a handle of a frozen object [SHARE-1]. -/
def TypeCells.selects (tc : TypeCells Ty) (t : Ty) : Bool :=
  tc.keySet t || tc.handle t && (tc.object t).any (·.1 == .frozen)

/-- Location `k` of a key set or a handle that a reference variable of body `b`
depends on selects place `q`, as a loop head describes such a location: it
starts at a parameter, a binding, a constant or the state of a statement of
`b`, its steps are formed, and a cover has an identity of the head's own for
such places and no suffix [REF-1]. -/
def Loc.standsAt (tc : TypeCells Ty) (b : Body Ty) (v : Valuation) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (q : Place) (k : Loc Ty) : Bool :=
  ((match k.known.root with
    | .state n => b.atomicBinders.contains n
    | _ => true) &&
   (match k with
    | .path _ => true
    | .cover _ t suf _ => machineName t.2 && suf.isEmpty)) &&
    (k.known.steps.all StepR.placed && (locHolds tc v s act k [q] none && k.knownTyped tc v s rt act))

/-- The outer handle used by a path into frozen storage [REF-1]. A
parameter already inside that storage inherits its caller's dependency.
A covered crossing checks the recorded place under the known prefix. -/
def Loc.viaHandle (tc : TypeCells Ty) (b : Body Ty) (v : Valuation) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (held : Held) (l : Loc Ty) : Bool :=
  (rootSel s act l.known.root).any (fun z => (z.capture []).intoFrozen) ||
    l.handlePart.any fun k => held.selectors.any fun q =>
      (k.standsAt tc b v s rt act q && (RowEdit.addressTy tc s rt q).any fun t => tc.selects t && tc.handle t) &&
      ((held.targets.getD []).all (q.enters s) && held.basePlace.all (q.enters s))

/-- At a rebound target the same assignment must select the frozen
places and the handle captured when the reference was formed [REF-1].
Two handles of one object need not survive the same writes [REF-2]. -/
def holderWithHandle (tc : TypeCells Ty) (b : Body Ty) (v : Valuation) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (g : Holder Ty) : Bool :=
  (s.root? (.binding act g.name)).any fun held =>
    held.intoFrozen && g.targets.any fun l =>
      locHolds tc v s act l (held.targets.getD []) held.base && l.viaHandle tc b v s rt act held

/-- A recorded handle that some assignment of a rebound variable's offsets
selects through a location that enters a frozen value is one the activation
was passed, or one the arrival's values select: through such a location, or as
a part of a key set's dependency, which has values of its own (`KeyVals`). A
reference can record a key set's handle beside its own, and an assignment can
take the one for the other. -/
def recordedCarried (tc : TypeCells Ty) (b : Body Ty) (v : Valuation) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (g : Holder Ty) : Prop :=
  ∀ held, s.root? (.binding act g.name) = some held → ∀ q ∈ held.selectors, q.root.isFrozen = false →
    (∃ w, ∃ l ∈ g.targets, ∃ k, l.handlePart = some k ∧ k.standsAt tc b w s rt act q = true) →
    EntryKey s b act q ∨ ∃ k ∈ g.supports, ∃ w, KeyVals v w ∧ k.standsAt tc b w s rt act q = true

/-- What an arrival at a loop head owes of the offsets the head gave a variable
of body `b` that the loop may rebind, beside `CapturesCarried`: where some
assignment selects what the variable holds outside every frozen value through
typed storage (`holderLocated`), or a frozen value together with the handle recorded for it
(`holderWithHandle`), the arrival's values do too, and they keep each recorded
handle (`recordedCarried`) [REF-1, SHARE-1]. -/
def HeaderLayouts (tc : TypeCells Ty) (b : Body Ty) (rb : List String) (a : AState Ty) (v : Valuation)
    (s : Store) (rt : Root → Option Ty) (act : ActId) : Prop :=
  ∀ g ∈ a.holders, g.invalid = none → g.name ∈ rb →
    (((s.root? (.binding act g.name)).any Held.intoFrozen && b.isRef g.name) = false →
      (∃ w, holderLocated tc w s rt act g = true) → holderLocated tc v s rt act g = true) ∧
    (b.isRef g.name = true →
      (∃ w, holderWithHandle tc b w s rt act g = true) → holderWithHandle tc b v s rt act g = true) ∧
      recordedCarried tc b v s rt act g

/-- Transport of captured symbols across this edge, including frames that wait. -/
abbrev CapturesKeptOn {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m m' : Machine P) (src : StepSource) : Prop :=
  ∀ (t t' : StrandId) (st st' : Strand P) (g g' : Frame P),
    Reaches c env (Machine.start c) m → NoneTaken m' → src ≠ .terminate → stepAt c env m src = some m' →
    m.strand? t = some st → g ∈ speakers st.frames → m'.strand? t' = some st' → g'.readAct = g.readAct →
    (∀ rest, speakers st'.frames = g' :: rest →
      ∀ fn j b a, nodeOf.stateNode g'.point = some (fn, j) → prog[fn]? = some b →
      (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried tc (reboundAt b j) a (val m g) (val m' g') m'.store g'.readAct ∧
      HeaderLayouts tc b (reboundAt b j) a (val m' g') m'.store
        (stackRootTy prog nodeOf (readFrames nodeOf st'.frames) m'.store) g'.readAct) ∧
    (∀ rest g0 rest', speakers st.frames = g :: rest → speakers st'.frames = g0 :: rest' → g' ∈ rest' →
      ∀ fn j b a, nodeOf.stateNode g'.point = some (fn, j) → prog[fn]? = some b →
      (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried tc (reboundAt b j) a (val m g) (val m' g') m'.store g'.readAct ∧
      HeaderLayouts tc b (reboundAt b j) a (val m' g') m'.store
        (stackRootTy prog nodeOf (readFrames nodeOf st'.frames) m'.store) g'.readAct) ∧
    (∀ g0 rest g1 rest', speakers st.frames = g0 :: rest → g ∈ rest → speakers st'.frames = g1 :: rest' →
      g' ∈ rest' → val m' g' = val m g)

/-- A step of a run carries the values of the captured symbols a frame's
valid references name (`CapturesCarried`), against the frame of the same activation
in the machine the step starts from: for the first frame of a strand, and for
a frame that waits after the step and ran before it, as a call leaves its
caller, with the state on entry to the frame's node; and a frame that waits
before and after the step keeps the value of every symbol. A captured symbol
keeps the value its formation read [REF-1], and a step may give a symbol no
valid reference names a new value, as one formation of a loop's body does in
each iteration; a loop head's identities take the values of what the
variables the loop may rebind hold on each arrival (`reboundAt`). The host's
production of an outcome is such a step too: it forms no reference, so it owes
what another strand's step does. It holds where the code gives each formation
its own symbols. -/
def CapturesKept {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m m' : Machine P) (src : StepSource), CapturesKeptOn c env tc pr prog nodeOf val m m' src

/-- The subscript cells are lawful: a cell that says distinct offsets select
distinct slots (`injective`) does so below a window's length whenever the
length is at most the capacity, the form of part L3's `SlotMapInjective`. -/
def LawfulSubscripts (tc : TypeCells Ty) : Prop :=
  ∀ t, (tc.subscript t).injective = true → ∀ h c n, n ≤ c →
    ∀ i k, i < n → k < n → (tc.subscript t).slot h c i = (tc.subscript t).slot h c k → i = k

/-- An earlier segment ends at or before a later segment starts [OP-13].
Successive empty segments may have the same boundary. -/
def OrderedExtents (extent : Owned → Nat → Option (Nat × Nat)) : Prop :=
  ∀ v i j a b a' b', i < j → extent v i = some (a, b) → extent v j = some (a', b') → b ≤ a'

/-- The cells of the type property table chapter 7 reads are lawful
[TYPE-12]. In a type with an element type, every offset below the capacity
selects a slot below it, and two such offsets select one slot only when they
are equal, so a release walks each element once [STOR-3]. This is said of the
slot map itself, whatever the row's `injective` promises a judgment
(`LawfulSubscripts`). A view of a map's entries has no slots of its own: its
offsets reach the map's keyed slots, which the walk takes in an order
that is an input of the execution [PRE-1].
A type whose row gives a range kind, is paged or is a run of segments
has an injective slot map, so that the elements a range, a page, a
segment or `all` selects are distinct slots. A segment's extent in a
run of segments of [WIN-1]'s shape lies within its element total
(`storedTotal`), and distinct segments have ordered extents [OP-4, OP-13].
Construction fixes the boundaries [OP-13, REF-4]. Editing an element or
any part of it preserves every extent, even while a take leaves a hole.
Replacing the entire run may give it different boundaries.
No primitive type is a handle [TYPE-1], so a primitive value owns
nothing where a binding stays live or is overwritten (`scopesClosed`,
`resultsLandDead`), and none is a key set [PRE-1], so an ordinary store to a
primitive leaf writes no key set. A descriptor word's type is primitive
[WIN-1] and its values are the `u64`s, so the integer a read of a storage's
`len` finds is of the read's type, and one less than a positive `len` is a
length. A window's slot map is injective and a window is no run of segments
[WIN-1], so taking the last element empties exactly the slot that lowering
`len` gives up. Part L3, which models the table, discharges these facts. -/
def LawfulCells (tc : TypeCells Ty) : Prop :=
  LawfulSubscripts tc ∧
  (∀ t, (tc.elem t).isSome = true → ∀ h c, (∀ i, i < c → (tc.subscript t).slot h c i < c) ∧
    ∀ i k, i < c → k < c → (tc.subscript t).slot h c i = (tc.subscript t).slot h c k → i = k) ∧
  (∀ t, tc.rangeKind t ≠ none → (tc.subscript t).injective = true) ∧
  (∀ t, 0 < tc.pageSize t → (tc.subscript t).injective = true) ∧
  (∀ t, tc.segmented t = true → (tc.subscript t).injective = true ∧
    (∀ (v : Owned) (i a b : Nat), windowShaped tc t v = true → tc.segmentExtent t v i = some (a, b) →
      ∃ n, storedTotal v = some n ∧ a ≤ b ∧ b ≤ n) ∧
    (∀ (v v' : Owned) (j : Nat) (rest : Path) (w : Option Owned),
      v.setAt (Layout.slots :: j :: rest) w = some v' → ∀ i, tc.segmentExtent t v i = tc.segmentExtent t v' i) ∧
    OrderedExtents (tc.segmentExtent t)) ∧
  (∀ t, tc.primitive t = true → tc.handle t = false ∧ tc.keySet t = false) ∧
  tc.primitive tc.word = true ∧
  (∀ t, tc.window t = true → (tc.subscript t).injective = true ∧ tc.segmented t = false) ∧
  ∀ v, tc.scalar tc.word v = v.isInt 64 false

omit [DecidableEq Ty] in
/-- A slot edit preserves both the extent of each segment and which indices have one. -/
theorem LawfulCells.segmentExtent_setAt {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (ht : tc.segmented t = true) {v v' : Owned} {j : Nat} {rest : Path} {w : Option Owned}
    (edit : v.setAt (Layout.slots :: j :: rest) w = some v') (i : Nat) :
    tc.segmentExtent t v i = tc.segmentExtent t v' i :=
  (h.2.2.2.2.1 t ht).2.2.1 v v' j rest w edit i

omit [DecidableEq Ty] in
theorem LawfulCells.segmentExtent_ordered {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (ht : tc.segmented t = true) : OrderedExtents (tc.segmentExtent t) :=
  (h.2.2.2.2.1 t ht).2.2.2

omit [DecidableEq Ty] in
/-- Sharing even one offset of the run identifies the segment, since
the extents are ordered [OP-13, REF-4]. -/
theorem LawfulCells.segmentIndex_eq {tc : TypeCells Ty} (h : LawfulCells tc) {t : Ty}
    (ht : tc.segmented t = true) {v : Owned} {i j a b c d k : Nat}
    (hi : tc.segmentExtent t v i = some (a, b))
    (hj : tc.segmentExtent t v j = some (c, d)) (left : a ≤ k ∧ k < b) (right : c ≤ k ∧ k < d) :
    i = j := by
  have ord := h.segmentExtent_ordered t ht
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := ord v i j a b c d lt hi hj
    omega
  · exact eq
  · have := ord v j i c d a b gt hj hi
    omega

omit [DecidableEq Ty] in
/-- The capacity bound supplied by the type table, independent of injectivity. -/
theorem LawfulCells.slot_lt {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (he : (tc.elem t).isSome = true) (head cap i : Nat) (hi : i < cap) :
    (tc.subscript t).slot head cap i < cap := (h.2.1 t he head cap).1 i hi

omit [DecidableEq Ty] in
/-- Distinct offsets below the capacity select distinct slots, whether or not
the row promises it to a judgment. -/
theorem LawfulCells.slot_inj {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (he : (tc.elem t).isSome = true) (head cap i k : Nat) (hi : i < cap) (hk : k < cap)
    (eq : (tc.subscript t).slot head cap i = (tc.subscript t).slot head cap k) : i = k :=
  (h.2.1 t he head cap).2 i k hi hk eq

omit [DecidableEq Ty] in
/-- A primitive type cannot be a handle type [TYPE-1]. -/
theorem LawfulCells.primitive_not_handle {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (ht : tc.primitive t = true) : tc.handle t = false := (h.2.2.2.2.2.1 t ht).1

omit [DecidableEq Ty] in
/-- A primitive type cannot be a key set's type [PRE-1]. -/
theorem LawfulCells.primitive_not_keySet {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (ht : tc.primitive t = true) : tc.keySet t = false := (h.2.2.2.2.2.1 t ht).2

omit [DecidableEq Ty] in
/-- A descriptor word's type is primitive [WIN-1]. -/
theorem LawfulCells.word_primitive {tc : TypeCells Ty} (h : LawfulCells tc) :
    tc.primitive tc.word = true := h.2.2.2.2.2.2.1

omit [DecidableEq Ty] in
/-- A window's slot map is injective and a window is no run of segments
[WIN-1]. -/
theorem LawfulCells.window_slots {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (ht : tc.window t = true) : (tc.subscript t).injective = true ∧ tc.segmented t = false :=
  h.2.2.2.2.2.2.2.1 t ht

omit [DecidableEq Ty] in
/-- The values of a descriptor word's type are the `u64`s [WIN-1]. -/
theorem LawfulCells.word_scalar {tc : TypeCells Ty} (h : LawfulCells tc) (v : Owned) :
    tc.scalar tc.word v = v.isInt 64 false := h.2.2.2.2.2.2.2.2 v

/-- At one machine, every object a strand's atomic statement holds or has
begun on lives: the statement counts as one handle of each until it
completes, so the object stays live until then [SHARE-2, EXEC-2]. -/
def Machine.statementsLive {P : Type} (m : Machine P) : Prop :=
  ∀ st ∈ m.strands, ∀ (o : ObjId), (o ∈ st.holding ∨ st.mode.begun o = true) →
    ∃ ob, m.obj? o = some ob ∧ ob.live = true

/-- Each handle the store of a machine holds names a live object, which counts
it: an object ends its life only after its last handle has ended [EXEC-2,
SHARE-2]. -/
def Machine.handlesLive {P : Type} (m : Machine P) : Prop :=
  ∀ h ∈ m.store.roots, ∀ o ∈ h.2.handleList, ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ ob.handles ≠ 0

/-- `Machine.handlesLive` decided (`handlesLiveB_iff`). -/
def handlesLiveB {P : Type} (m : Machine P) : Bool :=
  m.store.roots.all fun h => h.2.handleList.all fun o => (m.obj? o).any fun ob => ob.live && ob.handles != 0

theorem handlesLiveB_iff {P : Type} {m : Machine P} : handlesLiveB m = true ↔ m.handlesLive := by
  simp only [handlesLiveB, Machine.handlesLive, List.all_eq_true]
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun o => forall_congr' fun _ => ?_
  cases m.obj? o <;> simp

/-- Whether the row of frame `f` leaves no handle but those the store held
before it: a row moves handles, and only the control after it makes one
[EXEC-2]. -/
def rowHandlesHeld {P C : Type} [Code C P] (c : C) (m : Machine P) (st : Strand P) (f : Frame P) : Bool :=
  match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | .ok store _ _ => store.roots.all fun h => h.2.handleList.all fun o => m.store.roots.any (·.2.handleList.contains o)
  | .stuck _ => true

/-- `Machine.statementsLive` decided at one machine
(`statementObjectsLiveB_iff`). -/
def statementObjectsLiveB {P : Type} (m : Machine P) : Bool :=
  m.strands.all fun st =>
    st.holding.all (fun o => (m.obj? o).any (·.live)) &&
      match st.mode with
      | .atomic o h _ _ => (h.held o).all fun i => (m.obj? i).any (·.live)
      | _ => true

/-- An object the machine has, and that lives. -/
theorem Machine.obj_any_live {P : Type} (m : Machine P) (o : ObjId) :
    (m.obj? o).any (·.live) = true ↔ ∃ ob, m.obj? o = some ob ∧ ob.live = true := by
  cases m.obj? o with
  | none => simp
  | some ob => simp

theorem statementObjectsLiveB_iff {P : Type} (m : Machine P) :
    statementObjectsLiveB m = true ↔ m.statementsLive := by
  unfold statementObjectsLiveB Machine.statementsLive
  simp only [List.all_eq_true, Bool.and_eq_true]
  constructor
  · intro h st hst o ho
    have hs := h st hst
    rcases ho with ho | ho
    · exact (m.obj_any_live o).mp (hs.1 o ho)
    · revert hs ho
      cases st.mode with
      | atomic t h _ _ =>
        intro hs ho
        exact (m.obj_any_live o).mp (List.all_eq_true.mp hs.2 o (by simpa [Mode.begun] using ho))
      | run => intro _ ho; simp [Mode.begun] at ho
      | joining _ _ _ => intro _ ho; simp [Mode.begun] at ho
      | host _ _ _ _ _ => intro _ ho; simp [Mode.begun] at ho
  · intro h st hst
    refine ⟨fun o ho => (m.obj_any_live o).mpr (h st hst o (.inl ho)), ?_⟩
    have hb : ∀ o, st.mode.begun o = true → (m.obj? o).any (·.live) = true :=
      fun o ho => (m.obj_any_live o).mpr (h st hst o (.inr ho))
    revert hb
    cases st.mode with
    | atomic t h _ _ => intro hb; exact List.all_eq_true.mpr fun o ho => hb o (by simp [Mode.begun, ho])
    | run => intro _; rfl
    | joining _ _ _ => intro _; rfl
    | host _ _ _ _ _ => intro _; rfl

/-- Every machine an execution reaches, ended or not, keeps live each object
a strand's atomic statement holds or has begun on (`Machine.statementsLive`),
as [SHARE-2] states. Part L12's `HeldObjectsLive` concludes it of an
execution that counts every handle at every machine it passes through; a
walk of every interleaving checks it of one code
(`statementObjectsLive_of_walk`). -/
def StatementObjectsLive {C P : Type} [Code C P] (c : C) (env : Env) : Prop :=
  ∀ m : Machine P, Reaches c env (Machine.start c) m → m.statementsLive

/-- Whether the state a strand's end of life is about to deliver to the
binding of a close is whole and of the type that binding is an option of
[EXEC-2, PRE-1]: where the strand owes an end of life with a receiver first,
and the receiver's binding is declared by the body its top frame runs, with the
variants of a close's result (`closeResult`). The state lies in the object from
the close's step to this one, while other strands go on. -/
def deliveredStateFit {P : Type} (tc : TypeCells Ty) (prog : OwnProgram Ty)
    (nodeOf : NodeMap P Ty) (m : Machine P) (st : Strand P) : Bool :=
  match st.pending, st.frames with
  | .endOfLife o (some ⟨.binding _ x, []⟩) :: _, f :: _ =>
    match ((nodeOf f.point).bind fun (fn, _) => prog[fn]?).bind (·.decl? x) with
    | some (tx, .own) =>
      match tc.variants tx with
      | [[], [t]] => (m.obj? o).all fun ob => holdsFitExcept tc m.store t ⟨ob.kind.root o, []⟩ []
      | _ => true
    | _ => true
  | _, _ => true

/-- At machine `m` the state of each shared object fits the type its
statement's binding declares wherever a guard is about to read it or a row
hands it back [SHARE-2, SHARE-3], and the type a close's result is an option of
wherever a close is about to receive it [EXEC-2]. The facts are independent of frame agreement
and of the selection of any holder. -/
structure StatesFit {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop where
  /-- A guard about to be tested reads a whole state of its statement's type
  (`guardStateFit`). -/
  guardFit : m.ended = none → ∀ st ∈ m.strands, guardStateFit tc prog nodeOf m st = true
  /-- A row leaves the state its frame's statement has open whole, but for the
  pending result of a consuming update (`openStateFit`). -/
  openFit : ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), RunningFrame c env m s st f →
    nodeOf f.point = some (fn, j) →
    rowStateFit (nodeAt? tc prog pr fn j) m.store f.readAct
      (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true
  /-- The state a close receives is of the type its result is an option of
  (`deliveredStateFit`). -/
  closeFit : m.ended = none → ∀ st ∈ m.strands, deliveredStateFit tc prog nodeOf.stateNode m st = true

/-- At machine `m` the state of each shared object fits the type it was
created with wherever a statement is about to read it or hand it back
(`StatesFit`), where a begin names its object at that type. -/
structure ContentsFit {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop extends StatesFit c env tc pr prog nodeOf m where
  /-- A begin names objects some creation made, each at every type a creation
  on a path to `m` made it with (`beginAtType`). Key membership is required
  even before recovering a creation from realization. -/
  beginType : m.ended = none → ∀ st ∈ m.strands, ∀ f after os, beginCapture c m st = some (f, after, os) → ∀ o ∈ os,
    m.walks.any (·.1 == o) = true ∧
      ∀ t, CreatedAs c env prog nodeOf m o t →
        beginAtType tc prog nodeOf (readFrames nodeOf st.frames) { f with act := f.readAct } after o t = true

/-- At machine `m` a row that begins a statement does so where no frame of its
strand names state, and a row of a frame passed a state of its caller's
reaches that state through no statement of its own (`rowOutsideState`)
[SHARE-2, WAIT-1]. -/
def OutsideState {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), RunningFrame c env m s st f →
    nodeOf f.point = some (fn, j) →
    rowOutsideState (nodeAt? tc prog pr fn j) (nodeAt? tc prog pr) nodeOf m.store f.readAct
      (readFrames nodeOf st.frames) (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true

/-- Each typed occurrence requires its own content fit [SHARE-1]. -/
def FrozenFits (tc : TypeCells Ty) (rt : Root → Option Ty) (s : Store) : Prop :=
  ∀ (o : ObjId) (T : Ty), RowEdit.FrozenOccurrence tc s rt o T →
    ∃ v, s.root? (.frozen o) = some (.owned v) ∧ fitsTy tc T v = true

omit [DecidableEq Ty] in
theorem FrozenFits.of_reachTy {tc : TypeCells Ty} {rt : Root → Option Ty} {s : Store}
    (fit : FrozenFits tc rt s) (hs : List Place) (o : ObjId) (T : Ty)
    (found : RowEdit.reachTy tc s rt hs (.frozen o) = some T) :
    ∃ v, s.root? (.frozen o) = some (.owned v) ∧ fitsTy tc T v = true :=
  fit o T (.of_reachTy found)

/-- In the store of machine `m`, seen from any strand, and between the accesses
of a row of it, the value of a frozen object fits the type each stored handle of it names [SHARE-1, SHARE-3]: no access writes the value, and an object with a
handle lives. -/
def FrozenContentsFit {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (m : Machine P) : Prop :=
  (∀ (s : StrandId) (st : Strand P), m.strand? s = some st →
    FrozenFits tc (stackRootTy prog nodeOf (readFrames nodeOf st.frames) m.store) m.store) ∧
  ∀ (s : StrandId) (st : Strand P) (f : Frame P), RunningFrame c env m s st f →
    ∀ n u, rowStoreBefore c m st f n = some u → FrozenFits tc (stackRootTy prog nodeOf (readFrames nodeOf st.frames) u) u

/-- At machine `m` the word of a cell is there for as long as a handle of it is
[SHARE-3, STOR-3]: a handle stored at a place whose type, on the stack of a
strand (`stack`), is a cell's handle type names an object whose word the store
has. -/
def WordsThereOn {P : Type} (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (stack : Strand P → List (Frame P)) (m : Machine P) : Prop :=
  m.ended = none → ∀ st ∈ m.strands, ∀ (q : Place) (o : ObjId) (t : Ty),
    m.store.get? q = some (.owned (.handle o)) →
    RowEdit.addressTy tc m.store (stackRootTy prog nodeOf (stack st) m.store) q = some t → tc.namesWord t = true →
    (m.store.root? (.word o)).isSome = true

/-- `WordsThereOn` at the types a strand's stack gives a member's bindings where
they are read, in the activation that launched it. -/
def WordsThere {P : Type} [PointReading P] (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop :=
  WordsThereOn tc prog nodeOf (fun st => readFrames nodeOf st.frames) m

/-- What a proof about a run may take of a machine the run has passed, beside
the realization, which speaks of rows alone: the facts about shared objects no
single row shows. A fact added here reaches every such proof, and
`reached_of_realizes` owes it at the start and after each step. -/
structure MachineFacts {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop where
  /-- The objects atomic statements hold or have begun on live. -/
  statementsLive : m.statementsLive
  /-- The strand of a begin names no state, and a frame passed a state reaches
  it through no statement of its own. -/
  outsideState : OutsideState c env tc pr prog nodeOf m
  /-- The states of the objects fit their creation types. -/
  contents : ContentsFit c env tc pr prog nodeOf m
  /-- Frozen values fit the types obtained through their handles. -/
  frozen : FrozenContentsFit c env tc prog nodeOf m
  /-- The objects the stored handles name live, and count a handle. -/
  handles : m.ended = none → m.handlesLive
  /-- A row makes no handle. -/
  rowHandles : ∀ (s : StrandId) (st : Strand P) (f : Frame P), RunningFrame c env m s st f →
    rowHandlesHeld c m st f = true
  /-- The word of each cell with a handle in the store is there. -/
  words : WordsThere tc prog nodeOf m
  /-- The statement bindings of a running frame that name one object are
  declared alike (`rowNamesAlike`). -/
  namesAlike : ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), RunningFrame c env m s st f →
    nodeOf f.point = some (fn, j) →
    rowNamesAlike (nodeAt? tc prog pr fn j) m.store f.readAct
      (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true

/-- Every machine an execution passes on its way to `m`, by whatever path and
`m` included, has the facts of `MachineFacts`. It says nothing of a later
machine, so these facts and those that rest on them at the machines before
are proved in one induction over the run (`reached_of_realizes`). -/
def PassedFacts {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop :=
  ∀ m₀ : Machine P, Reaches c env (Machine.start c) m₀ → Reaches c env m₀ m →
    MachineFacts c env tc pr prog nodeOf m₀

/-- The rows a machine's running frames run realize the program. A running
frame is at a node, or it is a member at its end, which returns with nothing to
do. None runs a supplied window operation (`appliesNoWindow`): those points are
at no node, so a run the relation speaks of holds no window record. What a
caller's references keep across such an operation is owed apart (#2379). -/
def RowsRealize {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (rest : List (Frame P)),
    RunningFrame c env m s st f → st.frames = f :: rest →
    (PointsStay f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) ∧ appliesNoWindow c f rest = true) ∧
    ((∃ fn j, nodeOf f.point = some (fn, j) ∧
      frameRealizes tc (val m f) prog nodeOf pr fn j m.store (rowStoreBefore c m st f) f rest
        (m.counts f.origin).started (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true) ∨
    ∃ below tail, rest = below :: tail ∧
      MemberControl.ends nodeOf f below (Code.rowAt c f.point f.act) = true)

/-- Each positive separation answer at a running frame's node, at a machine
where no permission has been taken, has a covering comparison in that
frame, or pairs a reference parameter with a state the function opens
(`apartGround`). -/
def AnswersGroundedAt {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat),
    OrderedFrame c env m s st f → nodeOf f.point = some (fn, j) →
    ∀ p q, pr fn j (.apart p q) = true → ∃ b, prog[fn]? = some b ∧
      apartGround tc (pr fn j) b (val m f) m.store f.readAct p q = true

/-- What realization asks of the rows at one machine: the rows its running
frames run realize the program (`RowsRealize`) and its positive separation
answers have their grounds. A machine where a permission has been taken is
asked nothing. -/
abbrev RowsRealizeAt {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  (NoneTaken m → RowsRealize c env tc pr prog nodeOf val m) ∧ AnswersGroundedAt c env tc pr prog nodeOf val m

/-- A machine the execution stepped from before it reached `m`. -/
def StrictlyBefore {C P : Type} [Code C P] (c : C) (env : Env) (m u : Machine P) : Prop :=
  Reaches c env (Machine.start c) u ∧ ∃ v src, stepAt c env u src = some v ∧ Reaches c env v m

/-- The machines stepped from before `m` was reached and, where `now` holds,
`m` itself. An arrival at `m` has only the former; a step from `m` needs both. -/
def PassedBy {C P : Type} [Code C P] (c : C) (env : Env) (now : Prop) (m u : Machine P) : Prop :=
  StrictlyBefore c env m u ∨ (now ∧ u = m)

/-- Every machine on a path from the start to `m`, `m` included. -/
abbrev UpTo {C P : Type} [Code C P] (c : C) (env : Env) (m u : Machine P) : Prop :=
  PassedBy c env True m u

theorem UpTo.of_path {C P : Type} [Code C P] {c : C} {env : Env} {m u : Machine P}
    (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u m) : UpTo c env m u := by
  cases path with
  | refl => exact Or.inr ⟨trivial, rfl⟩
  | step _ v _ src step rest => exact Or.inl ⟨reach, v, src, step, rest⟩

/-- An edge on a path from the start to `m`. -/
def Crossed {C P : Type} [Code C P] (c : C) (env : Env) (m u : Machine P) (src : StepSource) (v : Machine P) : Prop :=
  Reaches c env (Machine.start c) u ∧ stepAt c env u src = some v ∧ Reaches c env v m

/-- What `RealizesProgram` says, of the rows at the machines `on` and the
steps `over` alone. The checks of the program and its entry follow no path.
A proof of one step takes it of the machines passed, so it asks nothing of a
later row. -/
def RealizesOn {C P : Type} [Code C P] [PointReading P] (on : Machine P → Prop)
    (over : Machine P → StepSource → Machine P → Prop) (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  accepted tc pr prog = true ∧ programFormed tc pr prog = true ∧ programArgsApart tc pr prog = true ∧
  callsTyped tc prog = true ∧ tailArgsFromParams tc pr prog = true ∧
  rowsCover tc pr prog = true ∧ writesFromRows prog = true ∧ refArgsApart tc pr prog = true ∧
  namesFormed prog = true ∧
  (nodeOf (Code.entry c) = some (0, 0) ∧ ∀ a, PointReading.act (Code.entry (P := P) c) a = a) ∧
  EntryRealized c tc prog nodeOf ∧
  (∀ m, on m → RowsRealizeAt c env tc pr prog nodeOf val m) ∧
  ((∀ m, on m → CreationsWalkAt c env tc prog nodeOf m) ∧
    ∀ m, on m → HostValuesFitAt c env tc pr prog nodeOf val m) ∧
  (∀ m m' src, over m src m' → CapturesKeptOn c env tc pr prog nodeOf val m m' src) ∧ LawfulCells tc

theorem RealizesOn.mono {C P : Type} [Code C P] [PointReading P] {on on' : Machine P → Prop}
    {over over' : Machine P → StepSource → Machine P → Prop} {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Machine P → Frame P → Valuation} (h : RealizesOn on over c env tc pr prog nodeOf val)
    (less : ∀ m, on' m → on m) (fewer : ∀ m src m', over' m src m' → over m src m') :
    RealizesOn on' over' c env tc pr prog nodeOf val := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rows, ⟨walks, values⟩, edges, cells⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun m at_ => rows m (less m at_),
    ⟨fun m at_ => walks m (less m at_), fun m at_ => values m (less m at_)⟩,
    fun m m' src at_ => edges m m' src (fewer m src m' at_), cells⟩

/-- Closes a goal that realization speaks of a machine a statement reads. -/
macro "realized_here" : tactic => `(tactic| first
  | exact fun _ => trivial
  | assumption
  | exact fun _ => Or.inr ⟨trivial, rfl⟩)

/-- Closes a goal that it speaks of every machine before the one reached. -/
macro "realized_past" : tactic => `(tactic| first
  | exact fun _ _ => trivial
  | assumption
  | exact fun _ before => Or.inl before)

/-- Code `c` realizes the accepted program `prog`, whose nodes are formed,
whose edges are the structural graph's, whose scopes agree where its edges
meet, whose controls write results only over places that own nothing,
whose rows name only reference parameters and whose atomic statements have
the construct table's form (`programFormed`), whose calls
keep a consumed argument apart from the others and whose exchanges keep the
reference of their second operand (`programArgsApart`), whose events and
place steps are typed (`callsTyped`),
whose self-tail calls pass only the function's reference parameters' places
(`tailArgsFromParams`), stay within their effect rows (`rowsCover`), record
their callees' substituted `writes` entries as their written paths
(`writesFromRows`) and keep a written entry apart from another parameter's
(`refArgsApart`). Where chapter 9's view describes the same program,
`viewsRealize` (`ViewsProof/Realized.lean`) derives five of these six premises
and `apartGround` from the judgments named in their doc comments; the sixth,
`writesFromRows`, no judgment gives, and it is a clause of the two views'
agreement (`viewsAgree`). `RealizesRest` (`ViewsStatements.lean`) is what is
left. Calls bind distinct names and source
names avoid the machine's bindings (`namesFormed`). That the program writes no
measure is the judgment's [TYPE-2] (`writesMeasure`). Its entry is node 0 of
the entry function. What its execution starts with is what a caller of that
function establishes (`EntryRealized`).

The execution clauses cover machines with `NoneTaken`, including the machine
about to launch the first group that takes its permission. At such a machine
each running frame either realizes its node under the valuation `val` of its
captured symbols or ends a member with an empty return (`MemberControl.ends`).
That return has no node. Its `memberEnd` names the node of the next frame
down, which reads the same activation. A node that joins every strand its
frame started joins none a binding statement started (`joinsTakeUnboundStarts`).
Each positive separation answer has a covering comparison in that frame
or pairs a reference parameter with a
state the function opens (`apartGround`), in addition to the
answer itself holding by `ProvesHolds`. Every creation carries its type's walk
(`CreationsWalkTheirType`), every value the environment gives a step is of its
declared type's shape (`HostValuesFit`) and the type cells are lawful
(`LawfulCells`). For the transport of captured symbols (`CapturesKept`),
`NoneTaken` applies to the machine the step leaves. The valuation is given with the
code. Parts L8 and L9 discharge what `CapturesKept` asks of the identities of
loop heads (`HeadDescriptionSelects`, `HeadIdentitiesKept`); what remains of
it is listed at `OwnershipPremises.realizes` (`SafetyPremises/Ownership.lean`);
part L3 discharges `LawfulCells`. Each is a
conjunct here, beside the others every statement takes, so that every
statement about runs has it. What holds of the shared objects themselves is no
part of it: a statement about a run takes it of the machines passed
(`MachineFacts`). At each reachable `NoneTaken` machine,
`InOrder.reached_of_realizes` proves the facts about shared objects and the
handle count under its additional premises. Among them, the rows preserve
handles and their types (`RowsKeepHandles`, `RowsKeepHandleTypes`), waiting
is formed (`WaitsFormed`), literals hold no handles (`literalsWithoutHandles`)
and states' contents fit (`StateContentsFit`). The machines after the
first taken launch and the reduction writes at the join remain for #2118. -/
def RealizesProgram {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  RealizesOn (fun _ => True) (fun _ _ _ => True) c env tc pr prog nodeOf val

/-- At one machine the answers at each running node hold. Symbols for a
value inside a key set may have any of the values `KeyVals` gives them. A
positive row answer compares paths that stand, as in `RowApartOn`. -/
def ProvesHoldsAt {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat),
    RunningFrame c env m s st f → nodeOf f.point = some (fn, j) →
    ∀ v, KeyVals (val m f) v → ∀ q, pr fn j q = true → q.answerHolds tc v m.store f.readAct = true

/-- The answers promised by the states [SAFE-2, STATE-1] and the row
(`KeptRowApartAt.all`) up to a machine where no permission has been taken.
This includes the machine about to take the first permission. -/
def ProvesHolds {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ m, NoneTaken m → ProvesHoldsAt c env tc pr nodeOf val m

/-- `ProvesHoldsAt` at every machine, those after a permission was taken
included, as `ProvesHoldsOfCover` gives it of code covered throughout. The
ownership results take `ProvesHolds` alone: a member running beside another
need not be covered by its state (#2118). -/
def FrameAnswersThroughout {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ m, ProvesHoldsAt c env tc pr nodeOf val m

/-- Whether a store holds each named constant a body of the program declares,
with a value of its declared type's shape: a reference may name a path rooted
at a named constant [REF-1], and a valid reference selects a place of its
type's shape. The statements take it of the store an execution starts with,
where a constant is bound before any step [CONST-2] to the value the code
gives it (`Machine.start`), so it holds there exactly when the code gives
each declared constant a value of its type's shape (`constantsHeld_start`),
and no step writes a constant (`Access.admitted`). -/
def constantsHeld (tc : TypeCells Ty) (prog : OwnProgram Ty) (st : Store) : Bool :=
  prog.all fun b => b.consts.all fun (c, t) =>
    match st.get? ⟨.constant c, []⟩ with
    | some (.owned v) => fitsTy tc t v
    | _ => false

omit [DecidableEq Ty] in
/-- The store an execution starts with holds the program's named constants
exactly when the code gives each constant a body declares a value of its
declared type's shape. -/
theorem constantsHeld_start {C P : Type} [Code C P] (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) :
    constantsHeld tc prog (Machine.start c : Machine P).store = true ↔
      ∀ b ∈ prog, ∀ x ∈ b.consts, ∃ v, (x.1, v) ∈ Code.consts c ∧ fitsTy tc x.2 v = true := by
  unfold constantsHeld
  simp only [List.all_eq_true]
  constructor
  · intro h b hb ct hct
    obtain ⟨cn, t⟩ := ct
    have hc : (match (Machine.start c : Machine P).store.get? ⟨.constant cn, []⟩ with
        | some (.owned v) => fitsTy tc t v
        | _ => false) = true := h b hb (cn, t) hct
    cases hg : (Machine.start c : Machine P).store.get? ⟨.constant cn, []⟩ with
    | none =>
      rw [hg] at hc
      simp at hc
    | some w =>
      obtain ⟨x, v, hx, hr, hw⟩ := (Machine.start_root?_some (h := w) hg).resolve_left
        fun held => held.ne_constant cn rfl
      cases hr
      subst hw
      rw [hg] at hc
      exact ⟨v, hx, hc⟩
  · intro h b hb ct hct
    obtain ⟨cn, t⟩ := ct
    obtain ⟨v, hv, hf⟩ := h b hb (cn, t) hct
    have hg : (Machine.start c : Machine P).store.get? ⟨.constant cn, []⟩ = some (.owned v) :=
      Machine.start_root?_of_mem hv
    show (match (Machine.start c : Machine P).store.get? ⟨.constant cn, []⟩ with
        | some (.owned v) => fitsTy tc t v
        | _ => false) = true
    rw [hg]
    exact hf

/-- The premises of every statement about runs of this part: up to this
machine the code realizes the accepted program and the state's facts hold
where proved, the run
keeps its trace, it has no race [EXEC-4], which part L12 proves of an accepted
program, the store the execution starts with holds the program's named
constants (`constantsHeld`), so every store it reaches does
(`constantsHeld_reached`), and each machine passed on the way to this one has
the facts about shared objects (`MachineFacts`), which `reached_of_realizes`
proves. A program realized throughout gives them at each machine it reaches
(`RunPremises.of_realizes`). -/
def RunPremises {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  RealizesOn (UpTo c env m) (Crossed c env m) c env tc pr prog nodeOf val ∧
    (∀ u, UpTo c env m u → NoneTaken u → ProvesHoldsAt c env tc pr nodeOf val u) ∧
    (Reaches c env (Machine.start c) m ∧ NoneTaken m) ∧ m.record = true ∧ ¬ Race m.trace ∧
    constantsHeld tc prog (Machine.start c).store = true ∧ PassedFacts c env tc pr prog nodeOf m

theorem RunPremises.of_realizes {C P : Type} [Code C P] [PointReading P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Machine P → Frame P → Valuation} {m : Machine P} (real : RealizesProgram c env tc pr prog nodeOf val)
    (holds : ProvesHolds c env tc pr nodeOf val) (reach : Reaches c env (Machine.start c) m) (ordered : NoneTaken m)
    (kept : m.record = true) (clean : ¬ Race m.trace)
    (constants : constantsHeld tc prog (Machine.start c).store = true)
    (facts : PassedFacts c env tc pr prog nodeOf m) : RunPremises c env tc pr prog nodeOf val m :=
  ⟨real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial), fun u _ free => holds u free, ⟨reach, ordered⟩, kept, clean,
    constants, facts⟩

end Kernel
