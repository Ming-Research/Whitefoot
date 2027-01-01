module

public import Whitefoot.Objects

/-!
# One step of a strand, executions and the interpreter (EXEC-5, EXEC-8, WAIT-2)

`stepStrand` is the one step function: what the next step of one strand does
to the machine, or the stop it is in. An execution is any sequence of steps
of strands that the inputs allow (`Reaches`), and the interpreter `run` takes
one of them, choosing among the strands that can step by the inputs' orders
and otherwise by strand order.
-/

@[expose] public section


namespace Kernel

-- spec LEAD.overlap-permission 067873b7dc8e1da2
-- spec PAR-1 900d25299ffe4cf7
/-- What a run is given besides the code: the inputs of the execution, the
trusted base's exhaustion, and the implementation's choice at each overlap
site. The order in which a release walks the parts of a value is carried by
the step that owes the release [STOR-3]. -/
structure Env where
  inputs : Inputs := {}
  exhaust : Exhaust := Exhaust.never
  /-- The implementation's choice at each overlap site: whether it takes the
  site's permission, by the origin that reaches the site and how many sites
  that origin reached before. The choice is no input of the execution
  [EXEC-7]: the statements of part L12 quantify over it. The default
  overlaps nothing, which conforms [PAR-1]. -/
  overlap : StrandId → Nat → Bool := fun _ _ => false

/-- What a step is, as far as the inputs order it: a step that is neither a
host effect nor a shared effect nor the end of a handle nor an end of the
execution is `inner`, and its interleaving is not an input. A step that ends
the execution is a host execution event of the external history as well as an
end, so it carries both `host` and `ending`: the order of host effects places
it among the host effects of every strand, and the order of ends among the
other ends. -/
inductive Effect where
  | inner
  | shared
  | host
  | handleEnd (o : ObjId)
  | ending
  deriving DecidableEq, Repr

/-- What a strand's next step gives: the machine after it, with what the
inputs order of it; or why the strand takes no step now. -/
inductive StrandStep (P : Type) where
  | next (m : Machine P) (effects : List Effect)
  | stop (s : Stop)
  | completed
  | absent

variable {C P : Type}

/-- Why a return is not defined when its results are not one for each of
its caller's destinations [FN-1]. -/
def whyResults : String := "a return whose results are not one for each destination"

/-- Why a step at a body's normal exit is not defined: the function would
complete with no written return, which FN-11 excludes. -/
def whyNormalExit : String := "arrival at a body's normal exit"

/-- Why a match's step is not defined: no arm selects the scrutinee's value,
which ERR-2 excludes. -/
def whyNoArm : String := "no arm of a match selects the value"

/-- Why a step of the forwarding construct is not defined: its operand is no
value of the success-or-failure enum, which ERR-3's judgment excludes. -/
def whyForwarded : String := "a forwarded operand that is no success-or-failure value"

/-- Why a self-tail transfer's end of the replaced activation is not defined:
a binding of it still holds a value whose release does work [FN-10]. -/
def whyTailRelease : String := "a tail transfer leaves a value whose release does work"

/-- Why an overlapped strand's waiting host call is not defined [HOST-2,
WAIT-2]. No overlapped strand contains a waiting call [PAR-1, PAR-2]: the
rules of overlap permission, part L12's, exclude it, and no rule of chapter 9
does. -/
def whyMemberHost : String := "an overlapped strand at a waiting host call"

/-- Why a return is not defined while a binding of its activation holds a
value whose release does work [STOR-3, LIV-1]. -/
def whyReturnReleaseWork : String :=
  "a return while a binding of the activation holds a value whose release does work"

/-- Why a return is not defined when a result whose release does work has
neither a destination nor a derived release [STOR-3, LIV-1, WAIT-3]. -/
def whyResultReleaseWork : String := "a return of a value whose release does work to no destination"

/-- Why a return is not defined before its activation has joined the
contexts it started [WAIT-3]. -/
def whyReturnUnjoined : String := "a return before the contexts its activation started are joined"

/-- Why a self-tail transfer is not defined before its activation has joined
the contexts it started [WAIT-3, FN-10]. -/
def whyTailUnjoined : String := "a tail transfer before the contexts its activation started are joined"

/-- Why a row's return of a held value is not defined where the value is a
reference: a return carries values, and a reference never escapes the
function that formed or received it [REF-3], which parts L3 and L4 judge. -/
def whyReturnRef : String := "a return of a reference"

/-- Whether a held value's release does work. -/
def Held.releaseWork : Held → Bool
  | .owned v => v.releaseWork
  | .ref _ _ => false
  | .range _ _ _ => false

/-- The store with an activation begun and its parameters bound. -/
def bindArgs (store : Store) (act : ActId) (args : List (String × Held)) : Store :=
  args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) (store.beginActivation act)

/-- Write each place its value, in order, as a row's writes are. -/
def writePairs (m : Machine P) (s : StrandId) (holding : List ObjId) :
    List (Place × Held) → Except String (Machine P)
  | [] => .ok m
  | (p, v) :: rest =>
    match lifecycleWrite m s holding p v with
    | .ok m => writePairs m s holding rest
    | .error e => .error e

/-- The host produces the outcome `v` of a host call of strand `s`, its
running activation's origin's `call`-th, and writes `writes` through its
arguments [HOST-2, HOST-3]: the event that fixes them, then the writes,
every event of which a step of the host makes (`Machine.markHost`). -/
def produce (m : Machine P) (s : StrandId) (holding : List ObjId) (call : Nat) (v : Held)
    (writes : List (Place × Held)) : Except String (Machine P) :=
  (writePairs (m.emit s [.hostProduce call v (writes.map Prod.snd)]) s holding writes).map
    (·.markHost m.trace.size)

/-- The events of binding an activation's parameters: for each reference
argument, the places its parameter selects [REF-1]. -/
def bindEvents (act : ActId) (args : List (String × Held)) : List EvKind :=
  args.filterMap fun (n, v) => v.targets.map fun ts => EvKind.refBind (.binding act n) ts v.support

/-- Record the remaining bindings leaving an activation at return or join
[REF-2]. A binding without release work can still occupy storage after its
lexical scope ends. -/
def activationEnd (m : Machine P) (act : ActId) : List EvKind :=
  match (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) with
  | [] => []
  | roots => [.scopeEnd roots]

theorem activationEnd_scope {m : Machine P} {act : ActId} {k : EvKind}
    (h : k ∈ activationEnd m act) : ∃ roots, k = .scopeEnd roots := by
  simp only [activationEnd] at h
  split at h
  · simp at h
  · exact ⟨_, List.mem_singleton.mp h⟩

/-- Remove finished activations and the scope ends kept for their bindings. -/
def Machine.dropActivations (m : Machine P) (acts : List ActId) : Machine P :=
  { m with
    store := acts.foldl Store.dropActivation m.store
    endedBindings := acts.foldl (fun ended act => ended.filter fun
      | .binding a _ => a != act
      | _ => true) m.endedBindings }

def Machine.dropActivation (m : Machine P) (act : ActId) : Machine P :=
  m.dropActivations [act]

theorem Machine.dropActivation_store (m : Machine P) (act : ActId) :
    (m.dropActivation act).store = m.store.dropActivation act := rfl

theorem Machine.dropActivation_strands (m : Machine P) (act : ActId) :
    (m.dropActivation act).strands = m.strands := rfl

/-- The machine at strand `s`'s last return from its running activation
`act`, before the strand is marked completed: an activation a self-tail
transfer began ends here, its bindings leaving scope [REF-2], as a return to
a caller ends its; the activation the strand began in, `(s, 0)`, is left to
the join that waits for the strand, or to the drop a tail transfer from it
owes [EXEC-2]. -/
def Machine.lastReturn (m : Machine P) (s : StrandId) (act : ActId) : Machine P :=
  if act = (s, 0) then m else (m.emit s (activationEnd m act)).dropActivation act

theorem Machine.lastReturn_first {m : Machine P} {s : StrandId} {act : ActId}
    (h : act = (s, 0)) : m.lastReturn s act = m :=
  ite_eq_left h

theorem Machine.lastReturn_replaced {m : Machine P} {s : StrandId} {act : ActId}
    (h : act ≠ (s, 0)) :
    m.lastReturn s act = (m.emit s (activationEnd m act)).dropActivation act :=
  ite_eq_right h

theorem Machine.lastReturn_cases (m : Machine P) (s : StrandId) (act : ActId) :
    (act = (s, 0) ∧ m.lastReturn s act = m) ∨
      (act ≠ (s, 0) ∧ m.lastReturn s act = (m.emit s (activationEnd m act)).dropActivation act) := by
  by_cases h : act = (s, 0)
  · exact .inl ⟨h, Machine.lastReturn_first h⟩
  · exact .inr ⟨h, Machine.lastReturn_replaced h⟩

/-- A last return changes no strand before the strand is marked completed. -/
theorem Machine.lastReturn_strands (m : Machine P) (s : StrandId) (act : ActId) :
    (m.lastReturn s act).strands = m.strands := by
  rcases Machine.lastReturn_cases m s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  show (m.emit s (activationEnd m act)).strands = m.strands
  unfold Machine.emit
  split <;> rfl

/-- A last return's store: the activation's bindings are gone where a
self-tail transfer began it. -/
theorem Machine.lastReturn_store (m : Machine P) (s : StrandId) (act : ActId) :
    (m.lastReturn s act).store = if act = (s, 0) then m.store else m.store.dropActivation act := by
  by_cases h : act = (s, 0)
  · rw [Machine.lastReturn_first h, ite_eq_left h]
  · rw [Machine.lastReturn_replaced h, ite_eq_right h, Machine.dropActivation_store]
    congr 1
    unfold Machine.emit
    split <;> rfl

/-- The values of an activation's bindings that the program holds: every
binding but the copies `copies`, those of the cells an overlapped member
accumulates. A copy records the member's contributions for the join, for a
mark whether the member marked the cell [WAIT-2]; the join reads it and
drops it with the activation, so it is no value the member leaves behind. -/
def Store.held (s : Store) (act : ActId) (copies : List Place) : List Held :=
  s.roots.filterMap fun (r, h) =>
    match r with
    | .binding a _ => if a == act && !copies.any (·.root == r) then some h else none
    | _ => none

/-- A single result is its own value. A result list is stored together in
ordinal order when the execution needs one place for it [FN-1]. -/
def packResults : List Owned → Owned
  | [v] => v
  | vs => .agg false 0 (Parts.ofList (vs.map some))

/-- The returning activation keeps its unreceived results here until their release. -/
def discardedResultPlace (act : ActId) : Place := Place.binding act "%spawn-result"

/-- The strand with its running frame at another point. -/
def Strand.goto (st : Strand P) (next : P) : Strand P :=
  match st.frames with
  | f :: rest => { st with frames := { f with point := next } :: rest }
  | [] => st

/-- The namespace reserved for the machine's accumulation copies. -/
def copyPrefix := "%copy"

def copyName (i : Nat) : String := copyPrefix ++ toString i

/-- The binding of member activation `act` that holds its copy of the site's
cell number `i` [WAIT-2]. -/
def copyPlace (act : ActId) (i : Nat) : Place := Place.binding act (copyName i)

/-- Where member activation `act` holds its copy of one place of a cell. -/
def CellPart.copy (x : CellPart) (act : ActId) : Place := ⟨(copyPlace act x.index).root, x.sub⟩

/-- A mark records presence only. An operation starts at its identity. -/
def Family.initialCopy : Family → Option Held
  | .op identity _ => some (.owned identity)
  | .mark _ => none

/-- What a member's copy of a cell holds at the launch. The copy of a family of
cells is one keyed component without entries whose default is what each cell's
own copy would hold (`Family.initialCopy`), so it needs neither the number of
the cells nor which of them the member will reach. Only a value the operation
table gives as an accumulation identity can be that default [OP-17]. With any
other identity the member has no copy, and its access of a cell of the family
is not defined. -/
def Cell.initialCopy (c : Cell) : Option Held :=
  match c.elements, c.family with
  | none, f => f.initialCopy
  | some _, .op identity _ => (EntryFill.of identity).map fun w => .owned (.keyed (.nil (.filled w)))
  | some _, .mark _ => some (.owned (.keyed (.nil (.filled .hole))))

/-- A copy starts as a cell's own copy would, or as a keyed component without
entries. -/
theorem Cell.initial_cases {c : Cell} {h : Held} (start : c.initialCopy = some h) :
    c.family.initialCopy = some h ∨ ∃ w, h = .owned (.keyed (.nil (.filled w))) := by
  unfold Cell.initialCopy at start
  split at start
  · exact .inl start
  · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp start
    exact .inr ⟨w, rfl⟩
  · exact .inr ⟨.hole, (Option.some.inj start).symm⟩

/-- A copy starts holding no reference. -/
theorem Cell.initial_owned {c : Cell} {h : Held} (start : c.initialCopy = some h) : ∃ v, h = .owned v := by
  rcases Cell.initial_cases start with own | ⟨w, rfl⟩
  · cases family : c.family with
    | op identity _ =>
      rw [family] at own
      exact ⟨identity, (Option.some.inj own).symm⟩
    | mark _ =>
      rw [family] at own
      cases own
  · exact ⟨_, rfl⟩

-- spec LEAD.overlap-permission 067873b7dc8e1da2
-- spec WAIT-2 b9f9ca221f21ee68
/-- Start the members of an overlap site whose permission is taken, each a
new strand in a new activation, with a copy of its own of each cell of
`cells`, a binding of that activation: an operation's copy starts at its
identity, a mark's copy holding no value. Each member's id is its origin,
`origin ++ [k]`, `k` counting the strands `origin` started; every access the
member makes under a cell reaches its copy instead (`Place.redirectBy`).
Each member reaches what its starter reaches, `r`, as it would executed in
order on the starter's strand: under a cell of an enclosing site that this
site does not accumulate, the starter's copy, and the state of the object the
starter's atomic statement holds, the member being part of that statement's
block. -/
def startMembers (m : Machine P) (s origin : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (k : Nat) : List (P × List (String × Held)) → Machine P × List StrandId
  | [] => (m, [])
  | (entry, args) :: rest =>
    let c := m.counts origin
    let child := origin ++ [c.started]
    let act : ActId := (child, 0)
    let numbered := (List.range cells.length).zip cells
    let initial : List (String × Held) := numbered.filterMap fun (i, cl) =>
      cl.initialCopy.map fun h => (copyName i, h)
    let member : Strand P :=
      { id := child, frames := [{ point := entry, act, origin := child }], member := true,
        starter := s, redirect := (numbered.map fun (i, cl) => (cl.places, copyPlace act i)) ++ r.redirect,
        within := r.holding, withinReadOnly := r.readOnly }
    let m' : Machine P :=
      { m with store := bindArgs m.store act (args ++ initial), strands := m.strands ++ [member],
               members := m.members ++ [(child, { origin, site, index := k, taken := true })] }
    let m' := (m'.setCounts origin { c with started := c.started + 1 }).emit s (.start child :: bindEvents act args)
    let (m'', ids) := startMembers m' s origin site cells r (k + 1) rest
    (m'', child :: ids)

-- spec PAR-2 b4676eaf61efccad
/-- The frames of an overlap site's members executed in order in the strand
that reaches it, the first member on top: each a new activation of its own
origin, as `startMembers` would give it, with its parameters bound. Its rows
access the cells themselves. -/
def inOrderMembers (m : Machine P) (origin : StrandId) (site : Nat) (k : Nat) :
    List (P × List (String × Held)) → Machine P × List (Frame P)
  | [] => (m, [])
  | (entry, args) :: rest =>
    let c := m.counts origin
    let child := origin ++ [c.started]
    let act : ActId := (child, 0)
    let m' : Machine P :=
      ({ m with store := bindArgs m.store act args,
                members := m.members ++ [(child, { origin, site, index := k, taken := false })] } :
        Machine P).setCounts origin { c with started := c.started + 1 }
    let (m'', fs) := inOrderMembers m' origin site (k + 1) rest
    (m'', { point := entry, act, origin := child } :: fs)

-- spec WAIT-2 b9f9ca221f21ee68
-- spec PAR-4 ce48f978ad046b8d
/-- At the join of an overlapped site, combine the members' copies of one
place of a cell into the place as the joining strand, whose step reaches `r`,
reaches it: an operation's copies in member order, from the place's value; a
mark's constant to the place when some member's copy holds a value. When the
joining strand is itself a member of a taken site that accumulates the place,
that is its own copy. -/
def reduceCell (m : Machine P) (s : StrandId) (r : StrandReach) (acts : List ActId)
    (c : CellPart) : Except String (Machine P) :=
  let reads := acts.map fun a => EvKind.access { kind := .read, place := c.copy a }
  let target := c.cell.redirectBy r.redirect
  match c.family with
  | .op _ combine =>
    match m.store.get? target with
    | some (.owned v0) =>
      let copies := acts.filterMap fun a =>
        match m.store.get? (c.copy a) with
        | some (.owned w) => some w
        | _ => none
      if copies.length != acts.length then .error "a member's copy holds no value" else
      let m := m.emit s (EvKind.access { kind := .read, place := target } :: reads)
      lifecycleWrite m s r.writeHolding target (.owned (copies.foldl combine v0))
    | _ => .error "a reduced cell that holds no value"
  | .mark constant =>
    let marked := acts.any fun a => (m.store.get? (c.copy a)).isSome
    let m := m.emit s reads
    if marked then lifecycleWrite m s r.writeHolding target (.owned constant) else .ok m

/-- The keys of the entries a member's copy of a family of cells stores. -/
def Store.storedKeys (s : Store) (p : Place) : List Nat :=
  match s.get? p with
  | some (.owned (.keyed e)) => e.keys
  | _ => []

/-- A list without its repetitions. -/
def withoutRepeats (l : List Nat) : List Nat :=
  l.foldr (fun n rest => if rest.contains n then rest else n :: rest) []

/- [WAIT-2] restricts the destination elements and the copies contributing
to each one. For a family we select the union of stored keys. At a selected
key reduceCell also folds the identities of the absent entries. The model's
[PAR-1] permission accounts for nested targets at launch, so it can decline
an outer overlap that the write's branch condition permits (#2212). -/
/-- The parts of cell number `i` a join combines: a cell that is one place,
always; of a family, the cells some member's copy stores an entry for. No other
cell of a family is read or written. -/
def Cell.joined (s : Store) (acts : List ActId) (i : Nat) (c : Cell) : List CellPart :=
  match c.elements with
  | none => [c.part i]
  | some e =>
    ((withoutRepeats (acts.flatMap fun a => s.storedKeys (copyPlace a i))).filter e.takes).map fun n =>
      { index := i, sub := [n, 0], cell := ⟨c.cell.root, c.cell.path ++ e.path n⟩, family := c.family }

/-- The parts of a site's cells a join combines, from cell number `i`. -/
def joinedParts (s : Store) (acts : List ActId) : Nat → List Cell → List CellPart
  | _, [] => []
  | i, c :: cs => c.joined s acts i ++ joinedParts s acts (i + 1) cs

/-- The reads that find which cells of the families the copies store: each
copy of a family, whole. -/
def familyReads (acts : List ActId) : Nat → List Cell → List EvKind
  | _, [] => []
  | i, c :: cs =>
    (if c.elements.isSome then acts.map fun a => EvKind.access { kind := .read, place := copyPlace a i } else []) ++
      familyReads acts (i + 1) cs

/-- Reduce into each of a list of parts, in order. -/
def reduceParts (m : Machine P) (s : StrandId) (r : StrandReach) (acts : List ActId) :
    List CellPart → Except String (Machine P)
  | [] => .ok m
  | c :: cs =>
    match reduceCell m s r acts c with
    | .ok m => reduceParts m s r acts cs
    | .error e => .error e

/-- Reduce into the cells of a join, in order, from cell number `i`. -/
def reduceCells (m : Machine P) (s : StrandId) (r : StrandReach) (acts : List ActId) (i : Nat)
    (cells : List Cell) : Except String (Machine P) :=
  reduceParts (m.emit s (familyReads acts i cells)) s r acts (joinedParts m.store acts i cells)

/-! ### What a reduction reads and combines -/

theorem Machine.emit_nil (m : Machine P) (s : StrandId) : m.emit s [] = m := by
  unfold Machine.emit Machine.noteBindings
  cases m
  dsimp only
  split <;> simp

@[simp] theorem reduceCells_nil (m : Machine P) (s : StrandId) (r : StrandReach) (acts : List ActId) (i : Nat) :
    reduceCells m s r acts i [] = .ok m := by
  simp only [reduceCells, familyReads, joinedParts, reduceParts, Machine.emit_nil]

theorem mem_withoutRepeats {n : Nat} : ∀ {l : List Nat}, n ∈ withoutRepeats l ↔ n ∈ l
  | [] => Iff.rfl
  | a :: l => by
    have ih := mem_withoutRepeats (n := n) (l := l)
    show n ∈ (if (withoutRepeats l).contains a then withoutRepeats l else a :: withoutRepeats l) ↔ _
    split
    · rename_i h
      rw [ih, List.mem_cons]
      constructor
      · exact .inr
      · rintro (rfl | h')
        · exact ih.mp (List.contains_iff_mem.mp h)
        · exact h'
    · rw [List.mem_cons, List.mem_cons, ih]

theorem nodup_withoutRepeats : ∀ l : List Nat, (withoutRepeats l).Nodup
  | [] => .nil
  | a :: l => by
    show (if (withoutRepeats l).contains a then withoutRepeats l else a :: withoutRepeats l).Nodup
    split
    · exact nodup_withoutRepeats l
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun mem => h (List.contains_iff_mem.mpr mem), nodup_withoutRepeats l⟩

/-- A family has one part for each cell it takes, and a cell that is one place
one part. -/
theorem Cell.joined_of {s : Store} {acts : List ActId} {i : Nat} {c : Cell} {x : CellPart}
    (h : x ∈ c.joined s acts i) : x.Of i c := by
  unfold Cell.joined at h
  split at h
  · rename_i one
    obtain rfl := List.mem_singleton.mp h
    simp [CellPart.Of, Cell.part, Cell.places, CellPlaces.Part, one]
  · rename_i e many
    obtain ⟨n, mem, rfl⟩ := List.mem_map.mp h
    refine ⟨rfl, rfl, ?_⟩
    simp only [Cell.places, CellPlaces.Part, many]
    exact ⟨n, (List.mem_filter.mp mem).2, rfl, rfl⟩

theorem joinedParts_of {s : Store} {acts : List ActId} {x : CellPart} : ∀ {cells : List Cell} {i : Nat},
    x ∈ joinedParts s acts i cells → ∃ j c, cells[j]? = some c ∧ x.Of (i + j) c
  | [], _, h => by cases h
  | c :: cells, i, h => by
    rcases List.mem_append.mp h with h | h
    · exact ⟨0, c, rfl, Cell.joined_of h⟩
    · obtain ⟨j, d, at_, of_⟩ := joinedParts_of h
      refine ⟨j + 1, d, by simpa using at_, ?_⟩
      have e : i + (j + 1) = i + 1 + j := by omega
      rw [e]
      exact of_

/-- Each part a join combines is a part of a cell the site lists. -/
theorem joinedParts_in {s : Store} {acts : List ActId} {x : CellPart} {cells : List Cell}
    (h : x ∈ joinedParts s acts 0 cells) : x.In cells := by
  obtain ⟨j, c, at_, of_⟩ := joinedParts_of h
  rw [Nat.zero_add] at of_
  obtain rfl := of_.1
  exact ⟨c, at_, of_⟩

theorem Cell.joined_nodup (s : Store) (acts : List ActId) (i : Nat) (c : Cell) : (c.joined s acts i).Nodup := by
  unfold Cell.joined
  split
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  · have base := (nodup_withoutRepeats (acts.flatMap fun a => s.storedKeys (copyPlace a i)))
    rename_i e _
    generalize withoutRepeats (acts.flatMap fun a => s.storedKeys (copyPlace a i)) = l at base
    induction l with
    | nil => exact .nil
    | cons n l ih =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp base
      rw [List.filter_cons]
      split
      · rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun h => ?_, ih rest⟩
        obtain ⟨k, mem, eq⟩ := List.mem_map.mp h
        have sub := (CellPart.mk.inj eq).2.1
        obtain rfl := (List.cons.inj sub).1
        exact fresh (List.mem_filter.mp mem).1
      · exact ih rest

/-- A join combines each part once. -/
theorem joinedParts_nodup (s : Store) (acts : List ActId) : ∀ (cells : List Cell) (i : Nat),
    (joinedParts s acts i cells).Nodup
  | [], _ => .nil
  | c :: cells, i => by
    rw [joinedParts]
    refine List.nodup_append.mpr ⟨c.joined_nodup s acts i, joinedParts_nodup s acts cells (i + 1), ?_⟩
    intro x here y there eq
    subst eq
    have a := (Cell.joined_of here).1
    obtain ⟨j, _, _, of_⟩ := joinedParts_of there
    have b := of_.1
    omega

/-- A cell that is one place is always combined, and a part of a family where
some member's copy stores its entry. -/
theorem mem_joinedParts {s : Store} {acts : List ActId} {x : CellPart} : ∀ {cells : List Cell} {i j : Nat} {c : Cell},
    cells[j]? = some c → x ∈ c.joined s acts (i + j) → x ∈ joinedParts s acts i cells
  | [], _, _, _, h, _ => by simp at h
  | d :: cells, i, 0, c, h, mem => by
    obtain rfl := Option.some.inj h
    exact List.mem_append_left _ mem
  | d :: cells, i, j + 1, c, h, mem => by
    refine List.mem_append_right _ (mem_joinedParts (j := j) (c := c) (by simpa using h) ?_)
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e]
    exact mem

theorem familyReads_mem {acts : List ActId} {k : EvKind} : ∀ {cells : List Cell} {i : Nat},
    k ∈ familyReads acts i cells → ∃ a ∈ acts, ∃ j, k = .access { kind := .read, place := copyPlace a j }
  | [], _, h => by cases h
  | c :: cells, i, h => by
    rcases List.mem_append.mp h with h | h
    · split at h
      · obtain ⟨a, mem, rfl⟩ := List.mem_map.mp h
        exact ⟨a, mem, i, rfl⟩
      · cases h
    · exact familyReads_mem h

/-- A join combines the same parts at two stores where the copies it reads whole
hold the same. -/
theorem joinedParts_congr {s t : Store} {acts : List ActId}
    (same : ∀ a ∈ acts, ∀ i, s.get? (copyPlace a i) = t.get? (copyPlace a i)) :
    ∀ (cells : List Cell) (i : Nat), joinedParts s acts i cells = joinedParts t acts i cells
  | [], _ => rfl
  | c :: cells, i => by
    have keys : (acts.flatMap fun a => s.storedKeys (copyPlace a i)) =
        acts.flatMap fun a => t.storedKeys (copyPlace a i) := by
      induction acts with
      | nil => rfl
      | cons a acts ih =>
        rw [List.flatMap_cons, List.flatMap_cons, ih fun b mem => same b (List.mem_cons_of_mem _ mem)]
        simp only [Store.storedKeys, same a List.mem_cons_self i]
    have one : c.joined s acts i = c.joined t acts i := by
      unfold Cell.joined
      rw [keys]
    rw [joinedParts, joinedParts, one, joinedParts_congr same cells (i + 1)]

/-- What holds of a machine is kept by a list of reductions where each keeps it. -/
theorem reduceParts_keeps {s : StrandId} {r : StrandReach} {acts : List ActId} {R : Machine P → Prop} :
    ∀ {parts : List CellPart} {m n : Machine P}, reduceParts m s r acts parts = .ok n → R m →
      (∀ m n x, x ∈ parts → R m → reduceCell m s r acts x = .ok n → R n) → R n
  | [], m, n, ok, h, _ => by
    simp only [reduceParts, Except.ok.injEq] at ok
    exact ok ▸ h
  | x :: parts, m, n, ok, h, each => by
    rw [reduceParts] at ok
    split at ok
    · rename_i u first
      exact reduceParts_keeps ok (each _ _ x List.mem_cons_self h first)
        (fun a b y mem => each a b y (List.mem_cons_of_mem _ mem))
    · cases ok

/-- What holds of a machine is kept by a join's reductions where the reads of
the copies keep it and each part's reduction does. -/
theorem reduceCells_keeps {s : StrandId} {r : StrandReach} {acts : List ActId} {R : Machine P → Prop}
    {cells : List Cell} {i : Nat} {m n : Machine P} (ok : reduceCells m s r acts i cells = .ok n)
    (reads : ∀ ks : List EvKind,
      (∀ k ∈ ks, ∃ a ∈ acts, ∃ j, k = .access { kind := .read, place := copyPlace a j }) → R (m.emit s ks))
    (each : ∀ m n x, (∃ j c, cells[j]? = some c ∧ x.Of (i + j) c) → R m → reduceCell m s r acts x = .ok n → R n) :
    R n := by
  unfold reduceCells at ok
  exact reduceParts_keeps ok (reads _ fun _ => familyReads_mem)
    (fun a b x mem => each a b x (joinedParts_of mem))

/-- `reduceCells_keeps` over all of a site's cells. -/
theorem reduceCells_each {s : StrandId} {r : StrandReach} {acts : List ActId} {R : Machine P → Prop}
    {cells : List Cell} {m n : Machine P} (ok : reduceCells m s r acts 0 cells = .ok n)
    (reads : ∀ ks : List EvKind,
      (∀ k ∈ ks, ∃ a ∈ acts, ∃ j, k = .access { kind := .read, place := copyPlace a j }) → R (m.emit s ks))
    (each : ∀ m n x, x.In cells → R m → reduceCell m s r acts x = .ok n → R n) : R n := by
  unfold reduceCells at ok
  exact reduceParts_keeps ok (reads _ fun _ => familyReads_mem) (fun a b x mem => each a b x (joinedParts_in mem))

-- spec WAIT-3 9dd439ed7b3159fa
/-- At a join, write the result of each joined context that a binding
statement started to that binding, which holds it from the join on; the
joining strand's step reaches `r`. A join at a block's end is a step the
code places before the release steps of that block's scope exit, so the
binding holds the result before it is released. -/
def joinResults (m : Machine P) (s : StrandId) (r : StrandReach) :
    List StrandId → Except String (Machine P)
  | [] => .ok m
  | i :: is =>
    match m.strand? i with
    | some x =>
      match x.resultTo, x.result with
      | some d, some v =>
        match lifecycleWrite m s r.writeHolding (d.redirectBy r.redirect) v with
        | .ok m => joinResults m s r is
        | .error e => .error e
      | some _, none => .error "a joined context of a binding statement left no result"
      | none, _ => joinResults m s r is
    | none => joinResults m s r is

/-- Every child first numbered during the attempt, including descendants
of members that ran in order. Older children may still be executing. -/
def GuardAttempt.child (a : GuardAttempt P) (s : StrandId) : Bool :=
  a.origin.isPrefixOf s && (s[a.origin.length]?).any fun i => decide (a.base.started ≤ i)

def GuardAttempt.localAct (a : GuardAttempt P) (act : ActId) : Bool :=
  a.child act.1 || (act.1 == a.origin && decide (a.base.acts ≤ act.2))

/-- Retire only this attempt's numbering and member records. Joined
activations and ordinary returns have already dropped their storage. -/
def GuardAttempt.retire (a : GuardAttempt P) (m : Machine P) : Machine P :=
  let m := m.setCounts a.origin a.base
  { m with
    origins := m.origins.filter fun x => !a.child x.1
    members := m.members.filter fun x => !a.child x.1
    retiredTaken := m.retiredTaken + ((m.strands.filter fun t => a.child t.id).map Strand.taken).sum
    retiredOverlap := m.retiredOverlap || (m.members.any fun x => a.child x.1 && x.2.taken) ||
      m.strands.any (fun t => a.child t.id)
    strands := m.strands.filter fun x => !a.child x.id
    launches := m.launches.filter fun ((o, i), _) =>
      !(a.child o || (o == a.origin && decide (a.base.sites ≤ i)))
    memberWindows := m.memberWindows.filter fun (act, p) =>
      !a.localAct act && match p.root with
        | .binding owner _ => !a.localAct owner
        | _ => true }

def guardStates (m : Machine P) (objects : List ObjId) : List (Option Held) :=
  objects.map fun o => m.store.root? (.state o)

/-- A suspended frame and a pending join both keep child identities live.
Include the saved caller because rollback restores its frames. -/
def Strand.childIds (st : Strand P) : List StrandId :=
  let waiting := match st.mode with
    | .joining ids _ _ => ids
    | _ => []
  (st.frames.flatMap Frame.children ++ waiting) ++
    st.attempt.toList.flatMap (fun a => a.frames.flatMap Frame.children)

/-- A retry cannot reuse a number while storage or a surviving
strand still uses it. This also applies to arbitrary script rows. -/
def GuardAttempt.usesPrivate (g : GuardAttempt P) (st : Strand P) : Bool :=
  if g.child st.id then !(st.member && st.completed && st.pending.isEmpty)
  else st.frames.any (fun f => g.child f.origin) ||
    (st.childIds.any g.child || st.attempt.any fun saved =>
      (saved.frames.flatMap Frame.children).any fun i => !(st.frames.flatMap Frame.children).contains i)

/-- Even a dead object keeps its creation identity in the object table.
REP-1 forbids creation, but arbitrary script rows may have created one. -/
def GuardAttempt.privateObject (g : GuardAttempt P) (i : ObjId) : Bool :=
  g.child i.1 || (i.1 == g.origin && decide (g.base.creations ≤ i.2))

def GuardAttempt.canRetire (g : GuardAttempt P) (m : Machine P) (s : StrandId) : Bool :=
  !m.objects.any (fun e => g.privateObject e.1) &&
    decide (0 < g.base.acts) && !g.child s && !g.frames.any (fun f => g.child f.origin) &&
    !m.store.acts.any g.localAct && !m.strands.any g.usesPrivate

/-- Pending changes belong to the installation of their recipient.
A retry keeps suspended callers and removes recipients whose activation
numbers are about to become available again. -/
def GuardAttempt.survivingWindows (a : GuardAttempt P)
    (ws : List (ActId × List WindowExtent)) :=
  ws.filter fun e => !a.localAct e.1

/-- Publish the reservation or restore the waiting caller after the
result binding has been removed. -/
def settleGuard (order : List StrandId) (eff : List Effect) (m : Machine P)
    (st : Strand P) (a : GuardAttempt P) (answer : Bool) : StrandStep P :=
  let st := { st with attempt := none }
  if answer && (order[m.shared + eff.count .shared]?).all (· == a.origin) then
    .next ((m.emit st.id (a.header.effects a.target)).setStrand
      { st with readOnly := a.header.readOnly }) (eff ++ [.shared])
  else if a.canRetire m st.id then
    let retry := { st with
      windows := a.survivingWindows st.windows
      frames := a.frames
      mode := .atomic a.target a.header [] a.entry
      holding := []
      readOnly := false
      waitStates := if answer then none else some (guardStates m st.holding)
      waitTurn := if answer then some m.shared else none }
    .next ((a.retire m).setStrand retry) eff
  else .stop (.stuck "a guard retry before private cleanup")

/-- The result is a temporary in the surviving caller. Clearing it is
a consumption of that binding, even when the guard fails. -/
def GuardAttempt.resultEvents (a : GuardAttempt P) (reads : List Access) : List EvKind :=
  reads.map EvKind.access ++
    [.access { kind := .consume, place := ⟨a.result, []⟩ }, .scopeEnd [a.result]]

/-- The caller has received the guard result. A true answer out of turn
must release the reservation so the ordered winner can take effect. -/
def finishGuard (order : List StrandId) (eff : List Effect) (m : Machine P) (st : Strand P) (a : GuardAttempt P) : StrandStep P :=
  match evalTest st.holding (a.header.test []) m.store [] with
  | .error e => .stop (.stuck e)
  | .ok (answer, reads) =>
    let cleared := { m with store := m.store.setRoot a.result none }
    settleGuard order eff (cleared.emit st.id (a.resultEvents reads)) st a answer

/-- A return to the guard's result binding decides the attempt. Every other
return, including one nested inside the guard, resumes its caller. -/
def resumeCaller (order : List StrandId) (eff : List Effect) (m : Machine P)
    (st : Strand P) (dests : List Place) : StrandStep P :=
  match st.attempt with
  | some a =>
    if !st.member && (st.frames.map Frame.act == a.frames.map Frame.act &&
        st.frames.map Frame.origin == a.frames.map Frame.origin) &&
        dests.any (fun d => d.root == a.result) then
      if st.holding == a.header.held a.target then finishGuard order eff m st a
      else .stop (.stuck "a guard returned without its reserved objects")
    else .next (m.setStrand st) eff
  | none => .next (m.setStrand st) eff

-- spec WAIT-2 6bb521decb5702e9
-- spec WAIT-2 37c1d559b090ed8b
-- spec WAIT-3 b831ecc6b88c2509
-- spec WAIT-3 108e59243bc084eb
-- spec SHARE-2 35deaf7c891043ea
-- spec HOST-2 bab4a054b1102861
-- spec HOST-2 a8b40a50f3fad47d
-- spec HOST-2 34839e3d310bb09d
-- spec FN-1 42b8249c4810e866
-- spec FN-10 04ae5dc58304ec37
-- spec FN-10 e67aa406138473d0
/-- Carry out the control a row ended with, for strand `st` whose running
frame is `f`, the row having made the accesses `accs`. A call pushes an
activation on the caller's own strand, so it executes there, in order; only
`start` and a site whose permission is taken begin strands, whose steps
interleave with others' (`Reaches`). A return hands its results back
together, result ordinal `i` to the caller's `i`-th destination, and a
caller names them only through those destinations [FN-1].

Identities and counts are the running frame's origin's: an activation is
`(origin, n)`, an object `(origin, n)`, a started strand `origin ++ [n]`, a
host call the origin's `n`-th. Each place a control names is reached as the
strand reaches it (`Strand.reached`), and each write it makes is admitted as
a row's is (`Strand.writes`), so a member reaches the same places under
either choice and a read-only statement's block writes its state through no
step.

A host call that waits becomes outstanding, its frame moves to the point it
resumes at, as a call moves its caller's, and the strand waits legally
until the host produces its outcome (`produceStep`); one that does not wait
completes in its own step, its outcome produced at once, and may be in a
member. A host call that ends the execution (`endExecution`) does not
complete, and what holds after the end is [EXEC-8]'s. Only a waiting host
call ends the execution by a call, so no overlapped member holds one
[WAIT-2]: none contains a waiting call [PAR-1, PAR-2], and the machine gives
such a step in a member strand no meaning.

A self-tail transfer (`tail`) captures its arguments, then runs the
activation's remaining releases in their ordinary order, each with the walk
its control carries [STOR-3], then ends the replaced activation, its bindings
leaving scope [REF-2] and the store (`Pending.drop`), while the new
activation's parameters already hold the captured values and its
frame takes the old one's place, so no caller continuation, result copy or
release remains and the strand's frames do not grow [FN-10]. The transfer
leaves the activation, so the contexts it started must have been joined
[WAIT-3].

A return that leaves behind a value whose release does work, in a binding of
its activation or as a result without a destination or a release, is not defined; a
member's copy of a cell it accumulates is the machine's record of its
contributions for the join [WAIT-2], not a value it leaves behind
(`Store.held`). This
is the model's choice until the construct table's return row [GRAM-13] gives
a return's accesses and [STOR-3, LIV-1] the releases on its edge: a handle
ends only when a close or a release consumes it [EXEC-2, EXEC-3], so a return
that dropped it would leave an object whose end of life never comes, and
chapter 2 states no step that ends it. The choice holds of every return but
the one that ends the execution, the return of the root context's last
activation [EXEC-8]. An overlap member leaves its copies for the join. A
context a whole statement started owes the result's release before it
completes, and a context a binding statement started delivers its result to
that binding at the join [WAIT-3]. A context's or member's last return ends
its activation when a self-tail transfer began that activation, as a return to
a caller ends its; the activation the strand began in is left to the join
that waits for the strand, or to the drop a tail transfer from it owes
[EXEC-2]. -/
def applyControl (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (ctl : Control P) (accs : List Access) (eff : List Effect) :
    StrandStep P :=
  let s := st.id
  let o := f.origin
  let here := fun (next : P) => { f with point := next } :: callers
  match ctl with
  | .goto next => .next (m.setStrand { st with frames := here next }) eff
  | .call entry args dests resume =>
    let c := m.counts o
    let act : ActId := (o, c.acts)
    .next ((((({ m with store := bindArgs m.store act args } : Machine P).emit s (bindEvents act args)).setCounts o
        { c with acts := c.acts + 1 })).setStrand
      { st with frames := { point := entry, act, dests, origin := o } :: here resume }) eff
  | .ret results =>
    -- The destinations of the results: the caller's, or, for the last return
    -- of a context a binding statement started, that binding [WAIT-3].
    let dests : List Place := if callers.isEmpty then st.resultTo.toList else f.dests
    let received := !dests.isEmpty
    if !f.children.isEmpty then
      .stop (.stuck whyReturnUnjoined)
    else if s.isEmpty && callers.isEmpty then
      .next (({ m with ended := some (results.map Held.owned) } : Machine P).emit s
        [.ended]) (eff ++ [.host, .ending])
    else if received && results.length != dests.length then
      .stop (.stuck whyResults)
    else if (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork then
      .stop (.stuck whyReturnReleaseWork)
    else if !received && results.any Owned.releaseWork then
      match callers with
      | _ :: _ => .stop (.stuck whyResultReleaseWork)
      | [] =>
        if st.member then .stop (.stuck whyResultReleaseWork)
        else if f.act.1 = s then
          match st.resultTo, st.resultRelease with
          | none, some walk =>
            let p := discardedResultPlace f.act
            match lifecycleWrite m s st.writes p (.owned (packResults results)) with
            | .ok m =>
              .next (m.setStrand {
                st with
                frames := []
                resultRelease := none
                pending := [.release p walk, .drop f.act]
              }) eff
            | .error e => .stop (.stuck e)
          | _, _ => .stop (.stuck whyResultReleaseWork)
        else .stop (.stuck whyResultReleaseWork)
    else
      match callers with
      | g :: rest =>
        let m : Machine P := m.emit s (activationEnd m f.act)
        let m := m.dropActivation f.act
        match writePairs m s st.writes (if received then (dests.map st.reached).zip (results.map Held.owned) else []) with
        | .ok m =>
          resumeCaller env.inputs.sharedOrder eff m { st with frames := g :: rest } dests
        | .error e => .stop (.stuck e)
      | [] =>
        .next ((m.lastReturn s f.act).setStrand
          { st with completed := true, frames := [],
                    result := if received then results.head?.map Held.owned else none }) eff
  | .tail entry args rel =>
    let rel := rel.map fun (p, w) => (st.reached p, w)
    if !f.children.isEmpty then
      .stop (.stuck whyTailUnjoined)
    else if !(rel.all fun (p, _) => ({ kind := .consume, place := p } : Access).admitted st.writes) then
      .stop (.stuck "a release of a place whose root does not admit its consumption")
    else
      let c := m.counts o
      let act : ActId := (o, c.acts)
      .next ((((({ m with store := bindArgs m.store act args } : Machine P).emit s (bindEvents act args)).setCounts o
          { c with acts := c.acts + 1 })).setStrand
        { st with frames := { point := entry, act, dests := f.dests, origin := o } :: callers,
                  pending := st.pending ++ rel.map (fun (p, w) => Pending.release p w) ++
                    [Pending.drop f.act] }) eff
  | .start entry args dest next resultRelease =>
    let c := m.counts o
    let child := o ++ [c.started]
    let act : ActId := (child, 0)
    let started : Strand P :=
      { id := child, frames := [{ point := entry, act, origin := child }], resultTo := dest,
        resultRelease }
    let m' : Machine P :=
      { m with store := bindArgs m.store act args, strands := m.strands ++ [started] }
    .next (((m'.setCounts o { c with started := c.started + 1 }).emit s
        (.start child :: bindEvents act args)).setStrand
      { st with frames := { f with point := next, children := f.children ++ [child] } :: callers }) eff
  | .join next =>
    .next (m.setStrand { st with mode := .joining f.children [] next,
                                 frames := { f with children := [] } :: callers }) eff
  | .joinOne dest next =>
    let child := f.children.find? fun i =>
      match m.strand? i with
      | some x => x.resultTo == some dest
      | none => false
    match child with
    | some i =>
      .next (m.setStrand { st with mode := .joining [i] [] next,
                                   frames := { f with children := f.children.filter (· != i) } :: callers })
        eff
    | none => .stop (.stuck "a join of a binding that no context this activation started writes")
  | .overlap members cells next =>
    let c := m.counts o
    let m := m.setCounts o { c with sites := c.sites + 1 }
    if env.overlap o c.sites then
      let (m', ids) := startMembers m s o c.sites cells st.reach 0 members
      .next ((m'.noteLaunch o c.sites f.point).setStrand { st with mode := .joining ids cells next }) eff
    else
      let (m', fs) := inOrderMembers m o c.sites 0 members
      let m' := m'.emit s ((fs.zip members).flatMap fun (g, (_, args)) => bindEvents g.act args)
      .next ((m'.noteLaunch o c.sites f.point).setStrand { st with frames := fs ++ here next }) eff
  | .create kind walk value dest next =>
    let c := m.counts o
    match create m s st.writes (o, c.creations) kind walk value (st.reached dest) with
    | .ok m =>
      .next ((m.setCounts o { c with creations := c.creations + 1 }).setStrand
        { st with frames := here next }) eff
    | .error e => .stop (.stuck e)
  | .share obj dest next =>
    match share m s st.writes obj (st.reached dest) with
    | .ok m => .next (m.setStrand { st with frames := here next }) eff
    | .error e => .stop (.stuck e)
  | .close handle dest next =>
    let ho := match m.store.get? (st.reached handle) with
      | some (.owned (.handle h)) => [Effect.shared, Effect.handleEnd h]
      | _ => []
    match close m s st.writes (st.reached handle) (st.reached dest) with
    | .ok (m, pend) =>
      .next (m.setStrand { st with frames := here next, pending := pend ++ st.pending }) (eff ++ ho)
    | .error e => .stop (.stuck e)
  | .scopeExit ends rel next =>
    let rel := rel.map fun (p, w) => (st.reached p, w)
    if rel.all fun (p, _) => ({ kind := .consume, place := p } : Access).admitted st.writes then
      let gone := ends.map (Root.binding f.act)
      let m := if gone.isEmpty then m else m.emit s [.scopeEnd gone]
      .next (m.setStrand { st with frames := here next,
                                   pending := st.pending ++ rel.map fun (p, w) => Pending.release p w }) eff
    else .stop (.stuck "a release of a place whose root does not admit its consumption")
  | .atomicBegin target header next =>
    if !st.reach.holding.isEmpty then .stop (.stuck "an atomic statement inside another")
    else
      match beginStatements m s (header.held target) with
      | .ok m => .next (m.setStrand { st with mode := .atomic target header [] next }) eff
      | .error e => .stop (.stuck e)
  | .atomicEnd next =>
    match completeStatement m s st.holding with
    | .ok (m, pend) =>
      .next (m.setStrand { st with holding := [], readOnly := false, frames := here next,
                                   pending := pend ++ st.pending })
        (eff ++ st.holding.map Effect.handleEnd)
    | .error e => .stop (.stuck e)
  | .host fn args waits dest writes next =>
    let c := m.counts o
    let k := c.hostCalls
    let m := m.setCounts o { c with hostCalls := k + 1 }
    if waits then
      if st.member then .stop (.stuck whyMemberHost)
      else
        .next ((m.emit s [.hostCall fn args k]).setStrand
          { st with frames := here next, mode := .host k dest writes next none }) (eff ++ [.host])
    else
      -- A host call that does not wait completes in its own step: the host
      -- produces its outcome and the context resumes with it at once.
      let v := env.inputs.hostOutcome o k
      let ws := (writes.map st.reached).zip (env.inputs.hostWrites o k)
      match writePairs (m.emit s [.hostNow fn args k v (ws.map Prod.snd) accs]) s st.writes ws with
      | .error e => .stop (.stuck e)
      | .ok m' =>
        match lifecycleWrite m' s st.writes (st.reached dest) v with
        | .ok m'' => .next (m''.setStrand { st with frames := here next }) (eff ++ [.host])
        | .error e => .stop (.stuck e)
  | .input dest next =>
    let c := m.counts o
    match lifecycleWrite m s st.writes (st.reached dest) (env.inputs.inputValue o c.inputs) with
    | .ok m =>
      .next ((m.setCounts o { c with inputs := c.inputs + 1 }).setStrand
        { st with frames := here next }) eff
    | .error e => .stop (.stuck e)
  | .endExecution fn args status _ =>
    if st.member then .stop (.stuck whyMemberHost)
    else
      let c := m.counts o
      .next ((({ m with ended := some [status] } : Machine P).emit s
        [.hostCall fn args c.hostCalls, .ended]).setCounts o { c with hostCalls := c.hostCalls + 1 })
        (eff ++ [.host, .host, .ending])

/-- Inspect just the descriptor words left by an application. These are
observations of the transition for the trace, not reads by the program. -/
def Store.windowExtent (store : Store) (base : Place) : Option WindowExtent := do
  let word := fun i => do
    let some (.owned (.int 64 false x)) := store.get? { base with path := base.path ++ [i] } | none
    guard (0 ≤ x)
    return x.toNat
  return ⟨base, ← word Layout.len, ← word Layout.head, ← word Layout.cap⟩

/-- A store permutation must not affect the order of holders on an event. -/
def Store.windowHolders (store : Store) (act : ActId) : List Root :=
  let names := store.roots.filterMap fun (r, _) =>
    match r with
    | .binding a name => if a == act then some name else none
    | _ => none
  (names.mergeSort (fun x y => decide (x ≤ y))).map (Root.binding act)

/-- Inspect a parameter only where the strand can read its binding.
A moved owner already names the operand in its own activation. -/
def windowOperand (before : Store) (st : Strand P) (act : ActId) (op : WinOp)
    (name : String) : Option Place :=
  let p := st.reached (Place.binding act name)
  if op == .freeEmpty then some p
  else if Access.admitted { kind := .read, place := p } st.reach.holding then
    match before.get? p with
    | some (.ref q _) => some (st.reached q)
    | _ => none
  else none

/-- Resolve the operands in declaration order while the supplied activation exists. -/
def windowApplication [Code C P] (c : C) (before : Store) (st : Strand P)
    (f g : Frame P) : Option (WinOp × List Place × Bool) := do
  let (op, names, direct) ← Code.windowEntry c f.point g.point
  let operands ← names.mapM (windowOperand before st f.act op)
  return (op, operands, direct)

/-- Whether the row of frame `f`, above the frames `callers`, runs in no call
of a supplied window operation: then its return and its scope's end record
no change of a window of their own. -/
def appliesNoWindow [Code C P] (c : C) (f : Frame P) (callers : List (Frame P)) : Bool :=
  callers.head?.all fun g => (Code.windowEntry c f.point g.point).isNone

/-- A descriptor outside the strand's holding cannot contribute to its
pending changes. This leaves the ordered operands on the event intact. -/
def windowChange (after : Store) (st : Strand P) (p : Place) : Option WindowExtent :=
  if Access.admitted { kind := .read, place := p } st.reach.holding then after.windowExtent p else none

def Control.returnsWindow : Control P → Bool
  | .ret _ => true
  | _ => false

/-- Member origins extend the launching origin by one component. That
origin is suspended, so its highest live activation is the one at the
launch. A separately started context running on its own strand is not
a member. Use the physical operand places in the boundary unchanged:
a redirected copy cannot match a reference into the original storage. -/
def Store.windowStarter (s : Store) (strand : StrandId) (member : Bool)
    (origin : StrandId) : Option ActId :=
  if member || strand != origin then
    let parent := origin.dropLast
    let top := s.acts.foldr (fun a n => if a.1 == parent then max a.2 n else n) 0
    some (parent, top)
  else none

/-- A tail transfer preserves the receiving activation. Even when the
last row is supplied it must deliver earlier changes owed to that caller.
Scope exit records the operation while its continuation still runs. -/
def windowBoundary [Code C P] (c : C) (before after : Store) (st : Strand P)
    (f : Frame P) (callers : List (Frame P)) (ctl : Control P) : Option WindowBoundary :=
  match ctl with
  | .ret .. | .scopeExit .. => do
    let g :: rest := callers | none
    guard (f.origin == g.origin)
    -- Returning to the guard owner cannot discharge a pending change
    -- belonging to the suspended caller.
    guard (st.attempt.all fun a => a.localAct g.act)
    let starter := before.windowStarter st.id st.member g.origin
    let nested := rest.head?.any fun h => h.origin == g.origin
    let holders := before.windowHolders g.act ++
      (if nested then [] else starter.toList.flatMap before.windowHolders)
    let waiting := if nested then starter else none
    let prior := if ctl.returnsWindow then st.windows.lookup g.act else none
    match windowApplication c before st f g with
    | some (op, operands, direct) =>
      let changes := operands.filterMap (windowChange after st)
      let final := match prior with
        | none => changes
        | some old => mergeExtents old changes
      return ⟨g.act, holders, some op, direct, operands, final, waiting, [], false⟩
    | none =>
      let changes ← prior
      return ⟨g.act, holders, none, false, [], changes, waiting, [], false⟩
  | _ => none

structure WindowStamp where
  boundary : Option WindowBoundary
  waiting : List Root
  localBoundary : Option WindowBoundary

/-- Mark only the actual slot consumptions of an application. Preserve all
physical access fields, including the independent in-place update mark. -/
def WindowStamp.access (w : WindowStamp) (a : Access) : Access :=
  { a with deferred := if a.kind == .consume &&
      w.boundary.any (fun b => b.operands.any (fun q => intoWindowAt q a.place))
    then w.waiting else a.deferred }

def WindowStamp.kind (w : WindowStamp) : RowEvent → EvKind
  | .access a _ => .access (w.access a)
  | .refBind r ts b => .refBind r ts b

def WindowStamp.kinds (w : WindowStamp) (evs : List RowEvent) : List EvKind :=
  evs.map w.kind ++ w.boundary.toList.map EvKind.window

theorem WindowStamp.mem (w : WindowStamp) {a : Access} {evs : List RowEvent} :
    EvKind.access a ∈ w.kinds evs ↔ ∃ raw ∈ RowEvent.accesses evs, w.access raw = a := by
  constructor
  · intro h
    rcases List.mem_append.mp h with access | boundary
    · obtain ⟨e, he, eq⟩ := List.mem_map.mp access
      cases e with
      | refBind => cases eq
      | access raw v =>
        exact ⟨raw, List.mem_filterMap.mpr ⟨_, he, rfl⟩, EvKind.access.inj eq⟩
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp boundary
      cases eq
  · rintro ⟨raw, mem, rfl⟩
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp mem
    cases e <;> cases eq
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)

theorem WindowStamp.of_raw (w : WindowStamp) {a : Access} {evs : List RowEvent}
    (h : EvKind.access a ∈ evs.map RowEvent.toEvKind) :
    EvKind.access (w.access a) ∈ w.kinds evs := by
  obtain ⟨e, he, eq⟩ := List.mem_map.mp h
  cases e <;> cases eq
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)

/-- Follow only recorded member launches. A start also extends the origin
but begins an independent context. Within an origin the live activations
are numbered in call order, possibly with gaps after tail transfers. -/
def launchCallers (member : StrandId → Bool) (live : StrandId → List ActId) :
    Nat → StrandId → List ActId × List ActId × List ActId
  | 0, _ => ([], [], [])
  | fuel + 1, o =>
    if !member o then ([], [], []) else
    let parent := o.dropLast
    let (same, outer, receivers) := launchCallers member live fuel parent
    match live parent with
    | [] => ([], [], [])
    | a :: [] => (a :: same, outer, receivers)
    | a :: rest => ([a], rest ++ same ++ outer, rest ++ receivers)

/-- The entry's caller can own storage without having a frame. Look up
the actual frames on the running strand and its joining ancestors. In-order
siblings share a stack, so select only frames of the requested origin. -/
def Machine.windowStack (m : Machine P) (s t : StrandId) : List (Frame P) :=
  match m.strand? t with
  | none => []
  | some x =>
    if t == s then x.frames else
    match x.mode with
    | .joining .. => x.frames
    | _ => []

def Machine.liveWindows (m : Machine P) (s o : StrandId) : List ActId :=
  (List.range (s.length + 1)).flatMap fun i =>
    ((m.windowStack s (s.take i)).filter fun f => f.origin == o).map Frame.act

def Machine.windowMember (m : Machine P) (o : StrandId) : Bool :=
  m.members.any fun x => x.1 == o

/-- The local stack still carries only ordinary calls of this origin.
Across a launch the machine remembers the affected physical bases.
At each receiving return read the final descriptor, so later placement
wins over a temporary hole and a later split wins over an earlier length. -/
def publishedWindow (member : StrandId → Bool) (live : StrandId → List ActId)
    (holders : ActId → List Root) (pending : List (ActId × Place))
    (extent : Place → Option WindowExtent) (origin : StrandId) (fs : List (Frame P))
    (ctl : Control P) (localEvent : Option WindowBoundary) : WindowStamp :=
  let waiting := fs.tail.takeWhile fun f => fs.head?.any fun g => g.origin == f.origin
  let plain : WindowStamp := ⟨none, [], localEvent⟩
  if localEvent.isNone && !ctl.returnsWindow then plain else
  match fs with
  | [] => plain
  | g :: _ =>
    if origin != g.origin then plain else
    let due := if ctl.returnsWindow then
        pending.filterMap fun (a, p) => if a == g.act then some p else none
      else []
    if localEvent.isNone && due.isEmpty then plain else
    let b := localEvent.getD ⟨g.act, [], none, false, [], [], none, [], false⟩
    let (same, outer, receivers) := launchCallers member live origin.length origin
    let now := if waiting.isEmpty then same else []
    let later := (if waiting.isEmpty then [] else same) ++ outer
    let changes := mergeExtents b.changes (due.filterMap extent)
    let event := { b with
      caller := g.act
      holders := (g.act :: now).flatMap holders
      changes
      receivers := if waiting.isEmpty then receivers else []
      delivered := !due.isEmpty }
    ⟨some event, (waiting.map (·.act) ++ later).flatMap holders, localEvent⟩

def rowStamp [Code C P] (c : C) (m : Machine P) (after : Store) (st : Strand P)
    (f : Frame P) (fs : List (Frame P)) (ctl : Control P) : WindowStamp :=
  let raw := windowBoundary c m.store after st f fs ctl
  let event := publishedWindow m.windowMember (m.liveWindows st.id) m.store.windowHolders m.memberWindows
    (windowChange after st) f.origin fs ctl raw
  { event with localBoundary := raw }

/-- An operation contributes to the next outer return. Every
return discharges its own entry before passing the final extents on. -/
def windowStrand (st : Strand P) (callers : List (Frame P)) (ctl : Control P)
    (boundary : Option WindowBoundary) : Strand P :=
  { st with windows := match ctl, callers, boundary with
    | .ret _, receiver :: rest, some b | .scopeExit .., receiver :: rest, some b =>
      let pending := if ctl.returnsWindow then st.windows.filter (·.1 != b.caller) else st.windows
      match rest with
      | [] => pending
      | parent :: _ =>
        if receiver.origin != parent.origin || b.changes.isEmpty ||
            st.attempt.any (fun a => !a.localAct parent.act) then pending else
        let old := (pending.lookup parent.act).getD []
        (parent.act, mergeExtents old b.changes) :: pending.filter (·.1 != parent.act)
    | _, _, _ => st.windows }

-- spec EXEC-5 37d029fb801eee2f
/-- Execute the row at the running frame's point: its accesses, then its
control. A step that is not defined changes nothing: the strand is stuck. -/
def rowStep [Code C P] (c : C) (env : Env) (m : Machine P) (st : Strand P) : StrandStep P :=
  match st.frames with
  | [] => .stop (.stuck "a strand with no activation")
  | f :: callers =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .stuck why => .stop (.stuck why)
    | .ok store evs ctl =>
      let accs := RowEvent.accesses evs
      let boundary := windowBoundary c m.store store st f callers ctl
      let kinds := (rowStamp c m store st f callers ctl).kinds evs
      let m1 := (({ m with store } : Machine P).emit st.id kinds).noteClaims accs
      applyControl env m1 (windowStrand st callers ctl boundary) f callers ctl accs ((accs.filter Access.shared).map fun _ => Effect.shared)

/-- A step the strand owes: a release, or an end of life. -/
def pendingStep (m : Machine P) (st : Strand P) : Pending → StrandStep P
  | .release p walk =>
    let ends := match m.store.get? p with
      | some (.owned v) => (walk v).map Effect.handleEnd
      | _ => []
    match release walk m st.id p with
    | .ok (m, pend) => .next (m.setStrand { st with pending := pend ++ st.pending }) ends
    | .error e => .stop (.stuck e)
  | .endOfLife o r =>
    match endOfLife m st.id o r with
    | .ok (m, pend) => .next (m.setStrand { st with pending := pend ++ st.pending }) []
    | .error e => .stop (.stuck e)
  | .drop act =>
    if (m.store.activation act).any Held.releaseWork then
      .stop (.stuck whyTailRelease)
    else
      let m : Machine P := m.emit st.id (activationEnd m act)
      let st := { st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) }
      .next ((m.dropActivation act).setStrand st) []

-- spec EXEC-8 9297a86b16c49d11
/-- Whether the execution has met exhaustion: the trusted base says that the
next step of some strand that has not completed meets it, and with that step
every strand that has not completed does. -/
def Machine.exhausted (m : Machine P) (env : Env) : Bool :=
  m.strands.any fun x => !x.completed && env.exhaust x.id x.steps

-- spec SHARE-3 60b70ff63f40e83f
-- spec SHARE-3 e21f139e01feccd2
-- spec SHARE-3 8a040f393bd3b2a1
-- spec SHARE-3 00281fad6c0fb3d0
-- spec SHARE-3 bb0f1dcaf25123ca
/-- A step of a begun atomic statement whose target is object `o`, with header
`h`, whose guard has read the one-word cells' values `seen` so far. The
statement holds every object it names, `h.held o`: it waits while another
strand holds any of them, its guard's test reads the states of all, and only
the target's state may be written (`StrandReach.writeHolding`). Each word the guard
reads is a read of its own, a shared effect, before the statement's point;
the point is a step at which no other statement holds an object of these and the
guard's test, on their states then and on the values read, is true: the
statement takes effect there, one shared effect, and holds the objects until
it completes. Between a word's read and the point another strand may claim
the word; a test that is false then reads the words again, and one that is
false with every word's claims unchanged waits, the strand stopping until a
step of another strand changes the state its test reads or claims a word. A
source's header names no word [SHARE-2], so its statement goes to the point at
once and its false guard waits for a change of its objects' states alone. -/
def atomicStep (m : Machine P) (st : Strand P) (o : ObjId) (h : Atomic)
    (seen : List (Held × Nat)) (next : P) : StrandStep P :=
  let s := st.id
  match h.words[seen.length]? with
  | some p =>
    let a : Access := { kind := .read, place := p }
    match p.root, a.defined m.store [], m.store.get? p with
    | .word w, true, some v =>
      let n := ((m.obj? w).map (·.claims)).getD 0
      .next ((m.emit s [.access a]).setStrand
        { st with mode := .atomic o h (seen ++ [(v, n)]) next }) [.shared]
    | _, _, _ => .stop (.stuck "a guard's word read of a place that is no live one-word cell's word")
  | none =>
    if (h.held o).any (fun i => m.strands.any fun x => x.id != s && x.holding.contains i) then .stop (.waits (.atomic o))
    else if let some name := h.resultBinding then
      if st.waitStates == some (guardStates m (h.held o)) || st.waitTurn == some m.shared then
        .stop (.waits (.atomic o))
      else
        match st.frames with
        | [] => .stop (.stuck "a guard call without a caller")
        | f :: _ =>
          let a : GuardAttempt P :=
            { target := o, header := h, entry := next, frames := st.frames,
              receiver := f.act, name, origin := f.origin, base := m.counts f.origin }
          let running := { st with
            mode := .run
            holding := h.held o
            readOnly := true
            attempt := some a
            waitStates := none
            waitTurn := none }
          .next (m.setStrand (running.goto next)) []
    else
      match evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] with
      | .error e => .stop (.stuck e)
      | .ok (true, reads) =>
        .next ((m.emit s (h.effects o ++ reads.map EvKind.access)).setStrand
          (Strand.goto { st with mode := .run, holding := h.held o, readOnly := h.readOnly } next)) [.shared]
      | .ok (false, _) =>
        let claimed := (h.words.zip seen).any fun (p, (_, n)) =>
          match p.root with
          | .word w => ((m.obj? w).map (·.claims != n)).getD true
          | _ => true
        if claimed then .next (m.setStrand { st with mode := .atomic o h [] next }) []
        else .stop (.waits (.atomic o))

/-- The first strand the join still waits for [WAIT-2, WAIT-3]. -/
def waitingAtJoin (m : Machine P) (ids : List StrandId) : Option StrandId :=
  ids.find? fun i =>
    match m.strand? i with
    | some x => !x.completed
    | none => false

-- spec LEAD.overlap-permission 067873b7dc8e1da2
-- spec EXEC-8 1df351a35bab7953
-- spec EXEC-8 31ed5c849fc16372
-- spec WAIT-3 2b1e5ce64c3d94a3
/-- The next step of strand `s`. Once the execution has ended or met resource
exhaustion no strand takes
a step, so no join, release or other scope exit executes, and a join of a
started strand that has not completed stays uncompleted, which is no abort
[WAIT-3]; the end is the return of the entry, which the root context `[]`
executes at its return sink, after the join and release steps the code places
before it, a context's end event (`Control.endExecution`), or the host's
termination (`terminateStep`), and when several could end it the first to
execute does. Exhaustion, which the trusted base
decides, stops the whole execution: once it has met exhaustion, every strand
that has not completed is in that stop, whatever its step would have done
[STOR-8, SCOPE-3]. -/
def stepStrand [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) : StrandStep P :=
  match m.ended with
  | some _ => .stop .ended
  | none =>
    match m.strand? s with
    | none => .absent
    | some st =>
      if st.completed then .completed
      else if m.exhausted env then .stop .exhausted
      else
        let st := { st with steps := st.steps + 1 }
        match st.pending with
        | p :: rest => pendingStep m { st with pending := rest } p
        | [] =>
          match st.mode with
          | .run => rowStep c env m st
          | .joining ids cells next =>
            match waitingAtJoin m ids with
            | some i => .stop (.waits (.join i))
            | none =>
              let acts : List ActId := ids.map fun i => (i, 0)
              match reduceCells (m.emit s (ids.map EvKind.join)) s st.reach acts 0 cells with
              | .ok m' =>
                match joinResults m' s st.reach ids with
                | .ok m' =>
                  let m' := m'.emit s (acts.flatMap (activationEnd m'))
                  let m'' := m'.dropActivations acts
                  .next (m''.setStrand (Strand.goto { st with mode := .run } next)) []
                | .error e => .stop (.stuck e)
              | .error e => .stop (.stuck e)
          | .host k dest _ next produced =>
            match produced with
            | none => .stop (.waits .host)
            | some v =>
              match lifecycleWrite (m.emit s [.hostResume k]) s st.writes (st.reached dest) v with
              | .ok m' => .next (m'.setStrand (Strand.goto { st with mode := .run } next)) [.host]
              | .error e => .stop (.stuck e)
          | .atomic o h seen next => atomicStep m st o h seen next

/-- Whether an order's place gives strand `s` its turn: it names `s`, or the
order's list is used up. -/
def namesNext (s : StrandId) : Option StrandId → Bool
  | some x => x == s
  | none => true

/-- Whether the inputs say that the host terminates the execution once `n`
host effects have taken effect: `termination` names a count no greater. -/
def terminatesBy (env : Env) (n : Nat) : Bool :=
  match env.inputs.termination with
  | some (k, _) => decide (k ≤ n)
  | none => false

/-- Whether the inputs say that the host terminates the execution now. -/
def terminates (env : Env) (m : Machine P) : Bool := terminatesBy env m.hostDone

-- spec EXEC-7 ac66785949ef8c9f
/-- Whether the inputs give strand `s` its turn for an effect that comes `k`
places after the effects of its kind already taken, the orders naming the
origin of its running activation. Host effects, the steps
that end the execution among them, follow the order of host effects; shared
effects the one total order of shared effects; the ends of an object's
handles that object's order; and the ends of the execution the order of
ends. An order whose list is used up gives every strand a turn, so the
interpreter can run code under orders that name only a prefix of its
effects; a run past the end of an order is not determined by its inputs
(`OrdersCover` in `Statements.lean`). A list no execution takes its effects
in is the order of no execution, so a run that it stops is none
(`Env.unordered` in `Statements.lean`). The place of the order of host effects
that the host's termination takes, and every later one, is no strand's turn
(`Inputs.termination`). -/
def inTurn (env : Env) (m : Machine P) (s : StrandId) (k : Nat) : Effect → Bool
  | .inner => true
  | .shared => namesNext (m.originOf s) (env.inputs.sharedOrder[m.shared + k]?)
  | .host =>
    namesNext (m.originOf s) (env.inputs.hostOrder[m.hostDone + k]?) && !terminatesBy env (m.hostDone + k)
  | .handleEnd o =>
    match m.obj? o with
    | some ob => namesNext (m.originOf s) ((env.inputs.handleEndOrder o)[ob.ended + k]?)
    | none => true
  | .ending => namesNext (m.originOf s) (env.inputs.firstEnd[m.ends + k]?)

/-- Whether the inputs give strand `s` its turn for every ordered effect of
one step, taken in the machine `m` before it. A step may take several effects
of one kind, such as the ends of two handles of one object that a released
value holds: each takes its own place in its order, the `k`th of them,
counting from 0, the `k`th after the places already taken. -/
def stepInTurn (env : Env) (m : Machine P) (s : StrandId) (e : List Effect) : Bool :=
  (List.range e.length).all fun i =>
    match e[i]? with
    | some x => inTurn env m s ((e.take i).count x) x
    | none => true

/-- The machine after a step, its counts of ordered effects advanced by the
effects of each kind the step took. The count of an object's handle ends is
the object's own, which the end of each handle advances (`endHandle`). -/
def commit (m : Machine P) (e : List Effect) : Machine P :=
  { m with shared := m.shared + e.count .shared,
           hostDone := m.hostDone + e.count .host,
           ends := m.ends + e.count .ending }

-- spec LEAD.overlap-permission 067873b7dc8e1da2
-- spec EXEC-7 b51b8fe0166e0ac8
/-- A step of strand `s` that the inputs allow. An execution may take any
such step next (`Reaches`): the interleaving of steps the inputs do not order
is not an input, and nothing records where a strand executes or whether two
execute at once. -/
def stepBy [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) : Option (Machine P) :=
  match stepStrand c env m s with
  | .next m' e => if stepInTurn env m s e then some (commit m' e) else none
  | _ => none

/-- Whether the host may take a step: the execution has not ended and has
met no exhaustion. -/
def Machine.hostMay (m : Machine P) (env : Env) : Bool :=
  m.ended.isNone && !m.exhausted env

/-- The host's production of the outcome of strand `s`'s outstanding waiting
host call, when the inputs give `s` its turn in the order of host effects
[HOST-2]: the outcome and what the host writes through the call's arguments
are the inputs' (`Inputs.hostOutcome`, `Inputs.hostWrites`), the writes take
effect now, and the strand takes the outcome at its resume. A host call that
does not wait has no such step: it completes in the step that makes it
(`applyControl`). -/
def produceStep (env : Env) (m : Machine P) (s : StrandId) : Option (Machine P) :=
  match m.strand? s with
  | none => none
  | some st =>
    match st.mode with
    | .host k dest writes next none =>
      if !st.completed && stepInTurn env m s [.host] then
        let o := st.origin
        let v := env.inputs.hostOutcome o k
        match produce m s st.writes k v ((writes.map st.reached).zip (env.inputs.hostWrites o k)) with
        | .ok m' => some (commit (m'.setStrand { st with mode := .host k dest writes next (some v) }) [.host])
        | .error _ => none
      else none
    | _ => none

/-- The host's termination of the execution with its status, once as many
host effects as `termination` names have taken effect, also where no host
call is outstanding [HOST-2]. Its event names the root context as its strand
and its origin, whatever activation the root context runs: its source is the
host, and it concerns no context's call. -/
def terminateStep (env : Env) (m : Machine P) : Option (Machine P) :=
  match env.inputs.termination with
  | some (k, status) =>
    if k ≤ m.hostDone then
      let e : Event := { strand := [], kind := .hostTermination status, origin := [], byHost := true }
      some (commit { m with
        ended := some [status]
        endedByHost := true
        trace := if m.record then m.trace.push e else m.trace } [.host, .ending])
    else none
  | none => none

/-- A step of a source that the inputs allow: a strand's (`stepBy`), or the
host's production of a strand's outcome or termination of the execution,
which it takes only while the execution has not ended and has met no
exhaustion. -/
def stepAt [Code C P] (c : C) (env : Env) (m : Machine P) : StepSource → Option (Machine P)
  | .strand s => stepBy c env m s
  | .host s => if m.hostMay env then produceStep env m s else none
  | .terminate => if m.hostMay env then terminateStep env m else none

/-- The events that prepare the entry's call: the creation of each object
that exists before it and a share for each further handle, which the
implementation makes as a caller would, then the binding of each reference
argument [PROG-3, EXEC-2, REF-1]. -/
def startEvents (s : EntryStart) : List EvKind :=
  s.objects.zipIdx.flatMap (fun x =>
      .create ([], x.2) :: List.replicate (x.1.handles - 1) (.share ([], x.2))) ++
    bindEvents s.act s.args

/-- The machine at the start of an execution of a code from `point`, whose
named constants hold `consts` and whose entry receives `s`: the root context
runs the entry in its activation, each argument is bound to its parameter as
a call binds it, the storage and the objects the arguments reach exist, and
each named constant's root holds its value, bound before any step for the
program's lifetime [PROG-3, CONST-2]. -/
def Machine.startAt (point : P) (consts : List (String × Owned)) (s : EntryStart) (record : Bool := true) :
    Machine P :=
  { store := {
      roots := s.roots ++ consts.map (fun x => (.constant x.1, .owned x.2))
      acts := s.acts },
    objects := s.objects.zipIdx.map (fun x => (([], x.2), { kind := x.1.kind, handles := x.1.handles })),
    strands := [{ id := [], frames := [{ point, act := s.act, origin := [] }] }],
    trace := if record then
        ((startEvents s).map fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray
      else #[],
    record,
    walks := s.objects.zipIdx.map (fun x => (([], x.2), x.1.walk)),
    origins := if s.caller.isEmpty && s.objects.isEmpty then []
      else [([], { acts := s.act.2 + 1, creations := s.objects.length })] }

/-- The machine at the start of an execution of a code: what its entry
receives is the code's (`Code.entryStart`). -/
def Machine.start [Code C P] (c : C) (record : Bool := true) : Machine P :=
  Machine.startAt (Code.entry c) (Code.consts c) (Code.entryStart c) record

/-- Each root of the start's store is one the entry's call brings, or a named
constant's, holding the value the code gives it. -/
theorem Machine.start_root_mem [Code C P] {c : C} {record : Bool} {r : Root} {h : Held}
    (mem : (r, h) ∈ (Machine.start c record : Machine P).store.roots) :
    (Code.entryStart c).Holds r h ∨ ∃ x v, (x, v) ∈ Code.consts c ∧ r = .constant x ∧ h = .owned v := by
  have mem : (r, h) ∈ (Code.entryStart c).roots ++ (Code.consts c).map
      (fun x => ((Root.constant x.1 : Root), (Held.owned x.2 : Held))) := mem
  rcases List.mem_append.mp mem with mem | mem
  · exact .inl (EntryStart.holds_of_mem mem)
  · obtain ⟨⟨x, v⟩, hx, he⟩ := List.mem_map.mp mem
    cases he
    exact .inr ⟨x, v, hx, rfl, rfl⟩

/-- What a root of the start's store holds. -/
theorem Machine.start_root?_some [Code C P] {c : C} {record : Bool} {r : Root} {h : Held}
    (hr : (Machine.start c record : Machine P).store.root? r = some h) :
    (Code.entryStart c).Holds r h ∨ ∃ x v, (x, v) ∈ Code.consts c ∧ r = .constant x ∧ h = .owned v :=
  Machine.start_root_mem (EntryStart.mem_of_lookup hr)

/-- A root that neither the entry's call brings nor a named constant has holds
nothing at the start. -/
theorem Machine.start_root?_none [Code C P] {c : C} {record : Bool} {r : Root}
    (hs : ∀ h, ¬ (Code.entryStart c).Holds r h) (hr : ∀ x, r ≠ .constant x) :
    (Machine.start c record : Machine P).store.root? r = none := by
  cases h : (Machine.start c record : Machine P).store.root? r with
  | none => rfl
  | some w =>
    rcases Machine.start_root?_some h with held | ⟨x, _, _, e, _⟩
    · exact absurd held (hs w)
    · exact absurd e (hr x)

/-- A reference of the start's store is an argument, bound in the entry's
activation. -/
theorem Machine.start_reference [Code C P] {c : C} {record : Bool} {r : Root} {h : Held} {ts : List Place}
    (mem : (r, h) ∈ (Machine.start c record : Machine P).store.roots) (ref : h.targets = some ts) :
    ∃ x, r = .binding (Code.entryStart c).act x ∧ (x, h) ∈ (Code.entryStart c).args := by
  rcases Machine.start_root_mem mem with held | ⟨_, _, _, _, rfl⟩
  · exact held.reference ref
  · cases ref

/-- Each place a reference of the start's store selects or depends on lies
under a root of the caller's, a named constant's or a frozen object's. -/
theorem Machine.start_admits [Code C P] {c : C} {record : Bool} {r : Root} {h : Held} {ts : List Place}
    (mem : (r, h) ∈ (Machine.start c record : Machine P).store.roots) (ref : h.targets = some ts)
    {p : Place} (hp : p ∈ ts ∨ p ∈ h.support.places) : (Code.entryStart c).admits p.root := by
  obtain ⟨x, _, arg⟩ := Machine.start_reference mem ref
  refine (Code.entryStart_formed c).refs _ arg p ?_
  rcases hp with hp | hp
  · exact .inl (by show p ∈ h.targets.getD []; rw [ref]; exact hp)
  · exact .inr hp

/-- Each place a root of the start's store holds, as a reference's target or
support, is an argument's and lies under a root a reference may reach. -/
theorem Machine.start_selects [Code C P] {c : C} {record : Bool} {r : Root} {h : Held}
    (mem : (r, h) ∈ (Machine.start c record : Machine P).store.roots) {p : Place}
    (hp : p ∈ h.targets.getD [] ++ h.support.places) :
    ∃ x, r = .binding (Code.entryStart c).act x ∧ (x, h) ∈ (Code.entryStart c).args ∧
      (Code.entryStart c).admits p.root := by
  cases ht : h.targets with
  | none =>
    cases h with
    | owned => simp [Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors] at hp
    | ref => cases ht
    | range => cases ht
  | some ts =>
    obtain ⟨x, e, arg⟩ := Machine.start_reference mem ht
    refine ⟨x, e, arg, Machine.start_admits mem ht ?_⟩
    rw [ht] at hp
    exact List.mem_append.mp hp

/-- Every root of the start's store exists. -/
theorem Machine.start_rootExists [Code C P] {c : C} {record : Bool} {r : Root} {h : Held}
    (mem : (r, h) ∈ (Machine.start c record : Machine P).store.roots) :
    (Machine.start c record : Machine P).store.rootExists r = true := by
  cases r with
  | binding a x =>
    have act : a ∈ (Code.entryStart c).acts := by
      rcases Machine.start_root_mem mem with held | ⟨_, _, _, e, _⟩
      · exact held.act_mem rfl
      · cases e
    exact List.contains_iff_mem.mpr act
  | _ => rfl

/-- The counts of the root context at the start, and of no other origin. -/
theorem Machine.start_counts [Code C P] {c : C} {record : Bool} {o : StrandId} :
    (Machine.start c record : Machine P).counts o =
      if o = [] then
        { acts := (Code.entryStart c).act.2 + 1, creations := (Code.entryStart c).objects.length }
      else {} := by
  show (((if (Code.entryStart c).caller.isEmpty && (Code.entryStart c).objects.isEmpty then []
      else [(([] : StrandId),
        ({ acts := (Code.entryStart c).act.2 + 1, creations := (Code.entryStart c).objects.length } : Counts))]).find?
          (·.1 == o)).map (·.2)).getD {} = _
  generalize Code.entryStart c = s
  cases hc : s.caller with
  | nil =>
    cases ho : s.objects with
    | nil => cases o <;> simp [EntryStart.act, hc]
    | cons => cases o <;> simp [EntryStart.act, hc]
  | cons => cases o <;> simp [EntryStart.act, hc]

theorem EntryStart.keyed {α : Type} (l : List α) :
    ((l.zipIdx.map (fun x => ((([], x.2) : ObjId), x.1))).map (·.1)).Nodup := by
  have nd : (l.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  unfold List.Nodup at nd ⊢
  simp only [List.pairwise_map] at nd ⊢
  exact nd.imp fun h e => h (Prod.mk.inj e).2

/-- An object of the start is one the entry's call brings. -/
theorem Machine.start_obj?_some [Code C P] {c : C} {record : Bool} {o : ObjId} {b : Obj}
    (h : (Machine.start c record : Machine P).obj? o = some b) :
    ∃ i x, o = ([], i) ∧ (Code.entryStart c).objects[i]? = some x ∧
      b = { kind := x.kind, handles := x.handles } := by
  have mem := EntryStart.mem_of_lookup h
  obtain ⟨⟨x, i⟩, hx, e⟩ := List.mem_map.mp mem
  cases e
  exact ⟨i, x, rfl, List.mk_mem_zipIdx_iff_getElem?.mp hx, rfl⟩

theorem Machine.start_obj?_of_get [Code C P] {c : C} {record : Bool} {i : Nat} {x : StartObject}
    (h : (Code.entryStart c).objects[i]? = some x) :
    (Machine.start c record : Machine P).obj? ([], i) = some { kind := x.kind, handles := x.handles } := by
  refine EntryStart.lookup_of_mem ?_ (List.mem_map.mpr ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.mpr h, rfl⟩)
  have k := EntryStart.keyed (Code.entryStart c).objects
  rw [List.map_map] at k
  show ((List.map _ _).map _).Nodup
  rw [List.map_map]
  exact k

/-- An object of the start has the walk the entry's call brings. -/
theorem Machine.start_walk?_of_get [Code C P] {c : C} {record : Bool} {i : Nat} {x : StartObject}
    (h : (Code.entryStart c).objects[i]? = some x) :
    (Machine.start c record : Machine P).walk? ([], i) = some x.walk := by
  refine EntryStart.lookup_of_mem ?_ (List.mem_map.mpr ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.mpr h, rfl⟩)
  have k := EntryStart.keyed (Code.entryStart c).objects
  rw [List.map_map] at k
  show ((List.map _ _).map _).Nodup
  rw [List.map_map]
  exact k

/-- Exactly the objects counted by the root context's creations exist at the
start. -/
theorem Machine.start_obj?_none [Code C P] {c : C} {record : Bool} {o : ObjId} :
    (Machine.start c record : Machine P).obj? o = none ↔
      ((Machine.start c record : Machine P).counts o.1).creations ≤ o.2 := by
  rw [Machine.start_counts]
  obtain ⟨s, i⟩ := o
  dsimp only
  by_cases hs : s = []
  · subst hs
    rw [ite_eq_left rfl]
    show _ ↔ (Code.entryStart c).objects.length ≤ i
    constructor
    · intro none
      refine Nat.le_of_not_lt fun lt => ?_
      have get := List.getElem?_eq_getElem lt
      rw [Machine.start_obj?_of_get get] at none
      cases none
    · intro le
      cases h : (Machine.start c record : Machine P).obj? ([], i) with
      | none => rfl
      | some b =>
        obtain ⟨j, x, e, get, _⟩ := Machine.start_obj?_some h
        obtain rfl : i = j := (Prod.mk.inj e).2
        rw [List.getElem?_eq_none le] at get
        cases get
  · rw [ite_eq_right hs]
    refine ⟨fun _ => Nat.zero_le _, fun _ => ?_⟩
    cases h : (Machine.start c record : Machine P).obj? (s, i) with
    | none => rfl
    | some b =>
      obtain ⟨j, x, e, _, _⟩ := Machine.start_obj?_some h
      exact absurd (Prod.mk.inj e).1 hs

/-- An object with no record at the start has no root there. -/
theorem Machine.start_root?_object [Code C P] {c : C} {record : Bool} {k : ObjKind} {o : ObjId}
    (absent : (Machine.start c record : Machine P).obj? o = none) :
    (Machine.start c record : Machine P).store.root? (k.root o) = none := by
  refine Machine.start_root?_none (fun h held => ?_) (ObjKind.root_ne_constant k o)
  obtain ⟨i, x, rfl, get, _⟩ := held.objectRoot rfl
  rw [Machine.start_obj?_of_get get] at absent
  cases absent

/-- A record of the start's is of an object the entry's call brings, whose
number is below the root context's count of creations. -/
theorem Machine.start_objects_mem [Code C P] {c : C} {record : Bool} {o : ObjId} {b : Obj}
    (h : (o, b) ∈ (Machine.start c record : Machine P).objects) :
    ∃ i x, o = ([], i) ∧ (Code.entryStart c).objects[i]? = some x ∧
      b = { kind := x.kind, handles := x.handles } ∧
      o.2 < ((Machine.start c record : Machine P).counts o.1).creations := by
  obtain ⟨⟨x, i⟩, hx, e⟩ := List.mem_map.mp h
  cases e
  have get := List.mk_mem_zipIdx_iff_getElem?.mp hx
  refine ⟨i, x, rfl, get, rfl, ?_⟩
  rw [Machine.start_counts, ite_eq_left rfl]
  exact (List.getElem?_eq_some_iff.mp get).1

theorem Machine.start_objects_nodup [Code C P] (c : C) (record : Bool := true) :
    ((Machine.start c record : Machine P).objects.map (·.1)).Nodup := by
  have k := EntryStart.keyed (Code.entryStart c).objects
  rw [List.map_map] at k
  show ((List.map _ _).map _).Nodup
  rw [List.map_map]
  exact k

/-- Every activation of the start is the root context's and counted. -/
theorem Machine.start_acts [Code C P] {c : C} {record : Bool} {a : ActId}
    (h : a ∈ (Machine.start c record : Machine P).store.acts) :
    a.1 = [] ∧ a.2 < ((Machine.start c record : Machine P).counts a.1).acts := by
  obtain ⟨root, le⟩ := EntryStart.of_mem_acts (s := Code.entryStart c) h
  refine ⟨root, ?_⟩
  rw [Machine.start_counts, ite_eq_left root]
  exact Nat.lt_succ_of_le le

theorem Machine.start_acts_pos [Code C P] (c : C) (record : Bool := true) (o : StrandId) :
    0 < ((Machine.start c record : Machine P).counts o).acts := by
  rw [Machine.start_counts]
  split
  · exact Nat.succ_pos _
  · exact Nat.one_pos

/-- Every object of the start is live and has a handle. -/
theorem Machine.start_obj?_live [Code C P] {c : C} {record : Bool} {o : ObjId} {b : Obj}
    (h : (Machine.start c record : Machine P).obj? o = some b) : b.live = true ∧ 0 < b.handles := by
  obtain ⟨i, x, _, get, rfl⟩ := Machine.start_obj?_some h
  exact ⟨rfl, ((Code.entryStart_formed c).counted i x get).2⟩

/-- A walk of the start is of an object the entry's call brings. -/
theorem Machine.start_walk_mem [Code C P] {c : C} {record : Bool} {o : ObjId} {w : Owned → List ObjId}
    (h : (o, w) ∈ (Machine.start c record : Machine P).walks) :
    ∃ i x, o = ([], i) ∧ (Code.entryStart c).objects[i]? = some x ∧ w = x.walk := by
  obtain ⟨⟨x, i⟩, hx, e⟩ := List.mem_map.mp h
  cases e
  exact ⟨i, x, rfl, List.mk_mem_zipIdx_iff_getElem?.mp hx, rfl⟩

/-- An event of the start is the root context's: the creation or a share of
an object the entry's call brings, or the binding of a reference argument. -/
theorem Machine.start_event [Code C P] {c : C} {record : Bool} {e : Event}
    (h : e ∈ (Machine.start c record : Machine P).trace.toList) :
    e.strand = [] ∧ e.origin = [] ∧ e.byHost = false ∧
      ((∃ i x, (Code.entryStart c).objects[i]? = some x ∧ (e.kind = .create ([], i) ∨ e.kind = .share ([], i))) ∨
        ∃ x v ts, (x, v) ∈ (Code.entryStart c).args ∧ v.targets = some ts ∧
          e.kind = .refBind (.binding (Code.entryStart c).act x) ts v.support) := by
  have h : e ∈ (if record then
      ((startEvents (Code.entryStart c)).map fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray
      else #[]).toList := h
  cases record with
  | false => simp at h
  | true =>
    simp only [↓reduceIte, List.toList_toArray] at h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    refine ⟨rfl, rfl, rfl, ?_⟩
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨⟨x, i⟩, hx, hk⟩ := List.mem_flatMap.mp hk
      refine .inl ⟨i, x, List.mk_mem_zipIdx_iff_getElem?.mp hx, ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inl rfl
      · exact .inr (List.eq_of_mem_replicate hk)
    · obtain ⟨⟨x, v⟩, hx, hk⟩ := List.mem_filterMap.mp hk
      obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact .inr ⟨x, v, ts, hx, ht, rfl⟩

/-- The start ends no object's life. -/
theorem Machine.start_event_keeps [Code C P] {c : C} {record : Bool} {e : Event}
    (h : e ∈ (Machine.start c record : Machine P).trace.toList) (o : ObjId) (r : Bool) :
    e.kind ≠ .endOfLife o r := by
  obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event h <;> rw [k] <;> simp

/-- The start accesses no place. -/
theorem Machine.start_event_access [Code C P] {c : C} {record : Bool} {e : Event}
    (h : e ∈ (Machine.start c record : Machine P).trace.toList) (a : Access) : e.kind ≠ .access a := by
  obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event h <;> rw [k] <;> simp

/-- Each object of a recorded start has its creation there. -/
theorem Machine.start_created [Code C P] {c : C} {o : ObjId}
    (h : (Machine.start c : Machine P).obj? o ≠ none) :
    ∃ e ∈ (Machine.start c : Machine P).trace.toList, e.kind = .create o ∧ e.origin = o.1 := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨i, x, rfl, get, _⟩ := Machine.start_obj?_some hb
  have mem : EvKind.create ([], i) ∈ startEvents (Code.entryStart c) :=
    List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.mpr get, List.mem_cons_self⟩)
  refine ⟨{ strand := [], kind := .create ([], i), origin := [] }, ?_, rfl, rfl⟩
  exact List.mem_map.mpr ⟨_, mem, rfl⟩

/-- A map by an injective function keeps a list's entries distinct. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun mem => ?_, nodup_map_of_inj inj h.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp mem
    have hba := inj b a e
    subst hba
    exact h.1 hb

/-- The roots of the start's store are distinct: those the entry's call brings
(`EntryStart.Formed`) and one for each named constant (`Code.consts_names`). -/
theorem Machine.start_roots_nodup [Code C P] (c : C) (record : Bool := true) :
    ((Machine.start c record : Machine P).store.roots.map (·.1)).Nodup := by
  show (((Code.entryStart c).roots ++ (Code.consts c).map
      (fun x => ((Root.constant x.1 : Root), (Held.owned x.2 : Held)))).map (·.1)).Nodup
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨(Code.entryStart_formed c).nodup_roots, ?_, ?_⟩
  · have e : ∀ l : List (String × Owned),
        (l.map (fun x => ((Root.constant x.1 : Root), (Held.owned x.2 : Held)))).map (·.1) =
          (l.map (·.1)).map Root.constant := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, ih]
    rw [e]
    exact nodup_map_of_inj (fun _ _ h => Root.constant.inj h) (Code.consts_names (P := P) c)
  · intro a ha b hb eq
    obtain ⟨⟨r, h⟩, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact (EntryStart.holds_of_mem hr).ne_constant _ eq

/-- A root of a store whose roots are distinct holds what its entry holds. -/
theorem Store.root?_of_mem {s : Store} {r : Root} {v : Held} (hn : (s.roots.map (·.1)).Nodup)
    (hm : (r, v) ∈ s.roots) : s.root? r = some v := by
  unfold Store.root?
  generalize s.roots = xs at hn hm
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with eq | hm
    · subst x
      simp
    · have ne : x.1 ≠ r := by
        intro he
        exact hn.1 (List.mem_map.mpr ⟨(r, v), hm, he.symm⟩)
      simpa [List.find?_cons, ne] using ih hn.2 hm

/-- A root the entry's call brings holds, at the start, what the call gives
it. -/
theorem Machine.start_root?_of_holds [Code C P] {c : C} {record : Bool} {r : Root} {h : Held}
    (held : (Code.entryStart c).Holds r h) : (Machine.start c record : Machine P).store.root? r = some h :=
  Store.root?_of_mem (Machine.start_roots_nodup c record)
    (List.mem_append_left _ (EntryStart.mem_of_holds held))

/-- The start binds each argument in the entry's activation. -/
theorem Machine.start_arg [Code C P] {c : C} {record : Bool} {x : String} {v : Held}
    (arg : (x, v) ∈ (Code.entryStart (P := P) c).args) :
    (Machine.start c record : Machine P).store.root? (.binding (Code.entryStart (P := P) c).act x) = some v :=
  Machine.start_root?_of_holds (.arg arg)

/-- A named constant's root holds, at the start, the value the code gives it. -/
theorem Machine.start_root?_of_mem [Code C P] {c : C} {record : Bool} {x : String} {v : Owned}
    (h : (x, v) ∈ Code.consts c) :
    (Machine.start c record : Machine P).store.root? (.constant x) = some (.owned v) :=
  Store.root?_of_mem (Machine.start_roots_nodup c record)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(x, v), h, rfl⟩))

/-- A code that carries what its entry receives [PROG-3]: the code, the
start, and that a caller established it. Its points and rows are the code's. -/
structure Started (C : Type) where
  code : C
  start : EntryStart
  formed : start.Formed

instance [Code C P] : Code (Started C) P where
  entry c := Code.entry c.code
  rowAt c := Code.rowAt c.code
  windowEntry c := Code.windowEntry c.code
  consts c := Code.consts c.code
  consts_static c := Code.consts_static c.code
  consts_names c := Code.consts_names c.code
  entryStart c := c.start
  entryStart_formed c := c.formed

/-- The machines an execution of code may pass through, from `m`: each a
step of some strand or of the host that the inputs allow. -/
inductive Reaches [Code C P] (c : C) (env : Env) : Machine P → Machine P → Prop where
  | refl (m : Machine P) : Reaches c env m m
  | step (m m' m'' : Machine P) (src : StepSource) :
      stepAt c env m src = some m' → Reaches c env m' m'' → Reaches c env m m''

/-- A further step of a machine an execution reaches is reached. -/
theorem Reaches.tail [Code C P] {c : C} {env : Env} {m m' m'' : Machine P} {s : StepSource}
    (r : Reaches c env m m') : stepAt c env m' s = some m'' → Reaches c env m m'' := by
  induction r with
  | refl m => intro h; exact Reaches.step m m'' m'' s h (Reaches.refl m'')
  | step m m₁ m₂ t h₁ _ ih => intro h; exact Reaches.step m m₁ m'' t h₁ (ih h)

/-- `m` reaches `n` by steps after each of which strand `s` has more than `d`
frames: the steps of a call its strand made with `d` frames, up to the
return of that call, a self-tail transfer keeping the depth. -/
inductive ReachesAbove [Code C P] (c : C) (env : Env) (s : StrandId) (d : Nat) :
    Machine P → Machine P → Prop where
  | refl (m : Machine P) : ReachesAbove c env s d m m
  | step (m m' n : Machine P) (src : StepSource) :
      stepAt c env m src = some m' → (∀ st, m'.strand? s = some st → d < st.frames.length) →
      ReachesAbove c env s d m' n → ReachesAbove c env s d m n

/-- A machine at which neither a strand nor the host takes a further step. -/
def Final [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ src, stepAt c env m src = none

-- spec WAIT-2 d5a6ad38ba6c5135
/-- An unbounded execution `ms` under the schedule `sched`, which at each turn
gives the source, a strand or one of the host's steps, that tries to step, is
fair when each source that can step at some turn either steps or stops being
able to at some later turn: weak fairness. A strand that does not wait, or
whose host outcome has been produced or whose joined strand has completed,
eventually takes its next step, and a begun atomic statement whose objects
stay free and whose guard stays true eventually takes effect: its strand can
then step (`atomicStep`).

Weak fairness admits starvation. A begun statement that can take effect only
while no other strand holds any of its objects may lose that ability before
each of its turns and never take effect: the contention case of
`Fixtures/Starvation.lean` has such an execution, which is fair
(`contention_fair_not_starvationFree`). WAIT-2 promises that such a statement
takes effect, and `StarvationFree` states that part of its promise.

`Fair` is what the model requires of a schedule, and it requires it of every
execution and of every source, each member of an overlap site included. The
runtime is trusted to keep WAIT-2's promise, which the model does not prove,
and WAIT-2 promises less than `Fair` asks in three places. It promises a
context its next step only while at most as many contexts as the runtime has
drivers compute for ever (`BoundedComputing`), whether or not every block
ends. It promises a begun statement its effect only while, in addition, every
statement's block ends (`BlocksEnd`). And it promises nothing to one member
beside another of the same run that never completes, whose steps are the steps
of one context. A statement that takes `Fair` as its premise therefore speaks
of the runtime's executions where both premises hold and no such member
exists, such as each
fair execution that ends (`reachesWaits_of_ended`, `FairEnd.lean`), among them
every fair execution of the first case (`firstCase_reachesWaits`). -/
def Fair [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (sched : Nat → StepSource) : Prop :=
  (∀ n, ms (n + 1) = (stepAt c env (ms n) (sched n)).getD (ms n)) ∧
  ∀ n s, (stepAt c env (ms n) s).isSome →
    ∃ k, n ≤ k ∧ ((sched k = s ∧ (stepAt c env (ms k) s).isSome) ∨ (stepAt c env (ms k) s).isNone)

/-- Whether a context's strand `st` has completed or is at a legal wait: at a
waiting host call, at an atomic statement it has begun, or at a join of
contexts, also where the wait ends at once [WAIT-2]. A host call that does not
wait puts the strand in no mode of its own (`applyControl`).

The join of an overlap site's members is no wait of the context, whose steps
the members' steps are, so a context that computes for ever inside overlapped
runs is not at a wait at any of their joins. A site with no member leaves a
join of no strand, as a source join of no context does; both count as
computing, since the mode does not tell them apart. So a context that for ever
joins no context counts as computing here, where WAIT-2 has it reach a wait
each time: the premise is then harder to meet and the promise is narrower. -/
def Machine.doneOrWaiting (m : Machine P) (st : Strand P) : Bool :=
  st.completed ||
    match st.mode with
    | .run => false
    | .joining ids _ _ => !ids.isEmpty && ids.all fun i =>
        match m.strand? i with
        | some x => !x.member
        | none => false
    | _ => true

/-- At `m`, the context `s` has completed or is at a legal wait, or the
execution has ended [EXEC-8] or met exhaustion [SCOPE-3]. Once it has ended or
met exhaustion no strand takes a further step, so none goes on without
reaching its completion or a wait; and the return of the entry ends the
execution without marking the root's strand completed (`applyControl`), so an
execution that ends reaches its end, not the root's completion. -/
def SettledAt (env : Env) (m : Machine P) (s : StrandId) : Prop :=
  m.ended.isSome ∨ m.exhausted env = true ∨
    ∀ st, m.strand? s = some st → m.doneOrWaiting st = true

/-- Each context, from each turn at which it exists, is settled at that turn
or a later one: no context computes for ever. It is stronger than WAIT-2's
premise of progress, which it implies for every driver count
(`boundedComputing_of_reachesWaits`). It reads the execution's turns, not the
strand's own steps, so a strand that the schedule never gives a turn while it
runs fails it; that is `Fair`'s to exclude. -/
def ReachesWaits (env : Env) (ms : Nat → Machine P) : Prop :=
  ∀ n s st, (ms n).strand? s = some st → st.member = false →
    ∃ k, n ≤ k ∧ SettledAt env (ms k) s

/-- From turn `n` on the context `s` never reaches its completion or a legal
wait, and the execution neither ends nor meets exhaustion. A member of an
overlap site is no context: its context's own strand is at the site's join,
which is no wait, so the context is counted once. -/
def ComputesFrom (env : Env) (ms : Nat → Machine P) (n : Nat) (s : StrandId) : Prop :=
  (∃ st, (ms n).strand? s = some st ∧ st.member = false) ∧
    ∀ k, n ≤ k → ¬ SettledAt env (ms k) s

/-- WAIT-2's first premise of progress, for a context's next step and a
statement's effect alike, read of one execution: at every turn, the contexts
that from that turn never reach their completion or a legal wait are at most `drivers`, the runtime's driver count [PRE-2]. The count is a
parameter, not a part of `Env`, since no step of the machine reads it. -/
def BoundedComputing (drivers : Nat) (env : Env) (ms : Nat → Machine P) : Prop :=
  ∀ n (cs : List StrandId), cs.Nodup → (∀ s ∈ cs, ComputesFrom env ms n s) → cs.length ≤ drivers

/-- Where no context computes for ever, WAIT-2's first premise holds at every
driver count. -/
theorem boundedComputing_of_reachesWaits {env : Env} {ms : Nat → Machine P}
    (h : ReachesWaits env ms) (drivers : Nat) : BoundedComputing drivers env ms := by
  intro n cs _ hcs
  cases cs with
  | nil => exact Nat.zero_le _
  | cons s rest =>
    obtain ⟨⟨st, hst, hmem⟩, hnever⟩ := hcs s (List.mem_cons_self ..)
    obtain ⟨k, hk, hset⟩ := h n s st hst hmem
    exact absurd hset (hnever k hk)

/-- WAIT-2's second premise of progress, for a begun statement's effect alone
and not for a context's next step, read of one execution:
each strand that holds an object, which it does from the step at which its
statement takes effect until the statement completes, holds none at some later
turn, unless the execution has ended or met exhaustion by then. The evaluation
of a guard is a part of one step of the model, so it always ends and needs no
premise here. -/
def BlocksEnd (env : Env) (ms : Nat → Machine P) : Prop :=
  ∀ n s st, (ms n).strand? s = some st → st.holding ≠ [] →
    ∃ k, n ≤ k ∧ ((ms k).ended.isSome ∨ (ms k).exhausted env = true ∨
      ∀ st', (ms k).strand? s = some st' → st'.holding = [])

/-- Strand `s` is at a begun atomic statement on `o` with the header `h`,
which goes on at `next` once it takes effect; its guard has read any of its
one-word cells' values so far. -/
def AtStatement (m : Machine P) (s : StrandId) (o : ObjId) (h : Atomic) (next : P) : Prop :=
  ∃ st seen, m.strand? s = some st ∧ st.mode = .atomic o h seen next

/-- The value at `m` of the guard of a statement on `o` with the header `h`:
its test on the states of all the objects the statement names (`h.held o`)
and on the values the one-word cells it reads hold then; false where such a
cell holds no value or the test is not defined. A header with no guard has the test that is true. -/
def guardNow (m : Machine P) (o : ObjId) (h : Atomic) : Bool :=
  match h.words.mapM m.store.get? with
  | some vs =>
    match evalTest (h.held o) (h.test vs) m.store [] with
    | .ok (b, _) => b
    | .error _ => false
  | none => false

-- spec WAIT-2 d5a6ad38ba6c5135
/-- An unbounded execution `ms` is free of starvation under `drivers` drivers
when, while at most that many contexts compute for ever (`BoundedComputing`)
and every statement's block ends (`BlocksEnd`), each atomic statement that has
begun, and that has no guard or whose guard is true in the states of the
objects it names and in the words its header names, none for a source's
statement [SHARE-2], at every turn from some turn on, takes effect: at some later turn its strand is no
longer at that statement, unless the execution has ended [EXEC-8] or met
exhaustion [SCOPE-3] by then.

Unlike `Fair`, it is conditional: of an execution in which more contexts than
drivers compute for ever, or in which a block never ends, it asks nothing, as
WAIT-2 promises nothing there. WAIT-2's promise for a begun
statement is `Fair` and `StarvationFree` together. Alone, `StarvationFree`
holds of an execution that never gives a turn to more running contexts than
there are drivers, since they fail the premise, so a statement about progress
under contention takes both as its premises; `StarvationFree` is the part of
the promise that `Fair` lacks. Like `Fair` it is what the model requires of a
schedule, and the runtime keeping WAIT-2's promise is a responsibility of the
trusted base that the model does not prove. A statement takes it as a premise
only where it needs it: one that holds under weak fairness alone, such as each
statement over `Fair` of code whose every path of steps is bounded, does not
take it. The contention case of `Fixtures/Starvation.lean` has a fair
execution that is not free of starvation and another that is
(`contention_served_fair_starvationFree`). -/
def StarvationFree (drivers : Nat) (env : Env) (ms : Nat → Machine P) : Prop :=
  BoundedComputing drivers env ms → BlocksEnd env ms →
    ∀ n s o h next, AtStatement (ms n) s o h next →
      (∃ j, ∀ k, j ≤ k → guardNow (ms k) o h = true) →
      ∃ k, n ≤ k ∧ ((ms k).ended.isSome ∨ (ms k).exhausted env = true ∨
        ¬ AtStatement (ms k) s o h next)

/-- How a run of the interpreter ends. -/
inductive Outcome (P : Type) where
  /-- The execution ended with a status. -/
  | ended (results : List Held) (m : Machine P)
  /-- No strand takes a further step that the inputs allow; `stops` gives the
  stop of each strand that has not completed and takes no step at all. -/
  | stopped (stops : List (StrandId × Stop)) (m : Machine P)
  /-- The run took the number of steps it was given. -/
  | outOfFuel (m : Machine P)

/-- The stop of each strand that takes no step now. -/
def stopsOf [Code C P] (c : C) (env : Env) (m : Machine P) : List (StrandId × Stop) :=
  m.strands.filterMap fun st =>
    match stepStrand c env m st.id with
    | .stop x => some (st.id, x)
    | _ => none

/-- The step the interpreter takes, one that `stepAt` allows: the host's
termination when the inputs say it terminates now; else the first strand
whose step the inputs do not order; else the first whose ordered effects are
in turn; else the host's production of the outcome of the first strand whose
production is in turn. When the inputs allow no step, the run takes none. -/
def pick [Code C P] (c : C) (env : Env) (m : Machine P) : Option (Machine P) :=
  if terminates env m then stepAt c env m .terminate
  else
    let cs := m.strands.filterMap fun st =>
      match stepStrand c env m st.id with
      | .next m' e => some (st.id, m', e)
      | _ => none
    match cs.find? (fun (_, _, e) => e.all (· == .inner)) with
    | some (_, m', e) => some (commit m' e)
    | none =>
      match cs.find? (fun (s, _, e) => stepInTurn env m s e) with
      | some (_, m', e) => some (commit m' e)
      | none => m.strands.findSome? fun st => stepAt c env m (.host st.id)

-- spec EXEC-8 cf5cf92e6d642f49
/-- Run from a machine for at most `fuel` steps. When no strand can step, the
run stops and reports each strand's stop; an execution whose strands all
wait for one another is reported so, which is not an outcome of the
program. -/
def runFrom [Code C P] (c : C) (env : Env) : Nat → Machine P → Outcome P
  | 0, m => .outOfFuel m
  | n + 1, m =>
    match m.ended with
    | some v => .ended v m
    | none =>
      match pick c env m with
      | some m' => runFrom c env n m'
      | none => .stopped (stopsOf c env m) m

/-- Run code with an environment for at most `fuel` steps; `record` keeps the
trace of events. -/
def run [Code C P] (c : C) (env : Env := {}) (fuel : Nat := 10000000) (record : Bool := true) :
    Outcome P :=
  runFrom c env fuel (Machine.start c record)

end Kernel

namespace Kernel

namespace ScopeExit

section Machines

variable {P : Type}

private theorem mapped (t : Strand P) (x : StrandId) (xs : List (Strand P)) :
    (xs.map fun a => if a.id == t.id then t else a).find? (·.id == x) =
      (xs.find? (·.id == x)).map (fun a => if x = t.id then t else a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, ih]
    by_cases same : a.id = t.id
    · by_cases hit : t.id = x
      · simp [same, hit]
      · have miss : (t.id == x) = false := by simp [hit]
        simp [same, miss]
    · by_cases hit : a.id = x
      · subst x; simp [same]
      · have miss : (a.id == x) = false := by simp [hit]
        simp [same, miss]

/-- The strand a machine finds by an identity after one strand was replaced. -/
theorem strand?_commit_set (M : Machine P) (X : Strand P) (e : List Effect) (t : StrandId) :
    (commit (M.setStrand X) e).strand? t = (M.strand? t).map (fun a => if t = X.id then X else a) :=
  mapped X t M.strands

end Machines

end ScopeExit

end Kernel

namespace Kernel

section

variable {P : Type}

/-- Appending events to the trace changes no strand. -/
theorem Machine.emit_strands (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).strands = m.strands := by
  unfold Machine.emit
  split <;> rfl

/-- Appending events to the trace changes no store. -/
theorem Machine.emit_store (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).store = m.store := by
  unfold Machine.emit
  split <;> rfl

/-- A lifecycle step's write changes no strand. -/
theorem lifecycleWrite_strands {m m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place}
    {v : Held} (h : lifecycleWrite m s holding dest v = .ok m') : m'.strands = m.strands := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    exact Machine.emit_strands _ _ _
  · cases h

/-- Writing a return's results to their destinations changes no strand. -/
theorem writePairs_strands {s : StrandId} {holding : List ObjId} {pairs : List (Place × Held)} :
    ∀ {m m' : Machine P}, writePairs m s holding pairs = .ok m' → m'.strands = m.strands := by
  induction pairs with
  | nil =>
    intro m m' h
    simp only [writePairs, Except.ok.injEq] at h
    rw [← h]
  | cons pv rest ih =>
    intro m m' h
    obtain ⟨p, v⟩ := pv
    cases h1 : lifecycleWrite m s holding p v with
    | error err => simp [writePairs, h1] at h
    | ok m1 =>
      simp only [writePairs, h1] at h
      rw [ih h, lifecycleWrite_strands h1]

end

end Kernel
