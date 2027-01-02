module

public import Whitefoot.ArgumentStatements
public import Whitefoot.WrittenPaths
public import Whitefoot.MemberSelections

/-!
# What an activation reaches of the storage it was passed [EFF-2, EFF-5, PAR-1]

A caller compares a call by substituting actual paths into the callee's row
in the store where the call begins. `RowCoveredFromStart` classifies accesses
to places passed to an activation (`PassedTo`), including accesses made by
activations begun from it. An access can use an installed member operand, be a member handback, fall in a
result destination chosen by the caller, or lie under a declared row path.
The handback case (`CallProof.ReturnLayer`) records the write at its access
index and requires a member launch at the step that began the activation
being checked. Across an ordinary call the result or row obligation remains.

Row coverage reads the row in the store where the activation first runs,
with a last `next` as `free` and a last `last` as `filled` (`Loc.duringCall`).
A function-row write requires a `writes` entry. `NodesCoverAccesses` keeps the handback
and result cases separate from the statement that supplies a covering path.
`OtherAccesses` classifies accesses outside the places passed to the activation.

Each premise here speaks of the machines of one execution (`RunTo`). None names
a kind of member or asks that every machine the code may reach realize the
program: `RealizesProgram` says nothing of the machines after a launch took a
site's permission.

What the members of a run accumulate the join combines into the cell for the
activation that launched it (`JoinReduces`), so the row covers that too [WAIT-2,
PAR-4]. It reads the copies the members kept, bindings the machine alone names
(`CopyRoot`), which no activation was passed. One kind of access is left out: an
object's own release consumes its state as a step the strand owes (`OwnRelease`),
and no row names it [EXEC-2, EXEC-6].
-/

@[expose] public section


namespace Kernel

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

variable {T K C P : Type}

/-! ## The accesses of an execution -/

/-- The accesses a step makes, in order, each with the strand that makes it. A
host's production makes its accesses for the strand that waits [HOST-2]. -/
def stepAccesses (m m' : Machine P) : List (StrandId × Access) :=
  (stepEvents m m').filterMap fun e =>
    match e.kind with
    | .access a => some (e.strand, a)
    | _ => none

/-- The activation a step the strand owes retires. -/
def Pending.retires : Pending → Option ActId
  | .drop a => some a
  | _ => none

/-- The activation a strand's next step is made for: one that a self-tail
transfer replaced, or that returned from a start of a whole statement, while the
releases before its end are owed, and the running one otherwise. -/
def Strand.actor (st : Strand P) : Option ActId :=
  (st.pending.findSome? Pending.retires).or (st.frames.head?.map (·.act))

/-- Strand `s` makes access `a` for activation `x`, the access number `n` of the
step after turn `t`. -/
structure MadeAt (ms : Nat → Machine P) (t n : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop where
  listed : (stepAccesses (ms t) (ms (t + 1)))[n]? = some (s, a)
  actor : ∃ st, (ms t).strand? s = some st ∧ st.actor = some x

/-- Access `n'` of the step after turn `t'` comes before access `n` of the step
after turn `t`. -/
def Precedes (t' n' t n : Nat) : Prop := t' < t ∨ t' = t ∧ n' < n

/-- A write or a consumption made after the machine of turn `e`, and before
access `n` of the step after turn `t`, covers place `q`. -/
def Touched (ms : Nat → Machine P) (e t n : Nat) (q : Place) : Prop :=
  ∃ t' n' s x a, e ≤ t' ∧ Precedes t' n' t n ∧ MadeAt ms t' n' s x a ∧ a.writes = true ∧ a.place.covers q = true

/-- `S` is the store before access `n` of the step after turn `t`: that of the
turn before the first, and what the accesses of a running frame's row before it
leave otherwise (`rowStoreBefore`). -/
def StoreAt [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (t n : Nat) (S : Store) : Prop :=
  (n = 0 ∧ S = (ms t).store) ∨
    ∃ s st fr, RunningFrame c env (ms t) s st fr ∧ stepBy c env (ms t) s = some (ms (t + 1)) ∧
      n < (stepAccesses (ms t) (ms (t + 1))).length ∧ rowStoreBefore c (ms t) st fr n = some S

/-! ## The places an activation was passed -/

/-- A binding that holds an overlapped member's copy of a cell its run
accumulates (`copyPlace`) [WAIT-2]. -/
def CopyRoot (R : Root) : Prop := ∃ a i, R = .binding a (copyName i)

/-- An atomic statement of an activation begun from `A` has named the state of
object `o` by turn `t`: a frame's binding of one refers to the state in the
store of the turn, or in one its row leaves (`OpensState`). -/
def OpenedUnder [Code C P] (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (p : Nat) (A : ActId)
    (t : Nat) (o : ObjId) : Prop :=
  ∃ t' y h fn i S, t' ≤ t ∧ y ∈ (ms t').strands ∧ h ∈ y.frames ∧ BegunFrom c env ms p A h.act ∧
    r.site h.point = some (fn, i) ∧ (S = (ms t').store ∨ ∃ n, rowStoreBefore c (ms t') y h n = some S) ∧
    OpensState (r.states fn i).openedNames S h.act o

/-- A step for an activation begun from `A` has created object `o` by the step
after turn `t`. -/
def CreatedUnder [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (A : ActId) (t : Nat) (o : ObjId) :
    Prop :=
  ∃ t' s st x, t' ≤ t ∧ stepBy c env (ms t') s = some (ms (t' + 1)) ∧
    (∃ e ∈ stepEvents (ms t') (ms (t' + 1)), e.kind = .create o) ∧
    (ms t').strand? s = some st ∧ st.actor = some x ∧ BegunFrom c env ms p A x

/-- Place `q` is one activation `A` and those begun from it reach, up to turn
`t`, only through what `A` was passed: a binding of an activation not begun from
`A`, or the state of an object that none of them opened or created. It is
`PassedIn` of `A` and all it began. A member's copy of a cell is no place a
program names. -/
def PassedTo [Code C P] (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (p : Nat) (A : ActId)
    (t : Nat) (q : Place) : Prop :=
  ¬ CopyRoot q.root ∧
    ((∃ d x, q.root = .binding d x ∧ ¬ BegunFrom c env ms p A d) ∨
      ∃ o, q.root = .state o ∧ ¬ OpenedUnder c env r ms p A t o ∧ ¬ CreatedUnder c env ms p A t o)

/-- Strand `s` joins at machine `m`, and combines its members' copies into place
`q`, a part of a cell they accumulated as the strand reaches it [WAIT-2, PAR-4]. -/
def JoinReduces (m : Machine P) (s : StrandId) (q : Place) : Prop :=
  ∃ st ids cells next, m.strand? s = some st ∧ st.pending = [] ∧ st.mode = .joining ids cells next ∧
    ∃ x ∈ joinedParts m.store (ids.map fun i => (i, 0)) 0 cells, q = st.reached x.cell

/-- The whole of what an object of machine `m` with no handle left holds. -/
def EndedWhole (m : Machine P) (q : Place) : Prop :=
  ∃ (k : ObjKind) (o : ObjId), q = ⟨k.root o, []⟩ ∧ ∃ ob, m.obj? o = some ob ∧ ob.handles = 0

/-- Strand `s` consumes, as a step it owes, the whole of what an object with no
handle left holds: the object's own release, or its state's move to the close
that ended it. -/
def OwnRelease (m : Machine P) (s : StrandId) (a : Access) : Prop :=
  a.kind = .consume ∧ EndedWhole m a.place ∧ ∃ st, m.strand? s = some st ∧ st.pending ≠ []

/-! ## What a path covers while a call runs -/

/-- Each cut of path `a`, the whole path and the bare root included, covers
place `d` in a store: at a place it selects, a last `next` read as `free` and a
last `last` as `filled` (`Loc.duringCall`), at the number of a map's entries it
selects, or, for a read, at a word that says which places those are
(`OverlapAt.reached`, `Sel.accessed`). -/
def OverlapAt.CoversDuring [DecidableEq T] (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (write : Bool) (a : CodePath) (d : Place) : Prop :=
  ∀ n ≤ a.steps.length, ∃ l ∈ o.reached write (a.upTo n), ∃ x, l.duringCall.select o.tc val st act targets = some x ∧
    ∃ y ∈ x.accessed write, y.covers d = true

/-- The store `S` with the referent of `a`'s root as the store `m` has it, where
the root is a reference parameter. A frame's parameters refer to what they did
as its activation began, also once a self-tail transfer has ended it. -/
def rootStore (m S : Store) (act : ActId) (a : CodePath) : Store := formationStore m S act a.root

/-- An entry of the row of `A`'s function covers place `d` in store `S`, a write
by a `writes` entry. The positions have the values a running frame of `A` gives
them, which are those the caller gave (`CoverPositionsKeptAt`). -/
def RowCovers [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (t : Nat) (A : ActId) (S : Store) (write : Bool) (d : Place) : Prop :=
  ∃ q s st fr fn i f b, q ≤ t ∧ RunningFrame c env (ms q) s st fr ∧ fr.act = A ∧ AtNode prog r fr.point fn i f b ∧
    ∃ e ∈ f.boundary.row, (write = true → e.cat = .writes) ∧
      (r.states fn i).CoversDuring (r.val (ms q) fr) S A (r.targets (ms q) fr) write
        ⟨.refParam e.root, e.steps⟩ d

/-- Activation `A`, which the step from turn `j` begins, first runs a row at turn
`e`. A call or a start leaves it running, so `e` is the turn after `j`
(`CallProof.first_run`). A member of a run in order waits for the members before
it, and the activation a self-tail transfer begins for the releases that the one
it replaces owes [WAIT-2, EXEC-2]. -/
structure FirstRuns [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (j : Nat) (A : ActId) (e : Nat) : Prop where
  after : j < e
  runs : ∃ s st fr, RunningFrame c env (ms e) s st fr ∧ fr.act = A
  first : ∀ i s st fr, j < i → i < e → RunningFrame c env (ms i) s st fr → fr.act ≠ A

/-- A reference parameter of activation `A` refers, in store `S`, to storage of
root `R`. -/
def RefersTo (S : Store) (A : ActId) (R : Root) : Prop :=
  ∃ x u, rootSel S A (.refParam x) = some u ∧ ∀ ok : Root → Prop, u.RootsIn ok → ok R

/-- Place `d` is a destination of `A`'s own results, which the frame that began
`A` in the step to machine `m` named. -/
def ResultOf (m : Machine P) (A : ActId) (d : Place) : Prop :=
  ∃ y ∈ m.strands, ∃ h ∈ y.frames, h.act = A ∧ ∃ q ∈ h.dests, d = y.reached q

/-- Place `d` is at or in a destination of `A`'s own results. -/
def InResult (m : Machine P) (A : ActId) (d : Place) : Prop := ∃ z, ResultOf m A z ∧ z.covers d = true

/-- Activation `A` runs a definition the build supplies, which has no body. -/
def SuppliedRun (r : Realization T P) (ms : Nat → Machine P) (p : Nat) (A : ActId) : Prop :=
  ∃ t ≤ p, ∃ y ∈ (ms t).strands, ∃ h ∈ y.frames, h.act = A ∧ ∃ fn, r.supplied h.point = some fn

/-! ## The premises, of one execution -/

/-- A path that node `i` contributes [EFF-2] covers place `d` in store `S` for
frame `fr` of machine `m`, a write by a written path: each cut of it does, up to
an unknown descendant of a loop-header summary (`anchorSteps`). -/
def NodeReaches [DecidableEq T] [ContractReads K] (prog : Prog T K) (r : Realization T P) (m : Machine P) (fr : Frame P)
    (S : Store) (fn : String) (i : Nat) (b : BodyView T) (write : Bool) (d : Place) : Prop :=
  i < b.nodes.length ∧ ∃ x ∈ nodeContributes prog b i, (∃ y, x.path.root = .refParam y) ∧
    (write = true → x.write = true) ∧ ∀ n ≤ (anchorSteps x.path.steps).length, ∃ z ∈ r.reachedAt m S fr fn i write (x.path.upTo n), z.covers d = true

/-- Separate installed member inputs from function rows. Both ordinary
iterations and call wrappers can have these inputs. Members run in order
get them from the same step as overlapped ones. Their source roles
are distinguished at the indexed entry in InstalledRoute. -/
def FunctionAt [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (A : ActId) : Prop :=
  ¬ ∃ j s st g members cells next, j < p ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) A ∧
    AtSite c (ms j) st g members cells next ∧
    ∃ i : Nat, ∃ entry name d, members[i]? = some entry ∧
      A = (g.origin ++ [((ms j).counts g.origin).started + i], 0) ∧
      (bindArgs {} A entry.2).root? (.binding A ("%arg." ++ name)) = some (.ref (Place.binding d name)) ∧
      (ms (j + 1)).store.root? (.binding A ("%arg." ++ name)) = some (.ref (Place.binding d name)) ∧
      ∀ key, (ms (j + 1)).store.root? (.binding A (entryName key)) = none

/-- Each access that the row of a running function frame at a node makes at a place its
activation was passed (`PassedIn`) lies under a path that the node contributes,
read in the store the access is made in (`NodeReaches`).
`ViewsProof.contributed_covers` gives the cuts for a selected access under
the supplied reading. Here `PointReading.own` uses the frame's activation.
At an in-order member, chapter 7 and the source `RowKindCoveredAt` use the
launching activation. #2482 owes the node cover across those readings for
in-order groups, and #2118 owes it for overlapping groups. -/
def RowReachedByNodeAt [DecidableEq T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (m : Machine P) (usesRow : ActId → Prop) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T)
    (store : Store) (evs : List RowEvent) (ctl : Control P) (n : Nat) (a : Access) (now : Store),
    RunningFrame c env m s st fr → AtNode prog r fr.point fn i f b →
    execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    (RowEvent.accesses evs)[n]? = some a → rowStoreBefore c m st fr n = some now →
    PassedIn (r.states fn i).openedNames now fr.act a.place → ¬ CopyRoot a.place.root →
    usesRow fr.act → NodeReaches prog r m fr now fn i b a.writes a.place

/-- Where a begun atomic statement takes effect in the step after turn `t`, each
read of its guard's test at a place its activation was passed lies under a path
of the statement's node, read in the store of that turn under the values the
frame had as it ran the node [EFF-2, SHARE-2]. The frame has not moved since.
`guardReadsDeclared` requires `MemberFree`, which excludes even in-order
launches, and gives a declared effect path. Here the proof must also find
the earlier running frame and the cuts of its node's contributed path.
#2482 owes this for executions with in-order groups and #2118 for executions
with overlapping groups. -/
def GuardReadsReachedAt [DecidableEq T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (t : Nat) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (rest : List (Frame P)) (o : ObjId) (h : Atomic)
    (seen : List (Held × Nat)) (next : P) (reads : List Access) (a : Access),
    (ms t).strand? s = some st → stepBy c env (ms t) s = some (ms (t + 1)) → st.pending = [] →
    st.mode = .atomic o h seen next → h.words[seen.length]? = none → st.frames = fr :: rest →
    evalTest (h.held o) (h.test (seen.map (·.1))) (ms t).store [] = .ok (true, reads) → a ∈ reads →
    (∀ fn i, r.site fr.point = some (fn, i) → PassedIn (r.states fn i).openedNames (ms t).store fr.act a.place) →
    ¬ CopyRoot a.place.root →
    ∃ q st₀ fn i f b, q ≤ t ∧ RunningFrame c env (ms q) s st₀ fr ∧ AtNode prog r fr.point fn i f b ∧
      NodeReaches prog r (ms q) fr (ms t).store fn i b false a.place

/-- Activation `B` runs statements of the frames of `A` themselves: it is `A`, or
a member that such an activation launched at a node that is no call. A call or a
self-tail transfer between the two gives `B` parameters of its own, so neither
is a step here. The name of a reference parameter in a statement that `B` runs
is the one `A` was passed. -/
inductive RunsWithin [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P)
    (p : Nat) (A : ActId) : ActId → Prop
  | self : RunsWithin c env prog r ms p A A
  | member {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {gn : String} {k : Nat} {gf : Fn T K}
      {gb : BodyView T} {B : ActId} : RunsWithin c env prog r ms p A g.act → BeginsAt c env (ms j) s st g (ms (j + 1)) B →
      j < p → AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = none → RunsWithin c env prog r ms p A B

/-- Owed by #2118 [EFF-2, PAR-4]: what the join in the step after turn `t` reads
and writes of the cells its members accumulated (`JoinReduces`), at a place that
function `home` was passed, lies under a `writes` entry of the row of `home`,
read in the store of that turn, where the joining activation runs a statement of
`home` itself (`RunsWithin`). A member that joins members of its own has no
parameters and no row, so the row is that of the function whose statement it
runs. A statement of a member contributes a write of the cell, and the member
runs a node of the same function. The premise names the row and no node: the
path of such a statement may go through a name of the member's own, as a loop's
binder, and a cell is combined also where no member came to write it. -/
def JoinCoveredByRowAt [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p t : Nat) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (act home : ActId) (d : Place), (ms t).strand? s = some st → st.actor = some act →
    JoinReduces (ms t) s d → RunsWithin c env prog r ms p home act → FunctionAt c env ms p home →
    ¬ SuppliedRun r ms p home → PassedTo c env r ms p home t d → RowCovers c env prog r ms t home (ms t).store true d

/-- Each access made for a supplied definition's activation at a place it was
passed is at a destination of its results or lies under a path that its
declared row puts in the node of the call, read in the store the call left
(`rootStore`), one that starts at a parameter of the caller where the caller was
passed the place too [PRE-1]. `SuppliedMeets`, as #2094 corrects it, says it of
the declared row where the activation was entered with its declaration's
conditions met (`EntryMeets`); #1848 owes it of the definitions of the prelude
the build links. -/
def SuppliedKeepsRow [DecidableEq T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ (j : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (act : ActId) (gn : String) (k : Nat) (gf : Fn T K)
    (gb : BodyView T) (t n : Nat) (s' : StrandId) (a : Access),
    BeginsAt c env (ms j) s st g (ms (j + 1)) act → j < p → AtNode prog r g.point gn k gf gb →
    SuppliedRun r ms p act → t < p → MadeAt ms t n s' act a → PassedTo c env r ms p act t a.place →
    ¬ OwnRelease (ms t) s' a →
    InResult (ms (j + 1)) act a.place ∨
      ∃ x ∈ nodeContributes prog gb k, (a.writes = true → x.write = true) ∧
        (PassedTo c env r ms p g.act t a.place → ∃ y, x.path.root = .refParam y) ∧
        (r.states gn k).CoversDuring (r.val (ms j) g) (rootStore (ms j).store (ms (j + 1)).store g.act x.path) g.act
          (r.targets (ms j) g) a.writes x.path a.place

/-- The places a control names that a later step, or this one, writes or
consumes, those of a call's results and a host's writes apart
(`Control.callWrites`): a new handle's or an input's destination, a closed
handle and the place its object's state goes to, and the places a scope exit or
a self-tail transfer releases. -/
def Control.ownPlaces : Control P → List Place
  | .create _ _ _ dest _ | .share _ dest _ | .input dest _ => [dest]
  | .close handle dest _ => [handle, dest]
  | .scopeExit _ rel _ | .tail _ _ rel => rel.map (·.1)
  | _ => []

/-- Owed by the reading of a program (#762) and part L4 [STOR-3, EXEC-2], and by
#1848 of the definitions the build supplies: each place a running frame's control
names besides a call's (`Control.ownPlaces`) is of a binding or of an object's
state, and at a node none is one the activation was passed. An activation
releases what it owns, and a creation, a further handle, a close and an input
give their value to a binding of its own. `controlMatches` gives the second of
the code of a realized program. No statement says it of a release. -/
def ControlsNameOwnAt [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (store : Store) (evs : List RowEvent) (ctl : Control P),
    RunningFrame c env m s st fr → execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    ∀ q ∈ ctl.ownPlaces, ((∃ d x, (st.reached q).root = .binding d x) ∨ ∃ o, (st.reached q).root = .state o) ∧
      ∀ (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T), AtNode prog r fr.point fn i f b →
        CopyRoot (st.reached q).root ∨ ¬ PassedIn (r.states fn i).openedNames m.store fr.act (st.reached q)

/-- A path a frame's function names at node `i`: of its declared row, or one the
node contributes under a reference parameter, whole or where a cut of it ends. -/
def NamedPath [ContractReads K] (prog : Prog T K) (f : Fn T K) (b : BodyView T) (i : Nat) (a : CodePath) : Prop :=
  (∃ e ∈ f.boundary.row, a = ⟨.refParam e.root, e.steps⟩) ∨
    ∃ x ∈ nodeContributes prog b i, (∃ y, x.path.root = .refParam y) ∧ ∃ n, a = x.path.upTo n

/-- Owed by the reading of a program (#762) [WIN-2, EFF-1, REF-1]: a named path
takes a window's part by its last step alone, and has no referent step. -/
def PartsEndPaths [ContractReads K] (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ (fn : String) (f : Fn T K) (b : BodyView T) (i : Nat) (a : CodePath) (l : Loc T), prog.fn? fn = some f →
    f.body = some b → NamedPath prog f b i a → (r.states fn i).resolve a = some l →
    .deref ∉ l.allSteps ∧ ∀ s ∈ l.allSteps.dropLast, ∀ t w, s ≠ .part t w

/-- The storage at `q` selects alike in an earlier store `E` and a later one `S`
for a step, but for the slots its `len` has passed over: its `head` and `cap`
are the same, and each slot between the two lengths has been touched; a value
with parts was one; and a run's segments have the same bounds. -/
structure StorageAlike (tc : TypeCells T) (E S : Store) (touched : Place → Prop) (q : Place) (step : StepR T) :
    Prop where
  words : ∀ t, step.baseTy? = some t → ∀ len head cap, descriptor S q = some (len, head, cap) →
    ∃ len', descriptor E q = some (len', head, cap) ∧ ∀ o, min len len' ≤ o → o < max len len' →
      touched (q.below (Layout.slotPath ((tc.subscript t).slot head cap o)))
  parts : ∀ k t ps, S.get? q = some (.owned (.agg k t ps)) → ∃ k' t' ps', E.get? q = some (.owned (.agg k' t' ps'))
  segments : ∀ t i v, step = .segment t i → S.get? q = some (.owned v) →
    ∃ v', E.get? q = some (.owned v') ∧ ∀ n, tc.segmentExtent t v' n = tc.segmentExtent t v n

/-- Owed by the operations' rows (#2094) [WIN-1, OP-10, TYPE-2]: at a storage
that a named path of a frame steps through (`NamedPath`), or the known prefix of
a loop-header summary it resolves to does, read before any access,
an earlier store in which the frame's activation had a frame selects alike
(`StorageAlike`), or a write since then covers the storage. So an operation that
moves `len` over a slot has written or consumed the slot, and none writes
`head`, `cap` or a boundary but with the whole storage. A program can state no
such write, since a path through a measure is read only. -/
def CrossingSlotsTouched [DecidableEq T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ (e q t n : Nat) (S : Store) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (a : CodePath) (l l' : Loc T) (step : StepR T) (ts : List (StepR T)) (w : Place),
    e ≤ t → q ≤ p → t < p → (ms e).hasFrame fr.act → StoreAt c env ms t n S → RunningFrame c env (ms q) s st fr →
    AtNode prog r fr.point fn i f b → NamedPath prog f b i a → (r.states fn i).resolve a = some l →
    ((l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known) →
    l'.select (r.states fn i).tc (r.val (ms q) fr) (rootStore (ms q).store S fr.act a) fr.act (r.targets (ms q) fr) =
      some (.one w) →
    Touched ms e t n w ∨
      StorageAlike (r.states fn i).tc (ms e).store (rootStore (ms q).store S fr.act a) (Touched ms e t n) w step

/-- Owed by part L4's frame invariant (#814), as `CoverTargetsStoredAt` is: where
a call begins an activation in the step after machine `m₀`, a loop-header
summary passed for a parameter that the callee's row writes has its current
target in storage under its known prefix as the call leaves the store
(`Loc.targetStored`). -/
def WrittenArgumentsStoredAt [DecidableEq T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (m₀ m₁ : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (g : Frame P) (act : ActId) (gn : String) (k : Nat) (gf : Fn T K) (gb : BodyView T)
    (site : CallSite) (callee : Boundary T K) (e : Entry) (paths : List CodePath) (a : CodePath) (l : Loc T),
    BeginsAt c env m₀ s st g m₁ act → AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site →
    boundaryOf prog site.callee = some callee → e ∈ callee.row → e.cat = .writes →
    callee.argument site.args e.root = some (.ref paths) → a ∈ paths → (r.states gn k).resolve a = some l →
    l.targetHeld (r.states gn k).tc (r.val m₀ g) (m₀.store.recall m₁.store g.act) g.act (r.targets m₀ g) = true →
    l.targetStored (r.states gn k).tc (r.val m₀ g) (m₀.store.recall m₁.store g.act) g.act (r.targets m₀ g) = true

/-- After activation `A`, begun in the step from turn `j`, first runs a row, each
write that covers a place, before an access for `A` or for one begun from it at
that place, is made for one begun from it, and is no object's own release
(`OwnRelease`), where the place is one `A` was passed and in storage a
parameter of `A` refers to. `CallProof.untouched` proves it of an execution that
took no permission, one that started contexts included.
Where one was taken the judgment of the run keeps the members' writes apart, and
the field `outside` of `CallProof.MemberInputs.result` gives it for a source's
code, on the premises collected in `CallProof.MemberLocals` among others. -/
def RowUntouchedFromOutside [Code C P] (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (p j : Nat)
    (A : ActId) : Prop :=
  ∀ e t n s x a t' n' s' x' a', FirstRuns c env ms j A e → t < p → MadeAt ms t n s x a → BegunFrom c env ms p A x →
    PassedTo c env r ms p A t a.place → RefersTo (ms e).store A a.place.root → ¬ OwnRelease (ms t) s a → e ≤ t' →
    Precedes t' n' t n →
    MadeAt ms t' n' s' x' a' → a'.writes = true → a'.place.covers a.place = true →
    BegunFrom c env ms p A x' ∧ ¬ OwnRelease (ms t') s' a'

/-! ## Member transfers at a launch boundary [REF-2] -/

namespace CallProof
section
variable [Code C P]

def handBackRead (reach : StrandReach) (x : ActId) (key : String) : Access :=
  { kind := .read, place := (Place.binding x key).redirectBy reach.redirect }

def handBackWrite (reach : StrandReach) (d : ActId) (key : String) : Access :=
  { kind := .write, place := (Place.binding d key).redirectBy reach.redirect }

/-- One occurrence in the successful row. A skipped write contributes
only the read. The suffix starts after this name's complete records. -/
def HandBackVisit (reach : StrandReach) (x d : ActId) (key : String)
    (evs : List RowEvent) (n : Nat) (a : Access) (now : Store) : Prop :=
  let rd := handBackRead reach x key
  let wr := handBackWrite reach d key
  ∃ (pre tail : List RowEvent) (v : Held),
    rd.defined now reach.holding = true ∧ now.get? rd.place = some v ∧
    ((HandBack.departing x v = true ∧ evs = pre ++ [.access rd none] ++ tail ∧
      n = (RowEvent.accesses pre).length ∧ a = rd) ∨
     (HandBack.departing x v = false ∧ wr.defined now reach.writeHolding = true ∧
      (∃ after, now.put wr.place (some v) = some after) ∧
      evs = pre ++ [.access rd none] ++ RowEvent.ofWrite wr wr.place v ++ tail ∧
      ((n = (RowEvent.accesses pre).length ∧ a = rd) ∨
       (n = (RowEvent.accesses pre).length + 1 ∧ a = wr))))

/-- Every edge between the receiving activation and the departing
member must come from a site, including sites run in order. -/
inductive HandBackPath (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat)
    (d : ActId) : ActId → Prop
  | self : HandBackPath c env ms t d d
  | launch {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {child : ActId}
      {members : List (P × List (String × Held))} {cells : List Cell} {next : P} :
      HandBackPath c env ms t d g.act →
      BeginsAt c env (ms j) s st g (ms (j + 1)) child →
      AtSite c (ms j) st g members cells next → j < t →
      HandBackPath c env ms t d child

/-- The inputs already available in the row case of base_cause. -/
structure HandBackAt (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (t n : Nat) (s : StrandId) (st : Strand P) (fr : Frame P) (name : String)
    (owner : String → ActId) (names : List String) (store : Store) (evs : List RowEvent)
    (a : Access) (now : Store) : Prop where
  running : RunningFrame c env (ms t) s st fr
  marked : r.memberEnd fr.point = some name
  shape : Code.rowAt c fr.point fr.act = Row.handBackEach fr.act owner names
  trace : execRow st.reach (Row.handBackEach (P := P) fr.act owner names) (ms t).store [] =
    .ok store evs (.ret [])
  index : (RowEvent.accesses evs)[n]? = some a
  before : rowStoreBefore c (ms t) st fr n = some now

/-- Local producer obligation. Identify the actual name and establish
its owner from the member bindings on this history. No PassedTo test
discards private reads or redirected occurrences here. -/
def HandBackSources (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (t : Nat) : Prop :=
  ∀ s st fr name owner names store evs n a now,
    HandBackAt c r env ms t n s st fr name owner names store evs a now →
    ∃ key ∈ names, HandBackVisit st.reach fr.act (owner key) key evs n a now ∧
      HandBackPath c env ms t (owner key) fr.act

/-- Alternative to a contributing node at the original occurrence.
Use the same witness for every enclosing layer. -/
def PassedHandBack (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (t n : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
  ∃ st fr name owner names store evs now,
    HandBackAt c r env ms t n s st fr name owner names store evs a now ∧ fr.act = x ∧
    ∃ key ∈ names, HandBackVisit st.reach x (owner key) key evs n a now ∧
      HandBackPath c env ms t (owner key) x ∧
      a = handBackWrite st.reach (owner key) key ∧ a.place = Place.binding (owner key) key

/-- The checked activation began at this very launch. Its transfer
cannot stand for a function effect across an ordinary call. -/
def ReturnLayer (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (j : Nat) (st : Strand P) (g : Frame P) (t n : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
  PassedHandBack c r env ms t n s x a ∧ ∃ members cells next, AtSite c (ms j) st g members cells next

/-- Place `q` is one that activation `A` borrowed by its binding `key`, up to
turn `p`: it lies under a place that the reference `key` held as `A` began, in
the step to turn `j + 1`, names, or under one that a reference held later at a
binding so borrowed names. -/
inductive LentBy (ms : Nat → Machine P) (j p : Nat) (A : ActId) (key : String) : Place → Prop
  | given {h : Held} {z q : Place} (found : (ms (j + 1)).store.root? (.binding A key) = some h)
      (mem : z ∈ h.places) (over : z.covers q = true) : LentBy ms j p A key q
  | through {t : Nat} {z w q : Place} {b : ActId} {name : String} {h : Held} (via : LentBy ms j p A key z)
      (root : z.root = .binding b name) (after : j < t) (before : t < p)
      (found : (ms t).store.root? (.binding b name) = some h) (mem : w ∈ h.places) (over : w.covers q = true) :
      LentBy ms j p A key q

/-- The starter's operand behind an access of a member: the source name
`name`, whose binding stands at home `d`, resolves at the launch, and what it
selects in the launch store covers the access. Check the access mode and the
selected place, including the read of a position word. -/
def NamedOperand [DecidableEq T] (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (j : Nat) (g : Frame P) (name : String) (d : ActId) (a : Access) : Prop :=
  HandBackPath c env ms j d g.act ∧
  ∃ names : Root → Root, names (.binding g.act name) = .binding d name ∧
  ∃ fn k raw, r.site g.point = some (fn, k) ∧
    ∃ steps : List (StepR T), ∃ l : Loc T,
    let tc := (r.states fn k).tc
    let val := r.val (ms j) g
    let targets := r.targets (ms j) g
    let whole : Loc T := .path ⟨.binding name, steps⟩
    (r.states fn k).resolve ⟨.binding name, raw⟩ = some whole ∧
    (l = whole ∨ a.writes = false ∧ l ∈ whole.positionReads tc) ∧
    ∃ sel, l.duringCall.select tc val ((ms j).store.renamed names) g.act targets = some sel ∧
      ∃ z ∈ (MemberSelections.renamed names sel).accessed a.writes, z.covers a.place = true

/-- This member has no saved function parameters. Check the actual launch
index and the input installed there. The access is at the starter's operand
that the input names, or at a place that one of the member's bindings borrowed
as it began. The second says nothing of what the launch lists. A member
run in order may wait for its siblings, so its first turn can come after
the launch. The saved parameters are also absent at that turn. -/
def InstalledLayer [DecidableEq T] (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (j : Nat) (st : Strand P) (g : Frame P) (A : ActId)
    (t n : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
  ¬ PassedHandBack c r env ms t n s x a ∧
  (∃ e ≤ t, FirstRuns c env ms j A e ∧ ∀ key, (ms e).store.root? (.binding A (entryName key)) = none) ∧
  (∀ key, (ms (j + 1)).store.root? (.binding A (entryName key)) = none) ∧
  ∃ members cells next, AtSite c (ms j) st g members cells next ∧
    ∃ i : Nat, ∃ entry name d, members[i]? = some entry ∧
      A = (g.origin ++ [((ms j).counts g.origin).started + i], 0) ∧
      (bindArgs {} A entry.2).root? (.binding A ("%arg." ++ name)) = some (.ref (Place.binding d name)) ∧
      (ms (j + 1)).store.root? (.binding A ("%arg." ++ name)) = some (.ref (Place.binding d name)) ∧
      (NamedOperand c r env ms j g name d a ∨ ∃ key, LentBy ms j (t + 1) A key a.place)

end
end CallProof

/-! ## The statements -/

/-- Each access made for activation `A`, which begins in the step from turn `j`
and is of a function with a body, or made for one begun from it, at a place `A`
was passed, a guard's reads, a host's production and what a join combines
included, except an object's own release, uses an installed member operand or a place the member
borrowed as it began, is a recorded handback at a member launch, is in a destination of `A`'s own results,
or lies under an entry of its function's row read in the
store in which it first runs (`FirstRuns`, `RowCovers`), the one its beginning
leaves where a call began it [EFF-2, EFF-5]. -/
def RowCoveredFromStart [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ (j : Nat) (s₀ : StrandId) (st₀ : Strand P) (g : Frame P) (A : ActId) (t n : Nat) (s : StrandId) (x : ActId)
    (a : Access), BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A → j < p → ¬ SuppliedRun r ms p A →
    t < p → MadeAt ms t n s x a → BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
    ¬ OwnRelease (ms t) s a →
    CallProof.InstalledLayer c r env ms j st₀ g A t n s x a ∨
    CallProof.ReturnLayer c r env ms j st₀ g t n s x a ∨
    InResult (ms (j + 1)) A a.place ∨
      ∃ e ≤ t, FirstRuns c env ms j A e ∧ RowCovers c env prog r ms t A (ms e).store a.writes a.place

/-- Where an access made for `A` or one begun from it is, when it is not at a
place `A` was passed: in storage of an activation begun from `A`, in a member's
copy of a cell, in what an object holds that one of them opened or created, in a
constant or a frozen value, which it reads, or in a one-word cell's word. An
object's own release may be of any object. -/
inductive OtherPlace [Code C P] (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (p : Nat) (A : ActId)
    (t : Nat) (s : StrandId) (a : Access) : Prop
  | own (d : ActId) (x : String) : a.place.root = .binding d x → BegunFrom c env ms p A d → OtherPlace c env r ms p A t s a
  | copy : CopyRoot a.place.root → OtherPlace c env r ms p A t s a
  | opened (o : ObjId) : a.place.root = .state o → OpenedUnder c env r ms p A t o → OtherPlace c env r ms p A t s a
  | created (k : ObjKind) (o : ObjId) : a.place.root = k.root o → CreatedUnder c env ms p A t o →
      OtherPlace c env r ms p A t s a
  | constant (k : String) : a.place.root = .constant k → a.writes = false → OtherPlace c env r ms p A t s a
  | frozen (o : ObjId) : a.place.root = .frozen o → a.writes = false → OtherPlace c env r ms p A t s a
  | word (o : ObjId) : a.place.root = .word o → OtherPlace c env r ms p A t s a
  | released : OwnRelease (ms t) s a → OtherPlace c env r ms p A t s a

/-- Each access made for `A` or one begun from it that is not at a place `A` was
passed is where `OtherPlace` says [EXEC-2, CONST-2, SHARE-1]. -/
def OtherAccesses [Code C P] (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ (A : ActId) (t n : Nat) (s : StrandId) (x : ActId) (a : Access), t < p → MadeAt ms t n s x a →
    BegunFrom c env ms p A x → ¬ PassedTo c env r ms p A t a.place → OtherPlace c env r ms p A t s a

/-- Activation `A` executes, for the access strand `s'` makes for `x` in the step
after turn `t`, the statement it ran at turn `q`: at that turn, or at an earlier
one at which it began an activation that `x` was begun from, or at one that left
the access to a later step of `A` itself that runs no row, a guard's test, a
host's outcome or the end of a context it started. -/
def Executing [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (A : ActId) (q : Nat) (s : StrandId)
    (st : Strand P) (fr : Frame P) (t : Nat) (s' : StrandId) (x : ActId) : Prop :=
  q = t ∨ q < t ∧ ((∃ B, BeginsAt c env (ms q) s st fr (ms (q + 1)) B ∧ BegunFrom c env ms p B x) ∨
    x = A ∧ ∀ st' fr', ¬ RunningFrame c env (ms t) s' st' fr')

/-- Activation `B` runs nodes of the statements of `A`: it is `A`, or one of the
same function that such an activation began, a member of an overlapped run it
launched, or the one that a self-tail transfer put in its place [WAIT-2,
EXEC-2]. -/
inductive RunsFor [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P) (p : Nat)
    (A : ActId) : ActId → Prop
  | self : RunsFor c env prog r ms p A A
  | member {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {gn : String} {k : Nat} {gf : Fn T K}
      {gb : BodyView T} {B : ActId} : RunsFor c env prog r ms p A g.act → BeginsAt c env (ms j) s st g (ms (j + 1)) B →
      j < p → AtNode prog r g.point gn k gf gb →
      ((gb.node k).callSite? = none ∨ ∃ site facts, gb.node k = .tail site facts) → RunsFor c env prog r ms p A B

/-- Apart from member handbacks and result destinations, for each access
covered by `RowCoveredFromStart`, the node of the statement that `A`, or one that
runs its function for it (`RunsFor`), executes contributes a path that covers it,
read in the machine before the step that ran the node, up to an unknown
descendant of a loop-header summary [EFF-2]. The path that covers a guard's read is read in the machine
before the step at which its statement takes effect, since other statements may
have changed the state until then. What a join combines is left out where the
joining activation is itself one that runs `A`'s function: it executes no node
that names the cell. In a function called from there the call's node covers it.
The path's parameter is read at `home`, the activation that was passed it and
whose statement the frame runs (`RunsWithin`). The positions and the targets
of references have the running frame's values, a loop's binder among them.
A member can use its installed argument or a place it borrowed as it began. A handback at a member launch carries its own source and access index. -/
def NodesCoverAccesses [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ (j : Nat) (s₀ : StrandId) (st₀ : Strand P) (g : Frame P) (A : ActId) (t n : Nat) (s : StrandId) (x : ActId)
    (a : Access), BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A → j < p → ¬ SuppliedRun r ms p A →
    t < p → MadeAt ms t n s x a → BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
    ¬ OwnRelease (ms t) s a → ¬ (JoinReduces (ms t) s a.place ∧ RunsFor c env prog r ms p A x) →
    CallProof.InstalledLayer c r env ms j st₀ g A t n s x a ∨
    CallProof.ReturnLayer c r env ms j st₀ g t n s x a ∨
    InResult (ms (j + 1)) A a.place ∨
      ∃ q s₁ st fr home fn i f b, RunningFrame c env (ms q) s₁ st fr ∧ RunsFor c env prog r ms p A home ∧
        RunsWithin c env prog r ms p home fr.act ∧ AtNode prog r fr.point fn i f b ∧ Executing c env ms p fr.act q s₁ st fr t s x ∧
        ∃ y ∈ nodeContributes prog b i, (∃ z, y.path.root = .refParam z) ∧ (a.writes = true → y.write = true) ∧
          ∃ e, (e = q ∨ e = t ∧ x = fr.act ∧ ∃ st' o h seen next, (ms t).strand? s = some st' ∧
              st'.mode = .atomic o h seen next) ∧
          (r.states fn i).CoversDuring (r.val (ms q) fr) (ms e).store home (r.targets (ms q) fr) a.writes
            (y.path.upTo (anchorSteps y.path.steps).length) a.place

end Kernel
