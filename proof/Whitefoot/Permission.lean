module

public import Whitefoot.Interpreter
public import Whitefoot.Certificate

/-!
# Overlap permission (PAR-1 to PAR-4)

The judgments of the section "Overlap permission" of chapter 12, each a
function that decides: whether members of one strand may be executed
overlapped [PAR-1], whether the iterations of a counted loop may [PAR-2],
which cells members accumulate [PAR-4], and whether a separation
certificate holds [PAR-3].

They read a view of the program, `Member`, whose accesses other parts of the
model give once they exist: a construct-table row's parallel-footprint
column (part L2) and a callee's declared effect row with the actual paths
substituted (part L6). The one derivation (part L9), the overlap relation it
decides (part L4) and the type cells (part L3) are the parameter `Judges`;
`research/investigations/spec-redesign/LEAN-L12.md` names what each must
satisfy, and `Concurrency.lean` states it as the premises of the part's
statements.
-/

@[expose] public section


namespace Kernel

-- spec PAR-1 52897c4cbf4f697c
/-- What the one derivation gives for an obligation [DER-1]: proved, or one of
DIAG-1's dispositions, unproved, refuted or over one of its ceilings [DER-2]. Only `proved` grants: an
obligation of [PAR-1] over a ceiling leaves its permission not granted and no
verdict changed, while a certificate's obligation over a ceiling rejects
[PAR-3]. -/
inductive Derived where
  | proved
  | unproved
  | refuted
  | overCeiling
  deriving DecidableEq, Repr

/-- An outcome's name in a rejection's payload. -/
def Derived.name : Derived → String
  | .proved => "proved"
  | .unproved => "unproved"
  | .refuted => "refuted"
  | .overCeiling => "over a ceiling"

-- spec PAR-4 e3c169a9593c52cc
-- spec PAR-4 9fb1d4e60b6897bc
-- spec PAR-4 fa3119702ff83fab
/-- How one access of a member's footprint touches its place.

`opWrite cell row fromOld clean` writes cell number `cell` with the result of
the operation-table row `row`, applied in either operand order to a value
read from the cell (`fromOld`: read with no write of that cell between that
read and this write) and to a value whose definition reads no cell the
members accumulate (`clean`). `markWrite cell value clean` writes the one
value `value`, whose definition reads no storage when `clean`; `value` is that
value's spelling as value equality [EXEC-1] decides it, with no proof.
`cellRead cell onlyOld` is a read the member itself makes of the cell, `onlyOld`
when its value is the old value that one of the member's accumulating writes of
the cell takes and reaches only such writes. A reading tells no read a call makes
through a reference argument as such a read, so the model permits no member
whose call declares a read of a cell, fewer than [PAR-4] does.
`callWrite cell callee param` writes the cell through the argument of a call
of `callee` for its reference parameter `param`. Every other access is a `read`, a `write` or a
`consume`. -/
inductive Use where
  | read
  | write
  | consume
  | opWrite (cell : Nat) (row : String) (fromOld clean : Bool)
  | markWrite (cell : Nat) (value : String) (clean : Bool)
  | cellRead (cell : Nat) (onlyOld : Bool)
  | callWrite (cell : Nat) (callee param : String)
  deriving DecidableEq, Repr

/-- Whether an access writes: a consumption is a write [EXEC-3], and every
write of a cell is one. -/
def Use.writes : Use → Bool
  | .read => false
  | .cellRead _ _ => false
  | _ => true

/-- The cell an access touches as an accumulation, if any. -/
def Use.cell? : Use → Option Nat
  | .opWrite c _ _ _ => some c
  | .markWrite c _ _ => some c
  | .cellRead c _ => some c
  | .callWrite c _ _ => some c
  | _ => none

/-- Whether an access is a write of a cell that a called function makes. -/
def Use.byCall : Use → Bool
  | .callWrite _ _ _ => true
  | _ => false

theorem Use.byCall_some {u : Use} {i : Nat} (call : u.byCall = true) (cell : u.cell? = some i) :
    ∃ g x, u = .callWrite i g x := by
  cases u <;> cases call
  cases cell
  exact ⟨_, _, rfl⟩

-- spec PAR-4 2226004888b2524f
/-- What a callee's body does with the referent of a reference parameter,
read with that referent in place of the cell's root: an operation
accumulation by a row, a mark, a read of the old value (`onlyOld` when an
accumulating write takes it and it reaches only those writes), a read of a measure of the referent or of a part
of it (`reached` when the type of a value that these writes write there, those
of a call that passes the referent on among them, or a part of that type, has
a measure [TYPE-12]), any other access, or a call that passes the
referent on [PAR-4]. -/
inductive BodyUse where
  | op (row : String) (fromOld clean : Bool)
  | mark (value : String) (clean : Bool)
  | oldRead (onlyOld : Bool)
  | measureRead (reached : Bool)
  | other
  | call (callee param : String)
  deriving DecidableEq, Repr

-- spec PAR-4 ddf7062f173f574b
-- spec PAR-4 bdba961fbb0be3ff
/-- How the members accumulate a cell: by an operation accumulation through
one row, or by one marked value. -/
inductive AccBy where
  | op (row : String)
  | mark (value : String)
  deriving DecidableEq, Repr

/-- Where the judgment of accumulation serves: the members of a run of
statements [PAR-1], the iterations of a counted loop [PAR-2], which alone
reads callees' bodies [PAR-4], or a separation certificate's obligation,
which counts an accumulation only when its reads and writes lie in the loop
body itself [PAR-3]. -/
inductive Serves where
  | statements
  | loop
  | certificate
  deriving DecidableEq, Repr

-- spec PAR-1 dc35131b6545d3cd
/-- A node of a call's declared boundary, judged at the call's concrete
substitution: a type, or a callable's boundary. -/
inductive BNode where
  | type (t : Nat)
  | callable (f : Nat)
  deriving DecidableEq, Repr

-- spec PAR-1 6fac68b2e90805a0
-- spec PAR-1 5e3fb12b579fe0be
-- spec PAR-2 63c840f4e717d6bf
/-- One access of a member's footprint: its use, and its place, `none` when
the place is not resolved, which overlaps every place. `own` marks storage
the member creates, and a reference variable it declares, which are its own
[PAR-2]. `defines` marks the write of a binding the member defines, which the
condition on shared handles alone takes as storage the member creates: the
write stays an access in every pair [PAR-1]. A consumption out of a field is
an access of the whole owner [WIN-3], and the place a rebinding writes is the
reference variable, which holds no value of its referent's type [REF-1]. -/
structure FootAccess (Q : Type) where
  use : Use
  place : Option Q
  own : Bool := false
  defines : Bool := false

-- spec PAR-1 6fac68b2e90805a0
-- spec PAR-1 dc35131b6545d3cd
/-- A member as the judgment reads it: one statement of a block or one
iteration of a counted loop, with its accesses, the construct-table rows'
parallel-footprint column with its operand evaluations, each call's
declared effect row with the actual paths substituted and a read of each key
set a reference it forms or names depends on, a consumption counting as a
write, and the variable of a reference as a place of its own, written where an
assignment rebinds it and read at each use of its name; whether it contains a
waiting step [WAIT-1]; the boundaries of its calls; and
whether a construct-table row in it has, in its control column, an edge that
leaves the member other than by its normal continuation [GRAM-13]. -/
structure Member (Q : Type) where
  accesses : List (FootAccess Q)
  mayWait : Bool := false
  calls : List BNode := []
  leaves : Bool := false

-- spec PAR-3 c400351215b9967f
/-- A counted loop that carries a separation certificate: its iteration, the
certificate's written proof steps, empty for a certificate without steps, and
the certificate's location. -/
structure CertifiedLoop (Q : Type) where
  iteration : Member Q
  steps : List ProofUse
  location : String

-- spec PAR-1 05ed2fa8ed9332c8
-- spec PAR-1 6e6508ccaafa8a0d
-- spec PAR-2 002efe7ba637d7e3
-- spec PAR-3 9df25e941281aaa8
/-- What the judgments of this chapter take from the parts of the model not
built yet.

* `separate p q`: the one derivation's verdict [DER-1] on the obligation
  that the place `p` of one member and the place `q` of another do not
  overlap [OWN-7] whenever both accesses are made: its problem holds the
  facts of the state before the first member and, for each of the two
  members, those that member itself establishes up to its access, under the
  conditions of the branches it takes to reach it, and no fact a member
  before it establishes [PAR-1]. What a call in a member ensures, a local
  invariant in it and an invariant of a loop inside it are such facts only
  where the obligations they rest on are derived with no fact of a member
  before it, so they hold of the member run alone. For a loop, the members are two distinct
  values of its binder, and the state is the loop's after its endpoints are
  evaluated, with no fact another iteration establishes [PAR-2] (parts L9
  and L4).
* `obligations m`: the one derivation's verdict on every obligation of
  member `m` [DER-1], the domains of its partial operations and its calls'
  requirements, each derived with no fact a member before it establishes:
  its problem holds the facts of the state before the first member and those
  the member itself establishes up to the obligation's point [PAR-1]; for an
  iteration, the facts of the loop's state after its endpoints are evaluated,
  with the binder within its range, and none another iteration establishes,
  so no header invariant of the loop derives one [PAR-2] (part L9). A local
  invariant is erased before lowering and is none of them [PAR-1]. `proved`
  when each is proved.
* `separateWith rels p q`: the obligation of a separation certificate for
  the place `p` of the lower of the two iterations and the place `q` of the
  higher, which its first and second name stand for [PAR-3]: its problem
  holds the same facts, that order and the relations of the certificate's
  steps besides [PRF-1] (part L9).
* `steps l`: the judgment of the steps of loop `l`'s separation
  certificate, at the names live at that loop and in its state after its
  endpoints are evaluated [PAR-2], as every certificate's steps are judged
  [PRF-1]: part L10's `StepJudge.at` that place and state (parts L8, L9 and
  L10). Each certified loop has its own.
* `basis p q`: whether the basis of that obligation decides it [DER-3], with
  the facts of the problem of `separate`, before any step's relation is
  added [PRF-1]: the derivation's theory step alone, with no instance formed,
  no definition opened, no join probed and no case tried (part L9).
* `identity cell row`: whether the row has an accumulation identity at the
  cell's type [OP-17] (part L3).
* `body f x`: what callee `f`'s body does with the referent of its reference
  parameter `x`, and `callees` every callee the program has, with each of its
  reference parameters.
* `next`, `oneWord` and `nodes`: the boundary graph of declared boundaries,
  each node's parameter and result types, function-kind parameters and their
  boundaries, and interface members' boundaries; whether a type's
  shared-access cell is one-word cell [TYPE-12] (part L3); and every node.
* `holdsHandle p`: whether the type of an access's place `p`, or of an element
  or entry it selects, has an owned part [OWN-15] whose shared-access cell is
  shared handle [TYPE-12] (part L3). It is asked also of a place that is not
  resolved, `none`, and is true of it unless no place the access may reach
  holds one. -/
structure Judges (Q : Type) where
  separate : Q → Q → Derived
  obligations : Member Q → Derived
  separateWith : List Stated → Q → Q → Derived
  steps : CertifiedLoop Q → StepJudge
  basis : Q → Q → Bool
  identity : Nat → String → Bool
  body : String → String → List BodyUse
  callees : List (String × String)
  next : BNode → List BNode
  oneWord : Nat → Bool
  nodes : List BNode
  holdsHandle : Option Q → Bool

variable {Q : Type}

-- spec PAR-1 dc35131b6545d3cd
/-- The nodes a list of boundaries reaches, each visited once: every round
adds the nodes the ones found so far reach next, and no chain of new nodes is
longer than the graph has nodes. No implementation body is read. -/
def Judges.reach (J : Judges Q) (start : List BNode) : List BNode :=
  (List.range (J.nodes.length + 1)).foldl
    (fun seen _ => seen ++ ((seen.flatMap J.next).filter fun n => !seen.contains n).eraseDups)
    start.eraseDups

/-- Once a round adds no node, all remaining rounds have the same input.
Keep the original traversal order, including the order of simultaneous discoveries. -/
def Judges.reachStep (J : Judges Q) (seen : List BNode) : List BNode :=
  seen ++ ((seen.flatMap J.next).filter fun n => !seen.contains n).eraseDups

def Judges.reachRounds (J : Judges Q) : List Nat → List BNode → List BNode
  | [], seen => seen
  | _ :: rest, seen =>
    let more := J.reachStep seen
    if more = seen then seen else J.reachRounds rest more

theorem Judges.reachRounds_eq (J : Judges Q) (rounds : List Nat) (seen : List BNode) :
    J.reachRounds rounds seen = rounds.foldl (fun acc _ => J.reachStep acc) seen := by
  induction rounds generalizing seen with
  | nil => rfl
  | cons n rest ih =>
    simp only [reachRounds, List.foldl_cons]
    split
    · rename_i fixed
      rw [fixed]
      clear ih
      induction rest with
      | nil => rfl
      | cons _ _ step =>
        rw [List.foldl_cons, fixed]
        exact step
    · exact ih _

def Judges.reachFast (J : Judges Q) (start : List BNode) : List BNode :=
  J.reachRounds (List.range (J.nodes.length + 1)) start.eraseDups

@[csimp] theorem Judges.reach_eq_fast : @Judges.reach = @Judges.reachFast := by
  funext Q J start
  exact (J.reachRounds_eq (List.range (J.nodes.length + 1)) start.eraseDups).symm

/-- Whether the declared boundary of one of a member's calls reaches a type
whose shared-access cell is one-word cell [TYPE-12]. -/
def Judges.reachesWord (J : Judges Q) (calls : List BNode) : Bool :=
  (J.reach calls).any fun
    | .type t => J.oneWord t
    | .callable _ => false

-- spec PAR-1 dc35131b6545d3cd
-- spec PAR-1 5e3fb12b579fe0be
/-- Whether a member writes or consumes a place outside the storage it creates
that holds a shared handle, which such an access may end: the last handle to
end selects the close that receives the object's state [SHARE-1]. The
condition is on the member alone: a sibling that accesses nothing, and so has
no pair with this member, may still not complete, and another context would see
the handle end early. So a write whose place is not resolved counts too, unless
`holdsHandle` says it can reach no handle. -/
def Judges.writesHandle (J : Judges Q) (m : Member Q) : Bool :=
  m.accesses.any fun a => a.use.writes && !a.own && !a.defines && J.holdsHandle a.place

-- spec PAR-1 dc35131b6545d3cd
-- spec PAR-1 6e6508ccaafa8a0d
/-- Whether a member has no permission at all: it contains a waiting step, a call's boundary
reaches a one-word cell, a row leaves it other than by its normal
continuation, it writes or consumes an outside place that holds a shared
handle, or one of its obligations is not derived with no fact a member before
it establishes. -/
def Member.barred (J : Judges Q) (m : Member Q) : Bool :=
  m.mayWait || J.reachesWord m.calls || m.leaves || J.writesHandle m || J.obligations m != .proved

namespace BodyAcc

abbrev Key := String × String
abbrev Reading := String → String → List BodyUse

/-- Materialize each reached body once. The equality lets the proof read the
stored list as the actual uses of the parameter. -/
structure Recorded (body : Reading) where
  key : Key
  uses : List BodyUse
  read : uses = body key.1 key.2

def discover (body : Reading) (keys : List Key) :
    Nat → List Key → List (Recorded body) → List (Recorded body)
  | 0, _, done => done
  | n + 1, pending, done =>
    let fresh := pending.eraseDups.filter fun k => keys.contains k && !done.any (·.key == k)
    if fresh.isEmpty then done else
      let more : List (Recorded body) := fresh.map fun k => ⟨k, body k.1 k.2, rfl⟩
      let next := more.flatMap fun r => r.uses.filterMap fun
        | .call f x => some (f, x)
        | _ => none
      discover body keys n next (more ++ done)

/-- An absent entry has no justification. An entry containing none is a
successful summary with no write. -/
abbrev Table := List (Key × Option AccBy)

def get (table : Table) (k : Key) : Option (Option AccBy) :=
  (table.find? (·.1 == k)).map (·.2)

def combine : Option AccBy → Option AccBy → Option (Option AccBy)
  | none, w | w, none => some w
  | some a, some b => if a == b then some (some a) else none

def summarize (table : Table) (uses : List BodyUse) : Option (Option AccBy) :=
  uses.foldl (fun acc u =>
    match acc, u with
    | none, _ => none
    | some w, .op row old clean => if old && clean then combine w (some (.op row)) else none
    | some w, .mark value clean => if clean then combine w (some (.mark value)) else none
    | some w, .oldRead onlyOld => if onlyOld then some w else none
    | some w, .measureRead reached => if reached then none else some w
    | some _, .other => none
    | some w, .call g y => (get table (g, y)).bind (combine w)) (some none)

/-- Every new entry reads only earlier rounds, so no cycle can supply its
own justification. Each round scans at most the recorded uses. -/
def resolve {body : Reading} (records : List (Recorded body)) : Nat → Table
  | 0 => []
  | n + 1 =>
    let table := resolve records n
    table ++ records.filterMap fun r =>
      if (get table r.key).isSome then none
      else (summarize table r.uses).map (r.key, ·)

def reached (body : Reading) (inventory roots : List Key) : List (Recorded body) :=
  let keys := inventory.eraseDups
  discover body keys keys.length roots []

end BodyAcc

-- spec PAR-4 2226004888b2524f
/-- The summaries for all calls on a cell. Each nonempty discovery round
finds a new parameter. Each productive resolution round completes a new one.
The distinct declared pairs therefore bound both passes. -/
def Judges.bodyAcc (J : Judges Q) (roots : List BodyAcc.Key) : BodyAcc.Table :=
  if roots.isEmpty then [] else
    BodyAcc.resolve (BodyAcc.reached J.body J.callees roots) J.callees.eraseDups.length

-- spec PAR-4 e3c169a9593c52cc
-- spec PAR-4 ddf7062f173f574b
-- spec PAR-4 9fb1d4e60b6897bc
-- spec PAR-4 fa3119702ff83fab
-- spec PAR-4 bdba961fbb0be3ff
-- spec PAR-4 73d8389359c75c4a
-- spec PAR-4 ccf52301590f41ef
-- spec PAR-4 2226004888b2524f
/-- How the members, whose accesses are `uses`, accumulate cell `cell`:
`some` the one row with an accumulation identity at the cell's type, or the
one marked value, when every write of the cell is such an accumulation and
every other access of it a read of the old value one of the member's
accumulating writes takes, reaching only such writes, which the reading says of
each (`onlyOld`); a mark takes no old value, and no reading tells a read of a
marked cell as such a read (`cellHow`). `none` when it accumulates by neither, a
cell written both by a row and by a mark among them. A write
through a call accumulates only for a loop's iterations. -/
def Judges.cellAcc (J : Judges Q) (serves : Serves) (uses : List Use) (cell : Nat) : Option AccBy :=
  let lawful : AccBy → Bool := fun
    | .op row => J.identity cell row
    | .mark _ => true
  let table := J.bodyAcc (uses.filterMap fun
    | .callWrite i f x => if serves == .loop && i == cell then some (f, x) else none
    | _ => none)
  let ways := uses.foldl
    (fun acc u =>
      match acc with
      | none => none
      | some xs =>
        if u.cell? != some cell then some xs else
        match u with
        | .opWrite _ row fromOld clean =>
          if fromOld && clean && J.identity cell row then some (xs ++ [.op row]) else none
        | .markWrite _ value clean => if clean then some (xs ++ [.mark value]) else none
        | .cellRead _ onlyOld => if onlyOld then some xs else none
        | .callWrite _ f x =>
          if serves == .loop then
            match BodyAcc.get table (f, x) with
            | some ys => if ys.toList.all lawful then some (xs ++ ys.toList) else none
            | none => none
          else none
        | _ => some xs)
    (some [])
  match ways with
  | some (w :: ws) => if ws.all (· == w) then some w else none
  | _ => none

/-- The accumulation of each cell by a list of members. -/
def Judges.accOf (J : Judges Q) (serves : Serves) (members : List (Member Q)) : Nat → Option AccBy :=
  J.cellAcc serves (members.flatMap fun m => m.accesses.map (·.use))

-- spec PAR-1 2716062be4c1d280
/-- Whether both accesses accumulate the same cell under [PAR-4]. -/
def accumulatingPair (acc : Nat → Option AccBy) (a b : Use) : Bool :=
  match a.cell?, b.cell? with
  | some c, some d => c == d && (acc c).isSome
  | _, _ => false

-- spec PAR-1 2c5f21deeda384ab
-- spec PAR-1 05ed2fa8ed9332c8
-- spec PAR-1 2716062be4c1d280
/-- Whether a pair of accesses of two members leaves them free to overlap:
read and read never conflict; a pair of which one writes is a pair of
accumulating accesses of one cell, or the derivation proves its places
disjoint, which it cannot when a place is not resolved. Storage a member
creates is its own. -/
def pairOk (sep : Q → Q → Derived) (acc : Nat → Option AccBy) (a b : FootAccess Q) : Bool :=
  if a.own || b.own then true
  else if !(a.use.writes || b.use.writes) then true
  else if accumulatingPair acc a.use b.use then true
  else
    match a.place, b.place with
    | some p, some q => sep p q == .proved
    | _, _ => false

-- spec PAR-1 2c5f21deeda384ab
/-- Whether [PAR-1] permits two members, among the members `all` whose
accumulations it judges, to be executed overlapped. -/
def Judges.pairPermits (J : Judges Q) (serves : Serves) (all : List (Member Q)) (m₁ m₂ : Member Q) :
    Bool :=
  let acc := J.accOf serves all
  !m₁.barred J && !m₂.barred J &&
    m₁.accesses.all fun a => m₂.accesses.all fun b => pairOk J.separate acc a b

-- spec PAR-1 c8020c4be2042f69
/-- Whether a run of adjacent statements of one block may be executed
overlapped: every ordered pair of its members may, each pair's accesses and
each member's obligations judged from the state before the run's first member
and what the member itself establishes, which `separate` and `obligations`
take. -/
def Judges.runPermits (J : Judges Q) (ms : List (Member Q)) : Bool :=
  (List.range ms.length).all fun i => (List.range ms.length).all fun j =>
    i == j ||
      match ms[i]?, ms[j]? with
      | some x, some y => J.pairPermits .statements ms x y
      | _, _ => true

-- spec PAR-2 96b59661abdcc396
-- spec PAR-2 63c840f4e717d6bf
-- spec PAR-2 b7b614ec11dd2541
-- spec PAR-2 002efe7ba637d7e3
/-- Whether the iterations of a counted loop may be executed overlapped: the
iteration at a value `i` of its binder and the iteration at another value `j`
are members [PAR-1] permits, the places of `it` naming the binder, which
`separate` takes at two distinct values, with the facts each iteration
establishes itself up to its access, and its obligations derived with no fact
another iteration establishes (`obligations`, which `Member.barred` reads). A
counted loop inside the iteration is its own site, judged by this function on
its own; its accesses are among the iteration's, and no judgment joins two
ranges into one. -/
def Judges.loopPermits (J : Judges Q) (it : Member Q) : Bool :=
  J.pairPermits .loop [it] it it

/-- A rejection: the rule, the location and the payload [DIAG-1]. -/
structure PermissionRejection where
  rule : String
  location : String
  payload : String
  deriving DecidableEq, Repr

/-- The first pair of accesses of two iterations, by their indices among the
iteration's accesses, that a derivation leaves overlapping. -/
def firstOverlapping (sep : Q → Q → Derived) (acc : Nat → Option AccBy) (it : Member Q) :
    Option (Nat × Nat) :=
  let n := it.accesses.length
  ((List.range n).flatMap fun i => (List.range n).map fun j => (i, j)).find? fun (i, j) =>
    match it.accesses[i]?, it.accesses[j]? with
    | some a, some b => !pairOk sep acc a b
    | _, _ => false

/-- What the derivation gives for the places of two accesses of two
iterations, unproved where a place is not resolved. -/
def dispositionOf (sep : Q → Q → Derived) (it : Member Q) (i j : Nat) : Derived :=
  match it.accesses[i]?.bind (·.place), it.accesses[j]?.bind (·.place) with
  | some p, some q => sep p q
  | _, _ => .unproved

-- spec PAR-3 c400351215b9967f
-- spec PAR-3 973a480866aaba2c
-- spec PAR-3 9df25e941281aaa8
-- spec PAR-3 107e5aab0aa788ee
-- spec PAR-3 29b1c753c13a94f8
-- spec PAR-3 9e8c8d381c78351b
/-- The judgment of a separation certificate: the obligation that, for any
two values of the binder, a lower and a higher, each pair of accesses, one of
each iteration, of which one writes is disjoint or a pair of accumulating
accesses of one cell, every ordered pair of the iteration's accesses being
judged, every call's access being its declared effect row and an
accumulation counting only when it lies in the loop body. Its steps are
judged as every certificate's are, at the loop's own step judgment, by part
L10's `rejectCertificate`
[PRF-1]: their formation, PRF-2's lookups, the certificate's redundancy when
it has steps and its basis decides the obligation, their count and repeats,
then their derivation and fold, each rejecting under its own rule. Only when
the steps hold is the obligation derived with their relations; one that does
not hold, over a ceiling included, rejects with the first pair left
overlapping and the disposition of its obligation, unproved where a place is
not resolved. A certificate without steps asks the derivation to prove the
obligation, and is never redundant. -/
def Judges.certificate (J : Judges Q) (l : CertifiedLoop Q) : Option PermissionRejection :=
  let acc := J.accOf .certificate [l.iteration]
  let byBasis : Q → Q → Derived := fun p q => if J.basis p q then .proved else .unproved
  let leftOverlapping (rels : List Stated) : Option PermissionRejection :=
    (firstOverlapping (J.separateWith rels) acc l.iteration).map fun (i, j) =>
      { rule := "PAR-3", location := l.location,
        payload := s!"the accesses {i} and {j} of two iterations are left overlapping: {(dispositionOf (J.separateWith rels) l.iteration i j).name}" }
  match rejectCertificate (J.steps l) (firstOverlapping byBasis acc l.iteration).isNone leftOverlapping
      l.steps with
  | none => none
  | some (.inr r) => some r
  | some (.inl e) => some { rule := e.rule, location := l.location, payload := e.describe }

-- spec PAR-3 adb68d8088a58db6
/-- Whether a loop that carries a holding certificate may be executed
overlapped: the certificate establishes only the disjointness of its
iterations, and a permission refused for another of [PAR-1]'s conditions is
not granted. A certificate that does not hold rejects the program
(`certificate`), so no execution reaches it. -/
def Judges.certifiedPermits (J : Judges Q) (l : CertifiedLoop Q) : Bool :=
  (J.certificate l).isNone && !l.iteration.barred J

/-- An overlap site as the judgment reads it: a run of adjacent statements,
a counted loop, or a counted loop that carries a certificate. -/
inductive SiteView (Q : Type) where
  | run (members : List (Member Q))
  | loop (iteration : Member Q)
  | certified (l : CertifiedLoop Q)

-- spec CAP-1 2d45c3cc982a80df
-- spec CAP-1 3e8f7e47c0675666
/-- Whether the judgment permits a site's members to be executed
overlapped. No other judgment gives a permission: a shared object among the
members' accesses is judged as they are and adds none [CAP-1]. -/
def SiteView.permits (J : Judges Q) : SiteView Q → Bool
  | .run ms => J.runPermits ms
  | .loop it => J.loopPermits it
  | .certified l => J.certifiedPermits l

/-- The view of a site's member at a place among its members: a statement,
or an iteration, every iteration having the one view. -/
def SiteView.member : SiteView Q → Nat → Member Q
  | .run ms, k => ms.getD k { accesses := [] }
  | .loop it, _ => it
  | .certified l, _ => l.iteration

/-- The cells a site's members accumulate, by their number, and how [PAR-4],
as the judgment that permits the site reads them. -/
def SiteView.acc (J : Judges Q) : SiteView Q → Nat → Option AccBy
  | .run ms => J.accOf .statements ms
  | .loop it => J.accOf .loop [it]
  | .certified l => J.accOf .certificate [l.iteration]

end Kernel
