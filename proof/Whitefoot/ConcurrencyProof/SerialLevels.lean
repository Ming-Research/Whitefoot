import Whitefoot.ConcurrencyLemmas

/-!
# Two choices one level of nesting apart

`SerialMatchesInOrder` compares the serial executions of a choice with those
that overlap nothing. The comparison goes one level of nesting at a time.
`Env.below env L` takes the sites `env` takes that origins of length less
than `L` reach, so `below (L + 1)` and `below L` differ only at the sites of
origins of length `L`, and a member of one of those overlaps nothing inside
under either.

`LevelRelated` relates a machine `m` of a serial execution at `below L` to one
`n` at `below (L + 1)`: `m` is `n` with each differing site put back on its
starter's stack (`Machine.lower`). Between adjacent levels seven statements,
one in each of the files `SerialRows`, `SerialCalls`, `SerialPending`,
`SerialLaunch`, `SerialJoin`, `SerialOthers` and `SerialBack`, say that the
steps of either side match the other's.
-/

namespace Kernel

variable {C P Q : Type}

/-- `env`'s choice at the sites that origins of length less than `L` reach,
and none at the others. -/
def Env.below (env : Env) (L : Nat) : Env :=
  { env with overlap := fun o n => env.overlap o n && decide (o.length < L) }

/-- Whether strand `z` is a member of a taken site that an origin of length
`L` reached. -/
def Machine.levelMember (n : Machine P) (L : Nat) (z : StrandId) : Bool :=
  n.members.any fun (y, k) => y == z && k.taken && k.origin.length == L

/-- A taken site whose starter still waits at the join: its launch, its
members' strands, and the two runs alone of the member that takes the steps,
the first that has not completed. `actual` starts at the launch, as the
member did; `varied` starts with each copy holding what the cell holds in
order when the member begins. Values read from a copy can flow through the
member's own temporaries [PAR-4], so in order those hold what `varied` leaves
in them. Where every member completed the two runs say nothing. -/
structure LevelSite (P : Type) where
  site : MemberSite P
  ids : List StrandId
  actual : Machine P
  varied : Machine P

/-- The strands of the site's members that completed, in entry order, and the
others: in a serial execution the first of the others takes the steps. -/
def LevelSite.split (o : LevelSite P) (n : Machine P) : List (Strand P) × List (Strand P) :=
  (o.ids.filterMap n.strand?).span (·.completed)

/-- `n` with the copies of the members of `o` that completed reduced into the
cells, by the join's own reduction [WAIT-2], and their activations gone, as
each member's return leaves them in order. -/
def LevelSite.reduced (o : LevelSite P) (n : Machine P) : Option (Machine P) :=
  match n.strand? o.site.starter.id with
  | none => none
  | some st =>
    let over := (o.split n).1.map fun x => (x.id, 0)
    match reduceCells n st.id st.reach over 0 o.site.cells with
    | .ok r => some (r.dropActivations over)
    | .error _ => none

/-- The activations of a member's own strand: its frames' and those it owes
the drop of. -/
def Strand.activations (z : Strand P) : List ActId :=
  z.frames.map (·.act) ++ z.pending.filterMap fun
    | .drop a => some a
    | _ => none

/-- The store with the bindings the running member `z` has in order: each
cell, as the starter reaches it, holds what `z`'s copy holds in the run
`varied`, the copies of every member are gone, and the bindings of `z`'s
activations are those of `varied`. -/
def LevelSite.inPlace (o : LevelSite P) (z : Strand P) (s : Store) : Store :=
  let cells := (List.range o.site.cells.length).zip o.site.cells
  let s := cells.foldl (fun s (i, cl) =>
    match o.varied.store.get? (copyPlace (z.id, 0) i) with
    | some h => (s.put (o.site.starter.reached cl.cell) (some h)).getD s
    | none => s) s
  let isCopy : Root → Bool
    | .binding (y, 0) name => o.ids.contains y && name.startsWith copyPrefix
    | _ => false
  let own : Root → Bool
    | .binding a _ => z.activations.contains a
    | _ => false
  { s with roots :=
      s.roots.filter (fun (r, _) => !isCopy r && !own r) ++
        o.varied.store.roots.filter fun (r, _) => own r && !isCopy r }

/-- `n` with the site `o` put back on its starter's stack: the frames of the
member that takes the steps on top, then the first frames of the members
after it, then the starter's own at the point after the site. The starter
does what that member does, owes what it owes, and holds what it or the
statement around the site holds. Where every member completed the starter
stands after the site. -/
def LevelSite.lower (o : LevelSite P) (n : Machine P) : Option (Machine P) :=
  match n.strand? o.site.starter.id, o.reduced n with
  | some st, some r =>
    let after := Strand.goto { st with mode := .run } o.site.next
    match (o.split n).2 with
    | [] => some (r.setStrand after)
    | z :: later =>
      let st' : Strand P := { after with
        frames := z.frames ++ later.flatMap (·.frames) ++ after.frames
        mode := z.mode
        pending := z.pending.map (Pending.onStack o.site z.id)
        holding := if z.holding.isEmpty then st.holding else z.holding
        readOnly := if z.holding.isEmpty then st.readOnly else z.readOnly }
      some ({ r with store := o.inPlace z r.store }.setStrand st')
  | _, _ => none

/-- `n` with each site of `os` put back on its starter's stack (`LevelSite.lower`) and the
members of every site that an origin of length `L` reached executed in order:
no strands, and no site of theirs taken. -/
def Machine.lower (n : Machine P) (L : Nat) (os : List (LevelSite P)) : Option (Machine P) :=
  (os.foldlM (fun r (o : LevelSite P) => o.lower r) n).map fun r =>
    { r with
      strands := r.strands.filter fun st => !n.levelMember L st.id
      members := r.members.map fun (y, k) => (y, { k with taken := k.taken && k.origin.length != L }) }

/-- What the machines of two adjacent levels share whatever sites are open: the
objects and their walks, what each origin has used, the history, the end, and
the ordered effects taken. -/
structure Machine.LevelShared (m n : Machine P) : Prop where
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  counts : ∀ o, m.counts o = n.counts o
  history : (Kernel.history m.trace).map Event.proj = (Kernel.history n.trace).map Event.proj
  ended : m.ended = n.ended ∧ m.endedByHost = n.endedByHost
  taken : m.shared = n.shared ∧ m.hostDone = n.hostDone ∧ m.ends = n.ends
  record : m.record = n.record

/-- `m` holds what `r`, a machine of the level above with its sites put back
(`Machine.lower`), holds: the store, the activations, the members, and each
strand's record but the number of steps it took. -/
structure Machine.LevelHolds (m r : Machine P) : Prop where
  store : SameStore m.store r.store
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ r.store.acts
  strands : ∀ s, (m.strand? s).map (fun st => { st with steps := 0 }) =
    (r.strand? s).map fun st => { st with steps := 0 }
  members : ∀ x, x ∈ m.members ↔ x ∈ r.members

section
variable [Code C P]

/-- `o` is a site of the execution under `env` that reached `n` and whose
starter waits at its join. The member that takes the steps is at the position
`actual` of its run alone from the launch, and `varied` is the same position
of its run from copies that hold what the reduced cells hold: the pair of
runs `MemberSite.Contributions` compares. -/
structure LevelSite.Open (c : C) (env : Env) (T : Place → Owned → Prop) (o : LevelSite P)
    (n : Machine P) : Prop where
  launch : o.site.Occurs c env n
  waiting : ∃ st, n.strand? o.site.starter.id = some st ∧ st.pending = [] ∧
    st.mode = .joining o.ids o.site.cells o.site.next ∧ st.frames = o.site.starter.frames
  children : ∀ z, z ∈ o.ids ↔ ∃ k, o.site.Starts z k
  ordered : o.ids.length = o.site.entries.length ∧ ∀ z ∈ o.ids, ∃ x, n.strand? z = some x
  running : ∀ z later, (o.split n).2 = z :: later →
    (∀ x ∈ later, o.site.start.strand? x.id = some x) ∧
    (∃ k, o.site.Starts z.id k ∧ MemberPosition c env n z.id k z o.site.start o.actual) ∧
    ∃ copies r, o.site.CopyStarts T z.id copies ∧ o.reduced n = some r ∧
      (∀ i cl, o.site.cells[i]? = some cl →
        copies.get? (copyPlace (z.id, 0) i) = r.store.get? (o.site.starter.reached cl.cell)) ∧
      StepsAlone c env.solo z.id (fun _ => True) { o.site.start with store := copies } o.varied ∧
      o.varied.strand? z.id = o.actual.strand? z.id ∧ o.varied.trace = o.actual.trace

/-- `m`, at the level `L`, is `n`, at the level above, with the differing
sites that have members and whose starters still wait put back on their
starters' stacks. A site with no member may be among them or not, so `m`'s
starter may stand before its join or after it. -/
def LevelRelated (c : C) (env : Env) (T : Place → Owned → Prop) (L : Nat) (m n : Machine P) : Prop :=
  Machine.LevelShared m n ∧
  ∃ os : List (LevelSite P), (os.map (·.site.starter.id)).Nodup ∧
    (∀ o ∈ os, o.site.frame.origin.length = L ∧ o.Open c (env.below (L + 1)) T n) ∧
    (∀ st ∈ n.strands, ∀ z, n.levelMember L z = true → st.mode.joins z = true →
      ∃ o ∈ os, o.site.starter.id = st.id) ∧
    ∃ r, n.lower L os = some r ∧ Machine.LevelHolds m r

/-- Two serial executions from the start, one at each of two adjacent levels,
that reached related machines. -/
structure LevelPair (c : C) (env : Env) (T : Place → Owned → Prop) (L : Nat) (m n : Machine P) : Prop where
  inside : SerialReaches c (env.below L) (Machine.start c) m
  outside : SerialReaches c (env.below (L + 1)) (Machine.start c) n
  related : LevelRelated c env T L m n

/-! ## The steps each part matches -/

/-- The kinds of step the parts divide: rows that go on, step on an object or
make a host call, and the steps of an atomic statement (`rows`); calls,
returns and tail transfers (`calls`); the steps a strand owes (`owed`);
overlap sites (`launch`); joins (`join`); and the host's steps, the resumption
of a waiting host call, and the starts and the join rows of contexts
(`others`). -/
inductive SerialKind where
  | rows
  | calls
  | owed
  | launch
  | join
  | others
  deriving DecidableEq, Repr

/-- The kind of the step a row's control gives. -/
def Control.serialKind {P : Type} : Control P → SerialKind
  | .goto _ => .rows
  | .call _ _ _ _ => .calls
  | .ret _ => .calls
  | .tail _ _ _ => .calls
  | .start _ _ _ _ _ => .others
  | .join _ => .others
  | .joinOne _ _ => .others
  | .overlap _ _ _ => .launch
  | .create _ _ _ _ _ => .rows
  | .share _ _ _ => .rows
  | .close _ _ _ => .rows
  | .scopeExit _ _ _ => .rows
  | .atomicBegin _ _ _ => .rows
  | .atomicEnd _ => .rows
  | .host _ _ _ _ _ _ => .rows
  | .input _ _ => .rows
  | .endExecution _ _ _ => .rows

/-- The kind of a source's next step at `m`, read as `stepStrand` reads it. A
strand that takes no step is given `rows`. -/
def serialKind (c : C) (m : Machine P) : StepSource → SerialKind
  | .host _ => .others
  | .terminate => .others
  | .strand s =>
    match m.strand? s with
    | none => .rows
    | some st =>
      if !st.pending.isEmpty then .owed else
      match st.mode, st.frames with
      | .run, f :: _ =>
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok _ _ ctl => ctl.serialKind
        | .stuck _ => .rows
      | .run, [] => .rows
      | .joining _ _ _, _ => .join
      | .host _ _ _ _ _, _ => .others
      | .atomic _ _ _ _, _ => .rows

/-- A serial step of `n`'s execution of kind `kind` is matched by one serial
step of `m`'s, after which the machines are related. -/
def SerialStepsMatch (kind : SerialKind) : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : Place → Owned → Prop) (L : Nat) (m n n' : Machine P) (s : StepSource),
    ChoiceFaithful (P := P) c env J V den T → LevelPair c env T L m n →
    ¬ AfterIncomplete n (n.originOf s.concerns) → serialKind c n s = kind →
    stepAt c (env.below (L + 1)) n s = some n' →
    ∃ (s' : StepSource) (m' : Machine P), ¬ AfterIncomplete m (m.originOf s'.concerns) ∧
      stepAt c (env.below L) m s' = some m' ∧ LevelRelated c env T L m' n'

end

end Kernel
