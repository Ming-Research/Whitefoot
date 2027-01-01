module

public import Whitefoot.ConcurrencyLemmas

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
starter's stack (`LevelSite.lower`), each from `n` itself. The step of a
source of `n` is matched by the step of one source of `m` (`StepSource.under`):
a member of a differing site runs on its starter's strand there. Between
adjacent levels seven statements,
one in each of the files `SerialRows`, `SerialCalls`, `SerialPending`,
`SerialLaunch`, `SerialJoin`, `SerialOthers` and `SerialBack`, say that the
steps of either side match the other's.
-/

@[expose] public section


namespace Kernel

variable {C P Q : Type}

theorem SerialReaches.trans [Code C P] {c : C} {env : Env} {a b n : Machine P} (h : SerialReaches c env a b)
    (j : SerialReaches c env b n) : SerialReaches c env a n := by
  induction h with
  | refl => exact j
  | step m m' m'' s late first _ ih => exact .step m m' n s late first (ih j)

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
in them. Where every member completed the two runs say nothing.

`parts` are the parts of the site's cells it is compared at: each cell that is
one place, and finitely many elements of the families, among them those the
members have reached (`LevelSite.Open`, `LevelSite.Holds`). -/
structure LevelSite (P : Type) where
  site : MemberSite P
  parts : List CellPart
  ids : List StrandId
  actual : Machine P
  varied : Machine P
  /-- Pending changes on the actual lower stack. The upper run may use
  private copies, so its descriptor places cannot stand for these. -/
  lowerWindows : Option (List (ActId × List WindowExtent)) := none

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

/-- The store with the bindings the running member `z` has in order: each part
of a cell, as the starter reaches it, holds what `z`'s copy holds in the run
`varied`, the copies of every member are gone, and the bindings of `z`'s
activations are those of `varied`. -/
def LevelSite.inPlace (o : LevelSite P) (z : Strand P) (s : Store) : Store :=
  let s := o.parts.foldl (fun s x =>
    (s.put (o.site.starter.reached x.cell) (o.varied.store.get? (x.copy (z.id, 0)))).getD s) s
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
        windows := o.lowerWindows.getD st.windows
        holding := if z.holding.isEmpty then st.holding else z.holding
        readOnly := if z.holding.isEmpty then st.readOnly else z.readOnly }
      some ({ r with store := o.inPlace z r.store }.setStrand st')
  | _, _ => none

/-- `n` with each site of `os` put back by itself: one machine for each. -/
def Machine.lowered (n : Machine P) (os : List (LevelSite P)) : List (Machine P) :=
  os.filterMap (·.lower n)

/-- `v` is what `base` becomes where each of `parts` changes it by itself:
`base` where none does, and what a part made of it where that part does. Two
parts that change it differently leave no such `v`. -/
def Merged {α : Type} (base : α) (parts : List α) (v : α) : Prop :=
  ((∀ x ∈ parts, x = base) → v = base) ∧ ∀ x ∈ parts, x ≠ base → v = x

theorem Merged.nil {α : Type} {base : α} : Merged base [] base :=
  ⟨fun _ => rfl, fun _ h => by cases h⟩

/-- What a strand's record holds but the number of steps it took. -/
def Strand.bare (st : Strand P) : Strand P := { st with steps := 0 }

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

/-- `m` holds what `n`, a machine of the level above, holds with each of its
sites put back (`rs`, `Machine.lowered`), and has the members of every site
that an origin of length `L` reached executed in order: no strands, and no
site of theirs taken. Each root, activation and strand is `n`'s but where a
site put back changes it. -/
structure Machine.LevelHolds (L : Nat) (m n : Machine P) (rs : List (Machine P)) : Prop where
  store : ∀ r, Merged (n.store.root? r) (rs.map (·.store.root? r)) (m.store.root? r)
  acts : ∀ a, Merged (decide (a ∈ n.store.acts)) (rs.map fun r => decide (a ∈ r.store.acts))
    (decide (a ∈ m.store.acts))
  gone : ∀ s, n.levelMember L s = true → m.strand? s = none
  strands : ∀ s, n.levelMember L s = false →
    Merged ((n.strand? s).map Strand.bare) (rs.map fun r => (r.strand? s).map Strand.bare)
      ((m.strand? s).map Strand.bare)
  members : ∀ x, x ∈ m.members ↔
    x ∈ n.members.map fun (y, k) => (y, { k with taken := k.taken && k.origin.length != L })

/-- The places a machine's trace accesses, and those of the values its keyed
bindings store: where a member's copy of a family of cells was reached. -/
def Machine.touches (n : Machine P) : List Place :=
  (n.trace.toList.filterMap fun e => match e.kind with
    | .access a => some a.place
    | _ => none) ++
  n.store.roots.flatMap fun (r, _) => (n.store.storedKeys ⟨r, []⟩).map fun k => ⟨r, [k, 0]⟩

theorem Machine.touches_access {n : Machine P} {e : Event} (he : e ∈ n.trace.toList) {a : Access}
    (kind : e.kind = .access a) : a.place ∈ n.touches :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨e, he, by rw [kind]⟩)

theorem Machine.touches_key {n : Machine P} {r : Root} {k : Nat} (hk : k ∈ n.store.storedKeys ⟨r, []⟩) :
    (⟨r, [k, 0]⟩ : Place) ∈ n.touches := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ?_)
  cases found : n.store.roots.find? (·.1 == r) with
  | none =>
    have empty : n.store.get? ⟨r, []⟩ = none := by
      have none_ : n.store.root? r = none := by
        unfold Store.root?
        rw [found]
        rfl
      simp only [Store.get?, none_]
    simp [Store.storedKeys, empty] at hk
  | some e =>
    have hit := List.find?_some found
    have eq : e.1 = r := beq_iff_eq.mp hit
    refine ⟨e, List.mem_of_find?_eq_some found, List.mem_map.mpr ⟨k, ?_, ?_⟩⟩
    · rw [eq]
      exact hk
    · rw [eq]

section
variable [Code C P]

/-- Each part of the site's cells that a join may combine, and under a member's
copy of which one of the places `ps` is, is among those the site is compared
at. -/
def LevelSite.Holds (o : LevelSite P) (c : C) (env : Env) (ps : List Place) : Prop :=
  ∀ x, o.site.Uses c env x → ∀ z ∈ o.ids, ∀ p ∈ ps, (x.copy (z, 0)).covers p = true → x ∈ o.parts

/-- `o` is a site of the execution under `env` that reached `n` and whose
starter waits at its join. The member that takes the steps is at the position
`actual` of its run alone from the launch, and `varied` is the same position
of its run from copies that hold what the reduced cells hold: the pair of
runs `MemberSite.Contributions` compares. What each copy holds there, nothing
included, can be put into its cell: a copy is a whole binding and may hold a
reference, while a cell may be a part of a value, which holds none. The site is
compared at parts a join may combine alone, at every cell that is one place and
at every element for which a member that completed left something. At the others
the copies of the members that completed read as they started. -/
structure LevelSite.Open (c : C) (env : Env) (T : CellDomain) (o : LevelSite P)
    (n : Machine P) : Prop where
  launch : o.site.Occurs c env n
  waiting : ∃ st, n.strand? o.site.starter.id = some st ∧ st.pending = [] ∧
    st.mode = .joining o.ids o.site.cells o.site.next ∧ st.frames = o.site.starter.frames
  reach : ∀ st, n.strand? o.site.starter.id = some st → st.reach = o.site.starter.reach
  children : ∀ z, z ∈ o.ids ↔ ∃ k, o.site.Starts z k
  ordered : o.ids.length = o.site.entries.length ∧ ∀ z ∈ o.ids, ∃ x, n.strand? z = some x
  used : ∀ x ∈ o.parts, o.site.Uses c env x
  whole : ∀ x : CellPart, x.In o.site.cells → x.sub = [] → x ∈ o.parts
  stored : ∀ x ∈ joinedParts n.store ((o.split n).1.map fun x => (x.id, 0)) 0 o.site.cells, x ∈ o.parts
  idle : ∀ x ∈ o.parts, ∀ y ∈ (o.split n).1,
    x ∉ joinedParts n.store ((o.split n).1.map fun x => (x.id, 0)) 0 o.site.cells →
      n.store.get? (x.copy (y.id, 0)) = x.family.initialCopy
  running : ∀ z later, (o.split n).2 = z :: later →
    (∀ x ∈ later, o.site.start.strand? x.id = some x) ∧
    (∃ k, o.site.Starts z.id k ∧ MemberPosition c env n z.id k z o.site.start o.actual) ∧
    ∃ copies r, o.site.CopyStarts T z.id copies ∧ o.reduced n = some r ∧
      (∀ x ∈ o.parts, copies.get? (x.copy (z.id, 0)) = r.store.get? (o.site.starter.reached x.cell)) ∧
      StepsAlone c env.solo z.id (fun _ => True) { o.site.start with store := copies } o.varied ∧
      o.varied.strand? z.id = o.actual.strand? z.id ∧ o.varied.trace = o.actual.trace ∧
      ∀ x ∈ o.parts,
        (r.store.put (o.site.starter.reached x.cell) (o.varied.store.get? (x.copy (z.id, 0)))).isSome = true

  carried : ∀ st, n.strand? o.site.starter.id = some st →
    ∀ z later, (o.split n).2 = z :: later →
    ∀ y : Strand P, y.windows = o.lowerWindows.getD st.windows →
      (∀ e ∈ st.windows, ¬ z.id <+: e.1.1) → ReplayPlaces.WindowStack z.id st y z

/-- At launch and when switching members the lower strand has only
the waiting starter's entries. -/
theorem LevelSite.initialWindows {o : LevelSite P} (empty : o.lowerWindows = none)
    {n : Machine P} (st : Strand P) (_ : n.strand? o.site.starter.id = some st)
    (z : Strand P) (later : List (Strand P)) (_ : (o.split n).2 = z :: later)
    (y : Strand P) (same : y.windows = o.lowerWindows.getD st.windows)
    (away : ∀ e ∈ st.windows, ¬ z.id <+: e.1.1) : ReplayPlaces.WindowStack z.id st y z := by
  rw [empty] at same
  change y.windows = st.windows at same
  constructor
  · rw [same]
    apply List.filter_eq_self.mpr
    intro e mem
    have no : z.id.isPrefixOf e.1.1 = false :=
      Bool.eq_false_iff.mpr fun h => away e mem (List.isPrefixOf_iff_prefix.mp h)
    simp [ReplayPlaces.outsideWindow, no]
  · intro e mem under
    rw [same] at mem
    exact (away e mem under).elim

/-- `m`, at the level `L`, is `n`, at the level above, with the differing
sites that have members and whose starters still wait put back on their
starters' stacks. A site with no member may be among them or not, so `m`'s
starter may stand before its join or after it. The sites are compared at the
elements reached at the places `ps` too. -/
def LevelRelatedAt (c : C) (env : Env) (T : CellDomain) (L : Nat) (ps : List Place)
    (m n : Machine P) : Prop :=
  Machine.LevelShared m n ∧
  ∃ os : List (LevelSite P), (os.map (·.site.starter.id)).Nodup ∧
    (∀ o ∈ os, o.site.frame.origin.length = L ∧ o.Open c (env.below (L + 1)) T n) ∧
    (∀ st ∈ n.strands, ∀ z, n.levelMember L z = true → st.mode.joins z = true →
      ∃ o ∈ os, o.site.starter.id = st.id) ∧
    (∀ o ∈ os, (o.lower n).isSome = true) ∧ Machine.LevelHolds L m n (n.lowered os) ∧
    ∀ o ∈ os, o.Holds c env ps

/-- `LevelRelatedAt` whatever places the execution has yet to reach: a family of
cells has no bound on its elements, and an execution may go on for ever, so no
finite list serves all its machines, while a step reaches finitely many. -/
def LevelRelated (c : C) (env : Env) (T : CellDomain) (L : Nat) (m n : Machine P) : Prop :=
  ∀ ps : List Place, LevelRelatedAt c env T L ps m n

theorem LevelRelated.shared {c : C} {env : Env} {T : CellDomain} {L : Nat} {m n : Machine P}
    (h : LevelRelated c env T L m n) : Machine.LevelShared m n := (h []).1

/-- One machine is related to `n` for all places where, for each list of them,
the machine a function gives is. -/
theorem LevelRelated.of_each {c : C} {env : Env} {T : CellDomain} {L : Nat} {n : Machine P}
    {next : Option (Machine P)}
    (h : ∀ ps : List Place, ∃ m, next = some m ∧ LevelRelatedAt c env T L ps m n) :
    ∃ m, next = some m ∧ LevelRelated c env T L m n := by
  obtain ⟨m, eq, _⟩ := h []
  refine ⟨m, eq, fun ps => ?_⟩
  obtain ⟨m', eq', related⟩ := h ps
  rw [eq] at eq'
  exact Option.some.inj eq' ▸ related

/-- `LevelRelated.of_each`, where the machine above is the one given. -/
theorem LevelRelated.of_each_above {c : C} {env : Env} {T : CellDomain} {L : Nat} {m : Machine P}
    {next : Option (Machine P)}
    (h : ∀ ps : List Place, ∃ n, next = some n ∧ LevelRelatedAt c env T L ps m n) :
    ∃ n, next = some n ∧ LevelRelated c env T L m n := by
  obtain ⟨n, eq, _⟩ := h []
  refine ⟨n, eq, fun ps => ?_⟩
  obtain ⟨n', eq', related⟩ := h ps
  rw [eq] at eq'
  exact Option.some.inj eq' ▸ related

/-- A site that holds a list of places holds any part of it. -/
theorem LevelSite.Holds.mono {o : LevelSite P} {c : C} {env : Env} {ps qs : List Place} (h : o.Holds c env ps)
    (sub : ∀ p ∈ qs, p ∈ ps) : o.Holds c env qs :=
  fun x used z hz p hp cover => h x used z hz p (sub p hp) cover

/-- Machines related for a list of places are for any part of it. -/
theorem LevelRelatedAt.mono {c : C} {env : Env} {T : CellDomain} {L : Nat} {ps qs : List Place}
    {m n : Machine P} (h : LevelRelatedAt c env T L ps m n) (sub : ∀ p ∈ qs, p ∈ ps) :
    LevelRelatedAt c env T L qs m n := by
  obtain ⟨shared, os, distinct, opens, covers, defined, together, held⟩ := h
  exact ⟨shared, os, distinct, opens, covers, defined, together, fun o ho => (held o ho).mono sub⟩

/-- `LevelRelated.of_each`, where the places `qs` are among those listed: the
ones a step reaches are known from the machine it leaves. -/
theorem LevelRelated.of_each_over {c : C} {env : Env} {T : CellDomain} {L : Nat} {n : Machine P}
    {next : Option (Machine P)} {A : Prop} (qs : List Place)
    (h : ∀ ps : List Place, (∀ p ∈ qs, p ∈ ps) → A ∧ ∃ m, next = some m ∧ LevelRelatedAt c env T L ps m n) :
    A ∧ ∃ m, next = some m ∧ LevelRelated c env T L m n := by
  refine ⟨(h qs fun _ hp => hp).1, LevelRelated.of_each fun ps => ?_⟩
  obtain ⟨_, m, eq, related⟩ := h (ps ++ qs) fun _ hp => List.mem_append_right _ hp
  exact ⟨m, eq, related.mono fun _ hp => List.mem_append_left _ hp⟩

/-- Two serial executions from the start, one at each of two adjacent levels,
that reached related machines. -/
structure LevelPair (c : C) (env : Env) (T : CellDomain) (L : Nat) (m n : Machine P) : Prop where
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
  | .endExecution _ _ _ _ => .rows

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

/-- The source at the level below that takes the step of `s`: a member of a
site that differs runs on its starter's strand, every other source is its
own. -/
def StepSource.under (L : Nat) (n : Machine P) : StepSource → StepSource
  | .strand z =>
    if n.levelMember L z then .strand (((n.strand? z).map (·.starter)).getD z) else .strand z
  | s => s

/-- A serial step of `n`'s execution of kind `kind` is matched by the serial
step of the source below (`StepSource.under`), after which the machines are
related. And a member of a differing site that is not late takes the same
ordered effects as its starter below, whether or not the inputs give it its
turn: so the inputs give the one its turn where they give it to the other. -/
def SerialStepsMatch (kind : SerialKind) : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (L : Nat) (m n : Machine P),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n →
    (∀ (s : StepSource) (n' : Machine P), ¬ AfterIncomplete n (n.originOf s.concerns) →
      serialKind c n s = kind → stepAt c (env.below (L + 1)) n s = some n' →
      ¬ AfterIncomplete m (m.originOf (s.under L n).concerns) ∧
        ∃ m', stepAt c (env.below L) m (s.under L n) = some m' ∧ LevelRelated c env T L m' n') ∧
    ∀ (z : StrandId) (n' : Machine P) (e : List Effect), n.levelMember L z = true →
      ¬ AfterIncomplete n (n.originOf z) → serialKind c n (.strand z) = kind →
      stepStrand c (env.below (L + 1)) n z = .next n' e →
      ∃ m', stepStrand c (env.below L) m (StepSource.under L n (.strand z)).concerns = .next m' e

end

end Kernel
