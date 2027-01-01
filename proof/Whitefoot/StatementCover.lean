module

public import Whitefoot.ReferenceLedger
public import Whitefoot.SourceSites
public import Whitefoot.ContextParts

/-!
# The accesses of a member, statement by statement (PAR-1, PAR-2)

A view lists the accesses of all of a member's statements (`MemberCtx.accesses`),
and so does not say which statement makes an access the machine makes.
`StatementsCovered` does: each access a member's step makes is of storage of the
member's own, an external immutable read, or covered by one that the reading tells of the statement being
executed (`SiteCode.tells`), as `FootAccess.Covers` compares the two. An access
of a member's copy of a cell counts as one of the cell (`Machine.asCell`), so the statement is the same whether the
site's permission is taken or not. What the reading tells of a cell is told of
the steps that can touch one: the row of a statement, but no step after it, and
the join of a site inside the member (`SiteCode.touches`). A write that a called
function makes is told apart (`Use.byCall`), and the statements of that function say
which step makes it (`CalleeCover.lean`). And what evaluates the
operand beside the present value of an accumulated cell is told apart from the
statement's accesses of that cell (`OperandCovers`), so the operand depends on no
cell.

The statement being executed is the one whose row the member's own strand of
execution ran last (`ExecutingRuns`). While a function that statement calls runs,
and while the strand owes the releases the statement left, the frame of the
member already stands at the point the member goes on from, so the machine alone
does not name it.

`StatementsCovered` is no theorem: it is the part of `MemberAccessesCovered` and
of `ObligationsSound` that #2345 has as its task for a member that is a call, and
#2144 for the others. `statementCovers_of_test` proves one step's cover from an
evaluated test.
-/

@[expose] public section


namespace Kernel

/-! ## What the reading tells of a statement -/

/-- The reading of the member whose region is `region` in the function `fn`, as
the view of its site has it. -/
def SiteCode.memberCtx? (c : SiteCode) (fn : String) (region : SPos) : Option MemberCtx :=
  (c.base.source.fn? fn).bind fun f =>
    c.sites.findSome? fun s =>
      if s.fn == fn then
        (s.solo.find? (·.region == region)).map fun m =>
          MemberCtx.of c.base.params c.base.source f s.outer m ((s.cells c.base.params c.base.source).map (·.root)) s.inner
      else none

/-- The site whose members a point launches, or whose range its row reads
before that. -/
def SiteCode.launching? (c : SiteCode) (pt : SourcePt) : Option SourceSite :=
  (c.siteAt pt).or
    (if pt.phase == 2 then c.sites.find? fun s => s.fn == pt.fn && s.form != .run && s.first == pt.pos else none)

/-- The positions a site's statements stand at or below, the header of a loop
among them. -/
def SourceSite.regions (s : SourceSite) : List SPos :=
  match s.form with
  | .run => s.positions
  | _ => [s.first]

/-- What a delivery writes besides its own statement's accesses: the binding of
the value initializer it stands in [GIVE-1], where that is declared outside the
member. The initializer's statement lists the write, and it is the delivery's
row that makes it. -/
def MemberCtx.delivers (x : MemberCtx) (p : SPos) : List (FootAccess SitePlace) :=
  match (x.stmt? p).map (·.prod), enclosingInit x.f.body p with
  | some "give_stmt", some (q, _) =>
    if (x.member.positions x.f).contains q then
      (x.statementAccesses q).filter fun u =>
        u.defines && u.use.cell?.isNone && u.place.any fun r => r.place.root matches .binding _
    else []
  | _, _ => []

theorem MemberCtx.mem_delivers {x : MemberCtx} {p : SPos} {u : FootAccess SitePlace} (h : u ∈ x.delivers p) :
    ∃ q ∈ x.member.positions x.f, u ∈ x.statementAccesses q ∧ u.use.cell? = none ∧
      ∃ r b, u.place = some r ∧ r.place.root = .binding b := by
  unfold MemberCtx.delivers at h
  split at h
  · split at h
    · rename_i q _ _ _ inside
      obtain ⟨listed, is⟩ := List.mem_filter.mp h
      simp only [Bool.and_eq_true] at is
      obtain ⟨r, place, root⟩ := (Option.any_eq_true _ _).mp is.2
      refine ⟨q, List.contains_iff_mem.mp inside, listed, Option.isNone_iff_eq_none.mp is.1.2, r, ?_⟩
      cases named : r.place.root with
      | binding b => exact ⟨b, place, rfl⟩
      | _ =>
        rw [named] at root
        cases root
    · cases h
  · cases h

/-- The accesses told of the statement at a point of a member, with what a
delivery writes of the initializer it stands in. The step that
launches a site inside the member reads the references its members name, and its
join combines what they accumulated, so those steps are of all the site's
statements. Of a point at which no statement of the member stands, as the one an
iteration returns from, nothing is told. -/
def SiteCode.tells (c : SiteCode) (x : MemberCtx) (pt : SourcePt) : List (FootAccess SitePlace) :=
  match c.launching? pt with
  | some s => ((x.member.positions x.f).filter fun p => s.regions.any (·.isPrefixOf p)).flatMap x.statementAccesses
  | none => if (x.member.positions x.f).contains pt.pos then x.statementAccesses pt.pos ++ x.delivers pt.pos
    else []

/-- Whether an access told of the statement at a point may be of a cell: at the
statement's first row, which evaluates and writes what accumulates one, or
where a site inside the member is launched, whose join writes its cells. -/
def SiteCode.touches (c : SiteCode) (f : SourceFn) (pt : SourcePt) : Bool :=
  match c.launching? pt with
  | some _ => (c.siteAt pt).any (·.ready f pt)
  | none => pt.phase == 0

/-! ## The statement being executed -/

/-- The frames a strand runs in, the running one first, and after those of an
overlapped member the frames of the strand that started it. `fuel` bounds the
strands. -/
def Machine.frameLine {P : Type} (m : Machine P) : Nat → StrandId → List (Frame P)
  | 0, _ => []
  | fuel + 1, s =>
    match m.strand? s with
    | none => []
    | some st => st.frames ++ if st.member then m.frameLine fuel st.starter else []

/-- The frames of member `y` that strand `s` runs in, the running one first:
those of the activations `y` or a member inside it began. -/
def Machine.memberLine {P : Type} (m : Machine P) (y s : StrandId) : List (Frame P) :=
  (m.frameLine (m.strands.length + 1) s).filter fun f => y.isPrefixOf f.origin

/-- The frame that runs member `y` itself. -/
def Machine.baseFrame? {P : Type} (m : Machine P) (y : StrandId) : Option (Frame P) :=
  m.strands.findSome? fun st => st.frames.find? (·.act == (y, 0))

/-- The reading of member `y`, by the region its frame runs in. -/
def SiteCode.ctxOf? (c : SiteCode) (m : Machine SourcePt) (y : StrandId) : Option MemberCtx :=
  (m.baseFrame? y).bind fun f =>
    match f.point.inside with
    | some w => c.memberCtx? w.fn w.region
    | none => c.memberCtx? f.point.fn f.point.pos

/-- A member frame runs a call in its caller or a region in its base
activation. A launch belongs to a member only when nested in that region. -/
def SourcePt.memberRole (pt : SourcePt) : Bool :=
  pt.inside.isSome || pt.callAct?.isSome

/-- No intervening function body separates the head from this activation. -/
def Machine.rowOf (m : Machine SourcePt) (y s : StrandId) (a : ActId) (h : Frame SourcePt) : Bool :=
  let line := m.memberLine y s
  y.isPrefixOf h.origin && line.any (·.act == a) &&
    (line.takeWhile (·.act != a)).all (·.point.memberRole)

/-- The point whose row strand `s` runs next, where it is one of the statements
of activation `a`, which member `y` or a function it calls began: the strand owes
nothing first, and every frame above that of `a` stands in a member of a site
inside it, so none is of a function `a` calls. The member's own activation,
whose statements are the member's, is the one meant where none is given. -/
def Machine.ownRow? (m : Machine SourcePt) (y s : StrandId) (a : ActId := (y, 0)) : Option SourcePt :=
  (rowFrame? m (.strand s)).bind fun h =>
    if m.rowOf y s a h then some h.point else none

/-- What each strand executes, after a step of strand `s` that was of `next`: a
strand the step started executes the same. -/
def stillExecuting {X : Type} (now : StrandId → Option X) (next : Option X) (m : Machine SourcePt) (s : StrandId) :
    StrandId → Option X := fun x =>
  if x = s ∨ (m.strand? x).isNone then next else now x

/-- Whether strand `s` runs a row of member `y`'s own statements next, or joins
the members of a site: any other step follows a row, as a release or the step of
a function the statement calls does. -/
def Machine.atStatement (m : Machine SourcePt) (y s : StrandId) : Bool :=
  (m.ownRow? y s).isSome || (m.strand? s).any fun st =>
    match st.mode with
    | .joining _ _ _ => true
    | _ => false

/-- The statement of member `y` each strand executes, by the point of its row. -/
abbrev ExecutingStatements := StrandId → Option SourcePt

/-- The statement strand `s` executes in its next step: that of the row it runs,
or the one it has not finished. -/
def ExecutingStatements.next (now : ExecutingStatements) (y : StrandId) (m : Machine SourcePt) (s : StrandId) : Option SourcePt :=
  (m.ownRow? y s).or (now s)

/-- After that step, a strand the step started executes the same statement. -/
def ExecutingStatements.after (now : ExecutingStatements) (y : StrandId) (m : Machine SourcePt) (s : StrandId) : ExecutingStatements :=
  stillExecuting now (now.next y m s) m s

/-- An execution by the strands `who`, or by the host, with what each strand
executes: what `row` says of the row a strand runs, until it runs another. -/
inductive FollowedRuns {X : Type} (c : Started SiteCode) (env : Env) (row : Machine SourcePt → StrandId → Option X)
    (who : StrandId → Prop) (m : Machine SourcePt) (now : StrandId → Option X) :
    Machine SourcePt → (StrandId → Option X) → Prop
  | refl : FollowedRuns c env row who m now m now
  | step {n n' : Machine SourcePt} {at_ : StrandId → Option X} (s : StrandId) :
      FollowedRuns c env row who m now n at_ → who s → stepBy c env n s = some n' →
      FollowedRuns c env row who m now n' (stillExecuting at_ ((row n s).or (at_ s)) n s)
  | host {n n' : Machine SourcePt} {at_ : StrandId → Option X} (src : StepSource) :
      FollowedRuns c env row who m now n at_ → (∀ s, src ≠ .strand s) → stepAt c env n src = some n' →
      FollowedRuns c env row who m now n' at_

/-- An execution by the strands `who`, or by the host, with the statement of
member `y` that each strand executes. -/
abbrev ExecutingRuns (c : Started SiteCode) (env : Env) (y : StrandId) (who : StrandId → Prop) (m : Machine SourcePt)
    (now : ExecutingStatements) : Machine SourcePt → ExecutingStatements → Prop :=
  FollowedRuns c env (fun n s => n.ownRow? y s) who m now

/-! ## The cover of a step -/

/-- The place an access is of: under a member's copy of a cell, the same place
under the cell [WAIT-2]. -/
def Machine.standsFor {P : Type} (m : Machine P) (p : Place) : Place :=
  match m.strands.findSome? fun st => st.redirect.find? fun e => e.2.covers p with
  | some (cell, copy) => cell.above (p.path.drop copy.path.length)
  | none => p

/-- An access as one of the place it is of (`Machine.standsFor`). -/
def Machine.asCell {P : Type} (m : Machine P) (a : Access) : Access := { a with place := m.standsFor a.place }

/-- After ownership has been checked, an immutable root admits only
reads [EXEC-2]. A listing can justify an access only at another root. -/
def ExternalAccess (root : Root) (a : Access) (listed : Prop) : Prop :=
  if root.immutableB then a.writes = false else listed

theorem ExternalAccess.read {r : Root} {a : Access} {p : Prop} (h : ExternalAccess r a p)
    (imm : r.immutableB = true) : a.writes = false := by
  simpa [ExternalAccess, imm] using h

theorem ExternalAccess.listed {r : Root} {a : Access} {p : Prop} (h : ExternalAccess r a p)
    (writable : r.immutableB = false) : p := by
  simpa [ExternalAccess, writable] using h

/-- The current statement must account for an external mutable access.
Even an immutable read must be outside the other members' storage. -/
def StatementAccessCovered (c : SiteCode) (den : Denotes SitePlace) (m : Machine SourcePt) (y s : StrandId)
    (k : MemberKey) (pt : Option SourcePt) (a : Access) : Prop :=
  OwnRoot y (m.standsFor a.place).root ∨
    (∀ (y' : StrandId) (k' : MemberKey), (y', k') ∈ m.members → k'.origin = k.origin → k'.site = k.site →
      ¬ OwnRoot y' (m.standsFor a.place).root) ∧
    ExternalAccess (m.standsFor a.place).root a (
      ∃ x q, c.ctxOf? m y = some x ∧ pt = some q ∧ ∃ u ∈ c.tells x q,
        (u.use.cell? = none ∨ u.use.byCall = true ∨ m.atStatement y s = true ∧ c.touches x.f q = true) ∧
        u.Covers (den k.origin k.site) k.index (m.asCell a))

theorem StatementAccessCovered.read {c den m y s k pt a}
    (h : StatementAccessCovered c den m y s k pt a) (outside : ¬ OwnRoot y (m.standsFor a.place).root)
    (imm : (m.standsFor a.place).root.immutableB = true) : a.writes = false :=
  (h.resolve_left outside).2.read imm

/-- The statement accounts for every program access made for this member. -/
def StatementCovers (c : SiteCode) (den : Denotes SitePlace) (m m' : Machine SourcePt) (y s : StrandId)
    (k : MemberKey) (pt : Option SourcePt) : Prop :=
  ∀ (i : Nat) (e : Event) (a : Access), m.trace.size ≤ i → m'.trace[i]? = some e → e.kind = .access a →
    m'.objectReleaseAt i = false → y <+: e.origin →
    StatementAccessCovered c den m y s k pt a

/-- The row of an operand, which goes to the value it evaluates to, as a member
runs it: each binding in the activation it belongs to (`MemberAt.row`). -/
def MemberAt.operand (w : MemberAt) (own : ActId) : Row Held → Row Held
  | .read p k => .read (w.place own p) fun h => w.operand own (k h)
  | .consume p k mark => .consume (w.place own p) (fun h => w.operand own (k h)) mark
  | .write p v n => .write (w.place own p) (w.held own v) (w.operand own n)
  | .claim p u k => .claim (w.place own p) (fun h => (u h).map (w.held own)) fun h => w.operand own (k h)
  | .outside why => .outside why
  | .finish c => .finish c

/-- The row that evaluates one atom of the statement at `q` alone, as the
statement's row evaluates it among its operands: a member's in its own names. -/
def SiteCode.operandRow (c : SiteCode) (q : SourcePt) (act : ActId) (pi : PosInfo) (atom : Tree) : Row Held :=
  let row := withAtom c.marking.base.params c.base.source act pi.scope pi.fuel atom fun h => .finish (.goto h)
  match q.caller with
  | some (.member w) => w.operand act row
  | _ => row

/-- Whether the accesses `accs` are each of storage of `y`'s own, where a copy
counts as its cell, an external immutable read, or covered by a non-cell
entry of the statement at this position. -/
def OperandTold (x : MemberCtx) (R : PlaceReading SitePlace) (i : Nat) (m : Machine SourcePt) (own : Root → Prop)
    (p : SPos) (accs : List Access) : Prop :=
  ∀ a ∈ accs, own (m.standsFor a.place).root ∨
    ExternalAccess (m.standsFor a.place).root a
      (∃ u ∈ x.statementAccesses p, u.use.cell? = none ∧ u.Covers R i (m.asCell a))

theorem OperandTold.read {x R i m own p accs a} (h : OperandTold x R i m own p accs)
    (mem : a ∈ accs) (outside : ¬ own (m.standsFor a.place).root)
    (imm : (m.standsFor a.place).root.immutableB = true) : a.writes = false :=
  ((h a mem).resolve_left outside).read imm

theorem OperandTold.listed {x R i m own p accs a} (h : OperandTold x R i m own p accs)
    (mem : a ∈ accs) (outside : ¬ own (m.standsFor a.place).root)
    (writable : (m.standsFor a.place).root.immutableB = false) :
    ∃ u ∈ x.statementAccesses p, u.use.cell? = none ∧ u.Covers R i (m.asCell a) :=
  ((h a mem).resolve_left outside).listed writable

/-- Where strand `s` runs the row of a statement that accumulates a cell by an
operation next, or keeps a result over its value, each access that evaluates the
operand beside the cell's value is of storage of `y`'s own, an external immutable read or told of no cell. -/
def OperandCovers (c : SiteCode) (den : Denotes SitePlace) (m : Machine SourcePt) (y s : StrandId)
    (k : MemberKey) : Prop :=
  ∀ (q : SourcePt) (x : MemberCtx) (t atom : Tree) (st : Strand SourcePt) (f : Frame SourcePt)
      (fs : List (Frame SourcePt)) (pi : PosInfo) (s' : Store) (evs : List RowEvent) (ctl : Control Held),
    m.ownRow? y s = some q → c.ctxOf? m y = some x → x.stmt? q.pos = some t → atom ∈ x.operandsAt q.pos t →
    m.strand? s = some st → st.frames = f :: fs → posInfo x.f q.pos = some pi →
    execRow st.reach (c.operandRow q f.act pi atom) m.store [] = .ok s' evs ctl →
    OperandTold x (den k.origin k.site) k.index m (OwnRoot y) q.pos (RowEvent.accesses evs)

/-- Each access of a member's step, and each that evaluates an operand of an
accumulating statement, is one the reading tells of the statement
being executed, or of storage the member owns, or an external immutable read. `run` says it of an execution,
whose environment decides which sites are taken, so of members overlapped and in
order alike; `alone` of a member that runs alone from its launch, as
`ObligationsSound` runs it, and of each member it lies in.

Owners: #2345 for a member that is a call, #2144 for the others. -/
structure StatementsCovered (c : Started SiteCode) (env : Env)
    (den : Machine SourcePt → Frame SourcePt → PlaceReading SitePlace) : Prop where
  run : ∀ (y : StrandId) (k : MemberKey) (m m' : Machine SourcePt) (now : ExecutingStatements) (s : StrandId),
    ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) m now → ¬ Race m.trace →
    (y, k) ∈ m.members → stepBy c env m s = some m' →
    StatementCovers c.code (denotesAt c env den m') m m' y s k (now.next y m s) ∧
      OperandCovers c.code (denotesAt c env den m') m y s k
  alone : AfterRaceFree c env fun m => ∀ (y z : StrandId) (k j : MemberKey) (start : Machine SourcePt)
      (now : ExecutingStatements),
    MemberStart c env m y k start → (z, j) ∈ start.members → z <+: y →
    ExecutingRuns c env z (fun _ => True) (Machine.start c) (fun _ => none) start now →
    ∀ (n n' : Machine SourcePt) (at_ : ExecutingStatements), ExecutingRuns c env.solo z (· = y) start now n at_ →
      stepBy c env.solo n y = some n' →
      StatementCovers c.code (denotesAt c env den m) n n' z y j (at_.next z n y) ∧
        OperandCovers c.code (denotesAt c env den m) n z y j

/-! ## The coverage at one step -/

theorem FollowedRuns.reaches {X : Type} {c : Started SiteCode} {env : Env} {row : Machine SourcePt → StrandId → Option X}
    {who : StrandId → Prop} {m n : Machine SourcePt} {now at_ : StrandId → Option X}
    (run : FollowedRuns c env row who m now n at_) : Reaches c env m n := by
  induction run with
  | refl => exact .refl _
  | step s _ _ edge ih => exact ih.tail (s := .strand s) edge
  | host src _ _ edge ih => exact ih.tail (s := src) edge

/-- `P` holds of every step an execution takes from a machine whose trace has
no race. -/
def EveryStep (c : Started SiteCode) (env : Env) (P : Machine SourcePt → Machine SourcePt → StepSource → Prop) : Prop :=
  ∀ u m src, Reaches c env (Machine.start c) u → ¬ Race u.trace → stepAt c env u src = some m → P u m src

/-- `StatementsCovered` at the step of `src` from `u` to `m`: of the step
itself, and of the run alone of each member launched by `m`. -/
structure StatementsCoveredAt (c : Started SiteCode) (env : Env)
    (den : Machine SourcePt → Frame SourcePt → PlaceReading SitePlace) (u m : Machine SourcePt)
    (src : StepSource) : Prop where
  run : ∀ s, src = .strand s → ∀ (y : StrandId) (k : MemberKey) (now : ExecutingStatements),
    ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) u now → (y, k) ∈ u.members →
    StatementCovers c.code (denotesAt c env den m) u m y s k (now.next y u s) ∧
      OperandCovers c.code (denotesAt c env den m) u y s k
  alone : ∀ (y z : StrandId) (k j : MemberKey) (start : Machine SourcePt) (now : ExecutingStatements),
    MemberStart c env m y k start → (z, j) ∈ start.members → z <+: y →
    ExecutingRuns c env z (fun _ => True) (Machine.start c) (fun _ => none) start now →
    ∀ (n n' : Machine SourcePt) (at_ : ExecutingStatements), ExecutingRuns c env.solo z (· = y) start now n at_ →
      stepBy c env.solo n y = some n' →
      StatementCovers c.code (denotesAt c env den m) n n' z y j (at_.next z n y) ∧
        OperandCovers c.code (denotesAt c env den m) n z y j

/-- The coverage of every execution is that of each of its steps. -/
theorem statements_iff {c : Started SiteCode} {env : Env}
    {den : Machine SourcePt → Frame SourcePt → PlaceReading SitePlace} :
    StatementsCovered c env den ↔ EveryStep c env (StatementsCoveredAt c env den) := by
  constructor
  · intro all u m src reach free step
    refine ⟨?_, all.alone u m src reach free step⟩
    rintro s rfl y k now run member
    exact all.run y k u m now s run free member step
  · intro each
    refine ⟨?_, fun u m src reach free step => (each u m src reach free step).alone⟩
    intro y k u m now s run free member step
    exact (each u m (.strand s) run.reaches free step).run s rfl y k now run member

/-! ## A test of one step -/

/-- What a test reads a view's places by: each stands for the place `stands`
gives, and is found through no word. -/
def testReading (stands : SitePlace → Option Place) : Denotes SitePlace := fun _ _ =>
  { place := fun _ q x => stands q = some x, words := fun _ _ _ => False, found := fun _ _ _ _ => False }

/-- Check one access against the statement, using `stands` for each
listed place. Immutable reads need no listing. -/
def accessCoveredTest (c : SiteCode) (stands : SitePlace → Option Place) (m : Machine SourcePt) (y s : StrandId)
    (k : MemberKey) (pt : Option SourcePt) (a : Access) : Bool :=
  let p := m.standsFor a.place
  ownRootB y p.root ||
    (m.members.all fun (y', k') => !(k'.origin == k.origin && k'.site == k.site) || !ownRootB y' p.root) &&
      if p.root.immutableB then !a.writes else
      match c.ctxOf? m y, pt with
      | some x, some q => (c.tells x q).any fun u =>
          (u.use.cell?.isNone || u.use.byCall || m.atStatement y s && c.touches x.f q) && !u.own &&
            (!a.writes || u.use.writes) &&
            match u.place with
            | none => true
            | some r => (stands r).any (·.covers p)
      | _, _ => false

/-- Whether the accesses are as `OperandTold` asks. -/
def operandToldTest (x : MemberCtx) (stands : SitePlace → Option Place) (m : Machine SourcePt) (own : Root → Bool)
    (p : SPos) (accs : List Access) : Bool :=
  accs.all fun a => own (m.standsFor a.place).root ||
    if (m.standsFor a.place).root.immutableB then !a.writes else
    (x.statementAccesses p).any fun u =>
    u.use.cell?.isNone && !u.own && (!a.writes || u.use.writes) &&
      match u.place with
      | none => true
      | some r => (stands r).any (·.covers (m.standsFor a.place))

/-- Whether each access that evaluates the operand of an accumulating statement,
where strand `s` runs one's row next, is as `OperandCovers` asks. -/
def operandCoversTest (c : SiteCode) (stands : SitePlace → Option Place) (m : Machine SourcePt) (y s : StrandId) :
    Bool :=
  match m.ownRow? y s, c.ctxOf? m y, m.strand? s with
  | some q, some x, some st =>
    match x.stmt? q.pos, st.frames, posInfo x.f q.pos with
    | some t, f :: _, some pi =>
      (x.operandsAt q.pos t).all fun atom =>
        match execRow st.reach (c.operandRow q f.act pi atom) m.store [] with
        | .ok _ evs _ => operandToldTest x stands m (ownRootB y) q.pos (RowEvent.accesses evs)
        | .stuck _ => true
    | _, _, _ => true
  | _, _, _ => true

/-- The accesses the step from `m` to `m'` makes for member `y`. -/
def memberStepAccesses (m m' : Machine SourcePt) (y : StrandId) : List Access :=
  (List.range (m'.trace.size - m.trace.size)).filterMap fun j =>
    match m'.trace[m.trace.size + j]? with
    | some ⟨_, .access a, origin, _⟩ =>
      if y.isPrefixOf origin && !m'.objectReleaseAt (m.trace.size + j) then some a else none
    | _ => none

/-- Whether each of them passes `accessCoveredTest`. -/
def statementCoversTest (c : SiteCode) (stands : SitePlace → Option Place) (m m' : Machine SourcePt)
    (y s : StrandId) (k : MemberKey) (pt : Option SourcePt) : Bool :=
  (memberStepAccesses m m' y).all (accessCoveredTest c stands m y s k pt)

theorem mem_memberStepAccesses {m m' : Machine SourcePt} {y : StrandId} {i : Nat} {e : Event} {a : Access}
    (from_ : m.trace.size ≤ i) (there : m'.trace[i]? = some e) (kind : e.kind = .access a)
    (program : m'.objectReleaseAt i = false) (inside : y <+: e.origin) : a ∈ memberStepAccesses m m' y := by
  have below : i < m'.trace.size := (Array.getElem?_eq_some_iff.mp there).1
  have same : m.trace.size + (i - m.trace.size) = i := by omega
  refine List.mem_filterMap.mpr ⟨i - m.trace.size, List.mem_range.mpr (by omega), ?_⟩
  obtain ⟨strand, kind', origin, byHost⟩ := e
  cases kind
  have within : y.isPrefixOf origin = true := List.isPrefixOf_iff_prefix.mpr inside
  simp [same, there, within, program]

theorem accessCovered_of_test {c : SiteCode} {stands : SitePlace → Option Place} {m : Machine SourcePt}
    {y s : StrandId} {k : MemberKey} {pt : Option SourcePt} {a : Access}
    (ok : accessCoveredTest c stands m y s k pt a = true) :
    StatementAccessCovered c (testReading stands) m y s k pt a := by
  unfold accessCoveredTest at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with own | ⟨others, told⟩
  · exact .inl own
  · refine .inr ⟨?_, ?_⟩
    · intro y' k' member origin site
      have := List.all_eq_true.mp others (y', k') member
      simpa [origin, site, OwnRoot] using this
    · unfold ExternalAccess
      split
      · rename_i imm
        simpa [imm] using told
      rename_i writable
      rw [ite_eq_right writable] at told
      cases pt with
      | none => cases ctx : c.ctxOf? m y <;> simp [ctx] at told
      | some q =>
        cases ctx : c.ctxOf? m y with
        | none => simp [ctx] at told
        | some x =>
          simp only [ctx] at told
          obtain ⟨u, mem, fits⟩ := List.any_eq_true.mp told
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at fits
          refine ⟨x, q, rfl, rfl, u, mem, ?_, fits.1.1.2, ?_, ?_⟩
          · rcases fits.1.1.1 with (none_ | call) | here
            · exact .inl (Option.isNone_iff_eq_none.mp none_)
            · exact .inr (.inl call)
            · exact .inr (.inr here)
          · intro writes
            have writes : a.writes = true := writes
            rcases fits.1.2 with no | yes
            · rw [writes] at no
              cases no
            · exact yes
          · have place := fits.2
            cases named : u.place with
            | none => exact .inl rfl
            | some r =>
              simp only [named] at place
              obtain ⟨z, stands_, covers⟩ := (Option.any_eq_true _ _).mp place
              exact .inr (.inl ⟨r, z, rfl, stands_, covers⟩)

/-- A step whose test passes is covered, where the places stand as the test
reads them. -/
theorem statementCovers_of_test {c : SiteCode} {stands : SitePlace → Option Place} {m m' : Machine SourcePt}
    {y s : StrandId} {k : MemberKey} {pt : Option SourcePt} (h : statementCoversTest c stands m m' y s k pt = true) :
    StatementCovers c (testReading stands) m m' y s k pt := by
  intro i e a from_ there kind program inside
  exact accessCovered_of_test (List.all_eq_true.mp h a (mem_memberStepAccesses from_ there kind program inside))

theorem operandTold_of_test {x : MemberCtx} {stands : SitePlace → Option Place} {m : Machine SourcePt}
    {own : Root → Bool} {p : SPos} {accs : List Access} {R : PlaceReading SitePlace} {i : Nat}
    (reads : ∀ q z, stands q = some z → R i q z) (h : operandToldTest x stands m own p accs = true) :
    OperandTold x R i m (fun r => own r = true) p accs := by
  intro a mem
  have one := List.all_eq_true.mp h a mem
  simp only [Bool.or_eq_true] at one
  rcases one with mine | told
  · exact .inl mine
  · right
    unfold ExternalAccess
    split
    · rename_i imm
      simpa [imm] using told
    rename_i writable
    rw [ite_eq_right writable] at told
    obtain ⟨u, among, fits⟩ := List.any_eq_true.mp told
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at fits
    refine ⟨u, among, Option.isNone_iff_eq_none.mp fits.1.1.1, fits.1.1.2, fun writes => ?_, ?_⟩
    · rcases (Bool.or_eq_true _ _).mp fits.1.2 with no | yes
      · have writes : a.writes = true := writes
        rw [writes] at no
        cases no
      · exact yes
    have place := fits.2
    cases named : u.place with
    | none => exact .inl rfl
    | some r =>
      simp only [named] at place
      obtain ⟨z, stands_, covers⟩ := (Option.any_eq_true _ _).mp place
      exact .inr (.inl ⟨r, z, rfl, reads r z stands_, covers⟩)

/-- An operand whose test passes is covered, where the places stand as the test
reads them. -/
theorem operandCovers_of_test {c : SiteCode} {stands : SitePlace → Option Place} {m : Machine SourcePt}
    {y s : StrandId} {k : MemberKey} (h : operandCoversTest c stands m y s = true) :
    OperandCovers c (testReading stands) m y s k := by
  intro q x t atom st f fs pi s' evs ctl own ctx stmt among strand frames info row
  simp only [operandCoversTest, own, ctx, strand, stmt, frames, info] at h
  have one := List.all_eq_true.mp h atom among
  simp only [row] at one
  exact operandTold_of_test (fun _ _ h => h) one

end Kernel
