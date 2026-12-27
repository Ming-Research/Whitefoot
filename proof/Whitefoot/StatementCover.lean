import Whitefoot.SourceSites
import Whitefoot.ContextParts

/-!
# The accesses of a member, statement by statement (PAR-1, PAR-2)

A view lists the accesses of all of a member's statements (`MemberCtx.accesses`),
and so does not say which statement makes an access the machine makes.
`StatementsCovered` does: each access a member's step makes is of storage of the
member's own, or is covered by one that the reading tells of the statement being
executed (`SiteCode.tells`), as `FootAccess.Covers` compares the two. An access
of a member's copy of a cell counts as one of the cell (`Machine.asCell`), so the statement is the same whether the
site's permission is taken or not. What the reading tells of a cell is told of
the steps that can touch one: the row of a statement, but no step after it, and
the join of a site inside the member (`SiteCode.touches`). And what evaluates the
operand beside the old value of an accumulated cell is told apart from the
statement's accesses of that cell (`OperandCovers`), so the operand depends on no
cell.

The statement being executed is the one whose row the member's own strand of
execution ran last (`ExecutingRuns`). While a function that statement calls runs,
and while the strand owes the releases the statement left, the frame of the
member already stands at the point the member goes on from, so the machine alone
does not name it.

`StatementsCovered` is no theorem: it is the part of `MemberAccessesCovered` and
of `ObligationsSound` that #2185 has as its task for a member that is a call, and
#2144 for the others. `statementCovers_of_test` proves one step's cover from an
evaluated test.
-/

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

/-- The accesses told of the statement at a point of a member. The step that
launches a site inside the member reads the references its members name, and its
join combines what they accumulated, so those steps are of all the site's
statements. Of a point at which no statement of the member stands, as the one an
iteration returns from, nothing is told. -/
def SiteCode.tells (c : SiteCode) (x : MemberCtx) (pt : SourcePt) : List (FootAccess SitePlace) :=
  match c.launching? pt with
  | some s => ((x.member.positions x.f).filter fun p => s.regions.any (·.isPrefixOf p)).flatMap x.statementAccesses
  | none => if (x.member.positions x.f).contains pt.pos then x.statementAccesses pt.pos else []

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

/-- The point of member `y`'s own statements whose row strand `s` runs next, if
it runs one: the strand owes nothing first, and every frame above that of `y`
stands in a member of a site inside `y`, so none is of a function `y` calls. -/
def Machine.ownRow? (m : Machine SourcePt) (y s : StrandId) : Option SourcePt :=
  (m.strand? s).bind fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      let line := m.memberLine y s
      if y.isPrefixOf f.origin && line.any (·.act == (y, 0)) &&
          line.all (fun g => g.act == (y, 0) || g.point.inside.isSome) then some f.point
      else none
    | _, _, _ => none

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
def ExecutingStatements.after (now : ExecutingStatements) (y : StrandId) (m : Machine SourcePt) (s : StrandId) : ExecutingStatements := fun x =>
  if x = s ∨ (m.strand? x).isNone then now.next y m s else now x

/-- An execution by the strands `who`, or by the host, with the statement of
member `y` that each strand executes. -/
inductive ExecutingRuns (c : Started SiteCode) (env : Env) (y : StrandId) (who : StrandId → Prop) (m : Machine SourcePt)
    (now : ExecutingStatements) : Machine SourcePt → ExecutingStatements → Prop
  | refl : ExecutingRuns c env y who m now m now
  | step {n n' : Machine SourcePt} {at_ : ExecutingStatements} (s : StrandId) :
      ExecutingRuns c env y who m now n at_ → who s → stepBy c env n s = some n' →
      ExecutingRuns c env y who m now n' (at_.after y n s)
  | host {n n' : Machine SourcePt} {at_ : ExecutingStatements} (src : StepSource) :
      ExecutingRuns c env y who m now n at_ → (∀ s, src ≠ .strand s) → stepAt c env n src = some n' →
      ExecutingRuns c env y who m now n' at_

/-! ## The cover of a step -/

/-- The place an access is of: under a member's copy of a cell, the same place
under the cell [WAIT-2]. -/
def Machine.standsFor {P : Type} (m : Machine P) (p : Place) : Place :=
  match m.strands.findSome? fun st => st.redirect.find? fun e => e.2.covers p with
  | some (cell, copy) => cell.above (p.path.drop copy.path.length)
  | none => p

/-- An access as one of the place it is of (`Machine.standsFor`). -/
def Machine.asCell {P : Type} (m : Machine P) (a : Access) : Access := { a with place := m.standsFor a.place }

/-- Each access that the step of strand `s` from `m` to `m'` makes for member
`y`, which executes the statement at `pt`, is of storage of `y`'s own, or of
storage no member of the site owns, and then one told of the statement covers it
(`FootAccess.Covers`). One told of a cell covers it only in a step
that can touch a cell. -/
def StatementCovers (c : SiteCode) (den : Denotes SitePlace) (m m' : Machine SourcePt) (y s : StrandId)
    (k : MemberKey) (pt : Option SourcePt) : Prop :=
  ∀ (i : Nat) (e : Event) (a : Access), m.trace.size ≤ i → m'.trace[i]? = some e → e.kind = .access a →
    m'.objectReleaseAt i = false → y <+: e.origin →
    OwnRoot y (m.standsFor a.place).root ∨
      (∀ (y' : StrandId) (k' : MemberKey), (y', k') ∈ m.members → k'.origin = k.origin → k'.site = k.site →
        ¬ OwnRoot y' (m.standsFor a.place).root) ∧
      ∃ x q, c.ctxOf? m y = some x ∧ pt = some q ∧ ∃ u ∈ c.tells x q,
        (u.use.cell? = none ∨ m.atStatement y s = true ∧ c.touches x.f q = true) ∧
        u.Covers (den k.origin k.site) k.index (m.asCell a)

/-- The row of an operand, which goes to the value it evaluates to, as a member
runs it: each binding in the activation it belongs to (`MemberAt.row`). -/
def MemberAt.operand (w : MemberAt) (own : ActId) : Row Held → Row Held
  | .read p k => .read (w.place own p) fun h => w.operand own (k h)
  | .consume p k mark => .consume (w.place own p) (fun h => w.operand own (k h)) mark
  | .write p v n => .write (w.place own p) (w.held own v) (w.operand own n)
  | .claim p u k => .claim (w.place own p) (fun h => (u h).map (w.held own)) fun h => w.operand own (k h)
  | .outside why => .outside why
  | .finish c => .finish c

/-- The row that evaluates one atom of a statement alone, in the member `w`, as
the statement's row evaluates it among its operands. -/
def SiteCode.operandRow (c : SiteCode) (w : MemberAt) (act : ActId) (pi : PosInfo) (atom : Tree) : Row Held :=
  w.operand act (withAtom c.marking.base.params c.base.source act pi.scope pi.fuel atom fun h => .finish (.goto h))

/-- Where strand `s` runs the row of a statement that accumulates a cell by an
operation next, each access that evaluates the operand beside the old value is of
storage of `y`'s own, where a copy counts as its cell, or is covered by an access told
of the statement and of no cell. -/
def OperandCovers (c : SiteCode) (den : Denotes SitePlace) (m : Machine SourcePt) (y s : StrandId)
    (k : MemberKey) : Prop :=
  ∀ (q : SourcePt) (x : MemberCtx) (t : Tree) (z : MemberCtx.Accumulation) (r : String) (how : CellBy) (atom : Tree)
      (st : Strand SourcePt) (f : Frame SourcePt) (fs : List (Frame SourcePt)) (w : MemberAt) (pi : PosInfo)
      (s' : Store) (evs : List RowEvent) (ctl : Control Held),
    m.ownRow? y s = some q → c.ctxOf? m y = some x → x.stmt? q.pos = some t → x.accumulates q.pos t = some z →
    x.cellWriteAt q.pos t = some (r, how, some atom) → m.strand? s = some st → st.frames = f :: fs →
    q.caller = some (.member w) → posInfo x.f q.pos = some pi →
    execRow st.reach (c.operandRow w f.act pi atom) m.store [] = .ok s' evs ctl →
    ∀ a ∈ RowEvent.accesses evs, OwnRoot y (m.standsFor a.place).root ∨
      ∃ u ∈ x.statementAccesses q.pos, u.use.cell? = none ∧ u.Covers (den k.origin k.site) k.index (m.asCell a)

/-- Each access of a member's step, and each that evaluates an operand of an
accumulating statement, is one the reading tells of the statement
being executed, or of storage the member owns. `run` says it of an execution,
whose environment decides which sites are taken, so of members overlapped and in
order alike; `alone` of a member that runs alone from its launch, as
`ObligationsSound` runs it, and of each member it lies in.

Owners: #2185 for a member that is a call, #2144 for the others. -/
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

/-! ## A test of one step -/

/-- What a test reads a view's places by: each stands for the place `stands`
gives, and is found through no word. -/
def testReading (stands : SitePlace → Option Place) : Denotes SitePlace := fun _ _ =>
  { place := fun _ q x => stands q = some x, words := fun _ _ _ => False, found := fun _ _ _ _ => False }

/-- Whether an access is of the member's own storage or told of the statement at
a point, where a place of the view stands for the place `stands` gives. -/
def accessCoveredTest (c : SiteCode) (stands : SitePlace → Option Place) (m : Machine SourcePt) (y s : StrandId)
    (k : MemberKey) (pt : Option SourcePt) (a : Access) : Bool :=
  let p := m.standsFor a.place
  ownRootB y p.root ||
    (m.members.all fun (y', k') => !(k'.origin == k.origin && k'.site == k.site) || !ownRootB y' p.root) &&
      match c.ctxOf? m y, pt with
      | some x, some q => (c.tells x q).any fun u =>
          (u.use.cell?.isNone || m.atStatement y s && c.touches x.f q) && !u.own && (!a.writes || u.use.writes) &&
            match u.place with
            | none => true
            | some r => (stands r).any (·.covers p)
      | _, _ => false

/-- Whether each access that evaluates the operand of an accumulating statement,
where strand `s` runs one's row next, is as `OperandCovers` asks. -/
def operandCoversTest (c : SiteCode) (stands : SitePlace → Option Place) (m : Machine SourcePt) (y s : StrandId) :
    Bool :=
  match m.ownRow? y s, c.ctxOf? m y, m.strand? s with
  | some q, some x, some st =>
    match x.stmt? q.pos, st.frames, q.caller, posInfo x.f q.pos with
    | some t, f :: _, some (.member w), some pi =>
      match x.accumulates q.pos t, x.cellWriteAt q.pos t with
      | some _, some (_, _, some atom) =>
        match execRow st.reach (c.operandRow w f.act pi atom) m.store [] with
        | .ok _ evs _ => (RowEvent.accesses evs).all fun a =>
          let p := m.standsFor a.place
          ownRootB y p.root || (x.statementAccesses q.pos).any fun u => u.use.cell?.isNone && !u.own &&
            (!a.writes || u.use.writes) && match u.place with
            | none => true
            | some r => (stands r).any (·.covers p)
        | .stuck _ => true
      | _, _ => true
    | _, _, _, _ => true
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

/-- A step whose test passes is covered, where the places stand as the test
reads them. -/
theorem statementCovers_of_test {c : SiteCode} {stands : SitePlace → Option Place} {m m' : Machine SourcePt}
    {y s : StrandId} {k : MemberKey} {pt : Option SourcePt} (h : statementCoversTest c stands m m' y s k pt = true) :
    StatementCovers c (testReading stands) m m' y s k pt := by
  intro i e a from_ there kind program inside
  have ok := List.all_eq_true.mp h a (mem_memberStepAccesses from_ there kind program inside)
  unfold accessCoveredTest at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with own | ⟨others, told⟩
  · exact .inl own
  · refine .inr ⟨?_, ?_⟩
    · intro y' k' member origin site
      have := List.all_eq_true.mp others (y', k') member
      simpa [origin, site, OwnRoot] using this
    · cases pt with
      | none => cases ctx : c.ctxOf? m y <;> simp [ctx] at told
      | some q =>
        cases ctx : c.ctxOf? m y with
        | none => simp [ctx] at told
        | some x =>
          simp only [ctx] at told
          obtain ⟨u, mem, fits⟩ := List.any_eq_true.mp told
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at fits
          refine ⟨x, q, rfl, rfl, u, mem, ?_, fits.1.1.2, ?_, ?_⟩
          · rcases fits.1.1.1 with none_ | here
            · exact .inl (Option.isNone_iff_eq_none.mp none_)
            · exact .inr here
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

/-- An operand whose test passes is covered, where the places stand as the test
reads them. -/
theorem operandCovers_of_test {c : SiteCode} {stands : SitePlace → Option Place} {m : Machine SourcePt}
    {y s : StrandId} {k : MemberKey} (h : operandCoversTest c stands m y s = true) :
    OperandCovers c (testReading stands) m y s k := by
  intro q x t z r how atom st f fs w pi s' evs ctl own ctx stmt acc wrote strand frames caller info row a mem
  simp only [operandCoversTest, own, ctx, strand, stmt, frames, caller, info, acc, wrote, row] at h
  have one := List.all_eq_true.mp h a mem
  simp only [Bool.or_eq_true] at one
  rcases one with mine | told
  · exact .inl mine
  · obtain ⟨u, among, fits⟩ := List.any_eq_true.mp told
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at fits
    refine .inr ⟨u, among, Option.isNone_iff_eq_none.mp fits.1.1.1, fits.1.1.2, fun writes => ?_, ?_⟩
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
      exact .inr (.inl ⟨r, z, rfl, stands_, covers⟩)

end Kernel
