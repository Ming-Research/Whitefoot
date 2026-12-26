import Whitefoot.SourceSites
import Whitefoot.ContextParts

/-!
# The accesses of a member, statement by statement (PAR-1, PAR-2)

A view lists the accesses of all of a member's statements (`MemberCtx.accesses`),
and so does not say which statement makes an access the machine makes.
`StatementsCovered` does: each access a member's step makes is of storage of the
member's own, or is covered by one that the reading tells of the statement being
executed (`SiteCode.tells`). An access of a member's copy of a cell counts as
one of the cell (`Machine.standsFor`), so the statement is the same whether the
site's permission is taken or not.

The statement being executed is the one whose row the member's own strand of
execution ran last (`ExecutingRuns`). While a function that statement calls runs,
and while the strand owes the releases the statement left, the frame of the
member already stands at the point the member goes on from, so the machine alone
does not name it.

`StatementsCovered` is no theorem: it is the part of `MemberAccessesCovered` and
of `ObligationsSound` that #1920 has as its task for a member that is a call, and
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
          MemberCtx.of c.base.params c.base.source f s.outer m ((s.cells c.base.params c.base.source).map (·.root))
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

/-- The point whose row strand `s` runs next, where it is one of the statements
of activation `a`, which member `y` or a function it calls began: the strand owes
nothing first, and every frame above that of `a` stands in a member of a site
inside it, so none is of a function `a` calls. The member's own activation,
whose statements are the member's, is the one meant where none is given. -/
def Machine.ownRow? (m : Machine SourcePt) (y s : StrandId) (a : ActId := (y, 0)) : Option SourcePt :=
  (m.strand? s).bind fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      let line := m.memberLine y s
      if y.isPrefixOf f.origin && line.any (·.act == a) &&
          (line.takeWhile (·.act != a)).all (·.point.inside.isSome) then some f.point
      else none
    | _, _, _ => none

/-- What each strand executes, after a step of strand `s` that was of `next`: a
strand the step started executes the same. -/
def stillExecuting {X : Type} (now : StrandId → Option X) (next : Option X) (m : Machine SourcePt) (s : StrandId) :
    StrandId → Option X := fun x =>
  if x = s ∨ (m.strand? x).isNone then next else now x

/-- The statement of member `y` each strand executes, by the point of its row. -/
abbrev Executing := StrandId → Option SourcePt

/-- The statement strand `s` executes in its next step: that of the row it runs,
or the one it has not finished. -/
def Executing.next (now : Executing) (y : StrandId) (m : Machine SourcePt) (s : StrandId) : Option SourcePt :=
  (m.ownRow? y s).or (now s)

/-- After that step, a strand the step started executes the same statement. -/
def Executing.after (now : Executing) (y : StrandId) (m : Machine SourcePt) (s : StrandId) : Executing :=
  stillExecuting now (now.next y m s) m s

/-- An execution by the strands `who`, or by the host, with what each strand
executes: what `row` says of the row a strand runs, until it runs another. -/
inductive FollowedRuns {X : Type} (c : SiteCode) (env : Env) (row : Machine SourcePt → StrandId → Option X)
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
abbrev ExecutingRuns (c : SiteCode) (env : Env) (y : StrandId) (who : StrandId → Prop) (m : Machine SourcePt)
    (now : Executing) : Machine SourcePt → Executing → Prop :=
  FollowedRuns c env (fun n s => n.ownRow? y s) who m now

/-! ## The cover of a step -/

/-- The place an access is of: under a member's copy of a cell, the same place
under the cell [WAIT-2]. -/
def Machine.standsFor {P : Type} (m : Machine P) (p : Place) : Place :=
  match m.strands.findSome? fun st => st.redirect.find? fun e => e.2.covers p with
  | some (cell, copy) => ⟨cell.root, cell.path ++ p.path.drop copy.path.length⟩
  | none => p

/-- Each access that the step from `m` to `m'` makes for member `y`, which
executes the statement at `pt`, is of storage of `y`'s own, or of storage no
member of the site owns, and then one told of the statement covers it as
`AccessCovered` compares them. -/
def StatementCovers (c : SiteCode) (den : Denotes SitePlace) (m m' : Machine SourcePt) (y : StrandId)
    (k : MemberKey) (pt : Option SourcePt) : Prop :=
  ∀ (i : Nat) (e : Event) (a : Access), m.trace.size ≤ i → m'.trace[i]? = some e → e.kind = .access a →
    m'.objectReleaseAt i = false → y <+: e.origin →
    OwnRoot y (m.standsFor a.place).root ∨
      (∀ (y' : StrandId) (k' : MemberKey), (y', k') ∈ m.members → k'.origin = k.origin → k'.site = k.site →
        ¬ OwnRoot y' (m.standsFor a.place).root) ∧
      ∃ x q, c.ctxOf? m y = some x ∧ pt = some q ∧ ∃ u ∈ c.tells x q,
        u.own = false ∧ (a.writes = true → u.use.writes = true) ∧
        (u.place = none ∨ ∃ r z, u.place = some r ∧ den k.origin k.site k.index r z ∧
          z.covers (m.standsFor a.place) = true)

/-- Each access of a member's step is one the reading tells of the statement
being executed, or of storage the member owns. `run` says it of an execution,
whose environment decides which sites are taken, so of members overlapped and in
order alike; `alone` of a member that runs alone from its launch, as
`ObligationsSound` runs it, and of each member it lies in.

Owners: #1920 for a member that is a call, #2144 for the others. -/
structure StatementsCovered (c : SiteCode) (env : Env)
    (den : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Place → Prop) : Prop where
  run : ∀ (y : StrandId) (k : MemberKey) (m m' : Machine SourcePt) (now : Executing) (s : StrandId),
    ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) m now → ¬ Race m.trace →
    (y, k) ∈ m.members → stepBy c env m s = some m' →
    StatementCovers c (denotesAt c env den m') m m' y k (now.next y m s)
  alone : AfterRaceFree c env fun m => ∀ (y z : StrandId) (k j : MemberKey) (start : Machine SourcePt)
      (now : Executing),
    MemberStart c env m y k start → (z, j) ∈ start.members → z <+: y →
    ExecutingRuns c env z (fun _ => True) (Machine.start c) (fun _ => none) start now →
    ∀ (n n' : Machine SourcePt) (at_ : Executing), ExecutingRuns c env.solo z (· = y) start now n at_ →
      stepBy c env.solo n y = some n' →
      StatementCovers c (denotesAt c env den m) n n' z j (at_.next z n y)

/-! ## A test of one step -/

/-- Whether an access is of the member's own storage or told of the statement at
a point, where a place of the view stands for the place `stands` gives. -/
def accessCoveredTest (c : SiteCode) (stands : SitePlace → Option Place) (m : Machine SourcePt) (y : StrandId)
    (k : MemberKey) (pt : Option SourcePt) (a : Access) : Bool :=
  let p := m.standsFor a.place
  ownRootB y p.root ||
    (m.members.all fun (y', k') => !(k'.origin == k.origin && k'.site == k.site) || !ownRootB y' p.root) &&
      match c.ctxOf? m y, pt with
      | some x, some q => (c.tells x q).any fun u => !u.own && (!a.writes || u.use.writes) &&
          match u.place with
          | none => true
          | some r => (stands r).any (·.covers p)
      | _, _ => false

/-- The accesses the step from `m` to `m'` makes for member `y`. -/
def stepAccesses (m m' : Machine SourcePt) (y : StrandId) : List Access :=
  (List.range (m'.trace.size - m.trace.size)).filterMap fun j =>
    match m'.trace[m.trace.size + j]? with
    | some ⟨_, .access a, origin, _⟩ =>
      if y.isPrefixOf origin && !m'.objectReleaseAt (m.trace.size + j) then some a else none
    | _ => none

/-- Whether each of them passes `accessCoveredTest`. -/
def statementCoversTest (c : SiteCode) (stands : SitePlace → Option Place) (m m' : Machine SourcePt)
    (y : StrandId) (k : MemberKey) (pt : Option SourcePt) : Bool :=
  (stepAccesses m m' y).all (accessCoveredTest c stands m y k pt)

theorem mem_stepAccesses {m m' : Machine SourcePt} {y : StrandId} {i : Nat} {e : Event} {a : Access}
    (from_ : m.trace.size ≤ i) (there : m'.trace[i]? = some e) (kind : e.kind = .access a)
    (program : m'.objectReleaseAt i = false) (inside : y <+: e.origin) : a ∈ stepAccesses m m' y := by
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
    {y : StrandId} {k : MemberKey} {pt : Option SourcePt} (h : statementCoversTest c stands m m' y k pt = true) :
    StatementCovers c (fun _ _ _ q x => stands q = some x) m m' y k pt := by
  intro i e a from_ there kind program inside
  have ok := List.all_eq_true.mp h a (mem_stepAccesses from_ there kind program inside)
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
          refine ⟨x, q, rfl, rfl, u, mem, fits.1.1, ?_, ?_⟩
          · intro writes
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
              exact .inr ⟨r, z, rfl, stands_, covers⟩

end Kernel
