module

public import Whitefoot.CallProof.WriteDeclarations
public import Whitefoot.CallProof.WriteOccurrences

/-! # Which statement's execution made a write [PAR-1, PAR-4, EFF-5, GIVE-1]

A member's footprint lists a write for a statement. The declarations
here tie one indexed access of a run, its turn, ordinal and strand, to the
run of that statement in the member's own activation.

* The statement's own row makes it, or the control its row ends with.
* A callee makes it while the call the statement issued is open, through
  a reference the call passed for the declared parameter.
* The return of that callee writes the result where the call directed it.
* The join of a nested site reduces into a cell. The site accumulates it
  by an assignment or by a call which passes a reference to it, and
  neither runs at that turn. The evidence names the launch, the cell and
  the position of that statement in a member of the site. It says nothing
  about whether the statement ran.

A statement at another position that writes the same root has none of
these for the same access. -/

@[expose] public section


namespace Kernel.CallProof

variable {c : Started SiteCode} {ms : Nat → Machine SourcePt} {g : Frame SourcePt}

/-- An activation in which a statement of the member that `g` launches is
evaluated: the launching one for a member that is a call, or one of a frame
that stands in a member of the same outermost site. -/
inductive ReadsIn (ms : Nat → Machine SourcePt) (g : Frame SourcePt) : ActId → Prop
  | launching : ReadsIn ms g g.act
  | member {i : Nat} {s : StrandId} {x : Strand SourcePt} {f : Frame SourcePt} {w : MemberAt}
      (look : (ms i).strand? s = some x) (mem : f ∈ x.frames) (inside : f.point.inside = some w)
      (base : w.base = reaching g.point.inside g.act) : ReadsIn ms g f.act

/-- The frame stands at a statement of the member's function, evaluated for
the member. A callee's frame has no caller of a site, and a member that a
callee launches has that callee's activation as its base. -/
structure RunsAt (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String) (pos : SPos)
    (f : Frame SourcePt) : Prop where
  fn : f.point.fn = fn
  pos : f.point.pos = pos
  role : (∃ a, f.point.caller = some (.call a) ∧ ReadsIn ms g a) ∨
    ∃ w, f.point.inside = some w ∧ w.base = reaching g.point.inside g.act

/-- In turn `i` strand `s` runs a row of the statement, which ends with the
control. -/
structure Issues (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (i : Nat) (s : StrandId) (x : Strand SourcePt) (f : Frame SourcePt)
    (rest : List (Frame SourcePt)) (evs : List RowEvent) (ctl : Control SourcePt) : Prop where
  at_ : RunsAt ms g fn pos f
  look : (ms i).strand? s = some x
  ran : ∃ store, StepUses.Ran c (ms i) x f rest store evs ctl

/-- From after turn `i` through turn `u` the strand keeps the frame of the
call below at least one frame of the callee's. -/
def CallOpen (ms : Nat → Machine SourcePt) (i u : Nat) (s : StrandId) (f : Frame SourcePt)
    (resume : SourcePt) (rest : List (Frame SourcePt)) : Prop :=
  ∀ t, i < t → t ≤ u → ∃ x top, (ms t).strand? s = some x ∧ top ≠ [] ∧
    x.frames = top ++ { f with point := resume } :: rest

/-- Access `m` of turn `u` is one the callee's last return makes, after
those of its row. -/
def Delivers (c : Started SiteCode) (ms : Nat → Machine SourcePt) (u m : Nat) (s : StrandId)
    (caller : Frame SourcePt) (rest : List (Frame SourcePt)) : Prop :=
  ∃ x h store evs vs, (ms u).strand? s = some x ∧
    StepUses.Ran c (ms u) x h (caller :: rest) store evs (.ret vs) ∧ (RowEvent.accesses evs).length ≤ m

/-- The access is made while the call which the statement issued is open: by
the calling strand, or by one begun since below it. `args` are the actual
values the call passed. -/
structure MadeInside (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (args : List (String × Held)) : Prop where
  call : ∃ (i : Nat) (s : StrandId) (x : Strand SourcePt) (f : Frame SourcePt)
    (rest : List (Frame SourcePt)) (evs : List RowEvent) (entry : SourcePt) (dests : List Place)
    (resume : SourcePt),
    i < u ∧ Issues c ms g fn pos i s x f rest evs (.call entry args dests resume) ∧
    CallOpen ms i u s f resume rest ∧
    (z = s ∨ (s <+: z ∧ z ≠ s ∧ (ms (i + 1)).strand? z = none)) ∧
    ¬ (z = s ∧ Delivers c ms u m s { f with point := resume } rest)

/-- The write is through the reference the call passed for a parameter. -/
def Through (ms : Nat → Machine SourcePt) (u : Nat) (z : StrandId) (b : Access) (param : String)
    (args : List (String × Held)) : Prop :=
  ∃ X held places q logical, (ms u).strand? z = some X ∧ args.lookup param = some held ∧
    held.targets = some places ∧ q ∈ places ∧ q.covers logical = true ∧ b.place = X.reached logical

/-- The statement writes its own target, binding or result: its row does,
the control its row ends with does, or the callee's return does at the
destination the call named. -/
inductive MadeOwn (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) : Prop
  | row {x : Strand SourcePt} {f : Frame SourcePt} {rest : List (Frame SourcePt)} {evs : List RowEvent}
      {ctl : Control SourcePt} (issued : Issues c ms g fn pos u z x f rest evs ctl)
      (listed : (RowEvent.accesses evs)[m]? = some b)
  | control {x : Strand SourcePt} {f : Frame SourcePt} {rest : List (Frame SourcePt)} {evs : List RowEvent}
      {ctl : Control SourcePt} (issued : Issues c ms g fn pos u z x f rest evs ctl)
      (after : (RowEvent.accesses evs).length ≤ m) {q : Place}
      (named : q ∈ ctl.ownPlaces ∨ ∃ hostFn vs waits targets next, ctl = .host hostFn vs waits q targets next)
      (place : b.place = x.reached q)
  | returned {i : Nat} {x X : Strand SourcePt} {f h : Frame SourcePt} {rest : List (Frame SourcePt)}
      {evs evs' : List RowEvent} {entry : SourcePt} {args : List (String × Held)} {dests : List Place}
      {resume : SourcePt} {store : Store} {vs : List Owned} {q : Place} (after : i < u)
      (issued : Issues c ms g fn pos i z x f rest evs (.call entry args dests resume))
      (open_ : CallOpen ms i u z f resume rest) (look : (ms u).strand? z = some X)
      (ran : StepUses.Ran c (ms u) X h ({ f with point := resume } :: rest) store evs' (.ret vs))
      (late : (RowEvent.accesses evs').length ≤ m)
      (dest : dests[m - (RowEvent.accesses evs').length]? = some q) (place : b.place = X.reached q)

/-- What the execution shows of a write the footprint lists in a way. The
two agree on the parameter through which a callee writes. -/
def Performed (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) : WriteManner → Prop
  | .own => MadeOwn c ms g fn pos u m z b
  | .consumed => b.kind = .consume ∧ ∃ x f rest evs ctl, Issues c ms g fn pos u z x f rest evs ctl ∧
      (RowEvent.accesses evs)[m]? = some b
  | .passed param => (∃ args, MadeInside c ms g fn pos u m z args ∧ Through ms u z b param args) ∨
      ∃ x f rest evs hostFn vs dest targets next q, Issues c ms g fn pos u z x f rest evs
          (.host hostFn vs false dest targets next) ∧ (RowEvent.accesses evs).length ≤ m ∧
        q ∈ targets ∧ b.place = x.reached q
  | .inside => ∃ args, MadeInside c ms g fn pos u m z args

/-- The access is the reduction of a cell at the join of a nested site of
the member. `root` is the binding the cell stands for, and `pos` a position
in a member of that site. From the launch to the access the strand waits
for the members it launched there. -/
structure Reduced (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u : Nat) (z : StrandId) (b : Access) (root : String) : Prop where
  join : ∃ (i : Nat) (first : SPos) (x X : Strand SourcePt) (f : Frame SourcePt)
    (rest : List (Frame SourcePt)) (evs : List RowEvent) (members : List (SourcePt × List (String × Held)))
    (cells now : List Cell) (next : SourcePt) (ids : List StrandId) (site : SourceSite) (h : SourceFn)
    (part : CellPart) (cell : SiteCell),
    i < u ∧ Issues c ms g fn first i z x f rest evs (.overlap members cells next) ∧
    c.code.siteAt f.point = some site ∧ c.code.base.source.fn? site.fn = some h ∧
    (∃ solo ∈ site.solo, pos ∈ solo.positions h) ∧
    (∀ t, i < t → t ≤ u → ∃ y held, (ms t).strand? z = some y ∧ y.mode = .joining ids held next) ∧
    (ms u).strand? z = some X ∧ X.pending = [] ∧ X.mode = .joining ids now next ∧
    part ∈ joinedParts (ms u).store (ids.map fun k => (k, 0)) 0 now ∧ b.place = X.reached part.cell ∧
    (site.cells c.code.base.params c.code.base.source)[part.index]? = some cell ∧ cell.root = root

/-- The write is the run of the statement, or a reduction into the cell its
target names or the reference its call passes refers to. A reduction says
nothing about a run of that assignment or call. -/
def WroteAt (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (ctx : MemberCtx)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) (how : WriteManner) (q : Option ResolvedPlace) : Prop :=
  Performed c ms g ctx.f.name pos u m z b how ∨
    ∃ r root, (how = .own ∨ ∃ param, how = .passed param) ∧ q = some r ∧ r.place.root = .binding root ∧
      Reduced c ms g ctx.f.name pos u z b root

/-- The write installs the binding of the statement at `pos`: the statement
does it itself, or a delivery inside its value does. -/
def InstalledAt (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (ctx : MemberCtx)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) : Prop :=
  MadeOwn c ms g ctx.f.name pos u m z b ∨
    ∃ give x, enclosingInit ctx.f.body give = some (pos, x) ∧ MadeOwn c ms g ctx.f.name give u m z b

section
variable {env : Env} {u m : Nat} {z : StrandId} {a : ActId} {b : Access} {fn : String} {pos : SPos}

/-- An access below the count of the row's is the row's at that ordinal. -/
theorem MadeAt.of_row (made : MadeAt ms u m z a b) (reach : Reaches c env (Machine.start c) (ms u))
    (step : stepBy c env (ms u) z = some (ms (u + 1))) {x : Strand SourcePt} {f : Frame SourcePt}
    {rest : List (Frame SourcePt)} {evs : List RowEvent} {ctl : Control SourcePt}
    (issued : Issues c ms g fn pos u z x f rest evs ctl) (lt : m < (RowEvent.accesses evs).length) :
    MadeOwn c ms g fn pos u m z b := by
  obtain ⟨store, ran⟩ := issued.ran
  have here := row_listed reach step issued.look ran (List.getElem?_eq_getElem lt)
  have bare := reached_bare reach
  rw [rowStamp_bare c (Machine.bare_members bare) store (Machine.bare_strand bare issued.look) f rest ctl] at here
  have same : (RowEvent.accesses evs)[m] = b := by
    simpa [WindowStamp.access] using congrArg Prod.snd (Option.some.inj (here.symm.trans made.listed))
  exact .row issued (by rw [List.getElem?_eq_getElem lt, same])

/-- A returned result is written at the destination that stands at its place
among those the statement's call named. -/
theorem MadeAt.of_return (made : MadeAt ms u m z a b) (reach : Reaches c env (Machine.start c) (ms u))
    (step : stepBy c env (ms u) z = some (ms (u + 1))) {i : Nat} (after : i < u)
    {x X : Strand SourcePt} {f h : Frame SourcePt} {rest : List (Frame SourcePt)}
    {evs evs' : List RowEvent} {entry : SourcePt} {args : List (String × Held)} {dests : List Place}
    {resume : SourcePt} {store : Store} {vs : List Owned}
    (issued : Issues c ms g fn pos i z x f rest evs (.call entry args dests resume))
    (open_ : CallOpen ms i u z f resume rest) (look : (ms u).strand? z = some X)
    (ran : StepUses.Ran c (ms u) X h ({ f with point := resume } :: rest) store evs' (.ret vs))
    (kept : h.dests = dests) (late : (RowEvent.accesses evs').length ≤ m) :
    MadeOwn c ms g fn pos u m z b := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨stamp, windows, n, es, control, done⟩ := ReplaySteps.rowNextOfWith step look ran.owes ran.mode ran.frames ran.row
  have listed := made.listed
  rw [done] at listed
  have lists := StepUses.stamped_lists recs X.id store evs' stamp
  have record : ((ms u).afterStampedRow X.id store evs' stamp).record = true := by
    rw [Machine.afterStampedRow_eq, Machine.noteClaims_record, Machine.emit_record]
    exact recs
  obtain ⟨q, _, dest, _, rfl⟩ := return_destination_at (m := ms u)
    (u := (ms u).afterStampedRow X.id store evs' stamp) (n := n) lists record control late listed
  rw [kept] at dest
  exact .returned after issued open_ look ran late dest rfl

/-- Two accounts of the row a strand runs in a turn are one. -/
theorem ran_same {m : Machine SourcePt} {x : Strand SourcePt} {f f' : Frame SourcePt}
    {rest rest' : List (Frame SourcePt)} {store store' : Store} {evs evs' : List RowEvent}
    {ctl ctl' : Control SourcePt} (one : StepUses.Ran c m x f rest store evs ctl)
    (other : StepUses.Ran c m x f' rest' store' evs' ctl') : f = f' ∧ rest = rest' ∧ evs = evs' ∧ ctl = ctl' := by
  obtain ⟨rfl, rfl⟩ := List.cons.inj (one.frames.symm.trans other.frames)
  obtain ⟨_, same, stop⟩ := RowResult.ok.inj (one.row.symm.trans other.row)
  exact ⟨rfl, rfl, same, stop⟩

/-- An access of a callee's row is the own write of no statement of the
member, at whatever position and whichever root that statement writes. An
assignment beside the call therefore cannot account for it. -/
theorem callee_row_not_own {x : Strand SourcePt} {h : Frame SourcePt} {rest : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} (look : (ms u).strand? z = some x)
    (ran : StepUses.Ran c (ms u) x h rest store evs ctl) (callee : h.point.caller = none)
    (lt : m < (RowEvent.accesses evs).length) (fn : String) (pos : SPos) : ¬ MadeOwn c ms g fn pos u m z b := by
  have none_ : ∀ {x' f rest' evs' ctl'}, Issues c ms g fn pos u z x' f rest' evs' ctl' → False := by
    intro x' f rest' evs' ctl' issued
    obtain ⟨_, other⟩ := issued.ran
    cases Option.some.inj (look.symm.trans issued.look)
    obtain ⟨rfl, _⟩ := ran_same ran other
    rcases issued.at_.role with ⟨_, some_, _⟩ | ⟨_, inside, _⟩
    · cases callee.symm.trans some_
    · simp [SourcePt.inside, callee] at inside
  rintro (⟨issued, _⟩ | ⟨issued, _, _, _⟩ | ⟨_, _, _, at_, other, late, _, _⟩)
  · exact none_ issued
  · exact none_ issued
  · cases Option.some.inj (look.symm.trans at_)
    obtain ⟨_, _, rfl, _⟩ := ran_same ran other
    omega

/-- A write of a strand that joins a nested site is one of its reductions,
or the result of a context the join waits for. The index of the part is
that of the cell in the site's list. -/
theorem reduced_of_cause {X : Strand SourcePt} {ids : List StrandId} {cells : List Cell} {next : SourcePt}
    (why : Cause c (ms u) X m b) (owes : X.pending = []) (mode : X.mode = .joining ids cells next)
    (write : b.writes = true) :
    (∃ part ∈ joinedParts (ms u).store (ids.map fun k => (k, 0)) 0 cells, b.place = X.reached part.cell) ∨
      ∃ i ∈ ids, ∃ y d, (ms u).strand? i = some y ∧ y.resultTo = some d ∧ b.place = X.reached d := by
  cases why with
  | row ran _ => cases ran.mode.symm.trans mode
  | control ran _ _ => cases ran.mode.symm.trans mode
  | late made =>
    cases made with
    | release has => cases has.symm.trans owes
    | emptied has _ => cases has.symm.trans owes
    | given has => cases has.symm.trans owes
    | copied => simp [Access.writes] at write
    | reduced _ at_ mem here _ =>
      cases at_.symm.trans mode
      exact .inl ⟨_, mem, here⟩
    | joined _ at_ mem look to _ =>
      cases at_.symm.trans mode
      exact .inr ⟨_, mem, _, _, look, to, rfl⟩
    | word _ at_ _ => cases at_.symm.trans mode
    | test _ at_ _ _ _ => cases at_.symm.trans mode
    | resumed _ at_ _ => cases at_.symm.trans mode
    | produced at_ _ _ => cases at_.symm.trans mode

end

#print axioms MadeAt.of_row
#print axioms MadeAt.of_return
#print axioms callee_row_not_own
#print axioms reduced_of_cause

end Kernel.CallProof
