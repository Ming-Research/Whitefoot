module

public import Whitefoot.CallProof.CopyReadings
public import Whitefoot.CallProof.WriteJoint
public import Whitefoot.ConcurrencyProof.JoinWrites

/-! # The statement that made a member's outside write [PAR-1, PAR-4]

`MemberLaunch.produced` splits the cause of one access of a member. It is
one of the row the strand ran, of the control the row ended with, of the
return of a callee to the place its call named, of a callee while the call
is open, or a reduction at the join of a nested site. A record of a member
excludes every other cause.

`MemberFrames` holds what this takes of an execution: the statement each
running frame of the member serves, the site each joining strand waits for,
and the releases a strand owes. What it takes of the source is in
`StatementReadings` (`WriteInputs.lean`). -/

@[expose] public section


namespace Kernel.CallProof

open ReplaySides (Adds Still bindEvents_still)

/-! ## Controls with no access of their own -/

/-- A call, a start and a host call that waits write their destinations in a
later step. -/
def Quiet {P : Type} (ctl : Control P) : Prop :=
  (∃ entry args dests resume, ctl = .call entry args dests resume) ∨
    (∃ entry args dest next walk, ctl = .start entry args dest next walk) ∨
    ∃ fn args dest writes next, ctl = .host fn args true dest writes next

section
variable {P : Type} {m n : Machine P} {st x : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff es : List Effect} {env : Env} {s : StrandId} {k : Nat} {a : Access}

theorem quiet_control_adds (quiet : Quiet ctl) (step : applyControl env m st f fs ctl accs eff = .next n es) :
    Adds (Among fun _ => False) m n := by
  have h := Adds.refl (R := Among fun _ => False) m
  have still : ∀ k, Still k → Among (fun _ => False) k := fun _ => .still
  have binds : ∀ act args, ∀ k ∈ bindEvents act args, Among (fun _ => False) k :=
    fun act args k hk => still k (bindEvents_still act args k hk)
  rcases quiet with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · simp only [applyControl] at step
    cases step
    exact (((h.store _).emit (binds _ _)).counts _ _).set _
  · simp only [applyControl] at step
    cases step
    refine Adds.set (Adds.emit (Adds.counts ?_ _ _) fun k hk => ?_) _
    · exact Adds.same h rfl
    rcases List.mem_cons.mp hk with rfl | hk
    · exact still _ ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
    · exact binds _ _ k hk
  · simp only [applyControl, ↓reduceIte] at step
    split at step
    · cases step
    · cases step
      exact Adds.set (Adds.emit (Adds.counts h _ _) fun k hk => by
        rw [List.mem_singleton.mp hk]
        exact fun _ e => nomatch e) _

variable {C : Type} [Code C P] {c : C}

/-- A step whose row ends with such a control has the accesses of the row
only. -/
theorem quiet_excludes (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some n)
    (look : m.strand? s = some x) {store : Store} {evs : List RowEvent}
    (ran : StepUses.Ran c m x f fs store evs ctl) (quiet : Quiet ctl)
    (late : (RowEvent.accesses evs).length ≤ k) (here : (stepAccesses m n)[k]? = some (s, a)) : False := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨m₂, es, control, done⟩ := ReplaySteps.rowNextOf step look ran.owes ran.mode ran.frames ran.row
  let stamp := rowStamp c m store x f fs ctl
  obtain ⟨es₁, tr₁, kinds⟩ := StepUses.stamped_lists recs x.id store evs stamp
  obtain ⟨es₂, tr₂, silent⟩ := quiet_control_adds quiet control
  have tr : n.trace.toList = m.trace.toList ++ (es₁ ++ es₂) := by
    rw [done]
    show m₂.trace.toList = _
    rw [tr₂, tr₁, List.append_assoc]
  have first : accessesOf es₁ = (RowEvent.accesses evs).map stamp.access := by
    unfold accessesOf
    rw [← accesses_row, ← kinds, List.filterMap_map]
    rfl
  have last : accessesOf es₂ = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun e mem => ?_
    cases found : e.kind with
    | access b => exact (silent e mem b found).elim
    | _ => rfl
  have at_ := (access_at tr here).1
  have split : accessesOf (es₁ ++ es₂) = accessesOf es₁ ++ accessesOf es₂ := List.filterMap_append
  rw [split, first, last, List.append_nil, List.getElem?_eq_none (by rw [List.length_map]; exact late)] at at_
  cases at_

/-- A strand that runs its frames is stepped by itself, not by the host. -/
theorem own_step {src : StepSource} (step : stepAt c env m src = some n) (live : src ≠ .terminate)
    (who : src.concerns = s) (look : m.strand? s = some x) (mode : x.mode = .run) :
    stepBy c env m s = some n := by
  cases src with
  | terminate => exact (live rfl).elim
  | strand z =>
    cases who
    exact step
  | host z =>
    cases who
    simp only [stepAt] at step
    split at step
    · unfold produceStep at step
      rw [show m.strand? z = some x from look] at step
      dsimp only at step
      split at step
      · rename_i mode'
        cases mode.symm.trans mode'
      · cases step
    · cases step

end

/-! ## What the frames and the joins of a member show -/

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {g : Frame SourcePt}
  {p j d t n u m : Nat} {y s z : StrandId} {k : MemberKey} {a b : Access} {x v : ActId}
  {fn : String} {first : SourcePt} {pos : SPos}

/-- Turn `u` runs frame `f` for a statement of the member, or for a callee
of a statement whose call is open. A frame of the member itself has no
result to deliver, and the frame above the caller keeps the places the call
named for its results. -/
inductive FrameRole (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (u : Nat) (z : StrandId) (f : Frame SourcePt) (rest : List (Frame SourcePt)) : Prop
  | own {pos : SPos} (at_ : RunsAt ms g fn pos f) (dests : f.dests = [])
  | callee {pos : SPos} {i : Nat} {s : StrandId} {w : Strand SourcePt} {h : Frame SourcePt}
      {below : List (Frame SourcePt)} {evs : List RowEvent} {entry : SourcePt} {args : List (String × Held)}
      {dests : List Place} {resume : SourcePt} (before : i < u)
      (issued : Issues c ms g fn pos i s w h below evs (.call entry args dests resume))
      (open_ : CallOpen ms i u s h resume below)
      (strand : z = s ∨ (s <+: z ∧ z ≠ s ∧ (ms (i + 1)).strand? z = none))
      (kept : z = s → rest = { h with point := resume } :: below → f.dests = dests)

/-- A strand waits at turn `u` for the members of a nested site which it
launched for a statement of the member, and each cell it reduces is one of
that site's. -/
def NestedJoin (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (u : Nat) (z : StrandId) (ids : List StrandId) (now : List Cell) (next : SourcePt) : Prop :=
  ∃ (i : Nat) (start : SPos) (w : Strand SourcePt) (f : Frame SourcePt) (rest : List (Frame SourcePt))
    (evs : List RowEvent) (members : List (SourcePt × List (String × Held))) (cells : List Cell)
    (site : SourceSite) (h : SourceFn),
    i < u ∧ Issues c ms g fn start i z w f rest evs (.overlap members cells next) ∧
    c.code.siteAt f.point = some site ∧ c.code.base.source.fn? site.fn = some h ∧
    (∀ t, i < t → t ≤ u → ∃ y held, (ms t).strand? z = some y ∧ y.mode = .joining ids held next) ∧
    ∀ part ∈ joinedParts (ms u).store (ids.map fun k => (k, 0)) 0 now,
      ∃ cell, (site.cells c.code.base.params c.code.base.source)[part.index]? = some cell

/-- A program write of a strand below the member, at a root outside it. -/
structure MemberWrite (ms : Nat → Machine SourcePt) (p j : Nat) (y : StrandId) (u m : Nat) (z : StrandId)
    (v : ActId) (b : Access) : Prop where
  after : j < u
  before : u < p
  made : MadeAt ms u m z v b
  write : b.writes = true
  program : ¬ OwnRelease (ms u) z b
  below : y <+: z
  far : ¬ OwnRoot y b.place.root

/-- What the execution alone shows of a write, before its statement is read. -/
inductive Produced (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (u m : Nat) (z : StrandId) (b : Access) : Prop
  | own {pos : SPos} (made : MadeOwn c ms g fn pos u m z b)
  | inside {pos : SPos} {args : List (String × Held)} (made : MadeInside c ms g fn pos u m z args)
  | host {pos : SPos} {x : Strand SourcePt} {f : Frame SourcePt} {rest : List (Frame SourcePt)}
      {evs : List RowEvent} {hostFn : HostFn} {vs : List Owned} {dest : Place} {targets : List Place}
      {next : SourcePt} {q : Place} (issued : Issues c ms g fn pos u z x f rest evs (.host hostFn vs false dest targets next))
      (late : (RowEvent.accesses evs).length ≤ m) (mem : q ∈ targets) (place : b.place = x.reached q)
  | reduced {X : Strand SourcePt} {ids : List StrandId} {now : List Cell} {next : SourcePt} {part : CellPart}
      (look : (ms u).strand? z = some X) (owes : X.pending = []) (mode : X.mode = .joining ids now next)
      (joined : NestedJoin c ms g fn u z ids now next)
      (mem : part ∈ joinedParts (ms u).store (ids.map fun k => (k, 0)) 0 now) (place : b.place = X.reached part.cell)

variable {Q T : Type} [DecidableEq T] {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {st : Strand SourcePt} {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}

/-- What the frames and the owed releases of a member's strands are, on one
execution.

* `roles`, `joins`: the statement a frame runs for, with the installed
  bindings and the saved call of a wrapper (#2477).
* `releases`: a release a strand owes is of a binding of its own or of an
  object that has ended (#2477). -/
structure MemberFrames (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (p j : Nat) (y : StrandId) : Prop where
  roles : ∀ u z X f rest store evs ctl, j < u → u < p → y <+: z → (ms u).strand? z = some X →
    StepUses.Ran c (ms u) X f rest store evs ctl → FrameRole c ms g fn u z f rest
  joins : ∀ u z X ids now next, j < u → u < p → y <+: z → (ms u).strand? z = some X → X.pending = [] →
    X.mode = .joining ids now next → NestedJoin c ms g fn u z ids now next
  releases : ∀ u z X q walk rest, j < u → u < p → y <+: z → (ms u).strand? z = some X →
    X.pending = .release q walk :: rest → OwnRoot y q.root ∨ EndedWhole (ms u) q

private theorem ownRoot_binding {act : ActId} {name : String} (h : y <+: act.1) :
    OwnRoot y (.binding act name) := by
  obtain ⟨o, i⟩ := act
  exact List.isPrefixOf_iff_prefix.mpr h

/-- The cases of the cause of a member's write. -/
theorem MemberLaunch.produced (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (end_ : MemberRows c env J view (ms p)) (F : MemberFrames c ms g fn p j y)
    (w : MemberWrite ms p j y u m z v b) : Produced c ms g fn u m z b := by
  have le := Nat.le_of_lt w.before
  have reach := run.started le
  obtain ⟨site, occurs, starts, start, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have path : Reaches c env site.start (ms u) := by rw [start]; exact run.reaches w.after le
  have kept := LaunchAccesses.keptThroughRows end_.1 end_.2.2 end_.2.1 occurs starts path
    (run.reaches le (Nat.le_refl _))
  obtain ⟨src, step⟩ := run.2 u w.before
  obtain ⟨who, live, X, look, why⟩ := cause reach step w.made.listed
  have record := kept.records z X look w.below
  have id : X.id = z := Lineage.foundId look
  have mem_ := List.mem_of_find?_eq_some look
  -- A root the running frame's activation or its origin makes is the member's own.
  have inner : ∀ (f : Frame SourcePt) (rest : List (Frame SourcePt)), X.frames = f :: rest →
      y <+: f.origin ∧ y <+: f.act.1 := by
    intro f rest frames
    have at_ : f ∈ X.frames := by rw [frames]; exact List.mem_cons_self
    have above : X.id <+: f.origin := (((Launch.reachedValid reach).strands X mem_).2 f at_).2
    rw [id] at above
    have origin := ov_prefix_trans w.below above
    exact ⟨origin, by rw [(FrameReach.struct_reaches reach).org X mem_ f at_]; exact origin⟩
  cases why with
  | @row f rest store evs ctl ran here =>
    have lt := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp here).choose_spec.1).1
    cases F.roles u z X f rest store evs ctl w.after w.before w.below look ran with
    | own at_ _ =>
      exact .own (CallProof.MadeAt.of_row w.made reach (own_step step live who look ran.mode) ⟨at_, look, store, ran⟩ lt)
    | callee before issued open_ strand _ =>
      refine .inside ⟨⟨_, _, _, _, _, _, _, _, _, before, issued, open_, strand, ?_⟩⟩
      rintro ⟨rfl, X', _, _, _, _, other, ranOther, late⟩
      cases Option.some.inj (look.symm.trans other)
      obtain ⟨_, _, rfl, _⟩ := ran_same ran ranOther
      omega
  | @control f rest store evs ctl ran by_ after =>
    have turn := own_step step live who look ran.mode
    have loud : ¬ Quiet ctl := fun quiet => quiet_excludes reach turn look ran quiet after w.made.listed
    cases F.roles u z X f rest store evs ctl w.after w.before w.below look ran with
    | own at_ dests =>
      have issued : Issues c ms g fn _ u z X f rest evs ctl := ⟨at_, look, store, ran⟩
      cases by_ with
      | named q mem _ =>
        rcases mem with call | own
        · cases ctl with
          | call => exact (loud (.inl ⟨_, _, _, _, rfl⟩)).elim
          | start => exact (loud (.inr (.inl ⟨_, _, _, _, _, rfl⟩))).elim
          | host hostFn args waits dest targets next =>
            cases waits with
            | true => exact (loud (.inr (.inr ⟨_, _, _, _, _, rfl⟩))).elim
            | false =>
              rcases List.mem_cons.mp (show q ∈ dest :: targets from call) with rfl | mem
              · exact .own (.control issued after (.inr ⟨_, _, _, _, _, rfl⟩) rfl)
              · exact .host issued after mem rfl
          | _ => simp [Control.callWrites] at call
        · exact .own (.control issued after (.inl own) rfl)
      | closed q mem _ => exact .own (.control issued after (.inl mem) rfl)
      | returned q mem _ _ _ =>
        rw [dests] at mem
        cases mem
      | discarded =>
        exact (w.far (ownRoot_binding (inner f rest ran.frames).2)).elim
      | created kind =>
        refine (w.far ?_).elim
        cases kind <;> exact List.isPrefixOf_iff_prefix.mpr (inner f rest ran.frames).1
    | @callee pos i s x' h below evs' entry args dests resume before issued open_ strand kept' =>
      by_cases last : z = s ∧ Delivers c ms u m s { h with point := resume } below
      · obtain ⟨rfl, X', h', store', evs₂, vs, look', ran', late⟩ := last
        cases Option.some.inj (look.symm.trans look')
        obtain ⟨rfl, callers, _, _⟩ := ran_same ran ran'
        exact .own (MadeAt.of_return w.made reach turn before issued open_ look ran' (kept' rfl callers) late)
      · exact .inside ⟨⟨_, _, _, _, _, _, _, _, _, before, issued, open_, strand, last⟩⟩
  | late late =>
    cases late with
    | @release q walk rest owes =>
      rcases F.releases u z X q walk rest w.after w.before w.below look owes with own | ended
      · exact (w.far own).elim
      · exact (w.program ⟨rfl, ended, X, look, by rw [owes]; exact List.cons_ne_nil _ _⟩).elim
    | emptied owes _ =>
      have head := record.head
      rw [owes] at head
      rcases head _ rfl with ⟨due, _⟩ | ⟨_, _, _, eq, _⟩
      · exact nomatch (show some _ = none from due)
      · cases eq
    | given owes =>
      have head := record.head
      rw [owes] at head
      rcases head _ rfl with ⟨due, _⟩ | ⟨_, _, _, eq, _⟩
      · exact nomatch (show some _ = none from due)
      · cases eq
    | copied => exact absurd w.write (by simp [Access.writes])
    | reduced owes mode mem place _ =>
      exact .reduced look owes mode (F.joins u z X _ _ _ w.after w.before w.below look owes mode) mem place
    | @joined ids now next i child d owes mode mem look' to _ =>
      rcases record.good.mode with runs | ⟨_, _, _, joins, under, _⟩
      · cases mode.symm.trans runs
      · cases mode.symm.trans joins
        have none_ := (kept.records i child look' (under i mem)).good.result
        cases to.symm.trans none_
    | word => exact absurd w.write (by simp [Access.writes])
    | test _ mode _ _ _ =>
      rcases record.good.mode with runs | ⟨_, _, _, joins, _⟩
      · cases mode.symm.trans runs
      · cases mode.symm.trans joins
    | resumed _ mode _ =>
      rcases record.good.mode with runs | ⟨_, _, _, joins, _⟩
      · cases mode.symm.trans runs
      · cases mode.symm.trans joins
    | produced mode _ _ =>
      rcases record.good.mode with runs | ⟨_, _, _, joins, _⟩
      · cases mode.symm.trans runs
      · cases mode.symm.trans joins

#print axioms MemberLaunch.produced

end Kernel.CallProof
