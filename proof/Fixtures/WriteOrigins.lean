import Fixtures.WriteOperands
import Fixtures.WriteReplay
import Whitefoot.CallProof.WriteCompletion
import Whitefoot.CallProof.WriteOrigins

/-! # The statement that made each write of a recorded run [PAR-1, GIVE-1]

Finite checks of the evidence of WriteOrigins.lean, of a declaration and
of a member's completion, each proved to give what it stands for. The runs
hold two statements which write one root in one iteration, a call that
ends a block, a delivery through a conditional and a consumed operand. -/

namespace MemberProbe.CopyCases

open Kernel Kernel.CallProof DerivedSites

deriving instance DecidableEq for Frame

variable {c : Started SiteCode} {ms : Nat → Machine SourcePt} {g : Frame SourcePt}
  {fn : String} {pos : SPos} {u m i : Nat} {z s : StrandId} {b : Access}

/-- The row a strand runs in a turn, with what it does. -/
structure RowRun where
  strand : Strand SourcePt
  frame : Frame SourcePt
  rest : List (Frame SourcePt)
  store : Store
  evs : List RowEvent
  ctl : Control SourcePt

def ranRow (c : Started SiteCode) (m : Machine SourcePt) (s : StrandId) : Option RowRun :=
  match m.strand? s with
  | none => none
  | some x =>
    match x.pending, x.mode, x.frames with
    | [], .run, f :: rest =>
      match execRow x.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok store evs ctl => some ⟨x, f, rest, store, evs, ctl⟩
      | _ => none
    | _, _, _ => none

theorem ranRow_sound {m : Machine SourcePt} {r : RowRun} (found : ranRow c m s = some r) :
    m.strand? s = some r.strand ∧ StepUses.Ran c m r.strand r.frame r.rest r.store r.evs r.ctl := by
  unfold ranRow at found
  split at found
  · cases found
  · rename_i x look
    split at found
    · rename_i f rest owes mode frames
      split at found
      · rename_i store evs ctl row
        cases found
        exact ⟨look, owes, mode, frames, row⟩
      · cases found
    · cases found

/-- Launching activation for a call, or a member of this launch, which also
stands at the launch of a site nested in it. -/
def standsFor (g f : Frame SourcePt) (fn : String) (pos : SPos) : Bool :=
  decide (f.point.fn = fn) && decide (f.point.pos = pos) &&
    match f.point.caller with
    | some (.call a) => decide (a = g.act)
    | _ =>
      match f.point.inside with
      | some w => decide (w.base = reaching g.point.inside g.act)
      | none => false

theorem standsFor_sound {f : Frame SourcePt} (ok : standsFor g f fn pos = true) : RunsAt ms g fn pos f := by
  unfold standsFor at ok
  obtain ⟨at_, role⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨name, here⟩ := Bool.and_eq_true_iff.mp at_
  refine ⟨of_decide_eq_true name, of_decide_eq_true here, ?_⟩
  split at role
  · rename_i a caller
    cases of_decide_eq_true role
    exact .inl ⟨_, caller, .launching⟩
  · split at role
    · rename_i w inside
      exact .inr ⟨w, inside, of_decide_eq_true role⟩
    · cases role

def issuesAt (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (i : Nat) (s : StrandId) : Option RowRun :=
  match ranRow c (ms i) s with
  | some r => if standsFor g r.frame fn pos = true then some r else none
  | none => none

theorem issuesAt_sound {r : RowRun} (found : issuesAt c ms g fn pos i s = some r) :
    Issues c ms g fn pos i s r.strand r.frame r.rest r.evs r.ctl := by
  unfold issuesAt at found
  split at found
  · rename_i r' ran
    split at found
    · rename_i stands
      cases found
      obtain ⟨look, row⟩ := ranRow_sound ran
      exact ⟨standsFor_sound stands, look, _, row⟩
    · cases found
  · cases found

def callOpen (ms : Nat → Machine SourcePt) (i u : Nat) (s : StrandId) (low : List (Frame SourcePt)) : Bool :=
  (List.range (u + 1)).all fun t =>
    if i < t then
      match (ms t).strand? s with
      | some x =>
        decide (x.frames.take (x.frames.length - low.length) ≠ []) &&
          decide (x.frames = x.frames.take (x.frames.length - low.length) ++ low)
      | none => false
    else true

theorem callOpen_sound {f : Frame SourcePt} {resume : SourcePt} {rest : List (Frame SourcePt)}
    (ok : callOpen ms i u s ({ f with point := resume } :: rest) = true) : CallOpen ms i u s f resume rest := by
  intro t after le
  have here := List.all_eq_true.mp ok t (List.mem_range.mpr (by omega))
  rw [ite_eq_left after] at here
  split at here
  · rename_i x look
    obtain ⟨some_, frames⟩ := Bool.and_eq_true_iff.mp here
    exact ⟨x, _, look, of_decide_eq_true some_, of_decide_eq_true frames⟩
  · cases here

/-- The access is not made by the return that ends the call. -/
def beforeReturn (c : Started SiteCode) (ms : Nat → Machine SourcePt) (u m : Nat) (s z : StrandId) : Bool :=
  decide (z ≠ s) ||
    match ranRow c (ms u) s with
    | some r => decide (m < (RowEvent.accesses r.evs).length)
    | none => false

theorem beforeReturn_sound {low : Frame SourcePt} {rest : List (Frame SourcePt)}
    (ok : beforeReturn c ms u m s z = true) : ¬ (z = s ∧ Delivers c ms u m s low rest) := by
  rintro ⟨same, x, h, store, evs, vs, look, ran, late⟩
  rcases Bool.or_eq_true_iff.mp ok with other | row
  · exact of_decide_eq_true other same
  · split at row
    · rename_i r found
      obtain ⟨look', ran'⟩ := ranRow_sound found
      obtain rfl := Option.some.inj (look.symm.trans look')
      have eq := (ran_same ran' ran).2.2.1
      have less := of_decide_eq_true row
      rw [eq] at less
      omega
    · cases row

def startedBelow (ms : Nat → Machine SourcePt) (i : Nat) (s z : StrandId) : Bool :=
  decide (z = s) || (s.isPrefixOf z && decide (z ≠ s) && ((ms (i + 1)).strand? z).isNone)

theorem startedBelow_sound (ok : startedBelow ms i s z = true) :
    z = s ∨ (s <+: z ∧ z ≠ s ∧ (ms (i + 1)).strand? z = none) := by
  rcases Bool.or_eq_true_iff.mp ok with same | below
  · exact .inl (of_decide_eq_true same)
  · obtain ⟨both, fresh⟩ := Bool.and_eq_true_iff.mp below
    obtain ⟨pre, ne⟩ := Bool.and_eq_true_iff.mp both
    exact .inr ⟨List.isPrefixOf_iff_prefix.mp pre, of_decide_eq_true ne, Option.isNone_iff_eq_none.mp fresh⟩

def insideCall (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (test : List (String × Held) → Bool) (i : Nat) (s : StrandId) : Bool :=
  match issuesAt c ms g fn pos i s with
  | some r =>
    match r.ctl with
    | .call _ args _ resume =>
      startedBelow ms i s z && test args && beforeReturn c ms u m s z &&
        callOpen ms i u s ({ r.frame with point := resume } :: r.rest)
    | _ => false
  | none => false

theorem insideCall_sound {test : List (String × Held) → Bool} (less : i < u)
    (ok : insideCall c ms g fn pos u m z test i s = true) :
    ∃ args, MadeInside c ms g fn pos u m z args ∧ test args = true := by
  unfold insideCall at ok
  split at ok
  · rename_i r found
    split at ok
    · rename_i entry args dests resume stop
      obtain ⟨front, open_⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨front, inner⟩ := Bool.and_eq_true_iff.mp front
      obtain ⟨who, passed⟩ := Bool.and_eq_true_iff.mp front
      have issued := issuesAt_sound found
      rw [stop] at issued
      exact ⟨args, ⟨⟨i, s, _, _, _, _, entry, dests, resume, less, issued, callOpen_sound open_,
        startedBelow_sound who, beforeReturn_sound inner⟩⟩, passed⟩
    · cases ok
  · cases ok

def madeInside (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (test : List (String × Held) → Bool) : Bool :=
  (List.range u).any fun i => (List.range (z.length + 1)).any fun n =>
    insideCall c ms g fn pos u m z test i (z.take n)

theorem madeInside_sound {test : List (String × Held) → Bool}
    (ok : madeInside c ms g fn pos u m z test = true) :
    ∃ args, MadeInside c ms g fn pos u m z args ∧ test args = true := by
  obtain ⟨i, less, some_⟩ := List.any_eq_true.mp ok
  obtain ⟨n, _, here⟩ := List.any_eq_true.mp some_
  exact insideCall_sound (List.mem_range.mp less) here

def through (ms : Nat → Machine SourcePt) (u : Nat) (z : StrandId) (b : Access) (param : String)
    (args : List (String × Held)) : Bool :=
  match (ms u).strand? z with
  | some X =>
    match args.lookup param with
    | some held =>
      match held.targets with
      | some places => decide (b.place = X.reached b.place) && places.any fun q => q.covers b.place
      | none => false
    | none => false
  | none => false

theorem through_sound {param : String} {args : List (String × Held)}
    (ok : through ms u z b param args = true) : Through ms u z b param args := by
  unfold through at ok
  split at ok
  · rename_i X look
    split at ok
    · rename_i held arg
      split at ok
      · rename_i places targets
        obtain ⟨here, some_⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨q, mem, covers⟩ := List.any_eq_true.mp some_
        exact ⟨X, held, places, q, b.place, look, arg, targets, mem, covers, of_decide_eq_true here⟩
      · cases ok
    · cases ok
  · cases ok

def ownRow (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) : Bool :=
  match issuesAt c ms g fn pos u z with
  | some r =>
    decide ((RowEvent.accesses r.evs)[m]? = some b) ||
      (decide ((RowEvent.accesses r.evs).length ≤ m) &&
        r.ctl.ownPlaces.any fun q => decide (b.place = r.strand.reached q))
  | none => false

def ownReturn (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) (i : Nat) : Bool :=
  match issuesAt c ms g fn pos i z with
  | some r =>
    match ranRow c (ms u) z with
    | some R =>
      match r.ctl with
      | .call _ _ dests resume =>
        match R.ctl with
        | .ret _ =>
          match dests[m - (RowEvent.accesses R.evs).length]? with
          | some q =>
            decide (R.rest = { r.frame with point := resume } :: r.rest) &&
              decide ((RowEvent.accesses R.evs).length ≤ m) && decide (b.place = R.strand.reached q) &&
              callOpen ms i u z ({ r.frame with point := resume } :: r.rest)
          | none => false
        | _ => false
      | _ => false
    | none => false
  | none => false

def madeOwn (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) : Bool :=
  ownRow c ms g fn pos u m z b || (List.range u).any (ownReturn c ms g fn pos u m z b)

theorem ownReturn_sound (less : i < u) (ok : ownReturn c ms g fn pos u m z b i = true) :
    MadeOwn c ms g fn pos u m z b := by
  unfold ownReturn at ok
  split at ok
  · rename_i r found
    split at ok
    · rename_i R last
      split at ok
      · rename_i entry args dests resume stop
        split at ok
        · rename_i vs back
          split at ok
          · rename_i q dest
            obtain ⟨front, open_⟩ := Bool.and_eq_true_iff.mp ok
            obtain ⟨front, place⟩ := Bool.and_eq_true_iff.mp front
            obtain ⟨rest, late⟩ := Bool.and_eq_true_iff.mp front
            have issued := issuesAt_sound found
            obtain ⟨look, ran⟩ := ranRow_sound last
            rw [stop] at issued
            rw [back, of_decide_eq_true rest] at ran
            exact .returned less issued (callOpen_sound open_) look ran (of_decide_eq_true late) dest
              (of_decide_eq_true place)
          · cases ok
        · cases ok
      · cases ok
    · cases ok
  · cases ok

theorem madeOwn_sound (ok : madeOwn c ms g fn pos u m z b = true) : MadeOwn c ms g fn pos u m z b := by
  rcases Bool.or_eq_true_iff.mp ok with row | back
  · unfold ownRow at row
    split at row
    · rename_i r found
      have issued := issuesAt_sound found
      rcases Bool.or_eq_true_iff.mp row with listed | after
      · exact .row issued (of_decide_eq_true listed)
      · obtain ⟨late, named⟩ := Bool.and_eq_true_iff.mp after
        obtain ⟨q, mem, place⟩ := List.any_eq_true.mp named
        exact .control issued (of_decide_eq_true late) (.inl mem) (of_decide_eq_true place)
    · cases row
  · obtain ⟨i, less, here⟩ := List.any_eq_true.mp back
    exact ownReturn_sound (List.mem_range.mp less) here

def performedBy (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) : WriteManner → Bool
  | .own => madeOwn c ms g fn pos u m z b
  | .consumed => decide (b.kind = .consume) &&
      match issuesAt c ms g fn pos u z with
      | some r => decide ((RowEvent.accesses r.evs)[m]? = some b)
      | none => false
  | .passed param => madeInside c ms g fn pos u m z (through ms u z b param)
  | .inside => madeInside c ms g fn pos u m z fun _ => true

theorem performedBy_sound {how : WriteManner} (ok : performedBy c ms g fn pos u m z b how = true) :
    Performed c ms g fn pos u m z b how := by
  cases how with
  | own => exact madeOwn_sound ok
  | consumed =>
    unfold performedBy at ok
    obtain ⟨kind, row⟩ := Bool.and_eq_true_iff.mp ok
    split at row
    · rename_i r found
      exact ⟨of_decide_eq_true kind, _, _, _, _, _, issuesAt_sound found, of_decide_eq_true row⟩
    · cases row
  | passed param =>
    obtain ⟨args, made, passed⟩ := madeInside_sound ok
    exact .inl ⟨args, made, through_sound passed⟩
  | inside =>
    obtain ⟨args, made, _⟩ := madeInside_sound ok
    exact ⟨args, made⟩

def installedAt (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (ctx : MemberCtx)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) : Bool :=
  madeOwn c ms g ctx.f.name pos u m z b ||
    (fnPositions ctx.f).any fun give =>
      match enclosingInit ctx.f.body give with
      | some (q, _) => decide (q = pos) && madeOwn c ms g ctx.f.name give u m z b
      | none => false

theorem installedAt_sound {ctx : MemberCtx} (ok : installedAt c ms g ctx pos u m z b = true) :
    InstalledAt c ms g ctx pos u m z b := by
  rcases Bool.or_eq_true_iff.mp ok with own | through
  · exact .inl (madeOwn_sound own)
  · obtain ⟨give, _, here⟩ := List.any_eq_true.mp through
    split at here
    · rename_i q x init
      obtain ⟨at_, made⟩ := Bool.and_eq_true_iff.mp here
      cases of_decide_eq_true at_
      exact .inr ⟨give, x, init, madeOwn_sound made⟩
    · cases here

/-- A callee's row makes the access. -/
def inCallee (c : Started SiteCode) (ms : Nat → Machine SourcePt) (u m : Nat) (z : StrandId) : Bool :=
  match ranRow c (ms u) z with
  | some r => r.frame.point.caller.isNone && decide (m < (RowEvent.accesses r.evs).length)
  | none => false

/-- The access is then the own write of no statement at any position. -/
theorem inCallee_sound (ok : inCallee c ms u m z = true) (fn : String) (pos : SPos) :
    ¬ MadeOwn c ms g fn pos u m z b := by
  unfold inCallee at ok
  split at ok
  · rename_i r found
    obtain ⟨look, ran⟩ := ranRow_sound found
    obtain ⟨caller, less⟩ := Bool.and_eq_true_iff.mp ok
    exact callee_row_not_own look ran (Option.isNone_iff_eq_none.mp caller) (of_decide_eq_true less) fn pos
  · cases ok

/-- No strand from the root to this one stands above a caller. -/
def noOpenCall (ms : Nat → Machine SourcePt) (u : Nat) (z : StrandId) : Bool :=
  (List.range (z.length + 1)).all fun n =>
    match (ms u).strand? (z.take n) with
    | some x => decide (x.frames.length ≤ 1)
    | none => true

/-- An access in such a turn is made inside no call of any statement. -/
theorem noOpenCall_sound (ok : noOpenCall ms u z = true) (fn : String) (pos : SPos)
    (args : List (String × Held)) : ¬ MadeInside c ms g fn pos u m z args := by
  rintro ⟨i, s, x, f, rest, evs, entry, dests, resume, after, _, open_, who, _⟩
  obtain ⟨X, top, look, some_, frames⟩ := open_ u after (Nat.le_refl _)
  have pre : s <+: z := by
    rcases who with same | ⟨pre, _⟩
    · rw [same]
      exact List.prefix_refl _
    · exact pre
  obtain ⟨tail, eq⟩ := pre
  have cut : z.take s.length = s := by rw [← eq]; simp
  have size : s.length ≤ z.length := by rw [← eq]; simp
  have pass := List.all_eq_true.mp ok s.length (List.mem_range.mpr (by omega))
  rw [cut, look] at pass
  have short : X.frames.length ≤ 1 := of_decide_eq_true pass
  have above := List.length_pos_iff.mpr some_
  rw [frames, List.length_append, List.length_cons] at short
  omega

/-- The point leaves the member and does nothing else. -/
def exitPoint (c : Started SiteCode) (w : MemberAt) (q : SourcePt) (a : ActId) : Bool :=
  match Code.rowAt c q a with
  | .finish (.goto n) => decide (n = memberEndPoint w)
  | .finish (.scopeExit _ _ n) => decide (n = memberEndPoint w)
  | _ => false

theorem exitPoint_iff {w : MemberAt} {q : SourcePt} {a : ActId} :
    exitPoint c w q a = true ↔ ExitPoint c w q a := by
  constructor
  · intro ok
    unfold exitPoint at ok
    split at ok
    · rename_i n row
      exact ⟨_, row, .inl (congrArg Control.goto (of_decide_eq_true ok))⟩
    · rename_i ends rel n row
      exact ⟨_, row, .inr ⟨ends, rel, congrArg (Control.scopeExit ends rel) (of_decide_eq_true ok)⟩⟩
    · cases ok
  · rintro ⟨ctl, row, same | ⟨ends, rel, same⟩⟩ <;> rw [same] at row <;> simp [exitPoint, row]

def completedNow (c : Started SiteCode) (w : MemberAt) (x : Strand SourcePt) : Bool :=
  match x.mode, x.frames with
  | .run, [] => true
  | .run, [f] => decide (f.point = memberEndPoint w) || exitPoint c w f.point f.act
  | .joining _ _ n, [_] => decide (n = memberEndPoint w)
  | _, _ => false

theorem completedNow_iff {w : MemberAt} {x : Strand SourcePt} :
    completedNow c w x = true ↔ Completed c w x := by
  constructor
  · intro ok
    unfold completedNow at ok
    split at ok
    · rename_i mode frames
      exact .inl ⟨mode, .inl frames⟩
    · rename_i f mode frames
      exact .inl ⟨mode, .inr ⟨f, frames,
        (Bool.or_eq_true_iff.mp ok).imp of_decide_eq_true exitPoint_iff.mp⟩⟩
    · rename_i ids cells n f mode frames
      rw [of_decide_eq_true ok] at mode
      exact .inr ⟨⟨ids, cells, mode⟩, f, frames⟩
    · cases ok
  · rintro (⟨mode, none_ | ⟨f, one, at_⟩⟩ | ⟨⟨ids, cells, mode⟩, f, one⟩)
    · simp [completedNow, mode, none_]
    · unfold completedNow
      rw [mode, one]
      exact Bool.or_eq_true_iff.mpr (Or.imp decide_eq_true exitPoint_iff.mpr at_)
    · simp [completedNow, mode, one]

def completesAt (c : Started SiteCode) (ms : Nat → Machine SourcePt) (w : MemberAt) (y : StrandId) (i : Nat) : Bool :=
  match (ms i).strand? y with
  | some x =>
    match (ms (i + 1)).strand? y with
    | some X => !completedNow c w x && completedNow c w X
    | none => false
  | none => false

theorem completesAt_sound {w : MemberAt} {y : StrandId} (ok : completesAt c ms w y i = true) :
    Completes c ms w y i := by
  unfold completesAt at ok
  split at ok
  · rename_i x before
    split at ok
    · rename_i X after
      obtain ⟨open_, done⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨⟨x, before, fun already => ?_⟩, X, after, completedNow_iff.mp done⟩
      rw [completedNow_iff.mpr already] at open_
      cases open_
    · cases ok
  · cases ok

def declares : Tree → Bool
  | .leaf _ => false
  | .node prod kids =>
    (prod == "ordinary_let_rhs" && decide (ownKinds .function (.node prod kids) = some [.write])) ||
      (prod == "value_if" || prod == "value_match")

theorem declares_sound {t : Tree} (ok : declares t = true) : DeclaringNode t := by
  cases t with
  | leaf => cases ok
  | node prod kids =>
    simp only [declares, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    rcases ok with ⟨rfl, kind⟩ | rfl | rfl
    · exact .initializer kind
    · exact .valueIf kids
    · exact .valueMatch kids

open WriteOperands in
/-- The statement at the position declares the name for the starter. -/
def declaresAt (ctx : MemberCtx) (pos : SPos) (name : String) : Bool :=
  match ctx.stmt? pos with
  | some stmt =>
    ((evaluatedBelow ctx pos 40 stmt).any fun (depth, leaf) =>
        decide (depth < (stmt.tokens.length + 1) * 128) && declares leaf) &&
      decide (name ∈ declaredBy ctx.f pos) && !ctx.inner.contains name
  | none => false

theorem declaresAt_sound {ctx : MemberCtx} {name : String} (ok : declaresAt ctx pos name = true) :
    ∃ stmt, ctx.stmt? pos = some stmt ∧ DeclarationSyntax ctx pos stmt name := by
  unfold declaresAt at ok
  split at ok
  · rename_i stmt lookup
    obtain ⟨front, outer⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨some_, bound⟩ := Bool.and_eq_true_iff.mp front
    obtain ⟨⟨depth, leaf⟩, mem, here⟩ := List.any_eq_true.mp some_
    obtain ⟨less, node⟩ := Bool.and_eq_true_iff.mp here
    exact ⟨stmt, lookup, ⟨leaf, depth, WriteOperands.evaluatedBelow_sound _ _ _ mem, of_decide_eq_true less,
      declares_sound node⟩, of_decide_eq_true bound, by simpa using outer⟩
  · cases ok

def stillJoining (ms : Nat → Machine SourcePt) (i u : Nat) (z : StrandId) (ids : List StrandId)
    (next : SourcePt) : Bool :=
  (List.range (u + 1)).all fun t =>
    if i < t then
      match (ms t).strand? z with
      | some y =>
        match y.mode with
        | .joining ids' _ n => decide (ids' = ids) && decide (n = next)
        | _ => false
      | none => false
    else true

theorem stillJoining_sound {ids : List StrandId} {next : SourcePt} (ok : stillJoining ms i u z ids next = true) :
    ∀ t, i < t → t ≤ u → ∃ y held, (ms t).strand? z = some y ∧ y.mode = .joining ids held next := by
  intro t after le
  have here := List.all_eq_true.mp ok t (List.mem_range.mpr (by omega))
  rw [ite_eq_left after] at here
  split at here
  · rename_i y look
    split at here
    · rename_i ids' held n mode
      obtain ⟨same, there⟩ := Bool.and_eq_true_iff.mp here
      rw [of_decide_eq_true same, of_decide_eq_true there] at mode
      exact ⟨y, held, look, mode⟩
    · cases here
  · cases here

/-- The access reduces the cell of `root` at the join of the site launched
in turn `i`, and `pos` is in a member of that site. -/
def reducedFrom (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u : Nat) (z : StrandId) (b : Access) (root : String) (first : SPos) (i : Nat) : Bool :=
  match issuesAt c ms g fn first i z with
  | some r =>
    match r.ctl with
    | .overlap _ _ next =>
      match c.code.siteAt r.frame.point with
      | some site =>
        match c.code.base.source.fn? site.fn with
        | some h =>
          match (ms u).strand? z with
          | some X =>
            match X.mode with
            | .joining ids now n =>
              decide (n = next) && X.pending.isEmpty && stillJoining ms i u z ids next &&
                (site.solo.any fun solo => decide (pos ∈ solo.positions h)) &&
                (joinedParts (ms u).store (ids.map fun k => (k, 0)) 0 now).any fun part =>
                  decide (b.place = X.reached part.cell) &&
                    match (site.cells c.code.base.params c.code.base.source)[part.index]? with
                    | some cell => decide (cell.root = root)
                    | none => false
            | _ => false
          | none => false
        | none => false
      | none => false
    | _ => false
  | none => false

theorem reducedFrom_sound {root : String} {first : SPos} (less : i < u)
    (ok : reducedFrom c ms g fn pos u z b root first i = true) : Reduced c ms g fn pos u z b root := by
  unfold reducedFrom at ok
  split at ok
  · rename_i r found
    split at ok
    · rename_i members cells next stop
      split at ok
      · rename_i site at_
        split at ok
        · rename_i h source
          split at ok
          · rename_i X look
            split at ok
            · rename_i ids now n mode
              obtain ⟨front, some_⟩ := Bool.and_eq_true_iff.mp ok
              obtain ⟨front, inside⟩ := Bool.and_eq_true_iff.mp front
              obtain ⟨front, waits⟩ := Bool.and_eq_true_iff.mp front
              obtain ⟨same, owes⟩ := Bool.and_eq_true_iff.mp front
              obtain ⟨solo, member, there⟩ := List.any_eq_true.mp inside
              obtain ⟨part, mem, here⟩ := List.any_eq_true.mp some_
              obtain ⟨place, named⟩ := Bool.and_eq_true_iff.mp here
              split at named
              · rename_i cell listed
                have issued := issuesAt_sound found
                rw [stop] at issued
                rw [of_decide_eq_true same] at mode
                exact ⟨i, first, r.strand, X, r.frame, r.rest, r.evs, members, cells, now, next, ids, site, h,
                  part, cell, less, issued, at_, source, ⟨solo, member, of_decide_eq_true there⟩,
                  stillJoining_sound waits, look, List.isEmpty_iff.mp owes, mode, mem, of_decide_eq_true place,
                  listed, of_decide_eq_true named⟩
              · cases named
            · cases ok
          · cases ok
        · cases ok
      · cases ok
    · cases ok
  · cases ok

def reducedAt (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u : Nat) (z : StrandId) (b : Access) (root : String) : Bool :=
  (List.range u).any fun i =>
    match (ms i).strand? z with
    | some x =>
      match x.frames with
      | f :: _ => reducedFrom c ms g fn pos u z b root f.point.pos i
      | [] => false
    | none => false

theorem reducedAt_sound {root : String} (ok : reducedAt c ms g fn pos u z b root = true) :
    Reduced c ms g fn pos u z b root := by
  obtain ⟨i, less, here⟩ := List.any_eq_true.mp ok
  split at here
  · split at here
    · exact reducedFrom_sound (List.mem_range.mp less) here
    · cases here
  · cases here

/-- A reduction needs an assignment or a call, and its operand's root. -/
def reducedBy (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (fn : String)
    (pos : SPos) (u : Nat) (z : StrandId) (b : Access) : WriteManner → Option ResolvedPlace → Bool
  | .own, some r | .passed _, some r =>
    match r.place.root with
    | .binding root => reducedAt c ms g fn pos u z b root
    | _ => false
  | _, _ => false

def wroteBy (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (ctx : MemberCtx)
    (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) (how : WriteManner) (q : Option ResolvedPlace) : Bool :=
  performedBy c ms g ctx.f.name pos u m z b how || reducedBy c ms g ctx.f.name pos u z b how q

theorem wroteBy_sound {ctx : MemberCtx} {how : WriteManner} {q : Option ResolvedPlace}
    (ok : wroteBy c ms g ctx pos u m z b how q = true) : WroteAt c ms g ctx pos u m z b how q := by
  rcases Bool.or_eq_true_iff.mp ok with ran | joined
  · exact .inl (performedBy_sound ran)
  · unfold reducedBy at joined
    split at joined
    · split at joined
      · rename_i root named
        exact .inr ⟨_, root, .inl rfl, rfl, named, reducedAt_sound joined⟩
      · cases joined
    · split at joined
      · rename_i root named
        exact .inr ⟨_, root, .inr ⟨_, rfl⟩, rfl, named, reducedAt_sound joined⟩
      · cases joined
    · cases joined

#print axioms performedBy_sound
#print axioms wroteBy_sound
#print axioms installedAt_sound
#print axioms inCallee_sound
#print axioms noOpenCall_sound
#print axioms completesAt_sound
#print axioms declaresAt_sound

/-- One launched member of a recorded run. -/
structure Launched where
  c : Started SiteCode
  ctx : MemberCtx
  ms : Nat → Machine SourcePt
  turns : Nat
  j : Nat
  g : Frame SourcePt
  y : StrandId
  w : MemberAt

private def need {α : Type} (what : String) : Option α → Except String α
  | some a => .ok a
  | none => .error s!"no {what}"

def launchedOf (code : SiteCode) (site : SPos) (index : Nat) : Except String Launched := do
  let c : Started SiteCode := ⟨code, {}, EntryStart.formed_empty⟩
  let steps ← need "end within the fuel" (traceOf c (fun _ k => k - 1) fuel (Machine.start c))
  let ms := machines (Machine.start c) steps
  let last ← need "turn" steps.getLast?
  let (key, point) ← need s!"launch at {site}, but {last.post.launches.map (·.2.pos)}"
    (last.post.launches.find? fun (_, pt) => pt.pos == site)
  let (y, k) ← need "member" (last.post.members.find? fun (_, k) => (k.origin, k.site) == key && k.index == index)
  let (_, j) ← need "start" (steps.zipIdx.find? fun (e, _) =>
    e.post.members.contains (y, k) && !e.pre.members.contains (y, k))
  let g ← need "launching frame" (rowFrame? (ms j) (.strand k.origin))
  let w ← need "region" ((rowFrame? (ms (j + 1)) (.strand y)).bind (·.point.inside))
  let s ← need "site" (c.code.siteAt point)
  let main ← need "function" (c.code.base.source.fn? s.fn)
  let member ← need "source member" ((s.solo[index]?).or s.solo.head?)
  return { c, ctx := s.ctx c.code.base.params c.code.base.source main member, ms, turns := steps.length, j, g, y, w }

def launched (program : Program) : SPos → Nat → Except String Launched := launchedOf program.code

/-- The member's writes at or below a root. -/
def Launched.writesTo (L : Launched) (root : Root) : List (Nat × Nat × StrandId × Access) :=
  (List.range L.turns).flatMap fun t =>
    (stepAccesses (L.ms t) (L.ms (t + 1))).zipIdx.filterMap fun ((z, a), n) =>
      if L.j < t && L.y.isPrefixOf z && a.writes && a.place.root == root then some (t, n, z, a) else none

/-- Its writes at or below a binding of the starter. -/
def Launched.writes (L : Launched) (name : String) : List (Nat × Nat × StrandId × Access) :=
  L.writesTo (.binding L.g.act name)

def Launched.madeBy (L : Launched) (pos : SPos) (how : WriteManner) : Nat × Nat × StrandId × Access → Bool
  | (u, m, z, b) => performedBy L.c L.ms L.g L.ctx.f.name pos u m z b how

def Launched.installs (L : Launched) (pos : SPos) : Nat × Nat × StrandId × Access → Bool
  | (u, m, z, b) => installedAt L.c L.ms L.g L.ctx pos u m z b

def Launched.completions (L : Launched) : List Nat :=
  (List.range L.turns).filter fun t => L.j < t && completesAt L.c L.ms L.w L.y t

def expect {α : Type} [BEq α] [Repr α] (what : String) (found want : α) : IO Unit := do
  unless found == want do throw <| IO.userError s!"{what}: {reprStr found}"

/-- Each iteration writes its element, and then a call writes it again. -/
def sameRoot : Program :=
  { name := "an assignment beside a call at one element"
    source := programOf (putFn ++ ["fn main() -> result: u64 pure {", array "a" 2] ++
      times 2 ["    set a[i] = 1_u64;", "    put(s: &a[i], v: 2_u64);"] ++ ["  return 0_u64;", "}"])
    watch := [] }

-- The first write is the assignment's and the second is the call's.
-- Neither statement accounts for the write of the other.
#eval show IO Unit from do
  for index in [0, 1] do
    let L ← IO.ofExcept (launched sameRoot [1] index)
    let found := L.writes (binderName "a" [0])
    expect "each write by its own statement" (found.map fun e =>
      (L.madeBy [1, 0, 0] .own e, L.madeBy [1, 0, 1] (.passed "s") e)) [(true, false), (false, true)]
    expect "each write by the other statement" (found.map fun e =>
      (L.madeBy [1, 0, 1] .own e, L.madeBy [1, 0, 0] (.passed "s") e, L.madeBy [1, 0, 0] .inside e,
        L.madeBy [1, 0, 1] (.passed "v") e))
      [(false, false, false, false), (false, false, false, false)]
    -- `noOpenCall_sound` and `inCallee_sound` refuse the other statement
    -- for every activation, position and argument.
    expect "the refusals" (found.map fun (u, m, z, _) => (noOpenCall L.ms u z, inCallee L.c L.ms u m z))
      [(true, false), (false, true)]

def oneFn : List String := ["fn one(v: u64) -> result: u64 pure {", "  return v;", "}"]

/-- The run's second member is the last statement of its block. -/
def blockEnd : Program :=
  { name := "a call whose statement ends a block"
    source := programOf (oneFn ++ ["fn main() -> result: u64 pure {", "  let k = 0_u64;", "  let x = 0_u64;",
      "  if k == 0_u64 {", "    set x = 5_u64;", "    let y = one(v: 7_u64);", "  }", "  return x;", "}"])
    watch := []
    sites := some [{ fn := "main", first := [2, 0, 0], count := 2 }] }

-- The return of `one` binds `y` and resumes at phase 1 of the same
-- statement. The member is completed there, once.
#eval show IO Unit from do
  let L ← IO.ofExcept (launched blockEnd [2, 0, 0] 1)
  let name := binderName "y" [2, 0, 1]
  let found := L.writes name
  expect "the installation" (found.map fun e => (L.installs [2, 0, 1] e, L.installs [2, 0, 0] e)) [(true, false)]
  expect "the completions" L.completions (found.map (·.1))
  let points := found.map fun (u, _, _, _) => (rowFrame? (L.ms (u + 1)) (.strand L.y)).map fun f =>
    (f.point.pos, f.point.phase, decide (f.point = memberEndPoint L.w), exitPoint L.c L.w f.point f.act)
  expect "the point after it" points [some ([2, 0, 1], 1, false, true)]
  expect "the declaration" (declaresAt L.ctx [2, 0, 1] name, declaresAt L.ctx [2, 0, 1] (binderName "x" [1]))
    (true, false)

/-- The binding's value is delivered by a call that ends a branch. -/
def branches : Program :=
  { name := "a conditional initializer with a call in one delivery"
    source := programOf (oneFn ++ ["fn main() -> result: u64 pure {", "  let k = 0_u64;", "  let x = 0_u64;",
      "  set x = 5_u64;", "  let y = if k == 0_u64 {", "    let t = 3_u64;", "    give one(v: t);", "  } else {",
      "    give 4_u64;", "  }", "  return y;", "}"])
    watch := []
    sites := some [{ fn := "main", first := [2], count := 2 }] }

#eval show IO Unit from do
  let L ← IO.ofExcept (launched branches [2] 1)
  let name := binderName "y" [3]
  let found := L.writes name
  expect "the delivery" (found.map fun e => (L.installs [3] e, L.madeBy [3] .own e, L.installs [2] e))
    [(true, false, false)]
  expect "the completions" L.completions (found.map (·.1))
  expect "the declaration" (declaresAt L.ctx [3] name) true

def handedOver : Program :=
  { name := "a consumed operand and the result bound from it"
    source := programOf ["nocopy struct Index {", "  value: u64;", "}", "",
      "fn pass(old: Index) -> made: Index pure {", "  return move old;", "}", "",
      "fn main() -> result: u64 pure {", "  let a = Index(value: 1_u64);", "  let x = 0_u64;",
      "  set x = 5_u64;", "  let d = pass(old: move a);", "  return x;", "}"]
    watch := []
    sites := some [{ fn := "main", first := [2], count := 2 }] }

#eval show IO Unit from do
  let L ← IO.ofExcept (launched handedOver [2] 1)
  expect "the consumption" ((L.writes (binderName "a" [0])).map fun e =>
    (L.madeBy [3] .consumed e, L.madeBy [2] .consumed e, L.madeBy [3] .inside e)) [(true, false, false)]
  let found := L.writes (binderName "d" [3])
  expect "the result" (found.map fun e => (L.installs [3] e, L.madeBy [3] .consumed e, L.installs [2] e))
    [(true, false, false)]
  expect "the completions" L.completions (found.map (·.1))

end MemberProbe.CopyCases
