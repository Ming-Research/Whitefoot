module

public import Whitefoot.Attempts
public import Whitefoot.MemberTurns
public import Whitefoot.MemberView

/-!
# A member's row as the source's statements read it

A member that is not a call runs the reaching activation's statements in an
activation of its own. A binding it declares stands in the store under its own
activation, while its node names the binding in the activation that reached
the site (`Frame.readAct`). On the machine's own store the two do not meet:
for `let a = 1_u64; store(slot: &a, value: 3_u64);` in a counted loop that is a
site, neither `attemptRealizes` nor `frameRealizes` holds of the call's row
(`Fixtures/ReadBodyLaunches.lean`). So the node is compared with the row of the
frame as the source has it (`Frame.asStatement`), at the store with the names
exchanged (`Machine.asStatements`). The control is compared by the rules of
`MemberTurns.lean`.

The frames below the row are read as they are: `readFrames` already puts a
member in the place of the activation it is a statement of.

Where no frame is a member's but calls, and none launches another member, this
is the comparison at the machine itself (`rowsAttemptTheirStatement_iff`,
`statementRealizes_plain`). That condition is on the points
(`Machine.CallMembersOnly`): `Realized.MemberFree` speaks of the activation a
frame is read in and does not give it.
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-- A member as its rows read the activation that reached the site, with the
bindings declared outside it still known. The last row of a member ends the
scopes of its own bindings alone, and the body has a node after the run that
ends the others. `MemberAt.whole` forgets which they are, since the source
without the run ends all of them in that row. -/
def MemberAt.atSite (w : MemberAt) : MemberAt := { w.whole with outer := w.outer.map fun x => (x.1, w.base) }

/-- A point of a member as chapter 7's body has it. -/
def SourcePt.atSite (names : Root → Root) (pt : SourcePt) : SourcePt :=
  match pt.caller with
  | some (.member w) => { pt with caller := some (.member w.atSite) }
  | some (.launch range refs inside) =>
    { pt with caller := some (.launch range (refs.map fun x => (x.1, x.2.renamed names)) (inside.map MemberAt.atSite)) }
  | _ => pt

theorem SourcePt.atSite_plain {names : Root → Root} {pt : SourcePt} (plain : pt.inside = none) :
    pt.atSite names = pt.asStatement names := by
  obtain ⟨fn, pos, phase, caller⟩ := pt
  cases caller with
  | none => rfl
  | some role =>
    cases role with
    | call act => rfl
    | member w => cases plain
    | launch range refs inside =>
      change inside = none at plain
      subst plain
      rfl

/-- A frame of a machine as the source has it, for the bodies with launches. -/
def Machine.statementFrame (m : Machine SourcePt) (f : Frame SourcePt) : Frame SourcePt :=
  { f.asStatement (viewNames m.running) with point := f.point.atSite (viewNames m.running) }

namespace Realized

variable (R : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt)

/-- The store with the names the source's statements have. -/
def statementStore : Store := (m.asStatements R.code.code).store

/-- The machine at that store. Its strands, trace and counts are its own. -/
def statementMachine : Machine SourcePt := { m with store := R.statementStore m }

/-- The row of a frame as the source has it. -/
def statementRow (f : Frame SourcePt) : Row SourcePt :=
  Code.rowAt R.code (m.statementFrame f).point (m.statementFrame f).act

/-- What that row gives where it executes in `m`. -/
def statementResult (st : Strand SourcePt) (f : Frame SourcePt) : RowResult SourcePt :=
  execRow st.reach (R.statementRow m f) (R.statementStore m) []

/-- The store after the first accesses of that row. -/
def statementBefore (st : Strand SourcePt) (f : Frame SourcePt) : Nat → Option Store :=
  rowStoreBefore R.code (R.statementMachine m) st (m.statementFrame f)

/-- The outer references the row reads where it is the header of a counted
loop that is a site and the range is not empty. -/
def headerNames (f : Frame SourcePt) : List String :=
  R.code.code.headerNames (R.statementStore m) (m.statementFrame f).act (m.statementFrame f).point

end Realized

/-- What `RowsAttemptTheirNode` says at one running frame, of the frame as the
source's statements have it: each access its row attempts there is its node's
next, and the row saves the references its node prepares. The header of a
counted loop that is a site goes on to read the outer references its loop
names. The valuation is of the machine's own frame, as the witness gives it. -/
def StatementAttempts (R : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt)
    (f : Frame SourcePt) (c : Ctx Ty) (a : AState Ty) (node : Node Ty) : Prop :=
  (R.statementRow m f).attemptsAll st.reach
      (attemptRealizes c R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames) (R.val m f) (R.statementStore m)
        (m.statementFrame f).readAct (R.statementBefore m st f) a (node.preparing (R.headerNames m f)))
      (R.statementStore m) [] = true ∧
    (R.statementRow m f).attemptsAll st.reach
      (fun row now _ => savesPrepared (m.statementFrame f).readAct node row now) (R.statementStore m) [] = true

/-- `RowsAttemptTheirNode` for a code with members: at every running frame of an
execution that has taken no permission, the row of the frame's statement
attempts what its node lists. -/
def RowsAttemptTheirStatement (R : Realized (Started SiteCode) SourcePt Ty) : Prop :=
  ∀ (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat) (c : Ctx Ty)
    (a : AState Ty) (node : Node Ty),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) → StatementAttempts R m st f c a node

/-- Whether the row of a frame's statement realizes the node `at_`, above the
frames `rest` of its strand.

- A row that launches members of which some are no calls makes no access, and
  meets `MemberControl.launches`.
- Any other row realizes the node (`frameRealizesAt`), where a member's end
  stands for the statement that follows the member. The header of a counted
  loop that is a site is compared in two parts, which together are the whole
  row: its first two reads with the node, and the reads after them with the
  outer references its loop names. It saves what it read (`savesRange`). -/
def statementRealizesAt (R : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt)
    (f : Frame SourcePt) (rest : List (Frame SourcePt)) (fn : Nat) (at_ : Ctx Ty × AState Ty × Node Ty)
    (res : RowResult SourcePt) : Bool :=
  let g := m.statementFrame f
  if res.launchesOthers then
    match res with
    | .ok store evs (.overlap ms _ next) =>
      evs.isEmpty &&
        MemberControl.launches R.tc R.code.code store at_.1.body fn R.nodeOf g (m.counts f.origin).started at_.2.2 ms next
    | _ => false
  else
    frameRealizesAt (some (at_.1, at_.2.1, at_.2.2.preparing (R.headerNames m f))) (R.val m f) R.prog
        (R.nodeOf.forFrame f) fn (R.statementStore m) (R.statementBefore m st f) g rest (m.counts f.origin).started res &&
      (!((R.code.code.headerRange (R.statementStore m) g.act g.point).isSome || res.iterates) ||
        savesRange at_.1 at_.2.1 g.act (R.code.code.headerRange (R.statementStore m) g.act g.point)
          (R.headerNames m f) res)

/-- Whether the row of a frame's statement realizes node `j` of function `fn`
(`frameRealizes`), above the frames `rest` of its strand. -/
def StatementRealizes (R : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt)
    (f : Frame SourcePt) (rest : List (Frame SourcePt)) (fn j : Nat) : Prop :=
  (nodeAt? R.tc R.prog R.pr fn j).any (fun at_ => statementRealizesAt R m st f rest fn at_ (R.statementResult m st f)) =
    true

/-- At each machine of an execution that has taken no permission, the row of a
running frame's statement realizes the frame's node. Part L2's construct table
owes it (#1225), as it owes `RowsRealize` for the rows of an execution without
members. -/
def StatementsRealizeTheirNode (R : Realized (Started SiteCode) SourcePt Ty) : Prop :=
  ∀ (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (rest : List (Frame SourcePt))
    (fn j : Nat),
    OrderedFrame R.code R.env m s st f → st.frames = f :: rest → R.nodeOf f.point = some (fn, j) →
    StatementRealizes R m st f rest fn j

/-! ## Machines whose members are calls -/

/-- No frame of a machine is a member's but a call's, none is about to launch
another member, and none is the header of a counted loop about to launch its
iterations. -/
def Machine.CallMembersOnly (c : Started SiteCode) (m : Machine SourcePt) : Prop :=
  ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.inside = none ∧ c.code.headerRange m.store f.act f.point = none ∧
    (execRow st.reach (Code.rowAt c f.point f.act) m.store []).launchesOthers = false ∧
    (execRow st.reach (Code.rowAt c f.point f.act) m.store []).iterates = false

section
variable {R : Realized (Started SiteCode) SourcePt Ty} {m : Machine SourcePt} {st : Strand SourcePt}
  {f : Frame SourcePt}

theorem Machine.CallMembersOnly.inside {c : Started SiteCode} {m : Machine SourcePt} (h : m.CallMembersOnly c) :
    ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none :=
  fun u hu g hg => (h u hu g hg).1

omit [DecidableEq Ty] in
theorem Realized.statementStore_plain (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none) :
    R.statementStore m = m.store :=
  Machine.asStatements_store plain

omit [DecidableEq Ty] in
theorem Realized.statementMachine_plain (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none) :
    R.statementMachine m = m := by
  unfold Realized.statementMachine
  exact congrArg (fun s => ({ m with store := s } : Machine SourcePt)) (Realized.statementStore_plain (R := R) plain)

theorem Machine.statementFrame_plain (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none)
    (here : f.point.inside = none) : m.statementFrame f = f := by
  unfold Machine.statementFrame
  rw [Machine.running_plain plain, SourcePt.atSite_plain here]
  exact Frame.asStatement_plain here

omit [DecidableEq Ty] in
theorem Realized.statementRow_plain (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none)
    (here : f.point.inside = none) : R.statementRow m f = Code.rowAt R.code f.point f.act := by
  unfold Realized.statementRow
  rw [Machine.statementFrame_plain plain here]

omit [DecidableEq Ty] in
theorem Realized.statementResult_plain (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none)
    (here : f.point.inside = none) :
    R.statementResult m st f = execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] := by
  unfold Realized.statementResult
  rw [Realized.statementRow_plain plain here, Realized.statementStore_plain plain]

omit [DecidableEq Ty] in
theorem Realized.statementBefore_plain (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none)
    (here : f.point.inside = none) : R.statementBefore m st f = rowStoreBefore R.code m st f := by
  unfold Realized.statementBefore
  rw [Realized.statementMachine_plain plain, Machine.statementFrame_plain plain here]

omit [DecidableEq Ty] in
theorem Realized.headerNames_plain (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none)
    (here : f.point.inside = none) (range : R.code.code.headerRange m.store f.act f.point = none) :
    R.headerNames m f = [] := by
  simp only [Realized.headerNames, SiteCode.headerNames, Realized.statementStore_plain plain,
    Machine.statementFrame_plain plain here, range, Option.isSome_none, Bool.false_eq_true, ite_false]

/-- Without members but calls, the statement's row attempts what the frame's
own does. -/
theorem statementAttempts_plain {c : Ctx Ty} {a : AState Ty} {node : Node Ty} (plain : m.CallMembersOnly R.code)
    (strand : st ∈ m.strands) (frame : f ∈ st.frames) :
    StatementAttempts R m st f c a node ↔
      ((Code.rowAt R.code f.point f.act).attemptsAll st.reach
        (attemptRealizes c R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct
          (rowStoreBefore R.code m st f) a node) m.store [] = true ∧
        (Code.rowAt R.code f.point f.act).attemptsAll st.reach
          (fun row now _ => savesPrepared f.readAct node row now) m.store [] = true) := by
  have here := plain st strand f frame
  unfold StatementAttempts
  rw [Realized.statementRow_plain plain.inside here.1, Realized.statementStore_plain plain.inside,
    Machine.statementFrame_plain plain.inside here.1, Realized.statementBefore_plain plain.inside here.1,
    Realized.headerNames_plain plain.inside here.1 here.2.1, Node.preparing_nil]

theorem statementRealizes_plain {rest : List (Frame SourcePt)} {fn j : Nat} (plain : m.CallMembersOnly R.code)
    (strand : st ∈ m.strands) (frame : f ∈ st.frames) :
    StatementRealizes R m st f rest fn j ↔
      frameRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store (rowStoreBefore R.code m st f) f rest
        (m.counts f.origin).started (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  obtain ⟨here, range, others, iterates⟩ := plain st strand f frame
  unfold StatementRealizes frameRealizes
  rw [Realized.statementResult_plain plain.inside here]
  cases found : nodeAt? R.tc R.prog R.pr fn j with
  | none => exact Iff.rfl
  | some at_ =>
    obtain ⟨c, a, node⟩ := at_
    rw [Option.any_some]
    simp only [statementRealizesAt, others, Realized.statementStore_plain plain.inside,
      Machine.statementFrame_plain plain.inside here, Realized.statementBefore_plain plain.inside here,
      Realized.headerNames_plain plain.inside here range, Node.preparing_nil, NodeMap.forFrame_plain here, range, iterates,
      Option.isSome_none, Bool.or_self, Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_eq_true, ite_false]

/-- In an execution whose members are calls, the two statements are one. -/
theorem rowsAttemptTheirStatement_iff
    (plain : ∀ m, Reaches R.code R.env (Machine.start R.code) m → m.CallMembersOnly R.code) :
    RowsAttemptTheirStatement R ↔ RowsAttemptTheirNode R := by
  have mine : ∀ {m : Machine SourcePt} {s st f}, OrderedFrame R.code R.env m s st f → st ∈ m.strands ∧ f ∈ st.frames := by
    intro m s st f run
    obtain ⟨⟨_, _, found, _, _, _, frames⟩, _⟩ := run
    exact ⟨List.mem_of_find?_eq_some found, by rw [frames]; exact List.mem_cons_self⟩
  constructor
  · intro h m s st f fn j c a node run point found
    exact (statementAttempts_plain (plain m run.1.1) (mine run).1 (mine run).2).mp
      (h m s st f fn j c a node run point found)
  · intro h m s st f fn j c a node run point found
    exact (statementAttempts_plain (plain m run.1.1) (mine run).1 (mine run).2).mpr
      (h m s st f fn j c a node run point found)

end

end Kernel
