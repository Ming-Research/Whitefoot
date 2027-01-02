module

public import Whitefoot.CodeProgress
public import Whitefoot.DescribeProof.LoopHeader
public import Whitefoot.OwnProofs.WritableStates
public import Whitefoot.SafetyPremises.Rows
public import Whitefoot.SafetyProof.HeaderCopies
public import Whitefoot.SafetyProof.LaunchHeader
public import Whitefoot.SafetyProof.MemberOperands

/-! # What a launch takes of its starter

A launch asks of its starter only facts of the frame that launches, at the
machines strictly before the member exists (`StarterFacts`). They speak of one
strand, and of no step of a member and no whole run.

`StarterRows` is what chapter 7 says of a row that frame ran: its reads give
values of the kinds of its node's accesses. The endpoints of a counted loop are
words by it (`headerWords`). -/

@[expose] public section

namespace Kernel.MemberEntry

/-! ## The two words of a loop's header -/

section Walks
variable {T : Type} {tc : TypeCells T}

/-- A value of the word's kind that is a `u64` is in its range. -/
theorem wordRange {x : SourceTypes T} {prm : RowParams} {src : Source} (sound : x.Sound tc prm src) {n : Int}
    (fits : Kind.admitsAt tc (some (.value tc.word)) (.owned (.int 64 false n))) : 0 ≤ n ∧ n < 2 ^ 64 := by
  obtain ⟨z, eq, range⟩ := Owned.isInt_iff.mp ((sound.word _).mp fits)
  cases eq
  simpa [inRange] using range

end Walks

/-! ## The starter's rows -/

variable {R : Reader} {w : Witness R} {src : SourceProgram}

/-- What chapter 7 says of the row frame `f` of strand `x` runs in `u`: each
read gives a value of the kind of its node's access, with the keys of the
source expanded as the row reads them. -/
def RowTyped (w : Witness R) (src : SourceProgram) (u : Machine SourcePt) (x : Strand SourcePt)
    (f : Frame SourcePt) : Prop :=
  ∃ fn i cx input node flat widths, w.nodeOf f.point = some (fn, i) ∧
    nodeAt? (R.cells src) (R.bodies src) (R.answers src) fn i = some (cx, input, node) ∧
    KeyExpansion f.point f.act
      (Walk.sites (codeWalk w.types (R.cells src) (R.code src) f.point f.act)
        (nodeTape sourceWidths cx (w.types.runs fn) input node))
      (Row.keyInputs x.reach ((R.code src).rowAt f.point f.act) u.store)
      (nodeTape sourceWidths cx (w.types.runs fn) input node) flat widths ∧
    RowAnswers (R.cells src) x.reach ((R.code src).rowAt f.point f.act) flat u.store

/-- Every row the starter ran strictly before the launch is typed. -/
def StarterRows (w : Witness R) (src : SourceProgram) (code : Started SiteCode) (env : Env)
    (ms : Nat → Machine SourcePt) (j : Nat) (st : Strand SourcePt) : Prop :=
  ∀ n, n < j → ∀ parent frame fs, (ms n).strand? st.id = some parent → parent.frames = frame :: fs →
    parent.pending = [] → parent.mode = .run → stepBy code env (ms n) st.id = some (ms (n+1)) →
    RowTyped w src (ms n) parent frame

/-- A typed row that completes at a loop's header read two words in range. -/
theorem RowTyped.header {u : Machine SourcePt} {x : Strand SourcePt} {f : Frame SourcePt}
    (typed : RowTyped w src u x f)
    (tables : SourceTyped w.types (R.code src) (R.cells src) (R.answers src) (R.bodies src) w.nodeOf
      (R.functions src) (R.layout src).site)
    {fn : SourceFn} {pi : PosInfo} (info : posInfo fn f.point.pos = some pi)
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ (R.code src).hasMember w = true)
    (phase : f.point.phase = 2) (body : (R.code src).base.source.fn? f.point.fn = some fn)
    (loop : (R.code src).isLoop f.point.fn f.point.pos = true)
    {lower upper : Place} {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    (row : (R.code src).rowAt f.point f.act = headerReads lower upper home names next leave)
    {t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow x.reach ((R.code src).rowAt f.point f.act) u.store [] = .ok t events ctl) :
    UnsignedAt u.store (x.reached lower) ∧ UnsignedAt u.store (x.reached upper) := by
  obtain ⟨n, i, cx, input, node, flat, widths, there, found, keys, answers⟩ := typed
  have sound := tables.rows f.point f.act n i cx input node there found
  obtain ⟨_, rfl⟩ := headerWords sound
    (headerPlan w.types (R.cells src) f.act (noHeaderLaunch role phase) role body phase loop info) keys.expands
  rw [row, headerReads] at answers ran
  unfold RowAnswers at answers
  unfold execRow at ran
  simp only at ran
  split at ran
  case h_2 => cases ran
  rename_i a defined got
  obtain ⟨low, onward⟩ := answers a defined got
  unfold RowAnswers at onward
  unfold execRow at ran
  simp only at ran
  split at ran
  case h_2 => cases ran
  rename_i b defined' got'
  obtain ⟨high, _⟩ := onward b defined' got'
  constructor
  · intro z get
    have same := Option.some.inj (got.symm.trans get)
    subst same
    exact wordRange tables.sound low
  · intro z get
    have same := Option.some.inj (got'.symm.trans get)
    subst same
    exact wordRange tables.sound high

/-- The row at a loop's header, with the places its frame reads the two
endpoints at. -/
theorem headerRowAt {code : Started SiteCode} {frame : Frame SourcePt} {fn : SourceFn} {pi : PosInfo}
    (info : posInfo fn frame.point.pos = some pi)
    (role : frame.point.caller = none ∨ ∃ w, frame.point.caller = some (.member w) ∧ code.code.hasMember w = true)
    (phase : frame.point.phase = 2) (body : code.code.base.source.fn? frame.point.fn = some fn)
    (loop : code.code.isLoop frame.point.fn frame.point.pos = true) :
    ∃ home names next leave, Code.rowAt code frame.point frame.act = headerReads
      (Place.binding (homeIn frame.point.inside frame.act (loopBinder pi.stmt frame.point.pos))
        (loopBinder pi.stmt frame.point.pos))
      (Place.binding (homeIn frame.point.inside frame.act (hiddenName "upper" frame.point.pos))
        (hiddenName "upper" frame.point.pos)) home names next leave := by
  have row := (DescribeProof.Loop.atHeader (b := code) (g := frame) role (.inl phase) body loop).2
  rw [ite_eq_left phase] at row
  unfold DescribeProof.Loop.localPoint at row
  rw [ordinaryHeader fn {frame.point with caller := none} frame.act pi info] at row
  rcases role with plain | ⟨w, member, _⟩
  · have inside : frame.point.inside = none := by simp [SourcePt.inside, plain]
    rw [inside, DescribeProof.Loop.withinFrame] at row
    rw [inside]
    exact ⟨_, _, _, _, row⟩
  · have inside : frame.point.inside = some w := by simp [SourcePt.inside, member]
    have home : ∀ x, w.place frame.act (Place.binding frame.act x) = Place.binding (w.home frame.act x) x :=
      fun x => by simp [MemberAt.place, Place.binding]
    rw [inside, DescribeProof.Loop.withinFrame, nestedHeader, home, home] at row
    rw [inside]
    exact ⟨_, _, _, _, row⟩

/-! ## All a launch takes -/

/-- The state on entry to the node of the point `pt` has the reference `x`, and
nothing has ended its validity. -/
def ValidAt (w : Witness R) (src : SourceProgram) (pt : SourcePt) (x : String) : Prop :=
  ∃ fn i cx input node h, w.nodeOf pt = some (fn, i) ∧
    nodeAt? (R.cells src) (R.bodies src) (R.answers src) fn i = some (cx, input, node) ∧
    input.holders.find? (·.name == x) = some h ∧ h.invalid = none

/-- What the members of a launch need of the frame that launches them, all of it
true strictly before they exist. A member's own steps, and what the whole run
does, are not in it.

- `rows`: the rows the frame ran are typed.
- `saved`: a reference it saved for its members, valid at the launch, still
  selects the places it was read with, by a binding a source event, the begin
  of an atomic statement or a parameter made.
- `held`: the strand holds the object of a state such a reference uses.
- `writable`: where a frame has a statement open that may write its target, the
  target is the first object the strand holds, and the strand is not read-only.
- `words`: the word of each cell a handle of the store names is there. -/
structure StarterFacts (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) : Prop where
  rows : StarterRows w src (R.started src start received) env ms j st
  saved : ∀ x v ts, (x, v) ∈ g.point.refs → ValidAt w src g.point x → v.targets = some ts →
    ∃ root i, (ms j).store.rootExists root = true ∧ Selected root ts v.support i (ms j).trace ∧
      ∀ n r, ReadAt (R.started src start received) env ms j st g x v n r →
        Sourced w src (R.started src start received) env ms root x v ts i n r
  held : ∀ x v ts o, (x, v) ∈ g.point.refs → ValidAt w src g.point x → v.targets = some ts →
    ExitFacts.UsesState ts v.support o → o ∈ st.reach.holding
  writable : ∀ f ∈ readFrames w.nodeOf st.frames, ∀ o,
    WritableStates.WritableAt (w.realized src env start received).run (ms j).trace f o →
    st.reach.readOnly = false ∧ ∃ rest, st.reach.holding = o :: rest
  words : StarterWords w src (ms j) st

#print axioms RowTyped.header
#print axioms headerRowAt

end Kernel.MemberEntry
