module

public import Whitefoot.SafetyProof.Ordered
public import Whitefoot.OwnProofs.NamedAnswers
public import Whitefoot.OwnProofs.NamedBindings
public import Whitefoot.SafetyProof.MemberOwnership

/-! # Ordered answers and the locations of member accesses -/

@[expose] public section


namespace Kernel.SafetyAssembly.Input

open PrefixInduction MemberSelections

variable {R : Reader} {i : Input R} {d : Reading R}

theorem Done.memberAnswerAt {ms : Nat → Event} {n s st f k j v q}
    (done : i.Done d i.sourceStore (ms n) (prior ms n))
    (run : RunTo i.code i.env ms n) (other : ¬ i.OwnReads (ms n))
    (frame : RunningFrame i.code i.env (ms n) s st f) (node : d.nodes f.point = some (k, j))
    (keys : KeyVals (d.ownVal (ms n) f) v) (yes : R.answers i.src k j q = true) :
    q.answerHolds (R.cells i.src) v (i.sourceStore (ms n)) f.readAct = true :=
  InOrder.answerAt (tc := R.cells i.src) (val := d.ownVal) (pr := R.answers i.src)
    (nodes := d.nodes) (source := i.sourceStore (ms n)) (done.forMember run other).1 frame node keys yes

/-- The row-entry selection follows the home of each name. A reference
parameter may use its saved entry binding instead of the member's own root. -/
theorem memberSelection (i : Input R) {m : Event} {f : Frame SourcePt}
    {xs ys : List (ActId × MemberAt)} {w : MemberAt}
    (running : m.running = xs ++ (f.act, w) :: ys)
    (apart : ∀ y ∈ xs ++ ys, w.ApartFrom f.act y) (base : f.readAct = w.base)
    (sites : (R.code i.src).sites.isEmpty = false)
    (live : ∀ r, m.store.rootExists (viewNames m.running r) = m.store.rootExists r)
    {v : Valuation} {p : RPlace R.BodyTy} {actual : Sel}
    (hit : concretize (R.cells i.src) v m.store (rootAct (w.home f.act) w.base p.root) p = some actual) :
    i.SelectionAt m f v p actual := by
  have seen := Store.named (ok := fun _ => True) (viewNames_injective _) live (fun _ _ _ => trivial)
  unfold SelectionAt sourceStore Machine.asStatements
  rw [base, sites]
  exact MemberSelections.selectionAt seen (viewNames_rootMap _) (viewNames_injective _)
    (memberRoots running apart) hit

/-- Use the actual row prefix, including unsuccessful attempts. The
access count fixes the intermediate store for every initial part of p. -/
theorem memberAccess (i : Input R) {m : Event} {f : Frame SourcePt}
    {xs ys : List (ActId × MemberAt)} {w : MemberAt}
    (running : m.running = xs ++ (f.act, w) :: ys)
    (apart : ∀ y ∈ xs ++ ys, w.ApartFrom f.act y) (base : f.readAct = w.base)
    {ok D C reach u}
    (pair : NamedRows (viewNames m.running) ok D C reach m.store (i.sourceStore m)
      (Code.rowAt i.code f.point f.act) u)
    {row now es a value} (pre : RowPrefix reach (Code.rowAt i.code f.point f.act) m.store row now es)
    (next : row.attempt reach = .access a value) (v : Valuation) (p : RPlace R.BodyTy) :
    let g := viewNames m.running
    ∃ src viewed, RowPrefix reach u (i.sourceStore m) src viewed (es.map (RowEvent.renamed g)) ∧
      u.storeBefore reach f.point (i.sourceStore m) (RowEvent.accesses es).length = some viewed ∧
      src.attempt reach = .access (a.renamed g) (value.map (Held.renamed g)) ∧
      src.claimed reach viewed = (row.claimed reach now).map (Held.renamed g) ∧
      ∀ n actual, concretize (R.cells i.src) v now (rootAct (w.home f.act) f.readAct p.root)
          (p.take n) = some actual →
        ∃ selected, concretize (R.cells i.src) v viewed f.readAct (p.take n) = some selected ∧
          selected.capture [] = (actual.capture []).renamed g := by
  rw [base]
  exact pair.selectionBefore (memberRoots running apart) pre next f.point (R.cells i.src) v p

/-- Activation equality alone cannot justify replacing a store. Isolate
the remaining case where a frame reads its own activation during a rename. -/
theorem Answers.inSource {m} (answers : i.Answers d i.sourceStore m)
    (changed : i.OwnReads m → i.sourceStore m ≠ m.store → i.AnswersAt d (i.sourceStore m) m) :
    AnswersIn i.code i.env (R.cells i.src) (R.answers i.src) d.nodes d.ownVal m (i.sourceStore m) := by
  by_cases own : i.OwnReads m
  · by_cases same : i.sourceStore m = m.store
    · rw [same]
      exact answers.plain own
    exact changed own same
  exact answers.member own

theorem Done.answersIn {m xs} (done : i.Done d i.sourceStore m xs)
    (changed : i.OwnReads m → i.sourceStore m ≠ m.store → i.AnswersAt d (i.sourceStore m) m) :
    AnswersIn i.code i.env (R.cells i.src) (R.answers i.src) d.nodes d.ownVal m (i.sourceStore m) :=
  done.answers.inSource changed

/-- A changed store requires a member somewhere in the stack. This
does not assume that the frame is currently a running top. -/
theorem changedMember (i : Input R) {m : Event} (diff : i.sourceStore m ≠ m.store) :
    ∃ st ∈ m.strands, ∃ f ∈ st.frames, f.point.inside ≠ none := by
  apply Classical.byContradiction
  intro absent
  have plain : ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.inside = none := by
    intro st hs f hf
    exact Classical.byContradiction fun h => absent ⟨st, hs, f, hf, h⟩
  apply diff
  unfold sourceStore Machine.asStatements
  split
  · rfl
  · change m.asSource.store = m.store
    exact congrArg Machine.store (Machine.asSource_plain plain)

open InOrder InOrder.Numbering

theorem orderedAnswers {sizes : Extra} {last : Event}
    (ordered : InOrder.Ordered (i.real d) sizes last)
    (past : i.Past d i.sourceStore last) {xs} (done : i.Done d i.sourceStore last xs)
    {m s st f fn j} (running : (inOrder (i.real d) sizes last).Running m s st f)
    (node : (inOrder (i.real d) sizes last).nodeOf f.point = some (fn, j)) :
    ∃ u, m = InOrder.project (ofExtra sizes) d.nodes u ∧
      InOrder.Passed (i.real d) sizes last u ∧ NoneTaken u ∧
      ∀ v, KeyVals ((inOrder (i.real d) sizes last).val m f) v → ∀ q, R.answers i.src fn j q = true →
        q.answerHolds (R.cells i.src) v (i.sourceStore u) f.act = true := by
  refine ordered.answersIn i.sourceStore ?_ running node
  intro u through _
  rcases through with ⟨reach, b, src, edge, rest⟩ | ⟨_, rfl⟩
  · obtain ⟨ys, run⟩ := ReadyArrivalsProof.execution_of_reaches reach
    have previous := (past u b src reach edge rest ys run).1
    exact previous.answersIn previous.answers.changed
  · exact done.answersIn done.answers.changed

/-- At a member, a callee or a resumed frame use the homes of this
turn. Never reuse the renaming that applied before the return. -/
theorem Done.selectedAnswer {ms : Nat → Event} {n s st f k j v q}
    (done : i.Done d i.sourceStore (ms n) (prior ms n))
    (turn : MemberOwnership.Turn i.code i.env ms n s st f)
    (node : d.nodes f.point = some (k, j))
    (keys : KeyVals (d.ownVal (ms n) f) v) (yes : R.answers i.src k j q = true)
    {ok D C u} (pair : MemberOwnership.Rows i.code (ms n) st f ok D C u)
    {p : RPlace R.BodyTy} {actual : Sel}
    (hit : concretize (R.cells i.src) v (ms n).store
      (rootAct (homeIn f.point.inside f.act) f.readAct p.root) p = some actual) :
    q.answerHolds (R.cells i.src) v (i.sourceStore (ms n)) f.readAct = true ∧
      i.SelectionAt (ms n) f v p actual :=
  turn.answer (tc := R.cells i.src) (pr := R.answers i.src) (nodes := d.nodes) (val := d.ownVal)
    (fun _ _ => done.answersIn done.answers.changed) node keys yes pair hit

open DescribeProof.Loop in
/-- A resumed query and the name handed back to its frame use the same
source store. Only writes after the last occurrence have to spare it. -/
theorem Done.returnedAnswer {ms : Nat → Event} {n s st f k j v q}
    (done : i.Done d i.sourceStore (ms n) (prior ms n))
    (turn : MemberOwnership.Turn i.code i.env ms n s st f)
    (node : d.nodes f.point = some (k, j))
    (keys : KeyVals (d.ownVal (ms n) f) v) (yes : R.answers i.src k j q = true)
    {ok D C u} (pair : MemberOwnership.Rows i.code (ms n) st f ok D C u)
    {p : RPlace R.BodyTy} {actual : Sel}
    (hit : concretize (R.cells i.src) v (ms n).store
      (rootAct (homeIn f.point.inside f.act) f.readAct p.root) p = some actual)
    {w : MemberAt} {own : ActId} {x : String} {names later : List String} {before after : Store}
    (outer : w.outer = outerNames f.point.inside f.act names) (mem : x ∈ names)
    (hand : Handed w own (x :: later) before after) (last : x ∉ later)
    (kept : (ms n).store.root? (.binding (w.owner own x) x) = after.root? (.binding (w.owner own x) x)) :
    q.answerHolds (R.cells i.src) v (i.sourceStore (ms n)) f.readAct = true ∧
    i.SelectionAt (ms n) f v p actual ∧
    ∃ h, before.get? (Place.binding own x) = some h ∧
      (i.sourceStore (ms n)).root? (.binding f.readAct x) =
        (if departing own h then before.root? (.binding (w.owner own x) x) else some h).map
          (Held.renamed (viewNames (ms n).running)) := by
  obtain ⟨answer, selected⟩ := done.selectedAnswer turn node keys yes pair hit
  exact ⟨answer, selected, turn.returned pair outer mem hand last kept⟩

#print axioms Done.returnedAnswer

/-- The source row must have its operands and destinations at each
prefix, including a first failed attempt on the machine. -/
theorem Done.rowProgress {ms : Nat → Event} {n s st f}
    (done : i.Done d i.sourceStore (ms n) (prior ms n))
    (turn : MemberOwnership.Turn i.code i.env ms n s st f)
    {ok D C u} (pair : MemberOwnership.Rows i.code (ms n) st f ok D C u)
    (refusal : ∀ why ctl, D why ctl → stuckOwner why ≠ some .ownership)
    (access : i.Coverage (ms n) (prior ms n) → i.AnswersAt d (i.sourceStore (ms n)) (ms n) →
      ∀ row now es, RowPrefix st.reach u (i.sourceStore (ms n)) row now es →
        MemberOwnership.Available st.reach now row)
    {why} (stop : execRow st.reach (Code.rowAt i.code f.point f.act) (ms n).store [] = .stuck why) :
    stuckOwner why ≠ some .ownership :=
  turn.progress pair refusal (fun _ _ => access done.covered (done.answersIn done.answers.changed)) stop

#print axioms Done.selectedAnswer
#print axioms Done.rowProgress
#print axioms changedMember
#print axioms orderedAnswers
#print axioms Done.memberAnswerAt
#print axioms memberSelection
#print axioms memberAccess

end Kernel.SafetyAssembly.Input
