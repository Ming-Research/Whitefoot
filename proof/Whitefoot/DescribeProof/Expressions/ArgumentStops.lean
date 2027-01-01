module

public import Whitefoot.DescribeProof.Expressions.UpdateArguments

/-!
# An operation stops while evaluating arguments (#2154)

Separate a stop in an argument from one in the call itself. For a call
or start the walk stops independently of the continuation. After the
target of an update the row can also be run up to its call directly.
The latter test uses the row's store, even where the acts kept the
target that the row took.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments CallPoints

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}

/-- The prefix is empty for ordinary arguments and contains the target
read for the remaining arguments of an update. A direct borrow before
the stop needs a present target just as it does in a value walk. -/
theorem arguments_stop_of_reading (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (listed : (tree, rd, fuel, f.point.pos, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {as : List (String × Tree)} {ps : List (Part (R.setting src))} {n l : Nat}
    (made : PartsOf rd l (as.map (·.2)) (ps.map fun p => (p.2.1, p.2.2.1)))
    (typed : ∀ x ∈ as.map (·.2), x.prod = "atom" ∧ (f.point.pos, written (atomExpr x)) ∈ typedExprs fn)
    (origins : ∀ n ∈ as.map (·.2), RowOrigin R src f fn rd f.point.pos written n)
    {st : State (R.setting src)} {pre : List (Act (R.setting src))} {inputs out : SValuation → Prop}
    {a b : ArrivalAt (R.setting src)} (first : ActsTaken (R.setting src) st pre a b inputs out)
    (edge : EdgeOf R src m prior s f (ps.flatMap (·.2.1)) (st.applyAll pre) b out)
    (placed : NamesPlaced rd.names f.readAct (st.applyAll pre) b out)
    {k : List (String × Held) → Row SourcePt} {acc : List RowEvent}
    (row : RowAt R src m s f strand False
      (withArgs (R.params src) (R.source src) f.readAct rd.names n as k) acc (st.applyAll pre) b)
    (present : OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
      (R.params src) (R.source src) rd.names n (as.map (·.2)) b.store)
    {why : String} (owner : stuckOwner why = some .operations)
    (stop : Walks (Q := SourcePt) strand.reach b.store
        (withArgs (R.params src) (R.source src) f.readAct rd.names n as) (.stops why) ∨
      ∃ u resume q old t, k = enterUpdate u resume q old ∧
        RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
          (withArgs (R.params src) (R.source src) f.readAct rd.names n as k) t acc ∧
        (b.store = t ∨ Took q acc ∧ SameOff q b.store t) ∧
        execRow strand.reach (withArgs (R.params src) (R.source src) f.readAct rd.names n as k) t acc = .stuck why) :
    ∃ before rest act post c values, pre ++ ps.flatMap (·.2.1) = before ++ rest ++ act :: post ∧
      ActsTaken (R.setting src) st before a c inputs values ∧
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) c v →
        UndefinedBefore (R.setting src) (st.applyAll before) v before rest act := by
  have given := H.for_reading (s := s) fn_ listed
    (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
    ready (fun e => e) (fun stands => RowAt.valid stands)
    (fun _ {_ _ _} stands => by
      obtain ⟨u, path, _⟩ := RowAt.stands stands
      exact H.whole s f strand ready found u _ path)
  have taken := arguments_evaluated given.cut (fun i => (operands_taken H.places H.forms H.entries H.selections given i).2)
    (later := []) (fuel := n) (k := k) (acc := acc) made typed origins (by rw [List.append_nil]; exact edge)
    placed row present
  have stopped : WalkTaken (α := List (String × Held)) (st.applyAll pre) (ps.flatMap (·.2.1)) b out
      (fun _ _ => True) (fun _ _ _ => True) [] (.stops why) := by
    rcases stop with walk | ⟨u, resume, q, old, t, eq, path, off, ran⟩
    · obtain ⟨fin, actual, result⟩ := taken.taken
      rw [← Walks.unique walk actual] at result
      exact result
    · have replay : execRow strand.reach
          (withArgs (R.params src) (R.source src) f.readAct rd.names n as k) b.store acc = .stuck why := by
        rcases off with same | ⟨took, same⟩
        · rwa [same]
        have both := row_same_off (takes_apart H.runs H.tries ready found q) _ path took same
        rw [ran] at both
        exact both owner
      cases taken with
      | stops reason walk undefined =>
        have walk : Walks (Q := SourcePt) strand.reach b.store
            (withArgs (R.params src) (R.source src) f.readAct rd.names n as) (.stops reason) := walk
        have equal : (RowResult.stuck reason : RowResult SourcePt) = .stuck why := (walk k acc).symm.trans replay
        cases equal
        exact undefined
      | gives events x y c values walk _ _ _ _ _ =>
        have walk : Walks (Q := SourcePt) strand.reach b.store
            (withArgs (R.params src) (R.source src) f.readAct rd.names n as) (.gives c.store events x) := walk
        rw [walk k acc, eq] at replay
        cases resume with
        | some r => cases replay
        | none =>
          change RowResult.stuck (P := SourcePt) whyNormalExit = .stuck why at replay
          cases replay
          exact absurd owner FormsProof.normalExit_apart
  have whole : WalkTaken (α := List (String × Held)) st (pre ++ ps.flatMap (·.2.1)) a inputs
      (fun _ _ => True) (fun _ _ _ => True) [] (.stops why) :=
    WalkTaken.after (e := .stops why) acc first stopped
  rcases whole owner with site | ⟨_, _, _, _, _, _, nonempty, _⟩
  · exact site
  · exact absurd rfl nonempty

/-- The statement-row interface packages the reading in the call point. -/
theorem arguments_stop (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    {as : List (String × Tree)} {ps : List (Part (R.setting src))} {n l : Nat}
    (made : PartsOf rd l (as.map (·.2)) (ps.map fun p => (p.2.1, p.2.2.1)))
    (typed : ∀ x ∈ as.map (·.2), x.prod = "atom" ∧ (f.point.pos, written (atomExpr x)) ∈ typedExprs fn)
    (origins : ∀ n ∈ as.map (·.2), RowOrigin R src f fn rd f.point.pos written n)
    {st : State (R.setting src)} {pre : List (Act (R.setting src))} {inputs out : SValuation → Prop}
    {a b : ArrivalAt (R.setting src)} (first : ActsTaken (R.setting src) st pre a b inputs out)
    (edge : EdgeOf R src m prior s f (ps.flatMap (·.2.1)) (st.applyAll pre) b out)
    (placed : NamesPlaced rd.names f.readAct (st.applyAll pre) b out)
    {k : List (String × Held) → Row SourcePt} {acc : List RowEvent}
    (row : RowAt R src m s f strand False
      (withArgs (R.params src) (R.source src) f.readAct rd.names n as k) acc (st.applyAll pre) b)
    (present : OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
      (R.params src) (R.source src) rd.names n (as.map (·.2)) b.store)
    {why : String} (owner : stuckOwner why = some .operations)
    (stop : Walks (Q := SourcePt) strand.reach b.store
        (withArgs (R.params src) (R.source src) f.readAct rd.names n as) (.stops why) ∨
      ∃ u resume q old t, k = enterUpdate u resume q old ∧
        RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
          (withArgs (R.params src) (R.source src) f.readAct rd.names n as k) t acc ∧
        (b.store = t ∨ Took q acc ∧ SameOff q b.store t) ∧
        execRow strand.reach (withArgs (R.params src) (R.source src) f.readAct rd.names n as k) t acc = .stuck why) :
    ∃ before rest act post c values, pre ++ ps.flatMap (·.2.1) = before ++ rest ++ act :: post ∧
      ActsTaken (R.setting src) st before a c inputs values ∧
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) c v →
        UndefinedBefore (R.setting src) (st.applyAll before) v before rest act :=
  arguments_stop_of_reading H ready found at_.found at_.listed made typed origins first edge placed row present owner stop

#print axioms arguments_stop

end Kernel.DescribeProof.CallTaken
