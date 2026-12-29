import Whitefoot.CallProof.ResultCounts
import Whitefoot.MatchProof

/-!
# No strand is stuck for a reason of chapter 9

`step_reason` leaves three places a strand could be stuck for one: its row,
the test of a guard, and a return. A row gives such a reason only at a match
or a forwarding construct (`Laid.ends`), whose operand is a value of its type,
so an arm selects it (`matchDefined`) and the dispatch reads its variant
(`forwardingDefined`); a guard gives none (`Laid.chained`); and a return gives one result for each destination
(`Laid.paid`), a started context's too, since a start that names a destination
is of a function with one result (`Laid.starts_paid`): `CallStepsProgress`.
-/

namespace Kernel
namespace CallProof

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {tc : TypeCells T}

/-- The dispatch clause of ValuesWellTyped at the strand attempting
this step. It requires no next machine or typing on other executions. -/
def DispatchTyped (tc : TypeCells T) (prog : Prog T K) (r : Realization T P)
    (m : Machine P) (s : StrandId) : Prop :=
  ∀ (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T) (t : T),
    m.ended = none → m.strand? s = some st → st.completed = false → st.pending = [] →
    st.mode = .run → st.frames.head? = some fr →
    r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    i ≠ b.normalExit → i ≠ b.returnSink → operandType (b.node i) = some t →
    HandsTyped tc t (r.operand fr.point fr.act) st.reach m.store

omit [TypeSys T] [ContractReads K] in
theorem dispatchTyped_of (values : ValuesWellTyped tc c prog r env)
    {m : Machine P} (reach : Reaches c env (Machine.start c) m) (s : StrandId) : DispatchTyped tc prog r m s :=
  fun st fr fn i f b t => values m s st fr fn i f b t reach

/-- The row of a frame whose strand runs its row next gives no reason of
chapter 9. -/
theorem Laid.row_definedAt (h : Laid prog c r) {m : Machine P} {s : StrandId}
    (values : DispatchTyped tc prog r m s) (exact_ : TypeValuesExact tc r)
    {st : Strand P} (here : m.strand? s = some st)
    (next : m.ended = none ∧ st.completed = false ∧ st.pending = []) (mode : st.mode = .run) {f : Frame P}
    {fs : List (Frame P)} (frames : st.frames = f :: fs) {fn : String} (at_ : At prog r f.point fn) {why : String}
    (stuck : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) : ¬ L6Stuck why := by
  cases at_ with
  | @node fd b i hf hb hs hi =>
    obtain ⟨ni, ok⟩ := h.node hf hb hi
    have real := h.nodes f.point f.act fn i fd b hs hf hb
    have typed : ∀ t, i ≠ b.returnSink → operandType (b.node i) = some t →
        HandsTyped tc t (r.operand f.point f.act) st.reach m.store := fun t ns operand =>
      values st f fn i fd b t next.1 here next.2.1 next.2.2 mode (by rw [frames]; rfl) hs hf hb ni ns operand
    rcases row_reason (h.ends f.act hf hb hs hi) stuck with (other | ⟨_, t, arms, hasElse, node⟩ | ⟨_, how, t, node⟩) |
        other
    · exact other
    · rw [node] at ok
      have ok : err2Check t arms hasElse = none := by simpa [nodeCheck] using ok
      rcases node_match real ni node with calm | ⟨ns, sel, row⟩
      · exact (row_reason calm stuck).elim id id
      · exact matchDefined exact_ ok row (typed t ns (by rw [node]; rfl)) stuck
    · rw [node] at ok
      obtain ⟨good, bad, parts⟩ := forwards_parts ok
      rcases node_forward real ni node with calm | ⟨ns, onOk, onErr, row⟩
      · exact (row_reason calm stuck).elim id id
      · exact forwardingDefined (ev := r.operand f.point f.act) exact_ parts (forwards_one ok) row
          (typed t ns (by rw [node]; rfl)) stuck
    · exact other
  | ended e =>
    rw [(h.members.1 f.point fn e).2.2.2 f.act] at stuck
    have stuck : (RowResult.ok m.store [] (.ret []) : RowResult P) = .stuck why := stuck
    cases stuck
  | @supplied fd hf hb host hs =>
    exact (row_reason ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs) stuck).elim id id

theorem Laid.row_defined (h : Laid prog c r) (values : ValuesWellTyped tc c prog r env)
    (exact_ : TypeValuesExact tc r) {m : Machine P} (reach : Reaches c env (Machine.start c) m) {s : StrandId}
    {st : Strand P} (here : m.strand? s = some st)
    (next : m.ended = none ∧ st.completed = false ∧ st.pending = []) (mode : st.mode = .run) {f : Frame P}
    {fs : List (Frame P)} (frames : st.frames = f :: fs) {fn : String} (at_ : At prog r f.point fn) {why : String}
    (stuck : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) : ¬ L6Stuck why := by
  exact h.row_definedAt (dispatchTyped_of values reach s) exact_ here next mode frames at_ stuck

/-- No strand is stuck for a reason of chapter 9, where each start with a
destination enters a function that returns one value. -/
theorem Laid.progressAt (h : Laid prog c r) (starts : StartsPaid c prog r)
    {m : Machine P} {s : StrandId} {why : String} (values : DispatchTyped tc prog r m s) (exact_ : TypeValuesExact tc r)
    (reach : Reaches c env (Machine.start c) m) (stop : stepStrand c env m s = .stop (.stuck why)) :
    ¬ L6Stuck why := by
  rcases step_reason stop with other | ⟨st, here, ⟨f, fs, next, mode, frames, row⟩ |
      ⟨o, a, seen, next, vs, mode, test⟩⟩
  · exact other
  · have mem := List.mem_of_find?_eq_some here
    have chain := h.chained reach st mem
    rw [frames] at chain
    obtain ⟨fn, at_, _⟩ := chain
    rcases row with stuck | ⟨store, evs, rs, ran, due, count⟩
    · exact h.row_definedAt values exact_ here next mode frames at_ stuck
    · have paid := h.paid starts reach st mem
      rw [frames] at paid
      exact absurd (h.paid_return ⟨_, _, _, _, ran⟩ paid.2.1 due) count
  · have chain := h.chained reach st (List.mem_of_find?_eq_some here)
    rw [mode] at chain
    cases frames : st.frames with
    | nil =>
      rw [frames] at chain
      cases chain
    | cons f fs =>
      rw [frames] at chain
      obtain ⟨_, _, _, _, guard, _⟩ := chain
      exact (test_reason (guard a rfl vs) test).elim id id

theorem Laid.progress (h : Laid prog c r) (starts : StartsPaid c prog r) (values : ValuesWellTyped tc c prog r env)
    (exact_ : TypeValuesExact tc r) {m : Machine P} {s : StrandId} {why : String}
    (reach : Reaches c env (Machine.start c) m) (stop : stepStrand c env m s = .stop (.stuck why)) :
    ¬ L6Stuck why := by
  exact h.progressAt starts (dispatchTyped_of values reach s) exact_ reach stop

/-- A start with a destination enters a function that returns one value: the
clause of `sourceCallEnds` for a start. -/
theorem Laid.starts_paid (h : Laid prog c r) : StartsPaid c prog r := by
  intro f fn e args dest next walk at_ ends
  cases dest with
  | none => exact fun due => (due rfl).elim
  | some d =>
    obtain ⟨reach, s, s', evs, ran⟩ := ends
    cases at_ with
    | @node fd b i hf hb hs hi =>
      rcases (h.ends f.act hf hb hs hi).exec ran with ⟨site, x, callee, _, found, calls⟩ |
          ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, eq, _⟩ | other
      · rcases calls with ⟨_, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩⟩ | ⟨host, e', args', entry, calls⟩
        · cases eq
        · cases eq
        · rcases calls with ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, one, _⟩
          · cases eq
          · cases eq
            exact h.paid_entry found host entry (one rfl).symm
      · cases eq
      · cases eq
      · exact False.elim other.1
    | ended end_ =>
      rw [(h.members.1 f.point fn end_).2.2.2 f.act] at ran
      have ran : (RowResult.ok s [] (.ret []) : RowResult P) = .ok s' evs _ := ran
      cases ran
    | @supplied fd hf hb host hs =>
      rcases ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs).exec ran with ⟨kind, _⟩ | ⟨_, eq, _⟩
      · exact False.elim kind
      · cases eq

/-- ERR-2, ERR-3, FN-1: `CallStepsProgress`. -/
theorem callStepsProgress : CallStepsProgress := by
  intro T K C P _ _ _ _ _ tc prog c r env m s why accepted realized structural members supplied values exact_ _ _ _ reach
    stop
  have h : Laid prog c r := ⟨accepted, realized.1, structural, members, supplied⟩
  exact h.progress h.starts_paid values exact_ reach stop

end CallProof
end Kernel
