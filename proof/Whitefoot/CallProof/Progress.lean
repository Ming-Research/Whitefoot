module

public import Whitefoot.CallProof.ResultCounts
public import Whitefoot.MatchProof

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

@[expose] public section


namespace Kernel
namespace CallProof

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {tc : TypeCells T}

/-- A row at a point of the program gives no reason of chapter 9, where the
value its dispatch is on has the operand's type in the store it runs in. -/
theorem Laid.row_typed (h : Laid prog c r) (exact_ : TypeValuesExact tc r) {store : Store} {reach : StrandReach}
    {f : Frame P} {fn : String} (at_ : At prog r f.point fn)
    (typed : ∀ (i : Nat) (fd : Fn T K) (b : BodyView T) (t : T), r.site f.point = some (fn, i) →
      prog.fn? fn = some fd → fd.body = some b → i ≠ b.normalExit → i ≠ b.returnSink →
      operandType (b.node i) = some t → HandsTyped tc t (r.operand f.point f.act) reach store) {why : String}
    (stuck : execRow reach (Code.rowAt c f.point f.act) store [] = .stuck why) : ¬ L6Stuck why := by
  cases at_ with
  | @node fd b i hf hb hs hi =>
    obtain ⟨ni, ok⟩ := h.node hf hb hi
    have real := h.nodes f.point f.act fn i fd b hs hf hb
    rcases row_reason (h.ends f.act hf hb hs hi) stuck with (other | ⟨_, t, arms, hasElse, node⟩ | ⟨_, how, t, node⟩) |
        other
    · exact other
    · rw [node] at ok
      have ok : err2Check t arms hasElse = none := by simpa [nodeCheck] using ok
      rcases node_match real ni node with calm | ⟨ns, sel, row⟩
      · exact (row_reason calm stuck).elim id id
      · exact matchDefined exact_ ok row (typed i fd b t hs hf hb ni ns (by rw [node]; rfl)) stuck
    · rw [node] at ok
      obtain ⟨good, bad, parts⟩ := forwards_parts ok
      rcases node_forward real ni node with calm | ⟨ns, onOk, onErr, row⟩
      · exact (row_reason calm stuck).elim id id
      · exact forwardingDefined (ev := r.operand f.point f.act) exact_ parts (forwards_one ok) row
          (typed i fd b t hs hf hb ni ns (by rw [node]; rfl)) stuck
    · exact other
  | ended e =>
    rw [(h.members.1 f.point fn e).2.2.2 f.act] at stuck
    have stuck : (RowResult.ok store [] (.ret []) : RowResult P) = .stuck why := stuck
    cases stuck
  | @supplied fd hf hb host hs =>
    exact (row_reason ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs) stuck).elim id id

/-- The row of a frame whose strand runs its row next gives no reason of
chapter 9. -/
theorem Laid.row_defined (h : Laid prog c r) (values : ValuesWellTyped tc c prog r env)
    (exact_ : TypeValuesExact tc r) {m : Machine P} (reach : Reaches c env (Machine.start c) m) {s : StrandId}
    {st : Strand P} (here : m.strand? s = some st)
    (next : m.ended = none ∧ st.completed = false ∧ st.pending = []) (mode : st.mode = .run) {f : Frame P}
    {fs : List (Frame P)} (frames : st.frames = f :: fs) {fn : String} (at_ : At prog r f.point fn) {why : String}
    (stuck : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) : ¬ L6Stuck why :=
  h.row_typed exact_ at_ (fun i fd b t hs hf hb ni ns operand =>
    values m s st f fn i fd b t reach next.1 here next.2.1 next.2.2 mode (by rw [frames]; rfl) hs hf hb ni ns operand)
    stuck

/-- No strand is stuck for a reason of chapter 9, where each start with a
destination enters a function that returns one value. -/
theorem Laid.progress (h : Laid prog c r) (starts : StartsPaid c prog r) (values : ValuesWellTyped tc c prog r env)
    (exact_ : TypeValuesExact tc r) {m : Machine P} {s : StrandId} {why : String}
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
    · exact h.row_defined values exact_ reach here next mode frames at_ stuck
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
