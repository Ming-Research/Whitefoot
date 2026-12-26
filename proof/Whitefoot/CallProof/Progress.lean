import Whitefoot.CallProof.Arms
import Whitefoot.CallProof.Handoff
import Whitefoot.CallProof.ResultCounts

/-!
# No strand is stuck for a reason of chapter 9

`step_reason` leaves three places a strand could be stuck for one: its row,
the test of a guard, and a return. A row gives such a reason only at a match
or a forwarding construct (`Laid.ends`), whose operand is a value of its type,
so an arm selects it and the dispatch reads its variant; a guard gives none
(`Laid.chained`); and a return gives one result for each destination
(`Laid.paid`), a started context's too, since a start that names a destination
is of a function with one result (`Laid.starts_paid`): `CallStepsProgress`.
-/

namespace Kernel
namespace CallProof

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env}

omit [DecidableEq T] [ContractReads K] in
/-- A row stuck for a reason of chapter 9 in a continuation of its evaluation
is stuck there at a value of its operand's type. -/
theorem Laid.handed {m : Machine P} (reach : Reaches c env (Machine.start c) m)
    (values : ValuesWellTyped c prog r env) {st : Strand P} (mem : st ∈ m.strands) {f : Frame P} {fs : List (Frame P)}
    (frames : st.frames = f :: fs) {fn : String} {i : Nat} {fd : Fn T K} {b : BodyView T}
    (hs : r.site f.point = some (fn, i)) (hf : prog.fn? fn = some fd) (hb : fd.body = some b) {t : T}
    (operand : operandType (b.node i) = some t) {ev : (Held → Row P) → Row P} {k : Held → Row P}
    (row : Code.rowAt c f.point f.act = ev k) (evaluates : Evaluates (fun _ => True) ev) {why : String}
    (stuck : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) :
    ¬ L6Stuck why ∨ ∃ v s acc, TypeSys.values t v ∧ execRow st.reach (k (.owned v)) s acc = .stuck why := by
  obtain ⟨ev', same, reaches, exec⟩ := uniform (evaluates k)
  rw [row] at stuck
  rcases exec st.reach m.store [] why stuck with own | ⟨x, s, acc, _, stuck, all⟩
  · exact .inl (own.elim id id)
  · obtain ⟨v, rfl, typed⟩ := values m st f fn i fd b t ev' k s acc x reach mem (by rw [frames]; rfl) hs hf hb operand
      (row.trans same.symm) reaches ((all _).trans rfl)
    exact .inr ⟨v, s, acc, typed, stuck⟩

/-- The row of a frame gives no reason of chapter 9. -/
theorem Laid.row_defined (h : Laid prog c r env) (values : ValuesWellTyped c prog r env) (exact_ : TypeValuesExact r)
    {m : Machine P} (reach : Reaches c env (Machine.start c) m) {st : Strand P} (mem : st ∈ m.strands) {f : Frame P}
    {fs : List (Frame P)} (frames : st.frames = f :: fs) {fn : String} (at_ : At prog r f.point fn) {why : String}
    (stuck : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) : ¬ L6Stuck why := by
  cases at_ with
  | @node fd b i hf hb hs hi =>
    obtain ⟨ni, ok⟩ := h.node hf hb hi
    have real := h.realized.1 f.point f.act fn i fd b hs hf hb
    rcases row_reason (h.ends f.act hf hb hs hi) stuck with (other | ⟨_, t, arms, hasElse, node⟩ | ⟨_, mode, t, node⟩) |
        other
    · exact other
    · rw [node] at ok
      have ok : err2Check t arms hasElse = none := by simpa [nodeCheck] using ok
      rcases node_match real ni node with calm | ⟨ev, sel, row, evaluates, ends⟩
      · exact (row_reason calm stuck).elim id id
      · rcases Laid.handed reach values mem frames hs hf hb (by rw [node]; rfl) row evaluates stuck with
          other | ⟨v, s, acc, typed, stuck⟩
        · exact other
        · rcases row_reason (ends (.owned v)) stuck with (⟨_, w, eq, none_⟩ | other) | other
          · cases eq
            rw [arms_cover exact_ ok typed] at none_
            cases none_
          · exact other
          · exact other
    · rw [node] at ok
      obtain ⟨good, bad, parts⟩ := forwards_parts ok
      rcases node_forward real ni node with calm | ⟨ev, onOk, onErr, row, evaluates, ⟨dest, rest, writes, ends⟩, ret,
        same, returns⟩
      · exact (row_reason calm stuck).elim id id
      · rcases Laid.handed reach values mem frames hs hf hb (by rw [node]; rfl) row evaluates stuck with
          other | ⟨v, s, acc, typed, stuck⟩
        · exact other
        · obtain ⟨heap, tag, x, rfl, known⟩ := (exact_ t v typed).2.2 good bad parts
          have calm : Calm (fun _ => True) (propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr
              (.owned (.agg heap tag (.full x .nil)))) := by
            by_cases success : tag = r.okTag
            · have to : propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr
                  (.owned (.agg heap tag (.full x .nil))) = onOk x := by simp [propagateCont, forwardOutcome, success]
              rw [to, writes]
              exact .write _ _ _ (ends_mono (fun _ _ => trivial) (fun _ h => h) ends)
            · have failure : tag = r.errTag := known.resolve_left success
              have to : propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr
                  (.owned (.agg heap tag (.full x .nil))) = onErr (.owned (.agg heap tag (.full x .nil))) := by
                simp only [propagateCont, forwardOutcome, ite_eq_right success, ite_eq_left failure]
              rw [to, same]
              refine ends_mono (fun _ _ => trivial) (fun _ h => h) (returnsWith_ends returns ?_)
              rw [forwards_one ok]
              rfl
          exact (row_reason calm stuck).elim id id
    · exact other
  | ended e =>
    rw [(h.members.1 f.point fn e).2.2.2 f.act] at stuck
    have stuck : (RowResult.ok m.store [] (.ret []) : RowResult P) = .stuck why := stuck
    cases stuck
  | @supplied fd hf hb host hs =>
    exact (row_reason ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs) stuck).elim id id

/-- No strand is stuck for a reason of chapter 9, where each start with a
destination enters a function that returns one value. -/
theorem Laid.progress (h : Laid prog c r env) (starts : StartsPaid c prog r) (values : ValuesWellTyped c prog r env)
    (exact_ : TypeValuesExact r) {m : Machine P} {s : StrandId} {why : String}
    (reach : Reaches c env (Machine.start c) m) (stop : stepStrand c env m s = .stop (.stuck why)) :
    ¬ L6Stuck why := by
  rcases step_reason stop with other | ⟨st, here, ⟨f, fs, mode, frames, row⟩ | ⟨o, a, seen, next, vs, mode, test⟩⟩
  · exact other
  · have mem := List.mem_of_find?_eq_some here
    have chain := h.chained reach st mem
    rw [frames] at chain
    obtain ⟨fn, at_, _⟩ := chain
    rcases row with stuck | ⟨store, evs, rs, ran, due, count⟩
    · exact h.row_defined values exact_ reach mem frames at_ stuck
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
theorem Laid.starts_paid (h : Laid prog c r env) : StartsPaid c prog r := by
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
  intro T K C P _ _ _ _ prog c r env m s why accepted realized structural members supplied values exact_ _ _ _ reach
    stop
  have h : Laid prog c r env := ⟨accepted, realized, structural, members, supplied⟩
  exact h.progress h.starts_paid values exact_ reach stop

end CallProof
end Kernel
