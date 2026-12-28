import Whitefoot.DescribeProof.Expressions.Handles
import Whitefoot.DescribeProof.Expressions.HolderReads

/-!
# A handle's resolution reads before its fetch

Keep the original row's valuation and the precise position of each
access. Only the entry holder is needed again at the waiting frame.
-/

namespace Kernel.DescribeProof

open EventCut

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The last two accesses fetch the handle and write the binder. Every
earlier access matches an entry in the resolution list at its own index. -/
theorem resolution_at (d : RowPart C P Ty) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard])
    (before : d.made < (resolveAccesses d.widths d.context d.input p).length)
    {acc : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access acc value) :
    ∃ sa, (resolveAccesses d.widths d.context d.input p)[d.made]? = some sa ∧ Tries d acc value sa := by
  obtain ⟨plain, sa, index, matched, held, stores⟩ := d.next starts
  refine ⟨sa, ?_, starts, plain, matched, held, stores⟩
  simp only [only, nodeAccesses, nodeAccessesFrom, List.append_nil, evAccesses] at index
  rwa [List.getElem?_append_left before] at index

/-- A whole binding read by the resolution either holds an owned value
or has a valid holder in the input state of this node. -/
theorem resolution_holder (d : RowPart C P Ty) (headers : HeadersMatchTheirStatements d.R)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)} (only : d.node.evs = [.atomicBegin n p guard])
    (before : d.made < (resolveAccesses d.widths d.context d.input p).length)
    {acc : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access acc value)
    {x : String} {h : Held} (read : ReadsBinding d acc x h) :
    h.targets = none ∨ FirstEvent.Valid d.input.holders x := by
  obtain ⟨sa, index, tried⟩ := resolution_at d only before starts
  obtain ⟨I⟩ := inside_at d (pre := []) (post := []) (e := .atomicBegin n p guard)
    headers named states (partBoundariesHold C P Ty d named) only (Nat.zero_le _)
  have clean := I.judged.clean
  simp only [evStep, List.append_eq_nil_iff] at clean
  have ok : accessRejection d.context (d.after []) p = none := by simpa using clean.1
  let rs := resolveAccesses d.widths d.context d.input p
  let tail : List (SAccess Ty) :=
    [⟨.read, resolve d.input p, false, some p, none⟩, ⟨.write, [bindingLoc n], false, none, none⟩]
  have split : accs d [] (.atomicBegin n p guard) =
      rs.take d.made ++ sa :: (rs.drop (d.made + 1) ++ tail) := by
    change rs ++ tail = _
    have eq : rs[d.made]'before = sa := (List.getElem?_eq_some_iff.mp index).2
    have cut : rs = rs.take d.made ++ sa :: rs.drop (d.made + 1) := by
      rw [← eq, ← List.drop_eq_getElem_cons before, List.take_append_drop]
    simpa only [List.append_assoc, List.cons_append] using congrArg (· ++ tail) cut
  have count : d.made = (nodeAccesses d.widths d.context d.input []).length + (rs.take d.made).length := by
    simp [nodeAccesses, nodeAccessesFrom, List.length_take, Nat.min_eq_left (Nat.le_of_lt before), rs]
  have U := bare_usable I split count (fun _ mem => resolveAccesses_read (List.mem_of_mem_take mem))
    (FirstEvent.access ok) (FirstAccess.no_part ok) (I.judged.named p (by simp [Ev.places]))
  exact (U.reads_named read tried (List.mem_of_getElem? index)).imp_right And.left

/-- The point and activation are unchanged across the wait. The
valuation of the waiting machine need not be the earlier valuation. -/
theorem waiting_holder (d : RowPart C P Ty) {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (reach : d.R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) (hf : st.frames = f :: callers)
    (point : f.point = d.f.point) {x : String} (valid : FirstEvent.Valid d.input.holders x) :
    Kernel.refValid m.trace (.binding f.act x) = true := by
  obtain ⟨fn, j, _, _, a, _, _, _, _, _, at_, _, _, state, _, agree, _⟩ :=
    GuardReads.waiting_frame reach live hs hp hm hf
  rw [point, d.point] at at_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj at_)
  rw [d.state] at state
  cases state
  exact holder_trace agree valid

#print axioms resolution_holder
#print axioms waiting_holder

end Kernel.DescribeProof
