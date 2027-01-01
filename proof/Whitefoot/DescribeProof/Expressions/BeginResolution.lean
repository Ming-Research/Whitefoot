module

public import Whitefoot.DescribeProof.Expressions.Handles
public import Whitefoot.DescribeProof.Expressions.HolderReads

/-!
# The references a begin reads to find its handles

Keep the original row's valuation and the precise position of each
access. Only the entry holder is needed again at the waiting frame.
-/

@[expose] public section


namespace Kernel.DescribeProof

open EventCut

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

open PlaceReads FirstAccess in
/-- A whole binding read by the row of a begin either holds an owned value
or has a valid holder in the input state of this node, whichever of the
statement's handles the read is for. -/
theorem resolution_holder (d : RowPart C P Ty) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    {n : String} {p : RPlace Ty} {guard : AtomicHead Ty} (only : d.node.evs = [.atomicBegin n p guard])
    {acc : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access acc value)
    {x : String} {h : Held} (read : ReadsBinding d acc x h) :
    h.targets = none ∨ FirstEvent.Valid d.input.holders x := by
  obtain ⟨sa, marked, index, matched, held, stores, _⟩ := d.next starts
  have T : Tries d acc value sa := ⟨starts, marked, matched, held, stores⟩
  obtain ⟨pre, e, post, left, right, split, inside, count⟩ :=
    nodeAccesses_at d.widths d.context d.node.evs 0 d.input _ _ index
  rw [Nat.zero_add] at inside
  have alone : pre = [] ∧ e = .atomicBegin n p guard := by
    rw [only] at split
    cases pre with
    | nil => exact ⟨rfl, (List.cons.inj split).1.symm⟩
    | cons _ _ => simp at split
  obtain ⟨rfl, rfl⟩ := alone
  have eq : accs d [] (.atomicBegin n p guard) = left ++ sa :: right := inside
  have count : d.made = (nodeAccesses d.widths d.context d.input []).length + left.length := count
  obtain ⟨I⟩ := inside_at d headers named states (partBoundariesHold C P Ty d named) split (by omega)
  have cases_ : Handles d.widths d.context (d.after []) (.atomicBegin n p guard) left sa
      (h.targets = none ∨ FirstEvent.Valid (d.after []).holders x) :=
    { words := fun _ _ _ same => by cases same
      writes := by
        rintro ⟨write, _⟩
        exact absurd ((matched_kind T.matched).1.trans write) read.kind
      operands := by
        intro xs rest right' made clean places inside
        obtain ⟨l, y, r, left', q, hx, before, reads, hq, at_⟩ := attempted_operand inside
        obtain ⟨b, U, inner⟩ := operand_usable I made clean places eq count hx before reads hq
        rcases at_ with res | ⟨kind, _, rfl⟩
        · exact (U.reads_named read T res (by rw [eq]; simp) (by simp) (U.nested inner)).imp_right And.left
        · exact .inl (U.reads_owned read (by rw [eq]; simp) T (by simp))
      resolves := fun _ ready parts named reads mem => by
        have U := bare_usable I eq count reads ready parts named
        exact (U.reads_named read T mem (by rw [eq]; simp) (by simp)
          (U.nested (bare_inner U.operands named))).imp_right And.left
      takes := by
        rintro q kind mark _ ready parts named reads rfl
        exact .inl ((bare_usable I eq count reads ready parts named).reads_owned read (by rw [eq]; simp) T (by simp)) }
  exact binding_event I.judged rfl (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) eq cases_

/-- The point and activation are unchanged across the wait. The
valuation of the waiting machine need not be the earlier valuation. -/
theorem waiting_holder (d : RowPart C P Ty) {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    {now : Prop} {K : Machine P → Prop} (reach : d.R.ReachedOver now K m) (agreed : d.R.AgreedRun m)
    (live : m.ended = none) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) (hf : st.frames = f :: callers)
    (point : f.point = d.f.point) {x : String} (valid : FirstEvent.Valid d.input.holders x) :
    Kernel.refValid m.trace (.binding f.act x) = true := by
  obtain ⟨fn, j, _, _, a, _, _, _, _, _, at_, _, _, state, _, agree, _⟩ :=
    GuardReads.waiting_frame reach agreed live hs hp hm hf
  rw [point, d.point] at at_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj at_)
  rw [d.state] at state
  cases state
  exact holder_trace agree valid

end Kernel.DescribeProof
