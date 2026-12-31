module

public import Whitefoot.OwnProofs.Arrivals
public import Whitefoot.OwnProofs.OpenStateShaped

/-!
# Shared state between atomic statements

The creation list that types the handles also indexes the contents of each
live shared object outside all holding lists. A close may leave its delivery
queued while other strands run. The queue identifies the receiver and the
object remains live until the delivery step.
-/

@[expose] public section


namespace Kernel.WholeSharedStates

open HandleTypes StrandCount

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
  {H : List (ObjId × ObjKind × Ty)} {m : Machine P}

/-- A statement that has merely begun does not hold its objects yet. -/
def Whole (R : SeqRun C P Ty) (m : Machine P) (H : List (ObjId × ObjKind × Ty)) : Prop :=
  ∀ o t, (o, .shared, t) ∈ H → HeldLive.Alive m o →
    (∀ y ∈ m.strands, o ∉ y.holding) →
    holdsFitExcept R.tc m.store t ⟨.state o, []⟩ [] = true

theorem initial (start : R.EntryChecks) : Whole R (Machine.start R.code) (startCreations R) := by
  intro o t listed _ _
  have made : StartedAs R.code R.nodeOf o t := (mem_startCreations.mp listed).2
  obtain ⟨i, x, rfl, get, ty⟩ := made
  obtain ⟨kind, u, atT, fit, _⟩ := start.arguments.objects i x get
  obtain rfl := Option.some.inj (ty.symm.trans atT)
  have root : (Machine.start R.code : Machine P).store.root? (x.kind.root ([], i)) = some (.owned x.value) :=
    Machine.start_root?_of_holds (.object get)
  rw [kind] at root
  exact FitEdit.fit_of_get (m := x.value.size + 1) root fit

/-- A receiver in the queue still has the state at the type listed for it.
The machine's pending-end invariant gives life independently of the count. -/
theorem Whole.queued (whole : Whole R m H) (at_ : R.At m) (count : Count R (fun _ => 0) m (some H))
    {y : Strand P} (mem : y ∈ m.strands) {o : ObjId} {d : Place}
    (due : Pending.endOfLife o (some d) ∈ y.pending) {t : Ty} (listed : (o, .shared, t) ∈ H)
    {ob : Obj} (look : m.obj? o = some ob) :
    holdsFitExcept R.tc m.store t ⟨ob.kind.root o, []⟩ [] = true := by
  obtain ⟨b, found, _, live⟩ := at_.wellFormed.2.2.2.2.2.2 y mem o _ due
  have item := (count.queue y mem).items _ due
  have spent : HandleMoves.Spent m o := item.2
  have free := count.free spent.2
  obtain ⟨c, known, kind⟩ := item.1 (by simp)
  obtain rfl := Option.some.inj (look.symm.trans known)
  rw [kind]
  exact whole o t listed ⟨b, found, live⟩ free

/-- The declared option payload of the queued receiver is the type of the
state. The receiver's node comes from the typed creation history. -/
theorem Whole.closeFit (whole : Whole R m H) (at_ : R.At m) (count : Count R (fun _ => 0) m (some H))
    (y : Strand P) (mem : y ∈ m.strands) : deliveredStateFit R.tc R.prog R.nodeOf m y = true := by
  unfold deliveredStateFit
  split
  · rename_i o a x more g gs pending shape
    have head : Pending.endOfLife o (some ⟨.binding a x, []⟩) ∈ y.pending := by
      rw [pending]
      exact List.mem_cons_self
    obtain ⟨f, rest, z, fn, j, body, tx, t, frames, dest, point, prog, decl, result, listed⟩ :=
      (count.typed H rfl).delivers y mem _ _ head
    rw [shape] at frames
    obtain ⟨rfl, rfl⟩ := List.cons.inj frames
    simp only [Place.binding, Place.mk.injEq, Root.binding.injEq] at dest
    simp only [point, Option.bind_some, prog, dest.1.2, decl]
    simp only [closeResult, Bool.and_eq_true, beq_iff_eq] at result
    rw [result.1.1.1.1.1]
    cases h : m.obj? o with
    | none => rfl
    | some ob => exact whole.queued at_ count mem head listed h
  · rfl

/-- The waiting bindings are checked only when the guard can read them.
The argument applies again after any number of unsuccessful tests. -/
theorem Whole.guardFit (whole : Whole R m H) (arrival : R.Arrival m) (bare : R.Arrived m)
    (typed : Typed R H m) (st : Strand P) (mem : st ∈ m.strands) :
    guardStateFit R.tc R.prog R.nodeOf m st = true := by
  have shape := (reached_inv1 bare.1 bare.2.2.1).1
  rcases (shape.2.2 st mem).mode with run | ⟨_, _, _, _, _, joining, _⟩ |
      ⟨g, rest, o, hd, seen, next, frames, mode, empty, wait⟩ | ⟨_, _, _, _, _, _, _, host⟩
  · unfold guardStateFit
    rw [run]
    cases st.pending <;> rfl
  · unfold guardStateFit
    rw [joining]
    cases st.pending <;> rfl
  · cases hp : st.pending with
    | cons => simp [guardStateFit, hp]
    | nil =>
      obtain ⟨fn, j, b, node, point, body, atNode, _, x, path, gd, last⟩ := wait
      have statement : statementAt R.prog R.nodeOf g = some (b, gd.named x path) := by
        simp [statementAt, point, body, atNode, last]
      simp only [guardStateFit, hp, mode, frames, List.head?_cons, Option.bind_some, statement]
      rw [Bool.or_eq_true, Bool.or_eq_true]
      by_cases words : (hd.words[seen.length]?).isSome = true
      · exact .inl (.inl words)
      by_cases busy : (hd.held o).any (fun i => m.strands.any fun y =>
          y.id != st.id && y.holding.contains i) = true
      · exact .inl (.inr busy)
      refine .inr (List.all_eq_true.mpr ?_)
      intro i hi
      have free : ∀ y ∈ m.strands, i ∉ y.holding := by
        intro y hy held
        by_cases same : y.id = st.id
        · have found := strand?_of_nodup shape.1 hy
          rw [same, strand?_of_nodup shape.1 mem] at found
          obtain rfl := Option.some.inj found
          simp [empty] at held
        · exact busy (List.any_eq_true.mpr ⟨i, hi, List.any_eq_true.mpr ⟨y, hy, by simp [same, held]⟩⟩)
      have alive := arrival.live st mem i (.inr (by simp [mode, Mode.begun, hi]))
      obtain ⟨z, begins, bound⟩ := ((Hold.hold_inv bare).wr st mem o hd seen next g rest mode frames).2.2 i hi
      obtain ⟨fn', j', b', node', point', body', atNode', e, last', name⟩ := begins
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
      obtain rfl := Option.some.inj (body.symm.trans body')
      obtain rfl := Option.some.inj (atNode.symm.trans atNode')
      obtain rfl := Option.some.inj (last.symm.trans last')
      have binder : z ∈ b.atomicBinders := Body.mem_atomicBinders.mpr
        ⟨node, List.mem_of_getElem? atNode, _, Ev.mem_of_getLast? last, name⟩
      obtain ⟨t, decl, listed⟩ := typed.binders i (b.decl? z)
        ⟨g, b, z, ⟨st, mem, by rw [frames]; exact List.mem_cons_self, fn, j, point, body, binder⟩, ⟨[], bound⟩, rfl⟩
      change z ∈ (gd.named x path).map Prod.fst at name
      obtain ⟨⟨a, p⟩, named, rfl⟩ := List.mem_map.mp name
      exact List.any_eq_true.mpr ⟨(a, p), named, by
        simp [boundState, bound, decl, whole i t listed alive free]⟩
  · unfold guardStateFit
    rw [host]
    cases st.pending <;> rfl

end Kernel.WholeSharedStates
