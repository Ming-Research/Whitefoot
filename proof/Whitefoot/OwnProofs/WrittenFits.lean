module

public import Whitefoot.OwnProofs.PassedFits

/-!
# What a written argument selects still has its parameter's type (#2179)

`passed_fits` speaks of the references the callee's contract reads through.
A reference whose parameter the callee's row writes needs no such reading: the
row was compared with itself over the arguments (`Checked.written_apart`), so
nothing the activation writes lies strictly above what the reference names.
-/

@[expose] public section


namespace Kernel
namespace CallWrites

open RowKept (Protected)

/-- A place protected from another is no proper prefix of it. -/
theorem not_proper {c q : Place} (h : Protected c q) : machineRel.properPrefix c q = false := by
  refine Bool.eq_false_iff.mpr fun yes => ?_
  simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at yes
  exact h c (ov_covers_iff.mpr ⟨yes.1.1.symm, yes.2⟩) yes.1.2 (ov_covers_refl c)

variable {C P Ty : Type} [DecidableEq Ty] [Code C P]
variable {R : SeqRun C P Ty} {m₀ m₁ n : Machine P} {s : StrandId} {st st₀ : Strand P} {f g₀ : Frame P}

/-- The places of a reference passed for a parameter the callee's row writes
hold values of the parameter's type when the call begins and when its last row
has run, and no destination the call left empty meets them. -/
theorem written_fits {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {out : List Owned} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (path : RunDirectPath R s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : R.Running n s st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = (g₀.origin, (m₀.counts g₀.origin).acts))
    {x : String} {t : Ty} {v : Held} {ts : List Place}
    (param : (x, t, BindMode.ref) ∈ b.params) (passed : (entryName x, v) ∈ args)
    (ht : v.targets = some ts) (written : b.writesParam x = true) :
    FitsAcross R.tc store₀ store dests t v ts := by
  have after := reach.earlier made.next_reached.2.2.1 (CallScope.reaches_of_above path.above)
  obtain ⟨pos, begun, checked, clear, _⟩ :=
    call_checked_with_destinations made after pending mode stack row point caller node last called body
  have fits := begun.fits checked path reach run res ours param passed ht
    (begun.supported checked param passed (.inl (.inl (CallWrites.call_depth stack))))
    fun c hc q hq => not_proper (checked.written_apart passed ht written (begun.plain checked) c hc q hq)
  exact ⟨clear x t param v ts passed ht, ⟨.binding g₀.act x, checked.whole _ passed _⟩, fits.1, fits.2⟩

/-- Each such place is a part of its root by the types of the call's row, and
holds a value of its type there before the callee runs and after its last row. -/
theorem written_held {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {out : List Owned} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (path : RunDirectPath R s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : R.Running n s st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = (g₀.origin, (m₀.counts g₀.origin).acts))
    {x : String} {t : Ty} {v : Held} {ts : List Place}
    (param : (x, t, BindMode.ref) ∈ b.params) (passed : (entryName x, v) ∈ args)
    (ht : v.targets = some ts) (written : b.writesParam x = true) {q : Place} (hq : q ∈ ts) :
    ∃ A, typedAt R.tc store₀ (R.rootTy st₀.frames store₀) A q = true ∧
      holdsFitExcept R.tc store₀ A q [] = true ∧ holdsFitExcept R.tc store A q [] = true := by
  have fits := written_fits made pending mode stack row point caller node last called body path reach run res ours
    param passed ht written
  have after := reach.earlier made.next_reached.2.2.1 (CallScope.reaches_of_above path.above)
  obtain ⟨_, _, checked, _⟩ :=
    call_checked_with_destinations made after pending mode stack row point caller node last called body
  obtain ⟨u, one, two, _⟩ := entry_pair checked.bind.names checked.bind.copies param
  obtain rfl : v = u := Option.some.inj ((checked.bind.lookup passed).symm.trans (checked.bind.lookup two))
  exact hole_typed (checked.values.reference x t param v one).1
    (fun p ks eq => checked.values.parts x t param written p ks (by rw [← eq]; exact one)) fits.atEnd
    (by rw [ht]; exact hq)

/-- The callee writes nothing that covers a value above such a place, so each has its
shape after the callee's last row. -/
theorem written_above {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {out : List Owned} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (path : RunDirectPath R s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : R.Running n s st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = (g₀.origin, (m₀.counts g₀.origin).acts))
    {x : String} {t : Ty} {v : Held} {ts : List Place}
    (param : (x, t, BindMode.ref) ∈ b.params) (passed : (entryName x, v) ∈ args)
    (ht : v.targets = some ts) (written : b.writesParam x = true) {q z : Place} (hq : q ∈ ts)
    (above : z.covers q = true) (strict : q.covers z = false) :
    (store.get? z).map Held.shape = (store₀.get? z).map Held.shape := by
  obtain ⟨_, _, fit, _⟩ := written_held made pending mode stack row point caller node last called body path reach run
    res ours param passed ht written hq
  have after := reach.earlier made.next_reached.2.2.1 (CallScope.reaches_of_above path.above)
  obtain ⟨_, begun, checked, _⟩ :=
    call_checked_with_destinations made after pending mode stack row point caller node last called body
  obtain ⟨_, _, run₁, act₁⟩ := begun.running
  have older := (begun.under.passed_old begun.reached run₁ act₁ (begun.root passed) ht).1 q hq
  have present : store₀.holds q = true := by
    obtain ⟨value, there⟩ := EntriesTyped.occupied fit
    unfold Store.holds
    rw [there]
    rfl
  rcases older with frozen | older
  · have kept := (begun.frozen path reach run res passed ht
      (begun.supported checked param passed (.inl (.inl (CallWrites.call_depth stack))))
      (checked.selectors param passed)).1 q
      (List.mem_append_left _ (List.mem_append_left _ (by rw [ht]; exact hq))) frozen
    have same : store.root? z.root = store₀.root? z.root := by
      rw [← (ov_covers_iff.mp above).1, kept, begun.stored]
      refine bindArgs_other _ _ _ _ fun y eq => ?_
      rw [eq] at frozen
      cases frozen
    rw [FrameStep.get?_of_root same]
  obtain ⟨edits, _⟩ := begun.edits path reach run res ours older present
  have cover := ov_covers_iff.mp above
  refine WritesUnder.shape_after edits cover.1.symm fun c hc =>
    checked.written_apart passed ht written (begun.plain checked) c hc q hq z above (Nat.lt_of_not_le fun back => ?_)
  have eq : z.path = q.path := cover.2.eq_of_length (Nat.le_antisymm cover.2.length_le back)
  exact Bool.false_ne_true (strict.symm.trans (ov_covers_iff.mpr ⟨cover.1.symm, by rw [eq]; exact List.prefix_refl _⟩))

end CallWrites
end Kernel
