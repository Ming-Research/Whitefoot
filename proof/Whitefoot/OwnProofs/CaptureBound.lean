module

public import Whitefoot.OwnProofs.CaptureDelivery
public import Whitefoot.OwnProofs.SharesBound

/-! # A control that writes an owned value to a whole binding -/

@[expose] public section


namespace Kernel.CaptureArrival

open SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
  {chosen : Holder Ty → Option (RowSelection Ty)} {u t : Store}

theorem bound_types (d : RowDone C P Ty) {x : String} {T : Ty} {v : Owned}
    (decl : d.b.decl? x = some (T, .own))
    (put : u.put (Place.binding d.f.act x) (some (.owned v)) = some t) :
    d.R.rootTy d.st.frames t = d.R.rootTy d.st.frames u := by
  obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
  have order := StackOrder.activationOrder d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
  rw [stack] at order
  refine RowShares.stackRootTy_put put ?_
  intro _ g hg c hc n hn same
  obtain ⟨eq, name⟩ := Root.binding.inj same
  subst name
  have top : g = d.f := by
    rw [stack] at hg
    rcases List.mem_cons.mp hg with h | h
    · exact h
    · have older := ((List.pairwise_cons.mp order).1 g h).2
      rw [eq] at older
      exact (Nat.lt_irrefl _ older).elim
  subst g
  rw [d.point, Option.bind_some] at hc
  obtain rfl := Option.some.inj (d.body.symm.trans hc)
  obtain ⟨_, ref⟩ := Guards.binder_ref d.reached.1.2.2.2.1 d.body hn
  rw [decl] at ref
  cases ref

/-- Use the actual selected location to check that the whole-binding
write spares it. The same argument applies after child cleanup and
when the control writes directly into the row's store. -/
theorem Delivery.bound {x : String} {T : Ty} {a : AState Ty} {v : Owned}
    (prior : Delivery d entry G chosen u (d.R.rootTy d.st.frames u))
    (decl : d.b.decl? x = some (T, .own))
    (output : d.output.holders = (writeEffect d.context a (wholeOf x)).holders)
    (wf : rangesWellFormed u = true) (outside : passedRefsOutside u d.f.act = true)
    (names : ReferenceNames.Names u d.f.act d.b)
    (put : u.put (Place.binding d.f.act x) (some (.owned v)) = some t) :
    Delivery d entry G chosen t (d.R.rootTy d.st.frames t) := by
  have types := bound_types d decl put
  obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
  have typed : d.R.rootTy d.st.frames u (.binding d.f.act x) = some T := by
    rw [stack]
    simp [SeqRun.rootTy, stackRootTy, d.point, d.body, decl]
  have law : LawfulCells d.R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, cells⟩ := d.reached.1
    exact cells
  rw [types]
  refine prior.put (T := T) (fun _ => rfl) law wf put (fun _ eq => nomatch eq) rfl
    (by simp [typedAt, Place.binding, typed, typeUnder, Place.covers]) ?_
    (own_free d.reached d.body decl names)
  intro h mem valid held root
  obtain ⟨w, _, _, wit⟩ := prior.pick h mem valid
  have resolved := (prior.good.paths h mem w.loc wit.1.2.2.1).known
  rw [output] at mem
  rw [Option.some.inj (root.symm.trans wit.1.1)]
  exact surviving_clear (c := d.context) decl mem valid wit resolved wf typed outside

end Kernel.CaptureArrival
