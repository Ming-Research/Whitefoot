import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.ExitRowKept

/-!
# Which places a row writes (#1584)

`RowRoots.root_same` shows that a root that no event of a node writes whole and
that the stack gives no type holds what it held when the row ends. Its proof
also shows that no write or consumption of the row is at the root
(`root_accesses`), which `accesses_avoid` states for the row of a running frame
at an ordinary node.
-/

namespace Kernel
namespace RowRoots

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A row keeps a root that is no cell's word, that no event of its node writes whole and the stack gives no
type, and none of its writes or consumptions is at it. -/
theorem root_accesses (d : RowWhole C P Ty) (r0 : Root) (off : ∀ o, r0 ≠ .word o)
    (hwhole : ∀ e ∈ d.node.evs, ∀ y, WholeNames.Ev.WholeName d.b e y →
      r0 ≠ Root.binding d.f.act y)
    (hty : ∀ s, d.R.rootTy d.st.frames s r0 = none) :
    RootKept.Same r0 d.m.store d.store ∧
      ∀ a ∈ RowEvent.accesses d.events, a.kind ≠ .read → a.place.root ≠ r0 := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun s acc => RootKept.Same r0 d.m.store s ∧
      ∀ a ∈ RowEvent.accesses acc, a.kind ≠ .read → a.place.root ≠ r0)
    ⟨RootKept.Same.refl _ _, fun a ha => by simp [RowEvent.accesses] at ha⟩ ?_
  intro row s acc a added next t pre move run ih
  let x : RowAccess d.toRowRun := ⟨row, s, acc, a, added, next, t, pre, move, run⟩
  have hne : a.kind ≠ .read → a.place.root ≠ r0 := by
    intro nr h
    rcases root_class x nr (Access.off_word fun o eq => off o (h.symm.trans eq)) with ⟨e, he, y, hpl, hy⟩ | hty'
    · have h1 : a.place.root = Root.binding d.f.act y := congrArg Place.root hpl
      exact hwhole e he y hy (h.symm.trans h1)
    · have h2 : d.R.rootTy d.st.frames s a.place.root = none := by
        rw [h]
        exact hty s
      exact hty' h2
  have one : RowEvent.accesses added = [a] := move.one_access
  have app : RowEvent.accesses (acc ++ added) = RowEvent.accesses acc ++ RowEvent.accesses added := by
    simp [RowEvent.accesses]
  refine ⟨?_, ?_⟩
  · rcases move.storeEffect with ⟨hts, _⟩ | ⟨v, hput, nr, _⟩
    · rw [hts]
      exact ih.1
    · exact ih.1.trans (RootKept.put_same hput (hne nr))
  · intro a' ha' nr'
    rw [app, one] at ha'
    rcases List.mem_append.mp ha' with h' | h'
    · exact ih.2 a' h' nr'
    · have e := List.mem_singleton.mp h'
      rw [e] at nr' ⊢
      exact hne nr'

end RowRoots

namespace BinderSet

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}

/-- A row of a running frame at an ordinary node, which keeps a root of an atomic
statement's binding that the stack gives no type, makes no write or consumption
at it. -/
theorem accesses_avoid {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {r : Root}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (tr : node.transfers = false)
    (hnone : ∀ s', R.rootTy st.frames s' r = none) (off : ∀ o, r ≠ .word o)
    (hbin : ∀ y, r = Root.binding f.act y → y ∈ b.atomicBinders)
    (nb : ∀ y, r = Root.binding f.act y → ∀ e ∈ node.evs, ∀ (h : RPlace Ty) (g : List (RPlace Ty)),
      e ≠ Ev.atomicBegin y h g) :
    RootKept.Same r m.store u ∧ ∀ a ∈ RowEvent.accesses es, a.kind ≠ .read → a.place.root ≠ r := by
  obtain ⟨fn', j', point', hz⟩ := realizes_at reach.1 run
  have pair := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
  obtain ⟨h1, h2⟩ := pair
  rw [← h1, ← h2] at hz
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a0, node', hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b', body', hi, hn', hc⟩ := nodeAt?_some hat
  have hb' : b = b' := Option.some.inj (body.symm.trans body')
  subst b'
  have hnd : node = node' := Option.some.inj (hn.symm.trans hn')
  subst node'
  have hcb : c.body = b := by
    subst hc
    rfl
  have fm := Guards.atomicsFormed_of_form reach.1.2.1 body
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  let d : RowWhole C P Ty := StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a0, output := _
      store := u, events := es, ctl, runs := reach.bare, running := run, point, body
      atNode := hn, ordinary := tr, state := Realized.stateAt_of body hi
      out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res }
  refine RowRoots.root_accesses d r off ?_ hnone
  intro e he y hy heq
  have hyb := hbin y heq
  have own := Guards.own_of_formed formed
  rw [hcb] at own
  obtain ⟨h1, g1, heq'⟩ := Guards.wholeName_binder fm reach.1.2.2.2.2.2.2.2.2.1 reach.1.2.2.2.1 body
    (own e he) (List.mem_of_getElem? hn) he hyb hy
  exact nb y heq e he h1 g1 heq'

end BinderSet
end Kernel
