import Whitefoot.OwnProofs.ExitRowKept
import Whitefoot.OwnProofs.ExitGuards
import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.NodeAcceptance

/-!
# What an ordinary row leaves of an atomic binding's root (#1584)

The row of a running frame at a node that is no self transfer keeps the root of
a binding `x` of an activation `a` where no event of the node writes `x` whole
and the stack gives the root no type (`RowRoots.root_same`).

* Another activation than the running frame's has no binding of the node's
  events, so the row keeps its roots that the stack types no root of.
* At a node where a statement is open on entry, no event begins one, returns or
  transfers (`Guards.open_label`), and no other event names the statement's
  binding whole (`Guards.wholeName_binder`): the row keeps the open binding.
-/

namespace Kernel
namespace BinderRows

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}

/-- The row of a running frame at an ordinary node keeps the root of binding
`x` of activation `a` where the stack gives the root no type and no event of
the node writes the binding whole when `a` is the frame's activation. -/
theorem ordinary_keeps {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : ActId} {x : String}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (tr : node.transfers = false)
    (hnone : ∀ s', R.rootTy st.frames s' (Root.binding a x) = none)
    (hw : ∀ (c0 : Ctx Ty) (a0 : AState Ty),
      nodeAt? R.tc R.prog R.pr fn j = some (c0, a0, node) → nodeFormed c0 a0 node.evs = true →
      ∀ e ∈ node.evs, ∀ y, WholeNames.Ev.WholeName b e y →
        Root.binding a x ≠ Root.binding f.act y) :
    RootKept.Same (Root.binding a x) m.store u := by
  obtain ⟨fn', j', point', hz⟩ := realizes_at reach.1 run
  rw [point] at point'
  obtain ⟨eg, ej⟩ := Prod.mk.inj (Option.some.inj point')
  subst eg
  subst ej
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a0, node', hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b', body', hi, hn', hc⟩ := nodeAt?_some hat
  have hb' : b = b' := Option.some.inj (body.symm.trans body')
  subst hb'
  have hnd : node = node' := Option.some.inj (hn.symm.trans hn')
  subst hnd
  subst hc
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  let d : RowRun C P Ty :=
    { R, m, strand := s, st, f, fn, j, b, node, input := a0, output := _
      store := u, events := es, ctl, reached := reach, running := run, point, body
      atNode := hn, ordinary := tr, state := Realized.stateAt_of body hi
      out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res }
  exact RowRoots.root_same d (Root.binding a x) (fun e he y hy => hw _ _ hat formed e he y hy) hnone

/-- The row of a running frame keeps the root of a binding of another
activation that the stack gives no type. -/
theorem ordinary_keeps_other {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat}
    {b : Body Ty} {node : Node Ty} {a : ActId} {x : String}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (tr : node.transfers = false) (ne : a ≠ f.act)
    (hnone : ∀ s', R.rootTy st.frames s' (Root.binding a x) = none) :
    RootKept.Same (Root.binding a x) m.store u :=
  ordinary_keeps reach run res point body hn tr hnone
    (fun _ _ _ _ _ _ _ _ _ h => ne (Root.binding.inj h).1)

/-- The row of a running frame at an ordinary node where a statement is open
on entry keeps the root of that statement's binding in the frame's activation,
where the stack gives the root no type. -/
theorem ordinary_keeps_open {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat}
    {b : Body Ty} {node : Node Ty} {x : String}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (tr : node.transfers = false)
    (label : (b.opensOnEntry[j]?).bind id = some (some x)) (hx : x ∈ b.atomicBinders)
    (hnone : ∀ s', R.rootTy st.frames s' (Root.binding f.act x) = none) :
    RootKept.Same (Root.binding f.act x) m.store u := by
  refine ordinary_keeps reach run res point body hn tr hnone ?_
  intro c0 a0 hat formed e he y hy h
  obtain ⟨b', body', _, hn', hc⟩ := nodeAt?_some hat
  have hb' : b = b' := Option.some.inj (body.symm.trans body')
  subst hb'
  subst hc
  have hform := reach.1.2.1
  have fm := Guards.atomicsFormed_of_form hform body
  have closed : b.atomicsClosed = true := by
    have fm' := fm
    simp only [Body.atomicsFormed, Bool.and_eq_true] at fm'
    exact fm'.1.2
  have quiet := Guards.open_label closed hn label formed
  have own := Guards.own_of_formed formed
  have hyx : x = y := (Root.binding.inj h).2
  rw [← hyx] at hy
  obtain ⟨h1, g1, heq⟩ := Guards.wholeName_binder fm reach.1.2.2.2.2.2.2.2.2.1 reach.1.2.2.2.1 body
    (own e he) (List.mem_of_getElem? hn) he hx hy
  exact (quiet e he).1 x h1 g1 heq

end BinderRows
end Kernel
