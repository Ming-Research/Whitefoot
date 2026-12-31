module

public import Whitefoot.OwnProofs.ExitRowKept
public import Whitefoot.OwnProofs.ExitGuards
public import Whitefoot.OwnProofs.Consequences
public import Whitefoot.OwnProofs.NodeAcceptance
public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OwnProofs.ExitActs
public import Whitefoot.OwnProofs.ExitLabels
public import Whitefoot.OwnProofs.RowNext

/-!
# The roots of atomic statements' bindings (#1584)

`BR` collects the roots `binding g.act x` of the bindings of atomic statements
(`Body.atomicBinders`) of the frames of a machine's strands. Such a root is
declared a reference, so the stack gives it no type (`rootTy_none`), and the
only event that writes it whole is the begin of its statement.

* A row keeps a root of `BR` that its node does not begin (`row_keeps`).
* The label of a node that names an open statement names a binder of the body
  (`label_binder`).
-/

@[expose] public section


namespace Kernel

variable {kw : ReadWidths}
namespace BinderSet

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
  {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}

/-- A frame `g` of a strand of the machine is at a node of the body `b`, and
`x` is the binding of an atomic statement of `b`. -/
def Binder (R : SeqRun C P Ty) (m : Machine P) (g : Frame P) (b : Body Ty) (x : String) : Prop :=
  ∃ y ∈ m.strands, g ∈ y.frames ∧ ∃ fn j, R.nodeOf g.point = some (fn, j) ∧
    R.prog[fn]? = some b ∧ x ∈ b.atomicBinders

/-- The root of an atomic statement's binding in a frame of a strand. -/
def BR (R : SeqRun C P Ty) (m : Machine P) (r : Root) : Prop :=
  ∃ g b x, Binder R m g b x ∧ r = Root.binding g.act x

/-- The stack gives the root of an atomic statement's binding no type, whichever
strand's frames it searches. -/
theorem rootTy_none {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {r : Root} (hr : BR R m r) {st : Strand P}
    (hst : st ∈ m.strands) (s' : Store) : R.rootTy st.frames s' r = none := by
  obtain ⟨g, b, x, ⟨y, hy, hg, fn, j, hpt, hb, hx⟩, rfl⟩ := hr
  cases hf : st.frames.find? (·.act == g.act) with
  | none =>
    simp only [SeqRun.rootTy, stackRootTy, hf]
    exact StackOrder.callerTy_none reach hy hg x
  | some h =>
    have hmem := List.mem_of_find?_eq_some hf
    have hact : h.act = g.act := by simpa using List.find?_some hf
    obtain ⟨_, hgh⟩ := ExitActs.frames_unique reach hy hst hg hmem hact.symm
    subst hgh
    obtain ⟨t, hd⟩ := Guards.binder_ref reach.1.2.2.2.1 hb hx
    simp [SeqRun.rootTy, stackRootTy, hf, hpt, hb, hd]

/-! ## The binders of a body and its labels -/

omit [DecidableEq Ty] in
theorem foldlM_binder : ∀ (es : List (Ev Ty)) (o : Option String) (x : String),
    es.foldlM (fun o e => Ev.openAfter o e) o = some (some x) →
    o = some x ∨ ∃ e ∈ es, ∃ h g, e = Ev.atomicBegin x h g
  | [], o, x, h => by
    simp only [List.foldlM] at h
    exact Or.inl (Option.some.inj h)
  | e :: es, o, x, h => by
    simp only [List.foldlM] at h
    cases he : Ev.openAfter o e with
    | none => simp [he] at h
    | some o' =>
      rw [he] at h
      have h' : es.foldlM (fun o e => Ev.openAfter o e) o' = some (some x) := by simpa using h
      rcases foldlM_binder es o' x h' with h1 | ⟨e', he', hh⟩
      · by_cases hb : ∃ y h g, e = Ev.atomicBegin y h g
        · obtain ⟨y, hh, gg, rfl⟩ := hb
          simp only [Ev.openAfter] at he
          by_cases hn : o.isNone = true
          · rw [ite_eq_left hn] at he
            have e1 : o' = some y := (Option.some.inj he).symm
            rw [e1] at h1
            have hy : y = x := Option.some.inj h1
            subst hy
            exact Or.inr ⟨_, List.mem_cons_self, _, _, rfl⟩
          · rw [ite_eq_right hn] at he
            cases he
        · have hb' : ∀ (y : String) (h : RPlace Ty) (g : AtomicHead Ty), e ≠ Ev.atomicBegin y h g :=
            fun y h g heq => hb ⟨y, h, g, heq⟩
          by_cases hend : ∃ y, e = Ev.atomicEnd y
          · obtain ⟨y, rfl⟩ := hend
            simp only [Ev.openAfter] at he
            by_cases hn : (o == some y) = true
            · rw [ite_eq_left hn] at he
              have e1 : o' = none := (Option.some.inj he).symm
              rw [e1] at h1
              cases h1
            · rw [ite_eq_right hn] at he
              cases he
          · have hend' : ∀ y : String, e ≠ Ev.atomicEnd y := fun y heq => hend ⟨y, heq⟩
            have e1 := Ev.openAfter_plain hb' hend' he
            exact Or.inl (e1.symm.trans h1)
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hh⟩

omit [DecidableEq Ty] in
/-- A node whose label names an open statement names a binder of the body. -/
theorem label_binder {b : Body Ty} : ∀ (j : Nat), j < b.nodes.length → ∀ x : String,
    (b.opensOnEntry[j]?).bind id = some (some x) → x ∈ b.atomicBinders := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj x hl
    rw [Body.label_eq b hj] at hl
    by_cases h0 : (j == 0) = true
    · rw [ite_eq_left h0] at hl
      cases hl
    · rw [ite_eq_right h0] at hl
      cases hL : (preds b j).filterMap b.predOut with
      | nil => rw [hL] at hl; simp at hl
      | cons v rest =>
        rw [hL] at hl
        have hv : v = some x := by simpa using hl
        have hmem : v ∈ (preds b j).filterMap b.predOut := by rw [hL]; exact List.mem_cons_self
        obtain ⟨i, hi, hpi⟩ := List.mem_filterMap.mp hmem
        rw [hv] at hpi
        have hij : i < j := List.mem_range.mp (List.mem_filter.mp hi).1
        have hilt : i < b.nodes.length := Nat.lt_trans hij hj
        simp only [Body.predOut] at hpi
        cases hli : (b.opensOnEntry[i]?).bind id with
        | none => rw [hli] at hpi; simp at hpi
        | some o =>
          rw [hli] at hpi
          cases hnd : b.nodes[i]? with
          | none => rw [hnd] at hpi; simp at hpi
          | some node =>
            rw [hnd] at hpi
            have hop : node.openAfter o = some (some x) := by simpa using hpi
            unfold Node.openAfter at hop
            rcases foldlM_binder node.evs o x hop with ho | ⟨e, he, hh, gg, rfl⟩
            · rw [ho] at hli
              exact ih i hij hilt x hli
            · unfold Body.atomicBinders
              exact List.mem_flatMap.mpr ⟨node, List.mem_of_getElem? hnd,
                List.mem_flatMap.mpr ⟨Ev.atomicBegin x hh gg, he, Ev.target_begun x hh gg⟩⟩

/-! ## A row keeps the roots of the atomic statements' bindings -/

/-- A row of a running frame keeps a root of an atomic statement's binding that
the stack gives no type, where no event of the node begins the statement when
the root is the running activation's. -/
theorem row_keeps {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {r : Root}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node)
    (hnone : ∀ s', R.rootTy st.frames s' r = none) (off : ∀ o, r ≠ .word o)
    (hbin : ∀ y, r = Root.binding f.act y → y ∈ b.atomicBinders)
    (nb : ∀ y, r = Root.binding f.act y → ∀ e ∈ node.evs, y ∉ e.begun) :
    RootKept.Same r m.store u := by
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
      atNode := hn, state := Realized.stateAt_of body hi
      out := SeqRun.outAt_of (R := R) body (pass.atNode lt).after, result := res }
  refine RowRoots.root_same d r off ?_ hnone
  intro e he y hy heq
  have hyb := hbin y heq
  have own := Guards.own_of_formed formed
  rw [hcb] at own
  exact nb y heq e he (Guards.wholeName_binder fm reach.1.2.2.2.2.2.2.2.2.1 reach.1.2.2.2.1 body
    (own e he) (List.mem_of_getElem? hn) he hyb hy)

end BinderSet
end Kernel
