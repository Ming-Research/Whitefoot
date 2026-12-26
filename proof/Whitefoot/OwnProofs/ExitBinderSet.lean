import Whitefoot.OwnProofs.ExitBinderRows
import Whitefoot.OwnProofs.ExitActs
import Whitefoot.OwnProofs.ExitLabels
import Whitefoot.OwnProofs.RowNext

/-!
# The roots of atomic statements' bindings (#1584)

`BR` collects the roots `binding g.act x` of the bindings of atomic statements
(`Body.atomicBinders`) of the frames of a machine's strands. Such a root is
declared a reference, so the stack gives it no type (`rootTy_none`), and the
only event that writes it whole is the begin of its statement.

* A row keeps a root of `BR` that its node does not begin
  (`row_keeps`), whether the node is ordinary or a self transfer: a transfer
  writes only parameters and machine names whole.
* The label of a node that names an open statement names a binder of the body
  (`label_binder`).
-/

namespace Kernel

variable {kw : ReadWidths}
namespace BinderSet

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}

/-- A frame `g` of a strand of the machine is at a node of the body `b`, and
`x` is the binding of an atomic statement of `b`. -/
def Binder (R : Realized C P Ty) (m : Machine P) (g : Frame P) (b : Body Ty) (x : String) : Prop :=
  ∃ y ∈ m.strands, g ∈ y.frames ∧ ∃ fn j, R.nodeOf g.point = some (fn, j) ∧
    R.prog[fn]? = some b ∧ x ∈ b.atomicBinders

/-- The root of an atomic statement's binding in a frame of a strand. -/
def BR (R : Realized C P Ty) (m : Machine P) (r : Root) : Prop :=
  ∃ g b x, Binder R m g b x ∧ r = Root.binding g.act x

/-- The stack gives the root of an atomic statement's binding no type, whichever
strand's frames it searches. -/
theorem rootTy_none {K : Machine P → Prop} (reach : R.ReachedWith K m) {r : Root} (hr : BR R m r) {st : Strand P}
    (hst : st ∈ m.strands) (s' : Store) : R.rootTy st.frames s' r = none := by
  obtain ⟨g, b, x, ⟨y, hy, hg, fn, j, hpt, hb, hx⟩, rfl⟩ := hr
  cases hf : st.frames.find? (·.act == g.act) with
  | none => simp [Realized.rootTy, stackRootTy, hf]
  | some h =>
    have hmem := List.mem_of_find?_eq_some hf
    have hact : h.act = g.act := by simpa using List.find?_some hf
    obtain ⟨_, hgh⟩ := ExitActs.frames_unique reach hy hst hg hmem hact.symm
    subst hgh
    obtain ⟨t, hd⟩ := Guards.binder_ref reach.1.2.2.2.1 hb hx
    simp [Realized.rootTy, stackRootTy, hf, hpt, hb, hd]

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
        · have hb' : ∀ (y : String) (h : RPlace Ty) (g : List (RPlace Ty)), e ≠ Ev.atomicBegin y h g :=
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
                List.mem_filterMap.mpr ⟨Ev.atomicBegin x hh gg, he, rfl⟩⟩

/-! ## What the accesses of a transfer name -/

omit [DecidableEq Ty] in
theorem accessesMatch_mem {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId}
    {dests : List Place} {as : List Access} :
    ∀ {ss : List (SAccess Ty)} {before : Nat → Option Store},
      accessesMatch tc val entry before act dests as ss = true →
      ∀ a ∈ as, ∃ sa ∈ ss, ∃ now, accessMatches tc val entry now act dests a sa = true := by
  induction as with
  | nil => intro ss before _ a ha; cases ha
  | cons x xs ih =>
    intro ss before h a ha
    cases ss with
    | nil => exact absurd h (by simp [accessesMatch])
    | cons s ss =>
      simp only [accessesMatch, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · obtain ⟨now, _, hm⟩ := any_witness h.1
        exact ⟨s, List.mem_cons_self, now, hm⟩
      · obtain ⟨sa, hsa, now, hm⟩ := ih h.2 a ha
        exact ⟨sa, List.mem_cons_of_mem _ hsa, now, hm⟩

theorem mem_nodeAccessesFrom (c : Ctx Ty) : ∀ (evs : List (Ev Ty)) (k : Nat) (st : AState Ty)
    (sa : SAccess Ty), sa ∈ nodeAccessesFrom kw c k st evs →
    ∃ e ∈ evs, ∃ k' st', sa ∈ evAccesses kw c st' k' e
  | [], k, st, sa, h => by simp [nodeAccessesFrom] at h
  | e :: es, k, st, sa, h => by
    simp only [nodeAccessesFrom, List.mem_append] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons_self, k, st, h⟩
    · obtain ⟨e', he', k', st', h'⟩ := mem_nodeAccessesFrom c es _ _ sa h
      exact ⟨e', List.mem_cons_of_mem _ he', k', st', h'⟩

/-- Every static access of a self transfer names whole bindings, and none is of
a cell's word. -/
theorem transfer_place (c : Ctx Ty) (st : AState Ty) (k fn n : Nat) :
    ∀ sa ∈ evAccesses kw c st k (Ev.transfer fn n), sa.place = none ∧ sa.isWord = false := by
  intro sa hsa
  simp only [evAccesses, List.mem_flatMap, List.mem_range] at hsa
  obtain ⟨i, _, hsa⟩ := hsa
  rcases List.mem_cons.mp hsa with rfl | hsa
  · exact ⟨rfl, rfl⟩
  · split at hsa <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsa <;>
      first | (subst hsa; exact ⟨rfl, rfl⟩) | (rcases hsa with rfl | rfl <;> exact ⟨rfl, rfl⟩)

omit [DecidableEq Ty] in
/-- A machine access that writes or consumes and matches a static access that
names a whole binding is at that binding of the activation. -/
theorem whole_of_match {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {dests : List Place} {a : Access} {sa : SAccess Ty} {ns : String → Prop}
    (hw : WholeNames.WholeIn ns sa) (hp : sa.place = none) (plain : sa.isWord = false)
    (hm : accessMatches c.tc val entry now act dests a sa = true) (nr : a.kind ≠ .read) :
    ∃ y, a.place = Place.binding act y ∧ ns y := by
  have hk := (matched_kind hm).1
  have found := matched_storage hm plain
  simp only [Bool.and_eq_true, List.any_eq_true] at found
  obtain ⟨l, hl, hcon, _⟩ := found
  have hk' : sa.kind ≠ .read := fun h => nr (hk.trans h)
  obtain ⟨y, rfl, hy⟩ := hw hp hk' l hl
  refine ⟨y, ?_, hy⟩
  simp [concretizesB, bindingLoc, concretize, rootSel, Sel.places, Loc.known, formationStore] at hcon
  first | exact hcon | exact hcon.symm

/-! ## A row keeps the roots of the atomic statements' bindings -/

/-- A row at a self transfer writes and consumes only whole bindings of the
running activation, and leaves no place for a control to write. -/
theorem transfer_whole {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty}
    {node : Node Ty}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (tr : node.transfers = true) :
    (∀ a ∈ RowEvent.accesses es, a.kind ≠ .read → ∃ y, a.place = Place.binding f.act y ∧
      WholeNames.Ev.WholeName b (Ev.transfer fn b.params.length) y) ∧ ctl.pendingDest = [] := by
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
  have one := SelfTransfer.singleton reach.1.2.2.2.1 body hn formed tr
  simp only [stepActs, Bool.and_eq_true] at acts
  have hm := acts.1.2
  constructor
  · intro a ha nr
    obtain ⟨sa, hsa, now, hmatch⟩ := accessesMatch_mem hm a ha
    obtain ⟨e, he, k', st', hse⟩ := mem_nodeAccessesFrom c node.evs 0 a0 sa hsa
    rw [one] at he
    have e_eq : e = Ev.transfer fn b.params.length := List.mem_singleton.mp he
    subst e_eq
    obtain ⟨place, plain⟩ := transfer_place c st' k' fn b.params.length sa hse
    have whole := WholeNames.allWhole_event c st' k' (Ev.transfer fn b.params.length) sa hse
    obtain ⟨y, hy, hname⟩ := whole_of_match whole place plain hmatch nr
    rw [hcb] at hname
    exact ⟨y, hy, hname⟩
  · have cm := acts.2
    rw [one] at cm
    unfold controlMatches at cm
    generalize nodeReleases c a0 [Ev.transfer fn b.params.length] = rel at cm
    obtain ⟨_, _⟩ := rel
    cases ctl with
    | create kind w v d n => cases kind <;> simp at cm
    | call => simp at cm
    | share => simp at cm
    | close => simp at cm
    | joinOne => simp at cm
    | input => simp at cm
    | host => simp at cm
    | endExecution => simp at cm
    | _ => rfl

/-- A row at a self transfer keeps a root that is a binder of the running
body where it is the running activation's. -/
theorem transfer_keeps {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {r : Root}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (tr : node.transfers = true)
    (hbin : ∀ y, r = Root.binding f.act y → y ∈ b.atomicBinders) :
    RootKept.Same r m.store u := by
  have fm := Guards.atomicsFormed_of_form reach.1.2.1 body
  have exec := res
  unfold Realized.result at exec
  refine RootKept.execRow_same _ _ exec r ?_
  intro a ha nr
  obtain ⟨y, hy, hname⟩ := (transfer_whole reach run res point body hn tr).1 a ha nr
  intro hroot
  have heq : r = Root.binding f.act y := hroot.symm.trans (congrArg Place.root hy)
  have hyb := hbin y heq
  rcases hname with hv | hr | ⟨hh, gg, hbeg⟩ | hmach | ⟨f0, n0, i, t, md, _, hp⟩
  · simp [Ev.valueWrites] at hv
  · simp [Ev.boundRefs] at hr
  · cases hbeg
  · rw [Guards.binder_not_machine reach.1.2.2.2.2.2.2.2.2.1 body hyb] at hmach
    cases hmach
  · exact Guards.binder_not_param fm hyb i t md hp

/-- A row of a running frame keeps a root of an atomic statement's binding that
the stack gives no type, where no event of the node begins the statement when
the root is the running activation's. -/
theorem row_keeps {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {r : Root}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node)
    (hnone : ∀ s', R.rootTy st.frames s' r = none) (off : ∀ o, r ≠ .word o)
    (hbin : ∀ y, r = Root.binding f.act y → y ∈ b.atomicBinders)
    (nb : ∀ y, r = Root.binding f.act y → ∀ e ∈ node.evs, ∀ (h : RPlace Ty) (g : List (RPlace Ty)),
      e ≠ Ev.atomicBegin y h g) :
    RootKept.Same r m.store u := by
  cases tr : node.transfers with
  | true => exact transfer_keeps reach run res point body hn tr hbin
  | false =>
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
    refine RowRoots.root_same d r off ?_ hnone
    intro e he y hy heq
    have hyb := hbin y heq
    have own := Guards.own_of_formed formed
    rw [hcb] at own
    obtain ⟨h1, g1, heq'⟩ := Guards.wholeName_binder fm reach.1.2.2.2.2.2.2.2.2.1 reach.1.2.2.2.1 body
      (own e he) (List.mem_of_getElem? hn) he hyb hy
    exact nb y heq e he h1 g1 heq'

end BinderSet
end Kernel
