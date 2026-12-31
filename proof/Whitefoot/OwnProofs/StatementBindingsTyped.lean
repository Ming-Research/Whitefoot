module

public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.ExitHolding
public import Whitefoot.OwnProofs.WalkOrder
public import Whitefoot.OwnProofs.RowPrefixBindings
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-!
# The statement bindings that name an object's state (#1620)

A statement binding of a frame (`Binder`) that holds a reference to the whole
state of an object names the object; `stackRootTy` takes the object's
declared type from the first such binding on the stack. `BindersTyped` holds
of every machine a realized run reaches (`bindersTyped_reached`): each such
binding is declared a reference to a type the object was created at, and two
bindings that name one object are declared alike.

No reference of a run's start selects an object's state. A step that begins no statement writes
no reference into a statement binding (`Back`): a row keeps the bindings it
does not begin (`BinderSet.row_keeps`); a return, creation, further handle,
release, end of life or join writes only values that hold no reference
(`StackOrder.Plain`); a call or a start binds its arguments in an activation
no frame had, whose statement bindings are no arguments. A begin writes its
statement's binding, and `ContentsFit.beginType` checks there every binding of the
strand that names the object against a type the object was created at
(`beginAtType`): a type of a binding that already named the object, or of the
object's creation.
-/

@[expose] public section


namespace Kernel
namespace StatementBindings

open ExitFacts BinderSet Pr Strands ControlSame Hold

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-- A statement binding of a frame of the machine holds a reference to the whole state of
object `o`, and `d` is its declaration. -/
def BinderNames (R : SeqRun C P Ty) (m : Machine P) (o : ObjId) (d : Option (Ty × BindMode)) : Prop :=
  ∃ g b x, BinderSet.Binder R m g b x ∧ (∃ ks, m.store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩ ks)) ∧
    b.decl? x = d

/-- Each statement binding that names an object is declared a reference to a type the
object was created at, and two that name one object are declared alike. -/
structure BindersTyped (R : SeqRun C P Ty) (m : Machine P) : Prop where
  created : ∀ o d, BinderNames R m o d →
    ∃ t, d = some (t, .ref) ∧ R.CreatedAs m o t
  agree : ∀ o d d', BinderNames R m o d → BinderNames R m o d' → d = d'

/-! ## Stores whose writes hold no reference -/

/-- A store changed only by writes of values that hold no reference, and by dropped
activations, held each reference it holds before. -/
theorem plain_back {s t : Store} (h : StackOrder.Plain s t) {r : Root} {q : Place} {ks : List Place}
    (hr : t.root? r = some (.ref q ks)) : s.root? r = some (.ref q ks) := by
  revert hr
  induction h with
  | refl => exact fun hr => hr
  | put_plain _ hp hw ih =>
    intro hr
    rcases reference_after_put hp hr rfl with old | ⟨_, hw'⟩
    · exact ih old
    · exact absurd (hw _ hw') (by simp [Held.targets])
  | drop _ a ih => exact fun hr => ih (Store.root?_of_dropActivation hr)

/-! ## Where the frames of the next machine come from -/

/-- Frame `c` has the activation of a frame of the machine, at a node of that frame's
function. -/
def Old (R : SeqRun C P Ty) (m : Machine P) (c : Frame P) : Prop :=
  ∃ y ∈ m.strands, ∃ g ∈ y.frames, g.act = c.act ∧
    ∀ fn k, R.nodeOf c.point = some (fn, k) → ∃ j, R.nodeOf g.point = some (fn, j)

/-- No statement binding of frame `c` holds a reference in store `s`. -/
def Fresh (R : SeqRun C P Ty) (s : Store) (c : Frame P) : Prop :=
  ∀ fn k b, R.nodeOf c.point = some (fn, k) → R.prog[fn]? = some b → ∀ x ∈ b.atomicBinders,
    ∀ q ks, s.root? (.binding c.act x) ≠ some (.ref q ks)

/-- Each frame of machine `u` is old, or its activation is new and holds no reference in a
statement binding. -/
def Frames (R : SeqRun C P Ty) (m u : Machine P) : Prop :=
  ∀ y ∈ u.strands, ∀ c ∈ y.frames, Old R m c ∨ (Fresh R u.store c ∧ c.act ∉ m.store.acts)

omit [Code C P] [DecidableEq Ty] in
theorem Old.self {y : Strand P} (hy : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames) :
    Old R m g :=
  ⟨y, hy, g, hg, rfl, fun _ k h => ⟨k, h⟩⟩

omit [Code C P] [DecidableEq Ty] in
theorem Old.moved {y : Strand P} (hy : y ∈ m.strands) {g c : Frame P} (hg : g ∈ y.frames)
    (ha : c.act = g.act) {fn j k : Nat} (hpt : R.nodeOf g.point = some (fn, j))
    (hn : R.nodeOf c.point = some (fn, k)) : Old R m c := by
  refine ⟨y, hy, g, hg, ha.symm, fun fn' k' h => ?_⟩
  rw [hn] at h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨j, hpt⟩

omit [Code C P] [DecidableEq Ty] in
/-- A head frame moved within its function, above the frames it had below it. -/
theorem head_moved {st : Strand P} {f c c' : Frame P} {callers : List (Frame P)}
    (hmem : st ∈ m.strands) (hfr : st.frames = f :: callers) (hc : c' ∈ c :: callers)
    (ha : c.act = f.act) {fn j k : Nat} (hpt : R.nodeOf f.point = some (fn, j))
    (hn : R.nodeOf c.point = some (fn, k)) : Old R m c' := by
  rcases List.mem_cons.mp hc with rfl | hc
  · exact Old.moved hmem (by rw [hfr]; exact List.mem_cons_self) ha hpt hn
  · exact Old.self hmem (by rw [hfr]; exact List.mem_cons_of_mem _ hc)

omit [Code C P] [DecidableEq Ty] in
theorem frames_set {u : Machine P} {st' : Strand P} (hs : u.strands = setL m.strands st')
    (hf : ∀ c ∈ st'.frames, Old R m c ∨ (Fresh R u.store c ∧ c.act ∉ m.store.acts)) : Frames R m u := by
  intro y hy c hc
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', _⟩
  · exact hf c hc
  · exact Or.inl (Old.self hy' hc)

omit [Code C P] [DecidableEq Ty] in
theorem frames_set_add {u : Machine P} {st' S : Strand P} (hs : u.strands = setL (m.strands ++ [S]) st')
    (hf : ∀ c ∈ st'.frames, Old R m c ∨ (Fresh R u.store c ∧ c.act ∉ m.store.acts))
    (hS : ∀ c ∈ S.frames, Fresh R u.store c ∧ c.act ∉ m.store.acts) :
    Frames R m u := by
  intro y hy c hc
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', _⟩
  · exact hf c hc
  · rcases List.mem_append.mp hy' with hy'' | hy''
    · exact Or.inl (Old.self hy'' hc)
    · rw [List.mem_singleton.mp hy''] at hc
      exact Or.inr (hS c hc)

omit [Code C P] [DecidableEq Ty] in
/-- A record of the next machine is a record of the machine, or its binding is one the
step may write (`E`). -/
theorem names_back {u : Machine P} (fr : Frames R m u) {E : ActId → String → Prop}
    (roots : ∀ g b x q ks, BinderSet.Binder R m g b x → u.store.root? (.binding g.act x) = some (.ref q ks) →
      m.store.root? (.binding g.act x) = some (.ref q ks) ∨ E g.act x)
    {o : ObjId} {d : Option (Ty × BindMode)} (h : BinderNames R u o d) :
    BinderNames R m o d ∨ ∃ g b x, BinderSet.Binder R m g b x ∧ E g.act x ∧
      (∃ ks, u.store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩ ks)) ∧ b.decl? x = d := by
  obtain ⟨c, b, x, ⟨y, hy, hc, fn, k, hpt, hb, hx⟩, ⟨ks, hroot⟩, hd⟩ := h
  rcases fr y hy c hc with ⟨y0, hy0, g, hg, hact, hnode⟩ | fresh
  · obtain ⟨j, hj⟩ := hnode fn k hpt
    have hB : BinderSet.Binder R m g b x := ⟨y0, hy0, hg, fn, j, hj, hb, hx⟩
    rw [← hact] at hroot
    rcases roots g b x _ _ hB hroot with old | ex
    · exact Or.inl ⟨g, b, x, hB, ⟨ks, old⟩, hd⟩
    · exact Or.inr ⟨g, b, x, hB, ex, ⟨ks, hroot⟩, hd⟩
  · exact absurd hroot (fresh.1 fn k b hpt hb x hx _ _)

/-- The frames of machine `u` come from machine `m` (`Frames`), and each record of `u` is a
record of `m`, or names an object with its type, the one type the object was created
at, whose walk the machine keeps for the object, and every record of `m` naming it has, the
object being one the row of a strand of `m` begins a statement on. -/
def Back (R : SeqRun C P Ty) (m u : Machine P) : Prop :=
  Frames R m u ∧ ∀ o d, BinderNames R u o d → BinderNames R m o d ∨
    ∃ t, d = some (t, .ref) ∧ R.CreatedAs m o t ∧
      m.walk? o = some (releaseWalk R.tc t) ∧ (∀ d', BinderNames R m o d' → d' = d) ∧
      (∀ t', R.CreatedAs m o t' → t' = t) ∧
      ∃ st ∈ m.strands, ∃ f s os, beginCapture R.code m st = some (f, s, os) ∧ o ∈ os

omit [DecidableEq Ty] in
theorem back_of {u : Machine P} (fr : Frames R m u)
    (roots : ∀ g b x q ks, BinderSet.Binder R m g b x → u.store.root? (.binding g.act x) = some (.ref q ks) →
      m.store.root? (.binding g.act x) = some (.ref q ks)) : Back R m u := by
  refine ⟨fr, fun o d h => ?_⟩
  rcases names_back (E := fun _ _ => False) fr (fun g b x q ks hB hr => Or.inl (roots g b x q ks hB hr)) h
    with old | ⟨_, _, _, _, ex, _⟩
  · exact Or.inl old
  · exact ex.elim

/-! ## What a row leaves of the statement bindings -/

section Row

variable {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent} {ctl : Control P}
  {fn j : Nat} {b : Body Ty} {node : Node Ty}

omit [Code C P] [DecidableEq Ty] in
/-- A node's events end their step only last, so a begin is its last event. -/
theorem begins_last (rf : RowFacts R f u ctl fn j b node) {e : Ev Ty} (he : e ∈ node.evs) {y : String}
    {h : RPlace Ty} {gd : AtomicHead Ty} (hb : e = Ev.atomicBegin y h gd) :
    node.evs.getLast? = some e := by
  rcases Guards.split_last node.evs with h0 | ⟨pre, a, hpa⟩
  · rw [h0] at he
    cases he
  · rw [hpa] at he ⊢
    rcases List.mem_append.mp he with hpre | hlast
    · have hd : e ∈ node.evs.dropLast := by
        rw [hpa, Guards.dropLast_snoc]
        exact hpre
      exact absurd hb ((Guards.plain_of_not_ends (rf.steps e hd)).1 y h gd)
    · rw [List.mem_singleton.mp hlast]
      simp

/-- A row keeps the root of a statement binding of a frame, unless the binding is the
running frame's and the node's last event begins its statement (`Ev.begun`). -/
theorem row_root {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) (rf : RowFacts R f u ctl fn j b node)
    {g : Frame P} {bg : Body Ty} {x : String} (hB : BinderSet.Binder R m g bg x)
    (nl : g.act = f.act → ∀ e, node.evs.getLast? = some e → x ∉ e.begun) :
    u.root? (.binding g.act x) = m.store.root? (.binding g.act x) := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  obtain ⟨rest, hfr⟩ := run.2.2.2.2.2
  have hfm : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have hbr : BR R m (.binding g.act x) := ⟨g, bg, x, hB, rfl⟩
  obtain ⟨y0, hy0, hg, fn', j', hpt, hbg, hx⟩ := hB
  refine row_keeps reach run res rf.point rf.body rf.hn (fun s' => rootTy_none reach hbr hmem s')
    (fun _ eq => nomatch eq) ?_ ?_
  · intro y heq
    obtain ⟨e1, e2⟩ := Root.binding.inj heq
    obtain ⟨-, hgf⟩ := ExitActs.frames_unique reach hy0 hmem hg hfm e1
    rw [hgf] at hpt
    have e3 := Prod.mk.inj (Option.some.inj (hpt.symm.trans rf.point))
    rw [e3.1] at hbg
    have eb : bg = b := Option.some.inj (hbg.symm.trans rf.body)
    rw [← eb, ← e2]
    exact hx
  · intro y heq e he begun
    obtain ⟨e1, e2⟩ := Root.binding.inj heq
    obtain ⟨_, _, _, _, hbeg, _⟩ := Ev.begin_of_begun begun
    exact nl e1 e (begins_last rf he hbeg) (by rw [e2]; exact begun)

/-- The arguments a call or a start binds are named as the parameters of the function its
entry is the first node of. -/
theorem entry_args (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) :
    (∀ entry args dests resume, ctl = .call entry args dests resume →
      ∃ fn', R.nodeOf entry = some (fn', 0) ∧
        args.map (·.1) = ((R.prog[fn']?).map Body.boundNames).getD []) ∧
    (∀ entry args dest n walk, ctl = .start entry args dest n walk →
      ∃ fn', R.nodeOf entry = some (fn', 0) ∧
        args.map (·.1) = ((R.prog[fn']?).map Body.boundNames).getD []) := by
  by_cases library : ctl.suppliedRow = true
  · refine ⟨fun _ _ _ _ eq => ?_, fun _ _ _ _ _ eq => ?_⟩ <;>
      (subst eq; exact (Bool.false_ne_true library).elim)
  obtain ⟨fn0, j0, point, hz⟩ := source_of_control reach.1 run res (Bool.eq_false_iff.mpr library)
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨cx, a0, node0, hat, acts, leaves⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  have hcm := acts.2
  refine ⟨fun entry args dests resume hctl => ?_, fun entry args dest n walk hctl => ?_⟩
  all_goals
    subst hctl
    unfold controlMatches at hcm
    generalize nodeReleases cx a0 node0.evs = pair at hcm
    obtain ⟨_, _⟩ := pair
    try dsimp only at hcm
    have last := (Bool.and_eq_true_iff.mp hcm).2
    split at last
    all_goals first
      | (simp only [Bool.and_eq_true, beq_iff_eq] at last
         first
           | exact ⟨_, last.1.1.1, last.1.1.2⟩
           | exact ⟨_, last.1.1.1, last.1.1.2.1⟩)
      | cases last
      | simp at last

/-- The arguments a self-tail transfer binds are named as the parameters of
the function its entry is the first node of. -/
theorem tail_args (reach : R.Reached m) (run : R.Running m s st f)
    {entry : P} {args : List (String × Held)} {rs : List (Place × (Owned → List ObjId))}
    (res : R.result m st f = .ok u es (.tail entry args rs)) :
    ∃ fn', R.nodeOf entry = some (fn', 0) ∧
      args.map (·.1) = ((R.prog[fn']?).map Body.boundNames).getD [] := by
  obtain ⟨fn0, j0, point, hz⟩ := source_of_control reach.1 run res rfl
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨cx, a0, node0, hat, acts, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨_, to, names, _⟩ := controlMatches_tail acts.2
  obtain ⟨b0, hb0, _, _, rfl⟩ := nodeAt?_some hat
  exact ⟨fn0, to, by rw [hb0]; exact names⟩

/-- The binding of an atomic statement is no name a function binds on entry. -/
theorem binder_not_bound (reach : R.Reached m) {fn : Nat} {b : Body Ty} (hb : R.prog[fn]? = some b)
    {x : String} (hx : x ∈ b.atomicBinders) : x ∉ b.boundNames := by
  intro hmem
  unfold Body.boundNames at hmem
  rcases List.mem_append.mp hmem with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    exact Guards.binder_not_param (Guards.atomicsFormed_of_form reach.1.2.1 hb) hx i p.2.1 p.2.2
      (by rw [hi])
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    have hm := Guards.binder_not_machine reach.1.2.2.2.2.2.2.2.2.1 hb hx
    rw [Creation.entry_machine] at hm
    cases hm

/-- An activation the store the row starts from lacks has no roots after the row. -/
theorem fresh_root (reach : R.Reached m)
    (hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok u es ctl)
    {A : ActId} (hA : A ∉ m.store.acts) (x : String) : u.root? (.binding A x) = none := by
  obtain ⟨_, hroots, _⟩ := reach.2.2.1.placed
  refine PlaceFrame.missing (RootsExist.row hroots hex) ?_
  simp [Store.rootExists, (PlaceFrame.rowFrame hex).1, hA]

/-- The frame a call or a start pushes at the entry of a function holds no reference in a
statement binding: its activation is new, and its statement bindings are no arguments. -/
theorem fresh_entry (reach : R.Reached m) {A : ActId} {args : List (String × Held)} {t : Store}
    {entry : P} (ht : t = bindArgs u A args) (hnone : ∀ x, u.root? (.binding A x) = none)
    (hargs : ∃ fn', R.nodeOf entry = some (fn', 0) ∧
      args.map (·.1) = ((R.prog[fn']?).map Body.boundNames).getD [])
    {c : Frame P} (hp : c.point = entry) (ha : c.act = A) : Fresh R t c := by
  intro fn' k b' hn hb' x hx q ks hr
  obtain ⟨fn'', hn', hnames⟩ := hargs
  rw [hp] at hn
  have e1 := Prod.mk.inj (Option.some.inj (hn.symm.trans hn'))
  rw [← e1.1, hb'] at hnames
  simp only [Option.map_some, Option.getD_some] at hnames
  have notin : x ∉ args.map Prod.fst := by
    intro hn0
    exact binder_not_bound reach hb' hx (by rw [← hnames]; exact hn0)
  have kept : (bindArgs u A args).root? (.binding A x) = u.root? (.binding A x) :=
    bind_fold_other args (u.beginActivation A) notin
  rw [ha, ht, kept, hnone] at hr
  cases hr

end Row

/-! ## What a control leaves of the store -/

section Controls

variable {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

theorem create_plain {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.create kind walk value dest n) accs eff = .next m₂ e) :
    StackOrder.Plain m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i mc hc
    cases h
    show StackOrder.Plain m1.store mc.store
    exact StackOrder.Plain.put_plain
      (StackOrder.Plain.put_plain StackOrder.Plain.refl (Store.put_root _ _ _)
        (fun v hv => by cases hv; rfl))
      (create_ok_store hc) (fun v hv => by cases hv; rfl)
  · cases h

theorem share_plain {o : ObjId} {dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.share o dest n) accs eff = .next m₂ e) :
    StackOrder.Plain m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' hc
    cases h
    show StackOrder.Plain m1.store m'.store
    exact StackOrder.Plain.share StackOrder.Plain.refl hc
  · cases h

end Controls

/-! ## A step -/

/-- A step that runs no row keeps the frames of the strand and writes no reference. -/
theorem pending_back (reach : R.Reached m) {s : StrandId} {st : Strand P} {p : Pending}
    {rest : List Pending} {u : Machine P} {e : List Effect} (hs : m.strand? s = some st)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next u e) :
    Back R m u := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have keep : ∀ {m₃ : Machine P} {st' : Strand P}, m₃.strands = m.strands → st'.frames = st.frames →
      StackOrder.Plain m.store m₃.store → Back R m (m₃.setStrand st') := by
    intro m₃ st' hm₃ hf pl
    refine back_of (fun y hy c hc => ?_) (fun g b x q ks _ hr => plain_back pl hr)
    rw [setStrand_strands, hm₃] at hy
    rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', _⟩
    · exact Or.inl (Old.self hmem (by rw [← hf]; exact hc))
    · exact Or.inl (Old.self hy' hc)
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      exact keep (release_strands hr) rfl (StackOrder.Plain.release StackOrder.Plain.refl hr)
  | endOfLife o recv =>
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      exact keep (endOfLife_strands hr) rfl (StackOrder.life_plain reach hr)
  | drop act =>
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      exact keep (by rw [Machine.dropActivation_strands, Machine.emit_strands]) rfl
        (by
          rw [Machine.dropActivation_store, Machine.emit_store]
          exact StackOrder.Plain.drop StackOrder.Plain.refl _)

omit [Code C P] in
/-- A begin checks an object at one type. -/
theorem begin_one {frames : List (Frame P)} {f : Frame P} {u : Store} {o : ObjId} {t t' : Ty}
    (one : beginAtType R.tc R.prog R.nodeOf frames f u o t = true)
    (two : beginAtType R.tc R.prog R.nodeOf frames f u o t' = true) : t' = t := by
  unfold beginAtType at one two
  cases stmt : statementAt R.prog R.nodeOf f with
  | none => simp [stmt] at one
  | some at_ =>
    obtain ⟨b, named⟩ := at_
    simp only [stmt, Bool.and_eq_true] at one two
    obtain ⟨⟨x, p⟩, mem, bound⟩ := List.any_eq_true.mp one.1.1
    have bound : boundState u f.act x = some ⟨.state o, []⟩ := by simpa using bound
    have first := List.all_eq_true.mp one.1.2 _ mem
    have second := List.all_eq_true.mp two.1.2 _ mem
    simp only [bound, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at first second
    exact (Prod.mk.inj (Option.some.inj (second.2.symm.trans first.2))).1

omit [Code C P] in
/-- A begin checks the declaration of each statement binding of the strand's frames that names the
object. -/
theorem begin_decl {frames : List (Frame P)} {f g : Frame P} {u : Store} {o : ObjId} {t : Ty} {fn j : Nat}
    {b : Body Ty} {y : String} (check : beginAtType R.tc R.prog R.nodeOf frames f u o t = true) (hg : g ∈ frames)
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) (hy : y ∈ b.atomicBinders)
    (bound : u.root? (.binding g.act y) = some (.ref ⟨.state o, []⟩)) : b.decl? y = some (t, .ref) := by
  unfold beginAtType at check
  split at check
  · cases check
  simp only [Bool.and_eq_true] at check
  have here := List.all_eq_true.mp check.2 g hg
  simp only [point, body, Option.bind_some, Option.all_some] at here
  have named := List.all_eq_true.mp here y hy
  have bs : boundState u g.act y = some ⟨.state o, []⟩ := by simp [boundState, bound]
  rw [bs] at named
  simpa using named

/-- Where a begin checks an object at every type it was created at, the machine keeps the walk
of that type for the object. -/
theorem begin_walk (reach : R.Reached m) {frames : List (Frame P)} {f : Frame P} {u : Store} {o : ObjId} {t : Ty}
    (walks : m.walks.any (·.1 == o) = true)
    (typed : ∀ t, R.CreatedAs m o t →
      beginAtType R.tc R.prog R.nodeOf frames f u o t = true)
    (created : R.CreatedAs m o t) : m.walk? o = some (releaseWalk R.tc t) := by
  cases found : m.walk? o with
  | none =>
    exfalso
    have absent : m.walks.find? (·.1 == o) = none := Option.map_eq_none_iff.mp found
    obtain ⟨x, mem, named⟩ := List.any_eq_true.mp walks
    exact List.find?_eq_none.mp absent x mem named
  | some w =>
    obtain ⟨⟨o', w'⟩, mem, eq⟩ := Option.map_eq_some_iff.mp found
    have key : o' = o := by simpa using List.find?_some mem
    have eq : w' = w := eq
    subst key eq
    obtain ⟨t', created', walk⟩ := WalkOrder.objects reach.1 reach.2.2.1 _ _ (List.mem_of_find?_eq_some mem)
    rw [walk, begin_one (typed t created) (typed t' created')]

/-- The control a row ends with keeps the records of statement bindings, but a begin, whose
new records `ContentsFit.beginType` types. -/
theorem row_back (reach : R.Reached m) (inv : BindersTyped R m) {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {u : Store} {evs : List RowEvent} {ctl : Control P}
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {M1 m₂ : Machine P} {env : Env} {accs : List Access}
    {eff e : List Effect} (run : R.Running m s st f)
    (res : R.result m st f = .ok u evs ctl) (rf : RowFacts R f u ctl fn j b node)
    (hfr : st.frames = f :: callers) (hM1s : M1.strands = m.strands)
    (hM1c : ∀ o, M1.counts o = m.counts o) (hM1t : M1.store = u) (vals : HostCalls.supplied env M1 f.origin ctl)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) : Back R m m₂ := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  have hfm : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok u evs ctl := res
  have rowb : (∀ x h gd, node.evs.getLast? ≠ some (Ev.atomicBegin x h gd)) →
      ∀ g bg x q ks, BinderSet.Binder R m g bg x → u.root? (.binding g.act x) = some (.ref q ks) →
        m.store.root? (.binding g.act x) = some (.ref q ks) := by
    intro nl g bg x q ks hB hr
    rw [← row_root reach run res rf hB fun _ e last =>
      Ev.not_begun (fun y h gd eq => nl y h gd (last.trans (congrArg some eq))) x]
    exact hr
  have moved : ∀ n, EdgeTo R.nodeOf fn node n →
      ∀ c ∈ ({ f with point := n } :: callers : List (Frame P)), Old R m c := by
    intro n hedge c hc
    obtain ⟨k, hk, _⟩ := hedge
    exact head_moved hmem hfr hc rfl rf.point hk
  have stay : ∀ (cs : List StrandId),
      ∀ c ∈ ({ f with children := cs } :: callers : List (Frame P)), Old R m c := by
    intro cs c hc
    exact head_moved hmem hfr hc rfl rf.point rf.point
  cases ctl with
  | goto n =>
    obtain ⟨lp, hedge⟩ := rf.edge
    have h2 := goto_strands hss
    rw [hM1s] at h2
    refine back_of (frames_set h2 fun c hc => Or.inl (moved n hedge c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB ?_
    rw [← hM1t, ← goto_store hss]
    exact hr
  | scopeExit es rs n =>
    obtain ⟨lp, hedge⟩ := rf.edge
    obtain ⟨ps, h2⟩ := scopeExit_strands hss
    rw [hM1s] at h2
    refine back_of (frames_set h2 fun c hc => Or.inl (moved n hedge c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB ?_
    rw [← hM1t, ← scopeExit_store hss]
    exact hr
  | call entry args dests resume =>
    obtain ⟨lp, _, hedge⟩ := rf.edge
    have h2 := call_strands hss
    rw [hM1s] at h2
    have hstore : m₂.store = bindArgs u (f.origin, (M1.counts f.origin).acts) args := by
      rw [← hM1t]
      exact call_store hss
    have hA : (f.origin, (M1.counts f.origin).acts) ∉ m.store.acts := by
      intro hin
      have hb := reach.2.2.1.placed.2.2.number _ hin
      rw [hM1c] at hb
      exact Nat.lt_irrefl _ hb
    refine back_of (frames_set h2 fun c hc => ?_) fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB ?_
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr ⟨fresh_entry reach hstore (fresh_root reach hex hA)
          ((entry_args reach run res).1 entry args dests resume rfl) rfl rfl, hA⟩
      · exact Or.inl (moved resume hedge c hc)
    · obtain ⟨y0, hy0, hg, _⟩ := hB
      have kept : m₂.store.root? (.binding g.act x) = M1.store.root? (.binding g.act x) :=
        call_same hss fun y heq =>
          act_ne_called reach hy0 hg f.origin (by rw [(Root.binding.inj heq).1, hM1c])
      rw [← hM1t, ← kept]
      exact hr
  | ret r =>
    obtain ⟨lp, _⟩ := rf.edge
    have pl := StackOrder.ret_store (initial := M1.store) StackOrder.Plain.refl hss
    refine back_of ?_ fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB (by rw [← hM1t]; exact plain_back pl hr)
    rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨g, rest, hcn, h2⟩
    · rw [hM1s] at h2
      intro y hy c hc
      rw [h2] at hy
      exact Or.inl (Old.self hy hc)
    · rw [hM1s] at h2
      exact frames_set h2 fun c hc => by simp at hc
    · rw [hM1s] at h2
      exact frames_set h2 fun c hc => by simp at hc
    · rw [hM1s] at h2
      exact frames_set h2 fun c hc =>
        Or.inl (Old.self hmem (by rw [hfr, hcn]; exact List.mem_cons_of_mem _ hc))
  | create kind w v dest n =>
    obtain ⟨lp, hedge⟩ := rf.edge
    have h2 := ctlCreate_strands hss
    rw [hM1s] at h2
    have pl := create_plain hss
    exact back_of (frames_set h2 fun c hc => Or.inl (moved n hedge c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB (by rw [← hM1t]; exact plain_back pl hr)
  | start entry args dest n walk =>
    obtain ⟨lp, _, hedge⟩ := rf.edge
    obtain ⟨Sn, h2, hSid, hSfr, _⟩ := start_out hss
    rw [hM1s] at h2
    have hstore : m₂.store = bindArgs u (f.origin ++ [(M1.counts f.origin).started], 0) args := by
      rw [← hM1t]
      exact start_store hss
    have hA : (f.origin ++ [(M1.counts f.origin).started], 0) ∉ m.store.acts := by
      intro hin
      have hb := reach.2.2.1.placed.2.2.child _ _ hin
      rw [hM1c] at hb
      exact Nat.lt_irrefl _ hb
    obtain ⟨kn, hkn, _⟩ := hedge
    refine back_of (frames_set_add h2 (fun c hc => Or.inl (head_moved hmem hfr hc rfl rf.point hkn)) ?_)
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB ?_
    · intro c hc
      rw [hSfr] at hc
      rw [List.mem_singleton.mp hc]
      exact ⟨fresh_entry reach hstore (fresh_root reach hex hA)
        ((entry_args reach run res).2 entry args dest n walk rfl) rfl (by rw [hSid]), by rw [hSid]; exact hA⟩
    · obtain ⟨y0, hy0, hg, _⟩ := hB
      have kept : m₂.store.root? (.binding g.act x) = M1.store.root? (.binding g.act x) :=
        start_same hss fun y heq =>
          act_ne_started reach hy0 hg f.origin (by rw [(Root.binding.inj heq).1, hM1c])
      rw [← hM1t, ← kept]
      exact hr
  | join n =>
    obtain ⟨lp, _⟩ := rf.edge
    have h2 := join_strands hss
    rw [hM1s] at h2
    exact back_of (frames_set h2 fun c hc => Or.inl (stay [] c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB (by rw [← hM1t, ← join_store hss]; exact hr)
  | joinOne dest n =>
    obtain ⟨lp, _⟩ := rf.edge
    obtain ⟨i, _, _, _, _, h2⟩ := joinOne_strands hss
    rw [hM1s] at h2
    exact back_of (frames_set h2 fun c hc => Or.inl (stay _ c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB (by rw [← hM1t, ← joinOne_store hss]; exact hr)
  | share o dest n =>
    obtain ⟨lp, hedge⟩ := rf.edge
    have h2 := ctlShare_strands hss
    rw [hM1s] at h2
    have pl := share_plain hss
    exact back_of (frames_set h2 fun c hc => Or.inl (moved n hedge c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB (by rw [← hM1t]; exact plain_back pl hr)
  | close handle dest n =>
    obtain ⟨lp, hedge⟩ := rf.edge
    obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
    rw [hM1s] at h2
    have pl := close_ctl_plain hss
    exact back_of (frames_set h2 fun c hc => Or.inl (moved n hedge c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB (by rw [← hM1t]; exact plain_back pl hr)
  | atomicEnd n =>
    obtain ⟨hedge, x0, hlast⟩ := rf.edge
    obtain ⟨ps, h2⟩ := ctlAtomicEnd_strands hss
    rw [hM1s] at h2
    refine back_of (frames_set h2 fun c hc => Or.inl (moved n hedge c hc))
      fun g bg x q ks hB hr => rowb (fun y h gd hl => ?_) g bg x q ks hB ?_
    · rw [hlast] at hl
      cases hl
    · rw [← hM1t, ← atomicEnd_store hss]
      exact hr
  | atomicBegin ob hd n =>
    obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
    rw [hM1s] at h2
    have hst : m₂.store = u := (atomicBegin_store hss).trans hM1t
    obtain ⟨x0, h0, gd0, hlast, hbound⟩ := rf.opens ob hd n rfl
    have capture : beginCapture R.code m st = some (f, u, hd.held ob) := by
      unfold beginCapture
      rw [run.2.2.2.1, run.2.2.2.2.1, hfr]
      simp only [hex]
    have roots : ∀ g bg y q ks, BinderSet.Binder R m g bg y →
        m₂.store.root? (.binding g.act y) = some (.ref q ks) →
        m.store.root? (.binding g.act y) = some (.ref q ks) ∨
          (g.act = f.act ∧ y ∈ (Ev.atomicBegin x0 h0 gd0).begun) := by
      intro g bg y q ks hB hr
      by_cases hx : g.act = f.act ∧ y ∈ (Ev.atomicBegin x0 h0 gd0).begun
      · exact Or.inr hx
      · left
        rw [hst] at hr
        rw [← row_root reach run res rf hB fun ha e last begun => hx ⟨ha, by
          rw [hlast] at last
          cases last
          exact begun⟩]
        exact hr
    have fr : Frames R m m₂ := frames_set h2 fun c hc => Or.inl (Old.self hmem (by rw [hfr]; exact hc))
    refine ⟨fr, fun o d h => ?_⟩
    rcases names_back (E := fun a y => a = f.act ∧ y ∈ (Ev.atomicBegin x0 h0 gd0).begun) fr roots h
      with old | ⟨g, bg, y, hB, ⟨ha, begun⟩, ⟨ks, hr⟩, hd'⟩
    · exact Or.inl old
    · right
      obtain ⟨y0, hy0, hg, fn', j', hpt, hbg, hy⟩ := hB
      obtain ⟨-, hgf⟩ := ExitActs.frames_unique reach hy0 hmem hg hfm ha
      rw [hgf] at hpt hr
      obtain ⟨o', held, bound⟩ := hbound.each y begun
      rw [hst, bound] at hr
      have eo : o' = o := by
        simp only [Option.some.injEq, Held.ref.injEq, Place.mk.injEq, Root.state.injEq, and_true] at hr
        exact hr.1
      subst eo
      obtain ⟨walks, typed⟩ := reach.known.contents.beginType run.2.1 run.1.2.2 st hmem f u _ capture o' held
      have pick : ∃ t, R.CreatedAs m o' t ∧
          ∀ d', BinderNames R m o' d' → d' = some (t, .ref) := by
        by_cases ex : ∃ d0, BinderNames R m o' d0
        · obtain ⟨d0, h0'⟩ := ex
          obtain ⟨t, hd0, hc⟩ := inv.created o' d0 h0'
          exact ⟨t, hc, fun d' h' => (inv.agree o' d' d0 h' h0').trans hd0⟩
        · obtain ⟨⟨o₂, walk⟩, mem, named⟩ := List.any_eq_true.mp walks
          have same : o₂ = o' := by simpa using named
          obtain ⟨t, created, _⟩ := WalkOrder.objects reach.1 reach.2.2.1 o' walk (same ▸ mem)
          exact ⟨t, created, fun d' h' => (ex ⟨d', h'⟩).elim⟩
      obtain ⟨t, created, olds⟩ := pick
      have hdt : d = some (t, .ref) := by
        rw [← hd']
        have e2 := Prod.mk.inj (Option.some.inj (hpt.symm.trans rf.point))
        rw [e2.1] at hbg
        have eb : bg = b := Option.some.inj (hbg.symm.trans rf.body)
        rw [eb] at hy ⊢
        exact begin_decl (typed t created) hfm rf.point rf.body hy bound
      exact ⟨t, hdt, created, begin_walk reach walks typed created,
        fun d' h' => (olds d' h').trans hdt.symm, fun t' other => begin_one (typed t created) (typed t' other),
        st, hmem, f, u, _, capture, held⟩
  | input dest n =>
    obtain ⟨lp, hedge⟩ := rf.edge
    have h2 := ctlInput_strands hss
    rw [hM1s] at h2
    have pl := StackOrder.Plain.input .refl vals hss
    exact back_of (frames_set h2 fun c hc => Or.inl (moved n hedge c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB (by rw [← hM1t]; exact plain_back pl hr)
  | host name args waits dest writes n =>
    obtain ⟨lp, hedge⟩ := rf.edge
    obtain ⟨mode, h2, _⟩ := ctlHost_strands hss
    rw [hM1s] at h2
    have pl := StackOrder.Plain.host .refl vals hss
    exact back_of (frames_set h2 fun c hc => Or.inl (moved n hedge c hc))
      fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB (by rw [← hM1t]; exact plain_back pl hr)
  | endExecution name args status dest =>
    have lp := rf.edge
    refine back_of (fun y hy c hc => Or.inl ?_) fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB ?_
    · rw [ctlEnd_strands hss, hM1s] at hy
      exact Old.self hy hc
    · rw [← hM1t, ← StackOrder.end_store hss]
      exact hr
  | tail entry args rel =>
    have lp := (rf.tail entry args rel rfl).1
    have h2 := tail_strands hss
    rw [hM1s] at h2
    have hstore : m₂.store = bindArgs u (f.origin, (M1.counts f.origin).acts) args := by
      rw [← hM1t]
      exact tail_store hss
    have hA : (f.origin, (M1.counts f.origin).acts) ∉ m.store.acts := by
      intro hin
      have hb := reach.2.2.1.placed.2.2.number _ hin
      rw [hM1c] at hb
      exact Nat.lt_irrefl _ hb
    refine back_of (frames_set h2 fun c hc => ?_) fun g bg x q ks hB hr => rowb lp.1 g bg x q ks hB ?_
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr ⟨fresh_entry reach hstore (fresh_root reach hex hA) (tail_args reach run res) rfl rfl, hA⟩
      · exact Or.inl (Old.self hmem (by rw [hfr]; exact List.mem_cons_of_mem _ hc))
    · obtain ⟨y0, hy0, hg, _⟩ := hB
      have kept : m₂.store.root? (.binding g.act x) = M1.store.root? (.binding g.act x) :=
        ControlSame.tail_same hss fun y heq =>
          act_ne_called reach hy0 hg f.origin (by rw [(Root.binding.inj heq).1, hM1c])
      rw [← hM1t, ← kept]
      exact hr
  | _ => exact False.elim rf.edge

/-- A step of any strand keeps or types the records of statement bindings. -/
theorem step_back (reach : R.Reached m) (inv : BindersTyped R m) {s : StrandId} {u : Machine P}
    {e : List Effect} (hss : stepStrand R.code R.env m s = .next u e) : Back R m u := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hshape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st hmem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    exact pending_back reach hs hss
  | nil =>
    rcases hshape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have hrun : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          replace hss := reach.plain hrun hfr hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next u e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          obtain ⟨fn, j, b, node, rf⟩ := row_facts reach hrun res
          have vals := HostCalls.supplied_counts (funext hM1c)
            (HostCalls.supplied_at reach.1 hrun hcomp hex)
          exact row_back reach inv hrun res rf hfr hM1s hM1c hM1t vals hss
    · obtain ⟨st', h2, _, _, _, _, hfr', _⟩ := joining_out hend hs hcomp hexh hp hmode hfr hss
      obtain ⟨fn, j, b, node, hg, _, _, ⟨k, hn, _⟩, _⟩ := hjoin
      have pl := StackOrder.joining_store hend hs hcomp hexh hp hmode StackOrder.Plain.refl
        (StackOrder.result_plain reach) hss
      refine back_of (frames_set h2 fun c hc => Or.inl ?_) fun g' bg x q ks _ hr => plain_back pl hr
      rw [hfr'] at hc
      exact head_moved hmem hfr hc rfl hg hn
    · obtain ⟨st', h2, _, _, alt⟩ :=
        atomic_out hend hs hcomp hexh hp hmode hfr hss
      have hst := StackOrder.atomic_store hend hs hcomp hexh hp hmode hss
      refine back_of (frames_set h2 fun c hc => Or.inl ?_) fun g' bg x q ks _ hr => by
        rw [hst] at hr
        exact hr
      rcases alt with ⟨_, hf, _⟩ | ⟨_, _, hf, _⟩
      · rw [hf] at hc
        exact Old.self hmem hc
      · rw [hf] at hc
        obtain ⟨fn, j, b, node, hg, _, _, ⟨k, hn, _⟩, _⟩ := hwait
        exact head_moved hmem hfr hc rfl hg hn
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 hmem hmode
      have pl := StackOrder.Plain.resume .refl hend hs hcomp hexh hp hmode vals given hss
      exact back_of (frames_set (resumed_strands hend hs hcomp hexh hp hfr hmode hss) fun c hc =>
        Or.inl (Old.self hmem hc)) fun g' bg x q ks _ hr => plain_back pl hr

/-- The host's production of an outcome keeps the records of statement
bindings. -/
theorem production_back {m' : Machine P} (reach : R.Reached m) {s : StrandId}
    (step : stepAt R.code R.env m (.host s) = some m') : Back R m m' := by
  obtain ⟨st, k, dest, writes, next, _, _, mem, _, _, mode, strands⟩ := HostCalls.produced_strands step
  have pl := StackOrder.Plain.production .refl step fun x k d w n hx mode =>
    (HostCalls.supplied_waiting reach.1 reach.2.2.1 (List.mem_of_find?_eq_some hx) mode).1
  exact back_of (frames_set strands fun c hc => Or.inl (Old.self mem hc)) fun g b x q ks _ hr => plain_back pl hr

/-! ## Every reached machine -/

omit [Code C P] [DecidableEq Ty] in
theorem names_congr {m₂ u : Machine P} (hs : m₂.strands = u.strands) (hst : m₂.store = u.store)
    {o : ObjId} {d : Option (Ty × BindMode)} (h : BinderNames R m₂ o d) : BinderNames R u o d := by
  obtain ⟨g, b, x, ⟨y, hy, hg, fn, j, h1, h2, h3⟩, ⟨ks, hr⟩, hd⟩ := h
  exact ⟨g, b, x, ⟨y, by rw [← hs]; exact hy, hg, fn, j, h1, h2, h3⟩, ⟨ks, by rw [← hst]; exact hr⟩, hd⟩

omit [DecidableEq Ty] in
/-- Machines of the same strands and store come from a machine alike. -/
theorem back_congr {m₂ u : Machine P} (back : Back R m u) (hs : m₂.strands = u.strands) (hst : m₂.store = u.store) :
    Back R m m₂ := by
  obtain ⟨fr, names⟩ := back
  refine ⟨fun y hy c hc => ?_, fun o d h => names o d (names_congr hs hst h)⟩
  rw [hst]
  exact fr y (by rw [← hs]; exact hy) c hc

omit [DecidableEq Ty] in
theorem typed_of_back {m₂ u : Machine P} (inv : BindersTyped R m) (back : Back R m u)
    (hs : m₂.strands = u.strands) (hst : m₂.store = u.store)
    (carry : ∀ o t, R.CreatedAs m o t →
      R.CreatedAs m₂ o t) : BindersTyped R m₂ := by
  obtain ⟨_, hb⟩ := back
  refine ⟨fun o d h => ?_, fun o d d' h h' => ?_⟩
  · rcases hb o d (names_congr hs hst h) with old | ⟨t, hd, hc, _⟩
    · obtain ⟨t, hd, hc⟩ := inv.created o d old
      exact ⟨t, hd, carry o t hc⟩
    · exact ⟨t, hd, carry o t hc⟩
  · rcases hb o d (names_congr hs hst h) with old | ⟨t, hd, _, _, all, only, _⟩ <;>
      rcases hb o d' (names_congr hs hst h') with old' | ⟨t', hd', made, _, all', _⟩
    · exact inv.agree o d d' old old'
    · exact all' d old
    · exact (all d' old').symm
    · rw [hd, hd', only t' made]

omit [DecidableEq Ty] in
/-- No reference of the start selects an object's state. -/
theorem typed_start : BindersTyped R (Machine.start R.code : Machine P) := by
  have none : ∀ o d, ¬ BinderNames R (Machine.start R.code : Machine P) o d := by
    intro o d h
    obtain ⟨g, b, x, _, ⟨_, hr⟩, _⟩ := h
    exact StartState.no_state hr rfl (.inl (List.mem_singleton_self _)) o rfl
  exact ⟨fun o d h => (none o d h).elim, fun o d d' h => (none o d h).elim⟩

omit [DecidableEq Ty] in
/-- A shift leaves the bindings of every frame, and names what was named. -/
theorem shift_names (here : R.At m) {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') :
    Frames R m m' ∧ ∀ o d, BinderNames R m' o d → BinderNames R m o d := by
  suffices parts : Frames R m m' ∧ ∀ g b x q ks, BinderSet.Binder R m g b x →
      m'.store.root? (.binding g.act x) = some (.ref q ks) →
        m.store.root? (.binding g.act x) = some (.ref q ks) by
    refine ⟨parts.1, fun o d h => ?_⟩
    rcases names_back (E := fun _ _ => False) parts.1 (fun g b x q ks hB hr => .inl (parts.2 g b x q ks hB hr)) h
      with old | ⟨_, _, _, _, ex, _⟩
    · exact old
    · exact ex.elim
  refine ⟨fun y hy c hc => .inl ?_, fun g b x q ks hB held => ?_⟩
  · rcases sh.mem hy with rfl | ⟨before, _⟩
    · have mem : sh.st ∈ m.strands := List.mem_of_find?_eq_some sh.found
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨sh.st, mem, sh.f, by rw [sh.frames]; exact List.mem_cons_self, rfl,
          fun fn k point => ⟨k, sh.node.symm.trans point⟩⟩
      · exact Old.self mem (by rw [sh.frames]; exact List.mem_cons_of_mem _ hc)
    · exact Old.self before hc
  · obtain ⟨y, hy, hg, _⟩ := hB
    rwa [sh.bindings here hy hg x] at held

omit [DecidableEq Ty] in
theorem shift_back (here : R.At m) {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') : Back R m m' :=
  ⟨(shift_names here sh).1, fun o d h => .inl ((shift_names here sh).2 o d h)⟩

/-- A step from a reached machine whose statement bindings are typed by the objects they name
leads to such a machine. The source's begin types suffice: nothing is asked of the next row. -/
theorem typed_step {m₁ m₂ : Machine P} {src : StepSource} (hr : R.Reached m₁) (inv : BindersTyped R m₁)
    (goes : R.Goes m₁ src m₂) : BindersTyped R m₂ := by
  have carry : ∀ o t, R.CreatedAs m₁ o t →
      R.CreatedAs m₂ o t := by
    intro o t c
    exact c.later goes
  cases hr.2.2.1.steps goes with
  | shift sh => exact typed_of_back inv (shift_back hr.2.2.1 sh) rfl rfl carry
  | honest step =>
  cases src with
  | strand s =>
    have hstep : stepBy R.code R.env m₁ s = some m₂ := step
    obtain ⟨u, e, hu⟩ := stepBy_next hstep
    have eq : m₂ = commit u e := by
      unfold stepBy at hstep
      simp only [hu] at hstep
      split at hstep
      · exact (Option.some.inj hstep).symm
      · cases hstep
    exact typed_of_back inv (step_back hr inv hu) (by rw [eq]; rfl) (by rw [eq]; rfl) carry
  | host s =>
    exact typed_of_back inv (production_back hr step) rfl rfl carry
  | terminate =>
    obtain ⟨_, _, _, hs, _, _, hst, _⟩ := stepAt_terminate step
    exact typed_of_back (u := m₁) inv ⟨fun _ hy _ hc => Or.inl (Old.self hy hc), fun o d h => Or.inl h⟩ hs hst carry

/-- Every machine a realized run reaches types its statement bindings by the objects they
name. -/
theorem bindersTyped_reached (h : R.Reached m) : BindersTyped R m :=
  h.invariant (fun m => BindersTyped R m) typed_start fun _ _ _ hr _ inv step => typed_step hr inv step

omit [DecidableEq Ty] in
/-- An object a statement binding names keeps its declared type across what `Back` relates. -/
theorem Back.same {u : Machine P} (back : Back R m u) (inv : BindersTyped R m) {o : ObjId}
    {d d' : Option (Ty × BindMode)} (h : BinderNames R m o d) (h' : BinderNames R u o d') : d' = d := by
  rcases back.2 o d' h' with old | ⟨_, _, _, _, all, _⟩
  · exact inv.agree o d' d old h
  · exact (all d h).symm

end StatementBindings
end Kernel

namespace Kernel

namespace WaitingKept

section Types

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {st : Strand P}
  {gs : List (Frame P)}

omit [Code C P] [DecidableEq Ty] in
/-- The type a stack gives an object's state is the declared type of a
statement binding that names the object. -/
theorem named_binder (mem : st ∈ m.strands) (sub : ∀ k ∈ gs, k ∈ st.frames) {o : ObjId} {u : Ty}
    (h : R.rootTy gs m.store (.state o) = some u) :
    StatementBindings.BinderNames R m o (some (u, .ref)) := by
  simp only [SeqRun.rootTy, stackRootTy] at h
  obtain ⟨k, hk, named⟩ := List.exists_of_findSome?_eq_some h
  cases hp : R.nodeOf k.point with
  | none => simp [hp] at named
  | some idx =>
    obtain ⟨fn, j⟩ := idx
    cases hb : R.prog[fn]? with
    | none => simp [hp, hb] at named
    | some b =>
      simp only [hp, hb, Option.bind_some] at named
      obtain ⟨x, found, decl⟩ := Option.bind_eq_some_iff.mp named
      have held := List.find?_some found
      refine ⟨k, b, x, ⟨st, mem, sub k hk, fn, j, hp, hb, List.mem_of_find?_eq_some found⟩,
        ⟨[], beq_iff_eq.mp held⟩, ?_⟩
      split at decl
      · rename_i eq
        cases decl
        exact eq
      · cases decl

end Types

end WaitingKept

end Kernel
