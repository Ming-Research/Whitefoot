module

public import Whitefoot.OwnProofs.ExitFrames
public import Whitefoot.OwnProofs.StateOrigins
public import Whitefoot.OwnProofs.StateLanding
public import Whitefoot.OwnProofs.HoldingChanges
public import Whitefoot.OwnProofs.CallCover
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-!
# The origins of state selections along a run (#1642)

`FrameStateOrigins` follows from `StateOriginsLanding` by the induction over
a run of `FrameSteps.lean`, with `trackedAt` as the fact of a frame at its
point and `originsAt` as the fact of a waiting frame at its own point.

A step keeps the fact of every frame it leaves alone: a state a reference of
the frame selects in the later store it selected in the earlier one, and the
entry records read only the last bindings of the frame's activation. A call
binds a reference parameter and its entry copy to the same reference, which
the trace records. A start passes only values. A frame
whose statement is not open reads no holding, so a strand that ends or
begins an atomic statement leaves the facts of its other frames as they were:
`AtomicStackHolds` leaves no statement open below the top while the strand
holds nothing.
-/

@[expose] public section


namespace Kernel.StateRuns

open ExitFacts ExitHistory FrameSteps Strands

/-! ## The facts of a frame -/

section
variable {Ty : Type} {u v : Store} {t t' : History} {held held' : List ObjId} {act : ActId}
  {b : Body Ty} {j : Nat} {a : AState Ty} {o : ObjId}

theorem entryRecords_keep (q : Quiet act t t') (e : entryRecords t act b o) : entryRecords t' act b o := by
  obtain ⟨x, k, ts, base, last, sel⟩ := e
  exact ⟨x, k, ts, base, (q _).trans last, sel⟩

theorem stateOrigin_keep (q : Quiet act t t') : stateOrigin held t act b j o → stateOrigin held t' act b j o
  | .inl l => .inl l
  | .inr e => .inr (entryRecords_keep q e)

theorem bindsHeld_keep (q : Quiet act t t') {x : String} : bindsHeld t held act x o → bindsHeld t' held act x o
  | ⟨mem, k, support, last⟩ => ⟨mem, k, support, (q _).trans last⟩

theorem tracked_keep (k : FrameSteps.Holds u t v t' act) (h : trackedAt u t held act b j a) :
    trackedAt v t' held act b j a := by
  obtain ⟨holders, binders, targets⟩ := h
  refine ⟨fun g hg valid o sel => ?_, binders, fun g hg valid o sel => ?_⟩
  · rcases holders g hg valid o (k.1 g.name (.state o) sel) with e | ⟨x, opened, binds, has⟩
    · exact .inl (entryRecords_keep k.2 e)
    · exact .inr ⟨x, opened, bindsHeld_keep k.2 binds, has⟩
  · obtain ⟨uses, i, ts, base, last, sl⟩ := sel
    rcases targets g hg valid o ⟨k.1 g.name (.state o) uses, i, ts, base, (k.2 _).symm.trans last, sl⟩ with
      e | ⟨x, opened, binds, has⟩
    · exact .inl (entryRecords_keep k.2 e)
    · exact .inr ⟨x, opened, bindsHeld_keep k.2 binds, has⟩

theorem origins_keep (k : FrameSteps.Holds u t v t' act) (h : originsAt u t held act b j a) :
    originsAt v t' held act b j a := by
  intro o ⟨g, hg, valid, sel⟩
  exact stateOrigin_keep k.2 (h o ⟨g, hg, valid, k.1 g.name (.state o) sel⟩)

theorem tracked_reheld (c : ∀ x, labelAt b j ≠ some (some x)) (h : trackedAt u t held act b j a) :
    trackedAt u t held' act b j a := by
  obtain ⟨holders, binders, targets⟩ := h
  refine ⟨fun g hg valid o sel => ?_, binders, fun g hg valid o sel => ?_⟩
  · rcases holders g hg valid o sel with e | ⟨_, ⟨t, l, _⟩, _, _⟩
    · exact .inl e
    · exact (c t l).elim
  · rcases targets g hg valid o sel with e | ⟨_, ⟨t, l, _⟩, _, _⟩
    · exact .inl e
    · exact (c t l).elim

end

/-! ## A body without atomic statements opens none -/

section
variable {Ty : Type} {b : Body Ty}

private theorem head_mem {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => cases h
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self

private theorem foldl_inv {α β : Type} (p : α → Prop) (f : α → β → α) (step : ∀ x y, p x → p (f x y)) :
    ∀ (l : List β) (x : α), p x → p (l.foldl f x) := by
  intro l
  induction l with
  | nil => intro x h; exact h
  | cons y ys ih => intro x h; exact ih (f x y) (step x y h)

private theorem no_atomic (h : b.hasAtomic = false) {node : Node Ty} (hn : node ∈ b.nodes) {e : Ev Ty}
    (he : e ∈ node.evs) : Ev.openAfter (none : Option String) e = some none := by
  have h' := h
  unfold Body.hasAtomic at h'
  rw [List.any_eq_false] at h'
  have h2 := h' node hn
  rw [Bool.not_eq_true, List.any_eq_false] at h2
  have h3 := h2 e he
  cases e
  case call _ _ _ _ tail => cases tail <;> rfl
  all_goals simp [Ev.openAfter] at h3 ⊢

private theorem node_closed (h : b.hasAtomic = false) {node : Node Ty} (hn : node ∈ b.nodes) :
    node.openAfter none = some none := by
  unfold Node.openAfter
  suffices all : ∀ evs : List (Ev Ty), (∀ e ∈ evs, e ∈ node.evs) →
      evs.foldlM (fun o e => Ev.openAfter o e) (none : Option String) = some none from
    all _ fun _ h => h
  intro evs
  induction evs with
  | nil => intro _; rfl
  | cons e es ih =>
    intro sub
    rw [List.foldlM_cons, no_atomic h hn (sub e List.mem_cons_self)]
    exact ih fun x hx => sub x (List.mem_cons_of_mem _ hx)

/-- A body with no atomic event labels no node with an open statement. -/
theorem label_closed (h : b.hasAtomic = false) (j : Nat) (x : String) : labelAt b j ≠ some (some x) := by
  intro eq
  have mem : some (some x) ∈ b.opensOnEntry := by
    unfold labelAt at eq
    cases hj : b.opensOnEntry[j]? with
    | none => rw [hj] at eq; cases eq
    | some w =>
      rw [hj] at eq
      simp only [Option.bind_some, id_eq] at eq
      subst eq
      exact List.mem_of_getElem? hj
  have inv : ∀ w ∈ b.opensOnEntry, ∀ y, w ≠ some (some y) := by
    unfold Body.opensOnEntry
    refine foldl_inv (fun acc : List (Option (Option String)) => ∀ w ∈ acc, ∀ y, w ≠ some (some y)) _ ?_ _ _
      (fun _ hw => by cases hw)
    intro acc k hacc w hw y hy
    rcases List.mem_append.mp hw with old | new
    · exact hacc w old y hy
    rw [List.mem_singleton] at new
    subst new
    split at hy
    · cases hy
    · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp (head_mem hy)
      cases ha : acc[i]? with
      | none => simp [ha] at hi
      | some w =>
        have hw := hacc w (List.mem_of_getElem? ha)
        cases w with
        | none => simp [ha] at hi
        | some z =>
          cases z with
          | some z => exact hw z rfl
          | none =>
            cases hn : b.nodes[i]? with
            | none => simp [ha, hn] at hi
            | some node => simp [ha, hn, node_closed h (List.mem_of_getElem? hn)] at hi
  exact inv _ mem x rfl

end

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

/-- A frame whose statement is not open at its point. -/
def Closed (R : SeqRun C P Ty) (g : Frame P) : Prop :=
  ∀ fn j (b : Body Ty) x, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → labelAt b j ≠ some (some x)

omit [Code C P] [DecidableEq Ty] in
/-- No frame of a stack holding nothing has an open statement. -/
theorem closed_stack {store : Store} :
    ∀ fs : List (Frame P), stackHolding R store fs [] → ∀ g ∈ fs, Closed R g := by
  intro fs
  induction fs with
  | nil => intro _ _ hg; cases hg
  | cons f rest ih =>
    intro hold g hg
    rcases HoldingChanges.stackHolding_cons hold with ⟨absent, tail⟩ | ⟨fn, j, b, hn, hb, c⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · intro _ _ _ _ hn
        exact nomatch absent.symm.trans hn
      · exact ih tail g hg
    rcases c with ⟨nat, tail⟩ | ⟨_, lab, tail⟩ | ⟨x, _, _, names, _⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · intro fn' j' b' x' hn' hb'
        rw [hn] at hn'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
        rw [hb] at hb'
        cases hb'
        exact label_closed nat j x'
      · exact ih tail g hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · intro fn' j' b' x' hn' hb'
        rw [hn] at hn'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
        rw [hb] at hb'
        cases hb'
        unfold labelAt
        rw [lab]
        simp
      · exact ih tail g hg
    · obtain ⟨_, bad, _⟩ := HoldingChanges.holds_target names
      cases bad

omit [Code C P] [DecidableEq Ty] in
/-- A frame inside a statement holds the objects of its strand, which the
statement's bindings name, and no frame above or below it is inside a
statement. -/
theorem _root_.Kernel.OpenStates.holding_split {store : Store} :
    ∀ (younger : List (Frame P)) {g : Frame P} {older : List (Frame P)} {objects : List ObjId},
      stackHolding R store (younger ++ g :: older) objects → ∀ {fn j : Nat} {b : Body Ty} {x : String},
      R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → labelAt b j = some (some x) →
      NamesAll store g.act x (b.statementBinders x) objects ∧ stackHolding R store older [] ∧
        ∀ k ∈ younger, ∀ fn' j' (b' : Body Ty) y, R.nodeOf k.point = some (fn', j') → R.prog[fn']? = some b' →
          labelAt b' j' ≠ some (some y)
  | [], g, older, objects, h, fn, j, b, x, point, body, label => by
    rcases HoldingChanges.stackHolding_node h point body with ⟨no, _⟩ | ⟨_, closed, _⟩ | ⟨y, _, opened, names, rest⟩
    · exact (label_closed no j x label).elim
    · cases closed.symm.trans label
    · cases opened.symm.trans label
      exact ⟨names, rest, fun _ hk => absurd hk List.not_mem_nil⟩
  | k :: younger, g, older, objects, h, fn, j, b, x, point, body, label => by
    rcases HoldingChanges.stackHolding_cons h with ⟨absent, rest⟩ | ⟨fk, jk, bk, hn, hb, c⟩
    · obtain ⟨names, below, above⟩ := OpenStates.holding_split younger rest point body label
      refine ⟨names, below, fun k' hk' => ?_⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · intro _ _ _ _ hn
        exact nomatch absent.symm.trans hn
      · exact above k' hk'
    have rest : stackHolding R store (younger ++ g :: older) objects ∧ ∀ y, labelAt bk jk ≠ some (some y) := by
      rcases c with ⟨no, rest⟩ | ⟨_, shut, rest⟩ | ⟨y, _, _, _, rest⟩
      · exact ⟨rest, label_closed no jk⟩
      · refine ⟨rest, fun y opened => ?_⟩
        cases shut.symm.trans opened
      · obtain ⟨_, bad, _⟩ := HoldingChanges.holds_target (OpenStates.holding_split younger rest point body label).1
        cases bad
    obtain ⟨rest, shut⟩ := rest
    have closed : ∀ fn' j' (b' : Body Ty) y, R.nodeOf k.point = some (fn', j') → R.prog[fn']? = some b' →
        labelAt b' j' ≠ some (some y) := by
      intro fn' j' b' y hn' hb'
      rw [hn] at hn'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
      rw [hb] at hb'
      cases hb'
      exact shut y
    obtain ⟨names, below, above⟩ := OpenStates.holding_split younger rest point body label
    refine ⟨names, below, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact closed
    · exact above k' hk'

/-- What the run keeps at a frame, read at its point. -/
def Tracked (R : SeqRun C P Ty) (u : Store) (t : History) (h : List ObjId) (g : Frame P)
    (_rest : List (Frame P)) : Prop :=
  trackedFrame R u t h g

/-- What `FrameStateOrigins` says of a waiting frame, read at its own point. -/
def Waiting (R : SeqRun C P Ty) (u : Store) (t : History) (h : List ObjId) (g : Frame P)
    (_rest : List (Frame P)) : Prop :=
  ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
    originsAt u t h g.act b j a

/-! ## The frames a step begins -/

section
variable {m N : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}

private theorem frame_at {ctl : Control P} {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) :
    (∃ fn j b a, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a) ∨
      R.SuppliedRow m st f := by
  rcases running_cases reach.1 run with ⟨fn, j, point, hz⟩ | library
  rotate_left
  · exact .inr library
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨_, a, _, hat, _, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, hi, _, rfl⟩ := nodeAt?_some hat
  exact .inl ⟨fn, j, b, a, point, body, Realized.stateAt_of body hi⟩

theorem top_frame {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f) :
    RootAligned R m.store f ∧ FrameStep.Allocated m f.act := by
  obtain ⟨_, live, found, _, mode, callers, frames⟩ := run
  have mem := List.mem_of_find?_eq_some found
  have ready := rootAligned_ready reach live mem
  simp only [ExitHistory.Ready, mode] at ready
  have hf : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  exact ⟨(ready f hf).2.2, reach.2.2.1.allocated mem hf⟩

theorem fresh_call {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (o : StrandId) (name : String) :
    m.store.root? (.binding (o, (m.counts o).acts) name) = none := by
  obtain ⟨_, roots, bounds⟩ := reach.2.2.1.placed
  cases h : m.store.root? (.binding (o, (m.counts o).acts) name) with
  | none => rfl
  | some w =>
    have ex := roots _ _ (ov_root?_mem h)
    simp [Store.rootExists] at ex
    exact absurd (bounds.number _ ex) (Nat.lt_irrefl _)

theorem fresh_child {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (o : StrandId) (name : String) :
    m.store.root? (.binding (o ++ [(m.counts o).started], 0) name) = none := by
  obtain ⟨_, roots, bounds⟩ := reach.2.2.1.placed
  cases h : m.store.root? (.binding (o ++ [(m.counts o).started], 0) name) with
  | none => rfl
  | some w =>
    have ex := roots _ _ (ov_root?_mem h)
    simp [Store.rootExists] at ex
    exact absurd (bounds.child o _ ex) (Nat.lt_irrefl _)

/-- A binding of a new activation that the call does not bind selects nothing. -/
theorem unbound {ctl : Control P} {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) {act : ActId} (ne : act ≠ f.act)
    (fresh : ∀ name, m.store.root? (.binding act name) = none) {args : List (String × Held)}
    {name : String} (hn : name ∉ args.map Prod.fst) {r : Root}
    (sel : RootPoints (bindArgs u act args) act name r) : False := by
  obtain ⟨held, ts, get, ht, sel⟩ := sel
  have same : (bindArgs u act args).root? (.binding act name) = u.root? (.binding act name) :=
    Kernel.bind_fold_other args (u.beginActivation act) hn
  rw [same] at get
  obtain ⟨_, _, get', _, _⟩ := other_row reach run res ne name r ⟨held, ts, get, ht, sel⟩
  rw [fresh] at get'
  cases get'

/-- A valid reference at the entry of a body is a reference parameter. -/
private theorem entry_params {now : Prop} {fn : Nat} {b : Body Ty} {a : AState Ty} {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (body : R.prog[fn]? = some b) (state : R.stateAt fn 0 = some a) :
    ∀ h ∈ a.holders, h.invalid = none → ∃ t, (h.name, t, BindMode.ref) ∈ b.params := by
  have ins := Realized.ins_of_stateAt body state
  obtain ⟨extra, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have ne : 0 < b.nodes.length := by
    have lt := (List.getElem?_eq_some_iff.mp ins).1
    rw [pass.run] at lt
    have sizes := Joins.recorded_first R.tc (R.pr fn) b extra _ (Nat.le_refl _)
    exact Nat.lt_of_lt_of_le lt (Nat.le_of_eq sizes.1)
  have tr := Joins.entry_transfer ne ins
  intro h hh valid
  obtain ⟨y, hy, eq, _, _⟩ := tr.refs h hh valid
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  rw [Holder.atHeader_name] at eq
  obtain ⟨t, ref, _⟩ := NodeEntry.entry_holder b z hz
  exact ⟨t, eq ▸ ref⟩

/-- An atomic statement's binding is no parameter. -/
private theorem binder_param {now : Prop} {fn : Nat} {b : Body Ty} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (body : R.prog[fn]? = some b)
    {x : String} (hx : x ∈ b.atomicBinders) {t : Ty} (par : (x, t, BindMode.ref) ∈ b.params) : False := by
  have form := reach.1.2.1
  simp only [programFormed, Bool.and_eq_true] at form
  have shape := List.all_eq_true.mp form.2.2.1 b (List.mem_of_getElem? body)
  simp only [Body.atomicsFormed, Bool.and_eq_true] at shape
  have apart := List.all_eq_true.mp shape.1.1.1.2 x hx
  have any : b.params.any (·.1 == x) = true := List.any_eq_true.mpr ⟨_, par, by simp⟩
  simp [any] at apart

/-- The names a call of a function of the program binds are distinct. -/
theorem names_nodup {now : Prop} {fn : Nat} {b : Body Ty} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (body : R.prog[fn]? = some b) :
    b.boundNames.Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
  have h := List.all_eq_true.mp names b (List.mem_of_getElem? body)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

private theorem binders_closed {now : Prop} {fn : Nat} {b : Body Ty} {a : AState Ty} {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (body : R.prog[fn]? = some b) (state : R.stateAt fn 0 = some a) :
    ∀ x ∈ b.atomicBinders, ∀ h ∈ a.holders, h.name = x → h.invalid = none →
      isOpen b 0 x ∧ Joins.Has (fun l => l.root = .state x) h.targets := by
  intro x hx h hh hname valid
  obtain ⟨t, par⟩ := entry_params reach body state h hh valid
  rw [hname] at par
  exact (binder_param reach body hx par).elim

/-- The frame of an activation that binds a function's names, each reference
parameter's entry copy with it, has the tracked facts at its entry. -/
private theorem enters {now now' : Prop} {o : StrandId} {entry : P} {args : List (String × Held)} {dests : List Place}
    {K : Machine P → Prop} (reach : R.ReachedOver now K m) {act : ActId}
    (entries : ∃ callee cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧
      args.map Prod.fst = cb.boundNames ∧ (args.map Prod.fst).Nodup ∧
      ∀ (k : Nat) (x : String) (t : Ty), cb.params[k]? = some (x, t, BindMode.ref) →
        ∃ hx hy, (x, hx) ∈ args ∧ (entryName x, hy) ∈ args ∧ hy.sameRef hx = true)
    (reachN : R.ReachedOver now' K N) (hN : N.store = bindArgs u act args) (held : List ObjId) :
    trackedFrame R N.store N.trace held { point := entry, act, dests, origin := o } := by
  intro fn j b a pt hb ha
  obtain ⟨callee, cb, hcb, hentry, _, nodup, copies⟩ := entries
  change R.nodeOf entry = some (fn, j) at pt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans pt))
  obtain rfl : cb = b := Option.some.inj (hcb.symm.trans hb)
  have origin : ∀ h ∈ a.holders, h.invalid = none → ∀ o,
      selectsState N.store act h.name o → entryRecords N.trace act cb o := by
    intro h hh valid o sel
    obtain ⟨t, par⟩ := entry_params reach hb ha h hh valid
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp par
    obtain ⟨hx, hy, memx, memy, same⟩ := copies k h.name t hk
    obtain ⟨w, ts, get, ht, selts⟩ := sel
    rw [hN, Kernel.bindArgs_root nodup memx] at get
    cases get
    have gety : N.store.root? (.binding act (entryName h.name)) = some hy := by
      rw [hN]
      exact Kernel.bindArgs_root nodup memy
    simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨⟨⟨keyseq, _⟩, tseq⟩, baseeq⟩ := same
    obtain ⟨i, _, last, _⟩ := recordedAt reachN _ _ _ gety (tseq.trans ht)
    refine ⟨h.name, i, ts, hy.support, last, ?_⟩
    simpa only [Held.support, keyseq, baseeq] using selts
  exact ⟨fun h hh valid o sel => .inl (origin h hh valid o sel), binders_closed reach hb ha,
    fun h hh valid o sel => .inl (origin h hh valid o sel.1)⟩

/-- The frame a call begins has the tracked facts at its entry: each
reference parameter's entry copy records what the parameter selects. -/
theorem call_entry {entry n : P} {args : List (String × Held)} {dests : List Place}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.call entry args dests n)) (reachN : R.ReachedOver False K N)
    (hN : N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args) (held : List ObjId) :
    trackedFrame R N.store N.trace held
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } :=
  enters reach (call_entries reach.1 run res) reachN hN held

/-- The frame a self-tail transfer begins has them too [FN-10]. -/
theorem tail_entry {entry : P} {args : List (String × Held)} {dests : List Place}
    {rel : List (Place × (Owned → List ObjId))}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.tail entry args rel)) (reachN : R.ReachedOver False K N)
    (hN : N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args) (held : List ObjId) :
    trackedFrame R N.store N.trace held
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } :=
  enters reach (tail_entries reach.1 run res) reachN hN held

/-- The frame a start begins has the tracked facts at its entry: it binds
only values. -/
theorem start_entry {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.start entry args dest n walk))
    (hN : N.store = bindArgs u (f.origin ++ [(m.counts f.origin).started], 0) args) (held : List ObjId) :
    trackedFrame R N.store N.trace held
      { point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
        origin := f.origin ++ [(m.counts f.origin).started] } := by
  intro fn j b a pt hb ha
  have top := top_frame reach run
  obtain ⟨land, passed⟩ := row_landing reach run res top.1
  obtain ⟨callee, hentry, names⟩ := land.2
  change R.nodeOf entry = some (fn, j) at pt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans pt))
  rw [hb] at names
  simp only [Option.map_some, Option.getD_some] at names
  have nodup : (args.map Prod.fst).Nodup := by
    rw [names]
    exact names_nodup reach hb
  have ne : ((f.origin ++ [(m.counts f.origin).started], 0) : ActId) ≠ f.act := by
    intro eq
    have reserved := top.2.2
    rw [← eq] at reserved
    exact Nat.lt_irrefl _ (reserved _ _ (List.prefix_refl _))
  have empty : ∀ h ∈ a.holders, h.invalid = none → ∀ o,
      ¬ selectsState N.store (f.origin ++ [(m.counts f.origin).started], 0) h.name o := by
    intro h hh valid o sel
    obtain ⟨t, par⟩ := entry_params reach hb ha h hh valid
    have mem : h.name ∈ args.map Prod.fst := by
      rw [names, Body.boundNames]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, par, rfl⟩)
    obtain ⟨⟨y, w⟩, hw, hy⟩ := List.mem_map.mp mem
    simp only at hy
    subst hy
    obtain ⟨w', ts, get, ht, _⟩ := sel
    rw [hN, Kernel.bindArgs_root nodup hw] at get
    cases get
    rw [show w.targets = none from passed _ hw] at ht
    cases ht
  refine ⟨fun h hh valid o sel => (empty h hh valid o sel).elim, binders_closed reach hb ha,
    fun h hh valid o sel => (empty h hh valid o sel.1).elim⟩

end

/-! ## The instance -/

omit [Code C P] in
private theorem wait_of {u : Store} {t : History} {h : List ObjId} {f : Frame P} {rest : List (Frame P)}
    {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (pt : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a)
    (o : originsAt u t h f.act b j a) : Waiting R u t h f rest := by
  intro fn' j' b' a' pt' hb' ha'
  rw [pt] at pt'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pt')
  rw [hb] at hb'
  cases hb'
  rw [ha] at ha'
  cases ha'
  exact o

omit [Code C P] in
private theorem lands_of {u : Store} {t : History} {h : List ObjId} {f : Frame P} {callers : List (Frame P)}
    {fn j : Nat} {b : Body Ty} {a : AState Ty} {ctl : Control P}
    (pt : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a)
    (land : originLanding R u t h f b j a ctl) : Lands (Tracked R) (Waiting R) u t h f callers ctl := by
  cases ctl <;> simp only [originLanding, Lands] at land ⊢
  all_goals first
    | exact land
    | exact land.1
    | exact ⟨land.1, wait_of pt hb ha land.2⟩
    | trivial

omit [DecidableEq Ty] in
/-- A reference the start holds uses no object's state. -/
theorem start_uses_none {c : C} {r : Root} {held : Held} {ts : List Place}
    (get : (Machine.start c : Machine P).store.root? r = some held) (ht : held.targets = some ts) (o : ObjId) :
    ¬ UsesState ts held.support o := by
  rintro ((⟨q, hq, root⟩ | ⟨q, hq, root⟩) | ⟨q, hq, root⟩)
  · exact StartState.no_state get ht (.inl hq) o root
  · exact StartState.no_state get ht (.inr (List.mem_append_left _ (by rw [hq]; exact List.mem_singleton_self _))) o root
  · exact StartState.no_state get ht (.inr (List.mem_append_right _ hq)) o root

/-- The origins of state selections as a fact of the induction over a run. -/
def stateTracking {K : Machine P → Prop} (H : AtomicStackHolds) (L : StateOriginsLanding) (R : SeqRun C P Ty) :
    FrameSteps.Tracking R K where
  At := Tracked R
  Wait := Waiting R
  Closed := Closed R
  keep hk k := fun fn j b a pt hb ha => tracked_keep (hk _ List.mem_cons_self) (k fn j b a pt hb ha)
  keepWait hk k := fun fn j b a pt hb ha => origins_keep (hk _ List.mem_cons_self) (k fn j b a pt hb ha)
  children _ k := k
  childrenWait _ k := k
  move _ _ at_ here k := fun fn' j' b' a' pt hb ha => k fn' j' b' a' (at_.trans (here.symm.trans pt)) hb ha
  reheld _ c _ k := fun fn j b a pt hb ha => tracked_reheld (c fn j b · pt hb) (k fn j b a pt hb ha)
  closed {N sid y} reach live hs hold g hg := by
    obtain ⟨stack, atomic, _⟩ := H _ _ _ R N sid y reach live hs
    have empty : y.holding = [] := by
      rcases hold with e | ⟨o, hd, seen, p, mode⟩
      · exact e
      · exact atomic o hd seen p mode
    rw [empty] at stack
    exact closed_stack _ stack g hg
  initial reach := by
    intro fn j b a pt hb ha
    have he : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
    change R.nodeOf (Code.entry R.code) = some (fn, j) at pt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans pt))
    refine ⟨fun h _ _ o sel => ?_, binders_closed reach hb ha, fun h _ _ o sel => ?_⟩
    rotate_left
    · obtain ⟨⟨held, ts, get, ht, uses⟩, _⟩ := sel
      exact absurd uses (start_uses_none get ht o)
    · obtain ⟨held, ts, get, ht, uses⟩ := sel
      exact absurd uses (start_uses_none get ht o)
  landing reach run stack res _ input := by
    rcases frame_at reach run res with ⟨fn, j, b, a, pt, hb, ha⟩ | library
    rotate_left
    · refine Lands.library (library.control res) fun n mem => ?_
      intro fn j b a pt _ _
      exact nomatch (library.stays _ _ _ res n mem).1.symm.trans pt
    exact lands_of pt hb ha (L H _ _ _ R _ _ _ _ _ fn j b a _ _ _ reach run stack pt hb ha
      (input fn j b a pt hb ha) res)
  call reach run _ res _ reachN hN _ _ := call_entry reach run res reachN hN _
  tail reach run _ res _ reachN hN _ _ := tail_entry reach run res reachN hN _
  start reach run _ res _ _ hN _ := start_entry reach run res hN _

end Kernel.StateRuns

namespace Kernel

open ExitFacts StateRuns

/-- Block L4 (#1642): the origins of the states every frame uses follow
from the step of one row, by induction over the run. -/
theorem frameStateOrigins_of_landing : StateOriginsLanding → FrameStateOrigins := by
  intro L H C P Ty _ _ R _ _ m s st reach live hs f hf fn j b a pt hb ha
  have mem := List.mem_of_find?_eq_some hs
  have ready := FrameSteps.ready (stateTracking H L R) reach live mem
  obtain ⟨holding, atomic, _⟩ := H C P Ty R m s st reach live hs
  unfold FrameSteps.Ready at ready
  cases mode : st.mode with
  | run =>
    simp only [mode] at ready
    obtain ⟨_, k⟩ := ready.mem f hf
    exact originsAt_of_trackedAt (k fn j b a pt hb ha)
  | joining ids cells p =>
    simp only [mode] at ready
    cases hfs : st.frames with
    | nil => rw [hfs] at hf; cases hf
    | cons g rest =>
      rw [hfs] at hf ready
      rcases List.mem_cons.mp hf with rfl | below
      · exact ready.2.2 fn j b a pt hb ha
      · obtain ⟨_, k⟩ := ready.2.1.mem f (List.mem_cons_of_mem _ below)
        exact originsAt_of_trackedAt (k fn j b a pt hb ha)
  | atomic o hd seen p =>
    have empty := atomic o hd seen p mode
    simp only [mode] at ready
    rw [empty] at holding ⊢
    have closed := closed_stack (R := R) _ holding
    cases hfs : st.frames with
    | nil => rw [hfs] at hf; cases hf
    | cons g rest =>
      rw [hfs] at hf ready closed
      rcases List.mem_cons.mp hf with rfl | below
      · exact ready.2.2 fn j b a pt hb ha
      · obtain ⟨_, k⟩ := ready.2.1.mem f (List.mem_cons_of_mem _ below)
        exact originsAt_of_trackedAt (tracked_reheld
          (closed f (List.mem_cons_of_mem _ below) fn j b · pt hb) (k fn j b a pt hb ha))
  | host k' dest writes p produced =>
    simp only [mode] at ready
    obtain ⟨_, k⟩ := ready.2.mem f hf
    exact originsAt_of_trackedAt (k fn j b a pt hb ha)

/-- Block L4 (#1642): the origins of the states every frame uses, from the
step of one row (#1641). -/
theorem frameStateOrigins : FrameStateOrigins :=
  frameStateOrigins_of_landing stateOriginsLanding

end Kernel
