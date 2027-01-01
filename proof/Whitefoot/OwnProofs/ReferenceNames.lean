module

public import Whitefoot.OwnProofs.CallCover
public import Whitefoot.OwnProofs.ExitPending
public import Whitefoot.OwnProofs.OwedBinding
public import Whitefoot.OwnProofs.RowBinding
public import Whitefoot.OwnProofs.RowEditFacts
public import Whitefoot.OwnProofs.RowPrefixReferences
public import Whitefoot.OwnProofs.StateRuns
public import Whitefoot.OwnProofs.Strands

/-!
# Part L4, block E (#1630): the bindings that can hold a reference

A binding of a frame's activation holds a reference only where it is a
reference variable of the frame's function or the entry copy of a reference
parameter (`MayHoldRef`). A row
records each reference it writes: a formation's or a selection's binder and an
atomic statement's binding are reference variables. A call passes a value
parameter an owned value, and a start passes only owned values. So the fact holds of every
frame of a run, by the induction of `FrameSteps.lean` (`nameTracking`).

A scope exit queues whole releases only of value bindings and of temporaries
that hold values (`ExitHistory.DueBinding`), so such a binding holds no
reference when its release runs: `wholeBindingReleaseHoldsNoRef`, the premise
of `OwedBindingStepAgrees`.
-/

@[expose] public section


namespace Kernel
namespace ReferenceNames

open ExitHistory

/-- The names under which an activation of `b` can hold a reference. -/
def MayHoldRef {Ty : Type} (b : Body Ty) (x : String) : Prop :=
  (∃ t, b.decl? x = some (t, .ref)) ∨ ∃ p ∈ b.params, x = entryName p.1

/-- The names an activation of `b` reads a reference under: a reference
variable's, or an entry copy's of any name a path may be rooted at. -/
def ReadUnder {Ty : Type} (b : Body Ty) (x : String) : Prop :=
  (∃ t, b.decl? x = some (t, .ref)) ∨ ∃ y, x = entryName y

theorem MayHoldRef.read {Ty : Type} {b : Body Ty} {x : String} (h : MayHoldRef b x) : ReadUnder b x :=
  h.imp id fun ⟨p, _, eq⟩ => ⟨p.1, eq⟩

/-- Every reference the activation holds is under such a name. -/
def Names {Ty : Type} (u : Store) (act : ActId) (b : Body Ty) : Prop :=
  ∀ x r, RootPoints u act x r → MayHoldRef b x

/-- A reference selects some root: its place's, or its range's base. -/
theorem selects_some {v : Held} {ts : List Place} (h : v.targets = some ts) : ∃ r, ExitHistory.Selects ts v.base r := by
  cases v with
  | owned o => simp [Held.targets] at h
  | ref q =>
    simp only [Held.targets, Option.some.injEq] at h
    subst h
    exact ⟨q.root, .inl ⟨q, List.mem_singleton_self q, rfl⟩⟩
  | range b es => exact ⟨b.root, .inr ⟨b, rfl, rfl⟩⟩

variable {C P Ty : Type} [DecidableEq Ty]

/-- `Names` at a frame's point. -/
def NamesAt (R : SeqRun C P Ty) (u : Store) (g : Frame P) : Prop :=
  ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → Names u g.act b

/-! ## What a call passes -/

/-- An argument that is a reference is passed to a reference parameter. -/
theorem typed_ref {tc : TypeCells Ty} {b cb : Body Ty} {args : List (Arg Ty)} {off i : Nat} {p : RPlace Ty}
    (ht : argsTyped tc b cb args off = true) (hi : args[i]? = some (.ref p)) {x : String} {t : Ty}
    {mode : BindMode} (hp : cb.params[i + off]? = some (x, t, mode)) : mode = .ref := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  cases mode with
  | ref => rfl
  | own => simp [hi, hp] at h

variable [Code C P] {R : SeqRun C P Ty} {m N : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {u : Store} {es : List RowEvent}

/-- A reference a realized call binds to a parameter is what the argument for
that parameter selects in the store the call leaves [FN-1]. The first argument
of an update's callee is its target, a value. -/
theorem call_passes {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.call entry args dests resume)) {callee : Nat} {cb : Body Ty}
    (hcb : R.prog[callee]? = some cb) (hentry : R.nodeOf entry = some (callee, 0)) {k : Nat} {x : String} {h : Held}
    (hk : args[k]? = some (x, h)) (lt : k < cb.params.length) (ref : h.targets.isSome = true) :
    ∃ (fn j : Nat) (b : Body Ty) (node : Node Ty) (e : Ev Ty) (eargs : List (Arg Ty)) (ws : List (RPlace Ty))
      (off i : Nat) (p : RPlace Ty) (sel : Sel),
      (R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧ node.evs.getLast? = some e) ∧
      ((off = 0 ∧ ∃ ds, e = .call callee eargs ws ds false) ∨ (off = 1 ∧ ∃ q, e = .update q callee eargs ws)) ∧
      k = i + off ∧ argsTyped R.tc b cb eargs off = true ∧ eargs[i]? = some (.ref p) ∧
      resolveFormation (ctxAt R.tc (R.pr fn) b j) (R.val m f) u f.act [] p = some sel ∧ h.selects sel = true := by
  have hargs : (args.take cb.params.length)[k]? = some (x, h) := by
    simp [lt, hk]
  obtain ⟨fn, j, point, hz⟩ := source_of_control reach.1 run res rfl
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, st0, node, hat, hacts, hleaves⟩ := stepRealizes_ok hz
  obtain ⟨b, hb, _, hn, rfl⟩ := nodeAt?_some hat
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  have hcam := (stepLeaves_parts hleaves).callArgsMatch
  cases hl : node.evs.getLast? with
  | none => simp [callArgsMatch, hl] at hcam
  | some e =>
    have typed := (callsTyped_at reach.1.2.2.2.1 hb (List.mem_of_getElem? hn) (Ev.mem_of_getLast? hl)).1
    cases e
    case call g eargs ws d tail =>
      cases tail
      · obtain ⟨he, _⟩ := call_control hl
          (show (Ev.call g eargs ws d false).callee = some (g, ws) by simp [Ev.callee]) hacts.2
        have same : callee = g := (Prod.mk.inj (Option.some.inj (hentry.symm.trans he))).1
        subst same
        simp only [evTyped, hcb, Bool.and_eq_true] at typed
        simp only [callArgsMatch, hl, hcb, paramTys, Option.map_some, Option.getD_some, List.length_map,
          Bool.and_eq_true] at hcam
        obtain ⟨p, sel, arg, formed, is, _⟩ := argsMatch_ref (i := k) hcam.1 (by rw [List.getElem?_map, hargs]; rfl) ref
        exact ⟨fn, j, b, node, _, eargs, ws, 0, k, p, sel, ⟨point, hb, hn, hl⟩, .inl ⟨rfl, d, rfl⟩, rfl, typed.1.1, arg,
          formed, is⟩
      · simp [callArgsMatch, hl] at hcam
    case update p g eargs ws =>
      obtain ⟨he, _⟩ := call_control hl
        (show (Ev.update p g eargs ws).callee = some (g, ws) by simp [Ev.callee]) hacts.2
      have same : callee = g := (Prod.mk.inj (Option.some.inj (hentry.symm.trans he))).1
      subst same
      have typedArgs : argsTyped R.tc b cb eargs 1 = true := by
        cases hpt : b.placeTy R.tc p with
        | none => simp [evTyped, hcb, hpt] at typed
        | some tp =>
          simp only [evTyped, hcb, hpt, Bool.and_eq_true] at typed
          exact typed.2
      simp only [callArgsMatch, hl, hcb, paramTys, Option.map_some, Option.getD_some, List.length_map,
        Bool.and_eq_true] at hcam
      have hd := hcam.1.1
      split at hd
      · rename_i ty tys name v rest _ eq
        have pass := (Bool.and_eq_true_iff.mp hd).2
        rw [eq] at hargs
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hargs
          rw [← hargs.2] at ref
          simp [Held.targets] at ref
        | succ k =>
          simp only [List.getElem?_cons_succ] at hargs
          obtain ⟨q, sel, arg, formed, is, _⟩ := argsMatch_ref (i := k) pass (by rw [List.getElem?_map, hargs]; rfl) ref
          exact ⟨fn, j, b, node, _, eargs, ws, 1, k, q, sel, ⟨point, hb, hn, hl⟩, .inr ⟨rfl, p, rfl⟩, rfl, typedArgs, arg,
            formed, is⟩
      · contradiction
    all_goals simp [callArgsMatch, hl] at hcam

omit [DecidableEq Ty] in
/-- What a call binds at a position is the parameter there, or the entry copy
of a reference parameter. -/
theorem bound_at {b : Body Ty} {args : List (String × Held)} (names : args.map Prod.fst = b.boundNames) {k : Nat}
    {x : String} {h : Held} (hk : args[k]? = some (x, h)) :
    (k < b.params.length ∧ ∃ t mode, b.params[k]? = some (x, t, mode)) ∨ ∃ p ∈ b.params, x = entryName p.1 := by
  have hname : b.boundNames[k]? = some x := by
    rw [← names, List.getElem?_map, hk]
    rfl
  unfold Body.boundNames at hname
  by_cases lt : k < b.params.length
  · rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map] at hname
    obtain ⟨⟨y, t, mode⟩, hp, same⟩ := Option.map_eq_some_iff.mp hname
    change y = x at same
    subst same
    exact .inl ⟨lt, t, mode, hp⟩
  · rw [List.getElem?_append_right (by simpa using lt)] at hname
    obtain ⟨q, inside, hq⟩ := List.mem_map.mp (List.mem_of_getElem? hname)
    exact .inr ⟨q, (List.mem_filter.mp inside).1, hq.symm⟩

/-- Of the values a realized call binds, only those of reference parameters
and their entry copies are references. -/
theorem call_refs {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.call entry args dests resume)) :
    ∃ callee cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧ (args.map Prod.fst).Nodup ∧
      cb.boundNames.Nodup ∧
      ∀ x h, (x, h) ∈ args → h.targets.isSome = true →
        (∃ t, (x, t, BindMode.ref) ∈ cb.params) ∨ ∃ p ∈ cb.params, x = entryName p.1 := by
  obtain ⟨callee, cb, hcb, hentry, names, nodup, _⟩ := call_entries reach.1 run res
  refine ⟨callee, cb, hcb, hentry, nodup, names ▸ nodup, fun x h hmem ref => ?_⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  rcases bound_at names hk with ⟨lt, t, mode, hp⟩ | entry
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, place, typed, arg, _⟩ := call_passes reach run res hcb hentry hk lt ref
    have is : mode = .ref := typed_ref typed arg (place ▸ hp)
    subst is
    exact .inl ⟨t, List.mem_of_getElem? hp⟩
  · exact .inr entry

/-- So do those a self-tail transfer binds [FN-10]. -/
theorem tail_refs {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.tail entry args rel)) :
    ∃ callee cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧ (args.map Prod.fst).Nodup ∧
      cb.boundNames.Nodup ∧
      ∀ x h, (x, h) ∈ args → h.targets.isSome = true →
        (∃ t, (x, t, BindMode.ref) ∈ cb.params) ∨ ∃ p ∈ cb.params, x = entryName p.1 := by
  obtain ⟨fn, j, point, hz⟩ := source_of_control reach.1 run res rfl
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, st0, node, hat, _, _⟩ := stepRealizes_ok hz
  obtain ⟨b, hb, _, hn, rfl⟩ := nodeAt?_some hat
  obtain ⟨hentry, names, nodup, _, a, st1, eargs, _, first, matched⟩ :=
    tail_binds reach.1 run point hb hn res
  refine ⟨fn, b, hb, hentry, nodup, names ▸ nodup, fun x h hmem ref => ?_⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have hname : b.boundNames[k]? = some x := by
    rw [← names, List.getElem?_map, hk]
    rfl
  unfold Body.boundNames at hname
  by_cases lt : k < b.params.length
  · left
    rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map] at hname
    have hp := List.getElem?_eq_getElem lt
    generalize b.params[k] = q at hp
    obtain ⟨y, t, mode⟩ := q
    rw [hp] at hname
    simp only [Option.map_some, Option.some.injEq] at hname
    subst hname
    have hargs : (args.take b.params.length)[k]? = some (y, h) := by
      simp [lt, hk]
    obtain ⟨pre, g, ws, dest, post, events, _⟩ := RowPrefixReferencesProof.first_tail first
    have check := (callsTyped_at reach.1.2.2.2.1 hb (List.mem_of_getElem? hn)
      (show Ev.call g eargs ws dest true ∈ node.evs by rw [events]; simp)).1
    have typed : argsTyped R.tc b b eargs 0 = true := by
      simp only [evTyped] at check
      split at check
      · rename_i cb look
        have call := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1
        obtain rfl : g = fn := by simpa using call.2
        obtain rfl := Option.some.inj (hb.symm.trans look)
        exact call.1
      · contradiction
    obtain ⟨p, _, arg, _⟩ := argsMatch_ref (i := k) matched (by rw [List.getElem?_map, hargs]; rfl) ref
    have is := typed_ref typed arg hp
    subst is
    exact ⟨t, List.mem_of_getElem? hp⟩
  · right
    rw [List.getElem?_append_right (by simpa using lt)] at hname
    obtain ⟨q, inside, hq⟩ := List.mem_map.mp (List.mem_of_getElem? hname)
    exact ⟨q, (List.mem_filter.mp inside).1, hq.symm⟩

/-! ## One row -/

/-- A reference a row records is bound to a reference variable. -/
theorem recorded_declared (d : RowWhole C P Ty) (w : RowAccess d.toRowRun) {r : Root} {ts : List Place}
    {base : RefSupport} (record : RowEvent.refBind r ts base ∈ w.added) :
    ∃ y t, r = .binding d.f.act y ∧ d.b.decl? y = some (t, .ref) := by
  rcases d.source_records.2 w _ _ _ record with atomic |
      ⟨pre, e, post, i, y, split, binder, eq, _⟩
  · obtain ⟨y, e, last, begun, eq⟩ := atomicBindMatches_root atomic
    have binder : y ∈ d.b.atomicBinders :=
      Body.mem_atomicBinders.mpr ⟨d.node, List.mem_of_getElem? d.atNode, e, Ev.mem_of_getLast? last, begun⟩
    obtain ⟨t, decl⟩ := RowEditEvents.atomic_ref d.toRowRun binder
    exact ⟨y, t, eq, decl⟩
  · obtain ⟨t, decl⟩ :=
      RowBinding.binding_declared (d := d.toRowRun) (e := e) (by simp [split]) (List.mem_of_getElem? binder)
    exact ⟨y, t, eq, decl⟩

/-- An ordinary row keeps the names of its activation's references. -/
theorem ordinary_names (d : RowWhole C P Ty) (input : Names d.m.store d.f.act d.b) :
    Names d.store d.f.act d.b := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result (fun s _ => Names s d.f.act d.b) input ?_
  intro row s acc z added next t path step rest ih name r point
  obtain ⟨held, ts, hv, ht, sel⟩ := point
  let w : RowAccess d.toRowRun := ⟨row, s, acc, z, added, next, t, path, step, rest⟩
  obtain ⟨_, events⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have claims k value (mem : RowEvent.access k value ∈ added) (claim : k.claim = true) :
      (value.bind Held.targets).isNone = true := by
    have acts := d.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    have member : RowEvent.access k value ∈ d.events := by
      rw [events]
      exact List.mem_append_left _ (List.mem_append_right acc mem)
    have check := List.all_eq_true.mp acts.1.1.1 _ member
    simp only [claim, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
    exact check.1
  rcases step.reference_origin claims hv ht with prior | record
  · exact ih name r ⟨held, ts, prior, ht, sel⟩
  obtain ⟨y, t, eq, decl⟩ := recorded_declared d w record
  rw [(Root.binding.inj eq).2]
  exact .inl ⟨t, decl⟩

/-- A row of a source node keeps the names of its activation's references, and
goes on in the same function. -/
theorem row_names {ctl : Control P} {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) (input : NamesAt R m.store f) :
    (∃ fn, ∃ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b ∧ Names u f.act b ∧
      Strands.ControlStays R.nodeOf fn node ctl) ∨ R.SuppliedRow m st f := by
  rcases running_cases reach.1 run with ⟨fn, j, point, hz⟩ | library
  rotate_left
  · exact .inr library
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  have control := acts
  simp only [stepActs, Bool.and_eq_true] at control
  have stays : Strands.ControlStays R.nodeOf fn node ctl :=
    Strands.controlMatches_stays (cx := ctxAt R.tc (R.pr fn) b j) hn control.2
  refine .inl ⟨fn, b, node, body, ?_, stays⟩
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  let d : RowWhole C P Ty := StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := es, ctl, runs := reach.bare, running := run, point, body
      atNode := hn, state := Realized.stateAt_of body hi
      out := SeqRun.outAt_of (R := R) body (pass.atNode lt).after, result := res }
  exact ordinary_names d (input fn j b point body)

omit [DecidableEq Ty] [Code C P] in
private theorem lands_of {t : History} {h : List ObjId} {callers : List (Frame P)} {ctl : Control P} {fn : Nat}
    {b : Body Ty} {node : Node Ty} (body : R.prog[fn]? = some b) (names : Names u f.act b)
    (stays : Strands.ControlStays R.nodeOf fn node ctl) :
    FrameSteps.Lands (fun u _ _ g _ => NamesAt R u g) (fun _ _ _ _ _ => True) u t h f callers ctl := by
  have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) → NamesAt R u { f with point := n } := by
    rintro n ⟨k, hk⟩ fn' j' b' pt hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans pt))
    obtain rfl : b = b' := Option.some.inj (body.symm.trans hb)
    exact names
  cases ctl
  case goto n => exact go n stays
  case scopeExit n => exact go n stays
  case call n => exact go n stays.2
  case ret => exact True.intro
  case tail => exact True.intro
  case create kind walk value dest n => exact go n stays
  case start n _ => exact go n stays
  case join n =>
    obtain ⟨k, hk, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, trivial⟩
  case joinOne n =>
    obtain ⟨k, hk, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, trivial⟩
  case share n => exact go n stays
  case close n => exact go n stays
  case atomicBegin n =>
    obtain ⟨⟨k, hk, _⟩, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, trivial⟩
  case atomicEnd n => exact go n stays
  case input n => exact go n stays
  case host n => exact go n stays
  case endExecution => exact True.intro
  all_goals exact stays.elim

/-! ## The frames a step begins -/

/-- The activation an entry of a function binds holds references only under the
names of its reference parameters and their entry copies. -/
private theorem entered_names {ctl : Control P} {entry : P} {args : List (String × Held)} {dests : List Place}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl)
    (refs : ∃ callee cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧
      (args.map Prod.fst).Nodup ∧ cb.boundNames.Nodup ∧
      ∀ x h, (x, h) ∈ args → h.targets.isSome = true →
        (∃ t, (x, t, BindMode.ref) ∈ cb.params) ∨ ∃ p ∈ cb.params, x = entryName p.1) :
    NamesAt R (bindArgs u (f.origin, (m.counts f.origin).acts) args)
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } := by
  intro fn j b pt hb
  obtain ⟨callee, cb, hcb, hentry, nodup, bound, refs⟩ := refs
  change R.nodeOf entry = some (fn, j) at pt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans pt))
  have same : cb = b := Option.some.inj (hcb.symm.trans hb)
  subst same
  have top := StateRuns.top_frame reach run
  have ne : ((f.origin, (m.counts f.origin).acts) : ActId) ≠ f.act := by
    intro eq
    have lt := top.2.1
    rw [← eq] at lt
    exact Nat.lt_irrefl _ lt
  intro x r point
  by_cases hx : x ∈ args.map Prod.fst
  · obtain ⟨⟨y, w⟩, hw, hy⟩ := List.mem_map.mp hx
    change y = x at hy
    subst hy
    obtain ⟨held, ts, get, ht, _⟩ := point
    change (bindArgs u (f.origin, (m.counts f.origin).acts) args).root?
      (.binding (f.origin, (m.counts f.origin).acts) y) = some held at get
    rw [Kernel.bindArgs_root nodup hw] at get
    cases get
    rcases refs y w hw (by rw [ht]; rfl) with ⟨t, par⟩ | entry
    · unfold Body.boundNames at bound
      have look := (NodeEntry.lookup_param _ cb.locals (List.nodup_append.mp bound).1 par).1
      exact .inl ⟨t, by rw [Body.decl?, look]; rfl⟩
    · exact .inr entry
  · exact (StateRuns.unbound reach run res ne (StateRuns.fresh_call reach f.origin) hx point).elim

theorem call_names {entry n : P} {args : List (String × Held)} {dests : List Place}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.call entry args dests n)) :
    NamesAt R (bindArgs u (f.origin, (m.counts f.origin).acts) args)
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } :=
  entered_names reach run res (call_refs reach run res)

theorem tail_names {entry : P} {args : List (String × Held)} {dests : List Place}
    {rel : List (Place × (Owned → List ObjId))}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.tail entry args rel)) :
    NamesAt R (bindArgs u (f.origin, (m.counts f.origin).acts) args)
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } :=
  entered_names reach run res (tail_refs reach run res)

theorem start_names {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.start entry args dest n walk)) :
    NamesAt R (bindArgs u (f.origin ++ [(m.counts f.origin).started], 0) args)
      { point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
        origin := f.origin ++ [(m.counts f.origin).started] } := by
  intro fn j b pt hb
  have top := StateRuns.top_frame reach run
  obtain ⟨land, passed⟩ := row_landing reach run res top.1
  obtain ⟨callee, hentry, names⟩ := land.2
  change R.nodeOf entry = some (fn, j) at pt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans pt))
  rw [hb] at names
  simp only [Option.map_some, Option.getD_some] at names
  have nodup : (args.map Prod.fst).Nodup := by
    rw [names]
    exact StateRuns.names_nodup reach hb
  have ne : ((f.origin ++ [(m.counts f.origin).started], 0) : ActId) ≠ f.act := by
    intro eq
    have reserved := top.2.2
    rw [← eq] at reserved
    exact Nat.lt_irrefl _ (reserved _ _ (List.prefix_refl _))
  intro x r point
  by_cases hx : x ∈ args.map Prod.fst
  · obtain ⟨⟨y, w⟩, hw, hy⟩ := List.mem_map.mp hx
    change y = x at hy
    subst hy
    obtain ⟨held, ts, get, ht, _⟩ := point
    change (bindArgs u (f.origin ++ [(m.counts f.origin).started], 0) args).root?
      (.binding (f.origin ++ [(m.counts f.origin).started], 0) y) = some held at get
    rw [Kernel.bindArgs_root nodup hw] at get
    cases get
    rw [show w.targets = none from passed _ hw] at ht
    cases ht
  · exact (StateRuns.unbound reach run res ne (StateRuns.fresh_child reach f.origin) hx point).elim

/-! ## The run -/

/-- The names of references as a fact of the induction over a run. -/
def nameTracking {K : Machine P → Prop} (R : SeqRun C P Ty) : FrameSteps.Tracking R K where
  At u _ _ g _ := NamesAt R u g
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep hk k := fun fn j b pt hb x r p => k fn j b pt hb x r ((hk _ List.mem_cons_self).1 x r p)
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  move _ _ at_ here k := fun fn' j' b' pt hb => k fn' j' b' (at_.trans (here.symm.trans pt)) hb
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := by
    rintro fn j b pt hb x r ⟨held, ts, get, ht, _⟩
    have he : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
    change R.nodeOf (Code.entry R.code) = some (fn, j) at pt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans pt))
    obtain ⟨_, arg, _⟩ := StartState.reference get ht
    obtain ⟨y, t, par, rfl | rfl⟩ := StartState.reference_names reach.1 hb arg (by rw [ht]; rfl)
    · have nodup := StateRuns.names_nodup reach hb
      unfold Body.boundNames at nodup
      have look := (NodeEntry.lookup_param _ b.locals (List.nodup_append.mp nodup).1 par).1
      exact .inl ⟨t, by rw [Body.decl?, look]; rfl⟩
    · exact .inr ⟨_, par, rfl⟩
  landing reach run _ res _ input := by
    rcases row_names reach run res input with ⟨_, _, _, body, names, stays⟩ | library
    · exact lands_of body names stays
    · refine FrameSteps.Lands.library (library.control res) fun n mem => ?_
      intro fn j b pt _
      exact nomatch (library.stays _ _ _ res n mem).1.symm.trans pt
  call reach run _ res _ _ hN _ _ := by
    rw [hN]
    exact call_names reach run res
  start reach run _ res _ _ hN _ := by
    rw [hN]
    exact start_names reach run res
  tail reach run _ res _ _ hN _ _ := by
    rw [hN]
    exact tail_names reach run res
  Gone u _ a g := NamesAt R u { g with act := a }
  keepGone hk k := fun fn j b pt hb x r p => k fn j b pt hb x r (hk.1 x r p)
  replaced reach run _ res input := by
    rcases row_names reach run res input with ⟨fn, b, node, body, names, stays⟩ | library
    rotate_left
    · exact (Bool.false_ne_true (library.control res)).elim
    intro fn' j' b' pt hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((show R.nodeOf _ = some (fn, 0) from stays).symm.trans pt))
    obtain rfl : b = b' := Option.some.inj (body.symm.trans hb)
    exact names

omit [DecidableEq Ty] [Code C P] in
/-- A binding whose activation holds references under such names alone holds
none where it is no reference variable and no entry copy. -/
private theorem no_ref {R : SeqRun C P Ty} {g : Frame P} {u : Store} {fn j : Nat} {b : Body Ty} {x : String}
    (names : NamesAt R u g)
    (pt : R.nodeOf g.point = some (fn, j)) (hb : R.prog[fn]? = some b) (own : ∀ t, b.decl? x ≠ some (t, .ref))
    (entry : ∀ y, x ≠ entryName y) : ConsumeKeeps.NoRef (.binding g.act x) u := by
  intro v hv
  cases ht : v.targets with
  | none => rfl
  | some ts =>
    exfalso
    obtain ⟨r, sel⟩ := selects_some ht
    rcases names fn j b pt hb x r ⟨v, ts, hv, ht, .inl sel⟩ with ⟨t, decl⟩ | ⟨y, _, eq⟩
    · exact own t decl
    · exact entry y.1 eq

end ReferenceNames

open ReferenceNames

/-- Block E (#1630): the binding a scope exit queued for a whole release holds
no reference when the release runs. It is no reference variable or entry copy,
and no other binding of the frame holds one. -/
theorem wholeBindingReleaseHoldsNoRef : WholeBindingReleaseHoldsNoRef := by
  intro C P Ty _ _ R m s st f callers p walk tail reach live found hp hfr binding path v hv
  have due := ExitHistory.due_at reach found 0 _ tail hp
  rcases due with ⟨k, o, hpo⟩ | ⟨g, cs, hg, due⟩ | ⟨_, hnil, _⟩ | due
  · subst hpo
    exact StackOrder.object_owned reach (show m.store.get? ⟨k.root o, []⟩ = some v from hv)
  · rw [hfr] at hg
    have same := (List.cons.inj hg).1
    subst same
    obtain ⟨x, root, entry, _, ⟨fn, j, b, pt, hb, own⟩, _⟩ := due
    have ready := FrameSteps.ready (nameTracking R) reach live (List.mem_of_find?_eq_some found)
    have stack := ready.running (ready.pending (by rw [hp]; simp))
    rw [hfr] at stack
    simp only [FrameSteps.Stack] at stack
    rw [root] at hv
    exact no_ref (show NamesAt R m.store f from stack.1.2.2) pt hb own entry v hv
  · rw [hfr] at hnil
    cases hnil
  · obtain ⟨a, _, replaced, _, root, _⟩ := due
    obtain ⟨_, own, _⟩ := binding
    have same : f.act = a := (Root.binding.inj (own.symm.trans root)).1
    exact (replaced.ne f (by rw [hfr]; exact List.mem_cons_self) same).elim

/-- Nor does one a self-tail transfer queued: it is a value binding of the
function, which the activation the transfer replaced ran [FN-10]. -/
theorem replacedReleaseHoldsNoRef : ReplacedReleaseHoldsNoRef := by
  intro C P Ty _ _ R m s st p walk tail reach live found hp due
  obtain ⟨a, x, ⟨g, rest, frames, _⟩, _, root, entry, _, body, last⟩ := due
  obtain ⟨fn, j, b, pt, hb, own⟩ := body g rest frames
  have owed : Pending.drop a ∈ st.pending := by
    rw [hp]
    exact List.mem_cons_of_mem _ (List.mem_of_getLast? last)
  have gone := (FrameSteps.owing (nameTracking R) reach live (List.mem_of_find?_eq_some found) a g rest owed frames).2
  rw [root]
  exact no_ref (g := { g with act := a }) gone pt hb own entry

end Kernel
