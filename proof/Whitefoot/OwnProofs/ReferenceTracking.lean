import Whitefoot.OwnProofs.ReferenceKinds
import Whitefoot.OwnProofs.ReferenceNames
import Whitefoot.OwnProofs.WritableStates
import Whitefoot.OwnProofs.WholeRuns

/-!
# Which reference variables hold a run, through a run of the program (#1925)

The table that `referencesFormed` checks says of each reference variable
whether it holds a run of elements and whether the run's elements are a map's
selected entries. A row keeps it (`row_ends`), a self transfer moves it from
the argument temporaries to the parameters (`transfer_ends`), a call passes it
to the callee's parameters (`call_recorded`), the program's entry starts with
it, and a started function is passed no reference. So it holds of every frame
of a run, by the induction of `FrameSteps.lean` (`referenceTracking`), and
`ReferencesKinded` follows (`referencesKinded`): a row that has not ended is
read at the boundary before an event through the row that stands for the cut
there (`CutRow.lean`).
-/

namespace Kernel
namespace ReferenceKinds

open ExitHistory
open EventCut (EventJudged)

section Slots
variable {Ty : Type}

/-- `Q` of each name under which an activation of `b` holds what one of its
reference variables may, with that variable: the variable's own name, and the
temporary of an argument passed to it. -/
def Slots (b : Body Ty) (Q : String → String → Prop) : Prop :=
  (∀ x t, b.decl? x = some (t, .ref) → Q x x) ∧
    ∀ (i : Nat) x t, b.params[i]? = some (x, t, .ref) → Q (tempName "arg" i) x

theorem Slots.map {b : Body Ty} {Q Q' : String → String → Prop} (h : Slots b Q) (f : ∀ x y, Q x y → Q' x y) :
    Slots b Q' :=
  ⟨fun x t decl => f _ _ (h.1 x t decl), fun i x t param => f _ _ (h.2 i x t param)⟩

/-- Each reference an activation holds selects a run exactly where the table
says so of its variable. -/
def HeldSo (b : Body Ty) (runs : String → Option Bool) (u : Store) (act : ActId) : Prop :=
  Slots b fun x y => ∀ (h : Held) (sel : Sel), u.root? (.binding act x) = some h → h.sel? = some sel →
    sel.run? = runs y

/-- The same of the last record of each binding that holds a reference. -/
def RecordedSo (b : Body Ty) (runs : String → Option Bool) (u : Store) (t : History) (act : ActId) : Prop :=
  Slots b fun x y => (∃ r, RootPoints u act x r) → ∀ k ts support, lastBind t (.binding act x) = some (k, ts, support) →
    ∀ sel, recordSel ts support.base = some sel → sel.run? = runs y

variable {b : Body Ty} {runs : String → Option Bool} {u v : Store} {t t' : History} {act : ActId}

theorem RecordedSo.keep (k : FrameSteps.Holds u t v t' act) (h : RecordedSo b runs u t act) :
    RecordedSo b runs v t' act :=
  Slots.map h fun x _ q ⟨r, p⟩ i ts support last => q ⟨r, k.1 x r p⟩ i ts support ((k.2 x).symm.trans last)

theorem RecordedSo.held (log : Logged u t) (h : RecordedSo b runs u t act) : HeldSo b runs u act := by
  refine Slots.map h fun x y q held sel get hs => ?_
  have ht := (RowFormedStep.held_parts hs).1
  obtain ⟨k, _, last, _⟩ := log _ held _ get ht
  exact q (WritableStates.held_points get ht) k _ held.support last sel ((WritableStates.record_sel ht).trans hs)

theorem HeldSo.recorded (log : Logged u t) (h : HeldSo b runs u act) : RecordedSo b runs u t act := by
  refine Slots.map h fun x y q => ?_
  rintro ⟨r, held, ts', get, ht, _⟩ k ts support last sel hs
  obtain ⟨_, _, logged, _⟩ := log _ held ts' get ht
  have same := last.symm.trans logged
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨_, rfl, rfl⟩ := same
  exact q held sel get ((WritableStates.record_sel ht).symm.trans hs)

/-! ## The check -/

variable {prog : OwnProgram Ty} {table : Nat → String → Option Bool} {start : List (String × Held)}

theorem events_formed (formed : referencesFormed prog table start = true) {fn j : Nat} {node : Node Ty}
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node) :
    ∀ e ∈ node.evs, e.referencesFormed prog table fn = true := by
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp formed).1 fn
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp body).1)
  simp only [body, Option.all_some] at all
  exact List.all_eq_true.mp (List.all_eq_true.mp all node (List.mem_of_getElem? atNode))

theorem start_formed (formed : referencesFormed prog table start = true) (body : prog[0]? = some b) {x : String}
    {ty : Ty} {h : Held} {sel : Sel} (decl : b.decl? x = some (ty, .ref)) (mem : (x, h) ∈ start)
    (hs : h.sel? = some sel) : sel.run? = table 0 x := by
  have all := (Bool.and_eq_true_iff.mp formed).2
  simp only [body, Option.all_some] at all
  have one := List.all_eq_true.mp all _ mem
  simpa [Body.isRef, decl, hs] using one

/-- An argument selects a run exactly where the table says so of the parameter
it is passed to. -/
theorem args_kinded {fn g off i : Nat} {args : List (Arg Ty)} {p : RPlace Ty} {cb : Body Ty}
    {x : String × Ty × BindMode} (ok : argsKinded prog table fn g args off = true) (arg : args[i]? = some (.ref p))
    (callee : prog[g]? = some cb) (param : cb.params[i + off]? = some x) : placeRun (table fn) p = table g x.1 := by
  have one := List.all_eq_true.mp ok i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp arg).1)
  simpa [arg, callee, param] using one

/-! ## What a place selects -/

/-- What an argument's place selects is a run exactly where the table says so
of the place, where the reference variables hold one exactly where it says
so. -/
theorem resolved_kind {c : Ctx Ty} {val : Valuation} {p : RPlace Ty} {sel : Sel}
    (formed : resolveFormation c val u act [] p = some sel) (direct : .deref ∉ (writtenSteps c p).2)
    (held : ∀ r ty, c.body.decl? r = some (ty, .ref) → ∀ (h : Held) (x : Sel), u.root? (.binding act r) = some h →
      h.sel? = some x → x.run? = runs r)
    (root : (∃ w, p.root = .binding w) ∨ ∃ w, p.root = .constant w) : sel.run? = placeRun runs p := by
  unfold resolveFormation at formed
  rw [RowTail.resolve_split] at formed
  cases from_ : RowTail.startSel c u act [] p with
  | none =>
    rw [from_, RowTail.foldl_none] at formed
    cases formed
  | some x =>
    rw [from_] at formed
    refine place_run (f := formationStep c.tc val u) (fun _ _ _ h => RowTail.formation_sel h) formed direct ?_ ?_
    · intro r through
      simp only [RowTail.startSel, through, List.lookup] at from_
      obtain ⟨h, get, hs⟩ := Option.bind_eq_some_iff.mp from_
      obtain ⟨ty, decl⟩ := RowTail.isRef_decl (RowTail.holder_some through).1
      exact held r ty decl h x get hs
    · intro through
      simp only [RowTail.startSel, through] at from_
      rcases root with ⟨w, eq⟩ | ⟨w, eq⟩
      · rw [eq] at from_
        obtain rfl := Option.some.inj from_
        rfl
      · rw [eq] at from_
        obtain rfl := Option.some.inj from_
        rfl

end Slots

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## One row -/

/-- The range bound at the machines of the ownership induction. -/
def Counted (R : SeqRun C P Ty) : Prop :=
  ∀ m, R.At m → ∀ p h, m.store.get? p = some h → h.counted

/-- What the reference variables hold as a row starts, with the length of a
run a word (#814). -/
theorem kinds_of (d : RowContext C P Ty) (counted : Counted d.R) {runs : Nat → String → Option Bool}
    (held : HeldSo d.b (runs d.fn) d.m.store d.f.act) : Kinds d runs d.m.store := by
  intro x t decl h sel get hs
  refine ⟨held.1 x t decl h sel get hs, ?_⟩
  have few := counted d.m d.reached.2.2.1 ⟨.binding d.f.act x, []⟩ h get
  cases h with
  | owned v => simp [Held.sel?] at hs
  | ref q ks =>
    obtain rfl := Option.some.inj hs
    trivial
  | range b es ks =>
    obtain rfl := Option.some.inj hs
    exact few

/-- A completed row leaves each reference variable, and each argument
temporary of a self-tail call, holding what the table says. -/
theorem row_ends (d : RowDone C P Ty) (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    {runs : Nat → String → Option Bool} (checked : Checked d.toRowContext runs)
    (start : Kinds d.toRowContext runs d.m.store) : HeldSo d.b (runs d.fn) d.store d.f.act := by
  have ordinary : d.whole.transfers = false := by
    rw [d.full]
    exact d.ordinary
  have last := RowShape.endShaped d
  refine ⟨fun x t decl h sel get hs => (final d.toRowContext last ordinary named checked start x t decl h sel get hs).1,
    fun i y t param h sel get hs => ?_⟩
  cases tail : d.node.evs.any Ev.isTailCall with
  | false =>
    have empty := StateLanding.no_prepared d.toRowWhole tail
    have ok := List.all_eq_true.mp empty _ (ov_root?_mem get)
    cases h with
    | owned v => simp [Held.sel?] at hs
    | ref q ks => simp [Held.targets, Creation.argument_name] at ok
    | range q es ks => simp [Held.targets, Creation.argument_name] at ok
  | true =>
    obtain ⟨e, mem, is⟩ := List.any_eq_true.mp tail
    obtain ⟨g, args, writes, dest, rfl⟩ : ∃ g args writes dest, e = .call g args writes dest true := by
      cases e with
      | call g args writes dest last =>
        cases last with
        | true => exact ⟨g, args, writes, dest, rfl⟩
        | false => cases is
      | _ => cases is
    have self := (RowTail.call_typed d.toRowContext mem).1
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨_ :: post, split.symm⟩
    obtain ⟨_, selected⟩ := rowTailSelections C P Ty d pre g args writes dest post s prior split cut
    obtain ⟨p, v, z, arg, stored, hz, formed, direct, _⟩ := selected i y t param
    obtain rfl := Option.some.inj (get.symm.trans stored)
    obtain rfl := Option.some.inj (hs.symm.trans hz)
    have pos := d.toRowRun.position_of_boundary _ _ _ cut
    have le : (d.captures pre).accesses ≤ (RowEvent.accesses d.events).length := by
      obtain ⟨_, _, _, _, rest⟩ := cut
      obtain ⟨more, events⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
      rw [pos.2.1, events, RowEvent.accesses_append, List.length_append]
      exact Nat.le_add_right _ _
    have before := snapshots d.toRowContext last ordinary named checked start _ s le pos.2.2.2.1
    have J := EventJudged.of_node d.reached.1.1 d.reached.1.2.1 d.reached.1.2.2.1 d.reached.1.2.2.2.1
      d.reached.1.2.2.2.2.2.2.2.2.1 named d.body d.atWhole (Realized.ins_of_stateAt d.body d.state) ordinary
      (d.whole_split split)
    have ok : argsKinded d.R.prog runs d.fn g args 0 = true := checked _ (d.mem_whole mem)
    rw [resolved_kind formed direct (fun r ty decl h x get hs => (before r ty decl h x get hs).1)
      (J.named p (RowTail.ref_place (List.mem_of_getElem? arg))).root]
    rw [self] at ok
    exact args_kinded ok arg d.body param

section Step
variable {R : SeqRun C P Ty} {m N : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {u : Store} {es : List RowEvent} {ctl : Control P} {runs : Nat → String → Option Bool}
  {start : List (String × Held)}

/-- A self transfer gives each reference parameter what its argument temporary
held, and takes the temporaries. -/
theorem transfer_ends (s : StrandId) (reach : R.Reached m) {fn j : Nat} {b : Body Ty} {node : Node Ty} {a out : AState Ty}
    (at' : SharesKept.At R m st f u es ctl fn j b node a out) (transfers : node.transfers = true)
    (res : R.result m st f = .ok u es ctl) (before : HeldSo b (runs fn) m.store f.act) : HeldSo b (runs fn) u f.act := by
  have single := SelfTransfer.singleton reach.1.2.2.2.1 at'.body at'.atNode at'.formed transfers
  obtain ⟨n, rfl⟩ : ∃ n, ctl = .goto n := by
    have goes := at'.control
    unfold controlMatches at goes
    generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at goes
    obtain ⟨_, _⟩ := pair
    cases ctl <;> try simp [single] at goes
    case create kind walk value dest n => cases kind <;> simp at goes
    case scopeExit => simp [Ev.goesOn, Ev.endsStep] at goes
    case goto n => exact ⟨n, rfl⟩
  let d := SelfTransfer.TransferRow.ofStep R s j reach.1 (recording reach) at'.body transfers single res at'.acts at'.leaves
  refine ⟨fun x t decl h sel get hs => ?_, fun i y t param h sel get hs => ?_⟩
  · have ref : h.targets.isSome = true := by
      rw [(RowFormedStep.held_parts hs).1]
      rfl
    have user : machineName x = false :=
      RowTail.declared_name reach.1.2.2.2.2.2.2.2.2.1 (List.mem_of_getElem? at'.body) decl
    rcases d.refs (x := x) (h := h) get ref with old | ⟨t', param, _⟩ | ⟨z, eq⟩
    · exact before.1 x t decl h sel old hs
    · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp param
      obtain ⟨w, old, new, _⟩ := d.reference (i := i) at_
      obtain rfl := Option.some.inj (get.symm.trans new)
      exact before.2 i x t' at_ h sel old hs
    · rw [eq, Creation.entry_machine] at user
      cases user
  · have gone : u.root? (.binding f.act (tempName "arg" i)) = none :=
      d.cleared (i := i) (List.getElem?_eq_some_iff.mp param).1
    cases gone.symm.trans get

/-- After a row each reference its activation holds is as the table says. -/
theorem row_held (named : programPlacesNamed R.tc R.pr R.prog = true) (formed : referencesFormed R.prog runs start = true)
    (counted : Counted R) (reach : R.Reached m) (run : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u es ctl)
    (before : ∀ fn j b, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → HeldSo b (runs fn) m.store f.act)
    {fn j : Nat} {b : Body Ty} (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) :
    HeldSo b (runs fn) u f.act := by
  obtain ⟨fn', j', b', node, a, out, at'⟩ := SharesKept.at_of reach run res
  obtain ⟨same, _⟩ := Prod.mk.inj (Option.some.inj (at'.point.symm.trans point))
  subst same
  have same : b' = b := Option.some.inj (at'.body.symm.trans body)
  subst same
  have input := before fn' j' b' at'.point at'.body
  cases transfers : node.transfers with
  | true => exact transfer_ends s reach at' transfers res input
  | false =>
    let d : RowDone C P Ty :=
      SharesKept.contextOf reach (allAgree_of_agreeing returnAgrees R m reach) run stack res at' transfers
    refine row_ends d named (runs := runs) ?_ (kinds_of d.toRowContext counted input)
    intro e mem
    have mem : e ∈ d.whole.evs := mem
    rw [d.full] at mem
    exact events_formed formed at'.body at'.atNode e mem

/-! ## The frames a step begins -/

/-- What the last records of a frame's activation say, at its point. -/
def RecordedAt (R : SeqRun C P Ty) (runs : Nat → String → Option Bool) (u : Store) (t : History) (g : Frame P) : Prop :=
  ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → RecordedSo b (runs fn) u t g.act

/-- A call gives each reference parameter a run exactly where the table says
so: its argument was checked where the call is. -/
theorem call_recorded (named : programPlacesNamed R.tc R.pr R.prog = true) (formed : referencesFormed R.prog runs start = true)
    {entry n : P} {args : List (String × Held)} {dests : List Place} (reach : R.Reached m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es (.call entry args dests n))
    (after : ∀ fn j b, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → HeldSo b (runs fn) u f.act)
    (reachN : R.Reached N) (hN : N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args) :
    RecordedAt R runs N.store N.trace
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } := by
  intro fn' j' cb' pt hb
  obtain ⟨callee, cb, hcb, hentry, names, nodup, _⟩ := call_entries reach.1 run res
  change R.nodeOf entry = some (fn', j') at pt
  obtain ⟨same, _⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans pt))
  subst same
  have same : cb = cb' := Option.some.inj (hcb.symm.trans hb)
  subst same
  refine HeldSo.recorded (recordedAt reachN) ?_
  change HeldSo cb (runs callee) N.store (f.origin, (m.counts f.origin).acts)
  rw [hN]
  have top := StateRuns.top_frame reach run
  have ne : ((f.origin, (m.counts f.origin).acts) : ActId) ≠ f.act := by
    intro eq
    have lt := top.2.1
    rw [← eq] at lt
    exact Nat.lt_irrefl _ lt
  have bound : ∀ (x : String) (h : Held) (sel : Sel),
      (bindArgs u (f.origin, (m.counts f.origin).acts) args).root? (.binding (f.origin, (m.counts f.origin).acts) x) = some h →
      h.sel? = some sel → (x, h) ∈ args := by
    intro x h sel get hs
    by_cases hx : x ∈ args.map Prod.fst
    · obtain ⟨⟨y, w⟩, hw, eq⟩ := List.mem_map.mp hx
      change y = x at eq
      subst eq
      rw [Kernel.bindArgs_root nodup hw] at get
      cases get
      exact hw
    · obtain ⟨r, points⟩ := WritableStates.held_points get (RowFormedStep.held_parts hs).1
      exact (StateRuns.unbound reach run res ne (StateRuns.fresh_call reach f.origin) hx points).elim
  refine ⟨fun x t decl h sel get hs => ?_, fun i y t param h sel get hs => ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (bound x h sel get hs)
    rcases ReferenceNames.bound_at names hk with ⟨lt, t', mode, param⟩ | ⟨z, eq⟩
    · have ref : h.targets.isSome = true := by
        rw [(RowFormedStep.held_parts hs).1]
        rfl
      obtain ⟨fn, j, b, node, e, eargs, ws, off, i, p, z, ⟨point, body, atNode, ends⟩, is, place, typed, arg, selects, same⟩ :=
        ReferenceNames.call_passes reach run res hcb hentry hk lt ref
      obtain rfl := Option.some.inj (hs.symm.trans (RowTail.selects_sel same))
      obtain ⟨node', a, o, atNode', ordinary, state, out⟩ :=
        ExitOthers.row_node reach run res (fun _ h => by cases h) point body
      have again : node = node' := Option.some.inj (atNode.symm.trans atNode')
      subst again
      let d : RowWhole C P Ty := StepRow.whole
        { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o
          store := u, events := es, ctl := .call entry args dests n, runs := reach.bare, running := run
          point, body, atNode, ordinary, state, out, result := res }
      have split := StructuralRow.split_last ends
      have mem : e ∈ node.evs := Ev.mem_of_getLast? ends
      have callee_ : e.callee = some (callee, ws) := by
        rcases is with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      have passed : p ∈ e.refArgs := by
        rcases is with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
          exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? arg, rfl⟩
      have ok : argsKinded R.prog runs fn callee eargs off = true := by
        have ok := events_formed formed body atNode e mem
        rcases is with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> exact ok
      obtain ⟨direct, inside, _⟩ := WritableStates.argument_facts d split callee_ passed
      have J := EventJudged.of_node reach.1.1 reach.1.2.1 reach.1.2.2.1 reach.1.2.2.2.1
        reach.1.2.2.2.2.2.2.2.2.1 named body atNode (Realized.ins_of_stateAt body state) ordinary split
      rw [resolved_kind selects direct (after fn j b point body).1 (J.named p inside).root]
      exact args_kinded ok arg hcb (place ▸ param)
    · have user : machineName x = false :=
        RowTail.declared_name reach.1.2.2.2.2.2.2.2.2.1 (List.mem_of_getElem? hcb) decl
      rw [eq, Creation.entry_machine] at user
      cases user
  · have noarg := ReleaseOwners.no_argument reach.1.2.2.2.2.2.2.2.2.1 hentry (by rw [hcb]; exact names) i
    exact (noarg (List.mem_map_of_mem (bound _ h sel get hs))).elim

/-- What the table says, of every frame of a run. -/
def referenceTracking (R : SeqRun C P Ty) (runs : Nat → String → Option Bool)
    (named : programPlacesNamed R.tc R.pr R.prog = true)
    (formed : referencesFormed R.prog runs (Code.entryStart (P := P) R.code).args = true)
    (counted : Counted R) : FrameSteps.Tracking R R.facts where
  At u t _ g _ := RecordedAt R runs u t g
  Wait u t _ g _ := RecordedAt R runs u t g
  Closed _ := True
  keep hk _ k := fun fn j b pt hb => (k fn j b pt hb).keep (hk _ List.mem_cons_self)
  keepWait hk k := fun fn j b pt hb => (k fn j b pt hb).keep (hk _ List.mem_cons_self)
  children _ k := k
  childrenWait _ k := k
  move _ _ at_ here k := fun fn j b pt hb => k fn j b (at_.trans (here.symm.trans pt)) hb
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := by
    intro fn j b pt hb
    have he : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
    change R.nodeOf (Code.entry R.code) = some (fn, j) at pt
    obtain ⟨same, _⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans pt))
    subst same
    refine ⟨fun x t decl _ k ts support last sel hs => ?_, fun i y t param _ k ts support last sel hs => ?_⟩
    · obtain ⟨y, v, root, arg, ht, rfl⟩ := StartState.last_argument last
      have same := (Root.binding.inj root).2
      subst same
      exact start_formed formed hb decl arg ((WritableStates.record_sel ht).symm.trans hs)
    · exfalso
      obtain ⟨z, v, root, arg, ht, _⟩ := StartState.last_argument last
      obtain ⟨w, t', par, eq⟩ := StartState.reference_names reach.1 hb arg (by rw [ht]; rfl)
      rw [← (Root.binding.inj root).2] at eq
      rcases eq with eq | eq
      · have nodup := StateRuns.names_nodup reach hb
        unfold Body.boundNames at nodup
        have look := (SelfTransfer.lookup_param _ b.locals (List.nodup_append.mp nodup).1 par).1
        have plain := RowTail.declared_name reach.1.2.2.2.2.2.2.2.2.1 (List.mem_of_getElem? hb) (y := w)
          (m := (t', .ref)) (by rw [Body.decl?, look]; rfl)
        rw [← eq, Creation.argument_machine] at plain
        cases plain
      · exact entry_ne_argument w i eq.symm
  landing {m s st f callers u es ctl} reach run stack res idle input := by
    obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach run res
    have kept : ∀ fn j b, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
        RecordedSo b (runs fn) u (m.afterRow s u es).trace f.act := fun fn j b point body =>
      (row_held named formed counted reach run stack res
        (fun fn j b point body => (input fn j b point body).held (recordedAt reach)) point body).recorded
        (recordedAfter reach run res)
    have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) →
        RecordedAt R runs u (m.afterRow s u es).trace { f with point := n } := by
      rintro n ⟨k, hk⟩ fn' j' b' pt hb
      obtain ⟨same, _⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans pt))
      subst same
      exact kept fn j b' rf.point hb
    have to : ∀ {n}, Strands.EdgeTo R.nodeOf fn node n →
        RecordedAt R runs u (m.afterRow s u es).trace { f with point := n } :=
      fun ⟨k, hk, _⟩ => go _ ⟨k, hk⟩
    have edge := rf.edge
    cases ctl
    case goto n =>
      rcases edge.2 with ⟨_, _, _, hn⟩ | next
      · exact go n ⟨0, hn⟩
      · exact to next
    case scopeExit => exact to edge.2
    case call => exact to edge.2.2
    case ret => exact True.intro
    case create kind walk value dest n =>
      cases kind
      · exact to edge.2
      all_goals exact edge.elim
    case start => exact to edge.2.2
    case join => exact ⟨to edge.2, kept⟩
    case joinOne => exact ⟨to edge.2, kept⟩
    case share => exact to edge.2
    case input => exact to edge.2
    case host => exact to edge.2
    case endExecution => exact True.intro
    case atomicBegin => exact ⟨to edge.1, kept⟩
    case atomicEnd => exact to edge.1
    all_goals exact edge.elim
  call reach run stack res input reachN hN _ :=
    call_recorded named formed reach run res
      (fun _ _ _ point body => row_held named formed counted reach run stack res
        (fun fn j b point body => (input fn j b point body).held (recordedAt reach)) point body) reachN hN
  start {m s st f callers u es entry n args dest walk N} reach run stack res _ _ _ passed := by
    have none_ : ∀ x k ts support, lastBind N.trace
        (.binding (f.origin ++ [(m.counts f.origin).started], 0) x) ≠ some (k, ts, support) := by
      intro x k ts support last
      obtain ⟨v, mem, ht, _⟩ := passed _ k ts support last
      have owned := (StateHeld.row_leaves atomicStackHolds reach run stack res).starts entry args dest n walk rfl _ mem
      rw [show v.targets = none from owned] at ht
      cases ht
    exact fun fn j b _ _ => ⟨fun x _ _ _ k ts support last => (none_ x k ts support last).elim,
      fun i _ _ _ _ k ts support last => (none_ _ k ts support last).elim⟩

end Step

/-! ## The kinds -/

section Kinds
variable {T : Type} [DecidableEq T]

omit [DecidableEq T] in
/-- A name that holds a reference by its declaration is a reference variable's
or the temporary of an argument passed to one, and the table gives its kind. -/
theorem kind_slot {b : Body T} {runs : String → Option Bool} {x : String} {κ : Kind T} (kind : bindingKind b runs x = some κ)
    (ref : κ = .ref ∨ ∃ entries, κ = .run entries) :
    ∃ y, κ = (match runs y with | some entries => .run entries | none => .ref) ∧
      ((isArgName x = false ∧ y = x ∧ ∃ t, b.decl? x = some (t, .ref)) ∨
        ∃ (i : Nat) (t : T), b.params[i]? = some (y, t, .ref) ∧ tempName "arg" i = x) := by
  unfold bindingKind at kind
  dsimp only at kind
  split at kind
  · obtain ⟨i, found, kind⟩ := Option.bind_eq_some_iff.mp kind
    obtain ⟨⟨y, t, mode⟩, param, eq⟩ := Option.map_eq_some_iff.mp kind
    have name : tempName "arg" i = x := by simpa using List.find?_some found
    cases mode with
    | own =>
      have eq : Kind.value t = κ := eq
      subst eq
      rcases ref with no | ⟨_, no⟩ <;> cases no
    | ref => exact ⟨y, eq.symm, .inr ⟨i, t, param, name⟩⟩
  · rename_i plain
    obtain ⟨⟨t, mode⟩, decl, eq⟩ := Option.map_eq_some_iff.mp kind
    cases mode with
    | own =>
      have eq : Kind.value t = κ := eq
      subst eq
      rcases ref with no | ⟨_, no⟩ <;> cases no
    | ref => exact ⟨x, eq.symm, .inl ⟨Bool.eq_false_iff.mpr plain, rfl, t, decl⟩⟩

omit [DecidableEq T] in
/-- A held reference is of the kind the table gives its variable. -/
theorem kind_admits {tc : TypeCells T} (law : LawfulCells tc) {κ : Kind T} {o : Option Bool}
    (is : κ = (match o with | some entries => .run entries | none => .ref)) {h : Held} {sel : Sel}
    (hs : h.sel? = some sel) (run : sel.run? = o) (small : Small sel) : κ.admits tc h := by
  subst is
  subst run
  cases h with
  | owned v => simp [Held.sel?] at hs
  | ref q ks =>
    obtain rfl := Option.some.inj hs
    trivial
  | range q es ks =>
    obtain rfl := Option.some.inj hs
    exact ⟨rfl, number_fits law small []⟩

end Kinds

end ReferenceKinds

open ReferenceKinds CutRow in
/-- Each reference variable holds a run exactly where the table says so, at
every machine a realized run reaches and before every event of its rows, where
the table passes the check of the program's formations and arguments
(`referencesFormed`, #762) and the length of each run is a word
(`RangesCounted`, #814). -/
theorem referencesKinded {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {runs : Nat → String → Option Bool} (reached : ∀ m, Reaches R.code R.env (Machine.start R.code) m → R.run.Reached m)
    (attempts : RowsAttemptTheirNode R) (named : programPlacesNamed R.tc R.pr R.prog = true)
    (counted : RangesCounted R.code R.env)
    (formed : referencesFormed R.prog runs (Code.entryStart (P := P) R.code).args = true) : ReferencesKinded R runs := by
  intro m s st f callers fn j b reach live found idle stack point body
  have counts : ReferenceKinds.Counted R.run :=
    fun u at_ => counted u (Realized.run_at.mp at_)
  have reach := reached m reach
  have tracked : RecordedAt R.run runs m.store m.trace f := by
    have ready := FrameSteps.ready (referenceTracking R.run runs named formed counts) reach live
      (List.mem_of_find?_eq_some found)
    unfold FrameSteps.Ready at ready
    split at ready
    · rw [stack] at ready
      simp only [FrameSteps.Stack] at ready
      exact ready.1.2.2
    · have ready := ready.2.2
      rw [stack] at ready
      exact ready
    · have ready := ready.2.2
      rw [stack] at ready
      exact ready
    · have ready := ready.2
      rw [stack] at ready
      simp only [FrameSteps.Stack] at ready
      exact ready.1.2.2
  have held := (tracked fn j b point body).held (ExitHistory.recordedAt reach)
  have law : LawfulCells R.tc := reach.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro x κ h sel kind ref get hs
    obtain ⟨y, is, slot⟩ := kind_slot kind ref
    have small : Small sel := by
      have few := counts m reach.2.2.1 ⟨.binding f.act x, []⟩ h get
      cases h with
      | owned v => simp [Held.sel?] at hs
      | ref q ks =>
        obtain rfl := Option.some.inj hs
        trivial
      | range q es ks =>
        obtain rfl := Option.some.inj hs
        exact few
    refine kind_admits law is hs ?_ small
    rcases slot with ⟨_, eq, t, decl⟩ | ⟨i, t, param, eq⟩
    · rw [eq]
      exact held.1 x t decl h sel get hs
    · rw [← eq] at get
      exact held.2 i y t param h sel get hs
  · intro mode input node pre post e row u acc at_ ordinary split path count
    obtain ⟨b', body', ins, atNode, _⟩ := nodeAt?_some at_
    have same : b = b' := Option.some.inj (body.symm.trans body')
    subst same
    have run : RunningFrame R.code R.env m s st f := ⟨Realized.run_at.mp reach.2.2.1, live, found, idle, mode, callers, stack⟩
    let d : RowPart C P Ty := RowPart.ofPrefix reach (Realized.run_attempts.mpr attempts)
      (Realized.run_running.mpr run) point body atNode (Realized.stateAt_of body ins) path
    obtain ⟨h⟩ := standing_at (d := d) (e := e) split ⟨⟨e :: post, split.symm⟩, count⟩
    have last : EndShaped h.row := by
      refine .inl ⟨by simp [boundaryHoles, Control.pendingDest], ?_⟩
      change pre.length < node.evs.length
      rw [split, List.length_append, List.length_cons]
      omega
    have ends := final h.row last ordinary named (runs := runs) (events_formed formed body atNode)
      (kinds_of h.row counts held)
    intro x plain κ held' sel kind ref get hs
    obtain ⟨y, is, slot⟩ := kind_slot kind ref
    rcases slot with ⟨_, eq, t, decl⟩ | ⟨i, _, _, eq⟩
    · have user : machineName x = false :=
        RowTail.declared_name reach.1.2.2.2.2.2.2.2.2.1 (List.mem_of_getElem? body) decl
      have there : h.store.root? (.binding f.act x) = some held' :=
        (h.kept.stores.root _ (Standing.named_lasting d user)).trans get
      obtain ⟨kind, small⟩ := ends x t decl held' sel there hs
      rw [eq] at is
      exact kind_admits law is hs kind small
    · rw [← eq, Creation.argument_name] at plain
      cases plain

end Kernel
