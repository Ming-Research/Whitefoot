import Whitefoot.OwnProofs.PassedValid

/-!
# What a call writes ends no reference its contract reads (#2030)

A postcondition is read through the reference the call passed [MSR-3]. EFF-5
compares each place the callee's contract reads through an argument with what
the callee's row writes through the others, and the reference stays valid even
where the callee writes below what it names. `ReadApart` is that comparison in
chapter 7's terms. The path compared goes on past what the reference selects,
so it leaves a write below the reference free and excludes one above it or
above its range's base (`RowComparison.cutNoProper`).

`passed_apart` reads it at the call: no place the call's written paths select
in the store its row leaves lies strictly above what the reference selects, or
at or above its range's base or a key set it depends on. What the callee
writes through the argument itself lies at or below what it selects. The key
sets are `RowDone.calleeKeysApart`. `passed_kept` gives `passed_valid` from it.
-/

namespace Kernel
namespace CallWrites

open CallAccess (callActuals)

variable {C P Ty : Type} [DecidableEq Ty]

/-- The call compared a path that goes on from its reference argument at
position `j` with what the callee's row writes through each other argument, the
read first, as EFF-5 orders the pair. The caller's answers on two roots do not
depend on their order. -/
structure ReadApart (c : Ctx Ty) (sa : AState Ty) (cb : Body Ty) (args : List (Arg Ty)) (off j : Nat) : Prop where
  order : ∀ p q : RPlace Ty, c.proves (.apart p q) = c.proves (.apart q p)
  judged : ∀ i p a, (i, RowCat.writes, p) ∈ substRow cb args off → i ≠ j → args[j]? = some (.ref a) →
    ∀ l ∈ resolve sa p, ∀ r ∈ resolve sa a, ∃ extra, judgeLoc c.tc c.proves (r.extend extra) l = .disjoint

omit [DecidableEq Ty] in
/-- A substituted entry comes from an entry of the callee's row and the
argument its parameter takes. -/
private theorem row_source {cb : Body Ty} {args : List (Arg Ty)} {off k : Nat} {cat : RowCat} {p : RPlace Ty}
    (h : (k, cat, p) ∈ substRow cb args off) :
    ∃ a x t mode f, f ∈ cb.row ∧ args[k]? = some (.ref a) ∧ cb.params[k + off]? = some (x, t, mode) ∧
      f.path.param = x ∧ f.cat = cat ∧ p = f.path.subst a := by
  obtain ⟨j, _, h⟩ := List.mem_flatMap.mp h
  cases hj : args[j]? with
  | none => simp [hj] at h
  | some arg =>
    cases arg with
    | own => simp [hj] at h
    | ref q =>
      cases hb : cb.params[j + off]? with
      | none => simp [hj, hb] at h
      | some par =>
        obtain ⟨x, t, m⟩ := par
        simp only [hj, hb, List.mem_map, Prod.mk.injEq] at h
        obtain ⟨f, hf, rfl, rfl, rfl⟩ := h
        obtain ⟨hf, name⟩ := List.mem_filter.mp hf
        exact ⟨q, x, t, m, f, hf, hj, hb, by simpa using name, rfl, rfl⟩

omit [DecidableEq Ty] in
/-- A call's written paths go with its callee's row, substituted with its
arguments. -/
theorem called_row {prog : OwnProgram Ty} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {cb : Body Ty}
    (callee : e.callee = some (fa, ws)) (body : prog[fa]? = some cb) :
    e.calledRow prog = some (substRow cb (callActuals e) (callOffset e), ws) := by
  cases e with
  | call _ _ _ _ tail =>
    cases tail with
    | true => simp [Ev.callee] at callee
    | false =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
      obtain ⟨rfl, rfl⟩ := callee
      simp [Ev.calledRow, body, callActuals, callOffset]
  | update =>
    simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
    obtain ⟨rfl, rfl⟩ := callee
    simp [Ev.calledRow, body, callActuals, callOffset]
  | _ => simp [Ev.callee] at callee

/-- What a row path selects below a reference lies strictly above nothing the
reference selects, and covers no base of its range. -/
private theorem below_passed {v : Held} {path : RowPath} {c : Place} {ts : List Place}
    (whole : ∀ r : Root, rangeHeldOk (r, v) = true) (ht : v.targets = some ts)
    (hc : c ∈ heldRowPlaces path (some v)) :
    (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ b, v.base = some b → c.covers b = false := by
  obtain ⟨x, hx, rfl⟩ := heldRowPlaces_target hc
  rw [ht, Option.getD_some] at hx
  have short : ∀ q : Place, q.path.length ≤ x.path.length →
      machineRel.properPrefix (x.below path.below) q = false := by
    intro q le
    cases eq : machineRel.properPrefix (x.below path.below) q with
    | false => rfl
    | true =>
      simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at eq
      have lt := eq.1.2
      simp only [Place.below, List.length_append] at lt
      omega
  cases v with
  | owned => cases ht
  | ref p _ =>
    obtain rfl : [p] = ts := Option.some.inj ht
    have here := List.mem_singleton.mp hx
    refine ⟨fun q hq => short q ?_, fun b hb => by cases hb⟩
    rw [List.mem_singleton.mp hq, here]
    exact Nat.le_refl _
  | range b es _ =>
    obtain rfl : es = ts := Option.some.inj ht
    have slots := (ov_range_ok (r := b.root) (whole b.root)).1
    have long : ∀ q ∈ es, q.path.length = b.path.length + 2 := by
      intro q hq
      obtain ⟨k, rfl⟩ := slots q hq
      simp [Place.below]
    refine ⟨fun q hq => short q (Nat.le_of_eq ((long q hq).trans (long x hx).symm)), fun b' hb => ?_⟩
    obtain rfl : b = b' := Option.some.inj hb
    cases eq : (x.below path.below).covers b with
    | false => rfl
    | true =>
      have le := (ov_covers_iff.mp eq).2.length_le
      have size := long x hx
      simp only [Place.below, List.length_append] at le
      omega

variable [Code C P]

/-- No place the call's written paths select in the store its row leaves lies
strictly above a place a passed reference selects, or at or above its range's
base or a key set it depends on, where the callee's contract reads through the
reference (`ReadApart`). -/
theorem passed_apart (d : RowDone C P Ty) {entry resume : P} {bindings : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry bindings dests resume) {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {cb : Body Ty}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb)
    {act : ActId} (fresh : ∀ x v, (Root.binding act x, v) ∉ d.store.roots)
    (outside : StackOrder.ArgumentsOutside act bindings) {j : Nat} {x : String} {t : Ty} {v : Held}
    {ts : List Place} (param : cb.params[j + callOffset e]? = some (x, t, .ref))
    (passed : (entryName x, v) ∈ bindings) (ht : v.targets = some ts)
    (read : ReadApart d.context (stateBeforeLast d.context d.input d.node.evs) cb (callActuals e) (callOffset e) j) :
    ∀ p ∈ ws, ∀ c ∈ selPlaces d.R.tc (d.R.val d.m d.f) d.store d.f.act p,
      (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ v.support.places, c.covers q = false := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, fa', e', ws', _, _, enter, last', callee', _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  obtain rfl : e = e' := Option.some.inj (last.symm.trans last')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (callee.symm.trans callee'))
  obtain ⟨⟨_, bound⟩, call⟩ := d.checkedCall ctl last callee body
  have bind : EntryBindings cb d.store act bindings :=
    ⟨fresh, bound.distinct, bound.names, bound.copies, bound.noArgs⟩
  obtain ⟨v', hm, i, a, eq, actual, typed, arg, _⟩ := call.atParam bind param
  obtain rfl : j = i := by omega
  obtain ⟨w, one, two, _⟩ := entry_pair bind.names bind.copies (List.mem_of_getElem? param)
  obtain rfl : v = w := Option.some.inj ((bind.lookup passed).symm.trans (bind.lookup two))
  obtain rfl : v = v' := Option.some.inj ((bind.lookup one).symm.trans (bind.lookup hm))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, whole, _⟩ := rowCallArguments d ctl
  obtain ⟨G, u, prior, _, cut, good, shared, facts, roots⟩ := d.sharedBeforeLast last
  obtain ⟨formed, _⟩ := call.argumentBefore (d := d) last callee body cut actual param typed arg
  obtain ⟨nd, valid⟩ := (call.origin actual typed arg).ready good
  obtain ⟨z, hz, _⟩ := arg.walk.concrete
  obtain ⟨r, hr, right⟩ := RowComparison.operand (c := d.context) good shared nd valid (formed.trans hz)
  have dr := RowComparison.argumentSuffix (c := d.context) good nd hr
  have sel : ts = z.places ∧ v.base = z.base? := by
    clear right hr formed
    cases v with
    | owned => cases ht
    | ref => cases hz; cases ht; exact ⟨rfl, rfl⟩
    | range => cases hz; cases ht; exact ⟨rfl, rfl⟩
  have keys := d.calleeKeysApart ctl enter body fresh outside
  obtain ⟨_, _, _, _, _, _, recorded, _⟩ := d.reached.1
  intro p hp c hc
  obtain ⟨k, written⟩ := FirstEvent.writes_at recorded (List.mem_of_getElem? d.body) (List.mem_of_getElem? d.atNode)
    (Ev.mem_of_getLast? last) _ _ (called_row callee body) p hp
  obtain ⟨a', y, t', mode, f, inRow, actual', param', name, cat, rfl⟩ := row_source written
  subst name
  obtain ⟨i', b, w, row, copy, _⟩ :=
    call.rowActual (e := f) bind (rowParameter (reached_rows d.reached) (List.mem_of_getElem? body) inRow)
  obtain ⟨t₂, param₂, typed₂⟩ := row.param
  have index : k = i' := by
    have distinct : (cb.params.map Prod.fst).Nodup := (List.nodup_append.mp bind.distinct).1
    have left : (cb.params.map Prod.fst)[k + callOffset e]? = some f.path.param := by
      rw [List.getElem?_map, param']
      rfl
    have right : (cb.params.map Prod.fst)[i' + callOffset e]? = some f.path.param := by
      rw [List.getElem?_map, param₂]
      rfl
    have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp left).1 distinct).mp (left.trans right.symm)
    omega
  subst index
  obtain rfl : a' = b := Arg.ref.inj (Option.some.inj (actual'.symm.trans row.actual))
  have selects : concretize d.R.tc (d.R.val d.m d.f) d.store d.f.act a' = w.sel? := by
    obtain ⟨s, hs, conc⟩ := row.selection.walk.concrete
    exact conc.trans hs.symm
  rw [selPlaces_subst f.path a' selects] at hc
  suffices both : (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧
      ∀ b, v.base = some b → c.covers b = false by
    refine ⟨both.1, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with base | key
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp base
      exact both.2 b (Option.mem_toList.mp hb)
    · exact (keys q ⟨(x, t, .ref), List.mem_of_getElem? param, v, bind.lookup passed, key⟩).2 f inRow cat c
        (by rw [copy]; exact hc)
  by_cases eq : k = j
  · subst eq
    have name := (Prod.mk.inj (Option.some.inj (param₂.symm.trans param))).1
    rw [name] at copy
    have same : w = v := Option.some.inj (copy.symm.trans (bind.lookup passed))
    rw [same] at hc
    exact below_passed (fun r => whole _ passed r) ht hc
  · obtain ⟨l, hl, y, hy, left⟩ := row.operand call good shared
      (call.rowBefore (d := d) last callee body cut f k a' w row) hc
    obtain ⟨nd', _⟩ := (call.origin row.actual typed₂ row.selection).ready good
    have dl := RowComparison.extendSuffix (RowComparison.argumentSuffix (c := d.context) good nd' hl) f.path.steps
    obtain ⟨extra, judged⟩ := read.judged k _ a written eq actual (l.extend (f.path.steps.map RowStep.toStepR))
      (by rw [RowComparison.resolve_row_subst]; exact List.mem_map_of_mem hl) r hr
    have proper := RowComparison.cutNoProper (c := d.context) facts roots (fun p q answer => d.grounded p q answer)
      (StatesApart.at_boundary d.toRowContext cut) read.order left right dl dr judged
    exact ⟨fun q hq => proper.1 c hy q (sel.1 ▸ hq), fun b hb => proper.2 c hy b (sel.2.symm.trans hb)⟩

variable {R : Realized C P Ty} {m₀ m₁ n : Machine P} {s : StrandId} {st st₀ : Strand P} {f g₀ : Frame P}

/-- **A reference the callee's contract reads through is valid at its return**
(`passed_valid`), from the comparison the call made (`ReadApart`). -/
theorem passed_kept {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {ctl : Control P} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (plain : ∀ node ∈ b.nodes, node.transfers = false)
    (path : ReachesAbove R.code R.env s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : RunningFrame R.code R.env n s st f) (res : R.result n st f = .ok store evs ctl)
    {j : Nat} {x : String} {t : Ty} {v : Held} {ts : List Place}
    (param : b.params[j + callOffset e]? = some (x, t, .ref)) (passed : (entryName x, v) ∈ args)
    (ht : v.targets = some ts)
    (read : ∀ a, R.stateAt fn' j' = some a →
      ReadApart (ctxAt R.tc (R.pr fn') b' j') (stateBeforeLast (ctxAt R.tc (R.pr fn') b' j') a node'.evs) b
        (callActuals e) (callOffset e) j) :
    (∃ i, lastBind (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = some (i, ts, v.support)) ∧
      refValid (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = true := by
  have run₀ := SharesKept.running_of made pending mode stack
  obtain ⟨fn, i, b₁, n₁, a, out, at'⟩ := SharesKept.at_of made.1 run₀ row
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'.point))
  obtain rfl := Option.some.inj (caller.symm.trans at'.body)
  obtain rfl := Option.some.inj (node.symm.trans at'.atNode)
  have ordinary := SharesKept.ordinary_of made.1 at' fun callee i eq => by
    rw [last] at eq
    rw [Option.some.inj eq] at called
    simp [Ev.callee] at called
  let d : RowDone C P Ty := SharesKept.contextOf made.1 made.2.2.2.2.2.1 run₀ stack row at' ordinary
  have outside : StackOrder.ArgumentsOutside (g₀.origin, (m₀.counts g₀.origin).acts) args :=
    StackOrder.arguments d.toRowWhole
  have free : ∀ y u, (Root.binding (g₀.origin, (m₀.counts g₀.origin).acts) y, u) ∉ store₀.roots := by
    intro y u old
    have none : store₀.root? (.binding (g₀.origin, (m₀.counts g₀.origin).acts) y) = none :=
      StatementBindings.fresh_root made.1 row (fun inside =>
        Nat.lt_irrefl _ ((PlaceFrame.reached made.1.2.2.1).2.2.number _ inside)) y
    unfold Store.root? at none
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ old
    simp at no
  have apart := passed_apart d rfl last called body free outside param passed ht (read a at'.state)
  exact passed_valid made pending mode stack row point caller node last called body plain path reach run res passed
    ht (fun p hp c hc => (apart p hp c hc).1) (fun p hp c hc => (apart p hp c hc).2)

end CallWrites
end Kernel
