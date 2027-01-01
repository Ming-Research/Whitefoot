module

public import Whitefoot.ConcurrencyProof.ReplayAccess
public import Whitefoot.OwnProofs.ReferenceNames
public import Whitefoot.OwnProofs.SharesKept
public import Whitefoot.OwnProofs.StateHeld
public import Whitefoot.OwnProofs.StateLanding
public import Whitefoot.SafetyProof.LaunchParameters
public import Whitefoot.SafetyProof.StarterLanded

/-! # What recorded a binding

Up to the first machine that launches, the last record of a source binding was
made by a source event of a row, by the begin of an atomic statement, or by the
passing of an argument at the program's entry or at a call (`BindingSource`). -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof DescribeProof

/-! ## The place of a record in its row -/

section Lists
variable {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}

/-- A matched record is the capture its slot names, or a begin accounts for it. -/
theorem slotAt {begun : Root → List Place → RefSupport → Bool} :
    ∀ {rows : List RowEvent} {bs : List (RefCapture Ty)} {n : Nat} {r : Root} {ts : List Place}
      {base : RefSupport}, matchRefRecords tc val st act begun bs rows = true →
        rows[n]? = some (.refBind r ts base) →
        (∃ b, bs[captureSlot act bs rows n]? = some b ∧ r = .binding act b.name ∧
          b.matchesRecord tc val st act ts base = true) ∨ begun r ts base = true := by
  intro rows
  induction rows with
  | nil => intro _ _ _ _ _ _ record; simp at record
  | cons row rows ih =>
    intro bs n r ts base matched record
    cases row with
    | access a v =>
      cases n with
      | zero => simp at record
      | succ n =>
        rw [List.getElem?_cons_succ] at record
        rw [captureSlot]
        exact ih (by simpa only [matchRefRecords] using matched) record
    | refBind root targets q =>
      cases bs with
      | nil =>
        rw [matchRefRecords] at matched
        obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp matched
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, RowEvent.refBind.injEq] at record
          obtain ⟨rfl, rfl, rfl⟩ := record
          exact .inr here
        | succ n =>
          rw [List.getElem?_cons_succ] at record
          rcases ih rest record with ⟨b, slot, _⟩ | atomic
          · simp at slot
          · exact .inr atomic
      | cons head tail =>
        rw [matchRefRecords] at matched
        split at matched
        · rename_i equal
          obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp matched
          cases n with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, RowEvent.refBind.injEq] at record
            obtain ⟨rfl, rfl, rfl⟩ := record
            exact .inl ⟨head, by simp only [captureSlot, List.getElem?_cons_zero], beq_iff_eq.mp equal, here⟩
          | succ n =>
            rw [List.getElem?_cons_succ] at record
            rcases ih rest record with ⟨b, slot, name, same⟩ | atomic
            · refine .inl ⟨b, ?_, name, same⟩
              rw [captureSlot, ite_eq_left equal, List.getElem?_cons_succ]
              exact slot
            · exact .inr atomic
        · rename_i different
          obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp matched
          cases n with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, RowEvent.refBind.injEq] at record
            obtain ⟨rfl, rfl, rfl⟩ := record
            exact .inr here
          | succ n =>
            rw [List.getElem?_cons_succ] at record
            rcases ih rest record with ⟨b, slot, name, same⟩ | atomic
            · refine .inl ⟨b, ?_, name, same⟩
              rw [captureSlot, ite_eq_right different]
              exact slot
            · exact .inr atomic

private theorem from_end {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) (xs : List α) : motive xs := by
  have rev (ys : List α) : motive ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons y ys ih => rw [List.reverse_cons]; exact snoc _ y ih
  simpa using rev xs.reverse

variable [DecidableEq Ty] {c : Ctx Ty} {before : Nat → Option Store} {a : AState Ty}

private theorem eventCaptures (s : CaptureState Ty) (e : Ev Ty) :
    ∃ F : String → RefCapture Ty,
      (captureEvent c val act before s e).rev = (e.boundRefs.map F).reverse ++ s.rev ∧
      ∀ x, (F x).name = x ∧ (F x).targets =
        (((evStep c s.input e).1.holders.find? (·.name == x)).map (·.targets)).getD [] :=
  ⟨_, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- A capture belongs to one binder of one event, with the targets the state
after that event gives it. -/
theorem captureAt (evs : List (Ev Ty)) :
    ∀ {k : Nat} {b : RefCapture Ty}, (nodeCaptures c val act before a evs)[k]? = some b →
      ∃ left ev right d, evs = left ++ ev :: right ∧ k = (nodeCaptures c val act before a left).length + d ∧
        ev.boundRefs[d]? = some b.name ∧
        b.targets = (((evStep c (capturesThrough c val act before a left).input ev).1.holders.find?
          (·.name == b.name)).map (·.targets)).getD [] := by
  induction evs using from_end with
  | nil => intro _ _ found; simp [nodeCaptures, capturesThrough] at found
  | snoc evs e ih =>
    intro k b found
    obtain ⟨F, added, parts⟩ := eventCaptures (c := c) (val := val) (act := act) (before := before)
      (capturesThrough c val act before a evs) e
    have one : capturesThrough c val act before a (evs ++ [e]) =
        captureEvent c val act before (capturesThrough c val act before a evs) e := by
      simp only [capturesThrough, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have whole : nodeCaptures c val act before a (evs ++ [e]) =
        nodeCaptures c val act before a evs ++ e.boundRefs.map F := by
      unfold nodeCaptures
      rw [one, added, List.reverse_append, List.reverse_reverse]
    rw [whole] at found
    by_cases lt : k < (nodeCaptures c val act before a evs).length
    · rw [List.getElem?_append_left lt] at found
      obtain ⟨left, ev, right, d, split, at_, name, targets⟩ := ih found
      exact ⟨left, ev, right ++ [e], d, by rw [split]; simp, at_, name, targets⟩
    · have le := Nat.le_of_not_lt lt
      rw [List.getElem?_append_right le, List.getElem?_map] at found
      obtain ⟨x, atName, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨name, targets⟩ := parts x
      refine ⟨evs, e, [], k - (nodeCaptures c val act before a evs).length, rfl, (Nat.add_sub_cancel' le).symm, ?_, ?_⟩
      · rw [name]; exact atName
      · rw [name]; exact targets

end Lists

/-- The last record of a root after a row's events is an older one, or one of
the row's at its index. -/
theorem appended_last {s o : StrandId} {r : Root} {i : Nat} {ts : List Place} {b : RefSupport} :
    ∀ (ks : List EvKind) (t : History), lastBind (Creation.appendEvents t s o ks) r = some (i, ts, b) →
      lastBind t r = some (i, ts, b) ∨ t.size ≤ i ∧ ks[i - t.size]? = some (.refBind r ts b)
  | [], t, last => .inl (by rwa [Creation.append_nil] at last)
  | k :: ks, t, last => by
    rw [Creation.append_cons] at last
    rcases appended_last ks _ last with old | ⟨le, atIndex⟩
    · rw [Creation.last_push] at old
      split at old
      · rename_i q us c kind
        split at old
        · rename_i eq
          simp only [Option.some.injEq, Prod.mk.injEq] at old
          obtain ⟨rfl, rfl, rfl⟩ := old
          obtain rfl := beq_iff_eq.mp eq
          exact .inr ⟨Nat.le_refl _, by rw [Nat.sub_self]; exact congrArg some kind⟩
        · exact .inl old
      · exact .inl old
    · rw [Array.size_push] at le atIndex
      refine .inr ⟨Nat.le_of_succ_le le, ?_⟩
      rw [show i - t.size = (i - (t.size + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact atIndex

/-- The targets and the support say which reference a record is of. -/
theorem held_eq {v u : Held} {ts : List Place} (left : v.targets = some ts) (right : u.targets = some ts)
    (support : v.support = u.support) : v = u := by
  cases v <;> cases u <;>
    simp [Held.targets, Held.support, Held.base, Held.selectors] at left right support ⊢ <;> grind

/-! ## The holder a binder has -/

section Holders
variable {Ty : Type} {x : String}

private def Holds (x : String) (a : AState Ty) : Prop := ∃ h ∈ a.holders, h.name = x

private theorem holds_found {a : AState Ty} (h : Holds x a) :
    ∃ g, a.holders.find? (·.name == x) = some g ∧ g.name = x := by
  obtain ⟨g, mem, name⟩ := h
  cases found : a.holders.find? (·.name == x) with
  | none =>
    have no := List.find?_eq_none.mp found g mem
    simp [name] at no
  | some k => exact ⟨k, rfl, by simpa using List.find?_some found⟩

private theorem holds_kept {a : AState Ty} (h : Holds x a) (r : String) (ls : List (Loc Ty)) :
    Holds x (a.bindRef r ls) := by
  obtain ⟨g, mem, name⟩ := h
  by_cases eq : g.name = r
  · exact ⟨_, List.mem_append_right _ List.mem_cons_self, eq.symm.trans name⟩
  · exact ⟨g, List.mem_append_left _ (List.mem_filter.mpr ⟨mem, by simpa using eq⟩), name⟩

private theorem holds_new (a : AState Ty) (ls : List (Loc Ty)) : Holds x (a.bindRef x ls) :=
  ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩

private theorem fold_holds {α : Type} {F : AState Ty → α → AState Ty} {Good : α → Prop}
    (keep : ∀ a p, Holds x a → Holds x (F a p)) (binds : ∀ a p, Good p → Holds x (F a p)) :
    ∀ (ps : List α) (a : AState Ty), (Holds x a ∨ ∃ p ∈ ps, Good p) → Holds x (ps.foldl F a)
  | [], _, .inl h => h
  | [], _, .inr ⟨_, h, _⟩ => by cases h
  | p :: ps, a, h => by
    rw [List.foldl_cons]
    refine fold_holds keep binds ps _ ?_
    rcases h with h | ⟨q, mem, good⟩
    · exact .inl (keep _ _ h)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (binds _ _ good)
      · exact .inr ⟨q, mem, good⟩

/-- The entry state holds each reference parameter. -/
theorem entryHolder {b : Body Ty} {ty : Ty} (param : (x, ty, BindMode.ref) ∈ b.params) :
    ∃ h, (entryState b).holders.find? (·.name == x) = some h ∧ h.name = x := by
  apply holds_found
  unfold entryState
  refine fold_holds (Good := fun p => p = (x, ty, BindMode.ref)) ?_ ?_ _ _ (.inr ⟨_, param, rfl⟩)
  · rintro a ⟨y, t, mode⟩ h
    cases mode with
    | own => exact h
    | ref => exact holds_kept h _ _
  · rintro a _ rfl
    exact holds_new a _

/-- The state an atomic begin leaves holds each binding of the statement. -/
theorem openedHolder {a : AState Ty} {ns : List (String × RPlace Ty)} (mem : x ∈ ns.map (·.1)) :
    ∃ h, (a.bindStates ns).holders.find? (·.name == x) = some h ∧ h.name = x := by
  apply holds_found
  unfold AState.bindStates
  obtain ⟨y, at_, name⟩ := List.mem_map.mp mem
  refine fold_holds (Good := fun p => p.1 = x) (fun a p h => holds_kept h _ _) ?_ _ _ (.inr ⟨y, at_, name⟩)
  rintro a p rfl
  exact holds_new a _

/-- A record of a completed node is a source event's, whose binder the state
after the event holds, or a begin's, whose binding the node's last state holds. -/
theorem listedSource [DecidableEq Ty] {c : Ctx Ty} {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {before : Nat → Option Store} {input : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {k : Nat} {r : Root}
    {ts : List Place} {base : RefSupport}
    (matched : matchRefRecords tc val st act (atomicBindMatches act evs) (nodeCaptures c val act before input evs)
      rows = true) (record : rows[k]? = some (.refBind r ts base)) :
    (∃ left ev right d b h, evs = left ++ ev :: right ∧
      captureSlot act (nodeCaptures c val act before input evs) rows k =
        (nodeCaptures c val act before input left).length + d ∧
      ev.boundRefs[d]? = some h.name ∧
      (evStep c (capturesThrough c val act before input left).input ev).1.holders.find? (·.name == h.name) = some h ∧
      (nodeCaptures c val act before input evs)[captureSlot act (nodeCaptures c val act before input evs) rows k]? =
        some b ∧ b.name = h.name ∧ b.targets = h.targets ∧ r = .binding act h.name) ∨
    (atomicBindMatches act evs r ts base = true ∧ ∃ h, r = .binding act h.name ∧
      (evs.foldl (fun s e => (evStep c s e).1) input).holders.find? (·.name == h.name) = some h) := by
  rcases slotAt matched record with ⟨b, slot, rfl, same⟩ | begun
  · left
    obtain ⟨left, ev, right, d, split, index, name, held⟩ := captureAt _ slot
    obtain ⟨⟨l, mem⟩, _⟩ := StateLanding.targets_of_match same
    cases found : (evStep c (capturesThrough c val act before input left).input ev).1.holders.find?
        (·.name == b.name) with
    | none =>
      rw [found] at held
      rw [held] at mem
      cases mem
    | some h =>
      rw [found] at held
      have own : h.name = b.name := by simpa using List.find?_some found
      exact ⟨left, ev, right, d, b, h, split, index, by rw [own]; exact name, by rw [own]; exact found, slot, own.symm,
        held, by rw [own]⟩
  · refine .inr ⟨begun, ?_⟩
    obtain ⟨y, e, ends, opened, rfl⟩ := atomicBindMatches_root begun
    obtain ⟨left, split⟩ := List.getLast?_eq_some_iff.mp ends
    cases e with
    | atomicBegin x p g =>
      have opened : y ∈ (g.named x p).map (·.1) := opened
      obtain ⟨h, found, rfl⟩ := openedHolder (a := left.foldl (fun s e => (evStep c s e).1) input) opened
      refine ⟨h, rfl, ?_⟩
      rw [split, List.foldl_append]
      exact found
    | _ => simp [Ev.begun] at opened

end Holders

/-! ## A row's record and an argument's -/

/-- The record of a binding a row makes stands in the trace after its step at
its place among the row's events. An application's record that ends with the
step comes after them, and the mark it puts on accesses leaves it unchanged. -/
theorem rowRecord {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId} {t : Strand P} {f : Frame P}
    {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P} (inv : FrameStep.Inv m)
    (step : stepBy c env m s = some n) (look : m.strand? s = some t) (active : t.completed = false)
    (idle : t.pending = []) (mode : t.mode = .run) (frames : t.frames = f :: fs)
    (row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    {i : Nat} {root : Root} {ts : List Place} {b : RefSupport} (le : m.trace.size ≤ i)
    (at_ : evs[i - m.trace.size]? = some (.refBind root ts b)) :
    n.trace[i]? = some ⟨t.id, .refBind root ts b, m.originOf t.id, false⟩ := by
  obtain ⟨stamp, windows, m₂, e, control, eq⟩ := ReplaySteps.rowNextOfWith step look idle mode frames row
  have rel : FrameStep.Rel s m (m.afterStampedRow t.id store evs stamp) := by
    rw [Machine.afterStampedRow_eq]
    exact FrameStep.Rel.row (FrameStep.Rel.refl inv) row
  have tid : t.id = s := ReplaySteps.foundId look
  have there : (m.afterStampedRow t.id store evs stamp).strand? s = some t :=
    (ReplayControl.strand?_congr (Machine.afterStampedRow_strands m t.id store evs stamp) s).trans look
  have origin : (m.afterStampedRow t.id store evs stamp).originOf s = f.origin := by
    rw [ChildWrites.found_origin there]
    unfold Strand.origin
    rw [frames]
  have grown := (FrameStep.frameWalk c env s).controls (FrameStep.Rel.refl rel.now) there frames control tid
    idle rfl origin rfl mode rfl (fun _ hall => own_execRow_finishes _ hall row) active rfl rfl
    (fun _ => rfl) idle mode rfl
  have trace : (m.afterStampedRow t.id store evs stamp).trace =
      Creation.appendEvents m.trace t.id (m.originOf t.id) (stamp.kinds evs) := by
    rw [Machine.afterStampedRow_eq, ExitSeparate.noteClaims_trace, Machine.emit, ite_eq_left inv.record]
    rfl
  have kind : (stamp.kinds evs)[i - m.trace.size]? = some (.refBind root ts b) := by
    unfold WindowStamp.kinds
    rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp at_).1),
      List.getElem?_map, at_]
    rfl
  rw [eq]
  refine ReplayMatch.trace_prefix grown.trace ?_
  rw [trace, ← Array.getElem?_toList, Creation.appendEvents, Array.toList_append,
    List.getElem?_append_right (by simpa using le)]
  simp [kind]

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {ms : Nat → Machine SourcePt} {j : Nat}

/-- An argument that a call or the entry passes to a source parameter is its
binding's record. -/
private theorem parameterSource {f n : Nat} {entry : SourcePt} {act : ActId} {args : List (String × Held)} {t : History}
    {s o : StrandId} (site : ParameterSite (R.started src start received) env ms n entry act args t s o)
    (names : (args.map Prod.fst).Nodup) {body : Body R.BodyTy} {x : String} {v u : Held} {ts : List Place} {i : Nat}
    (point : w.nodeOf entry = some (f, 0)) (atBody : (R.bodies src)[f]? = some body)
    (refs : (∃ ty, (x, ty, BindMode.ref) ∈ body.params) ∨ ∃ y, x = entryName y) (plain : machineName x = false)
    (arg : (x, u) ∈ args) (passed : u.targets = some ts) (support : u.support = v.support) (targets : v.targets = some ts)
    (last : lastBind (ms n).trace (.binding act x) = some (i, ts, v.support)) :
    ∃ h a, Parameter w src (R.started src start received) env ms n (.binding act x) v ts i h a := by
  obtain rfl := held_eq passed targets support
  rcases refs with ⟨ty, param⟩ | ⟨y, rfl⟩
  · obtain ⟨h, found, name⟩ := entryHolder param
    subst name
    obtain ⟨prior, rest, split⟩ := List.append_of_mem arg
    have once : h.name ∉ rest.map Prod.fst := by
      rw [split, List.map_append, List.map_cons] at names
      exact (List.nodup_cons.mp (List.nodup_append.mp names).2.1).1
    have made := (site.argument split targets once).2.1
    have index := congrArg Prod.fst (Option.some.inj (last.symm.trans made))
    exact ⟨h, _, n, entry, act, args, t, s, o, prior, rest, Nat.le_refl _, site, split, once, rfl, targets, index,
      f, body, ty, point, atBody, param, rfl, found⟩
  · rw [Creation.entry_machine] at plain
    cases plain

/-- A record the running row made is a source event's or an atomic begin's. -/
private theorem rowSource {n : Nat} (here : RunsAt w permits src env start received (ms n)) {st : Strand SourcePt}
    {fr : Frame SourcePt} {store : Store} {rows : List RowEvent} {ctl : Control SourcePt}
    (step : stepBy (R.started src start received) env (ms n) st.id = some (ms (n+1)))
    (run : (w.realized src env start received).run.Running (ms n) st.id st fr)
    (res : (w.realized src env start received).run.result (ms n) st fr = .ok store rows ctl)
    {root : Root} {v : Held} {ts : List Place} {i : Nat}
    (last : lastBind (ms (n+1)).trace root = some (i, ts, v.support)) (le : (ms n).trace.size ≤ i)
    (record : rows[i - (ms n).trace.size]? = some (.refBind root ts v.support)) :
    ∃ h a, Formation w src (R.started src start received) env ms (n+1) root v ts i h a ∨
      Opening w src (R.started src start received) env ms (n+1) root v ts i h a := by
  have reach := here.source
  obtain ⟨fn, k, body, node, input, output, at_⟩ := SharesKept.at_of reach run res
  let d : RowWhole (Started SiteCode) SourcePt R.BodyTy := StepRow.whole
    { R := (w.realized src env start received).run, m := ms n, strand := st.id, st, f := fr, fn, j := k, b := body, node
      input, output, store, events := rows, ctl, runs := reach.bare, running := run
      point := at_.point, body := at_.body, atNode := at_.atNode, state := at_.state, out := at_.left, result := res }
  have matched : matchRefRecords (R.cells src) (w.ownVal (ms n) fr) (ms n).store fr.act
      (atomicBindMatches fr.act node.evs)
      (nodeCaptures (ctxAt (R.cells src) (R.answers src fn) body k) (w.ownVal (ms n) fr) fr.act
        (Row.storeBefore st.reach fr.point (Code.rowAt (R.started src start received) fr.point fr.act) (ms n).store)
        input node.evs) rows = true := d.records.2
  obtain ⟨_, _, look, idle, mode, fs, frames⟩ := id run
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨_, ⟨st', look', active⟩, _⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (look.symm.trans look')
  have checked : CheckedRow w src (R.started src start received) env ms n st fr
      (ctxAt (R.cells src) (R.answers src fn) body k) input node.evs := by
    refine ⟨look, ⟨fs, frames⟩, step, fn, k, body, node, at_.point, at_.body, at_.atNode, rfl, rfl, ?_⟩
    have ins := Realized.ins_of_stateAt at_.body at_.state
    exact congrArg (·.bind id) ins
  have below := OtherSteps.last_below last
  have event : (ms (n+1)).trace[i]? =
      some ⟨st.id, .refBind root ts v.support, (ms n).originOf st.id, false⟩ :=
    rowRecord (FrameStep.inv_reaches here.reaches (FrameStep.inv_start _)) step look active idle mode frames res le record
  rcases listedSource matched record with
    ⟨left, ev, right, e, b, h, split, index, name, found, slot, own, targets, root_⟩ | ⟨begun, h, root_, found⟩
  · refine ⟨h, (evStep (ctxAt (R.cells src) (R.answers src fn) body k)
      (capturesThrough (ctxAt (R.cells src) (R.answers src fn) body k) (w.ownVal (ms n) fr) fr.act
        (Row.storeBefore st.reach fr.point (Code.rowAt (R.started src start received) fr.point fr.act) (ms n).store)
        input left).input ev).1, .inl ⟨n, st, fr, _, input, node.evs, Nat.lt_succ_self _, checked, store, rows, ctl, res, le, below,
      record, _, event, rfl, rfl, ?_⟩⟩
    exact ⟨matched, left, ev, right, e, b, split, index, name, rfl, found, slot, own, targets, root_⟩
  · exact ⟨h, _, .inr ⟨n, st, fr, _, input, node.evs, Nat.lt_succ_self _, checked, store, rows, ctl, res, le, below,
      record, ⟨_, event, rfl, rfl⟩, begun, root_, rfl, found⟩⟩

private theorem source_later {code : Started SiteCode} {bound more : Nat} {root : Root} {v : Held}
    {ts : List Place} {i : Nat} {h : Holder R.BodyTy} {a : AState R.BodyTy} (le : bound ≤ more)
    (source : BindingSource w src code env ms bound root v ts i h a) :
    BindingSource w src code env ms more root v ts i h a := by
  rcases source with ⟨n, st, fr, c, input, evs, lt, rest⟩ | ⟨n, st, fr, c, input, evs, lt, rest⟩ |
    ⟨n, entry, act, args, t, s, o, prior, tail, lt, rest⟩
  · exact .inl ⟨n, st, fr, c, input, evs, Nat.lt_of_lt_of_le lt le, rest⟩
  · exact .inr (.inl ⟨n, st, fr, c, input, evs, Nat.lt_of_lt_of_le lt le, rest⟩)
  · exact .inr (.inr ⟨n, entry, act, args, t, s, o, prior, tail, Nat.le_trans lt le, rest⟩)

/-- Up to the first machine that launches, the last record of a source binding
has its source. -/
theorem recordSource (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms j) {a : ActId} {x : String} (plain : machineName x = false)
    {v : Held} {ts : List Place} (targets : v.targets = some ts) {i : Nat} :
    ∀ n, n ≤ j → lastBind (ms n).trace (.binding a x) = some (i, ts, v.support) →
      ∃ h state, BindingSource w src (R.started src start received) env ms n (.binding a x) v ts i h state := by
  intro n
  induction n with
  | zero =>
    intro _ last
    have begin_ : ms 0 = Machine.start (R.started src start received) := run.1
    have first := last
    rw [begin_] at first
    obtain ⟨y, u, root, arg, passed, support⟩ := StartState.last_argument first
    obtain ⟨rfl, rfl⟩ := Root.binding.inj root
    have real := landed.landed.arrived.1
    have point : (w.realized src env start received).run.nodeOf (Code.entry (R.started src start received)) = some (0, 0) :=
      real.2.2.2.2.2.2.2.2.2.1
    obtain ⟨body, atBody, _⟩ := landed.landed.arrived.2.2.2.2.2
    obtain ⟨z, ty, param, name⟩ := StartState.reference_names real atBody arg (by rw [passed]; rfl)
    obtain ⟨h, state, source⟩ := parameterSource (w := w) (.entry begin_)
      (Code.entryStart_formed (P := SourcePt) (R.started src start received)).args point atBody
      (name.elim (fun eq => .inl ⟨ty, eq ▸ param⟩) fun eq => .inr ⟨z, eq⟩) plain arg passed support targets last
    exact ⟨h, state, .inr (.inr source)⟩
  | succ n ih =>
    intro le last
    have lt : n < j := le
    have here := landed.before (steppedBefore run lt)
    have reach := here.source
    obtain ⟨by_, step⟩ := run.2 n lt
    have older (same : lastBind (ms (n+1)).trace (.binding a x) = lastBind (ms n).trace (.binding a x)) :
        ∃ h state, BindingSource w src (R.started src start received) env ms (n+1) (.binding a x) v ts i h state := by
      obtain ⟨h, state, source⟩ := ih (Nat.le_of_lt lt) (same.symm.trans last)
      exact ⟨h, state, source_later (Nat.le_succ n) source⟩
    by_cases strand : ∃ s, by_ = .strand s
    · obtain ⟨s, rfl⟩ := strand
      obtain ⟨z, eff, raw⟩ := stepBy_next step
      have same := ReplaySteps.commitOf step raw
      have trace : (ms (n+1)).trace = z.trace := by rw [same]; rfl
      have made := last
      rw [trace] at made
      rcases FrameSteps.step_records reach raw a with quiet |
          ⟨_, st, f, u, es, ctl, args, active, res, passes, passed⟩ | ⟨st, f, u, es, ctl, active, res, _, quiet⟩
      · exact older (by rw [trace]; exact quiet x)
      · have fresh : ¬ FrameStep.Allocated (ms n) a := passes.fresh
        obtain ⟨y, arg, held, support⟩ := passed (FrameSteps.unrecorded reach a fresh) x i ts v.support made
        obtain ⟨_, live, look, idle, mode, fs, frames⟩ := id active
        obtain ⟨_, ⟨st', look', unfinished⟩, _⟩ := stepStrand_next_shape raw
        obtain rfl := Option.some.inj (look.symm.trans look')
        have row : RanRow (R.started src start received) (ms n) s st f fs u es ctl :=
          ⟨⟨live, st, look, unfinished, idle, mode, fs, frames⟩, look, frames, res⟩
        have isRef : y.targets.isSome = true := by rw [held]; rfl
        rcases passes with ⟨entry, dests, next, rfl, rfl⟩ | ⟨entry, dest, next, walk, rfl, _⟩ | ⟨entry, rel, rfl, rfl⟩
        · obtain ⟨_, body, atBody, point, names, _, refs⟩ := ReferenceNames.call_refs reach active res
          obtain ⟨h, state, source⟩ := parameterSource (w := w) (.call step row (ExitHistory.recording reach)) names point
            atBody (refs x y arg isRef) plain arg held support targets last
          exact ⟨h, state, .inr (.inr source)⟩
        · have none_ : y.targets = none :=
            (StateHeld.row_leaves atomicStackHolds reach active frames res).starts entry args dest next walk rfl _ arg
          rw [none_] at held
          cases held
        · obtain ⟨_, body, atBody, point, names, _, refs⟩ := ReferenceNames.tail_refs reach active res
          obtain ⟨h, state, source⟩ := parameterSource (w := w) (.tail step row (ExitHistory.recording reach)) names point
            atBody (refs x y arg isRef) plain arg held support targets last
          exact ⟨h, state, .inr (.inr source)⟩
      · obtain rfl : st.id = s := ExitOthers.strand_id active.2.2.1
        have record := (quiet x).symm.trans made
        rw [RowKept.trace_after _ (ExitHistory.recording reach)] at record
        rcases appended_last _ _ record with old | ⟨le, atIndex⟩
        · exact older (last.trans old.symm)
        · rw [List.getElem?_map] at atIndex
          obtain ⟨event, atRow, kind⟩ := Option.map_eq_some_iff.mp atIndex
          cases event with
          | access => cases kind
          | refBind root us b =>
            simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at kind
            obtain ⟨rfl, rfl, rfl⟩ := kind
            obtain ⟨h, state, source⟩ := rowSource here step active res last le atRow
            exact ⟨h, state, source.elim .inl fun opened => .inr (.inl opened)⟩
    · exact older (FrameSteps.other_binds reach step (fun id eq => strand ⟨id, eq⟩) _)

#print axioms slotAt
#print axioms captureAt
#print axioms listedSource
#print axioms rowRecord
#print axioms recordSource

end Kernel.MemberEntry
