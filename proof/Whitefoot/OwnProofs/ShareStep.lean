import Whitefoot.OwnProofs.RowControl
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.RowShares
import Whitefoot.OwnProofs.WaitingCreate

/-!
# Part L4: the step that gives a further handle (#1799)

`ShareStepAgrees`, for every program, from `RowEventsAgreeShared` and
`OtherStrandsAgree`. After its row a share counts one more handle, records it,
which ends no reference, and writes the handle to its event's binding.

The write is the second one of a creation. `handle_receiver` gives, in every
program, what `Creation.Installed.agrees` asks of the binding that receives a
handle, whichever event ends the node: the binding is an own-mode one of a
handle type, which is no primitive, so the write leaves valid no reference
into it but one to the whole binding, and no atomic statement is named by it.
Of the two, the proof of `CreateStepAgrees` uses `Creation.Installed.agrees`
alone: it takes the conditions on the binding from `Creation.destination`,
which asks for a sequential program.
-/

namespace Kernel

open Creation in
/-- The binding a handle is written to at the end of a node: it is declared
and live, and every reference valid after the node that selects under it
selects the whole of it. -/
theorem RowControl.handle_receiver {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    {callers : List (Frame P)} (frames : d.st.frames = d.f :: callers) {name : String} {ty : Ty}
    (decl : d.b.decl? name = some (ty, .own)) (handle : d.R.tc.handle ty = true)
    (out : ∃ u, d.output = (writeEffect d.context u (wholeOf name)).bind name) (store : Store) :
    Receiver (d.R.rootTy d.st.frames store) d.b d.output d.f.act name ty ∧
      ∀ (val : Valuation) (u : Store), WholeTargets d.R.tc val u d.f.act d.output name := by
  have real := d.reached.1
  have lawful : LawfulCells d.R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := real
    exact law
  have np : d.R.tc.primitive ty = false := by
    cases eq : d.R.tc.primitive ty with
    | false => rfl
    | true => exact Bool.noConfusion (handle.symm.trans (lawful.primitive_not_handle ty eq))
  have good : Joins.Good (· ≠ SRoot.state name) d.output := by
    have lt := (List.getElem?_eq_some_iff.mp d.atNode).1
    obtain ⟨_, pass⟩ := Joins.final_pass_for (allow := (· ≠ SRoot.state name)) real.1 real.2.1 d.body
      (fun _ e => by cases e) (formation_roots_own real.2.2.2.1 d.body decl)
    have eq := Realized.outAt_of (R := d.R) d.body (pass.atNode lt).after
    rw [d.out] at eq
    rw [Option.some.inj eq]
    exact (pass.goodAt lt).2
  obtain ⟨u, shape⟩ := out
  refine ⟨⟨decl, ?_, declared_name real.2.2.2.2.2.2.2.2.1 d.body decl, ?_⟩, fun _ _ => whole_of_paths ?_⟩
  · rw [frames]
    simp [Realized.rootTy, stackRootTy, d.point, d.body, decl]
  · rw [shape]
    simp only [AState.bind]
    split
    · rename_i yes
      simpa using yes
    · simp
  · intro h hm hv l hl
    have path := good.holders.paths h hm l hl
    refine ⟨path.1, by rw [Joins.known_root]; exact path.2, fun hr => survives (c := d.context) path.1 hr ?_⟩
    rw [shape] at hm
    exact valid_after_write (c := d.context) (st := u) decl np hm hv hl

namespace RowControl

/-- Some object is named nowhere in a store. -/
theorem unnamed_object (u : Store) : ∃ o : ObjId, u.root? (.state o) = none ∧
    ∀ r x ts, u.root? r = some x → x.targets = some ts → Creation.Away o ts x.base := by
  have bound : ∀ rs : List Root, ∃ k : Nat, ∀ n, k ≤ n → Root.state ([], n) ∉ rs := by
    intro rs
    induction rs with
    | nil => exact ⟨0, by simp⟩
    | cons r rs ih =>
      obtain ⟨k, free⟩ := ih
      cases r with
      | state q =>
        refine ⟨max k (q.2 + 1), fun n le mem => ?_⟩
        rcases List.mem_cons.mp mem with same | mem
        · have eq : ([], n) = q := Root.state.inj same
          have low := Nat.le_trans (Nat.le_max_right k (q.2 + 1)) le
          rw [← eq] at low
          exact Nat.lt_irrefl n low
        · exact free n (Nat.le_trans (Nat.le_max_left _ _) le) mem
      | _ =>
        refine ⟨k, fun n le mem => ?_⟩
        rcases List.mem_cons.mp mem with same | mem
        · cases same
        · exact free n le mem
  obtain ⟨k, free⟩ := bound (u.roots.flatMap fun z =>
    z.1 :: ((z.2.targets.getD []).map Place.root ++ z.2.base.toList.map Place.root))
  have absent := free k (Nat.le_refl k)
  refine ⟨([], k), ?_, fun r x ts hr ht => ⟨fun q hq same => ?_, fun q hq same => ?_⟩⟩
  · cases found : u.root? (.state ([], k)) with
    | none => rfl
    | some x =>
      exact (absent (List.mem_flatMap.mpr ⟨_, ov_root?_mem found, List.mem_cons_self⟩)).elim
  · apply absent
    refine List.mem_flatMap.mpr ⟨_, ov_root?_mem hr, List.mem_cons_of_mem _ (List.mem_append_left _ ?_)⟩
    exact List.mem_map.mpr ⟨q, by rw [ht]; exact hq, same⟩
  · apply absent
    refine List.mem_flatMap.mpr ⟨_, ov_root?_mem hr, List.mem_cons_of_mem _ (List.mem_append_right _ ?_)⟩
    exact List.mem_map.mpr ⟨q, by rw [hq]; exact List.mem_singleton_self q, same⟩

/-- What a share does to the machine: the strands stay, the handle is written
to its place, and the trace gains the share and the write. -/
theorem share_ok {P : Type} {x mc : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {p : Place}
    (recOn : x.record = true) (ok : Kernel.share x s holding o p = .ok mc) :
    x.store.put p (some (.owned (.handle o))) = some mc.store ∧
      mc.trace = Creation.appendEvents (Creation.appendEvents x.trace s (x.originOf s) [.share o]) s
        (x.originOf s) [Creation.written p] := by
  simp only [Kernel.share] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | skip
  constructor
  · have put := StoreSame.lifecycleWrite_put ok
    rw [Machine.emit_store] at put
    exact put
  · simp only [lifecycleWrite] at ok
    split at ok
    · cases ok
      simp only [Machine.emit, Machine.setObj, recOn, ↓reduceIte]
      cases p with
      | mk r path => cases path <;> rfl
    · cases ok

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) {callers : List (Frame P)}
  {m' : Machine P}

theorem share_event {o : ObjId} {dest : Place} {n : P} (ctl : d.ctl = .share o dest n) :
    ∃ x h, d.node.evs.getLast? = some (.handle x h) ∧ dest = Place.binding d.f.act x := by
  have acts := d.toRowRun.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  rw [ctl] at matched
  unfold controlMatches at matched
  generalize nodeReleases d.context d.input d.node.evs = r at matched
  obtain ⟨rels, ends⟩ := r
  simp only [Bool.and_eq_true] at matched
  have both := matched.2
  cases last : d.node.evs.getLast? with
  | none => simp [last] at both
  | some e =>
    cases e
    case handle x h =>
      simp only [last, Bool.and_eq_true, beq_iff_eq] at both
      exact ⟨x, h, rfl, both.1.1⟩
    all_goals simp [last] at both

theorem push_append (t : History) (e : Event) : t.push e = t ++ [e].toArray := by
  apply Array.ext'
  simp

theorem share_agrees (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {o : ObjId} {dest : Place} {n : P}
    (ctl : d.ctl = .share o dest n) : d.R.AllAgree m' := by
  have pend := d.running.2.2.2.1
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  have res := d.result
  have after := after_row d row
  have below := waits_after_row d frames waits
  have goes := control_edge d
  have ranges : rangesWellFormed d.store = true := ExitOthers.rangesWellFormed_of_frameAgrees after
  obtain ⟨name, g, last, target⟩ := share_event d ctl
  rw [ctl] at res after below goes
  -- the event's binding is an own-mode one of a handle type, written and bound last
  have typed := typed_last_event d.reached.1.2.2.2.1 d.body d.atNode last
  obtain ⟨ty, decl, handle⟩ : ∃ ty, d.b.decl? name = some (ty, .own) ∧ d.R.tc.handle ty = true := by
    simp only [evTyped] at typed
    split at typed
    · rename_i tx th decl place
      simp only [Bool.and_eq_true, beq_iff_eq] at typed
      exact ⟨tx, decl, by rw [typed.2]; exact typed.1.1⟩
    · cases typed
  have own : d.b.isOwn name = true := by simp [Body.isOwn, decl]
  have out : ∃ u, d.output = (writeEffect d.context u (wholeOf name)).bind name := by
    rw [d.output_after, Creation.last_event last, List.foldl_append]
    exact ⟨_, rfl⟩
  obtain ⟨receives, whole⟩ := handle_receiver d frames decl handle out d.store
  -- the machine the control leaves
  have straight : d.st.redirect = [] := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
  have still : ({ d.st with steps := d.st.steps + 1, frames := d.f :: callers } : Strand P).reached dest = dest :=
    Strand.reached_nil straight dest
  simp only [applyControl, still] at control
  split at control
  case h_2 => cases control
  rename_i mc ok
  cases control
  have strands := (OwnStep.share_strands ok).trans (Machine.afterRow_strands d.m d.strand d.store d.events)
  obtain ⟨stored, traced⟩ := share_ok ((Machine.afterRow_record _ _ _ _).trans h.2.1.1) ok
  rw [Machine.afterRow_store, target] at stored
  have put : d.store.put (Place.binding d.f.act name) (some (.owned (.handle o))) = some m'.store := by
    rw [eq]
    exact stored
  have store : m'.store = d.store.setRoot (.binding d.f.act name) (some (.owned (.handle o))) := by
    have whole := put
    rw [Place.binding, Store.put_root] at whole
    exact (Option.some.inj whole).symm
  obtain ⟨sid, a, trace⟩ : ∃ sid a : StrandId, m'.trace = ((rowMachine d).trace.push ⟨sid, .share o, a, false⟩).push
      ⟨sid, Creation.written (Place.binding d.f.act name), a, false⟩ := by
    rw [target, WaitingCreate.append_one, WaitingCreate.append_one] at traced
    refine ⟨d.st.id, (d.m.afterRow d.strand d.store d.events).originOf d.st.id, ?_⟩
    rw [eq]
    exact traced
  let mid : History := (rowMachine d).trace.push ⟨sid, .share o, a, false⟩
  have event : ∃ evs : List Event, mid = (rowMachine d).trace ++ evs.toArray ∧
      ∀ x ∈ evs, ConsumeKeeps.InertKind x.kind := by
    refine ⟨[⟨sid, .share o, a, false⟩], push_append _ _, fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    exact trivial
  rw [target] at after below
  -- no reference names some object, which stands for the one a creation makes
  obtain ⟨u, absent, away⟩ := unnamed_object d.store
  have tracked : Creation.Tracked u d.store mid := by
    refine Creation.Tracked.push ⟨absent, fun r x ts hr ht => ⟨away r x ts hr ht, ?_⟩⟩ _
      (by intro _ _ _ same; cases same)
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.result _ _ _ hr ht
    exact ⟨i, last⟩
  have outside : passedRefsOutside d.store d.f.act = true := by
    have parts := after
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at parts
    exact parts.1.2.2.1
  have order := StackOrder.activationOrder d.reached mem
  rw [frames] at order
  have older : ∀ g ∈ callers, g.act.2 < d.f.act.2 := fun g hg => ((List.pairwise_cons.mp order).1 g hg).2
  have types : d.R.rootTy d.st.frames m'.store = d.R.rootTy d.st.frames d.store := by
    refine RowShares.stackRootTy_put put ?_
    -- the binding is own-mode, and an atomic statement binds a reference
    intro _ w hw c hc x hx same
    obtain ⟨act, name_eq⟩ := Root.binding.inj same
    have running : w = d.f := by
      rw [frames] at hw
      rcases List.mem_cons.mp hw with same | hw
      · exact same
      · exact absurd (older w hw) (by rw [← act]; exact Nat.lt_irrefl _)
    rw [running, d.point, Option.bind_some] at hc
    obtain rfl := Option.some.inj (d.body.symm.trans hc)
    obtain ⟨t, reference⟩ := Guards.binder_ref d.reached.1.2.2.2.1 d.body hx
    rw [name_eq, Guards.not_own_of_ref reference] at own
    cases own
  refine allAgree_of_others others h (acting_found h eq strands rfl) (fun _ => ?_)
    (fun _ t x old new => none_started h eq strands rfl t x old new)
  show d.R.StackAgrees m' (pendingPlaces d.st.pending) _
  have settled : pendingPlaces d.st.pending = [] := by rw [pend]; rfl
  rw [settled]
  refine advance d h frames (cs := d.f.children) goes.2 (acting_found h eq strands rfl) rfl ?_ ?_
  · -- the running frame
    rw [types]
    have install : Creation.Installed u d.f.act name d.store m'.store mid (.handle o) :=
      ⟨.inl store, tracked, outside, receives.user⟩
    exact install.agrees receives (by simp [fitsTy, fitsF, handle]) (whole _ _)
      (ConsumeKeeps.frameAgrees_inert (fun _ hq => hq) event after) sid a (.inr trace)
  · -- the frames that wait
    let between : Machine P := { rowMachine d with store := d.store, trace := mid }
    have held : (d.R.valuedAt d.m).SuspendedAgree between d.st.frames [Place.binding d.f.act name] d.f callers :=
      waits_inert d (n := rowMachine d) (m' := between)
        (Machine.afterRow_store d.m d.strand d.store d.events).symm event below
    refine localWriteBelow (R := d.R) (x := between) (s := sid) (a := a) (name := name) (v := .handle o)
      (d := Place.binding d.f.act name) rfl receives.user store trace ?_ ?_ ?_ ranges types older held
    · rintro ⟨r, x⟩ hx low
      cases x with
      | owned => exact True.intro
      | ref q =>
        obtain ⟨b, y, rfl, sel⟩ := StackOrder.refsAfterRow d.reached d.running d.result hx (ts := [q]) rfl
        exact WaitingCreate.below_of_accessible (sel.1 q (List.mem_singleton_self q)) low
      | range q es =>
        obtain ⟨b, y, rfl, sel⟩ := StackOrder.refsAfterRow d.reached d.running d.result hx (ts := es) rfl
        have base := sel.2 q (by simp [Held.support, RefSupport.places, Held.base])
        exact ⟨WaitingCreate.below_of_accessible base low,
          fun z hz => WaitingCreate.below_of_accessible (sel.1 z hz) low⟩
    · exact keysAfterRow d.reached d.running d.result _
    · intro r x ts hr ht
      obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt (next_reached h) _ _ _ hr ht
      exact ⟨i, last⟩

end RowControl

open RowControl

/-- `ShareStepAgrees`, from what #1514 proves. -/
theorem shareStepAgrees_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree) :
    ShareStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs o dest n h hp hm hfr hres
  exact ofRow h hp hm hfr hres (fun _ e => by cases e) fun d h frames waits ctl =>
    share_agrees d row others h frames waits ctl

end Kernel
