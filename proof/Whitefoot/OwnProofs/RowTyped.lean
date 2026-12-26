import Whitefoot.OwnProofs.EventHandles
import Whitefoot.OwnProofs.TransferHandles

/-!
# A row keeps the types of the handles it moves

A row of a machine whose handles name objects of a list at their types leaves
a store of which the same holds, and hands its control only handles of the
list, at their types (`row_typed`). The store is sound at each event boundary
of the node (`boundaries_sound`, from `event_kept`), and the event that ends the
step hands its control what the row premise finds among its reads
(`carried_kept`). A begin and a self transfer are the one event of their nodes
(`begin_kept`, `transfer_typed`).
-/

namespace Kernel
namespace HandleTypes

open RowShape

/-! ## The checks of a node, at one event -/

section Checks
variable {P Ty : Type} [DecidableEq Ty]

/-- The row premise at an event, from that of the node's events. -/
theorem keeps_at (c : Ctx Ty) (val : Valuation) (act : ActId) (prog : OwnProgram Ty) (before : Nat → Option Store)
    (accs : List Access) (ctl : Control P) (e : Ev Ty) (post : List (Ev Ty)) :
    ∀ (pre : List (Ev Ty)) (s : CaptureState Ty),
      handleTypesKeptFrom (keyWidths val) c prog before accs ctl s.index s.accesses s.input (pre ++ e :: post) = true →
      let a := pre.foldl (captureEvent c val act before) s
      (handlesHandedOn (keyWidths val) c prog a.input before accs ctl a.index a.accesses e).all
        (handlesFound (keyWidths val) c a.input before accs a.index a.accesses e).contains = true
  | [], _, h => (Bool.and_eq_true_iff.mp h).1
  | f :: pre, s, h =>
    keeps_at c val act prog before accs ctl e post pre (captureEvent c val act before s f)
      (Bool.and_eq_true_iff.mp h).2

/-- The value a creation's control carries is its source's. -/
theorem creates_at (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store)
    (accs : List Access) (ctl : Control P) (x : String) (src : Src Ty) (t : Ty) (post : List (Ev Ty)) {k : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {q : Place} {n : P} (is : ctl = .create k walk v q n) :
    ∀ (pre : List (Ev Ty)) (s : CaptureState Ty),
      writesMatchSourcesFrom (keyWidths val) c before accs ctl s.index s.accesses s.input
        (pre ++ .share x src t :: post) = true →
      let a := pre.foldl (captureEvent c val act before) s
      srcGives c.tc src (leafValues (keyWidths val) c a.input before accs a.accesses src.leaves) (.owned v) = true
  | [], _, h => by
    subst is
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  | f :: pre, s, h =>
    creates_at c val act before accs ctl x src t post is pre (captureEvent c val act before s f)
      (RowWrites.matches_cons h).2.2

end Checks

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {H : List (ObjId × Ty)}

section Run
variable {d : RowRun C P Ty}

/-- `RowsKeepHandleTypes` of a row, over all its node's events. -/
def Kept (d : RowRun C P Ty) : Prop :=
  handleTypesKeptFrom d.widths d.context d.R.prog d.snapshot (RowEvent.accesses d.events) d.ctl 0 0 d.input
    d.node.evs = true

theorem kept_at (kept : Kept d) {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post) :
    (Handed d pre e).all (FoundBy d pre e).contains = true := by
  unfold Kept at kept
  rw [split] at kept
  have h : (handlesHandedOn d.widths d.context d.R.prog (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
        d.ctl (d.captures pre).index (d.captures pre).accesses e).all
      (handlesFound d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
        (d.captures pre).index (d.captures pre).accesses e).contains = true :=
    keeps_at d.context (d.R.val d.m d.f) d.f.act d.R.prog d.snapshot (RowEvent.accesses d.events) d.ctl e post pre
      ⟨d.input, 0, 0, []⟩ kept
  rw [(d.capturePositions pre).1] at h
  exact h

theorem created_at {pre post : List (Ev Ty)} {x : String} {src : Src Ty} {t : Ty}
    (split : d.node.evs = pre ++ .share x src t :: post) {k : ObjKind} {walk : Owned → List ObjId} {v : Owned}
    {q : Place} {n : P} (is : d.ctl = .create k walk v q n) :
    srcGives d.R.tc src (leafValues d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
      (d.captures pre).accesses src.leaves) (.owned v) = true := by
  have checked := d.compared
  simp only [rowCompared, Bool.and_eq_true] at checked
  have check := checked.2
  unfold writesMatchSources at check
  rw [split] at check
  exact creates_at d.context (d.R.val d.m d.f) d.f.act d.snapshot (RowEvent.accesses d.events) d.ctl x src t post is
    pre ⟨d.input, 0, 0, []⟩ check

end Run

/-! ## A node that begins no statement -/

section Ordinary
variable {d : RowDone C P Ty}

/-- What an event of a completed row meets at the boundary before it. -/
theorem here_at (noBegin : d.node.beginsAtomic = false) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} (split : d.node.evs = pre ++ e :: post) (cut : d.toRowRun.boundary pre s prior) :
    Here d.toRowContext pre e post s prior := by
  have keys := EntryKeys.entryKeySetsHeld d.toRowContext
  have B := RowBoundary.boundary_sound d.toRowContext keys (endShaped d) _ pre s prior rfl cut
  exact ⟨split, cut, RowFormedStep.before_at split cut noBegin B.shaped, B.fits keys split cut, B.occupied⟩

/-- The store at each event boundary of a completed row is sound. -/
theorem boundaries_sound (noBegin : d.node.beginsAtomic = false) (plain : literalsWithoutHandles d.R.prog = true)
    (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d.toRowRun) :
    ∀ (n : Nat) (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent), pre.length = n →
      d.toRowRun.boundary pre s prior → Sound d.toRowRun H s
  | 0, pre, s, prior, len, cut => by
    obtain rfl := List.eq_nil_of_length_eq_zero len
    obtain ⟨rfl, _⟩ := start_cut (d := d.toRowContext) cut
    exact sound_start registry typed
  | n + 1, pre, s, prior, len, cut => by
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre0, e, rfl⟩
    · cases len
    rw [List.concat_eq_append] at len cut
    obtain ⟨⟨post, whole⟩, _⟩ := id cut
    have split : d.node.evs = pre0 ++ e :: post := by rw [← whole]; simp
    obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists pre0 ⟨e :: post, split.symm⟩
    have before := boundaries_sound noBegin plain registry typed once kept n pre0 s0 prior0 (by simpa using len) cut0
    exact event_kept (here_at noBegin split cut0) plain typed once before (kept_at kept split) cut

end Ordinary

/-- What the event that ends a step hands its control is of the list. -/
theorem carried_kept {d : RowContext C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (S : Here d pre e post s prior) (plain : literalsWithoutHandles d.R.prog = true) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s) (kept : Kept d.toRowRun)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') :
    ∀ p ∈ carried d.R.tc d.R.prog d.b e d.ctl, p ∈ H := by
  have here := kept_at kept S.split
  intro p mem
  cases e with
  | share x src t =>
    obtain ⟨_, founds, handed⟩ := event_quiet S typed once sound rfl here cut'
    cases hc : d.ctl with
    | create k walk v q n =>
      rw [hc] at mem
      have made := created_at S.split hc
      have st := S.typed
      simp only [evTyped] at st
      split at st
      rotate_left
      · cases st
      simp only [Bool.and_eq_true] at st
      unfold Handed at handed
      rw [hc] at handed
      have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.share x src t) =
          src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ [] :=
        (List.append_nil _).symm
      refine source_kept S plain (fun _ h => h) (fun _ h => h) inside S.clean founds st.2.2 made
        (fun q' ls eq => ?_) p.1 p.2 mem
      subst eq
      obtain rfl : q' = t := by simpa [srcTyped] using st.2.2
      exact fun o w h => handed (o, w) h
    | _ =>
      rw [hc] at mem
      exact (List.not_mem_nil mem).elim
  | call f args ws dest tail =>
    cases tail with
    | true => exact (List.not_mem_nil mem).elim
    | false =>
      have handed := (event_quiet S typed once sound rfl here cut').2.2
      unfold Handed at handed
      generalize d.ctl = ctl at handed mem
      cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem
  | update q f args ws =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem
  | start f args dest =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem
  | handle x h =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem
  | ret src r =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases ctl with
    | ret vs =>
      rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
      · exact (List.not_mem_nil mem).elim
      · exact handed p mem
      · exact (List.not_mem_nil mem).elim
    | _ => exact (List.not_mem_nil mem).elim
  | atomicBegin x h g => exact (List.any_eq_false.mp S.before.noBegin _ S.mem rfl).elim
  | _ => exact (List.not_mem_nil mem).elim

/-! ## A begin -/

/-- The node of a begin reads the handle and binds a reference: its store stays
sound, and it hands its control the object of the handle it read. -/
theorem begin_kept {d : RowDone C P Ty} {x : String} {h : RPlace Ty} {g : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin x h g]) (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d.toRowRun) :
    Sound d.toRowRun H d.store ∧ ∀ p ∈ carried d.R.tc d.R.prog d.b (.atomicBegin x h g) d.ctl, p ∈ H := by
  have split : d.node.evs = [] ++ .atomicBegin x h g :: [] := only
  have inside : evAccesses d.widths d.context (d.captures []).input ([] : List (Ev Ty)).length (.atomicBegin x h g) =
      (resolveAccesses d.widths d.context (d.captures []).input h ++
        [⟨.read, resolve (d.captures []).input h, false, some h, none⟩]) ++ [bindWrite x] := by
    simp [evAccesses, bindWrite]
  have reads : RowEditEvents.AllRead (resolveAccesses d.widths d.context (d.captures []).input h ++
        [(⟨.read, resolve (d.captures []).input h, false, some h, none⟩ : SAccess Ty)]) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact RowEditEvents.allRead_resolveAccesses _ _ h z hz
    · rw [List.mem_singleton.mp hz]
  have quiet : RowOwners.NoWrites (resolveAccesses d.widths d.context (d.captures []).input h ++
        [(⟨.read, resolve (d.captures []).input h, false, some h, none⟩ : SAccess Ty)]) := by
    intro z hz
    rw [reads z hz]
    exact fun h => nomatch h
  have keeps : ∀ y : RowAccess d.toRowRun, y.access.kind = .consume →
      d.R.rootTy d.st.frames y.after = d.R.rootTy d.st.frames y.before := by
    intro y consume
    exfalso
    obtain ⟨⟨pre, e, sa, ev⟩, _⟩ := y.positions
    have kind := kind_at ev
    obtain ⟨post, left, right, events, at_, _⟩ := ev
    have eq : e = .atomicBegin x h g := by
      have mem : e ∈ d.node.evs := by rw [events]; simp
      rw [only] at mem
      exact List.mem_singleton.mp mem
    subst eq
    have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length (.atomicBegin x h g) := by
      rw [at_]
      simp
    rw [kind] at consume
    simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with mem | rfl | rfl
    · rw [RowEditEvents.allRead_resolveAccesses _ _ h sa mem] at consume
      cases consume
    · cases consume
    · cases consume
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists [] ⟨_, rfl⟩
  have at0 := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  obtain ⟨rfl, _⟩ := start_cut (d := d.toRowContext) cut
  obtain ⟨u1, at1, sound1, founds⟩ := reads_sound typed once keeps split _ [] [bindWrite x] quiet
    (by simpa using inside) (by simpa using at0) (sound_start registry typed) rfl
  rw [List.nil_append] at at1
  have loud : ∀ sa ∈ [(bindWrite x : SAccess Ty)], sa.kind = .write := fun sa mem => by
    rw [List.mem_singleton.mp mem]
    rfl
  obtain ⟨y, count, ev⟩ := event_access split (left := _) (right := []) (sa := bindWrite x) inside
  have bef := before_at count at1
  have kind : y.access.kind = .write := kind_at ev
  obtain ⟨v, left⟩ := advance_leaves y.advance kind
  obtain ⟨t, hd⟩ := (RowEditEvents.ev_facts d.toRowContext split).begin x h g rfl
  have after : Sound d.toRowRun H y.after :=
    write_sound typed once y (by rw [bef]; exact sound1) kind left
      (.inr (.inl ⟨x, bind_place (d := d.toRowContext) ev rfl, fun T named => by
        cases (named.decl d.runs d.body hd).2⟩))
  have at2 := y.snapshot_after
  rw [count] at at2
  have final : d.toRowRun.boundary ([] ++ [.atomicBegin x h g]) d.store d.events := by
    have last := d.toRowRun.finalBoundary
    rw [only] at last
    exact last
  obtain rfl := finish (d := d.toRowContext) final inside (by
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
    exact at2)
  refine ⟨after, fun p mem => ?_⟩
  have handed : ∀ p ∈ Handed d.toRowRun [] (.atomicBegin x h g), p ∈ H := fun p hp =>
    founds_all inside loud founds p (List.contains_iff_mem.mp (List.all_eq_true.mp (kept_at kept split) p hp))
  unfold Handed at handed
  generalize d.ctl = ctl at handed mem
  cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem

/-! ## Every row -/

/-- `row_typed` of a node that is no self transfer's. -/
theorem done_typed (d : RowDone C P Ty) (plain : literalsWithoutHandles d.R.prog = true)
    (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d.toRowRun) :
    (∀ r t, TypedRoot d.R H d.m.strands r t → Good d.R.tc H d.store r t) ∧
      ∀ e, d.node.evs.getLast? = some e → ∀ p ∈ carried d.R.tc d.R.prog d.b e d.ctl, p ∈ H := by
  cases begins : d.node.beginsAtomic with
  | true =>
    obtain ⟨e, he, isBegin⟩ := List.any_eq_true.mp begins
    obtain ⟨x, h, g, rfl⟩ : ∃ x h g, e = .atomicBegin x h g := by
      cases e with
      | atomicBegin x h g => exact ⟨x, h, g, rfl⟩
      | _ => simp at isBegin
    have only := d.toRowRun.atomic_only he
    obtain ⟨sound, handed⟩ := begin_kept only registry typed once kept
    refine ⟨fun r t root => sound r t (.inl root), fun e last => ?_⟩
    rw [only] at last
    obtain rfl := Option.some.inj last
    exact handed
  | false =>
    have sounds := boundaries_sound begins plain registry typed once kept
    refine ⟨fun r t root => sounds _ _ _ _ rfl d.toRowRun.finalBoundary r t (.inl root), fun e last => ?_⟩
    have split := StructuralRow.split_last last
    obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists d.node.evs.dropLast ⟨[e], split.symm⟩
    exact carried_kept (here_at begins split cut) plain typed once (sounds _ _ _ _ rfl cut) kept
      (u := d.store) (prior' := d.events) (by rw [← split]; exact d.toRowRun.finalBoundary)

variable {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- The store a row leaves and the values its control carries hold only
handles of the list, at their types. -/
theorem row_typed (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) (reach : R.Reached m)
    (run : R.AgreedRun m) (registry : HandleMoves.Registry m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (typed : Typed R H m)
    (running : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok store evs ctl) :
    (∀ r t, TypedRoot R H m.strands r t → Good R.tc H store r t) ∧
      ∀ fn j b node e, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
        node.evs.getLast? = some e → ∀ p ∈ carried R.tc R.prog b e ctl, p ∈ H := by
  have real := reach.1
  obtain ⟨fn, j, point, hz⟩ := realizes_at real running
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, at_, _, _⟩ := stepRealizes_ok hz
  have kept := rows m s st f fn j c a node store evs ctl running point at_ res
  have formed := nodeFormed_of_programFormed real.2.1 at_
  obtain ⟨b, body, input, atNode, context⟩ := nodeAt?_some at_
  have state := Realized.stateAt_of (R := R) body input
  suffices main : (∀ r t, TypedRoot R H m.strands r t → Good R.tc H store r t) ∧
      ∀ e, node.evs.getLast? = some e → ∀ p ∈ carried R.tc R.prog b e ctl, p ∈ H from
    ⟨main.1, fun fn' j' b' node' e point' body' atNode' last => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
      obtain rfl := Option.some.inj (body.symm.trans body')
      obtain rfl := Option.some.inj (atNode.symm.trans atNode')
      exact main.2 e last⟩
  cases kind : node.transfers with
  | true =>
    refine ⟨transfer_typed reach typed running res point body atNode kind, fun e last p mem => ?_⟩
    rw [SelfTransfer.singleton real.2.2.2.1 body atNode formed kind] at last
    obtain rfl := Option.some.inj last
    exact (List.not_mem_nil mem).elim
  | false =>
    obtain ⟨callers, stack⟩ := running.2.2.2.2.2
    obtain ⟨⟨fn', j', b', a', point', body', state', agree⟩, _⟩ := OpenStates.running_agrees run running stack
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
    obtain rfl := Option.some.inj (body.symm.trans body')
    obtain rfl := Option.some.inj (state.symm.trans state')
    have pass := (Joins.final_pass real.1 real.2.1 body).choose_spec
    let d : RowDone C P Ty := StepRowContext.done
      { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
        store, events := evs, ctl, reached := reach, running, point, body, atNode, ordinary := kind, state
        out := Realized.outAt_of (R := R) body (pass.atNode (List.getElem?_eq_some_iff.mp atNode).1).after
        result := res, agrees := agree, shared := Realized.shares_of_running run.share running point body state
        history := run }
    subst context
    exact done_typed d plain registry typed once kept

end HandleTypes
end Kernel
