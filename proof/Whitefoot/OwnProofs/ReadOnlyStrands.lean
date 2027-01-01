module

public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.OwnProofs.OpenStateShaped
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.SharesReached
public import Whitefoot.OwnProofs.WritableStates

/-!
# A strand is read-only only inside statements on read-only handles (#1876)

A guard that takes effect makes its strand read-only as its header is, and
the header is read-only as the statement's handle is
(`HeadersMatchTheirStatements`). No other step makes a strand read-only, and
none opens a statement. So a frame of a read-only strand is inside no
statement on a writable handle, at every machine of a realized run
(`readOnly_closed`) [SHARE-2].
-/

@[expose] public section


namespace Kernel
namespace WritableStates

open ExitFacts Pr Strands Hold
open StateLanding (atomic_of_binder)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ M1 : Machine P}

/-- A read-only strand has no frame inside a statement on a writable handle. -/
def Closed (R : SeqRun C P Ty) (y : Strand P) : Prop :=
  y.readOnly = true → ∀ g ∈ y.frames, ¬ Writable R g

/-- Every strand of the machine is so. -/
def AllClosed (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, Closed R y

omit [Code C P] [DecidableEq Ty] in
/-- A body with an open statement has an atomic statement. -/
theorem atomic_of_label {b : Body Ty} {j : Nat} {x : String} (label : labelAt b j = some (some x)) :
    b.hasAtomic = true :=
  atomic_of_binder (BinderSet.label_binder j (Pr.label_lt label) x label)

section Frames
variable {f f' : Frame P} {callers : List (Frame P)}

omit [Code C P] [DecidableEq Ty] in
/-- A frame that goes on inside the same statement is inside a writable
handle's only where it was. -/
theorem writable_back {fn j k : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j))
    (h1' : R.nodeOf f'.point = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hlab : b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id)
    (h : Writable R f') : Writable R f := by
  obtain ⟨fn', j', b', x, point, body, label, write⟩ := h
  rw [h1'] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [hb] at body
  obtain rfl := Option.some.inj body
  exact ⟨fn, j, b, x, h1, hb, (hlab (atomic_of_label label)).symm.trans label, write⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame at the first node of a function is inside no statement. -/
theorem not_writable_zero {fn : Nat} (hc : R.nodeOf f.point = some (fn, 0)) : ¬ Writable R f := by
  rintro ⟨fn', j', b', x, point, body, label, _⟩
  have at' : (fn, 0) = (fn', j') := Option.some.inj (hc.symm.trans point)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj at'
  exact not_open_zero hc body (x := x) ⟨fn, 0, b', point, body, atomic_of_label label, x, label, b'.target_binder x⟩

omit [Code C P] [DecidableEq Ty] in
/-- The frames of a strand whose first frame went on. -/
theorem closed_head {st st' : Strand P} (old : Closed R st) (stack : st.frames = f :: callers)
    (frames : st'.frames = f' :: callers) (only : st'.readOnly = st.readOnly)
    (back : Writable R f' → Writable R f) : Closed R st' := by
  intro read g hg
  rw [only] at read
  rw [frames] at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact fun write => old read f (by rw [stack]; exact List.mem_cons_self) (back write)
  · exact old read g (by rw [stack]; exact List.mem_cons_of_mem _ hg)

omit [Code C P] [DecidableEq Ty] in
theorem closed_sub {st st' : Strand P} (old : Closed R st) (frames : ∀ g ∈ st'.frames, g ∈ st.frames)
    (only : st'.readOnly = st.readOnly) : Closed R st' :=
  fun read g hg => old (by rw [← only]; exact read) g (frames g hg)

omit [Code C P] [DecidableEq Ty] in
theorem closed_set {xs : List (Strand P)} {st' : Strand P} (hs : m₂.strands = setL xs st')
    (others : ∀ y ∈ xs, Closed R y) (own : Closed R st') : AllClosed R m₂ := by
  intro y hy
  rw [hs] at hy
  rcases HostCalls.mem_setL hy with rfl | ⟨hy, _⟩
  · exact own
  · exact others y hy

end Frames

section Controls
variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {env : Env}
  {accs : List Access} {eff e : List Effect}

/-- The control of a row makes no strand read-only and opens no statement. -/
theorem control_closed (reach : R.Reached m) (old : AllClosed R m) (stack : st.frames = f :: callers)
    (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) : AllClosed R m₂ := by
  have hinv := hold_inv reach
  have own := old st S.hmem
  have goes : ∀ {n : P} {f' : Frame P} {st' : Strand P}, m₂.strands = setL M1.strands st' →
      st'.frames = f' :: callers → st'.readOnly = st.readOnly → f'.point = n → LastPlain node →
      EdgeTo R.nodeOf fn node n → AllClosed R m₂ := by
    intro n f' st' h2 frames only at' plain edge
    rw [S.hM1s] at h2
    obtain ⟨k, hk, hedge⟩ := edge
    refine closed_set h2 old (closed_head own stack frames only ?_)
    exact writable_back S.rf.point (by rw [at']; exact hk) S.rf.body
      (lab_edge hinv S.hmem stack S.rf plain hedge)
  have stays : ∀ {f' : Frame P} {st' : Strand P}, m₂.strands = setL M1.strands st' →
      st'.frames = f' :: callers → st'.readOnly = st.readOnly → f'.point = f.point → AllClosed R m₂ := by
    intro f' st' h2 frames only at'
    rw [S.hM1s] at h2
    exact closed_set h2 old (closed_head own stack frames only
      (writable_back S.rf.point (by rw [at']; exact S.rf.point) S.rf.body fun _ => rfl))
  have rests : ∀ {st' : Strand P}, m₂.strands = setL M1.strands st' → (∀ g ∈ st'.frames, g ∈ st.frames) →
      st'.readOnly = st.readOnly → AllClosed R m₂ := by
    intro st' h2 frames only
    rw [S.hM1s] at h2
    exact closed_set h2 old (closed_sub own frames only)
  have same : m₂.strands = M1.strands → AllClosed R m₂ := by
    intro h2 y hy
    rw [h2, S.hM1s] at hy
    exact old y hy
  have edge := S.rf.edge
  cases ctl with
  | goto n => exact goes (goto_strands hss) rfl rfl rfl edge.1 edge.2
  | scopeExit es rs n => exact goes (scopeExit_out hss) rfl rfl rfl edge.1 edge.2
  | create kind w v dest n =>
    exact goes (ctlCreate_strands hss) rfl rfl rfl edge.1 edge.2
  | share o dest n => exact goes (ctlShare_strands hss) rfl rfl rfl edge.1 edge.2
  | close handle dest n =>
    obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
    exact goes h2 rfl rfl rfl edge.1 edge.2
  | input dest n => exact goes (ctlInput_strands hss) rfl rfl rfl edge.1 edge.2
  | host name args waits d ws n =>
    obtain ⟨_, h2, _⟩ := ctlHost_strands hss
    exact goes h2 rfl rfl rfl edge.1 edge.2
  | endExecution name args status dest => exact same (ctlEnd_strands hss)
  | join n => exact stays (join_strands hss) rfl rfl rfl
  | joinOne dest n =>
    obtain ⟨_, _, _, _, _, h2⟩ := joinOne_strands hss
    exact stays h2 rfl rfl rfl
  | atomicBegin o hd n =>
    obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
    exact stays h2 rfl rfl rfl
  | atomicEnd n =>
    obtain ⟨_, _, h2⟩ := atomicEnd_out hss
    rw [S.hM1s] at h2
    exact closed_set h2 old fun read => nomatch read
  | start entry args dest n walk =>
    obtain ⟨started, h2, _, frames, _⟩ := start_out hss
    obtain ⟨plain, ⟨_, _, _, _, zero⟩, k, hk, hedge⟩ := edge
    rw [S.hM1s] at h2
    refine closed_set h2 (fun y hy => ?_) (closed_head own stack rfl rfl ?_)
    · rcases List.mem_append.mp hy with hy | hy
      · exact old y hy
      · rw [List.mem_singleton.mp hy]
        intro _ g hg
        rw [frames, List.mem_singleton] at hg
        rw [hg]
        exact not_writable_zero zero
    · exact writable_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf plain hedge)
  | call entry args dests resume =>
    have h2 := call_strands hss
    obtain ⟨plain, ⟨_, _, _, _, zero⟩, k, hk, hedge⟩ := edge
    rw [S.hM1s] at h2
    refine closed_set h2 old fun read g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · exact not_writable_zero zero
    · exact closed_head (st' := { st with frames := { f with point := resume } :: callers }) own stack rfl rfl
        (writable_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf plain hedge)) read g hg
  | ret r =>
    rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨g, rest, eq, h2⟩
    · exact same h2
    · exact rests h2 (fun _ h => nomatch h) rfl
    · exact rests h2 (fun _ h => nomatch h) rfl
    · refine rests h2 (fun x hx => ?_) rfl
      rw [stack, eq]
      exact List.mem_cons_of_mem _ hx
  | tail entry args rel =>
    have h2 := tail_strands hss
    rw [S.hM1s] at h2
    refine closed_set h2 old fun read g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · exact not_writable_zero edge.2
    · exact own read g (by rw [stack]; exact List.mem_cons_of_mem _ hg)
  | _ => exact False.elim edge

omit [DecidableEq Ty] in
/-- The control of a row of a library body leaves the frame outside every
statement: the points it goes on at have no node. -/
theorem library_closed (old : AllClosed R m) (stack : st.frames = f :: callers)
    (S : Hold.RowRan R m st f callers u ctl M1) (library : R.SuppliedRow m st f)
    (res : R.result m st f = .ok u evs ctl)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) : AllClosed R m₂ := by
  have own := old st S.hmem
  have stays : ∀ n ∈ ctl.continuations, R.nodeOf n = none := fun n mem => (library.stays _ _ _ res n mem).1
  have goes : ∀ {n : P} {f' : Frame P} {st' : Strand P}, m₂.strands = setL M1.strands st' →
      st'.frames = f' :: callers → st'.readOnly = st.readOnly → f'.point = n → n ∈ ctl.continuations →
      AllClosed R m₂ := by
    intro n f' st' h2 frames only at' mem
    rw [S.hM1s] at h2
    refine closed_set h2 old (closed_head own stack frames only ?_)
    rintro ⟨_, _, _, _, point, _⟩
    rw [at', stays n mem] at point
    cases point
  have rests : ∀ {st' : Strand P}, m₂.strands = setL M1.strands st' → (∀ g ∈ st'.frames, g ∈ st.frames) →
      st'.readOnly = st.readOnly → AllClosed R m₂ := by
    intro st' h2 frames only
    rw [S.hM1s] at h2
    exact closed_set h2 old (closed_sub own frames only)
  have control := library.control res
  cases ctl with
  | goto n => exact goes (goto_strands hss) rfl rfl rfl (by simp [Control.continuations])
  | scopeExit es rs n => exact goes (scopeExit_out hss) rfl rfl rfl (by simp [Control.continuations])
  | create kind w v dest n => exact goes (ctlCreate_strands hss) rfl rfl rfl (by simp [Control.continuations])
  | share o dest n => exact goes (ctlShare_strands hss) rfl rfl rfl (by simp [Control.continuations])
  | close handle dest n =>
    obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
    exact goes h2 rfl rfl rfl (by simp [Control.continuations])
  | input dest n => exact goes (ctlInput_strands hss) rfl rfl rfl (by simp [Control.continuations])
  | ret r =>
    rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨g, rest, eq, h2⟩
    · intro y hy
      rw [h2, S.hM1s] at hy
      exact old y hy
    · exact rests h2 (fun _ h => nomatch h) rfl
    · exact rests h2 (fun _ h => nomatch h) rfl
    · refine rests h2 (fun x hx => ?_) rfl
      rw [stack, eq]
      exact List.mem_cons_of_mem _ hx
  | _ => exact (Bool.false_ne_true control).elim

end Controls

/-! ## Every step -/

omit [Code C P] [DecidableEq Ty] in
/-- A step a strand owes keeps its frames and whether it is read-only. -/
theorem pending_closed (old : AllClosed R m) {s : StrandId} {st : Strand P} {e : List Effect}
    (hs : m.strand? s = some st) {p : Pending} {rest : List Pending}
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e) : AllClosed R m₂ := by
  have own := old st (List.mem_of_find?_eq_some hs)
  have still : ∀ {n : Machine P} {st' : Strand P}, n.strands = m.strands → m₂ = n.setStrand st' →
      st'.frames = st.frames → st'.readOnly = st.readOnly → AllClosed R m₂ := by
    intro n st' same eq frames only
    have h2 : m₂.strands = setL m.strands st' := by rw [eq, setStrand_strands, same]
    exact closed_set h2 old (closed_sub own (fun g hg => by rw [← frames]; exact hg) only)
  cases p with
  | release q walk =>
    simp only [pendingStep] at hss
    split at hss
    · rename_i done
      cases hss
      exact still (release_strands done) rfl rfl rfl
    · cases hss
  | endOfLife o recv =>
    simp only [pendingStep] at hss
    split at hss
    · rename_i done
      cases hss
      exact still (endOfLife_strands done) rfl rfl rfl
    · cases hss
  | drop act =>
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      exact still (by rw [Machine.dropActivation_strands, Machine.emit_strands]) rfl rfl rfl

/-- A guard that takes effect makes its strand read-only as the statement's
handle is, and no frame below is inside a statement: the strand held no
object. -/
theorem atomic_closed (headers : R.HeadersMatchTheirStatements) (reach : R.Reached m) {s : StrandId} {st : Strand P}
    {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} {g : Frame P} {rest : List (Frame P)}
    (hend : m.ended = none) (calm : R.Calm m) (hs : m.strand? s = some st) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest) (hh0 : st.holding = [])
    (hwait : AtomicWait R.prog R.nodeOf g next) (words : hd.words[seen.length]? = none)
    (free : (hd.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false)
    (read : hd.readOnly = true) : ∀ k ∈ { g with point := next } :: rest, ¬ Writable R k := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hinv := hold_inv reach
  rintro k hk ⟨fn', j', b, x, point, body, label, write⟩
  have atomic := atomic_of_label label
  rcases List.mem_cons.mp hk with rfl | hk
  · obtain ⟨fn, j, b', node, hn1, hb, hnode, ⟨n, hn2, _⟩, x', hh', gd, last⟩ := hwait
    have begins : BeginTarget R g x' := ⟨fn, j, b', node, hn1, hb, hnode, hh', gd, last⟩
    have label' := ((hinv.wl st mem).2 o hd seen next g rest hm hfr fn j n b' x' hn1 hn2 hb
      (hasAtomic_of_begin hnode last) begins).2
    have point' : R.nodeOf next = some (fn', j') := point
    rw [hn2] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    rw [hb] at body
    obtain rfl := Option.some.inj body
    obtain rfl : x' = x := Option.some.inj (Option.some.inj (label'.symm.trans label))
    have run : R.AgreedRun m := allAgree_of_agreeing returnAgrees R m reach
    have all := run.agree.2 hend s st hs
    rw [hp, hfr] at all
    obtain ⟨⟨fn'', j'', b'', a, here, body', state, _⟩, _⟩ := all
    rw [hn1] at here
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj here)
    rw [hb] at body'
    obtain rfl := Option.some.inj body'
    have only := StepShares.single_of (StepShares.out_of reach hb hnode state).2 last rfl
    have lookup : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b' j, a, node) := by
      simp [nodeAt?, hb, Realized.ins_of_stateAt hb state, hnode, ctxAt]
    have same := (headers m s st g rest o hd seen next fn j _ a node reach.2.2.1 calm hend hs hp hm words
      free hfr hn1 lookup).1
    rw [read] at same
    simp only [readOnlyStatement, only] at same
    have reads : b'.readsOnly R.tc x' = true := by
      refine List.any_eq_true.mpr ⟨node, List.mem_of_getElem? hnode, List.any_eq_true.mpr
        ⟨.atomicBegin x' hh' gd, by rw [only]; exact List.mem_singleton_self _, ?_⟩⟩
      exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, same.symm⟩))
    rw [reads] at write
    cases write
  · obtain ⟨younger, older, split⟩ := List.append_of_mem hk
    have holds := hinv.sh st mem
    rw [hfr, hh0, split] at holds
    obtain ⟨_, no, _⟩ := HoldingChanges.holds_target (OpenStates.holding_split (g :: younger) holds point body label).1
    cases no

/-- Every step of a strand keeps it. -/
theorem strand_closed (headers : R.HeadersMatchTheirStatements) (reach : R.Reached m) (old : AllClosed R m)
    {s : StrandId} {e : List Effect} (hss : stepStrand R.code R.env m s = .next m₂ e) : AllClosed R m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have own := old st mem
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  have hinv := hold_inv reach
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    exact pending_closed old hs hss
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, d, ws, v, hfr, hmode⟩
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
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          replace hss := reach.plain running hfr hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          have ran := row_ran reach (hold_inv reach) running res hfr hM1s hM1t hM1c
          rcases row_facts_cases reach running res with ⟨fn, j, b, node, rf⟩ | library
          · exact control_closed reach old hfr ⟨ran, rf⟩ hss
          · exact library_closed old hfr ran library res hss
    · obtain ⟨st', hstr, _, _, _, _, frames, only⟩ := joining_out hend hs hcomp hexh hp hmode hfr hss
      obtain ⟨fn, j, b, node, hn1, hb, _, ⟨k, hn2, _⟩, _⟩ := hjoin
      exact closed_set hstr old (closed_head own hfr frames only (writable_back hn1 hn2 hb
        ((hinv.wl st mem).1 ids next g rest hmode hfr fn j k b hn1 hn2 hb)))
    · obtain ⟨st', hstr, _, _, hcase⟩ := atomic_out hend hs hcomp hexh hp hmode hfr hss
      rcases hcase with ⟨_, frames, _, _, only⟩ | ⟨_, _, frames, words, free, only⟩
      · exact closed_set hstr old (closed_sub own (fun g hg => by rw [← frames]; exact hg) only)
      · refine closed_set hstr old fun read => ?_
        rw [frames]
        rw [only] at read
        exact atomic_closed headers reach hend (reach.2.2.1.calm hexh) hs hp hmode hfr hh0 hwait words free read
    · exact closed_set (resumed_strands hend hs hcomp hexh hp hfr hmode hss) old
        (closed_sub own (fun _ hg => hg) rfl)

/-- In a realized run no frame of a read-only strand is inside a statement on
a writable handle. -/
theorem readOnly_closed (headers : R.HeadersMatchTheirStatements) (reach : R.Reached m) : AllClosed R m := by
  refine reach.invariant (fun m => AllClosed R m) ?_ ?_
  · intro y hy read
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    cases read
  · intro m₁ m₂ src here _ old step
    cases here.2.2.1.steps step with
    | shift sh =>
      intro y hy
      rcases sh.mem hy with rfl | ⟨before, _⟩
      · refine closed_head (old sh.st (List.mem_of_find?_eq_some sh.found)) sh.frames rfl rfl ?_
        rintro ⟨fn, j, b, x, point, rest⟩
        exact ⟨fn, j, b, x, sh.node.symm.trans point, rest⟩
      · exact old y before
    | honest step => ?_
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m₁ s = some m₂ := step
      obtain ⟨u, e, hu⟩ := stepBy_next taken
      have eq : m₂ = commit u e := by
        unfold stepBy at taken
        simp only [hu] at taken
        split at taken
        · exact (Option.some.inj taken).symm
        · cases taken
      rw [eq]
      have now : AllClosed R u := strand_closed headers here old hu
      exact now
    | host s =>
      obtain ⟨st, k, dest, writes, next, _, _, mem, _, _, _, strands⟩ := HostCalls.produced_strands step
      exact closed_set strands old (closed_sub (old st mem) (fun _ hg => hg) rfl)
    | terminate =>
      obtain ⟨_, _, _, strands, _⟩ := stepAt_terminate step
      intro y hy
      rw [strands] at hy
      exact old y hy

end WritableStates
end Kernel
