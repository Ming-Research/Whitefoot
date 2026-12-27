import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.ExitTrace
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.StateHeld
import Whitefoot.OwnProofs.WaitingKept

/-!
# Part L4, block F, part 4: the frames that wait below a row (#1144)

`SuspendedFramesAgree` of every program, sequential or not. An ordinary row
writes, outside the running activation, only under places the row's entries
select, and the waiting condition of each frame carries that to the frame
below it (`WaitingWrites.Apart`). `WaitingKept.Here` gives what one waiting
frame keeps, and `ordinary` goes down the stack, with the places the frames
above save for their returns.

The row of a self transfer writes whole bindings of the running activation and
leaves its control no place to write [FN-10]. No older frame reads one, so
`transfer` carries each waiting frame by the lemmas on unread roots.
-/

namespace Kernel
namespace Suspended

open StrandLocal WaitingWrites WaitingKept RowEdits
open RowKept (startTy)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## An ordinary row -/

/-- The frame below `above` waits as `Here` asks, shares its targets and agrees
with its state but at the places the frames above it save for their returns. -/
theorem level (d : RowDone C P Ty) {callers : List (Frame P)} (stack : d.st.frames = d.f :: callers)
    {above g : Frame P} {rest : List (Frame P)} {holes : List Place}
    (suffix : (above :: g :: rest) <:+ d.st.frames)
    (apart : ∀ p, RowEdits.Entry d p → WaitingWrites.Apart d.R d.m id above (g :: rest) p)
    (structural : ∀ p, RowEdits.Structural d p → WaitingWrites.Apart d.R d.m (parts d.R) above (g :: rest) p)
    (writes : ∀ p, RowEdits.Entry d p → ∀ c, p.root ≠ .constant c)
    (old : d.R.SuspendedAgree d.m d.st.frames holes above (g :: rest)) :
    ∃ fn r b a, Here d callers above g rest fn r b a ∧
      (∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a) ∧
      frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d.toRowContext) b g.act (holes ++ above.dests) [] a = true := by
  simp only [SeqRun.SuspendedAgree] at old
  obtain ⟨agree, waiting, _, _⟩ := old
  obtain ⟨fn, r, b, a, waits⟩ := waits_of d.reached waiting
  refine ⟨fn, r, b, a, ⟨stack, suffix, waits, apart, structural, writes⟩, ?_, ?_⟩
  · obtain ⟨fn', r', b', a', G, point, body, state, held⟩ :=
      (d.history.share d.running.2.1 d.strand d.st d.running.2.2.1 g
        (suffix.subset (List.mem_cons_of_mem _ List.mem_cons_self))).1
    rw [waits.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [waits.body] at body
    obtain rfl := Option.some.inj body
    rw [waits.state] at state
    obtain rfl := Option.some.inj state
    exact ⟨G, held⟩
  · obtain ⟨fn', r', b', a', point, body, state, held⟩ := agree
    rw [waits.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [waits.body] at body
    obtain rfl := Option.some.inj body
    rw [waits.state] at state
    obtain rfl := Option.some.inj state
    exact held

/-- `level` at each pair of frames below `top`. -/
theorem here_at (d : RowDone C P Ty) {callers : List (Frame P)} (stack : d.st.frames = d.f :: callers)
    {above g : Frame P} {rest : List (Frame P)} :
    ∀ (low : List (Frame P)) (holes : List Place) (top : Frame P), (top :: low) <:+ d.st.frames →
      (∀ p, RowEdits.Entry d p → WaitingWrites.Apart d.R d.m id top low p) →
      (∀ p, RowEdits.Structural d p → WaitingWrites.Apart d.R d.m (parts d.R) top low p) →
      (∀ p, RowEdits.Entry d p → ∀ c, p.root ≠ .constant c) →
      d.R.SuspendedAgree d.m d.st.frames holes top low → (above :: g :: rest) <:+ (top :: low) →
      ∃ fn r b a, Here d callers above g rest fn r b a ∧
        (∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a) ∧
        ∃ L, frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d.toRowContext) b g.act L [] a = true
  | [], _, _, _, _, _, _, _, sub => absurd sub.length_le (by simp)
  | z :: low, holes, top, suffix, apart, structural, writes, old, sub => by
    obtain ⟨fn, r, b, a, here, share, agree⟩ := level d stack suffix apart structural writes old
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · obtain ⟨rfl, rest⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact ⟨fn, r, b, a, here, share, _, agree⟩
    · simp only [SeqRun.SuspendedAgree] at old
      exact here_at d stack low (holes ++ top.dests) z ((List.suffix_cons top _).trans suffix)
        (fun p entry => (apart p entry).down here.waits (fun w hw => (here.waits.allows w hw).1) here.order)
        (fun p entry => (structural p entry).down here.waits (fun w hw => (here.waits.structural w hw).1) here.order)
        writes old.2.2.2 sub

/-- The frames below `above` keep their agreement across an ordinary row,
where each place an entry of the row covers is under one `above` may write or
in no root they name, and so for the structural entries of the two. -/
theorem ordinary (d : RowDone C P Ty) {callers : List (Frame P)} (stack : d.st.frames = d.f :: callers)
    (nd : (d.store.roots.map (·.1)).Nodup) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), (above :: rest) <:+ d.st.frames →
      (∀ p, RowEdits.Entry d p → WaitingWrites.Apart d.R d.m id above rest p) →
      (∀ p, RowEdits.Structural d p → WaitingWrites.Apart d.R d.m (parts d.R) above rest p) →
      (∀ p, RowEdits.Entry d p → ∀ c, p.root ≠ .constant c) →
      (∀ q ∈ holes, Left d q) →
      d.R.SuspendedAgree d.m d.st.frames holes above rest →
      (d.R.valuedAt d.m).SuspendedAgree (d.m.afterRow d.strand d.store d.events) d.st.frames
        (d.ctl.pendingDest ++ holes) above rest
  | [], _, _, _, _, _, _, _, _ => by simp [SeqRun.SuspendedAgree]
  | g :: rest, holes, above, suffix, apart, structural, writes, left, old => by
    obtain ⟨fn, r, b, a, here, share, held⟩ := level d stack suffix apart structural writes old
    have waits := here.waits
    have targets := share.imp fun _ held => held.1
    simp only [SeqRun.SuspendedAgree] at old ⊢
    obtain ⟨_, waiting, pending, below⟩ := old
    have left' : ∀ q ∈ holes ++ above.dests, Left d q := by
      intro q hq
      rcases List.mem_append.mp hq with hole | saved
      · exact left q hole
      · obtain ⟨_, _, _, t, _, _, _, position⟩ := pending.ready q saved
        exact here.dest_left saved (Bool.and_eq_true_iff.mp position).1
    refine ⟨?_, ?_, here.pending targets pending, ?_⟩
    · refine ⟨fn, r, b, a, waits.point, waits.body, waits.state, ?_⟩
      rw [Machine.afterRow_store, List.append_assoc]
      exact here.agrees left' share nd held
    · refine waitsAt_kept d.reached d.running d.ran (suffix.subset List.mem_cons_self) here.machine nd ?_ waiting
      intro fn' r' b' a' waits' z member valid
      have point := waits'.point
      rw [waits.point] at point
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
      have body := waits'.body
      rw [waits.body] at body
      obtain rfl := Option.some.inj body
      have state := waits'.state
      rw [waits.state] at state
      obtain rfl := Option.some.inj state
      exact here.same (here.holder_dead targets member valid)
    · rw [List.append_assoc]
      exact ordinary d stack nd rest (holes ++ above.dests) g ((List.suffix_cons above _).trans suffix)
        (fun p entry => (apart p entry).down waits (fun w hw => (waits.allows w hw).1) here.order)
        (fun p entry => (structural p entry).down waits (fun w hw => (waits.structural w hw).1) here.order)
        writes left' below

/-! ## The row of a self transfer -/

/-- The roots older activations of a strand name: no binding of `act` or of a
younger activation, and none of another strand. -/
def Older (ord : ActOrder) (act : ActId) : Root → Prop
  | .binding a _ => ord.home a.1 = ord.home act.1 ∧ ord.rank a < ord.rank act
  | _ => True

theorem older_closed {ord : ActOrder} (act a : ActId) (x : String) (q : Root) (h : Older ord act (.binding a x))
    (reach : ExitFacts.accessible ord a q) : Older ord act q ∨ NB q := by
  cases q with
  | binding a' y => exact .inl ⟨reach.1.trans h.1, Nat.lt_of_le_of_lt reach.le h.2⟩
  | constant c => exact .inl trivial
  | state o => exact .inl trivial
  | frozen o => exact .inl trivial
  | word o => exact .inl trivial

variable {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P} {fn j : Nat}
  {b : Body Ty} {node : Node Ty}

/-- The row of a self transfer goes to a node and holds what its event passes
(`SelfTransfer.TransferRow`). -/
theorem transfer_row (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) (transfers : node.transfers = true) :
    node.evs = [.transfer fn b.params.length] ∧ (∃ n, ctl = .goto n) ∧
      ∃ d : SelfTransfer.TransferRow P Ty, d.c = ctxAt R.tc (R.pr fn) b j ∧ R.stateAt fn j = some d.a ∧
        d.val = R.val m f ∧ d.m = m ∧ d.act = f.act ∧ d.store = store := by
  obtain ⟨fn', j', point', hz⟩ := realizes_at reach.1 run
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node', hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b', body', hi, hn, rfl⟩ := nodeAt?_some hat
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  rw [atNode] at hn
  obtain rfl := Option.some.inj hn
  have single := SelfTransfer.singleton reach.1.2.2.2.1 body atNode formed transfers
  refine ⟨single, ?_⟩
  have checked := acts
  simp only [stepActs, Bool.and_eq_true] at checked
  have control := checked.2
  unfold controlMatches at control
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  cases ctl <;> try simp [single] at control
  case create kind walk value dest n => cases kind <;> simp at control
  case scopeExit => simp [Ev.goesOn, Ev.endsStep] at control
  case goto n =>
    exact ⟨⟨n, rfl⟩, SelfTransfer.TransferRow.ofStep R s j reach.1 (ExitHistory.recording reach) body transfers
      single res acts leaves, rfl, Realized.stateAt_of body hi, rfl, rfl, rfl, rfl⟩

/-- A self transfer's row keeps every range reference well formed. -/
theorem transfer_ranges (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) (transfers : node.transfers = true)
    (old : rangesWellFormed m.store = true) :
    rangesWellFormed store = true ∧ node.evs = [.transfer fn b.params.length] := by
  obtain ⟨single, _, d, _, _, _, before, _, after⟩ := transfer_row reach run res point body atNode transfers
  refine ⟨?_, single⟩
  rw [← after]
  exact d.ranges (by rw [before]; exact old)

/-- The waiting frames keep their agreement across a self transfer's row. -/
theorem transfer (reach : R.Reached m) (run : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (transfers : node.transfers = true) (rangesOld : rangesWellFormed m.store = true)
    (nd : (m.store.roots.map (·.1)).Nodup) (nd' : (store.roots.map (·.1)).Nodup)
    (old : R.SuspendedAgree m st.frames [] f callers) :
    (R.valuedAt m).SuspendedAgree (m.afterRow s store evs) st.frames ctl.pendingDest f callers := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  obtain ⟨rangesNew, single⟩ := transfer_ranges reach run res point body atNode transfers rangesOld
  obtain ⟨whole, empty⟩ := BinderSet.transfer_whole reach run res point body atNode transfers
  rw [empty]
  have order := StackOrder.activationOrder reach mem
  rw [stack] at order
  have older : ∀ g ∈ callers, ∀ n, Older R.order f.act (.binding g.act n) :=
    fun g hg _ => (List.pairwise_cons.mp order).1 g hg
  have sub : ∀ g ∈ callers, g ∈ st.frames := by
    intro g hg
    rw [stack]
    exact List.mem_cons_of_mem _ hg
  have exec := res
  unfold Realized.result at exec
  obtain ⟨sameRow, records⟩ := ExitSeparate.row_apart (Z := Older R.order f.act) exec (by
    intro a ha write named
    obtain ⟨y, place, _⟩ := whole a ha write
    rw [place] at named
    exact Nat.lt_irrefl _ named.2)
  have stored : (m.afterRow s store evs).store = store := Machine.afterRow_store m s store evs
  have same : SameOn (Older R.order f.act) m.store (m.afterRow s store evs).store := by
    rw [stored]
    exact sameRow
  have types : ∀ gs : List (Frame P), (∀ k ∈ gs, k ∈ st.frames) →
      R.rootTy gs (m.afterRow s store evs).store = R.rootTy gs m.store := by
    intro gs hgs
    rw [stored]
    refine types_kept reach run res point body atNode hgs fun _ _ _ y p q begins => ?_
    rw [single] at begins
    cases List.mem_singleton.mp begins
  have walk : WalkFacts (Older R.order f.act) m.store := by
    refine walkFacts_of_closed ?_ (older_closed f.act) rangesOld
    intro r v ts root targets
    obtain ⟨a, x, rfl⟩ := StackOrder.refsAt reach root targets
    exact ⟨a, x, rfl, StackOrder.targetsAt reach root targets⟩
  have states := stateRootsHeld C P Ty R m s st reach run.2.1 run.2.2.1
  refine suspendedAgree_local (R := R.valuedAt m) (m := m) (frames := st.frames) (older := callers) sub ?_ ?_ ?_
    callers [] f (by rw [stack]; exact List.mem_cons_self) (fun _ hg => hg)
    ((SeqRun.suspendedAgree_valuedAt (R := R) (m := m) (x := m) (y := m) (frames := st.frames) rfl rfl
      [] f callers (fun _ _ => rfl)).mpr old)
  · intro g hg holes releasing agree
    refine frameAgreesAt_roots (R := R.valuedAt m) (holding := st.holding) same nd (by rw [stored]; exact nd') walk
      (older g hg) (types st.frames fun _ hk => hk) ?_ (by rw [stored, rangesNew, rangesOld]) ?_
      (states g (sub g hg)).2 ?_ (fun _ _ _ _ _ _ _ => .inl rfl) agree
    · intro r reads _
      cases r with
      | binding a x =>
        have lt := (List.pairwise_cons.mp order).1 g hg
        exact ⟨reads.1.trans lt.1, Nat.lt_of_le_of_lt (ExitFacts.accessible.le reads) lt.2⟩
      | constant c => exact True.intro
      | state o => exact True.intro
      | frozen o => exact True.intro
      | word o => exact True.intro
    · intro _ _ b' a' _ _ _
      exact ⟨StackOrder.parameterRoots reach g.act b', ExitHistory.recordsAt reach g.act a'⟩
    · obtain ⟨new, trace, kinds⟩ := ExitSeparate.afterRow_new m s store evs (ExitHistory.recording reach)
      refine ⟨new, [], by rw [trace]; simp, ?_, by simp⟩
      intro e he
      obtain ⟨ev, hev, kind⟩ := kinds e he
      exact ExitOthers.evApart_of_rowApart (records ev hev) kind
  · intro g hg above habove waiting
    exact waitsAt_kept reach run res habove (fun n _ => sameRow.root _ (older g hg n)) nd'
      (fun _ _ _ _ _ z _ _ => sameRow.root _ (older g hg z.name)) waiting
  · intro g hg above habove rest holes hrest pending
    obtain ⟨⟨fn', j', b', a', hn, hb, hs, free⟩, ready, distinct⟩ := pending
    refine ⟨⟨fn', j', b', a', hn, hb, hs, fun z hz valid x hx => ?_⟩, fun i q hq => ?_, distinct⟩
    · rw [same.root _ (older g hg z.name)] at hx
      exact free z hz valid x hx
    · obtain ⟨fa, ja, ba, t, h1, h2, h3, position⟩ := ready i q hq
      refine ⟨fa, ja, ba, t, h1, h2, h3, ?_⟩
      have low : ∀ k ∈ g :: rest, k ∈ callers := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hg
        · exact hrest k hk
      have named : Older R.order f.act q.root := by
        rcases typedAt_stack_root (Bool.and_eq_true_iff.mp position).1 with
          ⟨k, hk, n, root⟩ | ⟨c, root⟩ | ⟨o, root⟩ | ⟨n, root⟩
        · rw [root]
          exact older k (low k hk) n
        · rw [root]
          exact True.intro
        · rw [root]
          exact True.intro
        · have near := (StackOrder.destsBelow reach mem above habove q (List.mem_of_getElem? hq)).1
          have top : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
          have ids := ExitHistory.frame_ids reach run.2.1 mem
          rw [root] at near ⊢
          exact ⟨near.1.trans ((ids above habove).trans (ids f top).symm),
            Nat.lt_of_le_of_lt (R.order.first _) (older g hg n).2⟩
      have root : (R.valuedAt m).rootTy (g :: rest) (m.afterRow s store evs).store =
          (R.valuedAt m).rootTy (g :: rest) m.store := types (g :: rest) fun k hk => sub k (low k hk)
      rw [root, ExitOthers.pendingPosition_same same named]
      exact position

end Suspended

open WaitingWrites (entry_writes parts) in
/-- Block F, part 4 (#1144): `SuspendedFramesAgree`, for every program. -/
theorem suspendedFramesAgree : SuspendedFramesAgree := by
  intro C P Ty _ _ R m s st f callers store evs ctl reach run stack running old history res
  have wf := reach.2.2.1.wellFormed
  have nd' : (store.roots.map (·.1)).Nodup := by
    have exec := res
    unfold Realized.result at exec
    exact (Reachability.Clean.row _ ⟨wf.2.1, reach.2.2.1.activationIds_nodup⟩ exec).1
  obtain ⟨fn, j, b, a, point, body, state, agrees⟩ := running
  have hi := Realized.ins_of_stateAt body state
  have pass := (Joins.final_pass reach.1.1 reach.1.2.1 body).choose_spec
  have inside : j < b.nodes.length := by
    obtain ⟨fn', j', point', hz⟩ := realizes_at reach.1 run
    rw [point] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    have exec := res
    unfold Realized.result at exec
    rw [exec] at hz
    obtain ⟨_, _, _, hat, _, _⟩ := stepRealizes_ok hz
    obtain ⟨b', body', _, hn, _⟩ := nodeAt?_some hat
    rw [body] at body'
    obtain rfl := Option.some.inj body'
    exact (List.getElem?_eq_some_iff.mp hn).1
  have atNode : b.nodes[j]? = some b.nodes[j] := List.getElem?_eq_getElem inside
  cases kind : b.nodes[j].transfers with
  | true =>
    exact Suspended.transfer reach run stack res point body atNode kind
      (ExitOthers.rangesWellFormed_of_frameAgrees agrees) wf.2.1 nd' old
  | false =>
    let d : RowDone C P Ty := StepRowContext.done
      { R, m, strand := s, st, f, fn, j, b, node := b.nodes[j], input := a, output := _
        store, events := evs, ctl, reached := reach, running := run, point, body
        atNode, ordinary := kind, state
        out := SeqRun.outAt_of (R := R) body (pass.atNode inside).after, result := res
        agrees, shared := SeqRun.shares_of_running history.share run point body state, history }
    have all := Suspended.ordinary d stack nd' callers [] f ⟨[], stack.symm⟩
      (fun _ entry => .inl (entry_writes (view := id) entry))
      (fun _ entry => .inl (entry_writes (view := parts d.R) entry)) (WaitingWrites.entry_not_constant d stack old) (by simp) old
    rw [List.append_nil] at all
    exact all

end Kernel
