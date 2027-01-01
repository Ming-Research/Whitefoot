module

public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.StateHeld
public import Whitefoot.OwnProofs.WaitingKept

/-!
# Part L4, block F, part 4: the frames that wait below a row (#1144)

`SuspendedFramesAgree` of every program, sequential or not. A row
writes, outside the running activation, only under places the row's entries
select, and the waiting condition of each frame carries that to the frame
below it (`WaitingWrites.Apart`). `WaitingKept.Here` gives what one waiting
frame keeps, and `ordinary` goes down the stack, with the places the frames
above save for their returns.
-/

@[expose] public section


namespace Kernel
namespace Suspended

open StrandLocal WaitingWrites WaitingKept RowEdits
open RowKept (startTy)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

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
      (∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext.toInput) b g.act G a) ∧
      frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d.toRowContext.toInput) b g.act (holes ++ above.dests) [] a = true := by
  simp only [SeqRun.SuspendedAgree] at old
  obtain ⟨agree, waiting, _, _⟩ := old
  obtain ⟨fn, r, b, a, waits⟩ := waits_of d.reached waiting
  refine ⟨fn, r, b, a, ⟨stack, suffix, waits, apart, structural, writes⟩, ?_, ?_⟩
  · obtain ⟨fn', r', b', a', G, point, body, state, held⟩ :=
      (d.history.share d.running.2.1 d.strand d.st d.running.2.2.1 g
        (suffix.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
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
        (∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext.toInput) b g.act G a) ∧
        ∃ L, frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d.toRowContext.toInput) b g.act L [] a = true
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

/-- The frames below `above` keep their agreement across a row,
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
        exact here.dest_left saved (pending_unfrozen position) (Bool.and_eq_true_iff.mp position).1
    refine ⟨?_, ?_, here.pending targets pending, ?_⟩
    · refine ⟨fn, r, b, a, waits.point, waits.body, waits.state, ?_⟩
      rw [Machine.afterRow_store, List.append_assoc]
      exact here.agrees left' share nd held
    · refine waitsAt_kept d.reached d.running d.ran here.machine ?_ waiting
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
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node := b.nodes[j], input := a, output := _
      store, events := evs, ctl, reached := reach, running := run, point, body
      atNode, state
      out := SeqRun.outAt_of (R := R) body (pass.atNode inside).after, result := res
      agrees, shared := SeqRun.shares_of_running history.share run point body state, history }
  have all := Suspended.ordinary d stack nd' callers [] f ⟨[], stack.symm⟩
    (fun _ entry => .inl (entry_writes (view := id) entry))
    (fun _ entry => .inl (entry_writes (view := parts d.R) entry)) (WaitingWrites.entry_not_constant d stack old) (by simp) old
  rw [List.append_nil] at all
  exact all

end Kernel
