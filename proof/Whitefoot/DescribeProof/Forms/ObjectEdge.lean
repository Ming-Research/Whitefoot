import Whitefoot.DescribeProof.Forms.Carrying
import Whitefoot.DescribeProof.Forms.EdgeEnd
import Whitefoot.DescribeProof.Forms.ObjectEnd

/-!
# Leaving held bindings after an object event (part L8, #2123)

The edge section of #2123 also applies to a stage of a returned list.
The hidden slots keep their values when the held bindings leave scope.
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof

section Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {st0 : State (R.setting src)} {inputs out : SValuation → Prop}
  {strand : Strand SourcePt} {e : SymEdge (R.setting src)} {t : Store} {events : List RowEvent} {c : Control SourcePt}
  {a : ArrivalAt (R.setting src)} {n : SourcePt} {fn : SourceFn}

/-- What the slots are to hold is the same once bindings have left scope. -/
theorem slots_leave {σ : StateSetting} {gone : List (Act σ)} (all : Formed.AllLeave gone) (S : State σ) (v : SValuation)
    (b : ArrivalAt σ) (act : ActId) (xs : List (String × String × Option (Nat × Nat))) :
    slotsAgree σ (S.applyAll gone) v b act xs = slotsAgree σ S v b act xs := by
  obtain ⟨nodes, aliases⟩ := Formed.leaves_state all S
  have canon : (S.applyAll gone).canon = S.canon := by
    funext x
    unfold State.canon
    rw [aliases]
  unfold slotsAgree
  rw [evalAll_of_nodes v nodes, canon]

/-- So are the values a start is given. -/
theorem gives_leave {S : State (R.setting src)} {gone : List (Act (R.setting src))} (all : Formed.AllLeave gone)
    (gives : R.StartGives src m s f S out) : R.StartGives src m s f (S.applyAll gone) out := by
  intro strand store events entry args dest next rel found ran acts info mem y x h value given v holds
  rw [Formed.leaves_content all]
  exact gives strand store events entry args dest next rel found ran acts info mem y x h value given v holds

theorem names_leave (gone : List String) : Formed.AllLeave (gone.map (Act.leave (σ := R.setting src))) := by
  intro x mem
  obtain ⟨root, _, rfl⟩ := List.mem_map.1 mem
  exact ⟨root, rfl⟩

/-- A row whose edge's acts lead to the machine after the step, but for the
bindings `gone` that then leave scope, took that edge. -/
theorem object_edge {made : List (Act (R.setting src))} {gone : List String} (acts : e.acts = made ++ gone.map .leave)
    (taken : ObjectTaken R src m prior s f st0 inputs m1 n made a out)
    (refs : gone ≠ [] → RefsLast (st0.applyAll made) f.readAct m1.trace a)
    (left : ∀ x ∈ gone, a.place x = some (.binding f.readAct x) ∧ (st0.applyAll made).formal? x = none ∧
      Unselected m1.trace (.binding f.readAct x))
    (validity : ReadsTrace (R.setting src) (R.history src))
    (gives : R.StartGives src m s f (st0.applyAll made) out)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (noCall : e.call = none) (noExit : e.exit = none) (noState : e.opens = [])
    (started : R.StartedHold src (m :: prior) s f inputs)
    (early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos)
    (follows : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) a v →
      versionsFollow (R.setting src) (st0.applyAll made) v a = true)
    (dst : e.dst = n) (near : ({ f with point := n } : Frame SourcePt).readAct = f.readAct)
    (slots : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) a v →
      slotsAgree (R.setting src) (st0.applyAll made) v { a with store := m1.store } f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) n f.act) n
        f.readAct) = true)
    {st1 : Strand SourcePt} (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨st2, callers, kids, found', mode, owes, frames⟩ := taken.strand
  obtain rfl : st1 = st2 := Option.some.inj (found.symm.trans found')
  have is : g = { f with point := n, children := kids } := by
    unfold Strand.goesOn at on
    rw [mode, frames] at on
    exact (Option.some.inj on).symm
  subst is
  have near : ({ f with point := n, children := kids } : Frame SourcePt).readAct = f.readAct := near
  have emptied : m1.store.emptied st1.owedPlaces = m1.store := by
    rw [owes]
    rfl
  unfold Reader.EdgeTaken Reader.EdgeTakenBy
  rw [near]
  have eq : st0.applyAll e.acts = (st0.applyAll made).applyAll (gone.map Act.leave) := by
    rw [acts, State.applyAll_append]
  have all := names_leave (R := R) (src := src) gone
  refine ⟨inputs, fn, e, st0, made, gone.map .leave, a, out, fn_, edge_, dst, noCall, noExit, taken.along.state,
    taken.along.stands, started, by rw [eq]; exact gives_leave all gives, acts, taken.along.taken, early,
    fun root mem o at_ => ?_, taken.holds, fun gone' perm => ?_,
    fun _ _ _ _ mem => absurd mem List.not_mem_nil, fun r _ => taken.places r, fun r mem => ?_, ?_,
    fun v holds covers => ?_⟩
  · obtain ⟨x, there, same⟩ := List.mem_map.1 mem
    cases same
    rw [(left _ there).1] at at_
    cases (show Root.binding f.readAct root = .state o from congrArg Place.root (Option.some.inj at_))
  · cases gone with
    | nil =>
      obtain rfl := List.perm_nil.1 perm
      exact ⟨a, .nil _ _ taken.valid⟩
    | cons x xs =>
      refine leaves_chain validity gone' taken.valid (refs (List.cons_ne_nil x xs)) fun y mem => ?_
      obtain ⟨root, there, rfl⟩ := List.mem_map.1 (perm.mem_iff.1 mem)
      exact ⟨root, rfl, (left root there).1, .inr (left root there).2.2⟩
  · rw [noState] at mem
    cases mem
  · rw [emptied, eq]
    exact taken.same gone
  · dsimp only
    rw [emptied, eq, slots_leave all]
    exact ⟨taken.follows gone v covers (follows v holds covers) fun x mem => (left x mem).2.1, slots v holds covers⟩

end Edge

end FormsProof

end Kernel
