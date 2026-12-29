import Whitefoot.DescribeProof.Returns.ObservationBody
import Whitefoot.ConcurrencyProof.CleanupMachines

/-!
# Waiting for a host operation

The caller cannot have returned before the recorded production.
At the call its control is a host call. A later return would give a
later ready row of the very activation that made the call.
-/

namespace Kernel.ReferentVersions

open CallWrites DescribeProof DescribeProof.RootsLive

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {now made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
  {W : Ongoing (w.realized src env start received)}
  {f : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt}

private theorem until_next_row (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → Direct (R.started src start received) env k)
    (during : W.At made)
    (row : CallRow R src prior W.call.strand W.call.act made earlier f strand store events ctl)
    (other : ∀ rs, ctl ≠ .ret rs) :
    ∀ (later : List (Machine SourcePt)) (n : Machine SourcePt), (n :: later) <:+ prior →
      (made :: earlier) <:+ (n :: later) →
      DirectPath (R.started src start received) env W.call.strand W.call.depth made n := by
  intro later
  induction later with
  | nil =>
    intro n _ sub
    rcases List.suffix_cons_iff.mp sub with eq | smaller
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact .refl _
    exact absurd (List.suffix_nil.mp smaller) (List.cons_ne_nil _ _)
  | cons m before ih =>
    intro n sub older
    rcases List.suffix_cons_iff.mp older with eq | smaller
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact .refl _
    have priorM := (List.suffix_cons _ _).trans sub
    have path := ih m priorM smaller
    have prev := lands.earlier ex priorM
    have next := lands.earlier ex sub
    have run := execution_suffix _ n _ ex (sub.trans (List.suffix_cons _ _))
    obtain ⟨⟨source, step⟩, _⟩ := execution_tail run
    have atM := (during.steps (lands.earlier ex row.before).reaches path prev.source
      (fun _ => Settled.live_of_step step)).1
    have straight := direct _ _ priorM
    have edge := next.source.edge prev.reaches step
    rcases call_goes prev.source atM edge step straight with deep |
        ⟨st, g, u, evs, out, from_, pending, mode, stack, ret⟩
    · exact above_snoc path step straight deep
    have found := from_.2.2.1
    rcases List.suffix_cons_iff.mp smaller with eq | between
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain rfl := Option.some.inj (row.running.symm.trans found)
      obtain ⟨_, y, lookup, _, _, _, _, frames⟩ := row.ready
      obtain rfl := Option.some.inj (row.running.symm.trans lookup)
      obtain rfl := (List.cons.inj (frames.symm.trans stack)).1
      have same := row.row.symm.trans ret
      exact (other out (RowResult.ok.inj same).2.2).elim
    obtain ⟨above, k, shape, act, _⟩ := atM.parts found
    have len := congrArg List.length (stack.symm.trans shape)
    simp only [List.length_cons, List.length_append] at len
    have empty : above = [] := List.length_eq_zero_iff.mp (by omega)
    subst above
    have eq : g = k := (List.cons.inj (stack.symm.trans shape)).1
    subst k
    have ready := ClauseReads.ready_of_running (c := R.started src start received) (env := env)
      (m := m) (st := st) (s := W.call.strand) (f := g)
      ⟨prev.reaches, Settled.live_of_step step, found, pending, mode, _, stack⟩
    exact (row.last m before priorM between.length_le g
      ((Others.read_ready prev.toLandsAt ready).trans act) ready).elim

theorem support_waiting {base c : Place} {j : Nat} {b : R.BodyTy} {first atEnd : Machine SourcePt}
    (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → Direct (R.started src start received) env k)
    (origin : ObservationOrigin W first made base) (h : SupportWindow W c j b)
    (fixed : ∀ x, c.root ≠ .constant x)
    (addr : RowEdit.addressTy (R.cells src) first.store
      ((w.realized src env start received).rootTy W.below first.store) c = some b)
    {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place} {next : SourcePt}
    {v : Held} {values : List Held}
    (row : CallRow R src prior W.call.strand W.call.act made earlier f strand store events
      (.host fn args true dest writes next))
    (wrote : HostWrote (now :: prior) W.call.strand made earlier f strand store events
      fn args true dest writes next v values atEnd) :
    ownedAt atEnd.store (c.below [j]) = ownedAt made.store (c.below [j]) := by
  simp only [HostWrote, ↓reduceIte, List.tail_cons] at wrote
  obtain ⟨before, later, _, _, sub, lt, _⟩ := wrote
  have within : (made :: earlier) <:+ (atEnd :: before :: later) := by
    apply List.suffix_of_suffix_length_le row.before sub
    simp only [List.length_cons]
    omega
  have atCall := lands.earlier ex row.before
  have last := lands.earlier ex sub
  have longer : (before :: later).length + 1 < (now :: prior).length := by
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega
  obtain ⟨_, _, _, step⟩ := next_machine _ atEnd _ ex (sub.trans (List.suffix_cons _ _)) longer
  have live := Settled.live_of_step step
  obtain ⟨_, _, initial, here⟩ := origin.running
  have during := (origin.during.steps initial.1 origin.path atCall.source (fun _ => row.ready.1)).1
  have segment := until_next_row lands ex direct during row (fun _ eq => by cases eq) _ _ sub within
  have total := append_path origin.path segment
  have a := h.from_entry origin.during initial here origin.chosen fixed origin.path atCall.source (fun _ => row.ready.1) addr
  have z := h.from_entry origin.during initial here origin.chosen fixed total last.source (fun _ => live) addr
  exact z.2.trans a.2.symm

end Kernel.ReferentVersions
