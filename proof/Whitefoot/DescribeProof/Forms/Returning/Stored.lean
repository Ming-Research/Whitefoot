module

public import Whitefoot.DescribeProof.Forms.Returning.Several
public import Whitefoot.DescribeProof.Others
public import Whitefoot.OwnProofs.ReferenceNames

/-!
# Reference names in a completed return row (#2124)

The row's own node identifies its body. A reference in a result slot
would need a reference declaration there, since the slot cannot be an
entry copy, and `DescribePremises.returnSlots` excludes the declaration. This
applies also when the result was a range.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof ReferenceNames

private theorem ret_ne_entry (pos : SPos) (i : Nat) (y : String) :
    hiddenName s!"ret{i}" pos ≠ entryName y := by
  intro eq
  have chars := congrArg String.toList eq
  change ((("#" ++ s!"ret{i}") ++ "@") ++ toString pos).toList = ("$in" ++ y).toList at chars
  simp only [String.toList_append, show "#".toList = ['#'] by decide,
    show "$in".toList = ['$', 'i', 'n'] by decide, List.cons_append] at chars
  cases chars

private theorem named_result {Ty : Type} {b : Body Ty} {u : Store} {a : ActId} {pos : SPos}
    {i : Nat} {v : Held} (names : Names u a b) (got : u.get? (returnedSlot a pos i) = some v)
    (own : ∀ t, b.decl? (hiddenName s!"ret{i}" pos) ≠ some (t, .ref)) :
    ∃ w, v = .owned w := by
  cases ht : v.targets with
  | none =>
    cases v with
    | owned w => exact ⟨w, rfl⟩
    | ref => cases ht
    | range => cases ht
  | some ts =>
    obtain ⟨r, sel⟩ := selects_some ht
    have root : u.root? (.binding a (hiddenName s!"ret{i}" pos)) = some v :=
      (Store.get?_root _ _).symm.trans got
    rcases names _ r ⟨v, ts, root, ht, .inl sel⟩ with ⟨t, decl⟩ | ⟨y, _, eq⟩
    · exact (own t decl).elim
    · exact (ret_ne_entry pos i y.1 eq).elim

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem completed_names {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent} {ctl : Control P}
    (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) :
    ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ Names u f.act b := by
  have ready := FrameSteps.ready (nameTracking R) reach run.2.1 (List.mem_of_find?_eq_some run.2.2.1)
  obtain ⟨rest, frames⟩ := run.2.2.2.2.2
  simp only [FrameSteps.Ready, run.2.2.2.2.1, frames, FrameSteps.Stack] at ready
  have input : NamesAt R m.store f := ready.1.2.2
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, _, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  let d : RowWhole C P Ty := StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := es, ctl, runs := reach.bare, running := run, point, body
      atNode := hn, state := Realized.stateAt_of body hi
      out := SeqRun.outAt_of (R := R) body (pass.atNode lt).after, result := res }
  exact ⟨fn, j, b, point, body, ordinary_names d (input fn j b point body)⟩

theorem Here.stored_results {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
    {inputs : SValuation → Prop}
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    StoredResults R src m f strand fn f.point.pos := by
  letI := R.bodyTypes src
  intro u events ctl ran many i lt v got
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := here.ready
  obtain rfl := Option.some.inj (here.at_.symm.trans found)
  have run : RunningFrame (R.started src start received) env m s strand f :=
    ⟨reach, live, here.at_, pending, mode, rest, stack⟩
  obtain ⟨k, j, b, point, body, names⟩ := completed_names (h.runsAt free reach).source
    (Realized.run_running.mpr run)
    (u := u) (es := events) (ctl := ctl) ran
  rw [here.own] at got
  exact named_result names got (h.returnSlots fn here.mem f.point k j b here.named point body many i lt)

end Kernel.FormsProof
