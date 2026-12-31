import Fixtures.ArgumentPaths
import Fixtures.CallPlaces
import Whitefoot.CallProof.RowComposes

/-!
# A host call that writes where its caller was passed

`main` holds `x`, whose fields are `value` and `count`, and calls
`upd(p: &x) writes(p.count), writes(p.value)`, whose body is the update
`p^.count = tick(&p^.value)`, `tick` a host function that writes its argument.
The result's place and the one the host writes are both `main`'s [OP-12,
HOST-3].

The premises of `writtenBackCovered` are proved of the one program, and the
theorem is applied at the step of its run that makes the host call: each of the
two places lies under a write entry of `upd`'s declared row.
-/

namespace Probe.HostWritesPassed

open Kernel Probe.Calls Probe.Dedup Probe.CallPlaces

/-- `upd`'s host call: the places of `p^.count` and `p^.value`, from the
referent it reads. -/
def tickRow (a : ActId) : Row Pt :=
  .read (v a (entryName "p")) fun h =>
    match h with
    | .ref q _ =>
      .finish (.host "tick" [] false (q.below [nameIx "count"]) [q.below [nameIx "value"]] (1, 1))
    | _ => .outside "p holds no reference"

def tickCode : Rows := Rows.ofFns [
  [ fun a => .write (v a "x") (.owned (Owned.agg false 0 (Parts.ofList [some (u8 0), some (u8 0)])))
      (.finish (.goto (0, 1))),
    fun a => .finish (.call (1, 0) [("p", .ref (v a "x")), (entryName "p", .ref (v a "x"))] [] (0, 2)),
    fun a => exitWith ((v a "x").below [nameIx "count"]) ],
  [ tickRow, fun _ => .finish (.ret []) ]
]

/-- The host's outcome is 9, and it writes 10. -/
def tickEnv : Env :=
  { inputs := { hostOutcome := fun _ _ => .owned (u8 9), hostWrites := fun _ _ => [.owned (u8 10)] } }

def updSite : CallSite := { callee := "upd", args := [.ref [loc "x"]] }
def valueOfP : CodePath := ⟨.refParam "p", [.field "value"]⟩
def tickSite : CallSite := { callee := "tick", args := [.ref [valueOfP]] }

def mainT : Fn FTy Clause :=
  { name := "main", boundary := bnd [] [] (waits := true) (results := [.u8]),
    body := some (bodyOf [.other, .call updSite 0, callOf "exit_now"]) }
def updBody : BodyView FTy :=
  { bodyOf [.call tickSite 1, .ret []] with contributes := fun i => if i = 0 then [countOfP] else [] }
def updT : Fn FTy Clause :=
  { name := "upd", boundary := bnd [refP "p"] [ent .writes "p" [.field "count"], ent .writes "p" [.field "value"]],
    body := some updBody }
def tickT : Fn FTy Clause :=
  { name := "tick", boundary := bnd [refP "out"] [ent .writes "out" []] (results := [.u8]), body := none,
    host := true }
def progT : Prog FTy Clause := [mainT, updT, tickT, exitFn]
def layoutT : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((1, 0), "upd", 0), ((1, 1), "upd", 1)]
def realT : Realization FTy Pt :=
  realOf layoutT fun n => if n = "main" then some (0, 0) else if n = "upd" then some (1, 0) else none

-- The host's outcome and what it writes land in `x`.
#guard exitOf (run tickCode tickEnv) == some 9
#guard ["value", "count"].map (fun f => intAt (run tickCode tickEnv) ((v ([], 0) "x").below [nameIx f])) ==
  [some 10, some 9]

theorem fnT_main : progT.fn? "main" = some mainT := by
  first | rfl | (simp [Prog.fn?, List.find?, progT, mainT, updT, tickT, exitFn, hostFn]; done)
theorem fnT_upd : progT.fn? "upd" = some updT := by
  first | rfl | (simp [Prog.fn?, List.find?, progT, mainT, updT, tickT, exitFn, hostFn]; done)
theorem fnT_tick : progT.fn? "tick" = some tickT := by
  first | rfl | (simp [Prog.fn?, List.find?, progT, mainT, updT, tickT, exitFn, hostFn]; done)
theorem fnT_exit : progT.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progT, mainT, updT, tickT, exitFn, hostFn]; done)

/-! ## The premises -/

theorem tick_accepted : Accepted progT realT.states := by
  have all : (progT.all fun f => (fnCheck progT (realT.states f.name) f).isNone) = true := by decide +kernel
  intro f hf
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all f hf)

theorem tick_paths : writtenPathsResolve progT realT.states = true := by decide +kernel

theorem tick_projection : ProjectionAgrees progT realT :=
  ArgumentPathCases.trivialProjection (by decide +kernel) realT

/-- No path of the program holds a loop-header summary. -/
theorem tick_targets (m : Machine Pt) : CoverTargetsStoredAt tickCode tickEnv progT realT m := by
  intro _ _ _ _ _ _ _ _ l _ _ _ _ _ _ _
  cases l <;> rfl

theorem tick_subst :
    (tickT.boundary.substRow tickSite.args).map (·.access) = [⟨true, valueOfP⟩] := by
  first | decide | rfl

/-- The host call at `upd`'s node 0 names the places of its paths. -/
theorem tick_step {m : Machine Pt} {s : StrandId} {st : Strand Pt} {fr : Frame Pt} {store : Store}
    {evs : List RowEvent} {ctl : Control Pt} (hrun : RunningFrame tickCode tickEnv m s st fr)
    (hx : execRow st.reach (Code.rowAt tickCode (1, 0) fr.act) m.store [] = .ok store evs ctl) :
    CallControlRealized progT (realT.placesAt m fr "upd" 0) fr.act (.call tickSite 1) [countOfP] ctl := by
  have hred : st.reach.redirect = [] :=
    noCopies_of_run (n := 16) (by decide +kernel) (by decide +kernel) hrun.1 hrun.2.2.1
  obtain ⟨h, _, hg, hx⟩ := exec_read hred hx
  cases h with
  | owned o => exact (exec_outside hx).elim
  | range b es => exact (exec_outside hx).elim
  | ref q =>
    obtain rfl := exec_finish hx
    show ResultsTo (realT.placesAt m fr "upd" 0) fr.act [countOfP] [q.below [nameIx "count"]] ∧
      ∀ g, progT.fn? "tick" = some g → [q.below [nameIx "value"]] =
        hostWritePlaces (realT.placesAt m fr "upd" 0) ((g.boundary.substRow tickSite.args).map (·.access))
    refine ⟨resultsTo_one ?_, fun g hg' => ?_⟩
    · show _ ∈ (overlapAt []).places (fun _ => 0) m.store fr.act (fun _ => none) ⟨.refParam "p", [.field "count"]⟩
      rw [places_field _ _ _ _ hg]
      exact List.mem_singleton_self _
    · rw [fnT_tick] at hg'
      cases hg'
      rw [tick_subst, hostWritePlaces_one]
      show _ = (overlapAt []).places (fun _ => 0) m.store fr.act (fun _ => none) ⟨.refParam "p", [.field "value"]⟩
      rw [places_field _ _ _ _ hg]

theorem tick_realized : RealizesCalls tickCode tickEnv progT realT := by
  refine realizesCalls_of tickCode tickEnv progT realT layoutT (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_by_site tickCode tickEnv progT realT layoutT (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnT_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact site_at fnT_main rfl fun act => node_source (by decide) (by decide) rfl fnT_upd rfl
      (RowEnds.finish _ (sourceCallEnds_call realT _ _ (1, 0)
        [("p", .ref (v act "x")), (entryName "p", .ref (v act "x"))] [] (0, 2) rfl rfl rfl))
  · exact site_at fnT_main rfl fun _ => node_host (by decide) (by decide) rfl fnT_exit rfl (exitWith_ends _)
  · exact site_at fnT_upd rfl fun _ => node_host (by decide) (by decide) rfl fnT_tick rfl
      (RowEnds.read _ _ fun h => by
        cases h with
        | ref q => exact RowEnds.finish _ (Or.inl ⟨_, _, _, _, rfl⟩)
        | owned o => exact RowEnds.outside _ (by unfold L6Stuck; decide)
        | range b es => exact RowEnds.outside _ (by unfold L6Stuck; decide))
  · exact site_at fnT_upd rfl fun _ => node_ret (by decide) (by decide) rfl (fun k => k []) retAll rfl
      (fun _ => ReachesWith.here [] rfl) (fun rs _ => Or.inl (returnsHeld_retAll rs))
  · exact dest_site fnT_main rfl (dest_rows fun _ _ => RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact dest_site fnT_main rfl fun _ _ _ _ _ _ _ _ hx => by
      obtain rfl := exec_finish hx
      exact And.intro (resultsTo_nil fun _ hd => by cases hd) (refArgs_one rfl fnT_upd rfl rfl)
  · exact dest_site fnT_main rfl (dest_rows fun _ _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ dest_end)
  · exact dest_site fnT_upd rfl fun _ _ _ _ _ _ _ hrun hx => tick_step hrun hx
  · exact dest_site fnT_upd rfl (dest_rows fun _ _ => RowEnds.finish _ (by exact trivial))

/-! ## The theorem at the host call -/

/-- `x.count`, where the outcome goes, and `x.value`, where the host writes. -/
def tickWrites : List Place := ["count", "value"].map fun f => (v ([], 0) "x").below [nameIx f]

/-- Whether the root context is at `upd`'s host call, which writes
`tickWrites`. -/
def atTick (m : Machine Pt) : Bool :=
  match m.strand? [] with
  | some st =>
    m.ended.isNone && st.pending.isEmpty &&
      (match st.mode with
       | .run => true
       | _ => false) &&
      match st.frames with
      | fr :: _ =>
        decide (fr.point = (1, 0)) && decide (fr.act ≠ ([], 0)) &&
          match execRow st.reach (Code.rowAt tickCode fr.point fr.act) m.store [] with
          | .ok _ _ ctl => decide (ctl.callWrites = tickWrites)
          | .stuck _ => false
      | [] => false
  | none => false

theorem atTick_running {m : Machine Pt} (reached : Reaches tickCode tickEnv (Machine.start tickCode) m)
    (h : atTick m = true) : ∃ st fr store evs ctl, RunningFrame tickCode tickEnv m [] st fr ∧ fr.point = (1, 0) ∧
      fr.act ≠ ([], 0) ∧ execRow st.reach (Code.rowAt tickCode fr.point fr.act) m.store [] = .ok store evs ctl ∧
      ctl.callWrites = tickWrites := by
  unfold atTick at h
  split at h
  · rename_i st strand
    obtain ⟨h, inFrame⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, mode⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ended, pending⟩ := Bool.and_eq_true_iff.mp h
    split at mode
    · rename_i running
      split at inFrame
      · rename_i fr rest frames
        obtain ⟨here, wrote⟩ := Bool.and_eq_true_iff.mp inFrame
        obtain ⟨point, act⟩ := Bool.and_eq_true_iff.mp here
        split at wrote
        · rename_i store evs ctl result
          exact ⟨st, fr, store, evs, ctl, ⟨reached, Option.isNone_iff_eq_none.mp ended, strand,
            List.isEmpty_iff.mp pending, running, rest, frames⟩, of_decide_eq_true point, of_decide_eq_true act,
            result, of_decide_eq_true wrote⟩
        · cases wrote
      · cases inFrame
    · cases mode
  · cases h

/-- The run reaches the host call, and each place it writes lies under a place a
write entry of `upd`'s row names there. -/
theorem tick_declared : ∃ m st fr store evs ctl, RunningFrame tickCode tickEnv m [] st fr ∧
    realT.site fr.point = some ("upd", 0) ∧
    execRow st.reach (Code.rowAt tickCode fr.point fr.act) m.store [] = .ok store evs ctl ∧
    ctl.callWrites = tickWrites ∧ ∀ d ∈ ctl.callWrites, ∃ e ∈ updT.boundary.row, e.cat = .writes ∧
      ∃ q ∈ realT.placesAt m fr "upd" 0 ⟨.refParam e.root, e.steps⟩, q.covers d = true := by
  obtain ⟨st, fr, store, evs, ctl, run, point, act, result, wrote⟩ :=
    atTick_running (nthRoot_le tickCode tickEnv (Nat.zero_le 2)) (by decide +kernel)
  have site : realT.site fr.point = some ("upd", 0) := by rw [point]; rfl
  refine ⟨_, st, fr, store, evs, ctl, run, site, result, wrote, fun d hd => ?_⟩
  have passed : PassedIn (realT.states "upd" 0).openedNames (nthRoot tickCode tickEnv 2).store fr.act d := by
    rw [wrote] at hd
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hd
    exact Or.inl ⟨([], 0), "x", rfl, act.symm⟩
  obtain ⟨e, member, write, cuts⟩ :=
    CallProof.writtenBackCovered tick_accepted tick_realized tick_paths tick_projection (tick_targets _) [] st fr "upd" 0 updT updBody
      store evs ctl run site fnT_upd rfl result d hd passed
  obtain ⟨w, hw, cat, states⟩ := ViewsProof.entry_of_cuts tick_accepted fnT_upd rfl member
    (holds := fun p => ∃ q ∈ realT.placesAt (nthRoot tickCode tickEnv 2) fr "upd" 0 p, q.covers d = true) cuts
  exact ⟨w, hw, cat write, states⟩

#print axioms tick_declared
#print axioms CallProof.writtenBackCovered
#print axioms CallProof.callRowComposes

end Probe.HostWritesPassed
