import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.OwnWriteApart
import Whitefoot.DescribeProof.ReferentVersions.SourceRows

/-!
# The ownership row of a running frame (#2199)

The source node gives the entries for the state's written regions. The
machine gives their separation and the saved arguments they are read from.
-/

namespace Kernel.ReferentVersions

open StateProof DescribeProof DescribeProof.OwnWriteApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat}
  {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}

/-- The two source views have the same row at the node of a ready frame, and
the frame keeps the places of different parameters' entries apart. -/
theorem frame_rows (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (node : NodeRow R w src m f i j body fn b n o) :
    ParameterWritesApart m.store body f.act ∧
      (letI := R.bodyTypes src; o.sameRow fn.boundary.row body.row = true) := by
  letI := R.bodyTypes src
  obtain ⟨live, st, found, _, pend, mode, rest, frames⟩ := ready
  have running : RunningFrame (R.started src start received) env m s st f :=
    ⟨reach, live, found, pend, mode, rest, frames⟩
  obtain ⟨i', j', body', a, _, point, code, state, inBody⟩ :=
    stateAt_running (R := w.realized src env start received) (codeRealizes h.accepts h.ownership free) running
  have atNode : w.nodeOf f.point = some (i', j') := point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (node.node.symm.trans atNode))
  have atBody : (R.bodies src)[i]? = some body' := code
  obtain rfl := Option.some.inj (node.code.symm.trans atBody)
  constructor
  · exact .of_frame (SharesKept.agrees_top (Others.owned_reached h free reach).2.agree running frames point code state).1
  · obtain ⟨atFn, _, rfl, rfl⟩ := ViewsProof.viewAt_some node.view
    have here := ViewsProof.functionsAll_at (ViewsProof.clauses h.ownership.views.agree.program).rows node.code atFn
    exact List.all_eq_true.mp here j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp inBody).1)

/-- The state part needs a source node and a listed transfer, but no machine
standing at that point. -/
theorem selected_at (h : DescribePremises w permits src env start received) {pt : SourcePt}
    (node : w.nodeOf.node pt = some (i, j)) (code : (R.bodies src)[i]? = some body)
    (view : viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, b, n, o))
    (same : letI := R.bodyTypes src; o.sameRow fn.boundary.row body.row = true)
    {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (SPt.of pt, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) :
    RowsSelected (R.setting src) (st.applyAll pre) body.row := by
  letI := R.bodyTypes src
  intro r d ver ty formal root type row member _ _ _ held eval
  obtain ⟨_, _, region⟩ := h.regions _ st pre post listed pt rfl i j node body fn b n o code view r ver d ty
    (StateProof.mem_of_lookup _ root) formal type (h.ends _ st pre post listed r d formal)
  exact listed_entry same region held member eval

/-- At every cut of a running row, for its own writes and for those a call
of the row makes. -/
theorem frame_cut (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) {acts : List (Act (R.setting src))} {st : State (R.setting src)}
    {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f acts st a held)
    {v : SValuation} (cover : CoversUnder (R.setting src) st a v) (rooted : st.formalsRooted = true)
    (versions : ∀ r d, st.formal? r = some d → ∃ ver, st.rootVer r = some ver) :
    CutRows st a m.store body f.act ∧ ReachedRows st a body ∧ ParameterWritesApart m.store body f.act := by
  obtain ⟨apart, same⟩ := frame_rows K.premises free reach ready K.node
  have selected : RowsSelected (R.setting src) st body.row := by
    obtain ⟨first, _, before, after, _, listed, rfl, _, _⟩ := on
    rw [List.append_assoc] at listed
    exact selected_at K.premises K.node.node K.node.code K.node.view same listed
  have saved : ∀ r d, st.formal? r = some d →
      m.store.root? (.binding f.act (entryName d.parameter)) = a.capture d := by
    intro r d formal
    obtain ⟨ver, root⟩ := versions r d formal
    have mem := StateProof.mem_of_lookup _ root
    obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, ver) mem
    dsimp only at agree
    unfold RootAgreement at agree
    rw [formal] at agree
    obtain ⟨c, _, parts⟩ := Iterations.formalParts_of K.premises.laws agree
    have cap := (CallWrites.formal_frame cover rooted mem formal parts).1
    exact (K.reach.entered acts st a held on r d c formal cap).trans cap.symm
  obtain ⟨rows, reached⟩ := selected.at_cut K.premises.laws cover rooted saved
  exact ⟨rows, reached, apart⟩

end Kernel.ReferentVersions
