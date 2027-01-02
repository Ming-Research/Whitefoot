module

public import Whitefoot.DescribeProof.ReferentVersions.RunSupport
public import Whitefoot.DescribeProof.ReferentVersions.HeaderRows
public import Whitefoot.DescribeProof.ReferentVersions.ArgumentCuts
public import Whitefoot.DescribeProof.ReferentVersions.Unwritten
public import Whitefoot.ViewsProof.Typed

/-!
# Write entries for the headers and the calls of a function (#2272)

A loop's header that lists the referent of a parameter, and a call with an entry
that can write under the parameter, have a write entry of the function's row for
it. Neither needs a place to be written: a call whose entry selects an empty run
writes nothing, and still has the entry in the row, since chapter 9 lists what a
call contributes by the paths of its arguments.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.Growing DescribeProof DescribeProof.FormalsApart

/-! ## The steps of a target -/

section Steps

variable {σ : StateSetting}

private theorem flat_some {α β : Type} {l : List α} {f : α → List β} (some_ : l = [] → False)
    (each : ∀ a, ∃ x, x ∈ f a) : ∃ x, x ∈ l.flatMap f := by
  cases l with
  | nil => exact absurd rfl some_
  | cons a l =>
    obtain ⟨x, mem⟩ := each a
    exact ⟨x, List.mem_flatMap.2 ⟨a, List.mem_cons_self, mem⟩⟩

/-- A state gives the steps of what a capture selects in one way at least. -/
theorem capture_steps (st : State σ) : ∀ (n : Nat) (t : RefTarget), ∃ x, x ∈ st.captureSteps n t
  | 0, _ => ⟨none, by unfold State.captureSteps; exact List.mem_cons_self⟩
  | n + 1, t => by
    have more : ∀ (steps : List RStep) (u : RefTarget),
        ∃ x, x ∈ (st.captureSteps n u).map (Option.map (· ++ steps)) := by
      intro steps u
      obtain ⟨x, mem⟩ := capture_steps st n u
      exact ⟨_, List.mem_map.2 ⟨x, mem, rfl⟩⟩
    unfold State.captureSteps
    dsimp only
    split
    all_goals first
      | exact ⟨_, List.mem_cons_self⟩
      | (split
         · exact ⟨_, List.mem_cons_self⟩
         · exact flat_some (by assumption) (more _))

theorem target_steps (st : State σ) (t : RefTarget) (path : SPath) : ∃ x, x ∈ st.targetSteps t path := by
  obtain ⟨x, mem⟩ := capture_steps st (st.nodes.length + 1) t
  exact ⟨_, List.mem_map.2 ⟨x, mem, rfl⟩⟩

/-- Each target of an entry a call writes contributes a path of its parameter,
whether the entry selects a place there or none. -/
theorem write_contributed {st : State σ} {info : CallInfo σ} {contributed : List CodePath}
    (listed : info.writesListed st contributed = true) {e : String × RowRegion}
    (mem : e ∈ callWrites σ info st.canon) {t : RefTarget} (target : t ∈ st.targetsOf st.nodes.length e.1)
    {d : FormalReads} (formal : st.formal? t.root = some d) :
    ∃ p ∈ contributed, p.root = .refParam d.parameter := by
  obtain ⟨ref, row⟩ := e
  unfold CallInfo.writesListed at listed
  have here := List.all_eq_true.1 listed (ref, row) mem
  dsimp only at here
  have each := List.all_eq_true.1 here t target
  rw [formal] at each
  dsimp only at each
  cases code : row.code with
  | none =>
    rw [code, Option.any_none] at each
    cases each
  | some steps =>
    rw [code, Option.any_some] at each
    obtain ⟨⟨known, whole⟩, there⟩ := target_steps st t []
    have one := List.all_eq_true.1 each _ there
    dsimp only at one
    obtain ⟨p, member, both⟩ := List.any_eq_true.1 one
    exact ⟨p, member, eq_of_beq (Bool.and_eq_true_iff.1 both).1⟩

end Steps

/-! ## The function's row -/

section Rows

variable {T K : Type}

/-- A path a node contributes to the written ones is under a write entry of its
function's row. -/
theorem contributed_entry {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap} {fn j n : Nat}
    {caller : Fn T K} {b : BodyView T} {o : OverlapAt T}
    (view : viewAt prog states vm fn j = some (caller, b, n, o)) (eff : eff2Check prog caller.boundary b = none)
    (bound : n < b.nodes.length) {p : CodePath} (mem : p ∈ contributedPaths prog states vm fn j) {x : String}
    (root : p.root = .refParam x) : ∃ e ∈ caller.boundary.row, e.cat = .writes ∧ e.root = x := by
  unfold contributedPaths at mem
  rw [view] at mem
  dsimp only at mem
  obtain ⟨y, listed, rfl⟩ := List.mem_map.1 mem
  obtain ⟨contributes, writes⟩ := List.mem_filter.1 listed
  obtain ⟨z, hz, same, cuts⟩ := ViewsProof.exhibited_cut (self := caller.boundary) bound contributes root
  obtain ⟨e, he, cat, len, place⟩ := ViewsProof.entry_states eff hz
  obtain ⟨_, cut⟩ := cuts e.steps.length len
  have at_ : SRoot.refParam e.root = y.path.root := congrArg CodePath.root (place.symm.trans cut)
  exact ⟨e, he, cat (same.trans writes), SRoot.refParam.inj (at_.trans root)⟩

/-- The two views have the same write entries, by parameter. -/
theorem same_entry [DecidableEq T] {o : OverlapAt T} {row : EffRow} {entries : List RowEntry}
    (same : o.sameRow row entries = true) {e : Entry} (mem : e ∈ row) (write : e.cat = .writes) :
    ∃ x ∈ entries, x.cat = .writes ∧ x.path.param = e.root := by
  unfold OverlapAt.sameRow at same
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).1 e mem
  obtain ⟨x, hx, entry⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp one).1
  unfold OverlapAt.sameEntry at entry
  simp only [Bool.and_eq_true, beq_iff_eq] at entry
  obtain ⟨⟨cats, param⟩, _⟩ := entry
  rw [write, beq_self_eq_true] at cats
  exact ⟨x, hx, beq_iff_eq.mp cats, param⟩

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
  {g : SourceFn} {body : Body R.BodyTy}

/-- The row of a function has a write entry for each parameter whose referent a
header of the function lists. -/
theorem FnRow.header_written_of_regions (row : FnRow R w src g body)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    (hg : g ∈ (R.source src).fns) {q e : SPt} {eacts : List (Act (R.setting src))} {hd : HeaderInfo}
    {est : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e eacts hd)
    (name : q.fn = g.name) (nameE : e.fn = g.name)
    (listed : (e, some est, eacts) ∈ (R.symbolic src).transfers (R.derives src))
    {a : ArrivalAt (R.setting src)} {v : SValuation} (cover : CoversUnder (R.setting src) (est.applyAll eacts) a v)
    {r : String} {d : FormalReads} (formal : (est.applyAll eacts).formal? r = some d)
    (root : ((est.applyAll eacts).rootVer r).isSome = true) (mem : r ∈ hd.overlayRoots) :
    ¬ Unwritten body.row d := by
  have whole : (e, some est, eacts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact listed
  obtain ⟨wf, known⟩ := known_along_source accepts reads laws hg whole nameE
  have found := formal
  rw [KnownReferents.formal_known wf, known] at found
  obtain ⟨sig, atSig, fnName, _⟩ := reads.entry g hg
  have formedSig := EntryRows.entry_formed accepts reads hg atSig
  have names := KnownReferents.known_param reads hg atSig formedSig _ (StateProof.mem_of_lookup _ found)
  have here : knownOf R src g = (entryRoots (R.setting src) sig).known :=
    (KnownReferents.source_entry reads hg atSig).known
  rw [here] at found
  obtain ⟨x, _, _, _, _, rfl⟩ := EntryArguments.known_param formedSig (StateProof.mem_of_lookup _ found)
  have isRoot : r = referentName x := names.2
  subst isRoot
  obtain ⟨region, rowMem⟩ := HeaderRows.overlay_row reads into hg name names.1 mem
  have written : region ∈ (formalReads (R.setting src) sig x).writes := by
    rw [← fnName] at rowMem
    have own : (x, region) ∈ (R.setting src).rowWrites sig.fn := rowMem
    exact List.mem_filterMap.mpr ⟨(x, region), own, by simp⟩
  obtain ⟨ver, version⟩ := Option.isSome_iff_exists.mp root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 _ (StateProof.mem_of_lookup _ version)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agree
  obtain ⟨entry, there, cat, param, _⟩ :=
    row.selected_of_regions accepts reads laws ends entries hg whole nameE _ _ _ _ formal version parts.verTy region
      written _ _ c parts.held (fun _ => none)
  exact fun clear => clear entry there cat param

/-- Each parameter an entry of a call the activation made can write under has a
write entry of the function's row. -/
def CallRowsListed (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (history : List (Machine SourcePt)) : Prop :=
  ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn → ∀ q a1 args a2,
    R.CallEnded src s id ms p q a a1 args a2 →
    ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ∀ e ∈ callWrites (R.setting src) info (st.applyAll pre).canon,
    ∀ t ∈ (st.applyAll pre).targetsOf (st.applyAll pre).nodes.length e.1, ∀ d,
      (st.applyAll pre).formal? t.root = some d → ¬ Unwritten row d

/-- The row of a function has a write entry for each parameter an entry of a call
can write under, where the frame that makes the call stands at a node of chapter 7. Chapters
7 and 9 and the source give it; no state of the machine is read. -/
theorem FnRow.call_listed (row : FnRow R w src g body) (accepts : R.Accepts src)
    (views : letI := R.bodyTypes src
      ViewsAgree (R.cells src) (R.answers src) (R.bodies src) (R.functions src) (R.nodeStates src) w.views)
    (callees : CalleesNamed w src)
    (listed : CallWritesListed ((R.symbolic src).calls (R.derives src)) w.nodeOf.node
      (contributedPaths (R.functions src) (R.nodeStates src) w.views))
    (hg : g ∈ (R.source src).fns) {p q : SPt} (name : p.fn = g.name) {pt : SourcePt} (point : SPt.of pt = p)
    {i' j' : Nat} (node : w.nodeOf.node pt = some (i', j')) {code : Body R.BodyTy} {at' : Node R.BodyTy}
    (hb : (R.bodies src)[i']? = some code) (hn : code.nodes[j']? = some at') {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some st)
    {e : String × RowRegion} (mem : e ∈ callWrites (R.setting src) info (st.applyAll pre).canon) {t : RefTarget}
    (target : t ∈ (st.applyAll pre).targetsOf (st.applyAll pre).nodes.length e.1) {d : FormalReads}
    (formal : (st.applyAll pre).formal? t.root = some d) : ¬ Unwritten body.row d := by
  letI := R.bodyTypes src
  have cl := ViewsProof.clauses views.program
  obtain ⟨fn', b', hf, hv, _⟩ := ViewsProof.view_exists cl.functions cl.numbered hb hn
  have view : viewAt (R.functions src) (R.nodeStates src) w.views i' j' =
      some (fn', b', w.views.node i' j', R.nodeStates src (w.views.name i') (w.views.node i' j')) := by
    unfold viewAt
    rw [hf, Option.bind_some, hv]
    rfl
  have eff := (ViewsProof.accepted_function accepts.calls (ViewsProof.fn_name hf).1 hv).2.2
  obtain ⟨path, contributed, root⟩ := write_contributed
    (listed p _ info (continuation_listed into state) pt point i' j' node) mem target formal
  obtain ⟨x, hx, cat, param⟩ := contributed_entry view eff (ViewsProof.node_at views hb hn view).bound contributed root
  obtain ⟨i, j, fn, b, n, o, nodeE, _, viewE, same⟩ := row
  have atEntry : g.name = w.views.name i :=
    (callees.functions (entryOf g) i j nodeE).source g hg (Formed.entry_point g).1
  have atCall : g.name = w.views.name i' :=
    (callees.functions pt i' j' node).source g hg ((congrArg SPt.fn point).trans name)
  have one : fn' = fn := by
    have second := (ViewsProof.viewAt_some viewE).1
    rw [← atCall] at hf
    rw [← atEntry] at second
    exact Option.some.inj (hf.symm.trans second)
  subst one
  obtain ⟨entry, there, write, named⟩ := same_entry same hx cat
  exact fun clear => clear entry there write (named.trans param)

/-- The row of a function has a write entry for each parameter an entry of a call
its activation made can write under, also where the entry selects no place. -/
theorem FnRow.call_written (row : FnRow R w src g body) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (hg : g ∈ (R.source src).fns) {ms : List (Machine SourcePt)} (within : ms <:+ m :: prior) {p q : SPt}
    (name : p.fn = g.name) {a a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (ended : R.CallEnded src s act ms p q a a1 args a2) {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some st)
    {e : String × RowRegion} (mem : e ∈ callWrites (R.setting src) info (st.applyAll pre).canon) {t : RefTarget}
    (target : t ∈ (st.applyAll pre).targetsOf (st.applyAll pre).nodes.length e.1) {d : FormalReads}
    (formal : (st.applyAll pre).formal? t.root = some d) : ¬ Unwritten body.row d := by
  letI := R.bodyTypes src
  obtain ⟨now, before, made, earlier, f, _, _, _, _, _, _, sub, called, point, _⟩ := ended
  have so' := so_at so (called.before.trans ((List.suffix_cons _ _).trans (sub.trans within)))
  have runs := h.runsAt free (newest_reached so'.execution)
  obtain ⟨live, strand, found, _, pend, mode, rest⟩ := called.ready
  have running : RunningFrame (R.started src start received) env made s strand f :=
    ⟨runs.reaches, live, found, pend, mode, rest⟩
  obtain ⟨i', j', code, _, node, at_, hb, _, hn⟩ :=
    stateAt_running (R := (w.realized src env start received).run) runs.source.1
      (Realized.run_running.mpr running) (fun _ => .inr ⟨trivial, rfl⟩)
  exact row.call_listed h.accepts h.ownership.views.agree h.static.callees h.static.callWrites hg name point
    at_ hb hn into state mem target formal

end Rows

end Kernel.ReferentVersions
