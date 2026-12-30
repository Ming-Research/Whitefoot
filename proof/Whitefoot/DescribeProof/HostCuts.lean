import Whitefoot.DescribeProof.ReferentVersions.ArgumentCuts
import Whitefoot.DescribeProof.Returns.FormalWrites
import Whitefoot.DescribeProof.CallWriteApart

/-! # Caller versions at host argument evaluation -/

namespace Kernel.DescribeProof.HostCalls

open StateProof ReferentVersions

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {earlier : List (Machine SourcePt)}
  {s : StrandId} {made : Machine SourcePt} {g : Frame SourcePt}

/-- Even a saved target or a capture with no matching parent contributes
a prefix. An empty physical range does not erase that prefix. -/
theorem capture_step {σ : StateSetting} (st : State σ) (n : Nat) (t : RefTarget) :
    ∃ x, x ∈ st.captureSteps n t := by
  induction n generalizing t with
  | zero => exact ⟨none, List.mem_cons_self⟩
  | succ n ih =>
    have below (xs : List RefTarget) (steps : List RStep) :
        ∃ x : Option (List RStep), x ∈ (match xs with
          | [] => [none]
          | us => us.flatMap fun u => (st.captureSteps n u).map (fun path => Option.map (· ++ steps) path)) := by
      cases xs with
      | nil => exact ⟨none, List.mem_cons_self⟩
      | cons u us =>
        obtain ⟨x, hx⟩ := ih u
        exact ⟨_, List.mem_flatMap.mpr ⟨u, List.mem_cons_self, List.mem_map_of_mem hx⟩⟩
    rw [State.captureSteps]
    split <;> first | exact ⟨_, List.mem_cons_self⟩ | exact below _ _

/-- A formal selected by a host write contributes a caller write even
when its capture has no elements. Use the static path of the actual node
before resolving any physical writes. -/
theorem host_writer (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received made earlier)
    (ready : Ready made s g)
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    {x : String × RowRegion} {t : RefTarget} {d : FormalReads}
    (write : x ∈ callWrites (R.setting src) info (st.applyAll pre).canon)
    (target : t ∈ (st.applyAll pre).targetsOf (st.applyAll pre).nodes.length x.1)
    (formal : (st.applyAll pre).formal? t.root = some d) :
    ∃ region, region ∈ d.writes := by
  letI := R.bodyTypes src
  have origin : Origin R src made earlier s g.readAct (SPt.of g.point) st
      (R.reading src made earlier s g) inputs :=
    .inr ⟨g, rfl, rfl, .point st inputs at_.state ⟨_, at_.traced, .inl rfl⟩⟩
  obtain ⟨caller, hg, name, _⟩ := origin_row h covered free so origin
  have runs := h.runsAt free (newest_reached so.execution)
  obtain ⟨i, j, body, fn, b, n, o, node⟩ :=
    OwnWriteApart.nodeRow_of runs (h.rowsApart free so.inOrder) ready
  have key := (h.callees.functions g.point i j node.node).source caller hg name
  have boundary : boundaryOf (R.functions src) caller.name = some fn.boundary := by
    rw [key, boundaryOf, (ViewsProof.viewAt_some node.view).1]
    rfl
  have listed := continuation_listed at_.into at_.state
  have all := h.callWrites _ _ _ listed g.point rfl i j node.node
  unfold contributedPaths at all
  rw [node.view] at all
  obtain ⟨ref, region⟩ := x
  have per := List.all_eq_true.mp all (ref, region) write
  have each := List.all_eq_true.mp per t target
  simp only [formal, Option.any_eq_true, List.all_eq_true] at each
  obtain ⟨_, _, paths⟩ := each
  let state := st.applyAll pre
  obtain ⟨part, member⟩ := capture_step state (state.nodes.length + 1) t
  have present : ∃ z, z ∈ state.targetSteps t [] := ⟨_, List.mem_map_of_mem member⟩
  obtain ⟨⟨known, whole⟩, mem⟩ := present
  obtain ⟨path, hp, aligned⟩ := List.any_eq_true.mp (paths (known, whole) mem)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
  obtain ⟨contributes, writes⟩ := List.mem_filter.mp hy
  have root : y.path.root = .refParam d.parameter := beq_iff_eq.mp (Bool.and_eq_true_iff.mp aligned).1
  obtain ⟨a, ha, category, cuts⟩ :=
    ViewsProof.exhibited_cut (self := fn.boundary) node.bound contributes root
  obtain ⟨e, he, stated, len, path⟩ := ViewsProof.entry_states node.eff2 ha
  have param : e.root = d.parameter := SRoot.refParam.inj
    ((congrArg CodePath.root (path.symm.trans (cuts e.steps.length len).2)).trans root)
  obtain ⟨r, hr, _⟩ := region_of_entry h.static hg name at_.into at_.state formal
    (caller := fn) boundary he (stated (category.trans writes)) param
  exact ⟨r, hr⟩

/-- Recover the version path from the actual row selection and the suffix
of the physical place. This does not use resolution of the host write. -/
theorem cut_below_selected {rows : List RowEntry} {e : RowEntry} {d : FormalReads}
    {h : Held} {z p : Place} (entry : e ∈ rows) (write : e.cat = .writes)
    (param : e.path.param = d.parameter) (selected : z ∈ heldRowPlaces e.path (some h))
    (covers : z.covers p = true) : ∃ path, BelowCut rows d h p path := by
  obtain ⟨cut, atCut⟩ := CutPath.of_member (e := e) selected
  obtain ⟨root, tail, path⟩ := ov_covers_iff.mp covers
  refine ⟨cut ++ tail, e, entry, write, param, cut, z, tail, atCut, rfl, ?_⟩
  cases p
  simp only [Place.below, Place.mk.injEq] at root path ⊢
  exact ⟨root, path.symm⟩

open FormalsApart

/-- Take the version comparison and the reached rows from one caller
entry. Attribution here concerns the actual argument, before rowPlaces
can enumerate any writes. Empty ranges need a writer but no element. -/
theorem formal_source_at_host (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received made earlier)
    (filled : EveryDescribed ThroughWritesFilled)
    (cuts : ∀ fn ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src fn body →
      RunCuts R src s g.readAct fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (made :: earlier))
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    {v : SValuation} {root : String} {d : FormalReads} {arg : Held}
    (edge : OnEdge R src made earlier s g [] st a out) (rooted : st.formalsRooted = true)
    (hv : out v) (cov : CoversUnder (R.setting src) st a v) (formal : st.formal? root = some d)
    (empty : heldPlaces arg = [] → ∃ region, region ∈ d.writes)
    (attr : ∀ p ∈ heldPlaces arg, attributedWrite st a root p = true) :
    ∃ rows alive, AtFormals st v (ValueAt (R.setting src) rows alive a.store) ∧
      (heldPlaces arg = [] → Tracked rows alive root d) ∧
      ∀ c, a.capture d = some c → ∀ p ∈ heldPlaces arg, ∃ path, BelowCut rows d c p path := by
  obtain ⟨initial, first, pre, post, inputs, listed, rfl, from_, taken⟩ := edge
  rw [List.append_nil] at listed
  have origin : Origin R src made earlier s g.readAct (SPt.of g.point) initial first inputs :=
    .inr ⟨g, rfl, rfl, from_⟩
  obtain ⟨fn, hg, name, _⟩ := origin_row h covered free so origin
  obtain ⟨⟨u, given, _⟩, _⟩ := FormsProof.acts_back taken ⟨v, hv, cov⟩
  obtain ⟨body, row, begins⟩ := origin_start h covered free so origin ⟨u, given⟩ hg name
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have now := begins.acts h.laws formed.1 (known_along h hg listed name).2 taken ⟨v, hv⟩
  obtain ⟨saved, reached⟩ := now.rows h.laws (row.selected h hg listed name) cov rooted
  have cases_ : OriginCases R src made earlier s g.readAct (SPt.of g.point).fn body.row
      (knownOf R src fn) (UsedIn R src fn.name) := by
    rw [name]
    exact cases_for_row h covered free so filled row hg (cuts fn hg body row)
  have lasts : Lasting (knownOf R src fn) (UsedIn R src fn.name) (fun _ => False) a :=
    fun _ _ no => no.elim
  have values := cases_.values (runsKnown covered acceptedCodeFormed h.static)
    h.accepts origin listed taken lasts v hv cov
  obtain ⟨ver, _, c, found, _, capture, _⟩ := values root d formal
  have cap := captured h.laws cov formal found (parameter_root rooted formal found) capture
  obtain ⟨_, _, agree⟩ := cov.2.2.2.1 (root, ver) (mem_of_lookup _ found)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of h.laws agree
  have rows := reached _ _ _ _ _ formal found parts.verTy cap
  refine ⟨body.row, _, values, ?_, ?_⟩
  · intro none
    obtain ⟨region, mem⟩ := empty none
    obtain ⟨e, he, write, param, _⟩ := rows region mem
    exact tracked_row he write param
  intro other held p hp
  have eq := Option.some.inj (held.symm.trans cap)
  subst other
  have under : ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      UnderEntry a.entry g.readAct e p := by
    refine attributed_region formal cap found parts.verTy ?_ (attr p hp)
    intro region mem _
    obtain ⟨e, he, write, param, selected⟩ := rows region mem
    exact ⟨e, he, write, param, by rw [param, saved.entry _ _ formal, cap], selected⟩
  obtain ⟨e, he, write, param, z, selected, covers⟩ := under
  rw [param, saved.entry _ _ formal, cap] at selected
  exact cut_below_selected he write param selected covers

end Kernel.DescribeProof.HostCalls
