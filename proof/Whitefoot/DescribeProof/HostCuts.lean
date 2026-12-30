import Whitefoot.DescribeProof.Returns.FormalWrites
import Whitefoot.DescribeProof.CallWriteApart

/-! # Caller versions at host argument evaluation -/

namespace Kernel.DescribeProof.HostCalls

open StateProof ReferentVersions

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {earlier : List (Machine SourcePt)}
  {s : StrandId} {made : Machine SourcePt} {g : Frame SourcePt}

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
