module

public import Whitefoot.DescribeProof.Returns.ObservationCuts
public import Whitefoot.DescribeProof.Returns.ObservationSelectors
public import Whitefoot.DescribeProof.Returns.ObservationArguments

/-!
# The declaration cut of an observation after the call

The running frame identifies the entry node used for the static
comparison. The read itself uses the actual frozen argument values.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns.ObservationCall

open StateProof StateProof.CallWrites ReferentVersions RootsMade CallWriteApart

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} (b : ObservationCall R src m prior)
  (h : DescribePremises w permits src env start received)
  (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
  (so : DescribedSoFar (R := R) src env start received m prior)

/-- Declaration evidence retained at the actual observation. -/
def DeclaredObservation (R : Reader) (src : SourceProgram) (body : Body R.BodyTy)
    (d : FormalReads) (ty : (R.setting src).Ty) (obs : ObservationPath) (e : RowEntry) : Prop :=
  e ∈ body.row ∧ e.path.param = d.parameter ∧
    ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧
      RegionReads.Seen (R.setting src) (R.cells src) (RegionReads.Shaped (R.cells src))
        (fun _ => some 0) (fun _ => 0) ty obs (e.path.place (Ty := R.BodyTy)).steps ∧
      ∃ ts, RegionReads.PathTyped (R.cells src) t ts ∧ (e.path.place (Ty := R.BodyTy)).steps <+: ts

include h covered free so in
theorem observation_entry {g : SourceFn} {body : Body R.BodyTy}
    (hg : g ∈ (R.source src).fns) (name : (SPt.of b.g.point).fn = g.name) (row : FnRow R w src g body)
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (formal : b.state.formal? r = some d) (root : b.state.rootVer r = some ver)
    (type : b.state.tyOf ver = some ty)
    {p base : Place} {ks : List Place}
    (held : captureTyped (R.setting src) ty d.mode b.a1.entry p (.ref base ks) = true)
    (other : ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param ≠ d.parameter)
    {obs : ObservationPath} {eval : Term → Option Int}
    (read : obs ∈ d.regions (R.setting src) eval false) :
    ∃ e, DeclaredObservation R src body d ty obs e := by
  letI := R.bodyTypes src
  have earlier := soFar_before so b.row.before
  have know := FormalsApart.runsKnown covered acceptedCodeFormed h.static
  obtain ⟨⟨_, _, _, _, began⟩, _⟩ := traced_places know h.accepts earlier.execution b.at_.traced (List.suffix_refl _)
  obtain ⟨point, _, reach, i, j, body', fn, view, n, o, K, _⟩ := began_row h covered free earlier began hg name
  obtain ⟨⟨a, ha⟩, _, same⟩ := frame_rows h free reach began.ready K
  have node : w.nodeOf.node (entryOf g) = some (i, j) := by rw [← point]; exact K.node
  have eq := row.unique (other := body') ⟨i, j, fn, view, n, o, node, K.code, K.view, same⟩
  subst body'
  have full : (SPt.of b.g.point, some b.st, b.before ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    simpa using (call_formed h.accepts h.reads b.at_.into b.at_.state).2
  obtain ⟨t, param, listed⟩ := listed_at_entry h.static hg full name node K.code K.view formal root type
  obtain ⟨atFn, _, _, atState⟩ := ViewsProof.viewAt_some K.view
  obtain ⟨e, mem, cat, ne⟩ := other
  obtain ⟨c, ps, member, res, nd⟩ := declared_writer (own := fn.boundary) same
    (h.summaries fn (ViewsProof.fn_name atFn).1) mem cat
  rw [atState] at listed res
  obtain ⟨entry, member, same, seen, typed⟩ := ordinary_entry_cut (ViewsProof.clauses h.ownership.views.agree.program).rows
    h.ownership.views.rows K.code ha atFn ne member res nd listed held read
  exact ⟨entry, member, same, t, param, seen, typed⟩

include h covered free so in
/-- Every ordinary observation is compared in the two old contents,
except for auxiliary words reached beside a measure cut. -/
theorem ordinary_observation {g : SourceFn} {body : Body R.BodyTy}
    (hg : g ∈ (R.source src).fns) (name : (SPt.of b.g.point).fn = g.name) (row : FnRow R w src g body)
    {v : SValuation} {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (mem : (r, ver) ∈ b.state.roots) (formal : b.state.formal? r = some d)
    (tracked : WrittenByRow body.row d)
    (other : ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param ≠ d.parameter)
    {p base : Place} {ks : List Place}
    (parts : Iterations.FormalParts b.state d (evalAll (R.setting src) v b.state)
      b.a1.entry b.a1.store r ver p (.ref base ks) ty)
    (agree : ObservationAgreement body.row b.a1.store r d (.ref base ks)
      (contentValue (evalAll (R.setting src) v b.state) ver))
    {w' : Option Owned} {part : ObservedPart}
    (seen : part ∈ observed b.state d (evalAll (R.setting src) v b.state) b.a1.entry ty w') :
    (StateProof.CallWrites.Alike (contentValue (evalAll (R.setting src) v b.state) ver)
      (ownedAt b.a1.store base) part ∧
      (contentValue (evalAll (R.setting src) v b.state) ver).all (·.unmapped part.path) =
        (ownedAt b.a1.store base).all (·.unmapped part.path)) ∨
    ∃ o e, DeclaredObservation R src body d ty o e ∧
      MeasureSupportAt (R.setting src) part [] w' e.path.steps := by
  unfold observed observedEach at seen
  obtain ⟨_, listed, found⟩ := List.mem_flatten.mp seen
  obtain ⟨o, read, rfl⟩ := List.mem_map.mp listed
  obtain ⟨e, decl⟩ := b.observation_entry h covered free so hg name row formal
    ((b.observation_roots h).1.listed_ver mem) parts.verTy parts.held other read
  have plain : d.mode.isSome = false := by
    have held := parts.held
    cases mode : d.mode with
    | none => rfl
    | some => simp [captureTyped, mode] at held
  rw [plain] at found
  have ⟨he, param, _, _, cut, _⟩ := decl
  by_cases extra : MeasureSupportAt (R.setting src) part [] w' e.path.steps
  · exact .inr ⟨o, e, decl, extra⟩
  exact .inl (agree.at_cut tracked he param cut found (fun dep => (extra dep).elim))

end Kernel.DescribeProof.Returns.ObservationCall
