module

public import Whitefoot.DescribeProof.Returns.LookupGround
public import Whitefoot.DescribeProof.Returns.ObservationSelectors
public import Whitefoot.StateProof.RowTrail

/-! # Ground comparison for observations first made after a call -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites ReferentVersions CallProof

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {val : Valuation}
  {idx : String → Option Int} {ty : σ.Ty} {obs : ObservationPath}
  {part : ObservedPart} {contents : Option Owned} {z w : Place}

private theorem part_of_disjoint (off : z.overlaps w = false) : PartApart w z part := by
  have rev := (overlaps_comm w z).trans off
  unfold PartApart
  split
  · exact (Bool.or_eq_false_iff.mp rev).1
  · exact rev

private theorem below_prefix {base : Place} {xs ys : Path} (pre : xs <+: ys) :
    (base.below xs).covers (base.below ys) = true := by
  obtain ⟨tail, rfl⟩ := pre
  exact ov_covers_iff.mpr ⟨rfl, tail, List.append_assoc _ _ _⟩

/-- A physical read from a captured run must be below an element.
A read of the projected length has no such address. -/
private theorem run_cut_empty {steps : List RowStep} {ts : List (StepR T)}
    {b : RunBase} {es ks : List Place}
    (seen : RegionReads.RunSeen σ tc (RegionReads.Shaped tc) idx val ty obs ts)
    (pre : steps.map RowStep.toStepR <+: ts)
    (read : part ∈ observePath σ idx obs [] ty contents true)
    (loc : placeOf (.range b es ks) part.path = some z) : steps = [] := by
  cases seen with
  | measure =>
    rw [step_length, List.mem_singleton] at read
    subst part
    cases loc
  | cut => simpa using pre
  | index | interval =>
    cases steps with
    | nil => rfl
    | cons a rest =>
      obtain ⟨tail, eq⟩ := pre
      cases a <;> cases (List.cons.inj eq).1

/-- A row comparison already separates the writer from the reader's
static prefix. Below that prefix any returned value is allowed. A
failed walk above it observes only the shape. Auxiliary measure words
may lie beside the compared word, so retain the exact cut for them. -/
theorem observation_of_ground [DecidableEq T] {pr : Query T → Bool} {body : Body T}
    {st : Store} {act : ActId} {x y : String} {xs ts us : List (StepR T)}
    {h : Held} {reader start selected : Sel} {p : Place}
    (sel : h.sel? = some reader) (base : rootSel st act (.refParam x) = some reader)
    (seen : UnderRow.SeenFrom σ tc (RegionReads.Shaped tc) idx val ty obs xs h)
    (read : part ∈ observePath σ idx obs [] ty contents (heldRange h))
    (loc : placeOf h part.path = some z)
    (nd : .deref ∉ ts) (reached : StepsReached ts us)
    (root : rootSel st act (.refParam y) = some start)
    (now : PlacesSeen.SelectsNow tc val st start us selected) (mem : p ∈ selected.places)
    (over : p.covers w = true)
    (ground : apartGround tc pr body val st act ⟨.refParam x, xs⟩ ⟨.refParam y, ts⟩ = true) :
    PartApart w z part ∨
      ∃ e ∈ body.row, e.path.param = x ∧ MeasureSupportAt σ part [] contents e.path.steps ∧
        ∃ a ks, h = .ref a ks ∧ (a.below (e.path.steps.map RowStep.part)).overlaps w = false := by
  simp only [apartGround, Bool.and_eq_true, List.any_eq_true] at ground
  obtain ⟨_, _, e, he, cover, f, _, ⟨hf, _⟩, apart⟩ := ground
  obtain ⟨v, hv, q, hq, above⟩ := entry_above_selected hf nd reached root now mem
  obtain ⟨_, _, _, _, query, _⟩ := RowComparison.compared_places apart
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cover
  have cut : e.path.place = (⟨.refParam x, xs⟩ : RPlace T).take
      (e.path.place (Ty := T)).steps.length := ov_judge_same cover.2
  obtain ⟨key, pre⟩ := RowComparison.covered_steps (e := e) cut
  have hu : concretize tc val st act e.path.place = rowReach e.path.steps (some reader) := by
    change (e.path.place (Ty := T)).root = .refParam x at key
    rw [ov_conc_fold, key, base]
    exact fold_rowSteps _ _
  have off : ∀ u, rowReach e.path.steps (some reader) = some u →
      ∀ r ∈ u.reach, r.overlaps w = false := by
    intro u found r hr
    have sep := (RowComparison.query_apart query (hu.trans found) hv).1 r hr q hq
    exact ov_apart_of_covers sep (ov_covers_refl _) (ov_covers_trans above over)
  cases h with
  | owned => cases sel
  | range b es ks =>
    cases sel
    have empty := run_cut_empty (steps := e.path.steps) (part := part) (val := val)
      (tc := tc) (idx := idx) (ty := ty) (obs := obs) seen.1 pre read loc
    obtain ⟨r, hr, below⟩ := FollowsProof.physical_held ((physical_placeOf (.range b es ks) part).trans loc)
    have sep := off (.elems b es) (by rw [empty]; rfl) r (Sel.places_reach hr)
    exact .inl (part_of_disjoint (ov_apart_of_covers sep below (ov_covers_refl _)))
  | ref a ks =>
    cases sel
    have sep := off _ (rowReach_one e.path.steps a) (a.below (e.path.steps.map RowStep.part)) List.mem_cons_self
    have seenCut : RegionReads.Seen σ tc (RegionReads.Shaped tc) idx val ty obs
        (e.path.place (Ty := T)).steps := by
      rw [List.prefix_iff_eq_take.mp pre]
      exact TypedPath.seen_take seen _
    have where_ := locate_observation (steps := e.path.steps) seenCut read
    rw [List.nil_append] at where_
    have eq : a.below part.path = z := Option.some.inj loc
    subst z
    rcases where_ with below | ⟨above', mark, _⟩ | aux
    · exact .inl (part_of_disjoint (ov_apart_of_covers sep (below_prefix below) (ov_covers_refl _)))
    · left
      rw [PartApart, mark, if_pos rfl]
      cases hit : w.covers (a.below part.path) with
      | false => rfl
      | true =>
        have bad := ov_covers_trans hit (below_prefix above')
        rw [Place.overlaps, bad, Bool.or_true] at sep
        contradiction
    · exact .inr ⟨e, he, cover.1.1.1, aux, a, ks, rfl, sep⟩

/-- Compare a returned observation with a write through a different
parameter using the actual argument turn, including empty captures. -/
theorem ArgumentsMade.observation_apart {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
    {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    (K : OwnWriteApart.RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn b n o rt)
    {writer : String} {dest : Place} {d : FormalReads} {t u : R.BodyTy} {x : Sel}
    {priorStore : Store} {cap : Held} {type : (R.setting src).Ty}
    (F : letI := R.bodyTypes src
      UnderRow.FormalAt (R.setting src) (R.cells src) rt (w.callVal c.made c.g) fn.boundary o
        c.made.store c.g.act c.state { c.a1 with store := priorStore } d type t u cap x)
    (placed : letI := R.bodyTypes src
      UnderRow.Placed fn.boundary o (w.callVal c.made c.g) c.made.store c.g.act writer dest)
    (ne : writer ≠ d.parameter)
    (read : part ∈ observed c.state d (c.a1.inputs d) c.a1.entry type contents)
    (loc : placeOf cap part.path = some z) :
    PartApart dest z part ∨
      ∃ e ∈ body.row, e.path.param = d.parameter ∧ MeasureSupportAt (R.setting src) part [] contents e.path.steps ∧
        ∃ a ks, cap = .ref a ks ∧ (a.below (e.path.steps.map RowStep.part)).overlaps dest = false := by
  letI := R.bodyTypes src
  obtain ⟨L, hL, mem⟩ := List.mem_flatten.mp (show part ∈
    (observedEach c.state d (c.a1.inputs d) c.a1.entry type contents).flatten from read)
  obtain ⟨path, hp, rfl⟩ := List.mem_map.mp hL
  rw [← F.mode] at mem
  rcases F.listed.read _ (w.callVal c.made c.g) F.read path hp with
    ⟨ranged, m, rest, rfl⟩ | ⟨flag, code, ts, listed, resolved, goes⟩
  · have run := F.mode.trans ranged
    rw [run, step_length, List.mem_singleton] at mem
    subst part
    cases cap with
    | owned | ref => cases run
    | range => cases loc
  obtain ⟨p, ⟨_, _, _, _, _, member, target, nd, reached, root, now, selected⟩, over⟩ := placed
  have ground := c.ground_at h free so K ne listed resolved member target
  have seen := (UnderRow.goes_from goes F.sel F.mode F.elem F.keyed).1
  rw [K.node.cells] at now
  exact observation_of_ground F.sel F.root seen mem loc nd reached root now selected over ground

end Kernel.DescribeProof.Returns
