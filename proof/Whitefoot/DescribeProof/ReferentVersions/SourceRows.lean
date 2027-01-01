module

public import Whitefoot.DescribeProof.ReferentVersions.CallSeparation
public import Whitefoot.EntryRegions
public import Whitefoot.StateProof.TypedPath
public import Whitefoot.ViewsProof.Covered

/-! # The ownership cut of a symbolic write row (#2199)

The stepwise resolution in sameRow gives the static prefix of the
compared write. A nested call can reach more slots of a window, with
the same static prefix. A projected length has no physical write.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open RegionReads StateProof ViewsProof

variable {σ : StateSetting} {T K : Type} {tc : TypeCells T} {ty : σ.Ty}
  {idx : String → Option Int} {val : Valuation} {obs : ObservationPath}
  {steps : List RowStep} {path : RowPath} {h : Held}

/-- A step of a static path is taken of no type. -/
theorem static_steps (steps : List RowStep) : ∀ r ∈ steps.map (RowStep.toStepR (Ty := T)), r.baseTy? = none := by
  intro r hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 hr
  cases s <;> rfl

theorem seen_static (seen : Seen σ tc (Shaped tc) idx val ty obs
    (steps.map (RowStep.toStepR (Ty := T)))) : CutAt σ ty obs steps := by
  have none_ : ∀ {steps : List RowStep} {r : StepR T} {ts : List (StepR T)},
      steps.map (RowStep.toStepR (Ty := T)) = r :: ts → r.baseTy? = none := fun {steps r ts} eq =>
    static_steps steps r (by rw [eq]; exact List.mem_cons_self)
  generalize eq : steps.map (RowStep.toStepR (Ty := T)) = ts at seen
  induction seen generalizing steps with
  | cut =>
    cases steps with
    | nil => exact .stop
    | cons => cases eq
  | field part _ ih =>
    cases steps with
    | nil => cases eq
    | cons step tail =>
      obtain ⟨head, rest⟩ := List.cons.inj eq
      cases step with
      | field i =>
        cases head
        exact .field part (ih rest)
      | _ => cases head
  | payload _ _ part _ ih =>
    cases steps with
    | nil => cases eq
    | cons step tail =>
      obtain ⟨head, rest⟩ := List.cons.inj eq
      cases step with
      | payload tag i =>
        cases head
        exact .payload part (ih rest)
      | _ => cases head
  | measure word words =>
    cases steps with
    | nil => cases eq
    | cons step tail =>
      obtain ⟨head, rest⟩ := List.cons.inj eq
      cases tail with
      | cons => cases rest
      | nil =>
        cases step with
        | measure m =>
          cases head
          exact .measure word words
        | _ => cases head
  | index | each => cases none_ eq
  | group seen | picked seen | counted _ seen =>
    have bad := none_ eq
    cases seen <;> cases bad

private theorem run_static (seen : RunSeen σ tc (Shaped tc) idx val ty obs
    (steps.map (RowStep.toStepR (Ty := T)))) :
    steps = [] ∨ ∃ m rest, obs = .measure m :: rest := by
  cases steps with
  | nil => exact .inl rfl
  | cons step tail =>
    right
    cases step <;> simp only [List.map_cons, RowStep.toStepR] at seen <;>
      cases seen <;> exact ⟨_, _, rfl⟩

/-- A covering row can end above a contract's first subscript. Its static
steps are enough even when that subscript currently selects no element. -/
theorem cut_of_prefix {d : FormalReads} {t : T} {ts : List (StepR T)} {store : Store} {p : Place}
    (goes : RegionReads.Goes σ tc d idx val ty t obs ts) (held : captureTyped σ ty d.mode store p h = true)
    (pre : (path.place (Ty := T)).steps <+: ts) : CutSelects σ ty h obs path := by
  have stepsEq : path.steps.map (RowStep.toStepR (Ty := T)) = ts.take (path.place (Ty := T)).steps.length :=
    List.prefix_iff_eq_take.mp pre
  unfold RegionReads.Goes at goes
  cases h with
  | owned => cases held
  | ref =>
    cases mode : d.mode with
    | some => simp [captureTyped, mode] at held
    | none =>
      rw [mode] at goes
      apply seen_static (tc := tc) (idx := idx) (val := val)
      rw [stepsEq]
      exact TypedPath.seen_take goes.1 _ (by rw [← stepsEq]; exact static_steps path.steps)
  | range =>
    cases mode : d.mode with
    | none => simp [captureTyped, mode] at held
    | some =>
      rw [mode] at goes
      apply run_static (tc := tc) (idx := idx) (val := val) (ty := ty)
      rw [stepsEq]
      exact TypedPath.run_take goes.1 _ (by rw [← stepsEq]; exact static_steps path.steps)

/-! ## The offsets do not matter

A cut entry ends before every subscript, so the same entry covers the region
whatever values its offsets have. It ends before every selection too, whatever part
is selected and whatever is picked of it. -/

def offset : ObservationStep → Bool
  | .index _ | .missing => true
  | _ => false

inductive AlikeRegions : ObservationPath → ObservationPath → Prop
  | nil : AlikeRegions [] []
  | same (s) {o o'} : AlikeRegions o o' → AlikeRegions (s :: o) (s :: o')
  | groups {g g' p p' o o'} : AlikeRegions o o' → AlikeRegions (.group g p :: o) (.group g' p' :: o')
  | offsets {x y o o'} : offset x = true → offset y = true → AlikeRegions o o' → AlikeRegions (x :: o) (y :: o')

theorem AlikeRegions.refl : ∀ o, AlikeRegions o o
  | [] => .nil
  | s :: o => .same s (.refl o)

theorem AlikeRegions.append {o o' p p' : ObservationPath} (first : AlikeRegions o o')
    (last : AlikeRegions p p') : AlikeRegions (o ++ p) (o' ++ p') := by
  induction first with
  | nil => exact last
  | same s _ ih => exact .same s ih
  | groups _ ih => exact .groups ih
  | offsets hx hy _ ih => exact .offsets hx hy ih

private theorem region_alike (row : RowRegion) (e e' : Term → Option Int) :
    AlikeRegions (row.region e) (row.region e') := by
  have key : ∀ x : Option Int, offset ((x.map ObservationStep.index).getD .missing) = true := by
    intro x
    cases x <;> rfl
  have one : ∀ (s : SStep) {o o'}, AlikeRegions o o' → AlikeRegions (s.observed e :: o) (s.observed e' :: o') := by
    intro s o o' ih
    cases s with
    | field => exact .same _ ih
    | payload => exact .same _ ih
    | index => exact .offsets (key _) (key _) ih
  unfold RowRegion.region
  refine AlikeRegions.append ?_ ?_
  · induction row.path with
    | nil => exact .nil
    | cons s _ ih => exact one s ih
  · induction row.tail with
    | nil => exact .nil
    | cons s _ ih =>
      cases s with
      | step s => exact one s ih
      | measure => exact .same _ ih
      | select => exact .groups ih

private theorem cut_alike {o o' : ObservationPath} (cut : CutAt σ ty o steps) (alike : AlikeRegions o o') :
    CutAt σ ty o' steps := by
  induction cut generalizing o' with
  | stop => exact .stop
  | field part _ ih =>
    cases alike with
    | same _ rest => exact .field part (ih rest)
    | offsets bad => exact absurd bad Bool.false_ne_true
  | payload part _ ih =>
    cases alike with
    | same _ rest => exact .payload part (ih rest)
    | offsets bad => exact absurd bad Bool.false_ne_true
  | measure word words =>
    cases alike with
    | same => exact .measure word words
    | offsets bad => exact absurd bad Bool.false_ne_true

private theorem reached_alike : ∀ o : ObservationPath, AlikeRegions o (o.map reachedStep)
  | [] => .nil
  | .group g picks :: o => by
    have ih := reached_alike o
    cases g with
    | window p => exact .groups ih
    | _ => exact .same _ ih
  | .field _ :: o | .payload _ _ :: o | .index _ :: o | .every :: o | .measure _ :: o | .missing :: o =>
    .same _ (reached_alike o)

theorem CutSelects.reached {row : RowRegion} {eval : Term → Option Int}
    (cut : CutSelects σ ty h (row.region eval) path) :
    CutSelects σ ty h (row.reached.region eval) path := by
  rw [RowRegion.region_reached]
  have alike := reached_alike (row.region eval)
  cases h with
  | owned => exact False.elim cut
  | ref => exact cut_alike cut alike
  | range =>
    refine Or.imp_right ?_ cut
    rintro ⟨m, rest, eq⟩
    exact ⟨m, rest.map reachedStep, by rw [eq]; rfl⟩

variable [DecidableEq T] [TypeSys T] [ContractReads K] {own : Boundary T K}
  {o : OverlapAt T} {d : FormalReads} {t : T} {body : Body T}

omit [TypeSys T] [ContractReads K] in
/-- A written entry of the boundary whose path the region goes the way of is
one of the body's cut entries. -/
theorem row_cut {eval : Term → Option Int} {row : RowRegion} {store : Store} {p : Place}
    (same : o.sameRow own.row body.row = true) {e : Entry} (he : e ∈ own.row)
    (write : (e.cat == .writes) = true) {ts : List (StepR T)}
    (resolved : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam d.parameter, ts⟩))
    (goes : RegionReads.Goes σ tc d (fun x => eval (.name x)) val ty t (row.region eval) ts)
    (held : captureTyped σ ty d.mode store p h = true) :
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      (e.path.place (Ty := T)).steps <+: ts ∧
      CutSelects σ ty h (row.region eval) e.path ∧ CutSelects σ ty h (row.reached.region eval) e.path := by
  unfold OverlapAt.sameRow at same
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).1 e he
  obtain ⟨found, stepped⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨x, hx, entry⟩ := List.any_eq_true.mp found
  unfold OverlapAt.sameEntry at entry
  simp only [Bool.and_eq_true, beq_iff_eq] at entry
  obtain ⟨⟨cats, param⟩, res⟩ := entry
  obtain ⟨root, _, prefixes⟩ := stepwise_at stepped resolved
  have cut := prefixes _ (static_anchor e.steps)
  rw [static_take] at cut
  have place : x.path.place (Ty := T) =
      (⟨.refParam d.parameter, ts⟩ : RPlace T).take (staticSteps e.steps).length :=
    Loc.path.inj (Option.some.inj (res.symm.trans cut))
  have stepsEq : x.path.steps.map (RowStep.toStepR (Ty := T)) =
      ts.take (staticSteps e.steps).length := congrArg RPlace.steps place
  have rootEq : d.parameter = e.root := by
    change SRoot.refParam d.parameter = .refParam e.root at root
    exact SRoot.refParam.inj root
  have pre : (x.path.place (Ty := T)).steps <+: ts := by
    change x.path.steps.map (RowStep.toStepR (Ty := T)) <+: ts
    rw [stepsEq]
    exact List.take_prefix _ _
  have selected := cut_of_prefix goes held pre
  exact ⟨x, hx, eq_of_beq (cats.trans write), param.trans rootEq.symm, pre, selected, selected.reached⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem CutSelects.offsets {row : RowRegion} {e : Term → Option Int} (cut : CutSelects σ ty h (row.region e) path)
    (e' : Term → Option Int) : CutSelects σ ty h (row.region e') path := by
  have alike := region_alike row e e'
  cases h with
  | owned => exact cut
  | ref => exact cut_alike cut alike
  | range =>
    refine Or.imp_right ?_ cut
    rintro ⟨m, rest, eq⟩
    rw [eq] at alike
    generalize row.region e' = o at alike
    cases alike with
    | same => exact ⟨m, _, rfl⟩
    | offsets bad => exact absurd bad Bool.false_ne_true

private theorem term_alike (pos pos' : Term → ObservationStep)
    (same : ∀ i, AlikeRegions [pos i] [pos' i]) :
    ∀ t : Term, AlikeRegions (t.observation pos) (t.observation pos')
  | .field t _ => (term_alike pos pos' same t).append (.refl _)
  | .payload t .. => (term_alike pos pos' same t).append (.refl _)
  | .measure t _ => (term_alike pos pos' same t).append (.refl _)
  | .index t i => (term_alike pos pos' same t).append (same i)
  | .deref _ => .nil
  | .lit .. | .flt .. | .name _ | .entry _ | .row .. | .add .. | .sub .. | .mul .. => .refl _

/-- Changing the valuation can lose an offset, but it cannot turn a
fixed offset into an observation of every element or conversely. -/
private theorem use_alike (σ : StateSetting) (d : FormalReads) (req : Bool)
    (e e' : Term → Option Int) (u : ReadUse) :
    AlikeRegions (u.region σ d req e) (u.region σ d req e') := by
  have key : ∀ eval t, offset (keptStep eval t) = true := by
    intro eval t
    unfold keptStep
    cases eval t.norm <;> cases t.direct <;> rfl
  unfold ReadUse.region
  apply term_alike
  intro i
  by_cases keep : u.keepPosition σ d req i = true
  · simp only [ite_eq_left keep]
    exact .offsets (key _ _) (key _ _) .nil
  · simp only [ite_eq_right keep]
    exact .refl _

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Offset changes leave the field names and payload tags of a static path intact. -/
private theorem seen_alike {o o' : ObservationPath}
    (seen : Seen σ tc (Shaped tc) idx val ty o (steps.map (RowStep.toStepR (Ty := T))))
    (alike : AlikeRegions o o') :
    Seen σ tc (Shaped tc) idx val ty o' (steps.map (RowStep.toStepR (Ty := T))) := by
  induction steps generalizing ty o o' with
  | nil => exact .cut _ _
  | cons step tail ih =>
    cases step with
    | field i =>
      change Seen _ _ _ _ _ _ _ (.field i :: _) at seen
      cases seen with
      | field part rest =>
        cases alike with
        | same _ more => exact .field part (ih rest more)
        | offsets bad => exact absurd bad Bool.false_ne_true
    | payload tag i =>
      change Seen _ _ _ _ _ _ _ (.payload tag i :: _) at seen
      cases seen with
      | payload vs tag part rest =>
        cases alike with
        | same _ more => exact .payload vs tag part (ih rest more)
        | offsets bad => exact absurd bad Bool.false_ne_true
    | measure m =>
      cases tail with
      | cons =>
        simp only [List.map_cons, RowStep.toStepR] at seen
        cases seen
      | nil =>
        change Seen _ _ _ _ _ _ _ [.measure m] at seen
        cases seen with
        | measure word words =>
          cases alike with
          | same => exact .measure word words
          | offsets bad => exact absurd bad Bool.false_ne_true

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Recover a declaration region for a current observation at any frozen
valuation. Transport the static observation, including payload tags, to the call. -/
theorem entry_cut_for_region {eval : Term → Option Int} (mem : obs ∈ d.regions σ eval false)
    (atEntry : Term → Option Int) :
    ∃ o ∈ entryRegions σ d atEntry, ∀ steps : List RowStep,
      Seen σ tc (Shaped tc) idx val ty o (steps.map RowStep.toStepR) →
      Seen σ tc (Shaped tc) idx val ty obs (steps.map RowStep.toStepR) := by
  have clause : ∀ req u, u ∈ (if req = true then d.requirements else d.postconditions) →
      ReadUse.region σ d req atEntry u ∈ (clausesOf d).regions σ atEntry true := by
    intro req u hu
    cases req with
    | false => exact List.mem_append_right _ (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, rfl⟩, rfl⟩)
    | true => exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, rfl⟩, rfl⟩))
  unfold FormalReads.regions at mem
  simp only [List.mem_append, List.mem_map, List.mem_filter] at mem
  rcases mem with ((⟨row, hr, rfl⟩ | ⟨u, ⟨hu, _⟩, rfl⟩) | ⟨u, ⟨hu, _⟩, rfl⟩)
  · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨row, hr, rfl⟩),
      fun _ cut => seen_alike cut (region_alike row atEntry eval)⟩
  · exact ⟨_, List.mem_append_right _ (clause true u hu),
      fun _ cut => seen_alike cut (use_alike σ d true atEntry eval u)⟩
  · exact ⟨_, List.mem_append_right _ (clause false u hu),
      fun _ cut => seen_alike cut (use_alike σ d false atEntry eval u)⟩

omit [DecidableEq T] in
theorem constant_read : CoversRead own o (positionTerms σ d) (fun _ => some 0) (fun _ => 0) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨fun _ => rfl, fun k eq => ?_, fun _ _ => rfl⟩
  have eq := Option.some.inj eq
  show 0 = k
  omega

/-- The regions read from the function's declaration select the same entries,
so the row of one node of the function serves all its states. -/
theorem signature_route {row : RowRegion} {store : Store} {p : Place}
    (same : o.sameRow own.row body.row = true) (listed : EntryListed σ tc own o d ty t)
    (held : captureTyped σ ty d.mode store p h = true) (member : row ∈ d.writes) (eval : Term → Option Int) :
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      CutSelects σ ty h (row.region eval) e.path ∧ CutSelects σ ty h (row.reached.region eval) e.path ∧
      (d.mode = none → row.measured = false →
        Seen σ tc (Shaped tc) (fun _ => some 0) (fun _ => 0) ty (row.region eval) (e.path.place (Ty := T)).steps ∧
        ∃ ts, PathTyped tc t ts ∧ (e.path.place (Ty := T)).steps <+: ts ∧ ∀ i, StepR.measure i ∉ ts) := by
  obtain ⟨c, hc, root, write, _, ts, resolved, goes, counted⟩ :=
    listed.rows _ _ constant_read row (List.mem_append_right _ member)
  have resolved : o.resolve ⟨.refParam c.root, c.steps⟩ = some (.path ⟨.refParam d.parameter, ts⟩) := by
    rw [root]
    exact resolved
  obtain ⟨e, mem, cat, param, pre, direct, reached⟩ :=
    row_cut (eval := fun _ => some 0) same hc (write member) resolved goes held
  refine ⟨e, mem, cat, param, direct.offsets eval, reached.offsets eval, ?_⟩
  intro mode plain
  have whole := (counted member).2.1 plain
  unfold RegionReads.Goes at goes
  rw [mode] at goes
  refine ⟨?_, ts, goes.2, pre, whole.2.1⟩
  refine seen_alike (steps := e.path.steps) ?_ (region_alike row (fun _ => some 0) eval)
  have eq : e.path.steps.map (RowStep.toStepR (Ty := T)) =
      ts.take (e.path.place (Ty := T)).steps.length := List.prefix_iff_eq_take.mp pre
  rw [eq]
  exact TypedPath.seen_take goes.1 _ (by rw [← eq]; exact static_steps e.path.steps)

theorem signature_entry {row : RowRegion} {store : Store} {p : Place}
    (same : o.sameRow own.row body.row = true) (listed : EntryListed σ tc own o d ty t)
    (held : captureTyped σ ty d.mode store p h = true) (member : row ∈ d.writes) (eval : Term → Option Int) :
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      CutSelects σ ty h (row.region eval) e.path ∧ CutSelects σ ty h (row.reached.region eval) e.path := by
  obtain ⟨e, mem, cat, param, direct, reached, _⟩ := signature_route same listed held member eval
  exact ⟨e, mem, cat, param, direct, reached⟩

/-- Each written region of a state is under a written cut entry. No arrival
or valuation occurs, so this also serves a transfer that is never taken. -/
def RowsSelected (σ : StateSetting) (st : State σ) (entries : List RowEntry) : Prop :=
  ∀ r d ver ty, st.formal? r = some d → st.rootVer r = some ver → st.tyOf ver = some ty →
    ∀ row ∈ d.writes, ∀ store p h, captureTyped σ ty d.mode store p h = true → ∀ eval,
      ∃ e ∈ entries, e.cat = .writes ∧ e.path.param = d.parameter ∧
        CutSelects σ ty h (row.region eval) e.path ∧ CutSelects σ ty h (row.reached.region eval) e.path

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- At an arrival, only the saved arguments have to be compared with the
captures. -/
theorem RowsSelected.at_cut {st : State σ} {a : ArrivalAt σ} {v : SValuation} {saved : Store} {act : ActId}
    (selected : RowsSelected σ st body.row) (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true)
    (entry : ∀ r d, st.formal? r = some d →
      saved.root? (.binding act (entryName d.parameter)) = a.capture d) :
    CutRows st a saved body act ∧ ReachedRows st a body := by
  have each : ∀ r d ver ty h, st.formal? r = some d → st.rootVer r = some ver → st.tyOf ver = some ty →
      a.capture d = some h → ∀ row ∈ d.writes, ∀ eval, ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
        CutSelects σ ty h (row.region eval) e.path ∧ CutSelects σ ty h (row.reached.region eval) e.path := by
    intro r d ver ty h formal root type cap row member eval
    have mem := StateProof.mem_of_lookup _ root
    obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, ver) mem
    dsimp only at agree
    unfold RootAgreement at agree
    rw [formal] at agree
    obtain ⟨c, u, parts⟩ := Iterations.formalParts_of laws agree
    have eq := Option.some.inj ((CallWrites.formal_frame cover rooted mem formal parts).1.symm.trans cap)
    subst c
    have eq := Option.some.inj (parts.verTy.symm.trans type)
    subst u
    exact selected r d ver ty formal root type row member _ _ h parts.held eval
  constructor
  · refine ⟨entry, ?_⟩
    intro r d ver ty h formal root type cap row member _
    obtain ⟨e, mem, cat, param, direct, _⟩ := each r d ver ty h formal root type cap row member _
    exact ⟨e, mem, cat, param, direct⟩
  · intro r d ver ty h formal root type cap row member
    obtain ⟨e, mem, cat, param, _, reached⟩ := each r d ver ty h formal root type cap row member _
    exact ⟨e, mem, cat, param, reached⟩

end Kernel.ReferentVersions
