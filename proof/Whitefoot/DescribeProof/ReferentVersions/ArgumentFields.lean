module

public import Whitefoot.DescribeProof.ReferentVersions.ArgumentCuts

/-! # Static steps of the window's argument (#2263)

The caller may end its write before the first index, and a window part
contributes no static step. The physical prefix needs field and payload
offsets only. In particular an empty window needs no element witness. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.Extend

def observedStep : ObservationStep → Option RStep
  | .field f => some (.field f)
  | .payload v f => some (.payload v f)
  | .measure m => some (.measure m)
  | _ => none

def declaredStatic : Option DeclaredStep → Option RStep
  | some (.inl (.field f)) => some (.field f)
  | some (.inl (.payload v f)) => some (.payload v f)
  | some (.inr (.measure m)) => some (.measure m)
  | _ => none

def initialSteps : List (Option RStep) → List RStep
  | some step :: rest => step :: initialSteps rest
  | _ => []

private theorem declared_initial (steps : List RStep) :
    initialSteps ((steps.map declaredStep).map declaredStatic) = staticSteps steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    unfold staticSteps at *
    cases s <;> simp only [List.map_cons, declaredStep, declaredStatic, initialSteps,
      List.takeWhile_cons, RStep.isStatic, Bool.false_eq_true, ↓reduceIte, ih]

private theorem read_initial : ∀ t : List DeclaredStep,
    initialSteps (((readRowSteps t).1.map (RegionStep.observed fun _ => none)).map observedStep) =
      initialSteps (((t.flatMap DeclaredStep.declared).map some).map declaredStatic)
  | [] => rfl
  | .inl s :: t => by
    have ih := read_initial t
    cases s with
    | field f => exact congrArg (List.cons (RStep.field f)) ih
    | payload v f => exact congrArg (List.cons (RStep.payload v f)) ih
    | index i => rfl
  | .inr sel :: t => by
    have ih := read_initial t
    cases sel with
    | whole => exact ih
    | measure m => exact congrArg (List.cons (RStep.measure m)) ih
    | interval lo hi => rfl
    | _ =>
      rw [readRowSteps_starts rfl]
      dsimp only
      first | rfl | (split <;> rfl)

private theorem observed_initial (r : RowRegion) :
    initialSteps ((r.region (fun _ => none)).map observedStep) =
      initialSteps ((r.declared.map some).map declaredStatic) := by
  unfold RowRegion.region RowRegion.declared RowRegion.tail
  induction r.path with
  | nil => exact read_initial r.after
  | cons s rest ih =>
    cases s with
    | field f => exact congrArg (List.cons (RStep.field f)) ih
    | payload v f => exact congrArg (List.cons (RStep.payload v f)) ih
    | index i => rfl

private theorem declared_prefix {r : RowRegion} {steps : List RStep} {target : SPath}
    (written : writtenAs r steps = true) (pre : staticSteps steps <+: target.map SStep.code) :
    initialSteps ((r.region (fun _ => none)).map observedStep) <+: target.map SStep.code := by
  rw [observed_initial, ← (show steps.map declaredStep = r.declared.map some from of_decide_eq_true written),
    declared_initial]
  exact pre

/-- The initial fields of the symbolic path select a prefix of the
physical path. Neither a slot nor a value at the endpoint is required. -/
inductive ArgumentFields (σ : StateSetting) : σ.Ty → SPath → Path → Prop
  | nil {ty q} : ArgumentFields σ ty [] q
  | index {ty x rest q} : ArgumentFields σ ty (.index x :: rest) q
  | field {ty f i el rest q} : σ.field ty f = some (i, el) → ArgumentFields σ el rest q →
      ArgumentFields σ ty (.field f :: rest) (i :: q)
  | payload {ty v f i el rest q} : σ.payloadField ty v f = some (i, el) → ArgumentFields σ el rest q →
      ArgumentFields σ ty (.payload v f :: rest) (i :: q)

variable {σ : StateSetting} {ty : σ.Ty} {target : SPath} {q : Path}

private theorem no_measure {m : String} {rest : List RStep}
    (pre : RStep.measure m :: rest <+: target.map SStep.code) : False := by
  cases target with
  | nil => cases List.prefix_nil.mp pre
  | cons s tail =>
    have eq := (List.cons_prefix_cons.mp pre).1
    cases s <;> cases eq

private theorem cut_prefix {obs : ObservationPath} {steps : List RowStep}
    (cut : CutAt σ ty obs steps)
    (pre : initialSteps (obs.map observedStep) <+: target.map SStep.code)
    (fields : ArgumentFields σ ty target q) : steps.map RowStep.part <+: q := by
  induction cut generalizing target q with
  | stop => exact List.nil_prefix
  | field atField _ ih =>
    cases fields with
    | nil => cases List.prefix_nil.mp pre
    | index => cases (List.cons_prefix_cons.mp pre).1
    | field other more =>
      obtain ⟨head, tail⟩ := List.cons_prefix_cons.mp pre
      cases head
      cases Option.some.inj (atField.symm.trans other)
      exact List.cons_prefix_cons.mpr ⟨rfl, ih tail more⟩
    | payload => cases (List.cons_prefix_cons.mp pre).1
  | payload atField _ ih =>
    cases fields with
    | nil => cases List.prefix_nil.mp pre
    | index => cases (List.cons_prefix_cons.mp pre).1
    | field => cases (List.cons_prefix_cons.mp pre).1
    | payload other more =>
      obtain ⟨head, tail⟩ := List.cons_prefix_cons.mp pre
      cases head
      cases Option.some.inj (atField.symm.trans other)
      exact List.cons_prefix_cons.mpr ⟨rfl, ih tail more⟩
  | measure => exact (no_measure pre).elim

theorem BelowCut.of_fields {h : Held} {p : Place} {row : List RowEntry} {d : FormalReads}
    {e : RowEntry} {r : RowRegion} {steps : List RStep}
    (entry : e ∈ row) (write : e.cat = .writes) (param : e.path.param = d.parameter)
    (cut : CutSelects σ ty h (r.region (fun _ => none)) e.path)
    (written : writtenAs r steps = true) (pre : staticSteps steps <+: target.map SStep.code)
    (path : placeOf h q = some p)
    (fields : ∀ base keys, h = .ref base keys → ArgumentFields σ ty target q) :
    BelowCut row d h p q := by
  have front := declared_prefix written pre
  cases h with
  | owned => cases path
  | range b es keys =>
    change e.path.steps = [] ∨ ∃ m rest, r.region (fun _ => none) = .measure m :: rest at cut
    rcases cut with empty | ⟨m, rest, eq⟩
    · exact BelowCut.of_range entry write param empty path
    · rw [eq] at front
      exact (no_measure front).elim
  | ref base keys =>
    have prefixPath : e.path.below <+: q := cut_prefix cut front (fields base keys rfl)
    obtain ⟨tail, eq⟩ := prefixPath
    rw [← eq] at path
    have atCut : CutPath e (.ref base keys) e.path.below (base.below e.path.below) := ⟨rfl, rfl⟩
    exact ⟨e, entry, write, param, _, _, tail, atCut, eq.symm,
      Option.some.inj (path.symm.trans (placeOf_append atCut.place tail))⟩

/-- The path information needed from evaluation of one reference operand.
The backing version supplies the type for looking up field offsets. -/
theorem FnRow.argument_cut {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {g : SourceFn} {body : Body R.BodyTy} {pt next : SPt} {before after : List (Act (R.setting src))}
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {a : ArrivalAt (R.setting src)}
    {v : SValuation} {d : FormalReads} {h : Held} {p : Place}
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : pt.fn = g.name)
    (into : SymCode.into (R.symbolic src) next = .continuation pt before info after)
    (state : R.stateAt src pt = some st)
    (cover : CoversUnder (R.setting src) (st.applyAll before) a v)
    {op : String} {t : TableTarget} (table : (R.setting src).rowOp info.callee = some op)
    (mem : t ∈ (tableCall (st.applyAll before) info op).targets)
    (formal : (st.applyAll before).formal? t.src.root = some d) (held : a.capture d = some h)
    (hit : t.place v (evalAll (R.setting src) v (st.applyAll before)) = some (p, q))
    (ordinary : t.target.capture.isRun ≠ true)
    (fields : ∀ base keys, h = .ref base keys → ∀ ty, (st.applyAll before).tyOf t.before = some ty →
      ArgumentFields (R.setting src) ty t.target.path q) :
    BelowCut body.row d h p q := by
  obtain ⟨formed, transfer⟩ := DescribeProof.CallWriteApart.call_formed H.accepts H.reads into state
  have rooted := call_rooted formed
  have path := (table_capture H.laws rooted cover mem formal held hit).2
  obtain ⟨_, _, _, operand, root, srcEq⟩ := table_operand mem
  rw [srcEq] at formal
  change (st.applyAll before).formal? t.target.root = some d at formal
  obtain ⟨region, written, steps, same, pre⟩ := row.argument_region H hg name into state table operand formal ordinary
  have selected := row.selected_static H hg (pre := before) (post := []) (by simpa using transfer) name
  have member := mem_of_lookup _ root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 _ member
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of H.laws agree
  have eq := Option.some.inj ((formal_frame cover rooted member formal parts).1.symm.trans held)
  subst c
  obtain ⟨e, entry, write, param, cut, _⟩ :=
    selected _ _ _ _ formal root parts.verTy region written _ _ h parts.held (fun _ => none)
  exact BelowCut.of_fields entry write param cut same pre path fun base keys ref =>
    fields base keys ref ty parts.verTy

end Kernel.ReferentVersions
