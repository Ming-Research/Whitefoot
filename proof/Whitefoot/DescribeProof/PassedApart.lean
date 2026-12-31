module

public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.HeldReferences.Given

/-!
# A run stays live where another binding is moved [REF-2]

`State.temporariesKept` lets an act take a part of a run formed before a move, where the
run is of a binding of the function's own and the move is of another
(`State.nextRuns`). Such a run selects, and depends on, places of its binding alone
(`run_formed`): its base, its elements and, where it is a part of another run, what that
one depends on. Nothing of it asks that it have elements. So the move ends nothing of it
(`InRoot.spared`), and it is still what the act before gave (`runs_within`).
-/

@[expose] public section


namespace Kernel.DescribeProof.PassedLive

open StateProof StateProof.Growing StateProof.Extend _root_.Kernel.DescribeProof.Formed
  _root_.Kernel.DescribeProof.RootTypes HeldReferences

variable {σ : StateSetting}

/-- The acts of an evaluation leave every root its place. -/
theorem operands_place : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop},
    ArgumentActs acts → st.actsFormed acts = true → ActsTaken σ st acts a b prior out → (∃ v, out v) →
      b.place = a.place
  | [], _, _, _, _, _, _, _, taken, _ => by
    cases taken
    rfl
  | act :: acts, st, a, b, prior, out, evals, formed, taken, some_ => by
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨a', mid, head, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨v, batch, _, covers, _, took⟩ := one_covered head (taken_from later some_)
    exact (operands_place (fun x mem => evals x (List.mem_cons_of_mem _ mem)) rest later some_).trans
      (operand_act_place (evals act List.mem_cons_self) one took (show v.place = a.place from covers.2.1))

/-! ## What a run of an own binding selects and depends on -/

/-- All that a reference selects and depends on is in the root `r`, and no key set is
among it. -/
structure InRoot (r : Root) (h : Held) : Prop where
  places : ∀ q ∈ h.targets.getD [], q.root = r
  base : ∀ b, h.base = some b → b.toPlace.root = r
  keys : h.selectors = []

theorem InRoot.spared {r : Root} {h : Held} (inside : InRoot r h) {p : Place} (ne : p.root ≠ r) :
    h.endedBy (.consume p) = false := by
  refine Bool.eq_false_iff.2 fun ends => ?_
  have off : ∀ q : Place, q.root = r → p.covers q = true → False := fun q root over =>
    ne ((StateProof.covers_iff.1 over).1.symm.trans root)
  unfold Held.endedBy at ends
  rcases Bool.or_eq_true_iff.1 ends with ends | ends
  · obtain ⟨q, hq, over⟩ := List.any_eq_true.1 ends
    exact off q (inside.places q hq) over
  · have ends : (h.base.toList.map (·.toPlace) ++ h.selectors).any (fun q => p.covers q) = true := ends
    rw [inside.keys, List.append_nil] at ends
    obtain ⟨q, hq, over⟩ := List.any_eq_true.1 ends
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    exact off _ (inside.base b (Option.mem_toList.1 hb)) over

/-- A run is in the root of the place its selector applies to, where neither that place
nor the run it is a part of is reached by a key set. -/
theorem selection_within {tc : TypeCells σ.Ty} {s : Store} {b : Place} {ty target : σ.Ty}
    {get : String → Option Held} {c : Capture} {keys : List Place} {g : Held}
    (sel : selectionAt tc s b ty get c keys = some g) (captured : captureTyped σ target c.mode? s b g = true)
    (none_ : keys = []) (parents : ∀ y, c.parent? = some y → ∀ h, get y = some h → h.selectors = []) :
    InRoot b.root g := by
  unfold selectionAt at sel
  split at sel
  case h_2 => cases sel
  next b' es _ =>
    obtain rfl := Option.some.inj sel
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
    obtain ⟨⟨⟨⟨_, base⟩, _⟩, _⟩, within⟩ := captured
    have root : b'.toPlace.root = b.root := (congrArg Place.root base).symm
    refine ⟨fun q mem => ?_, fun x is => ?_, ?_⟩
    · obtain ⟨el, _, within⟩ := (Option.any_eq_true ..).1 within
      have one := List.all_eq_true.1 within q mem
      rw [Bool.and_eq_true] at one
      exact (StateProof.covers_iff.1 one.1).1.trans root
    · obtain rfl := Option.some.inj is
      exact root
    · cases c with
      | interval mode lo hi p =>
        cases p with
        | none => exact none_
        | some y =>
          have each := parents y rfl
          show ((get y).map Held.selectors).getD [] = []
          cases is : get y with
          | none => rfl
          | some h => exact each h is
      | _ => exact none_

/-- The place a run of an ordinary root is of is in the root's place, and no key set leads
there. -/
theorem ordinary_base {st : State σ} {v : SValuation} {a : ArrivalAt σ} {root ver : String} {p b : Place}
    {source : Held} {path : SPath} (formal : st.formal? root = none) (at_ : a.place root = some p)
    (from_ : rootSource st a root = some source) (base : runBase σ st v a ver p source path = some b) :
    source.selectors = [] ∧ b.root = p.root := by
  unfold rootSource at from_
  rw [formal] at from_
  dsimp only at from_
  rw [at_] at from_
  have from_ : some (Held.ref p) = some source := from_
  obtain rfl := Option.some.inj from_
  refine ⟨rfl, ?_⟩
  unfold runBase at base
  split at base
  · rw [Option.some.inj base]
  · obtain ⟨t, _, sel⟩ := Option.bind_eq_some_iff.1 base
    exact (StateProof.covers_iff.1 (HeldReferences.selected_covers sel)).1

/-- The name `x.1` is a value of the state, and what it holds is in the place of the own
binding `x.2`. -/
def RunWithin (st : State σ) (a : ArrivalAt σ) (v : SValuation) (x : String × String) : Prop :=
  st.has x.1 = true ∧ referentBinding x.2 = none ∧ ∃ p, a.place x.2 = some p ∧
    ∀ h, contentIn (evalAll σ v st) x.1 = some h → InRoot p.root h

private theorem canonical_parent (f : String → String) (c : Capture) :
    (c.canonical f).parent? = c.parent?.map f := by
  cases c <;> rfl

/-- The run an act forms of an own binding is in that binding. The run it is a part of, if
any, brings no key set. -/
theorem run_formed (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (formed : act.formedIn st = true)
    {runs : List (String × String)} {x : String × String} (own : st.ownRun? runs act = some x) {a b : ArrivalAt σ}
    {u z : SValuation} (taken : ActTaken σ st u a b act) (output : ActOutput st act u z)
    (old : ∀ y ∈ runs, RunWithin st a u y) :
    (st.perform act).canon x.1 = x.1 ∧ RunWithin (st.perform act) b z x := by
  obtain ⟨name, root⟩ := x
  obtain ⟨len, path, t, sel, e, eq, formal, plain, parents⟩ := State.ownRun_formed own
  change act = .formRange name len root path t sel e at eq
  change st.formal? root = none at formal
  change referentBinding root = none at plain
  change ∀ y, sel.parent? = some y → (st.canon y, root) ∈ runs at parents
  subst eq
  obtain ⟨adds, wT⟩ := perform_addsWF laws w _ formed
  obtain ⟨_, _, has⟩ := form_names formed (.inr (.inl ⟨len, root, path, t, sel, e, rfl⟩))
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, rangeOk⟩, ops⟩, _⟩, _, selOk⟩ := parts
  have sub : path.subscripts.all st.readsVal = true := by
    unfold State.referenceRange at rangeOk
    rw [Bool.and_eq_true] at rangeOk
    exact rangeOk.1
  have same := HeldReferences.quiet_same (act := .formRange name len root path t sel e) rfl taken
  subst same
  obtain ⟨_, _, ranged, _⟩ := taken
  obtain ⟨tc, ver, bt, p, source, b0, g, _, hr, _, at_, hs, hb, selection, owned, target, _, _, _, captured⟩ :=
    rangeAt_parts ranged
  have isRun : (sel.canonical st.canon).isRun = true := by
    cases sel <;> first
      | (cases selOk; done)
      | rfl
  obtain ⟨noKeys, based⟩ := ordinary_base formal at_ hs hb
  have inside : InRoot b0.root g := by
    refine selection_within selection captured noKeys fun y is h content => ?_
    rw [canonical_parent] at is
    obtain ⟨ref, from_, rfl⟩ := Option.map_eq_some_iff.1 is
    obtain ⟨_, _, _, _, within⟩ := old _ (parents ref from_)
    exact (within h content).keys
  have node : (st.perform (.formRange name len root path t sel e)).node? name = some ⟨name, .val (.ref
      [⟨[], root, ver, path.canonical st.canon, sel.canonical st.canon, st.projectionOf root, none, false, false⟩]), t⟩ := by
    show (st.formRange name len root path t sel (st.canonTerm e)).node? name = _
    unfold State.formRange
    rw [hr]
    exact RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  have mem := (node?_mem node).1
  have isVal : (st.perform (.formRange name len root path t sel e)).isVal name = true :=
    isVal_iff.2 ⟨_, _, node, rfl⟩
  refine ⟨wT.canon has, has, plain, p, at_, fun h content => ?_⟩
  have given := given_of_node w.wellFormed wT.wellFormed adds.nodes mem (output.2 name isVal).symm
    (fun x hx => by
      rw [List.mem_singleton.1 hx]
      exact rootTarget_ok w hr sub ops)
    (tg := ⟨[], root, ver, path.canonical st.canon, sel.canonical st.canon, st.projectionOf root, none, false, false⟩)
    rfl content
  obtain rfl := given_run isRun owned given
  rw [← based]
  exact inside

/-! ## The runs along the acts of an evaluation -/

/-- The runs `State.temporariesKept` lists after some acts. -/
def runsAfter : State σ → List (String × String) → List (Act σ) → List (String × String)
  | _, runs, [] => runs
  | st, runs, act :: acts => runsAfter (st.perform act) (st.nextRuns runs act) acts

theorem runs_step (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (is : argumentAct act = true)
    (formed : act.formedIn st = true) {a b : ArrivalAt σ} {u z : SValuation} (cover : CoversUnder σ st a u)
    (taken : ActTaken σ st u a b act) (output : ActOutput st act u z) {runs : List (String × String)}
    (old : ∀ y ∈ runs, RunWithin st a u y) : ∀ x ∈ st.nextRuns runs act, RunWithin (st.perform act) b z x := by
  obtain ⟨adds, after⟩ := perform_addsWF laws w act formed
  have places := operand_act_place is formed taken cover.2.1
  have move : ∀ x, RunWithin st a u x → RunWithin (st.perform act) b z x := by
    rintro x ⟨has, plain, p, at_, within⟩
    refine ⟨has_of_sub adds.nodes has, plain, p, by rw [places]; exact at_, fun h content => within h ?_⟩
    rw [← HeldReferences.content_kept w.wellFormed after.wellFormed adds.nodes output.1 has]
    exact content
  intro x mem
  unfold State.nextRuns at mem
  split at mem
  · exact move x (old x (List.mem_filter.1 mem).1)
  · split at mem
    · cases mem
    · rcases List.mem_append.1 mem with new | mem
      · obtain ⟨y, own, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 new)
        obtain ⟨same, within⟩ := run_formed laws w formed own taken output old
        rw [same]
        exact within
      · exact move x (old x mem)

/-- Each run still listed holds what the act that formed it gave, in its binding's place. -/
theorem runs_within (laws : StateLaws σ) {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} {runs : List (String × String)} (w : WF st) (formed : st.actsFormed acts = true)
    (evals : ArgumentActs acts) (taken : ActsTaken σ st acts a b prior out)
    (old : ∀ v, prior v → CoversUnder σ st a v → ∀ x ∈ runs, RunWithin st a v x) :
    ∀ v, out v → CoversUnder σ (st.applyAll acts) b v → ∀ x ∈ runsAfter st runs acts, RunWithin (st.applyAll acts) b v x := by
  induction acts generalizing st a prior runs with
  | nil =>
    cases taken
    exact old
  | cons act acts ih =>
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨_, _, from_, later⟩ := FormsProof.taken_cons taken
    refine ih (runs := st.nextRuns runs act) (RootTypes.perform_wf laws w one) rest
      (fun x mem => evals x (List.mem_cons_of_mem _ mem)) later fun z hz _ => ?_
    obtain ⟨u, batch, holds, cover, fresh, took, output⟩ := from_ z hz
    refine runs_step laws w (evals act List.mem_cons_self) one (coversUnder_supply batch fresh cover) took output
      fun x mem => ?_
    obtain ⟨has, plain, p, at_, within⟩ := old u holds cover x mem
    exact ⟨has, plain, p, at_, by rw [evalAll_supply u st batch fresh]; exact within⟩

/-- Of the acts, those that can end a reference consume a binding whole, and none of them
the binding `r`. -/
def MovesBeside (r : String) (acts : List (Act σ)) : Prop :=
  ∀ s ∈ acts, s.mayEnd = true → ∃ root ver, s = .write root [] .consumed ver ∧ root ≠ r

/-- A run listed after some acts was listed before them, or one of them formed it, and since
then only other bindings were moved. -/
theorem runs_split {first : List (Act σ)} {st : State σ} {runs : List (String × String)} {x : String × String}
    (mem : x ∈ runsAfter st runs first) : (x ∈ runs ∧ MovesBeside x.2 first) ∨
      ∃ before name len root path ty sel e since,
        first = before ++ .formRange name len root path ty sel e :: since ∧ MovesBeside x.2 since ∧
          ((st.applyAll before).perform (.formRange name len root path ty sel e)).canon name = x.1 := by
  induction first generalizing st runs with
  | nil => exact .inl ⟨mem, fun _ h => nomatch h⟩
  | cons act first ih =>
    rcases ih (st := st.perform act) (runs := st.nextRuns runs act) mem with
      ⟨old, moves⟩ | ⟨before, name, len, root, path, ty, sel, e, since, rfl, moves, is⟩
    · unfold State.nextRuns at old
      split at old
      · next root is =>
        obtain ⟨ver, eq⟩ := Act.consumes_write is
        obtain ⟨old, keep⟩ := List.mem_filter.1 old
        have ne : x.2 ≠ root := bne_iff_ne.1 (Bool.and_eq_true_iff.1 keep).1
        refine .inl ⟨old, fun s mem ends => ?_⟩
        rcases List.mem_cons.1 mem with here | mem
        · exact ⟨root, ver, here.trans eq, ne.symm⟩
        · exact moves s mem ends
      · split at old
        · cases old
        · next quiet =>
          rcases List.mem_append.1 old with new | old
          · obtain ⟨y, own, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 new)
            obtain ⟨len, path, ty, sel, e, rfl, _⟩ := State.ownRun_formed own
            exact .inr ⟨[], y.1, len, y.2, path, ty, sel, e, first, rfl, moves, rfl⟩
          · refine .inl ⟨old, fun s mem ends => ?_⟩
            rcases List.mem_cons.1 mem with here | mem
            · rw [here] at ends
              exact absurd ends quiet
            · exact moves s mem ends
    · exact .inr ⟨act :: before, name, len, root, path, ty, sel, e, since, rfl, moves, is⟩

end Kernel.DescribeProof.PassedLive
