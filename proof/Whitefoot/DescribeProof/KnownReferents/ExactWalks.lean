module

public import Whitefoot.DescribeProof.KnownReferents.ExactRuns
public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# A walk over acts keeps where each run starts (part L8, #2272)

The source fixes which bindings refer to a run whose start its own acts keep
(`Fixes.run`), and `RunMade` has the acts that give such a run. After each part of a list
of acts the walk admits, the state says of each such binding that it holds an `ExactRun`
(`WalksFrom.runs`): the run is formed of storage, or divides, slices or copies one the
state already says this of.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting} {F : Fixes} {types : String → σ.Ty → Prop} {st T : State σ}

/-- The run a parameter was passed, by the root its binding refers to. -/
def Fixes.passedRun (F : Fixes) (R : String) : Option String :=
  (F.known.lookup R).bind fun d => d.mode.map fun _ => d.capture

theorem passedRun_state (wf : WF st) (g : Good F st) (R : String) : F.passedRun R = st.projectionOf R := by
  unfold State.projectionOf
  rw [formal_known wf, g.known]
  unfold Fixes.passedRun
  cases F.known.lookup R with
  | none => rfl
  | some d =>
    show (d.mode.map fun _ => d.capture) = (do guard d.mode.isSome; return d.capture)
    cases d.mode <;> rfl

/-- The value `v` names is of a run whose start is a fixed place. -/
def ExactName (F : Fixes) (types : String → σ.Ty → Prop) (st : State σ) (v : String) : Prop :=
  ∃ root path, ExactRun types F.passedRun st root path (st.canon v)

/-- Each binding the source knows to refer to such a run holds one. -/
def Runs (F : Fixes) (types : String → σ.Ty → Prop) (st : State σ) : Prop :=
  ∀ r ver, F.run r → st.rootVer r = some ver →
    ∃ x ty ts root path, FixedValue st ver x ty ts ∧ ExactRun types F.passedRun st root path x

theorem ExactRun.value {proj : String → Option String} {root x : String} {path : SPath}
    (h : ExactRun types proj st root path x) : ∃ ts ty, st.node? x = some ⟨x, .val (.ref ts), ty⟩ ∧ ts ≠ [] ∧
      ∀ t ∈ ts, RunTarget types proj st root path x t := by
  cases h with
  | mk _ ts ty node nonempty each _ => exact ⟨ts, ty, node, nonempty, each⟩

theorem named_targets (wf : WF st) {v : String} {ts : List RefTarget} {ty : σ.Ty}
    (node : st.node? (st.canon v) = some ⟨st.canon v, .val (.ref ts), ty⟩) : st.targetsOf st.nodes.length v = ts := by
  have at_ : st.targetsOf st.nodes.length (st.canon v) = ts :=
    ReadKey.targetsOf_node wf.wellFormed (node?_mem node).1
  have canon := node_alias wf node
  rw [← at_]
  cases st.nodes.length with
  | zero => rfl
  | succ n =>
    unfold State.targetsOf State.targetsVia
    rw [canon]

theorem ExactName.kept {v : String} (h : ExactName F types st v) (keeps : RootTypes.Keeps st T) :
    ExactName F types T v := by
  obtain ⟨root, path, exact_⟩ := h
  obtain ⟨ts, ty, node, _⟩ := exact_.value
  have named : RootTypes.valueTy st v = some ty := Extend.tyOf_of_node? node
  refine ⟨root, path, ?_⟩
  rw [keeps.names.canon (RootTypes.known_of_ty named)]
  exact exact_.kept keeps.nodes

theorem Runs.same (h : Runs F types st) (same : Same F st T) : Runs F types T := by
  intro r ver run hv
  obtain ⟨x, ty, ts, root, path, fixed, exact_⟩ := h r ver run ((same.roots r (.inr (.inr run))).symm.trans hv)
  exact ⟨x, ty, ts, root, path, fixed.kept same.nodes, exact_.kept same.nodes⟩

theorem calm_runs (laws : StateLaws σ) (wf : WF st) (g : Good F st) (h : Runs F types st) {a : Act σ}
    (calm : Calm F a) (formed : a.formedIn st = true) : Runs F types (st.perform a) := by
  cases plain : Formed.lets a with
  | false => exact h.same (calm_same laws wf g calm formed plain)
  | true =>
    obtain ⟨root, rfl⟩ : ∃ root, a = .leave root := by
      cases a <;> simp [Formed.lets] at plain ⊢
    have nodes := (RootTypes.keeps_act laws wf formed).nodes
    intro r ver run hv
    have hv : (st.leave root).rootVer r = some ver := hv
    have mem : (r, ver) ∈ st.roots.filter (·.1 != root) := mem_of_lookup _ hv
    have ne : r ≠ root := bne_iff_ne.1 (List.mem_filter.1 mem).2
    have same : (st.leave root).rootVer r = st.rootVer r := lookup_filter_ne root r ne st.roots
    obtain ⟨x, ty, ts, R, path, fixed, exact_⟩ := h r ver run (same.symm.trans hv)
    exact ⟨x, ty, ts, R, path, fixed.kept nodes, exact_.kept nodes⟩

theorem declare_runs (laws : StateLaws σ) (wf : WF st) (h : Runs F types st) {x r v ver : String}
    (formed : (Act.declare x r v ver : Act σ).formedIn st = true) (value : F.run r → ExactName F types st v) :
    Runs F types (st.perform (.declare x r v ver)) := by
  have nodes := (RootTypes.keeps_act laws wf formed).nodes
  obtain ⟨_, _, _, roots, _⟩ := declare_state formed
  intro r' ver' run hv
  by_cases e : r' = r
  · subst e
    obtain ⟨root, path, exact_⟩ := value run
    obtain ⟨ts, ty, node, some_, _⟩ := exact_.value
    have fresh : st.has ver = false := by
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      exact (fresh_name formed.1.1).new
    obtain ⟨bound, version, value⟩ := declare_holds (x := x) (r := r') rfl node fresh
    have bound : (st.perform (.declare x r' v ver)).rootVer r' = some ver := bound
    cases bound.symm.trans hv
    exact ⟨_, ty, ts, root, path, ⟨version, value, some_⟩, exact_.kept nodes⟩
  · have old : st.rootVer r' = some ver' := by
      have hv := hv
      unfold State.rootVer at hv ⊢
      rw [roots, List.lookup_cons, beq_eq_false_iff_ne.2 e, lookup_filter_ne r r' e] at hv
      exact hv
    obtain ⟨x, ty, ts, R, path, fixed, exact_⟩ := h r' ver' run old
    exact ⟨x, ty, ts, R, path, fixed.kept nodes, exact_.kept nodes⟩

/-! ## The acts that give a run -/

theorem read_exact (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : Good F st) (h : Runs F types st)
    {v y : String} (run : F.run y) (formed : (Act.read v y [] : Act σ).formedIn st = true) :
    ExactName F types (st.perform (.read v y [])) v := by
  obtain ⟨vy, hv⟩ := read_version formed
  obtain ⟨x, ty, ts, root, path, fixed, exact_⟩ := h y vy run hv
  obtain ⟨canon, _⟩ := fixed.read laws wf formed (S.formal_none wf g (.inr (.inr run))) hv
  refine ⟨root, path, ?_⟩
  rw [canon]
  exact exact_.kept (RootTypes.keeps_act laws wf formed).nodes

/-- A binding of the whole of a root, or of a fixed part, holds no run but the one its
parameter was passed. -/
theorem read_start (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : Good F st) {v y : String}
    (from_ : (∃ R, F.refers y R) ∨ F.part y) (formed : (Act.read v y [] : Act σ).formedIn st = true) :
    OffRuns (st.perform (.read v y [])) v ∨ ExactName F types (st.perform (.read v y [])) v := by
  rcases from_ with ⟨R, refers⟩ | part
  · obtain ⟨vy, hv⟩ := read_version formed
    obtain ⟨_, x, t, ty, version, value, atRoot, whole, _, _, capture, passed⟩ := g.held y R vy refers hv
    have fixed : FixedValue st vy x ty [t] := ⟨version, value, List.cons_ne_nil _ _⟩
    obtain ⟨canon, node, _⟩ := fixed.read laws wf formed (S.formal_none wf g (F.whole_of refers)) hv
    cases run : t.capture.isRun with
    | false =>
      exact .inl ⟨x, ty, [t], canon, node, List.cons_ne_nil _ _, fun u mem => by rw [List.mem_singleton.1 mem, run]⟩
    | true =>
      obtain ⟨d, known, is⟩ := passed run
      refine .inr ⟨R, [], ?_⟩
      rw [canon]
      unfold Fixes.capture at capture
      rw [known, Option.bind_some] at capture
      cases mode : d.mode with
      | none =>
        rw [mode] at capture
        rw [capture] at run
        cases run
      | some m =>
        rw [mode] at capture
        exact formal_exact node atRoot whole capture (by
          unfold Fixes.passedRun
          rw [known, Option.bind_some, mode, Option.map_some, is])
  · exact .inl (makes_off laws S wf g (.inr (.inr ⟨y, rfl, part⟩)) formed)

theorem OffRuns.divides (wf : WF st) {name len root x lo hi : String} {path : SPath} {ty : σ.Ty} {mode : RangeMode}
    {e : Term} (off : OffRuns st x)
    (formed : (Act.formRange name len root path ty (.interval mode lo hi (some x)) e).formedIn st = true) : False := by
  obtain ⟨_, _, ts, rfl, node, nonempty, plain⟩ := off
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have all := formed.2.2.2
  rw [named_targets wf node] at all
  obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have one := List.all_eq_true.1 all t mem
  simp only [Bool.and_eq_true, beq_iff_eq] at one
  have no := plain t mem
  unfold Capture.isRun at no
  rw [one.1.1.2] at no
  cases no

theorem divides_exact (laws : StateLaws σ) (wf : WF st) (g : Good F st) (typed : RootTypes.Typed types st)
    {name len root : String} {path : SPath} {ty : σ.Ty} {sel : Capture} {e : Term}
    (formed : (Act.formRange name len root path ty sel e).formedIn st = true)
    (from_ : ∀ mode lo hi y, sel = .interval mode lo hi (some y) → ExactName F types st y) :
    ExactName F types (st.perform (.formRange name len root path ty sel e)) name := by
  have made := formRange_exact laws wf formed typed (passedRun_state wf g root) from_
  refine ⟨root, path.canonical st.canon, ?_⟩
  rw [(made.targets (RootTypes.perform_wf laws wf formed)).1]
  exact made

theorem slice_exact (laws : StateLaws σ) (wf : WF st) {name len x lo hi : String} {ty : σ.Ty} {mode : RangeMode}
    {e : Term} (formed : (Act.slice name len x mode lo hi ty e).formedIn st = true) (h : ExactName F types st x) :
    ExactName F types (st.perform (.slice name len x mode lo hi ty e)) name := by
  obtain ⟨root, path, exact_⟩ := h
  obtain ⟨ts, tx, node, _, each⟩ := exact_.value
  have source := FixedSource.slice formed
  rw [named_targets wf node] at source
  have nodes := (RootTypes.keeps_act laws wf formed).nodes
  have shape : ∀ t ∈ ts.filterMap (st.sliceTarget (st.canon x) mode (st.canon lo) (st.canon hi)),
      t.root = root ∧ t.path = path ∧ t.capture = .interval mode (st.canon lo) (st.canon hi) (some (st.canon x)) := by
    intro t mem
    obtain ⟨u, inside, made⟩ := List.mem_filterMap.1 mem
    unfold State.sliceTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    exact ⟨(each u inside).atRoot, (each u inside).steps, rfl⟩
  refine ⟨root, path, ?_⟩
  rw [source.canon]
  refine .mk name _ ty source.node source.nonempty (fun t mem => ?_) (fun t mem mode' lo' hi' y eq => ?_)
  · obtain ⟨at_, steps, capture⟩ := shape t mem
    exact ⟨at_, steps, .inl ⟨_, _, _, _, capture⟩⟩
  · rw [(shape t mem).2.2] at eq
    cases eq
    exact exact_.kept nodes

/-- No part of a run with no step below it is formed. -/
theorem ExactName.again (wf : WF st) {name x : String} {ty : σ.Ty} (h : ExactName F types st x)
    (formed : (Act.refPart name x [] ty).formedIn st = true) : False := by
  obtain ⟨root, path, exact_⟩ := h
  obtain ⟨ts, tx, node, nonempty, each⟩ := exact_.value
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have all := formed.2
  rw [named_targets wf node] at all
  obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have starts := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 all t mem)).1
  rw [(each t mem).isRun] at starts
  cases (st.tyOf (st.canon x)).bind σ.referent <;>
    simp [State.offsetHeld, State.startsAtOffset, StateSetting.entriesLength] at starts

/-- What holds after each part of a list of acts. -/
def AtParts (st : State σ) (as : List (Act σ)) (P : State σ → Prop) : Prop :=
  ∀ pre post, as = pre ++ post → P (st.applyAll pre)

theorem AtParts.left {P : State σ → Prop} {as bs : List (Act σ)} (h : AtParts st (as ++ bs) P) : AtParts st as P :=
  fun pre post eq => h pre (post ++ bs) (by rw [eq, List.append_assoc])

theorem AtParts.right {P : State σ → Prop} {as bs : List (Act σ)} (h : AtParts st (as ++ bs) P) :
    AtParts (st.applyAll as) bs P := fun pre post eq => by
  rw [← RootTypes.applyAll_append]
  exact h (as ++ pre) post (by rw [eq, List.append_assoc])

theorem AtParts.all {P : State σ → Prop} {as : List (Act σ)} (h : AtParts st as P) : P (st.applyAll as) :=
  h as [] (List.append_nil _).symm

theorem RunMade.exact_ (laws : StateLaws σ) (S : F.Sound) {as : List (Act σ)} {v : String} (h : RunMade F as v) :
    ∀ {st : State σ}, WF st → st.actsFormed as = true → AtParts st as (Good F) → AtParts st as (Runs F types) →
      AtParts st as (RootTypes.Typed types) → ExactName F types (st.applyAll as) v := by
  induction h with
  | @later as v bs _ ih =>
    intro st wf formed good runs typed
    obtain ⟨f1, f2⟩ := RootTypes.formed_append formed
    rw [RootTypes.applyAll_append]
    exact (ih wf f1 good.left runs.left typed.left).kept (RootTypes.keeps_acts laws (RootTypes.applyAll_wf laws wf f1) f2)
  | @copy as v y run =>
    intro st wf formed good runs typed
    obtain ⟨f1, f2⟩ := RootTypes.formed_append formed
    rw [RootTypes.applyAll_append]
    exact read_exact laws S (RootTypes.applyAll_wf laws wf f1) good.left.all runs.left.all run (RootTypes.formed_one f2)
  | storage of_ =>
    intro st wf formed good runs typed
    obtain ⟨f1, f2⟩ := RootTypes.formed_append formed
    rw [RootTypes.applyAll_append]
    exact divides_exact laws (RootTypes.applyAll_wf laws wf f1) good.left.all typed.left.all (RootTypes.formed_one f2)
      fun mode lo hi y eq => absurd eq (of_ mode lo hi y)
  | divided _ ih =>
    intro st wf formed good runs typed
    obtain ⟨f1, f2⟩ := RootTypes.formed_append formed
    rw [RootTypes.applyAll_append]
    refine divides_exact laws (RootTypes.applyAll_wf laws wf f1) good.left.all typed.left.all (RootTypes.formed_one f2) ?_
    intro mode lo hi y eq
    cases eq
    exact ih wf f1 good.left runs.left typed.left
  | @passed pre post v len root x y lo hi path ty mode e from_ =>
    intro st wf formed good runs typed
    obtain ⟨f1, f2⟩ := RootTypes.formed_append formed
    obtain ⟨p1, p2⟩ := RootTypes.formed_append f1
    have last := RootTypes.formed_one f2
    have w1 := RootTypes.applyAll_wf laws wf p1
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1
      (show ((Act.read x y []).formedIn (st.applyAll pre) &&
        ((st.applyAll pre).perform (.read x y [])).actsFormed post) = true from p2)
    have w2 := RootTypes.perform_wf laws w1 one
    have w3 := RootTypes.applyAll_wf laws wf f1
    have start := read_start (types := types) laws S w1 good.left.left.all from_ one
    have whole : st.applyAll (pre ++ .read x y [] :: post) =
        ((st.applyAll pre).perform (.read x y [])).applyAll post := by
      rw [RootTypes.applyAll_append]
      rfl
    rw [RootTypes.applyAll_append]
    refine divides_exact laws w3 good.left.all typed.left.all last ?_
    intro mode' lo' hi' z eq
    cases eq
    rcases start with off | exact_
    · have off := off.acts laws w2 rest
      rw [← whole] at off
      exact (off.divides w3 last).elim
    · have exact_ := exact_.kept (RootTypes.keeps_acts laws w2 rest)
      rw [← whole] at exact_
      exact exact_
  | slice _ ih =>
    intro st wf formed good runs typed
    obtain ⟨f1, f2⟩ := RootTypes.formed_append formed
    rw [RootTypes.applyAll_append]
    exact slice_exact laws (RootTypes.applyAll_wf laws wf f1) (RootTypes.formed_one f2)
      (ih wf f1 good.left runs.left typed.left)
  | again _ ih =>
    intro st wf formed good runs typed
    obtain ⟨f1, f2⟩ := RootTypes.formed_append formed
    exact ((ih wf f1 good.left runs.left typed.left).again (RootTypes.applyAll_wf laws wf f1)
      (RootTypes.formed_one f2)).elim

/-- After each part of such a list each binding of a run holds an exact one. `apart` says
that no binding is of a run and of a fixed part. -/
theorem WalksFrom.runs (laws : StateLaws σ) (S : F.Sound) (apart : ∀ r, F.run r → ¬ F.part r)
    {ok : String → Prop} {as : List (Act σ)} (h : WalksFrom F ok as) :
    ∀ {st : State σ}, WF st → Good F st → (∀ v, ok v → OffRuns st v) → st.actsFormed as = true →
      AtParts st as (RootTypes.Typed types) → Runs F types st → AtParts st as (Runs F types) := by
  induction h with
  | nil =>
    intro st _ _ _ _ _ h pre post eq
    cases (List.append_eq_nil_iff.1 eq.symm).1
    exact h
  | @calm ok a as calm _ ih =>
    intro st wf g given formed typed h pre post eq
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (a.formedIn st && (st.perform a).actsFormed as) = true from formed)
    cases pre with
    | nil => exact h
    | cons b pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact ih (RootTypes.perform_wf laws wf h1) (calm_good laws S wf g calm h1)
        (fun v old => old.elim (fun makes => makes_off laws S wf g makes h1) fun old => (given v old).act laws wf h1)
        h2 (AtParts.right (as := [a]) typed) (calm_runs laws wf g h calm h1) pre post rest
  | @pair ok b d as calm pair _ ih =>
    intro st wf g given formed typed h pre post eq
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
      (show (b.formedIn st && (st.perform b).actsFormed (d :: as)) = true from formed)
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1
      (show (d.formedIn (st.perform b) && ((st.perform b).perform d).actsFormed as) = true from h2)
    have w1 := RootTypes.perform_wf laws wf h1
    have r1 := calm_runs laws wf g h calm h1
    have r2 : Runs F types ((st.perform b).perform d) := by
      obtain ⟨x, r, v, ver, rfl, _, off, _⟩ := pair
      exact declare_runs laws w1 r1 h2 fun run => absurd run off.2
    cases pre with
    | nil => exact h
    | cons b' pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      cases pre with
      | nil => exact r1
      | cons d' pre =>
        obtain ⟨rfl, last⟩ := List.cons.inj rest
        exact ih (RootTypes.perform_wf laws w1 h2) (pair_good laws S wf g calm pair h1 h2)
          (fun v old => ((given v old).act laws wf h1).act laws w1 h2) h3
          (AtParts.right (as := [b, d]) typed) r2 pre post last
  | @part ok x r v ver as part version off made _ ih =>
    intro st wf g given formed typed h pre post eq
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
      (show ((Act.declare x r v ver).formedIn st && (st.perform (.declare x r v ver)).actsFormed as) = true from formed)
    cases pre with
    | nil => exact h
    | cons b pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact ih (RootTypes.perform_wf laws wf h1) (part_good laws wf g version off (given v made) h1)
        (fun v old => (given v old).act laws wf h1) h2 (AtParts.right (as := [.declare x r v ver]) typed)
        (declare_runs laws wf h h1 fun run => absurd part (apart r run)) pre post rest
  | @run ok x r v ver before as first run version off part made _ ih0 ih =>
    intro st wf g given formed typed h pre post eq
    obtain ⟨h0, formed⟩ := RootTypes.formed_append formed
    have before_ := ih0 wf g given h0 typed.left h
    rcases cut_around eq with ⟨rest, eq⟩ | ⟨more, rfl, last⟩
    · exact before_ pre rest eq
    have good := first.good laws S wf g given h0
    obtain ⟨w1, g1⟩ := good before [] (List.append_nil _).symm
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
      (show ((Act.declare x r v ver).formedIn (st.applyAll before) &&
        ((st.applyAll before).perform (.declare x r v ver)).actsFormed as) = true from formed)
    have value := made.exact_ laws S wf h0 (fun pre post eq => (good pre post eq).2) before_ typed.left
    rw [RootTypes.applyAll_append]
    exact ih (RootTypes.perform_wf laws w1 h1) (run_good laws w1 g1 version off part h1)
      (fun v old => ((given v old).acts laws wf h0).act laws w1 h1) h2
      (AtParts.right (as := [.declare x r v ver]) typed.right) (declare_runs laws w1 before_.all h1 fun _ => value)
      more post last

theorem Walks.runs (laws : StateLaws σ) (S : F.Sound) (apart : ∀ r, F.run r → ¬ F.part r) {as : List (Act σ)}
    (h : Walks F as) (wf : WF st) (g : Good F st) (formed : st.actsFormed as = true)
    (typed : AtParts st as (RootTypes.Typed types)) (runs : Runs F types st) : AtParts st as (Runs F types) :=
  WalksFrom.runs laws S apart h wf g (fun _ => False.elim) formed typed runs

end Kernel.DescribeProof.KnownReferents
