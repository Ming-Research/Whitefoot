module

public import Whitefoot.DescribeProof.KnownReferents.FixedSources
public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.StateProof.ReadKey

/-!
# The runs that start at a fixed place (part L8, #2272)

A run can be divided any number of times, and each division names the reference divided.
`ExactRun` says of a reference value that every way back through these divisions ends at a
run formed of the storage at one place, or at the run a parameter was passed. A run of
storage inside an element of another run is none of these: its target names the other
run's place, which is not where it starts.

The property speaks of nodes alone, so it holds in every later state (`ExactRun.kept`).
The act that forms a run of a fixed place gives it (`formRange_exact`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

/-- The capture is of a run of storage: an interval taken of no reference, a page, a
segment or all segments. -/
def OfStorage : Capture → Prop
  | .interval _ _ _ none | .page _ | .segment _ | .all => True
  | _ => False

/-- The target `t` of the reference value `x` is of a run at the place `path` below `root`:
a division of another reference, the run the parameter `root` was passed, or one of the
storage there, in a version of the root's type. `types` relates each root to its type,
and `proj` gives the reference whose elements a root's paths start from. -/
structure RunTarget (types : String → σ.Ty → Prop) (proj : String → Option String) (st : State σ) (root : String)
    (path : SPath) (x : String) (t : RefTarget) : Prop where
  atRoot : t.root = root
  steps : t.path = path
  kind : (∃ mode lo hi y, t.capture = .interval mode lo hi (some y)) ∨
    ((∃ mode, t.capture = .formal mode) ∧ path = [] ∧ proj root = some x) ∨
    (OfStorage t.capture ∧ t.projection = proj root ∧ ∃ ty, st.tyOf t.ver = some ty ∧ types root ty)

/-- The reference value `x` is of a run that starts at the place `path` below `root`. -/
inductive ExactRun (types : String → σ.Ty → Prop) (proj : String → Option String) (st : State σ) (root : String)
    (path : SPath) : String → Prop
  | mk (x : String) (ts : List RefTarget) (ty : σ.Ty) (node : st.node? x = some ⟨x, .val (.ref ts), ty⟩)
      (nonempty : ts ≠ []) (each : ∀ t ∈ ts, RunTarget types proj st root path x t)
      (divided : ∀ t ∈ ts, ∀ mode lo hi y, t.capture = .interval mode lo hi (some y) →
        ExactRun types proj st root path y) :
      ExactRun types proj st root path x

variable {types : String → σ.Ty → Prop} {proj : String → Option String} {st T : State σ} {root x : String}
  {path : SPath}

theorem RunTarget.kept (k : NodesKept st T) {t : RefTarget} (h : RunTarget types proj st root path x t) :
    RunTarget types proj T root path x t := by
  refine ⟨h.atRoot, h.steps, ?_⟩
  rcases h.kind with divided | formal | ⟨of_, same, ty, typed, is⟩
  · exact .inl divided
  · exact .inr (.inl formal)
  · exact .inr (.inr ⟨of_, same, ty, k.tyOf ty typed, is⟩)

theorem ExactRun.kept (k : NodesKept st T) (h : ExactRun types proj st root path x) :
    ExactRun types proj T root path x := by
  induction h with
  | mk x ts ty node nonempty each _ ih =>
    exact .mk x ts ty (k _ _ node) nonempty (fun t mem => (each t mem).kept k) ih

/-- Each target of the value is a run. -/
theorem RunTarget.isRun {t : RefTarget} (h : RunTarget types proj st root path x t) : t.capture.isRun = true := by
  rcases h.kind with ⟨_, _, _, _, eq⟩ | ⟨⟨_, eq⟩, _⟩ | ⟨of_, _⟩
  · rw [eq]
    rfl
  · rw [eq]
    rfl
  · cases kind : t.capture with
    | interval | page | segment | all => rfl
    | plain | formal | saved | element | entries =>
      rw [kind] at of_
      exact False.elim of_

/-- The value names itself, and its targets are those of its node. -/
theorem ExactRun.targets (wf : WF st) (h : ExactRun types proj st root path x) :
    st.canon x = x ∧ ∃ t ∈ st.targetsOf st.nodes.length x, RunTarget types proj st root path x t := by
  cases h with
  | mk _ ts ty node nonempty each _ =>
    refine ⟨node_alias wf node, ?_⟩
    obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    have eq : st.targetsOf st.nodes.length x = ts := ReadKey.targetsOf_node wf.wellFormed (node?_mem node).1
    exact ⟨t, by rw [eq]; exact mem, each t mem⟩

/-- What a parameter was passed, where it was passed a run. -/
theorem formal_exact {t : RefTarget} {ty : σ.Ty} {mode : RangeMode} (node : st.node? x = some ⟨x, .val (.ref [t]), ty⟩)
    (at_ : t.root = root) (whole : t.path = []) (capture : t.capture = .formal mode) (from_ : proj root = some x) :
    ExactRun types proj st root [] x := by
  refine .mk x [t] ty node (List.cons_ne_nil _ _) (fun u mem => ?_) (fun u mem m lo hi y eq => ?_)
  · rw [List.mem_singleton.1 mem]
    exact ⟨at_, whole, .inr (.inl ⟨⟨mode, capture⟩, rfl, from_⟩)⟩
  · rw [List.mem_singleton.1 mem, capture] at eq
    cases eq

/-- The act that divides a run at a place below a root is formed only where each target of
the run is of the same root and the same path. -/
theorem ExactRun.place (wf : WF st) {name len lo hi y root' : String} {path' : SPath} {ty : σ.Ty} {mode : RangeMode}
    {e : Term} (formed : (Act.formRange name len root path ty (.interval mode lo hi (some y)) e : Act σ).formedIn st = true)
    (exact_ : ExactRun types proj st root' path' (st.canon y)) :
    root' = root ∧ path' = path.canonical st.canon := by
  obtain ⟨canon, t, inside, at_⟩ := exact_.targets wf
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have all := formed.2.2.2
  have targets : st.targetsOf st.nodes.length y = st.targetsOf st.nodes.length (st.canon y) := by
    cases st.nodes.length with
    | zero => rfl
    | succ n =>
      unfold State.targetsOf State.targetsVia
      rw [canon]
  have one := List.all_eq_true.1 all t (by rw [targets]; exact inside)
  simp only [Bool.and_eq_true, beq_iff_eq] at one
  exact ⟨at_.atRoot.symm.trans one.1.1.1.1, at_.steps.symm.trans one.1.1.1.2⟩

/-- A run divided at a place below a root starts at that place. -/
theorem ExactRun.divided (wf : WF st) {name len lo hi y root' : String} {path' : SPath} {ty : σ.Ty} {mode : RangeMode}
    {e : Term} (formed : (Act.formRange name len root path ty (.interval mode lo hi (some y)) e : Act σ).formedIn st = true)
    (exact_ : ExactRun types proj st root' path' (st.canon y)) :
    ExactRun types proj st root (path.canonical st.canon) (st.canon y) := by
  obtain ⟨sameRoot, samePath⟩ := exact_.place wf formed
  rw [sameRoot, samePath] at exact_
  exact exact_

/-- A run formed of a place below a root starts there, where a reference it divides does so
at some fixed place: the act is formed only if that is the same place. -/
theorem formRange_exact (laws : StateLaws σ) (wf : WF st) {name len : String} {ty : σ.Ty} {sel : Capture} {e : Term}
    (formed : (Act.formRange name len root path ty sel e : Act σ).formedIn st = true) (typed : RootTypes.Typed types st)
    (same : proj root = st.projectionOf root)
    (from_ : ∀ mode lo hi y, sel = .interval mode lo hi (some y) →
      ∃ root' path', ExactRun types proj st root' path' (st.canon y)) :
    ExactRun types proj (st.perform (.formRange name len root path ty sel e)) root (path.canonical st.canon) name := by
  obtain ⟨ver, version, source⟩ := FixedSource.interval formed
  have nodes : NodesKept st (st.perform (.formRange name len root path ty sel e)) :=
    (RootTypes.keeps_act laws wf formed).nodes
  obtain ⟨rootTy, ofType⟩ := Writes.version_typed wf version
  refine .mk name _ ty source.node source.nonempty (fun t mem => ?_) (fun t mem mode lo hi y eq => ?_)
  · rw [List.mem_singleton.1 mem]
    refine ⟨rfl, rfl, ?_⟩
    have storage : OfStorage (sel.canonical st.canon) →
        OfStorage (sel.canonical st.canon) ∧ st.projectionOf root = proj root ∧
          ∃ t, (st.perform (.formRange name len root path ty sel e)).tyOf ver = some t ∧ types root t :=
      fun of_ => ⟨of_, same.symm, rootTy, nodes.tyOf _ ofType, typed _ _ (RootTypes.rootTyOf_some version ofType)⟩
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have kinds := formed.2.2
    cases sel with
    | interval mode lo hi parent =>
      cases parent with
      | none => exact .inr (.inr (storage trivial))
      | some y => exact .inl ⟨mode, _, _, _, rfl⟩
    | page | segment | all => exact .inr (.inr (storage trivial))
    | plain | formal | saved | element | entries => cases kinds
  · rw [List.mem_singleton.1 mem] at eq
    cases sel with
    | interval mode' lo' hi' parent =>
      cases parent with
      | none => cases eq
      | some z =>
        cases eq
        obtain ⟨root', path', exact_⟩ := from_ _ _ _ z rfl
        exact (exact_.divided wf formed).kept nodes
    | plain | formal | page | segment | all | saved | element | entries => cases eq

end Kernel.DescribeProof.KnownReferents
