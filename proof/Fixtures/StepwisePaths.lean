import Whitefoot.ArgumentStatements
import Whitefoot.CallProof.Covers
import Whitefoot.CallProof.Walks

/-! # Paths resolved one step after another

A reading that resolves a path by resolving each of its steps, whatever the
steps before it are, meets the laws `PathsResolveByStep` asks. The program must
name its own function in every self-tail transfer and pass no part, no measure
and no opened state. -/

namespace StepwisePaths

open Kernel

variable {T K P : Type} {placed : RStep → StepR T}

/-- A path with no unknown descendant, resolved step by step. -/
def exactly (placed : RStep → StepR T) (p : CodePath) : Option (Loc T) :=
  if p.steps.any RStep.isBelow = true then none else some (.path ⟨p.root, p.steps.map placed⟩)

/-- What is asked of the resolution of one step: only an unknown descendant is a
referent step, and a position's name does not change the step's shape. -/
structure Steps (placed : RStep → StepR T) : Prop where
  below : ∀ s, placed s = .deref → s.isBelow = true
  index : ∀ i j, (placed (.index i)).shape = (placed (.index j)).shape
  page : ∀ i j, (placed (.page i)).shape = (placed (.page j)).shape
  range : ∀ i j k l, (placed (.range i j)).shape = (placed (.range k l)).shape

theorem exactly_some {p : CodePath} {l : Loc T} (h : exactly placed p = some l) :
    p.steps.any RStep.isBelow = false ∧ l = .path ⟨p.root, p.steps.map placed⟩ := by
  unfold exactly at h
  split at h
  · cases h
  · rename_i no
    exact ⟨Bool.eq_false_iff.mpr no, (Option.some.inj h).symm⟩

theorem exactly_of {p : CodePath} (no : p.steps.any RStep.isBelow = false) :
    exactly placed p = some (.path ⟨p.root, p.steps.map placed⟩) := by
  simp [exactly, no]

theorem steps_of {root : SRoot} {ss : List RStep} {p : RPlace T}
    (h : exactly placed ⟨root, ss⟩ = some (.path p)) : p.steps = ss.map placed :=
  congrArg RPlace.steps (Loc.path.inj (exactly_some h).2)

theorem subst_shapes (S : Steps placed) (callee : Boundary T K) (args : List CallArg) (ss : List RStep) :
    SameShapes (ss.map placed) ((ss.map (substStep callee args)).map placed) := by
  unfold SameShapes
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    cases s <;> first | rfl | exact S.index _ _ | exact S.page _ _ | exact S.range _ _ _ _

theorem kept_shapes (S : Steps placed) (σ τ : Term → Term) (ss : List FootStep) :
    SameShapes ((keepOrWiden (ss.map (FootStep.rename σ))).map placed)
      ((keepOrWiden (ss.map (FootStep.rename τ))).map placed) := by
  unfold SameShapes
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | plain s => exact congrArg (List.cons (placed s).shape) ih
    | position s f =>
      have kept : ∀ vs, ({ f with values := vs } : PosFacts).kept = f.kept := fun _ => rfl
      simp only [List.map_cons, FootStep.rename, keepOrWiden, kept]
      cases f.kept with
      | false => rfl
      | true =>
        simp only [↓reduceIte, List.map_cons, List.cons.injEq]
        refine ⟨?_, ih⟩
        cases s <;> first | rfl | exact S.index _ _ | exact S.page _ _ | exact S.range _ _ _ _

variable [DecidableEq T]

omit [DecidableEq T] in
theorem joined {a : CodePath} {ss : List RStep} {l : Loc T} {ts : List (StepR T)}
    (h : exactly placed { a with steps := a.steps ++ ss } = some l) (same : SameShapes ts (ss.map placed)) :
    ∃ l' us, exactly placed a = some l' ∧ l = l'.extend us ∧ SameFrom l'.endsMany ts us := by
  have no : (a.steps ++ ss).any RStep.isBelow = false := (exactly_some h).1
  rw [List.any_append, Bool.or_eq_false_iff] at no
  refine ⟨_, ss.map placed, exactly_of no.1, ?_, CallProof.from_shapes same _⟩
  rw [(exactly_some h).2]
  simp [Loc.extend, RPlace.extend]

/-- No node renames a captured entry value. -/
def noAliases (prog : Prog T K) : Bool :=
  prog.all fun f => f.body.all fun b => b.aliases.isEmpty

omit [DecidableEq T] in
theorem trivialProjection [TypeSys T] [ContractReads K] {prog : Prog T K} (h : noAliases prog = true)
    (r : Realization T P) : ProjectionAgrees prog r := by
  intro fn f b i hf hb m fr site a ha x root n hn
  have all := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
  rw [hb] at all
  have empty : b.aliases = [] := List.isEmpty_iff.mp (show b.aliases.isEmpty = true from all)
  have same : b.rowSteps i a = a.path.steps := by
    unfold BodyView.rowSteps
    rw [empty]
    induction a.path.steps with
    | nil => rfl
    | cons s ss ih => rw [List.map_cons, ih]; cases s <;> rfl
  left
  simp only [CodePath.upTo, BodyView.rowAccess, same]

/-- Every node marked as a direct self transfer names its own function. -/
def tailsSelf (prog : Prog T K) : Bool :=
  prog.all fun f => f.body.all fun b => b.nodes.all fun
    | .tail site facts => !facts.directSelf || site.callee == f.name
    | _ => true

omit [DecidableEq T] in
theorem tail_self {prog : Prog T K} (h : tailsSelf prog = true) {gn : String} {g : Fn T K}
    {b : BodyView T} {k : Nat} {site : CallSite} {facts : TailFacts} (hg : prog.fn? gn = some g)
    (hb : g.body = some b) (hk : b.node k = .tail site facts) (direct : facts.directSelf = true) :
    site.callee = gn := by
  have all := List.all_eq_true.mp h g (List.mem_of_find?_eq_some hg)
  rw [hb] at all
  have all : ∀ x ∈ b.nodes, _ := List.all_eq_true.mp all
  unfold BodyView.node at hk
  rw [List.getD_eq_getElem?_getD] at hk
  cases at_ : b.nodes[k]? with
  | none =>
    rw [at_] at hk
    cases hk
  | some x =>
    rw [at_] at hk
    cases (show x = .tail site facts from hk)
    have own : (!facts.directSelf || site.callee == g.name) = true := all _ (List.mem_of_getElem? at_)
    rw [direct] at own
    have name : (g.name == gn) = true := List.find?_some (p := fun f : Fn T K => f.name == gn) hg
    exact (eq_of_beq (show (site.callee == g.name) = true from own)).trans (eq_of_beq name)

/-- Whether no path of a reference argument takes a part or a measure, or
starts at a state. -/
def plainArgs (placed : RStep → StepR T) (prog : Prog T K) : Bool :=
  prog.all fun f => f.body.all fun b => b.nodes.all fun n => n.callSite?.all fun site => site.args.all fun
    | .ref paths => paths.all fun a => ((a.steps.map placed).all fun t => !t.isNamed) &&
        match a.root with
          | .state _ => false
          | _ => true
    | _ => true

omit [DecidableEq T] in
theorem plain_arg {prog : Prog T K} (h : plainArgs placed prog = true) {gn : String} {g : Fn T K}
    {b : BodyView T} {k : Nat} {site : CallSite} {paths : List CodePath} {a : CodePath}
    (hg : prog.fn? gn = some g) (hb : g.body = some b) (hk : (b.node k).callSite? = some site)
    (arg : .ref paths ∈ site.args) (ha : a ∈ paths) :
    PlainSteps (a.steps.map placed) ∧ ∀ s, a.root ≠ .state s := by
  have all := List.all_eq_true.mp h g (List.mem_of_find?_eq_some hg)
  rw [hb] at all
  have all : ∀ x ∈ b.nodes, _ := List.all_eq_true.mp all
  have node := all _ (CallProof.call_node_mem hk)
  rw [hk] at node
  have args := List.all_eq_true.mp (show site.args.all _ = true from node) _ arg
  obtain ⟨steps, start⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (show paths.all _ = true from args) a ha)
  refine ⟨fun t mem => ?_, fun s root => ?_⟩
  · have one := List.all_eq_true.mp steps t mem
    simpa using one
  · rw [root] at start
    cases start

/-- Resolution step by step has the laws. -/
theorem resolves [TypeSys T] [ContractReads K] {prog : Prog T K} {r : Realization T P} {tc : TypeCells T}
    (S : Steps placed) (cells : ∀ fn i, (r.states fn i).tc = tc)
    (by_ : ∀ fn i a, (r.states fn i).resolve a = exactly placed a) (tails : tailsSelf prog = true)
    (plain : plainArgs placed prog = true) (names : noAliases prog = true) : PathsResolveByStep prog r where
  cells fn i gn k := (cells fn i).trans (cells gn k).symm
  rooted fn i a l h := by
    rw [by_] at h
    rw [(exactly_some h).2]
    rfl
  resolved fn i a l h := by
    rw [by_] at h
    rw [(exactly_some h).2]
    refine Bool.eq_false_iff.mpr fun deref => ?_
    obtain ⟨s, mem, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp deref)
    have some_ : a.steps.any RStep.isBelow = true := List.any_eq_true.mpr ⟨s, mem, S.below s eq⟩
    rw [(exactly_some h).1] at some_
    cases some_
  appended fn i a ss l _ h := by
    rw [by_] at h
    have no : (a.steps ++ ss).any RStep.isBelow = false := (exactly_some h).1
    rw [List.any_append, Bool.or_eq_false_iff] at no
    refine ⟨_, ss.map placed, (by_ _ _ _).trans (exactly_of no.1), ?_, List.length_map _⟩
    rw [(exactly_some h).2]
    simp [Loc.extend, RPlace.extend]
  cut fn i a n l h := by
    rw [by_] at h
    have no : (a.steps.take n ++ a.steps.drop n).any RStep.isBelow = false := by
      rw [List.take_append_drop]
      exact (exactly_some h).1
    rw [List.any_append, Bool.or_eq_false_iff] at no
    refine ⟨_, (by_ _ _ _).trans (exactly_of (p := { a with steps := a.steps.take n }) no.1), ?_⟩
    rw [(exactly_some h).2]
    exact ⟨rfl, (List.take_prefix n a.steps).map placed⟩
  covers fn f b i w c _ _ _ _ no := ⟨_, (by_ _ _ _).trans (exactly_of no)⟩
  own fn f b i w c x l _ _ _ _ root h := by
    rw [by_] at h
    refine ⟨c.steps.map placed, ?_, fun j _ => ⟨c.steps.map placed, ?_, rfl⟩⟩
    · rw [(exactly_some h).2, root]
    · exact ((by_ _ _ _).trans (exactly_of (exactly_some h).1)).trans (by rw [root])
  call gn g gb k site f b i ch w c q x ts l _ _ _ _ _ _ _ compared root _ h h' := by
    rw [by_] at h h'
    simp only [by_]
    cases compared with
    | row e mem =>
      cases root
      refine joined h' ?_
      rw [show ts = e.steps.map placed from steps_of h]
      exact subst_shapes S _ _ _
    | read rd own _ _ _ =>
      cases root
      refine joined h' ?_
      rw [show ts = (rd.stepsAt true f.boundary (selfArgs f.boundary)
        ((rd.read.param, ⟨.refParam rd.read.param, []⟩) :: own)).map placed from steps_of h]
      exact kept_shapes S _ _ _
  called gn g gb k site f b i paths a e l l' _ _ _ _ _ _ _ _ _ _ h h' := by
    rw [by_] at h h'
    refine ⟨_, (by_ _ _ _).trans
      (exactly_of (p := { a with steps := a.steps ++ e.steps.map (substStep f.boundary site.args) }) ?_)⟩
    rw [List.any_append, (exactly_some h').1, Bool.false_or, List.any_map]
    have no : e.steps.any RStep.isBelow = false := (exactly_some h).1
    rw [← no]
    refine congrArg (e.steps.any ·) (funext fun s => ?_)
    cases s <;> rfl
  passed gn g gb k site paths a l hg hb _ hk arg ha h := by
    rw [by_] at h
    rw [(exactly_some h).2]
    exact (plain_arg plain hg hb hk arg ha).1
  opened gn g gb k site paths a s hg hb _ hk arg ha root := ((plain_arg plain hg hb hk arg ha).2 s root).elim
  selfTail gn g gb k site facts hg hb hk direct := tail_self tails hg hb hk direct
  projection := trivialProjection names _

end StepwisePaths
