module

public import Whitefoot.DescribeProof.KnownReferents.Targets
public import Whitefoot.DescribeProof.RootTypes.Code
public import Whitefoot.DescribeProof.RootTypes.Evaluated
public import Whitefoot.DescribeProof.RootTypes.Headers
public import Whitefoot.KnownReferents

/-!
# The bindings that hold one reference (part L8, #2193)

The source fixes for some bindings what they refer to (`Fixes`). In a state that
says so too (`Good`) such a binding has the version the source gives it where it
binds it, and that version is a reference to the whole of the root, so
`State.refersWhole` holds of it (`Good.whole`). An act that gives such a binding
no version, forms no reference to one and keeps the parameters in scope
preserves this (`Calm`),
and so does the formation or the copy of a reference with the binding it is for
(`Pair`), and so does the binding of a reference that earlier acts give to a fixed place
below a root, or to a run (`Bound`). So it holds after each part of a list of such acts (`Walks.good`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain

variable {σ : StateSetting}

/-- What the source fixes of a function's bindings: the root a binding refers to
the whole of, the root and the path of the place a binding refers to strictly below
a root, which is no run, the bindings that refer to a run whose start the source fixes,
the version such a binding is bound with, the reference parameters that keep what they are
passed, the bindings that no act lets leave scope, and what the entry state knows of the
parameters' referents. -/
structure Fixes where
  refers : String → String → Prop
  spot : String → String → SPath → Prop
  run : String → Prop
  version : String → String → Prop
  passed : String → Prop
  stays : String → Prop
  known : List (String × FormalReads)

namespace Fixes

/-- A binding that refers to a fixed place strictly below a root, and to no run. -/
def part (F : Fixes) (r : String) : Prop := ∃ R path, F.spot r R path

/-- A binding whose referent the source fixes. -/
def Whole (F : Fixes) (r : String) : Prop := (∃ R, F.refers r R) ∨ F.part r ∨ F.run r

theorem whole_of (F : Fixes) {r R : String} (h : F.refers r R) : F.Whole r := .inl ⟨R, h⟩

/-- What a reference to the whole of a root captures: the run it is of, where it
is of one. -/
def capture (F : Fixes) (R : String) : Capture :=
  (((F.known.lookup R).bind (·.mode)).map Capture.formal).getD .plain

/-- A binding has one version, which no reference is to, and a parameter whose
referent a binding refers to keeps what it is passed. -/
structure Sound (F : Fixes) : Prop where
  one : ∀ r v w, F.version r v → F.version r w → v = w
  whole : ∀ y, F.passed y → F.Whole y
  apart : ∀ e ∈ F.known, ¬ F.Whole e.1
  passes : ∀ r R d, F.refers r R → (R, d) ∈ F.known → F.passed d.parameter
  spots : ∀ r R path d, F.spot r R path → (R, d) ∈ F.known → F.passed d.parameter

/-- The binding refers to the whole of `R`, or to a fixed place below it. -/
def Under (F : Fixes) (r R : String) : Prop := F.refers r R ∨ ∃ path, F.spot r R path

theorem Under.whole {F : Fixes} {r R : String} (h : F.Under r R) : F.Whole r :=
  h.elim F.whole_of fun ⟨path, spot⟩ => .inr (.inl ⟨R, path, spot⟩)

theorem Under.passes {F : Fixes} (S : F.Sound) {r R : String} {d : FormalReads} (h : F.Under r R)
    (mem : (R, d) ∈ F.known) : F.passed d.parameter :=
  h.elim (fun refers => S.passes r R d refers mem) fun ⟨path, spot⟩ => S.spots r R path d spot mem

end Fixes

variable {F : Fixes}

/-- The version `ver` holds one reference, to the whole of `R`. -/
def Holds (F : Fixes) (st : State σ) (ver R : String) : Prop :=
  ∃ x t ty, st.node? ver = some ⟨ver, .ver (.value x), ty⟩ ∧ st.node? x = some ⟨x, .val (.ref [t]), ty⟩ ∧
    t.root = R ∧ t.path = [] ∧ t.cond = [] ∧ t.choice = none ∧ t.capture = F.capture R ∧
    (t.capture.isRun = true → ∃ d, F.known.lookup R = some d ∧ d.capture = x)

theorem Holds.kept {st T : State σ} (k : NodesKept st T) {ver R : String} (h : Holds F st ver R) :
    Holds F T ver R := by
  obtain ⟨x, t, ty, h1, h2, h3⟩ := h
  exact ⟨x, t, ty, k _ _ h1, k _ _ h2, h3⟩

/-- Projecting through an existing range produces a location. An entries
length is also a location, even when the selection itself is empty. -/
theorem projection_not_range {t : RefTarget} {st : State σ} {w : SValuation} {name : String}
    (kind : t.capture = .plain ∨ ∃ ref path, t.capture = .element ref path)
    {rb es ks} (got : t.given σ w (evalAll σ w st) st.tyOf name = some (.range rb es ks)) : False := by
  rcases kind with plain | ⟨ref, path, part⟩
  · simp only [RefTarget.given, plain, Capture.isRun, Capture.mode?, Option.isSome_none,
      Capture.isSaved, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at got
    split at got
    · obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.1 got
      cases bad
    · split at got
      · obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.1 got
        cases bad
      · cases got
  · have ne : (Capture.element ref path != .plain) = true := by simp
    have off : (Capture.element ref path).isRun = false := rfl
    simp only [RefTarget.given, part, off, ne, Capture.isSaved, Bool.false_eq_true, ↓reduceIte] at got
    split at got
    · cases got
    · obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.1 got
      cases bad

/-- A single unconditional plain target cannot supply a range, even an empty one. -/
theorem plain_not_range {st : State σ} (well : st.WellFormed = true)
    {name : String} {t : RefTarget} {ty : σ.Ty}
    (node : st.node? name = some ⟨name, .val (.ref [t]), ty⟩)
    (cond : t.cond = []) (choice : t.choice = none) (plain : t.capture = .plain)
    {w : SValuation} {h : Held} (value : contentIn (evalAll σ w st) name = some h) :
    ∀ rb es ks, h ≠ .range rb es ks := by
  intro rb es ks eq
  subst h
  have got := val_content well (node?_mem node).1 rfl value
  have selected : t.selected w (evalAll σ w st) = true := by
    unfold RefTarget.selected
    rw [cond, choice]
    rfl
  simp only [nodeContent, List.find?_cons_of_pos selected] at got
  exact projection_not_range (st := st) (.inl plain) got

/-- The version and the reference it aliases, with every alternative retained.
A selected target alone would not tell us whether the place is known. -/
structure FixedValue (st : State σ) (ver x : String) (ty : σ.Ty) (ts : List RefTarget) : Prop where
  version : st.node? ver = some ⟨ver, .ver (.value x), ty⟩
  value : st.node? x = some ⟨x, .val (.ref ts), ty⟩
  nonempty : ts ≠ []

theorem FixedValue.kept {st T : State σ} {ver x : String} {ty : σ.Ty} {ts : List RefTarget}
    (h : FixedValue st ver x ty ts) (k : NodesKept st T) : FixedValue T ver x ty ts :=
  ⟨k _ _ h.version, k _ _ h.value, h.nonempty⟩

/-- The target is the place `path` below `R`, and no run. -/
def AtSpot (R : String) (path : SPath) (t : RefTarget) : Prop := t.root = R ∧ t.path = path ∧ t.capture = .plain

/-- The target `t` is the number of the entries a reference to selected entries names. -/
def CountTarget (st : State σ) (t : RefTarget) : Prop :=
  ∃ parent view, t.capture = .element parent [.field "len"] ∧ (st.tyOf parent).bind σ.referent = some view ∧
    σ.entriesLength view [.field "len"] = true

/-- The reference value `x` is of the number of entries some selection has. Such a
reference has the place of a length for its source, and can be neither divided nor
followed further. -/
def Count (st : State σ) (x : String) : Prop :=
  ∃ ts ty, st.node? x = some ⟨x, .val (.ref ts), ty⟩ ∧ ts ≠ [] ∧ σ.referent ty = some (σ.int 64 false) ∧
    ∀ t ∈ ts, CountTarget st t

theorem Count.kept {st T : State σ} (k : NodesKept st T) {x : String} (h : Count st x) : Count T x := by
  obtain ⟨ts, ty, node, nonempty, number, each⟩ := h
  refine ⟨ts, ty, k _ _ node, nonempty, number, fun t mem => ?_⟩
  obtain ⟨parent, view, capture, typed, counts⟩ := each t mem
  obtain ⟨u, ofType, refers⟩ := Option.bind_eq_some_iff.1 typed
  exact ⟨parent, view, capture, by rw [k.tyOf _ ofType]; exact refers, counts⟩

/-- The version `ver` holds a reference to the place `path` below `R` alone, or to the number
of the entries some selection has. The source finds a place for that number below the
selection, which the state says in its own way. -/
def SpotHeld (st : State σ) (ver R : String) (path : SPath) : Prop :=
  ∃ x ty ts, FixedValue st ver x ty ts ∧ ((∀ t ∈ ts, AtSpot R path t) ∨ Count st x)

theorem SpotHeld.kept {st T : State σ} {ver R : String} {path : SPath} (h : SpotHeld st ver R path)
    (k : NodesKept st T) : SpotHeld T ver R path := by
  obtain ⟨x, ty, ts, fixed, each⟩ := h
  exact ⟨x, ty, ts, fixed.kept k, each.imp id fun number => number.kept k⟩

theorem CountTarget.off {st : State σ} {t : RefTarget} (h : CountTarget st t) : t.capture.isRun = false := by
  obtain ⟨_, _, capture, _⟩ := h
  rw [capture]
  rfl

/-- No target of such a reference is a run. -/
theorem SpotHeld.off {st : State σ} {ver R : String} {path : SPath} (h : SpotHeld st ver R path) :
    ∃ x ty ts, FixedValue st ver x ty ts ∧ ∀ t ∈ ts, t.capture.isRun = false := by
  obtain ⟨x, ty, ts, fixed, each | ⟨us, _, node, _, _, each⟩⟩ := h
  · refine ⟨x, ty, ts, fixed, fun t mem => ?_⟩
    rw [(each t mem).2.2]
    rfl
  · cases fixed.value.symm.trans node
    exact ⟨x, ty, ts, fixed, fun t mem => (each t mem).off⟩

/-- The run a parameter was passed, by the root its binding refers to. -/
def Fixes.passedRun (F : Fixes) (R : String) : Option String :=
  (F.known.lookup R).bind fun d => d.mode.map fun _ => d.capture

/-- A single-place target records its root's entry projection. A whole
range parameter and a key selection need not record that projection. -/
def Projects (F : Fixes) (t : RefTarget) : Prop :=
  t.capture.isRun = false → t.projection = F.passedRun t.root

/-- The state says of the bindings what the source does, and no reference is to
one of them. -/
structure Good (F : Fixes) (st : State σ) : Prop where
  known : st.known = F.known
  clear : Clear (fun r => ¬ F.Whole r) st
  projects : AllTargets (Projects F) st
  held : ∀ r R ver, F.refers r R → st.rootVer r = some ver → F.version r ver ∧ Holds F st ver R
  passed : ∀ y, F.passed y → st.rootVer y = some (entryVerName y)
  parts : ∀ r R path ver, F.spot r R path → st.rootVer r = some ver → F.version r ver ∧ SpotHeld st ver R path
  runs : ∀ r ver, F.run r → st.rootVer r = some ver → F.version r ver

/-- `T` has the nodes of `st`, and its version of each binding whose referent the
source fixes. -/
structure Same (F : Fixes) (st T : State σ) : Prop where
  nodes : NodesKept st T
  known : T.known = st.known
  roots : ∀ r, F.Whole r → T.rootVer r = st.rootVer r

theorem Same.trans {a b c : State σ} (h : Same F a b) (h' : Same F b c) : Same F a c :=
  ⟨fun x n hx => h'.nodes x n (h.nodes x n hx), h'.known.trans h.known,
    fun r hr => (h'.roots r hr).trans (h.roots r hr)⟩

theorem same_quiet {st T : State σ} (q : Quiet st T) : Same F st T :=
  ⟨q.adds.kept, q.known, fun r _ => q.rootVer r⟩

theorem Good.same (S : F.Sound) {st T : State σ} (g : Good F st) (h : Same F st T)
    (c : Clear (fun r => ¬ F.Whole r) T) (projects : AllTargets (Projects F) T) : Good F T := by
  refine ⟨h.known.trans g.known, c, projects, fun r R ver hr hv => ?_, fun y hy => ?_, fun r R path ver hr hv => ?_,
    fun r ver hr hv => g.runs r ver hr ((h.roots r (.inr (.inr hr))).symm.trans hv)⟩
  · obtain ⟨h1, h2⟩ := g.held r R ver hr ((h.roots r (F.whole_of hr)).symm.trans hv)
    exact ⟨h1, h2.kept h.nodes⟩
  · exact (h.roots y (S.whole y hy)).trans (g.passed y hy)
  · obtain ⟨h1, h2⟩ := g.parts r R path ver hr ((h.roots r (.inr (.inl ⟨R, path, hr⟩))).symm.trans hv)
    exact ⟨h1, h2.kept h.nodes⟩

/-- The version of a binding that refers below a root holds a reference. -/
theorem Good.under {st : State σ} (g : Good F st) {r R ver : String} (under : F.Under r R)
    (hv : st.rootVer r = some ver) : ∃ x ty ts, FixedValue st ver x ty ts := by
  rcases under with refers | ⟨path, spot⟩
  · obtain ⟨_, x, t, ty, version, value, _⟩ := g.held r R ver refers hv
    exact ⟨x, ty, [t], version, value, List.cons_ne_nil _ _⟩
  · obtain ⟨_, x, ty, ts, fixed, _⟩ := g.parts r R path ver spot hv
    exact ⟨x, ty, ts, fixed⟩

/-! ## What the state answers of such a binding -/

theorem lookup_some_mem {β : Type} {x : String} {b : β} {l : List (String × β)} (h : l.lookup x = some b) :
    (x, b) ∈ l :=
  StateProof.mem_of_lookup _ h

/-- In a well-formed state a known root's reads are those it is known by. -/
theorem formal_known {st : State σ} (w : WF st) (R : String) : st.formal? R = st.known.lookup R := by
  unfold State.formal?
  cases found : st.known.lookup R with
  | none => split <;> rfl
  | some d =>
    have mem := lookup_some_mem found
    have unnamed := (w.known _ mem).unnamed
    have some_ : st.known.isEmpty = false := by
      cases e : st.known with
      | nil => rw [e] at mem; cases mem
      | cons => rfl
    rw [some_, unnamed] <;> rfl

theorem passedRun_of_known {st : State σ} (wf : WF st) (known : st.known = F.known) (R : String) : F.passedRun R = st.projectionOf R := by
  unfold State.projectionOf
  rw [formal_known wf, known]
  unfold Fixes.passedRun
  cases F.known.lookup R with
  | none => rfl
  | some d =>
    show (d.mode.map fun _ => d.capture) = (do guard d.mode.isSome; return d.capture)
    cases d.mode <;> rfl

theorem passedRun_state {st : State σ} (wf : WF st) (g : Good F st) (R : String) :
    F.passedRun R = st.projectionOf R := passedRun_of_known wf g.known R

theorem Good.projection {st : State σ} (g : Good F st) (wf : WF st) {x : String} {t : RefTarget}
    (mem : t ∈ st.targetsOf st.nodes.length x) (single : t.capture.isRun = false) :
    t.projection = st.projectionOf t.root :=
  (targetsVia_all g.projects (fun _ _ h => h) (fun _ => true) st.nodes.length x t mem single).trans
    (passedRun_state wf g t.root)

theorem Good.projected_act {st : State σ} (g : Good F st) (wf : WF st) (a : Act σ) :
    AllTargets (Projects F) (st.perform a) := by
  refine Stores.clear ?_ g.projects
  have here := fun r => (passedRun_state wf g r).symm
  cases a with
  | form name root path ty extent =>
    change Stores _ _ (st.formRef name root path ty extent)
    unfold State.formRef
    split
    · dsimp only
      split
      · exact (stores_value _ _ _ _ fun _ hu => one_target hu (fun _ => here root)).trans
          ((stores_readPlace _ _ _ _).trans ((stores_measureRead _ _ _ _).trans (stores_addFact _ _ _ _ _ _)))
      · exact stores_value _ _ _ _ fun _ hu => one_target hu (fun _ => here root)
    · exact .refl st
  | formRange name len root path ty sel e =>
    change Stores _ _ (st.formRange name len root path ty sel (st.canonTerm e))
    unfold State.formRange
    split
    · exact .refl st
    · dsimp only
      exact (stores_value _ _ _ _ fun _ hu => one_target hu (fun _ => here root)).trans
        ((stores_plainValue _ _ _ _).trans (stores_addFact _ _ _ _ _ _))
  | refPart name ref path ty =>
    change Stores _ _ (st.refPart name ref path ty)
    unfold State.refPart
    dsimp only
    refine stores_value _ _ _ _ fun u hu => ?_
    obtain ⟨t, mem, made⟩ := List.mem_filterMap.mp hu
    unfold State.partTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    have old := targetsVia_all g.projects (fun _ _ h => h) (fun _ => true) st.nodes.length ref t mem
    cases cap : t.capture with
    | plain | element => exact fun _ => old (by rw [cap]; rfl)
    | _ => exact fun _ => here t.root
  | entries name len map set ty e =>
    change Stores _ _ (st.selectEntries name len map set ty (st.canonTerm e))
    unfold State.selectEntries
    dsimp only
    refine (stores_value _ _ _ _ fun u hu => ?_).trans
      ((stores_plainValue _ _ _ _).trans (stores_addFact _ _ _ _ _ _))
    obtain ⟨_, _, made⟩ := List.mem_filterMap.mp hu
    unfold State.entriesTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    exact nofun
  | slice name len ref mode lo hi ty e =>
    change Stores _ _ (st.slice name len ref mode lo hi ty (st.canonTerm e))
    unfold State.slice
    dsimp only
    refine (stores_value _ _ _ _ fun u hu => ?_).trans
      ((stores_plainValue _ _ _ _).trans (stores_addFact _ _ _ _ _ _))
    obtain ⟨_, _, made⟩ := List.mem_filterMap.mp hu
    unfold State.sliceTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    exact nofun
  | _ => exact stores_other _ id

/-- A binding whose referent the source fixes is no parameter's referent. -/
theorem Fixes.Sound.formal_none (S : F.Sound) {st : State σ} (w : WF st) (g : Good F st) {y : String}
    (whole : F.Whole y) : st.formal? y = none := by
  rw [formal_known w, g.known]
  cases found : F.known.lookup y with
  | none => rfl
  | some d => exact absurd whole (S.apart _ (lookup_some_mem found))

/-- A whole read is of a root that has a version. -/
theorem read_version {st : State σ} {v y : String} (hf : (Act.read v y [] : Act σ).formedIn st = true) :
    ∃ vy, st.rootVer y = some vy := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  have path := hf.1.2
  unfold State.capturePath State.versionType at path
  cases at_ : st.rootVer y with
  | none => simp [at_] at path
  | some vy => exact ⟨vy, rfl⟩

theorem node_alias {st : State σ} (w : WF st) {x : String} {n : SNode σ} (h : st.node? x = some n) :
    st.canon x = x := by
  refine canon_of_free ?_
  cases found : st.aliases.lookup x with
  | none => rfl
  | some y =>
    have off := w.aliases _ (lookup_some_mem found)
    rw [Growing.has_of_node? h] at off
    cases off

theorem Holds.targets {st : State σ} (w : WF st) {ver R : String} (h : Holds F st ver R) :
    ∃ t, st.targetsOf st.nodes.length ver = [t] ∧ t.root = R ∧ t.path = [] ∧ t.cond = [] ∧ t.choice = none ∧
      t.capture = F.capture R := by
  obtain ⟨x, t, ty, h1, h2, a, b, c, d, e, _⟩ := h
  refine ⟨t, ?_, a, b, c, d, e⟩
  have ne : ver ≠ x := fun e => by
    subst e
    rw [h1] at h2
    cases h2
  obtain ⟨n, hn⟩ : ∃ n, st.nodes.length = n + 2 := by
    have m1 := (node?_mem h1).1
    have m2 := (node?_mem h2).1
    cases e : st.nodes with
    | nil => rw [e] at m1; cases m1
    | cons a l =>
      cases l with
      | nil =>
        rw [e, List.mem_singleton] at m1 m2
        rw [← m1] at m2
        cases m2
      | cons b l => exact ⟨l.length, rfl⟩
  rw [hn]
  unfold State.targetsOf State.targetsVia
  rw [node_alias w h1, h1]
  show st.targetsVia (fun _ => true) (n + 1) x = [t]
  unfold State.targetsVia
  rw [node_alias w h2, h2]
  rfl

/-- The state answers of a binding whose referent the source fixes that it
refers to it. -/
theorem Good.whole (S : F.Sound) {st : State σ} (w : WF st) (g : Good F st) {r R ver : String} (hr : F.refers r R)
    (hv : st.rootVer r = some ver) : st.refersWhole ver R = true ∧ st.passedKept R = true := by
  constructor
  · obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := (g.held r R ver hr hv).2.targets w
    unfold State.refersWhole
    rw [ht, formal_known w, g.known]
    simp [h1, h2, h3, h4, h5, Fixes.capture]
  · unfold State.passedKept
    rw [formal_known w, g.known]
    cases found : F.known.lookup R with
    | none => rfl
    | some d =>
      have kept := g.passed _ (S.passes r R d hr (lookup_some_mem found))
      show (st.rootVer d.parameter == some (entryVerName d.parameter)) = true
      rw [kept]
      exact beq_self_eq_true _

/-! ## The acts -/

/-- The stem used to name each version of a through-write. -/
def WrittenStem (ver : String) : Prop := ∃ pre : String, ver = pre ++ "written"

/-- An act that gives no binding whose referent the source fixes a version, forms
no reference to one, and lets neither a kept parameter, nor a binding that stays,
nor a parameter's referent leave.
A write that names a root writes a binding, never what a parameter refers to, which
the source reaches through a reference alone; a write through a reference puts a
value there. -/
def Calm (F : Fixes) : Act σ → Prop
  | .constant .. => False
  | .formRange _ _ root _ _ sel _ => ¬ F.Whole root ∧ CaptureClear (fun r => ¬ F.Whole r) sel
  | .form _ root .. | .declare _ root .. => ¬ F.Whole root
  | .write root _ wk _ => ¬ F.Whole root ∧ (∀ y, root ≠ referentName y) ∧ wk ≠ .effect
  | .through _ _ wk ver => WrittenStem ver ∧ ∃ x, wk = .value x
  | .atomic root .. => ¬ F.Whole root ∧ ∀ e ∈ F.known, e.1 ≠ root
  | .leave root => ¬ F.passed root ∧ (∀ e ∈ F.known, e.1 ≠ root) ∧
    (∀ e ∈ F.known, e.2.parameter ≠ root) ∧ ¬ F.stays root
  | _ => True

theorem calm_forms {a : Act σ} (h : Calm F a) : FormsIn (fun r => ¬ F.Whole r) a := by
  cases a <;> first | exact trivial | exact h | exact h.1

theorem fold_keeps {α β : Type} {P : β → Prop} {g : β → α → β} : ∀ (l : List α) (s : β), P s →
    (∀ s, P s → ∀ a ∈ l, P (g s a)) → P (l.foldl g s)
  | [], _, h, _ => h
  | a :: l, s, h, each => by
    rw [List.foldl_cons]
    exact fold_keeps l (g s a) (each s h a List.mem_cons_self) fun s hs b hb => each s hs b (List.mem_cons_of_mem _ hb)

theorem zipped_mem {α : Type} {l : List α} {a : α} {i : Nat} (h : (a, i) ∈ l.zipIdx) : a ∈ l :=
  List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 h)

/-- A write through a reference gives its targets' roots versions. -/
theorem through_same {st : State σ} {ref : String} {targets : List RefTarget} {place : SPath} {wk : WriteKind}
    {ver : String} {region : State.ThroughSource}
    (off : ∀ t ∈ targets, ¬ F.Whole t.root) :
    (st.writeThrough ref targets place wk ver region).known = st.known ∧
      ∀ r, F.Whole r → (st.writeThrough ref targets place wk ver region).rootVer r = st.rootVer r := by
  rw [writeThrough_eq]
  refine fold_keeps (P := fun T : State σ => T.known = st.known ∧ ∀ r, F.Whole r → T.rootVer r = st.rootVer r)
    _ _ ⟨rfl, fun _ _ => rfl⟩ fun s hs a ha => ?_
  obtain ⟨t, i⟩ := a
  have ne : ∀ r, F.Whole r → r ≠ t.root := fun r hr e => off t (zipped_mem ha) (e ▸ hr)
  unfold throughStep
  dsimp only
  split
  · split
    · refine ⟨?_, fun r hr => ?_⟩
      · exact (addNode_known _ _ _ _).trans ((addNode_known _ _ _ _).trans hs.1)
      · exact (setRoot_rootVer_ne _ _ (ne r hr)).trans ((addNode_rootVer _ _ _ _ _).trans
          ((addNode_rootVer _ _ _ _ _).trans (hs.2 r hr)))
    · exact hs
  · exact hs

theorem known_stays {st : State σ} (g : Good F st) {root : String} (off : ∀ e ∈ F.known, e.1 ≠ root) :
    st.known.filter (·.1 != root) = st.known := by
  refine List.filter_eq_self.2 fun e he => ?_
  exact bne_iff_ne.2 (off e (g.known ▸ he))

theorem calm_same (hl : StateLaws σ) {st : State σ} (w : WF st) (g : Good F st) {a : Act σ} (calm : Calm F a)
    (hf : a.formedIn st = true) (plain : Formed.lets a = false) : Same F st (st.perform a) := by
  have nodes : NodesKept st (st.perform a) := (RootTypes.keeps_act hl w hf).nodes
  cases hq : a.quiet with
  | true => exact same_quiet (perform_quiet hl w a hf hq).1
  | false =>
    cases a with
    | constant name k => exact absurd calm id
    | declare x root v ver =>
      have ne : ∀ r, F.Whole r → r ≠ root := fun r hr e => (show ¬ F.Whole root from calm) (e ▸ hr)
      refine ⟨nodes, ?_, fun r hr => ?_⟩
      · show (st.declare x root v ver).known = st.known
        unfold State.declare
        dsimp only
        split
        · exact addNode_known _ _ _ _
        · rfl
      · show (st.declare x root v ver).rootVer r = st.rootVer r
        unfold State.declare
        dsimp only
        split
        · exact (setRoot_rootVer_ne _ _ (ne r hr)).trans (addNode_rootVer _ _ _ _ _)
        · rfl
    | write root place wk ver =>
      obtain ⟨off, _⟩ : ¬ F.Whole root ∧ (∀ y, root ≠ referentName y) ∧ wk ≠ .effect := calm
      have ne : ∀ r, F.Whole r → r ≠ root := fun r hr e => off (e ▸ hr)
      refine ⟨nodes, ?_, fun r hr => ?_⟩
      · show (st.write root (place.canonical st.canon) (st.canonWrite wk) ver).known = st.known
        unfold State.write
        split
        · split
          · exact addNode_known _ _ _ _
          · rfl
        · rfl
      · show (st.write root (place.canonical st.canon) (st.canonWrite wk) ver).rootVer r = st.rootVer r
        unfold State.write
        split
        · split
          · exact (setRoot_rootVer_ne _ _ (ne r hr)).trans (addNode_rootVer _ _ _ _ _)
          · rfl
        · rfl
    | through ref place wk ver =>
      have T := through_same (F := F) (st := st) (ref := ref) (targets := st.targetsOf st.nodes.length ref)
        (place := place.canonical st.canon) (wk := st.canonWrite wk) (ver := ver) (region := { locs := st.locationsOf })
        (targetsOf_clear g.clear)
      exact ⟨nodes, T.1, T.2⟩
    | atomic root ver ty site =>
      obtain ⟨off, away⟩ : ¬ F.Whole root ∧ ∀ e ∈ F.known, e.1 ≠ root := calm
      have grown : JoinStages.Grows
          { (st.addNode ver (.ver .base) ty).setRoot root ver with
            known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
          (st.atomicEntry root ver ty site) := by
        unfold State.atomicEntry
        dsimp only
        refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
        obtain ⟨c, i⟩ := a
        dsimp only
        split
        · exact JoinStages.addRead_grows _ _ _ _ _ _
        · exact JoinStages.Grows.refl _
      refine ⟨nodes, ?_, fun r hr => ?_⟩
      · refine grown.known.trans ?_
        show (st.addNode ver (.ver .base) ty).known.filter (·.1 != root) = st.known
        rw [addNode_known]
        exact known_stays g away
      · refine (HeaderSummary.rootVer_of_roots grown.roots r).trans ?_
        have ne : r ≠ root := fun e => off (e ▸ hr)
        exact (setRoot_rootVer_ne _ _ ne).trans (addNode_rootVer _ _ _ _ _)
    | leave root => cases plain
    | _ => simp [Act.quiet] at hq

theorem calm_good (hl : StateLaws σ) (S : F.Sound) {st : State σ} (w : WF st) (g : Good F st) {a : Act σ}
    (calm : Calm F a) (hf : a.formedIn st = true) : Good F (st.perform a) := by
  have clear := (stores_act g.clear a (calm_forms calm)).clear g.clear
  cases plain : Formed.lets a with
  | false => exact g.same S (calm_same hl w g calm hf plain) clear (g.projected_act w a)
  | true =>
    obtain ⟨root, rfl⟩ : ∃ root, a = .leave root := by
      cases a <;> simp [Formed.lets] at plain ⊢
    obtain ⟨off, away, _⟩ : ¬ F.passed root ∧ (∀ e ∈ F.known, e.1 ≠ root) ∧
      (∀ e ∈ F.known, e.2.parameter ≠ root) ∧ ¬ F.stays root := calm
    have old : ∀ r ver, (st.leave root).rootVer r = some ver → st.rootVer r = some ver := by
      intro r ver hv
      have mem : (r, ver) ∈ st.roots.filter (·.1 != root) := mem_of_lookup _ hv
      have ne : r ≠ root := bne_iff_ne.1 (List.mem_filter.1 mem).2
      have same : (st.leave root).rootVer r = st.rootVer r := lookup_filter_ne root r ne st.roots
      exact same.symm.trans hv
    refine ⟨(known_stays g away).trans g.known, clear, g.projects, fun r R ver hr hv => ?_, fun y hy => ?_,
      fun r R path ver hr hv => ?_, fun r ver hr hv => g.runs r ver hr (old r ver hv)⟩
    · exact g.held r R ver hr (old r ver hv)
    · have ne : y ≠ root := fun e => off (e ▸ hy)
      exact (lookup_filter_ne root y ne st.roots).trans (g.passed y hy)
    · obtain ⟨version, held⟩ := g.parts r R path ver hr (old r ver hv)
      exact ⟨version, held.kept fun _ _ h => h⟩

/-! ## A binding takes its reference -/

/-- The act `b` forms the reference, or reads the binding, that `d` binds a name
to whose referent the source fixes. -/
def Pair (F : Fixes) (b d : Act σ) : Prop :=
  ∃ x r v ver, d = .declare x r v ver ∧ (∀ R, F.refers r R → F.version r ver) ∧ (¬ F.part r ∧ ¬ F.run r) ∧
    ((∃ R ty, b = .form v R [] ty none ∧ F.capture R = .plain ∧ ∀ R', F.refers r R' → R' = R) ∨
      ∃ y, b = .read v y [] ∧ (∃ R, F.refers y R) ∧ ∀ R', F.refers r R' → F.refers y R')

theorem declare_holds {st : State σ} {x r v ver y : String} {ts : List RefTarget} {ty : σ.Ty} (canon : st.canon v = y)
    (node : st.node? y = some ⟨y, .val (.ref ts), ty⟩) (fresh : st.has ver = false) :
    (st.declare x r v ver).rootVer r = some ver ∧
      (st.declare x r v ver).node? ver = some ⟨ver, .ver (.value y), ty⟩ ∧
      (st.declare x r v ver).node? y = some ⟨y, .val (.ref ts), ty⟩ := by
  have ht : st.tyOf y = some ty := Extend.tyOf_of_node? node
  have shape : st.declare x r v ver =
      { (st.addNode ver (.ver (.value y)) ty).setRoot r ver with names := (x, r) :: st.names } := by
    simp only [State.declare, canon, ht]
  rw [shape]
  exact ⟨setRoot_rootVer_self _ _ _, addNode_node?_self st ver _ ty fresh, addNode_kept st ver _ ty _ _ node⟩

theorem formed_ref {st : State σ} {v R : String} {ty : σ.Ty} {path : SPath} (hf : (Act.form v R path ty none).formedIn st = true) :
    ∃ t : RefTarget, (st.perform (.form v R path ty none)).canon v = v ∧
      (st.perform (.form v R path ty none)).node? v = some ⟨v, .val (.ref [t]), ty⟩ ∧
      t.root = R ∧ t.path = path.canonical st.canon ∧ t.cond = [] ∧ t.choice = none ∧ t.capture = .plain := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  have N := fresh_name hf.1.1
  cases hR : st.rootVer R with
  | none =>
    have path := hf.1.2
    simp [State.referencePath, State.versionType, hR] at path
  | some vR =>
    let t : RefTarget := { cond := [], root := R, ver := vR, path := path.canonical st.canon, projection := st.projectionOf R }
    have made : st.perform (.form v R path ty none) = st.addValue v (.ref [t]) ty := by
      show st.formRef v R path ty none = _
      unfold State.formRef
      rw [hR]
    rw [made]
    refine ⟨t, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · rw [addValue_canon]
      exact canon_of_free N.free
    · unfold State.node?
      rw [addValue_nodes]
      exact addNode_node?_self st v _ ty N.new

theorem read_ref (hl : StateLaws σ) {st : State σ} (w : WF st) {v y vy x : String} {ts : List RefTarget} {ty : σ.Ty}
    (hf : (Act.read v y []).formedIn st = true) (plain : st.formal? y = none) (hv : st.rootVer y = some vy)
    (h1 : st.node? vy = some ⟨vy, .ver (.value x), ty⟩) (h2 : st.node? x = some ⟨x, .val (.ref ts), ty⟩) :
    (st.perform (.read v y [])).canon v = x ∧
      (st.perform (.read v y [])).node? x = some ⟨x, .val (.ref ts), ty⟩ := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  have N := fresh_name hf.1.1
  have hx : st.has x = true := Growing.has_of_node? h2
  have t1 : st.tyOf vy = some ty := Extend.tyOf_of_node? h1
  have t2 : st.tyOf x = some ty := Extend.tyOf_of_node? h2
  have older : st.olderRead ty st.nodes.length vy [] = some x := by
    show StateProof.Growing.olderRead st vy [] ty = some x
    rw [olderRead_whole]
    unfold State.olderAt
    simp [h1, t2, hl.same_ty_refl]
  have made : st.perform (.read v y []) = (st.alias v x).addTypeFacts v x ty := by
    show st.readPlace v y [] = _
    have whole : st.versionRead y [] = true := by
      unfold State.versionRead
      rw [plain]
    have projection : st.projectionOf y = none := by
      unfold State.projectionOf
      rw [plain]
      rfl
    unfold State.readPlace
    rw [whole, ite_eq_left rfl]
    unfold State.readInto
    rw [hv]
    dsimp only
    rw [projection]
    dsimp only
    rw [readVer_eq]
    have canonical : SPath.canonical [] st.canon = [] := rfl
    rw [canonical, t1]
    show (match st.olderRead ty st.nodes.length vy [] with
      | some x => (st.alias v x).addTypeFacts v x ty
      | none => st.addValue v (.read vy []) ty) = _
    rw [older]
  rw [made]
  constructor
  · rw [Bounds.addTypeFacts_canon, alias_canon w hx, N.new]
    rfl
  · unfold State.node?
    rw [addTypeFacts_nodes, alias_nodes]
    exact h2

namespace FixedValue

variable {st T : State σ} {ver x : String} {ty : σ.Ty} {ts : List RefTarget}

theorem read (h : FixedValue st ver x ty ts) (hl : StateLaws σ) (w : WF st) {v y : String}
    (formed : (Act.read v y []).formedIn st = true) (plain : st.formal? y = none)
    (root : st.rootVer y = some ver) :
    let after := st.perform (.read v y [])
    after.canon v = x ∧ after.node? x = some ⟨x, .val (.ref ts), ty⟩ ∧ after.placesKnown x = true := by
  obtain ⟨canon, node⟩ := read_ref hl w formed plain root h.version h.value
  refine ⟨canon, node, ?_⟩
  have self := node_alias (RootTypes.perform_wf hl w formed) node
  have mem := (node?_mem node).1
  unfold State.placesKnown
  cases e : (st.perform (.read v y [])).nodes with
  | nil => rw [e] at mem; cases mem
  | cons a l =>
    rw [List.length_cons, State.targetsKnown, self, node]
    cases ts with
    | nil => exact False.elim (h.nonempty rfl)
    | cons => rfl

theorem copy (h : FixedValue st ver x ty ts) (hl : StateLaws σ) (w : WF st) {v y : String}
    (formed : (Act.read v y []).formedIn st = true) (plain : st.formal? y = none)
    (root : st.rootVer y = some ver) (binder r next : String)
    (fresh : (st.perform (.read v y [])).has next = false) :
    let after := (st.perform (.read v y [])).declare binder r v next
    after.rootVer r = some next ∧ FixedValue after next x ty ts := by
  obtain ⟨canon, node, _⟩ := h.read hl w formed plain root
  obtain ⟨bound, version, value⟩ := declare_holds (x := binder) (r := r) canon node fresh
  exact ⟨bound, version, value, h.nonempty⟩

end FixedValue

/-- What a declaration keeps, given what it says of the binding it makes. -/
theorem declare_good (hl : StateLaws σ) {st : State σ} (w : WF st) (g : Good F st) {x r v ver : String}
    (hd : (Act.declare x r v ver : Act σ).formedIn st = true)
    (holds : ∀ R, F.refers r R → F.version r ver ∧ Holds F (st.perform (.declare x r v ver)) ver R)
    (part : ∀ R path, F.spot r R path → F.version r ver ∧ SpotHeld (st.perform (.declare x r v ver)) ver R path)
    (run : F.run r → F.version r ver) :
    Good F (st.perform (.declare x r v ver)) := by
  have kept := (RootTypes.keeps_act hl w hd).nodes
  obtain ⟨_, _, _, roots, _, _, known, _⟩ := declare_state hd
  have self : (st.perform (.declare x r v ver)).rootVer r = some ver := by
    unfold State.rootVer
    rw [roots, List.lookup_cons, beq_self_eq_true]
  have other : ∀ r', r' ≠ r → (st.perform (.declare x r v ver)).rootVer r' = st.rootVer r' := by
    intro r' ne
    unfold State.rootVer
    rw [roots, List.lookup_cons, beq_eq_false_iff_ne.2 ne, lookup_filter_ne r r' ne]
  refine ⟨known.trans g.known, (stores_declare _ _ _ _ _).clear g.clear,
    (stores_declare _ _ _ _ _).clear g.projects, fun r' R' ver' hr hv => ?_,
    fun y hy => ?_, fun r' R' path ver' hr hv => ?_, fun r' ver' hr hv => ?_⟩
  · by_cases e : r' = r
    · subst e
      cases self.symm.trans hv
      exact holds R' hr
    · rw [other r' e] at hv
      obtain ⟨a1, a2⟩ := g.held r' R' ver' hr hv
      exact ⟨a1, a2.kept kept⟩
  · by_cases e : y = r
    · -- A name comes to exist where it has no version, and the parameter has one.
      subst e
      have new := hd
      simp only [Act.formedIn, State.placementFresh, Bool.and_eq_true] at new
      have none_ := new.1.2.1.1
      rw [g.passed _ hy] at none_
      cases none_
    · exact (other y e).trans (g.passed y hy)
  · by_cases e : r' = r
    · subst e
      cases self.symm.trans hv
      exact part R' path hr
    · rw [other r' e] at hv
      obtain ⟨a1, a2⟩ := g.parts r' R' path ver' hr hv
      exact ⟨a1, a2.kept kept⟩
  · by_cases e : r' = r
    · subst e
      cases self.symm.trans hv
      exact run hr
    · rw [other r' e] at hv
      exact g.runs r' ver' hr hv

/-- After both acts the state says of the bindings what the source does. -/
theorem pair_good (hl : StateLaws σ) (S : F.Sound) {st : State σ} (w : WF st) (g : Good F st) {b d : Act σ}
    (calm : Calm F b) (pair : Pair F b d) (hb : b.formedIn st = true) (hd : d.formedIn (st.perform b) = true) :
    Good F ((st.perform b).perform d) := by
  obtain ⟨x, r, v, ver, rfl, version, notPart, kind⟩ := pair
  have w1 := RootTypes.perform_wf hl w hb
  have g1 := calm_good hl S w g calm hb
  have fresh : (st.perform b).has ver = false := by
    simp only [Act.formedIn, Bool.and_eq_true] at hd
    exact (fresh_name hd.1.1).new
  refine declare_good hl w1 g1 hd (fun R' hR' => ⟨version R' hR', ?_⟩) (fun R path h => absurd ⟨R, path, h⟩ notPart.1)
    fun h => absurd h notPart.2
  rcases kind with ⟨R, ty, rfl, plain, only⟩ | ⟨y, rfl, whole, only⟩
  · cases only R' hR'
    obtain ⟨t, c, node, h1, h2, h3, h4, h5⟩ := formed_ref hb
    obtain ⟨_, a2, a3⟩ := declare_holds (x := x) (r := r) c node fresh
    refine ⟨v, t, ty, a2, a3, h1, h2, h3, h4, h5.trans plain.symm, ?_⟩
    intro run
    rw [h5] at run
    cases run
  · have hy := only R' hR'
    obtain ⟨vy, hv⟩ := read_version hb
    obtain ⟨_, z, t, ty, h1, h2, h3⟩ := g.held y R' vy hy hv
    obtain ⟨c, node⟩ := read_ref hl w hb (S.formal_none w g (F.whole_of hy)) hv h1 h2
    obtain ⟨_, a2, a3⟩ := declare_holds (x := x) (r := r) c node fresh
    exact ⟨z, t, ty, a2, a3, h3⟩

/-! ## A reference to a fixed place that is no run -/

/-- A name of a reference value has the targets of its node. -/
theorem ref_targets {st : State σ} {v x : String} {ts : List RefTarget} {ty : σ.Ty} (canon : st.canon v = x)
    (node : st.node? x = some ⟨x, .val (.ref ts), ty⟩) : st.targetsOf st.nodes.length v = ts := by
  have mem := (node?_mem node).1
  cases eq : st.nodes with
  | nil => rw [eq] at mem; cases mem
  | cons =>
    rw [List.length_cons, State.targetsOf, State.targetsVia, canon, node]
    rfl

theorem plain_canonical {path : SPath} (named : ∀ i, SStep.index i ∉ path) (names : String → String) :
    path.canonical names = path := by
  unfold SPath.canonical
  refine (List.map_congr_left fun s mem => ?_).trans (List.map_id _)
  cases s with
  | index i => exact absurd mem (named i)
  | field _ | payload _ _ => rfl

/-- The value `v` names is a reference each of whose targets is as `P` says. -/
def RefersAll (st : State σ) (v : String) (P : RefTarget → Prop) : Prop :=
  ∃ x ty ts, st.canon v = x ∧ st.node? x = some ⟨x, .val (.ref ts), ty⟩ ∧ ts ≠ [] ∧ ∀ t ∈ ts, P t

theorem RefersAll.act (hl : StateLaws σ) {st : State σ} (w : WF st) {v : String} {P : RefTarget → Prop}
    (h : RefersAll st v P) {a : Act σ} (hf : a.formedIn st = true) : RefersAll (st.perform a) v P := by
  obtain ⟨x, ty, ts, canon, node, some_, each⟩ := h
  have keeps := RootTypes.keeps_act hl w hf
  have named : RootTypes.valueTy st v = some ty := by
    unfold RootTypes.valueTy State.tyOf
    rw [canon, node]
    rfl
  exact ⟨x, ty, ts, (keeps.names.canon (RootTypes.known_of_ty named)).trans canon, keeps.nodes _ _ node, some_, each⟩

theorem RefersAll.acts (hl : StateLaws σ) {v : String} {P : RefTarget → Prop} : ∀ {as : List (Act σ)} {st : State σ},
    WF st → RefersAll st v P → st.actsFormed as = true → RefersAll (st.applyAll as) v P
  | [], _, _, h, _ => h
  | a :: as, st, w, h, hf => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (a.formedIn st && (st.perform a).actsFormed as) = true from hf)
    exact RefersAll.acts hl (as := as) (RootTypes.perform_wf hl w h1) (h.act hl w h1) h2

/-- The value `v` names is a reference none of whose targets is a run. -/
def OffRuns (st : State σ) (v : String) : Prop :=
  ∃ x ty ts, st.canon v = x ∧ st.node? x = some ⟨x, .val (.ref ts), ty⟩ ∧ ts ≠ [] ∧
    ∀ t ∈ ts, t.capture.isRun = false

theorem OffRuns.acts (hl : StateLaws σ) {v : String} {as : List (Act σ)} {st : State σ} (w : WF st) (h : OffRuns st v)
    (hf : st.actsFormed as = true) : OffRuns (st.applyAll as) v :=
  RefersAll.acts (P := fun t => t.capture.isRun = false) hl w h hf

theorem Count.off {st : State σ} {x : String} (h : Count st (st.canon x)) : OffRuns st x := by
  obtain ⟨ts, ty, node, nonempty, _, each⟩ := h
  exact ⟨_, ty, ts, rfl, node, nonempty, fun t mem => (each t mem).off⟩

theorem Count.acts (hl : StateLaws σ) {st : State σ} (w : WF st) {v : String} (h : Count st (st.canon v)) {as : List (Act σ)}
    (hf : st.actsFormed as = true) : Count (st.applyAll as) ((st.applyAll as).canon v) := by
  have keeps := RootTypes.keeps_acts hl w hf
  have named : ∃ ty, RootTypes.valueTy st v = some ty := by
    obtain ⟨_, ty, node, _⟩ := h
    exact ⟨ty, Extend.tyOf_of_node? node⟩
  obtain ⟨_, named⟩ := named
  rw [keeps.names.canon (RootTypes.known_of_ty named)]
  exact h.kept keeps.nodes

/-- The value a reference formed below another names. -/
theorem part_value {st : State σ} {name x : String} {path : SPath} {ty : σ.Ty}
    (hf : (Act.refPart name x path ty).formedIn st = true) :
    (st.perform (.refPart name x path ty)).canon name = name ∧
      (st.perform (.refPart name x path ty)).node? name = some ⟨name, .val (.ref ((st.targetsOf st.nodes.length x).filterMap
        (st.partTarget (st.canon x) (path.canonical st.canon)))), ty⟩ ∧
      (st.targetsOf st.nodes.length x).filterMap (st.partTarget (st.canon x) (path.canonical st.canon)) ≠ [] := by
  have kept := part_roots hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  have free := fresh_name hf.1.1.1.1.1
  let us := (st.targetsOf st.nodes.length x).filterMap (st.partTarget (st.canon x) (path.canonical st.canon))
  have canon : (st.addValue name (.ref us) ty).canon name = name := by
    rw [addValue_canon]
    exact canon_of_free free.free
  have node : (st.addValue name (.ref us) ty).node? name = some ⟨name, .val (.ref us), ty⟩ := by
    unfold State.node?
    rw [addValue_nodes]
    exact addNode_node?_self st name _ ty free.new
  exact ⟨canon, node, kept.nonempty⟩

theorem no_offset {path : SPath} (h : ∀ i, SStep.index i ∉ path) : State.startsAtOffset path = false := by
  cases path with
  | nil => rfl
  | cons s rest =>
    cases s with
    | index i => exact absurd List.mem_cons_self (h i)
    | field _ | payload _ _ => rfl

/-- Below a run or a number of entries, a path that starts with no offset can only name
the number of the entries. -/
theorem number_below (laws : StateLaws σ) {st : State σ} (wf : WF st) {name x : String} {path : SPath} {ty : σ.Ty}
    (held : RefersAll st x fun t => t.capture.isRun = true ∨ CountTarget st t)
    (off : State.startsAtOffset path = false) (formed : (Act.refPart name x path ty).formedIn st = true) :
    Count (st.perform (.refPart name x path ty)) ((st.perform (.refPart name x path ty)).canon name) := by
  have keeps := RootTypes.keeps_act laws wf formed
  obtain ⟨canon, value, some_⟩ := part_value formed
  obtain ⟨_, _, ts, rfl, node, nonempty, kinds⟩ := held
  have targets := ref_targets (v := x) rfl node
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have all := formed.2
  rw [targets] at all
  have counts : ∀ {view : σ.Ty} {p : SPath}, σ.entriesLength view p = true → p = [.field "len"] := fun h => by
    unfold StateSetting.entriesLength at h
    exact eq_of_beq (Bool.and_eq_true_iff.1 h).2
  have number : ∀ {parent : String} {view : σ.Ty} {part : RefTarget}, part.capture = .element parent [.field "len"] →
      (st.tyOf parent).bind σ.referent = some view → σ.entriesLength view [.field "len"] = true →
      st.placeFormed part ty = true → σ.referent ty = some (σ.int 64 false) := by
    intro parent view part capture typed counts formed
    unfold State.placeFormed State.placeTy at formed
    rw [capture] at formed
    simp only [typed, Option.bind_some, counts, eq_self, ite_true, Bool.and_eq_true, Option.any_some] at formed
    obtain ⟨u, refers, same⟩ := (Option.any_eq_true _ _).1 formed.2
    rw [refers, laws.same_ty _ _ same]
  -- Each target read below `x` is the number of entries of a run.
  have each : ∀ t ∈ ts, ∃ parent view, (st.tyOf parent).bind σ.referent = some view ∧
      σ.entriesLength view [.field "len"] = true ∧ σ.referent ty = some (σ.int 64 false) ∧
      ∀ u, st.partTarget (st.canon x) (path.canonical st.canon) t = some u →
        u.capture = .element parent [.field "len"] := by
    intro t mem
    obtain ⟨starts, one⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 all t mem)
    obtain ⟨part, made, placed⟩ := (Option.any_eq_true _ _).1 one
    rcases kinds t mem with run | ⟨parent, view, capture, typed, len⟩
    · have unheld : st.offsetHeld t path = false := by
        unfold State.offsetHeld
        rw [off]
        rfl
      rw [run, unheld] at starts
      obtain ⟨view, typed, len⟩ := (Option.any_eq_true _ _).1
        (show ((st.tyOf (st.canon x)).bind σ.referent).any (fun ty => σ.entriesLength ty path) = true by simpa using starts)
      obtain rfl := counts len
      have shape : ∀ q : SPath, ∀ u, st.partTarget (st.canon x) q t = some u → u.capture = .element (st.canon x) q := by
        intro q u eq
        unfold State.partTarget at eq
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
        cases kind : t.capture <;> rw [kind] at run <;> first | rfl | cases run
      exact ⟨st.canon x, view, typed, len,
        number (shape _ _ made) typed len placed, shape _⟩
    · have shape : ∀ q : SPath, ∀ u, st.partTarget (st.canon x) q t = some u →
          u.capture = .element parent ([.field "len"] ++ q) := by
        intro q u eq
        unfold State.partTarget at eq
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
        rw [capture] <;> rfl
      have last : path = [] := by
        cases path with
        | nil => rfl
        | cons s rest =>
          exfalso
          have capture := shape _ _ made
          unfold State.placeFormed State.placeTy at placed
          rw [capture] at placed
          have no : σ.entriesLength view ([.field "len"] ++ s :: rest) = false := by
            cases yes : σ.entriesLength view ([.field "len"] ++ s :: rest) with
            | false => rfl
            | true => cases counts yes
          obtain ⟨el, entries⟩ : ∃ el, σ.entryElement view = some el := by
            unfold StateSetting.entriesLength at len
            exact Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 len).1).1
          have none_ : pathTy σ view ([.field "len"] ++ s :: rest) = none := by
            show (σ.field view "len").bind _ = none
            rw [laws.entries_no_field _ _ _ entries]
            rfl
          simp only [typed, Option.bind_some, no, Bool.false_eq_true, ite_false, none_, Option.any_none, Bool.and_false]
            at placed
      subst last
      exact ⟨parent, view, typed, len,
        number (shape [] _ made) typed len placed, shape []⟩
  refine ⟨_, ty, by rw [canon]; exact value, some_, ?_, fun u mem => ?_⟩
  · obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨_, _, _, _, is, _⟩ := each t mem
    exact is
  · obtain ⟨t, inside, made⟩ := List.mem_filterMap.1 mem
    rw [targets] at inside
    obtain ⟨parent, view, typed, len, _, shape⟩ := each t inside
    obtain ⟨v, ofType, refers⟩ := Option.bind_eq_some_iff.1 typed
    exact ⟨parent, view, shape u made, by rw [keeps.nodes.tyOf _ ofType]; exact refers, len⟩

/-- The value `v` names is a reference to the place `path` below `R` alone, or to the number
of the entries some selection has. -/
def OnSpot (st : State σ) (v R : String) (path : SPath) : Prop := RefersAll st v (AtSpot R path) ∨ Count st (st.canon v)

theorem OnSpot.off {st : State σ} {v R : String} {path : SPath} (h : OnSpot st v R path) : OffRuns st v := by
  rcases h with ⟨x, ty, ts, canon, node, some_, each⟩ | number
  · refine ⟨x, ty, ts, canon, node, some_, fun t mem => ?_⟩
    rw [(each t mem).2.2]
    rfl
  · exact number.off

theorem OnSpot.acts (hl : StateLaws σ) {st : State σ} (w : WF st) {v R : String} {path : SPath} (h : OnSpot st v R path)
    {as : List (Act σ)} (hf : st.actsFormed as = true) : OnSpot (st.applyAll as) v R path :=
  h.imp (fun place => place.acts hl w hf) fun number => number.acts hl w hf

/-- A copy of a binding of a fixed place refers to that place. -/
theorem read_spot (hl : StateLaws σ) (S : F.Sound) {st : State σ} (w : WF st) (g : Good F st) {v y R : String}
    {path : SPath} (spot : F.spot y R path) (hf : (Act.read v y [] : Act σ).formedIn st = true) :
    OnSpot (st.perform (.read v y [])) v R path := by
  obtain ⟨vy, hv⟩ := read_version hf
  obtain ⟨_, x, ty, ts, fixed, each⟩ := g.parts y R path vy spot hv
  obtain ⟨canon, node, _⟩ := fixed.read hl w hf (S.formal_none w g (.inr (.inl ⟨R, path, spot⟩))) hv
  rcases each with each | number
  · exact .inl ⟨x, ty, ts, canon, node, fixed.nonempty, each⟩
  · refine .inr ?_
    rw [canon]
    exact number.kept (RootTypes.keeps_act hl w hf).nodes

/-- A reference below one to a fixed place is to the place further down. -/
theorem OnSpot.below (hl : StateLaws σ) {st : State σ} (w : WF st) {v x R : String} {front path : SPath} {ty : σ.Ty}
    (h : OnSpot st x R front) (named : ∀ i, SStep.index i ∉ path) (hf : (Act.refPart v x path ty).formedIn st = true) :
    OnSpot (st.perform (.refPart v x path ty)) v R (front ++ path) := by
  rcases h with ⟨_, _, ts, canon, node, _, each⟩ | ⟨ts, tx, node, nonempty, _, each⟩
  · obtain ⟨canon', value, some_⟩ := part_value hf
    refine .inl ⟨v, ty, _, canon', value, some_, fun t mem => ?_⟩
    obtain ⟨parent, inside, made⟩ := List.mem_filterMap.1 mem
    rw [ref_targets canon node] at inside
    obtain ⟨root, steps, plain⟩ := each parent inside
    unfold State.partTarget at made
    rw [plain] at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    refine ⟨root, ?_, rfl⟩
    show parent.path ++ path.canonical st.canon = front ++ path
    rw [steps, plain_canonical named]
  · exact .inr (number_below hl w ⟨_, tx, ts, rfl, node, nonempty, fun t mem => Or.inr (each t mem)⟩ (no_offset named) hf)

theorem Fixes.capture_kind (F : Fixes) (R : String) : F.capture R = .plain ∨ (F.capture R).isRun = true := by
  unfold Fixes.capture
  cases (F.known.lookup R).bind (·.mode) with
  | none => exact .inl rfl
  | some _ => exact .inr rfl

/-- The acts `as` give the name `v` a reference to the place `path` below `R`, by a path
with no subscript: they form it of the root, or below a reference to the whole of the root
or to a fixed place below it, or copy a binding the source fixes that place for. -/
inductive SpotMade (F : Fixes) : List (Act σ) → String → String → SPath → Prop
  | later {as : List (Act σ)} {v R : String} {path : SPath} (bs : List (Act σ)) : SpotMade F as v R path →
      SpotMade F (as ++ bs) v R path
  | form {as : List (Act σ)} {v R : String} {path : SPath} {ty : σ.Ty} : (∀ i, SStep.index i ∉ path) →
      SpotMade F (as ++ [.form v R path ty none]) v R path
  | copy {as : List (Act σ)} {v y R : String} {path : SPath} : F.spot y R path → SpotMade F (as ++ [.read v y []]) v R path
  | whole {pre post : List (Act σ)} {v x y R : String} {path : SPath} {ty : σ.Ty} : F.refers y R →
      (∀ i, SStep.index i ∉ path) → SpotMade F ((pre ++ .read x y [] :: post) ++ [.refPart v x path ty]) v R path
  | further {as : List (Act σ)} {v x R : String} {front path : SPath} {ty : σ.Ty} : SpotMade F as x R front →
      (∀ i, SStep.index i ∉ path) → SpotMade F (as ++ [.refPart v x path ty]) v R (front ++ path)

/-- Where the state says of the bindings what the source does at each act, the name refers to
that place. -/
theorem SpotMade.held (hl : StateLaws σ) (S : F.Sound) {as : List (Act σ)} {v R : String} {path : SPath}
    (h : SpotMade F as v R path) : ∀ {st : State σ},
      (∀ pre post, as = pre ++ post → WF (st.applyAll pre) ∧ Good F (st.applyAll pre)) → st.actsFormed as = true →
        OnSpot (st.applyAll as) v R path := by
  induction h with
  | @later as v R path bs _ ih =>
    intro st good hf
    obtain ⟨f1, f2⟩ := RootTypes.formed_append hf
    rw [RootTypes.applyAll_append]
    exact (ih (fun pre post e => good pre (post ++ bs) (by rw [e, List.append_assoc])) f1).acts hl (good as bs rfl).1 f2
  | @form as v R path ty named =>
    intro st _ hf
    obtain ⟨_, f2⟩ := RootTypes.formed_append hf
    rw [RootTypes.applyAll_append]
    obtain ⟨t, canon, node, root, steps, _, _, plain⟩ := formed_ref (RootTypes.formed_one f2)
    refine .inl ⟨v, ty, [t], canon, node, List.cons_ne_nil _ _, fun u mem => ?_⟩
    rw [List.mem_singleton.1 mem]
    exact ⟨root, steps.trans (plain_canonical named _), plain⟩
  | @copy as v y R path spot =>
    intro st good hf
    obtain ⟨_, f2⟩ := RootTypes.formed_append hf
    rw [RootTypes.applyAll_append]
    obtain ⟨w, g⟩ := good as _ rfl
    exact read_spot hl S w g spot (RootTypes.formed_one f2)
  | @whole pre post v x y R path ty refers named =>
    intro st good hf
    obtain ⟨f1, f2⟩ := RootTypes.formed_append hf
    obtain ⟨p1, p2⟩ := RootTypes.formed_append f1
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1
      (show ((Act.read x y []).formedIn (st.applyAll pre) &&
        ((st.applyAll pre).perform (.read x y [])).actsFormed post) = true from p2)
    obtain ⟨w, g⟩ := good pre (.read x y [] :: post ++ [.refPart v x path ty]) (by rw [List.append_assoc])
    obtain ⟨vy, hv⟩ := read_version one
    obtain ⟨_, z, t, tx, version, value, atRoot, bare, _, _, capture, _⟩ := g.held y R vy refers hv
    have fixed : FixedValue (st.applyAll pre) vy z tx [t] := ⟨version, value, List.cons_ne_nil _ _⟩
    obtain ⟨canon, node, _⟩ := fixed.read hl w one (S.formal_none w g (F.whole_of refers)) hv
    have first : RefersAll ((st.applyAll pre).perform (.read x y [])) x fun u =>
        u.root = R ∧ u.path = [] ∧ u.capture = F.capture R :=
      ⟨z, tx, [t], canon, node, List.cons_ne_nil _ _, fun u mem => by
        rw [List.mem_singleton.1 mem]
        exact ⟨atRoot, bare, capture⟩⟩
    have held := first.acts hl (RootTypes.perform_wf hl w one) rest
    have all : st.applyAll (pre ++ .read x y [] :: post) = ((st.applyAll pre).perform (.read x y [])).applyAll post := by
      rw [RootTypes.applyAll_append]
      rfl
    have last := RootTypes.formed_one f2
    have w' := (good (pre ++ .read x y [] :: post) _ rfl).1
    rw [RootTypes.applyAll_append]
    rw [← all] at held
    obtain ⟨z', tz, us, canon', node', some_, each⟩ := held
    rcases F.capture_kind R with plain | run
    · exact OnSpot.below (front := []) (path := path) hl w' (.inl ⟨z', tz, us, canon', node', some_, fun u mem =>
        ⟨(each u mem).1, (each u mem).2.1, (each u mem).2.2.trans plain⟩⟩) named last
    · refine .inr (number_below hl w' ⟨z', tz, us, canon', node', some_, fun u mem => Or.inl ?_⟩ (no_offset named) last)
      rw [(each u mem).2.2]
      exact run
  | @further as v x R front path ty _ named ih =>
    intro st good hf
    obtain ⟨f1, f2⟩ := RootTypes.formed_append hf
    rw [RootTypes.applyAll_append]
    exact (ih (fun pre post e => good pre (post ++ [.refPart v x path ty]) (by rw [e, List.append_assoc])) f1).below hl
      (good as _ rfl).1 named (RootTypes.formed_one f2)

/-- A binding of a name that has the reference the source fixes for it, if it fixes one to a
place or to a run, keeps what the state says of every binding. -/
theorem bound_good (hl : StateLaws σ) {st : State σ} (w : WF st) (g : Good F st) {x r v ver : String}
    (version : F.version r ver) (apart : ∀ R, ¬ F.refers r R) (value : ∀ R path, F.spot r R path → OnSpot st v R path)
    (hd : (Act.declare x r v ver : Act σ).formedIn st = true) : Good F (st.perform (.declare x r v ver)) := by
  refine declare_good hl w g hd (fun R h => absurd h (apart R)) (fun R path spot => ⟨version, ?_⟩) fun _ => version
  have fresh : st.has ver = false := by
    simp only [Act.formedIn, Bool.and_eq_true] at hd
    exact (fresh_name hd.1.1).new
  rcases value R path spot with ⟨y, ty, ts, canon, node, some_, each⟩ | number
  · obtain ⟨_, a2, a3⟩ := declare_holds (x := x) (r := r) canon node fresh
    exact ⟨y, ty, ts, ⟨a2, a3, some_⟩, .inl each⟩
  · have kept := number.kept (RootTypes.keeps_act hl w hd).nodes
    obtain ⟨ts, ty, node, some_, _⟩ := number
    obtain ⟨_, a2, a3⟩ := declare_holds (x := x) (r := r) rfl node fresh
    exact ⟨_, ty, ts, ⟨a2, a3, some_⟩, .inr kept⟩

/-! ## The acts that give a run -/

/-- The acts `as` give the name `v` a run that starts where the source says: they form it
of storage, or divide or copy one that does. The run a parameter was passed is read of
its binding. A run divided may also be read of a binding of a fixed part: such a
reference is no run, so the state refuses the act. Below a run, a path that starts with
no offset can only be that of the number of selected entries. -/
inductive RunMade (F : Fixes) : List (Act σ) → String → Prop
  | later {as : List (Act σ)} {v : String} (bs : List (Act σ)) : RunMade F as v → RunMade F (as ++ bs) v
  | copy {as : List (Act σ)} {v y : String} : F.run y → RunMade F (as ++ [.read v y []]) v
  | storage {as : List (Act σ)} {v len root : String} {path : SPath} {ty : σ.Ty} {sel : Capture} {e : Term} :
      (∀ mode lo hi y, sel ≠ .interval mode lo hi (some y)) → RunMade F (as ++ [.formRange v len root path ty sel e]) v
  | divided {as : List (Act σ)} {v len root x lo hi : String} {path : SPath} {ty : σ.Ty} {mode : RangeMode} {e : Term} :
      RunMade F as x → RunMade F (as ++ [.formRange v len root path ty (.interval mode lo hi (some x)) e]) v
  | passed {pre post : List (Act σ)} {v len root x y lo hi : String} {path : SPath} {ty : σ.Ty} {mode : RangeMode}
      {e : Term} : ((∃ R, F.refers y R) ∨ F.part y) →
      RunMade F ((pre ++ .read x y [] :: post) ++ [.formRange v len root path ty (.interval mode lo hi (some x)) e]) v
  | slice {as : List (Act σ)} {v len x lo hi : String} {ty : σ.Ty} {mode : RangeMode} {e : Term} :
      RunMade F as x → RunMade F (as ++ [.slice v len x mode lo hi ty e]) v
  | part {as : List (Act σ)} {v x : String} {path : SPath} {ty : σ.Ty} : RunMade F as x →
      State.startsAtOffset path = false → RunMade F (as ++ [.refPart v x path ty]) v

theorem filter_last {keep : Act σ → Bool} (alike : ∀ a, Formed.lets a = false → keep a = true) (as : List (Act σ))
    (a : Act σ) (plain : Formed.lets a = false) : (as ++ [a]).filter keep = as.filter keep ++ [a] := by
  rw [List.filter_append, List.filter_cons, alike a plain] <;> rfl

/-- A choice of the acts that takes all that let no root leave keeps those that give the
reference to a place. -/
theorem SpotMade.kept {as : List (Act σ)} {v R : String} {path : SPath} (h : SpotMade F as v R path)
    {keep : Act σ → Bool} (alike : ∀ a, Formed.lets a = false → keep a = true) :
    SpotMade F (as.filter keep) v R path := by
  induction h with
  | later bs _ ih =>
    rw [List.filter_append]
    exact .later _ ih
  | form named => rw [filter_last alike _ _ rfl]; exact .form named
  | copy spot => rw [filter_last alike _ _ rfl]; exact .copy spot
  | whole refers named =>
    rw [filter_last alike _ _ rfl, List.filter_append, List.filter_cons, alike _ rfl]
    exact .whole refers named
  | further _ named ih => rw [filter_last alike _ _ rfl]; exact .further ih named

/-- And those that give the run. -/
theorem RunMade.kept {as : List (Act σ)} {v : String} (h : RunMade F as v) {keep : Act σ → Bool}
    (alike : ∀ a, Formed.lets a = false → keep a = true) : RunMade F (as.filter keep) v := by
  have last := filter_last alike
  induction h with
  | later bs _ ih =>
    rw [List.filter_append]
    exact .later _ ih
  | copy run => rw [last _ _ rfl]; exact .copy run
  | storage of_ => rw [last _ _ rfl]; exact .storage of_
  | divided _ ih => rw [last _ _ rfl]; exact .divided ih
  | passed from_ =>
    rw [last _ _ rfl, List.filter_append, List.filter_cons, alike _ rfl]
    exact .passed from_
  | slice _ ih => rw [last _ _ rfl]; exact .slice ih
  | part _ off ih => rw [last _ _ rfl]; exact .part ih off

/-! ## Lists of acts -/

/-- The act `d` binds a name to what the acts `before` give: to the place the source fixes
for the binding, or to a run, where it is of one. -/
def Bound (F : Fixes) (before : List (Act σ)) (d : Act σ) : Prop :=
  ∃ x r v ver, d = .declare x r v ver ∧ F.version r ver ∧ (∀ R, ¬ F.refers r R) ∧
    (∀ R path, F.spot r R path → SpotMade F before v R path) ∧ (F.run r → RunMade F before v)

theorem Bound.later {before : List (Act σ)} {d : Act σ} (h : Bound F before d) (bs : List (Act σ)) :
    Bound F (before ++ bs) d := by
  obtain ⟨x, r, v, ver, is, version, apart, spots, runs⟩ := h
  exact ⟨x, r, v, ver, is, version, apart, fun R path spot => (spots R path spot).later bs, fun run => (runs run).later bs⟩

/-- A list of acts that are calm, but for the binding of a reference. The reference to a
whole root is given by the act before its binding. One to a part of a root, or to a run, is
given by acts earlier in the list, not always the one before: the arms of a match take
every payload before they bind the first. -/
inductive Walks (F : Fixes) : List (Act σ) → Prop
  | nil : Walks F []
  | calm {a : Act σ} {as : List (Act σ)} : Calm F a → Walks F as → Walks F (a :: as)
  | pair {b d : Act σ} {as : List (Act σ)} : Calm F b → Pair F b d → Walks F as → Walks F (b :: d :: as)
  | bound {before : List (Act σ)} {d : Act σ} {as : List (Act σ)} : Walks F before → Bound F before d → Walks F as →
      Walks F (before ++ d :: as)

theorem Walks.append {xs ys : List (Act σ)} (h : Walks F xs) (h' : Walks F ys) : Walks F (xs ++ ys) := by
  induction h with
  | nil => exact h'
  | calm c _ ih => exact .calm c ih
  | pair c p _ ih => exact .pair c p ih
  | bound b d _ _ ih =>
    rw [List.append_assoc]
    exact .bound b d ih

/-- What each kind of act keeps, such a list keeps. -/
theorem Walks.each {motive : List (Act σ) → Prop} (nil : motive [])
    (calm : ∀ a as, Calm F a → motive as → motive (a :: as))
    (pair : ∀ b d as, Calm F b → Pair F b d → motive as → motive (b :: d :: as))
    (bound : ∀ before x r v ver as, motive before → motive as → motive (before ++ .declare x r v ver :: as))
    {as : List (Act σ)} (h : Walks F as) : motive as := by
  induction h with
  | nil => exact nil
  | calm c _ ih => exact calm _ _ c ih
  | pair c p _ ih => exact pair _ _ _ c p ih
  | bound _ d _ ih0 ih =>
    obtain ⟨x, r, v, ver, rfl, _⟩ := d
    exact bound _ x r v ver _ ih0 ih

/-- Each act of such a list is calm or binds a name. -/
theorem Walks.kinds {as : List (Act σ)} (h : Walks F as) :
    ∀ a ∈ as, Calm F a ∨ ∃ x r v ver, a = .declare x r v ver := by
  refine h.each (motive := fun as => ∀ a ∈ as, Calm F a ∨ ∃ x r v ver, a = .declare x r v ver)
    (fun _ mem => by cases mem) (fun a as c ih b mem => ?_) (fun b d as c p ih a mem => ?_)
    fun before x r v ver as ih0 ih a mem => ?_
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact .inl c
    · exact ih b mem
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact .inl c
    · rcases List.mem_cons.1 mem with rfl | mem
      · obtain ⟨x, r, v, ver, rfl, _⟩ := p
        exact .inr ⟨x, r, v, ver, rfl⟩
      · exact ih a mem
  · rcases List.mem_append.1 mem with mem | mem
    · exact ih0 a mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inr ⟨x, r, v, ver, rfl⟩
    · exact ih a mem

theorem Walks.take {as : List (Act σ)} (h : Walks F as) (n : Nat) : Walks F (as.take n) := by
  induction h generalizing n with
  | nil => rw [List.take_nil]; exact .nil
  | calm c _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .calm c (ih n)
  | pair c p _ ih =>
    cases n with
    | zero => exact .nil
    | succ n =>
      cases n with
      | zero => exact .calm c .nil
      | succ n => exact .pair c p (ih n)
  | @bound before d as b made _ ih0 ih =>
    by_cases short : n ≤ before.length
    · rw [List.take_append_of_le_length short]
      exact ih0 n
    · obtain ⟨k, rfl⟩ : ∃ k, n = before.length + (k + 1) := ⟨n - before.length - 1, by omega⟩
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact .bound b made (ih k)

theorem walks_all : ∀ {as : List (Act σ)}, (∀ a ∈ as, Calm F a) → Walks F as
  | [], _ => .nil
  | a :: _, h => .calm (h a List.mem_cons_self) (walks_all fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem Walks.forms {as : List (Act σ)} (h : Walks F as) : ∀ a ∈ as, FormsIn (fun r => ¬ F.Whole r) a := by
  intro a ha
  rcases h.kinds a ha with c | ⟨_, _, _, _, rfl⟩
  · exact calm_forms c
  · trivial

/-- Declarations, in any order, of what the acts before them give. -/
theorem Walks.binds : ∀ {ds before : List (Act σ)}, Walks F before → (∀ d ∈ ds, Calm F d ∨ Bound F before d) →
    Walks F (before ++ ds)
  | [], _, w, _ => by rwa [List.append_nil]
  | d :: ds, before, w, each => by
    have next : Walks F (before ++ [d]) := by
      rcases each d List.mem_cons_self with calm | made
      · exact w.append (.calm calm .nil)
      · exact .bound w made .nil
    rw [show before ++ d :: ds = before ++ [d] ++ ds by rw [List.append_assoc] <;> rfl]
    exact binds next fun e mem => (each e (List.mem_cons_of_mem _ mem)).imp_right (·.later [d])

theorem Walks.kept {as : List (Act σ)} (h : Walks F as) {keep : Act σ → Bool}
    (alike : ∀ a, Formed.lets a = false → keep a = true) : Walks F (as.filter keep) := by
  induction h with
  | nil => exact .nil
  | @calm a as c _ ih =>
    rw [List.filter_cons]
    split
    · exact .calm c ih
    · exact ih
  | @pair b d as c p _ ih =>
    have hb : keep b = true := by
      obtain ⟨_, _, _, _, _, _, _, ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩⟩ := p <;> exact alike _ rfl
    have hd : keep d = true := by
      obtain ⟨_, _, _, _, rfl, _⟩ := p
      exact alike _ rfl
    rw [List.filter_cons, List.filter_cons, hb, hd]
    exact .pair c p ih
  | bound _ d _ ih0 ih =>
    obtain ⟨x, r, v, ver, rfl, version, apart, spots, runs⟩ := d
    rw [List.filter_append, List.filter_cons, alike _ rfl]
    exact .bound ih0 ⟨x, r, v, ver, rfl, version, apart, fun R path spot => (spots R path spot).kept alike,
      fun run => (runs run).kept alike⟩ ih

/-- A choice of the acts that takes those that let no root leave alike leaves
such a list. -/
theorem Walks.filter {as : List (Act σ)} (h : Walks F as) {keep : Act σ → Bool} {yes : Bool}
    (alike : ∀ a, Formed.lets a = false → keep a = yes) : Walks F (as.filter keep) := by
  cases yes with
  | true => exact h.kept alike
  | false =>
    refine walks_all fun a mem => ?_
    obtain ⟨mem, kept⟩ := List.mem_filter.1 mem
    rcases h.kinds a mem with c | ⟨_, _, _, _, rfl⟩
    · exact c
    · rw [alike _ rfl] at kept
      cases kept

theorem Walks.parted {as : List (Act σ)} (h : Walks F as) {keep : Act σ → Bool}
    (alike : ∀ a, Formed.lets a = false → keep a = false) :
    Walks F (as.partition keep).1 ∧ Walks F (as.partition keep).2 := by
  rw [List.partition_eq_filter_filter]
  exact ⟨h.filter alike, h.filter (yes := true) fun a ha => by simp [alike a ha]⟩

/-- A list cut anywhere is cut before one of its elements or after it. -/
theorem cut_around {α : Type} {d : α} {as post : List α} : ∀ {before pre : List α}, before ++ d :: as = pre ++ post →
    (∃ rest, before = pre ++ rest) ∨ ∃ more, pre = before ++ d :: more ∧ as = more ++ post
  | _, [], _ => .inl ⟨_, rfl⟩
  | [], b :: pre, eq => by
    obtain ⟨rfl, rest⟩ := List.cons.inj (show d :: as = b :: (pre ++ post) from eq)
    exact .inr ⟨pre, rfl, rest⟩
  | a :: before, b :: pre, eq => by
    obtain ⟨rfl, rest⟩ := List.cons.inj (show a :: (before ++ d :: as) = b :: (pre ++ post) from eq)
    rcases cut_around (before := before) (pre := pre) rest with ⟨more, eq⟩ | ⟨more, eq, last⟩
    · exact .inl ⟨more, by rw [eq] <;> rfl⟩
    · exact .inr ⟨more, by rw [eq] <;> rfl, last⟩

/-- After each part of such a list the state says of the bindings what the source
does. -/
theorem Walks.good (hl : StateLaws σ) (S : F.Sound) {as : List (Act σ)} (h : Walks F as) :
    ∀ {st : State σ}, WF st → Good F st → st.actsFormed as = true →
      ∀ pre post, as = pre ++ post → WF (st.applyAll pre) ∧ Good F (st.applyAll pre) := by
  induction h with
  | nil =>
    intro st w g _ pre post e
    cases (List.append_eq_nil_iff.1 e.symm).1
    exact ⟨w, g⟩
  | @calm a as c _ ih =>
    intro st w g hf pre post e
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (a.formedIn st && (st.perform a).actsFormed as) = true from hf)
    cases pre with
    | nil => exact ⟨w, g⟩
    | cons b pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj e
      exact ih (RootTypes.perform_wf hl w h1) (calm_good hl S w g c h1) h2 pre post rest
  | @pair b d as c p _ ih =>
    intro st w g hf pre post e
    obtain ⟨h1, h2⟩ :=
      Bool.and_eq_true_iff.1 (show (b.formedIn st && (st.perform b).actsFormed (d :: as)) = true from hf)
    obtain ⟨h2, h3⟩ :=
      Bool.and_eq_true_iff.1
        (show (d.formedIn (st.perform b) && ((st.perform b).perform d).actsFormed as) = true from h2)
    have w1 := RootTypes.perform_wf hl w h1
    cases pre with
    | nil => exact ⟨w, g⟩
    | cons b' pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj e
      cases pre with
      | nil => exact ⟨w1, calm_good hl S w g c h1⟩
      | cons d' pre =>
        obtain ⟨rfl, last⟩ := List.cons.inj rest
        exact ih (RootTypes.perform_wf hl w1 h2) (pair_good hl S w g c p h1 h2) h3 pre post last
  | @bound before d as _ made _ ih0 ih =>
    obtain ⟨x, r, v, ver, rfl, version, apart, spots, _⟩ := made
    intro st w g hf pre post e
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at hf
    obtain ⟨h0, hf⟩ := hf
    rcases cut_around e with ⟨rest, eq⟩ | ⟨more, rfl, last⟩
    · exact ih0 w g h0 pre rest eq
    obtain ⟨w1, g1⟩ := ih0 w g h0 before [] (List.append_nil _).symm
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
      (show ((Act.declare x r v ver).formedIn (st.applyAll before) &&
        ((st.applyAll before).perform (.declare x r v ver)).actsFormed as) = true from hf)
    rw [RootTypes.applyAll_append]
    exact ih (RootTypes.perform_wf hl w1 h1)
      (bound_good hl w1 g1 version apart (fun R path spot => (spots R path spot).held hl S (ih0 w g h0) h0) h1)
      h2 more post last

theorem formed_at {a : Act σ} {post : List (Act σ)} : ∀ (pre : List (Act σ)) {st : State σ},
    st.actsFormed (pre ++ a :: post) = true → a.formedIn (st.applyAll pre) = true
  | [], st, h => (Bool.and_eq_true_iff.1 (show (a.formedIn st && (st.perform a).actsFormed post) = true from h)).1
  | b :: pre, st, h => formed_at pre (Bool.and_eq_true_iff.1
      (show (b.formedIn st && (st.perform b).actsFormed (pre ++ a :: post)) = true from h)).2

/-- What holds of a state after each act it is kept by holds after such a list. -/
theorem Walks.keeps (hl : StateLaws σ) (S : F.Sound) {P : State σ → Prop}
    (calm : ∀ (s : State σ) (a : Act σ), WF s → Good F s → P s → Calm F a → a.formedIn s = true → P (s.perform a))
    (declare : ∀ (s : State σ) (x r v ver : String), WF s → Good F s → P s →
      (Act.declare x r v ver : Act σ).formedIn s = true → P (s.perform (.declare x r v ver)))
    {as : List (Act σ)} (h : Walks F as) : ∀ {st : State σ}, WF st → Good F st → P st →
      st.actsFormed as = true → P (st.applyAll as) := by
  suffices all : ∀ (post pre : List (Act σ)) (st : State σ), as = pre ++ post → WF st → Good F st →
      st.actsFormed as = true → P (st.applyAll pre) → P (st.applyAll as) by
    intro st w g p hf
    exact all as [] _ rfl w g hf p
  intro post
  induction post with
  | nil =>
    intro pre st e _ _ _ p
    rw [List.append_nil] at e
    rwa [e]
  | cons a post ih =>
    intro pre st e w g hf p
    obtain ⟨w', g'⟩ := h.good hl S w g hf pre (a :: post) e
    have formed : a.formedIn (st.applyAll pre) = true := by
      rw [e] at hf
      exact formed_at pre hf
    refine ih (pre ++ [a]) st (by simp [e]) w g hf ?_
    rw [RootTypes.applyAll_append]
    show P ((st.applyAll pre).perform a)
    rcases h.kinds a (by rw [e]; simp) with c | ⟨x, r, v, ver, rfl⟩
    · exact calm _ _ w' g' p c formed
    · exact declare _ _ _ _ _ w' g' p formed

theorem Walks.done (hl : StateLaws σ) (S : F.Sound) {as : List (Act σ)} (h : Walks F as) {st : State σ} (w : WF st)
    (g : Good F st) (hf : st.actsFormed as = true) : WF (st.applyAll as) ∧ Good F (st.applyAll as) :=
  h.good hl S w g hf as [] (List.append_nil as).symm

end Kernel.DescribeProof.KnownReferents
