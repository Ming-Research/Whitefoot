module

public import Whitefoot.DescribeProof.KnownReferents.Targets
public import Whitefoot.DescribeProof.RootTypes.Code
public import Whitefoot.DescribeProof.RootsFrom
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
(`Pair`). So it holds after each part of a list of such acts (`Walks.good`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain

variable {σ : StateSetting}

/-- What the source fixes of a function's bindings: the root a binding refers to
the whole of, the version it is bound with, the reference parameters that keep
what they are passed, the bindings that no act lets leave scope, and what the
entry state knows of the parameters' referents. -/
structure Fixes where
  refers : String → String → Prop
  version : String → String → Prop
  passed : String → Prop
  stays : String → Prop
  known : List (String × FormalReads)

namespace Fixes

/-- A binding whose referent the source fixes. -/
def Whole (F : Fixes) (r : String) : Prop := ∃ R, F.refers r R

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

/-- The state says of the bindings what the source does, and no reference is to
one of them. -/
structure Good (F : Fixes) (st : State σ) : Prop where
  known : st.known = F.known
  clear : Clear (fun r => ¬ F.Whole r) st
  held : ∀ r R ver, F.refers r R → st.rootVer r = some ver → F.version r ver ∧ Holds F st ver R
  passed : ∀ y, F.passed y → st.rootVer y = some (entryVerName y)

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
    (c : Clear (fun r => ¬ F.Whole r) T) : Good F T := by
  refine ⟨h.known.trans g.known, c, fun r R ver hr hv => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := g.held r R ver hr ((h.roots r ⟨R, hr⟩).symm.trans hv)
    exact ⟨h1, h2.kept h.nodes⟩
  · exact (h.roots y (S.whole y hy)).trans (g.passed y hy)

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
A write that names a root writes no parameter's referent, which
the source reaches through a reference alone; a write through a reference puts a
value there. -/
def Calm (F : Fixes) : Act σ → Prop
  | .constant _ k => ¬ F.Whole (State.constRootName k)
  | .formRange _ _ root _ _ sel _ => ¬ F.Whole root ∧ CaptureClear (fun r => ¬ F.Whole r) sel
  | .form _ root .. | .declare _ root .. => ¬ F.Whole root
  | .write root _ wk _ => ¬ F.Whole root ∧ RootsMade.PlainRoot root ∧ wk ≠ .effect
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
    | constant name k =>
      have off : ¬ F.Whole (State.constRootName k) := calm
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      exact ⟨nodes, (RootsMade.constRead_from w.wellFormed (name := name) hf.2).known,
        fun r hr => RootTypes.constant_other st name k fun e => off (e ▸ hr)⟩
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
      obtain ⟨off, _⟩ : ¬ F.Whole root ∧ RootsMade.PlainRoot root ∧ wk ≠ .effect := calm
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
  | false => exact g.same S (calm_same hl w g calm hf plain) clear
  | true =>
    obtain ⟨root, rfl⟩ : ∃ root, a = .leave root := by
      cases a <;> simp [Formed.lets] at plain ⊢
    obtain ⟨off, away, _⟩ : ¬ F.passed root ∧ (∀ e ∈ F.known, e.1 ≠ root) ∧
      (∀ e ∈ F.known, e.2.parameter ≠ root) ∧ ¬ F.stays root := calm
    refine ⟨(known_stays g away).trans g.known, clear, fun r R ver hr hv => ?_, fun y hy => ?_⟩
    · have mem : (r, ver) ∈ st.roots.filter (·.1 != root) := mem_of_lookup _ hv
      have ne : r ≠ root := bne_iff_ne.1 (List.mem_filter.1 mem).2
      have same : (st.leave root).rootVer r = st.rootVer r := lookup_filter_ne root r ne st.roots
      exact g.held r R ver hr (same.symm.trans hv)
    · have ne : y ≠ root := fun e => off (e ▸ hy)
      exact (lookup_filter_ne root y ne st.roots).trans (g.passed y hy)

/-! ## A binding takes its reference -/

/-- The act `b` forms the reference, or reads the binding, that `d` binds a name
to whose referent the source fixes. -/
def Pair (F : Fixes) (b d : Act σ) : Prop :=
  ∃ x r v ver, d = .declare x r v ver ∧ (∀ R, F.refers r R → F.version r ver) ∧
    ((∃ R ty, b = .form v R [] ty none ∧ F.capture R = .plain ∧ ∀ R', F.refers r R' → R' = R) ∨
      ∃ y, b = .read v y [] ∧ F.Whole y ∧ ∀ R', F.refers r R' → F.refers y R')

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

/-- The version and the reference it aliases, with every alternative retained.
A selected target alone would not tell us whether the place is known. -/
structure FixedValue (st : State σ) (ver x : String) (ty : σ.Ty) (ts : List RefTarget) : Prop where
  version : st.node? ver = some ⟨ver, .ver (.value x), ty⟩
  value : st.node? x = some ⟨x, .val (.ref ts), ty⟩
  nonempty : ts ≠ []

namespace FixedValue

variable {st T : State σ} {ver x : String} {ty : σ.Ty} {ts : List RefTarget}

theorem kept (h : FixedValue st ver x ty ts) (k : NodesKept st T) : FixedValue T ver x ty ts :=
  ⟨k _ _ h.version, k _ _ h.value, h.nonempty⟩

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

/-- After both acts the state says of the bindings what the source does. -/
theorem pair_good (hl : StateLaws σ) (S : F.Sound) {st : State σ} (w : WF st) (g : Good F st) {b d : Act σ}
    (calm : Calm F b) (pair : Pair F b d) (hb : b.formedIn st = true) (hd : d.formedIn (st.perform b) = true) :
    Good F ((st.perform b).perform d) := by
  obtain ⟨x, r, v, ver, rfl, version, kind⟩ := pair
  have w1 := RootTypes.perform_wf hl w hb
  have g1 := calm_good hl S w g calm hb
  have kept := (RootTypes.keeps_act hl w1 hd).nodes
  have fresh : (st.perform b).has ver = false := by
    simp only [Act.formedIn, Bool.and_eq_true] at hd
    exact (fresh_name hd.1.1).new
  have shape : ∀ R', F.refers r R' → ((st.perform b).perform (.declare x r v ver)).rootVer r = some ver ∧
      Holds F ((st.perform b).perform (.declare x r v ver)) ver R' := by
    intro R' hR'
    rcases kind with ⟨R, ty, rfl, plain, only⟩ | ⟨y, rfl, whole, only⟩
    · cases only R' hR'
      obtain ⟨t, c, node, h1, h2, h3, h4, h5⟩ := formed_ref hb
      obtain ⟨a1, a2, a3⟩ := declare_holds (x := x) (r := r) c node fresh
      refine ⟨a1, v, t, ty, a2, a3, h1, h2, h3, h4, h5.trans plain.symm, ?_⟩
      intro run
      rw [h5] at run
      cases run
    · have hy := only R' hR'
      have captured := hb
      simp only [Act.formedIn, Bool.and_eq_true] at captured
      obtain ⟨vy, hv⟩ : ∃ vy, st.rootVer y = some vy := by
        have path := captured.1.2
        unfold State.capturePath State.versionType at path
        cases at_ : st.rootVer y with
        | none => simp [at_] at path
        | some vy => exact ⟨vy, rfl⟩
      obtain ⟨_, z, t, ty, h1, h2, h3⟩ := g.held y R' vy hy hv
      have plain : st.formal? y = none := by
        rw [formal_known w, g.known]
        cases found : F.known.lookup y with
        | none => rfl
        | some d => exact absurd ⟨R', hy⟩ (S.apart _ (lookup_some_mem found))
      obtain ⟨c, node⟩ := read_ref hl w hb plain hv h1 h2
      obtain ⟨a1, a2, a3⟩ := declare_holds (x := x) (r := r) c node fresh
      exact ⟨a1, z, t, ty, a2, a3, h3⟩
  have other : ∀ r', r' ≠ r →
      ((st.perform b).perform (.declare x r v ver)).rootVer r' = (st.perform b).rootVer r' := by
    intro r' ne
    show ((st.perform b).declare x r v ver).rootVer r' = _
    unfold State.declare
    dsimp only
    split
    · exact (setRoot_rootVer_ne _ _ ne).trans (addNode_rootVer _ _ _ _ _)
    · rfl
  refine ⟨?_, (stores_declare _ _ _ _ _).clear g1.clear, fun r' R' ver' hr hv => ?_, fun y hy => ?_⟩
  · refine Eq.trans ?_ g1.known
    show ((st.perform b).declare x r v ver).known = _
    unfold State.declare
    dsimp only
    split
    · exact addNode_known _ _ _ _
    · rfl
  · by_cases e : r' = r
    · subst e
      obtain ⟨a1, a2⟩ := shape R' hr
      cases a1.symm.trans hv
      exact ⟨version R' hr, a2⟩
    · rw [other r' e] at hv
      obtain ⟨a1, a2⟩ := g1.held r' R' ver' hr hv
      exact ⟨a1, a2.kept kept⟩
  · by_cases e : y = r
    · -- A name comes to exist where it has no version, and the parameter has one.
      subst e
      have new := hd
      simp only [Act.formedIn, State.placementFresh, Bool.and_eq_true] at new
      have none_ := new.1.2.1.1
      rw [g1.passed _ hy] at none_
      cases none_
    · exact (other y e).trans (g1.passed y hy)

/-! ## Lists of acts -/

/-- A list of acts that are calm, but for the binding of a reference. -/
inductive Walks (F : Fixes) : List (Act σ) → Prop
  | nil : Walks F []
  | calm {a : Act σ} {as : List (Act σ)} : Calm F a → Walks F as → Walks F (a :: as)
  | pair {b d : Act σ} {as : List (Act σ)} : Calm F b → Pair F b d → Walks F as → Walks F (b :: d :: as)

theorem walks_all : ∀ {as : List (Act σ)}, (∀ a ∈ as, Calm F a) → Walks F as
  | [], _ => .nil
  | a :: _, h => .calm (h a List.mem_cons_self) (walks_all fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem Walks.append {xs ys : List (Act σ)} (h : Walks F xs) (h' : Walks F ys) : Walks F (xs ++ ys) := by
  induction h with
  | nil => exact h'
  | calm c _ ih => exact .calm c ih
  | pair c p _ ih => exact .pair c p ih

theorem Walks.forms {as : List (Act σ)} (h : Walks F as) : ∀ a ∈ as, FormsIn (fun r => ¬ F.Whole r) a := by
  induction h with
  | nil => exact fun _ h => by cases h
  | calm c _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact calm_forms c
    · exact ih a ha
  | pair c p _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact calm_forms c
    · rcases List.mem_cons.1 ha with rfl | ha
      · obtain ⟨_, _, _, _, rfl, _⟩ := p
        trivial
      · exact ih a ha

/-- A choice of the acts that takes those that let no root leave alike leaves
such a list. -/
theorem Walks.filter {as : List (Act σ)} (h : Walks F as) {keep : Act σ → Bool} {yes : Bool}
    (alike : ∀ a, Formed.lets a = false → keep a = yes) : Walks F (as.filter keep) := by
  induction h with
  | nil => exact .nil
  | @calm a as c _ ih =>
    rw [List.filter_cons]
    split
    · exact .calm c ih
    · exact ih
  | @pair b d as c p _ ih =>
    have hb : keep b = yes := by
      obtain ⟨_, _, _, _, _, _, ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩⟩ := p <;> exact alike _ rfl
    have hd : keep d = yes := by
      obtain ⟨_, _, _, _, rfl, _⟩ := p
      exact alike _ rfl
    rw [List.filter_cons, List.filter_cons, hb, hd]
    cases yes
    · exact ih
    · exact .pair c p ih

theorem Walks.parted {as : List (Act σ)} (h : Walks F as) {keep : Act σ → Bool}
    (alike : ∀ a, Formed.lets a = false → keep a = false) :
    Walks F (as.partition keep).1 ∧ Walks F (as.partition keep).2 := by
  rw [List.partition_eq_filter_filter]
  exact ⟨h.filter alike, h.filter (yes := true) fun a ha => by simp [alike a ha]⟩

/-- After each part of such a list the state says of the bindings what the source
does. -/
theorem Walks.good (hl : StateLaws σ) (S : F.Sound) {as : List (Act σ)} (h : Walks F as) :
    ∀ {st : State σ}, WF st → Good F st → st.actsFormed as = true → ∀ pre post, as = pre ++ post →
      WF (st.applyAll pre) ∧ Good F (st.applyAll pre) := by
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

theorem Walks.done (hl : StateLaws σ) (S : F.Sound) {as : List (Act σ)} (h : Walks F as) {st : State σ} (w : WF st)
    (g : Good F st) (hf : st.actsFormed as = true) : WF (st.applyAll as) ∧ Good F (st.applyAll as) :=
  h.good hl S w g hf as [] (List.append_nil as).symm

end Kernel.DescribeProof.KnownReferents
