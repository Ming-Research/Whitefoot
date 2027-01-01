module

public import Whitefoot.DescribeProof.ClauseReads.RootsToward
public import Whitefoot.DescribeProof.TakenFrom
public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.DescribeProof.Forms.Returning.Roots

/-!
# A root that stays along a function's points (part L8, #2124)

`due_rooted`: where each edge that arrives at a point where a root is due comes
from a point where it is due, or declares it, and lets it leave nowhere, the
state of every point where it is due has it. A walk passes invariant statements
and a loop's header, so an edge's acts are parted over points of their own:
`edge_parts` says which of them each point takes. A join has the roots all its
inputs have (`join_root`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open StateProof StateProof.Extend StateProof.Growing
open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.FormsProof (HasRoot setRoot_root same_root addNode_root foldl_root act_root staying)
open RootTypes (From Measured rootTyOf_ver rootTyOf_some applyAll_wf perform_wf chainOf_none chainOf_some)

variable {σ : StateSetting} {z : String}

/-! ## The acts that make and keep a root -/

/-- One of the acts declares the root. -/
def Binds (z : String) (acts : List (Act σ)) : Prop := ∃ x v ver, Act.declare x z v ver ∈ acts

theorem Binds.more {xs ys : List (Act σ)} (h : Binds z xs) (all : ∀ a ∈ xs, lets a = false → a ∈ ys) :
    Binds z ys := by
  obtain ⟨x, v, ver, mem⟩ := h
  exact ⟨x, v, ver, all _ mem rfl⟩

theorem declare_makes {st : State σ} {x v ver : String} (formed : (Act.declare x z v ver).formedIn st = true) :
    HasRoot (st.perform (.declare x z v ver)) z := by
  have formed : (st.fresh ver && st.placementFresh z && st.isVal (st.canon v)) = true := formed
  obtain ⟨n, _, node, _⟩ := isVal_iff.1 (Bool.and_eq_true_iff.1 formed).2
  have typed : st.tyOf (st.canon v) = some n.ty := StateProof.Extend.tyOf_of_node? node
  show HasRoot (st.declare x z v ver) z
  unfold State.declare
  dsimp only
  rw [typed]
  exact ⟨(z, ver), List.mem_cons_self, rfl⟩

theorem atomic_root {st : State σ} (root ver : String) (ty : σ.Ty) (site : String) (has : HasRoot st z) :
    HasRoot (st.atomicEntry root ver ty site) z := by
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
  refine same_root grown.roots ?_
  exact same_root (st := (st.addNode ver (.ver .base) ty).setRoot root ver) rfl
    (setRoot_root (st := st.addNode ver (.ver .base) ty) root ver (addNode_root _ _ _ has))

/-- Every act but the root's own leaving keeps it. -/
theorem kept_by (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (formed : act.formedIn st = true)
    (off : act ≠ .leave z) (has : HasRoot st z) : HasRoot (st.perform act) z := by
  cases act with
  | atomic root ver ty site => exact atomic_root root ver ty site has
  | binder x upper inside site =>
    exact same_root (perform_quiet laws w (.binder x upper inside site) formed rfl).1.roots has
  | leave root =>
    obtain ⟨y, mem, eq⟩ := has
    refine ⟨y, List.mem_filter.2 ⟨mem, bne_iff_ne.2 fun same => off ?_⟩, eq⟩
    rw [← same, eq]
  | _ => exact act_root laws w formed rfl has

theorem runs_root (laws : StateLaws σ) : ∀ (acts : List (Act σ)) {st : State σ}, WF st → st.actsFormed acts = true →
    Act.leave z ∉ acts → (HasRoot st z ∨ Binds z acts) → HasRoot (st.applyAll acts) z
  | [], _, _, _, _, has => has.elim id fun ⟨_, _, _, mem⟩ => by cases mem
  | act :: acts, st, w, formed, off, has => by
    have formed : (act.formedIn st && (st.perform act).actsFormed acts) = true := formed
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 formed
    rw [List.mem_cons, not_or] at off
    refine runs_root laws acts (perform_wf laws w one) rest off.2 ?_
    rcases has with has | ⟨x, v, ver, mem⟩
    · exact .inl (kept_by laws w one (fun same => off.1 same.symm) has)
    · rcases List.mem_cons.1 mem with same | mem
      · subst same
        exact .inl (declare_makes one)
      · exact .inr ⟨x, v, ver, mem⟩

/-! ## The other transfers -/

theorem root_typed {st : State σ} (w : WF st) (has : HasRoot st z) : ∃ ty, st.rootTyOf z = some ty := by
  obtain ⟨y, mem, eq⟩ := has
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := y.2) mem)
  rw [eq] at found
  obtain ⟨ty, typed⟩ := Writes.version_typed w found
  exact ⟨ty, rootTyOf_some found typed⟩

theorem typed_root {st : State σ} {ty : σ.Ty} (h : st.rootTyOf z = some ty) : HasRoot st z := by
  obtain ⟨ver, found, _⟩ := rootTyOf_ver h
  exact ⟨(z, ver), StateProof.mem_of_lookup _ found, rfl⟩

theorem version_root {st : State σ} (h : (st.rootVer z).isSome = true) : HasRoot st z := by
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 h
  exact ⟨(z, ver), StateProof.mem_of_lookup _ found, rfl⟩

theorem root_version {st : State σ} (has : HasRoot st z) : (st.rootVer z).isSome = true := by
  obtain ⟨y, mem, eq⟩ := has
  have found := ExitProof.lookup_isSome_of_mem (k := y.1) (b := y.2) mem
  rw [eq] at found
  exact found

theorem root_measured (laws : StateLaws σ) {a b : State σ} (m : Measured a b) (w : WF a) (has : HasRoot a z) :
    HasRoot b z :=
  (m (fun t => WF t ∧ HasRoot t z) (fun _ ⟨h, has⟩ =>
    ⟨(readMeasures_more laws h).wf, same_root (readMeasures_more laws h).quiet.roots has⟩) ⟨w, has⟩).2

theorem call_root (laws : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ} (formed : info.formedIn st = true)
    (has : HasRoot st z) : HasRoot (callContinuation σ st info) z := by
  obtain ⟨ty, typed⟩ := root_typed w has
  exact typed_root ((RootTypes.rootTyOf_call laws w formed z).trans typed)

theorem header_root (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ} (w : WF st)
    {h : HeaderInfo} {nexts : List (State σ)} (formed : h.formedIn st nexts = true) (has : HasRoot st z) :
    WF (header σ derives st h) ∧ HasRoot (header σ derives st h) z := by
  have made : WF (header σ derives st h) := wellFormed_iff.1
    ((transfersExtend σ derives laws).2.2.2.1 _ _ nexts w.wellFormed formed).2.2.2.2.2
  have kept := (RootsLive.header_keeps laws derives w.wellFormed formed).1.roots z (root_version has)
  rw [(readMeasures_more laws made).quiet.rootVer] at kept
  exact ⟨made, version_root kept⟩

/-- A join has each root all its inputs have. -/
theorem join_root (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (all : ∀ s ∈ inputs, HasRoot s z) :
    HasRoot (join σ j fork inputs) z := by
  have F := Bounds.formed_of laws formed
  obtain ⟨k, first, live, _, G, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) F.nonempty
  have G := G.trans (JoinStages.join_whole_grows j fork inputs)
  refine same_root G.roots ?_
  obtain ⟨y, mem, eq⟩ := all first (List.mem_of_getElem? (JoinStages.mem_liveInputs live))
  have base : HasRoot (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first) z := by
    refine ⟨y, ?_, eq⟩
    show y ∈ commonRoots (liveInputs σ inputs) first
    unfold commonRoots
    refine List.mem_filter.2 ⟨mem, List.all_eq_true.2 ?_⟩
    rintro ⟨i, s⟩ hs
    show (s.roots.lookup y.1).isSome = true
    rw [eq]
    exact root_version (all s (List.mem_of_getElem? (JoinStages.mem_liveInputs hs)))
  unfold JoinStages.versionsOf joinVersions
  refine foldl_root (fun s rv has => ?_) _ _ base
  unfold joinVersion
  split
  · exact setRoot_root _ _ (addNode_root _ _ _ has)
  · exact has

/-! ## What each point of a walk takes of an edge's acts -/

/-- A list of acts a walk takes from its first point, which has all of the
walk's acts but some that let a root leave, or from a later point of it. -/
def Parted (base : SPt) (label : String) (start x : SPt × List (Act σ)) : Prop :=
  (x.1 = start.1 ∧ (∀ a ∈ x.2, a ∈ start.2) ∧ ∀ a ∈ start.2, lets a = false → a ∈ x.2) ∨
    (∃ n : Nat, x.1 = { base with tag := s!"{label} invariant {n}" }) ∧ ∀ a ∈ x.2, a ∈ start.2

theorem passChain_parts (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ (passChain f inv base label start passed j pts).1, x ∈ pts ∨
        ∃ q now i site, x.2 = .invariant q now i site ∧ Parted base label start (q, now)) ∧
      Parted base label start (passChain f inv base label start passed j pts).2.1 := by
  intro passed
  induction passed with
  | nil =>
    intro start j pts
    simp only [passChain]
    exact ⟨fun _ hx => .inl hx, .inl ⟨rfl, fun _ h => h, fun _ h _ => h⟩⟩
  | cons p rest ih =>
    intro start j pts
    cases p with
    | header q =>
      simp only [passChain]
      exact ⟨fun _ hx => .inl hx, .inl ⟨rfl, fun _ h => h, fun _ h _ => h⟩⟩
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step]
        exact ih start (j + 1) pts
      | some i =>
        obtain ⟨keep, stays, step⟩ : ∃ keep : Act σ → Bool, (∀ a, lets a = false → keep a = false) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | rfl | exact absurd h (by simp [lets])
          · rw [passChain]
            simp only [found]
            rfl
        have later : ∀ a ∈ (start.2.partition keep).1, a ∈ start.2 := by
          intro a mem
          rw [List.partition_eq_filter_filter] at mem
          exact (List.mem_filter.1 mem).1
        have now : Parted base label start (start.1, (start.2.partition keep).2) := by
          refine .inl ⟨rfl, fun a mem => ?_, fun a mem plain => ?_⟩
          · rw [List.partition_eq_filter_filter] at mem
            exact (List.mem_filter.1 mem).1
          · rw [List.partition_eq_filter_filter]
            exact List.mem_filter.2 ⟨mem, by simp [stays a plain]⟩
        have lift : ∀ {x : SPt × List (Act σ)}, Parted base label
            ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) x →
              Parted base label start x := by
          rintro x (⟨at', all, _⟩ | ⟨at', all⟩)
          · exact .inr ⟨⟨j, at'⟩, fun a mem => later a (all a mem)⟩
          · exact .inr ⟨at', fun a mem => later a (all a mem)⟩
        rw [step]
        obtain ⟨each, last⟩ := ih ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" },
            .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")])
        refine ⟨fun x hx => ?_, lift last⟩
        rcases each x hx with old | ⟨q, acts, inv', site, eq, parted⟩
        · rcases List.mem_append.1 old with old | new
          · exact .inl old
          · rw [List.mem_singleton.1 new]
            exact .inr ⟨_, _, _, _, rfl, now⟩
        · exact .inr ⟨q, acts, inv', site, eq, lift parted⟩

/-- A list of acts the walk of an edge takes: from the edge's source, where it
makes no call, all of its acts but some that let a root leave; or from a point
of the walk, some of its acts or of those that take its call's result. -/
def PartOf (e : SymEdge σ) (x : SPt × List (Act σ)) : Prop :=
  (x.1 = SPt.of e.src ∧ e.call = none ∧ (∀ a ∈ x.2, a ∈ e.acts) ∧ ∀ a ∈ e.acts, lets a = false → a ∈ x.2) ∨
    OnWalk e x.1 ∧ ∀ a ∈ x.2, a ∈ e.acts ∨ ∃ c, e.call = some c ∧ a ∈ c.after

theorem edge_parts (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    (∀ x ∈ (chainOf f inv e).2.1,
      (∃ c after, e.call = some c ∧ x.2 = .continuation (SPt.of e.src) e.acts c.info after ∧
        (∀ a ∈ after, a ∈ c.after) ∧ ∀ a ∈ c.after, lets a = false → a ∈ after) ∨
      ∃ q now i site, x.2 = .invariant q now i site ∧ PartOf e (q, now)) ∧
    PartOf e (chainOf f inv e).2.2.1 := by
  cases called : e.call with
  | none =>
    have lift : ∀ {x : SPt × List (Act σ)}, Parted (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts) x →
        PartOf e x := by
      rintro x (⟨at', all, plain⟩ | ⟨⟨n, at'⟩, all⟩)
      · exact .inl ⟨at', called, all, plain⟩
      · exact .inr ⟨⟨_, at', .inr ⟨n, rfl⟩⟩, fun a mem => .inl (all a mem)⟩
    rw [chainOf_none f inv e called]
    obtain ⟨each, last⟩ := passChain_parts f inv (SPt.of e.src) s!"edge {e.k}" e.passed (SPt.of e.src, e.acts) 0 []
    refine ⟨fun x hx => ?_, lift last⟩
    rcases each x hx with none' | ⟨q, now, i, site, eq, parted⟩
    · cases none'
    · exact .inr ⟨q, now, i, site, eq, lift parted⟩
  | some c =>
    obtain ⟨keep, stays, shape⟩ := chainOf_some f inv e called
    have later : ∀ a ∈ (c.after.partition keep).1, a ∈ c.after := by
      intro a mem
      rw [List.partition_eq_filter_filter] at mem
      exact (List.mem_filter.1 mem).1
    have lift : ∀ {x : SPt × List (Act σ)}, Parted (SPt.of e.src) s!"edge {e.k}"
        (e.callPoint, (c.after.partition keep).1) x → PartOf e x := by
      rintro x (⟨at', all, _⟩ | ⟨⟨n, at'⟩, all⟩)
      · exact .inr ⟨⟨_, at', .inl rfl⟩, fun a mem => .inr ⟨c, called, later a (all a mem)⟩⟩
      · exact .inr ⟨⟨_, at', .inr ⟨n, rfl⟩⟩, fun a mem => .inr ⟨c, called, later a (all a mem)⟩⟩
    rw [shape]
    obtain ⟨each, last⟩ := passChain_parts f inv (SPt.of e.src) s!"edge {e.k}" e.passed
      (e.callPoint, (c.after.partition keep).1) 0
      [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info (c.after.partition keep).2)]
    refine ⟨fun x hx => ?_, lift last⟩
    rcases each x hx with old | ⟨q, now, i, site, eq, parted⟩
    · rw [List.mem_singleton.1 old]
      refine .inl ⟨c, _, rfl, rfl, fun a mem => ?_, fun a mem plain => ?_⟩
      · rw [List.partition_eq_filter_filter] at mem
        exact (List.mem_filter.1 mem).1
      · rw [List.partition_eq_filter_filter]
        exact List.mem_filter.2 ⟨mem, by simp [stays a (.inl plain)]⟩
    · exact .inr ⟨q, now, i, site, eq, lift parted⟩

/-! ## The states of the points -/

section Function

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-- What an edge does of a root where it is due at the point it goes to: the
root does not leave on it, and is due at its source or declared on it. -/
def Carries (due : SPos → Nat → Prop) (z : String) (e : SymEdge σ) : Prop :=
  due e.dst.pos e.dst.phase → Act.leave z ∉ e.acts ∧ (∀ c, e.call = some c → Act.leave z ∉ c.after) ∧
    (due e.src.pos e.src.phase ∨ Binds z e.acts ∨ ∃ c, e.call = some c ∧ Binds z c.after)

/-- The state of each point from which the code goes on to one where the root is
due has the root. -/
theorem due_rooted (laws : StateLaws σ) (P : RootTypes.Placed prm sp src f settled c derives)
    (entry : sp.entry f = some sig) {due : SPos → Nat → Prop}
    (first : due (entryOf f).pos (entryOf f).phase → sig.formed = true → HasRoot (stateAtEntry σ sig) z)
    (edges : ∀ e ∈ liveEdges prm sp src f, Carries due z e) :
    ∀ p st, stateAt c derives p = some st → p.fn = f.name → ∀ d, HeadsFor prm sp src f p d → due d.pos d.phase →
      HasRoot st z := by
  refine fun p st h => (RootTypes.code_induction P.formed
    (fun p st => p.fn = f.name → ∀ d, HeadsFor prm sp src f p d → due d.pos d.phase → HasRoot st z) ?_ p st h).2.2
  intro p mem st hst from_ fn d heads need
  obtain ⟨i, hi⟩ := P.only p mem fn
  have into : SymCode.into c p = i := P.into _ hi
  rw [into] at from_
  -- What the acts a walk of an edge takes leave.
  have walk : ∀ {e : SymEdge σ}, e ∈ liveEdges prm sp src f → due e.dst.pos e.dst.phase →
      ∀ {x : SPt × List (Act σ)}, PartOf e x → ∀ s, stateAt c derives x.1 = some s →
      (x.1.fn = f.name → ∀ d, HeadsFor prm sp src f x.1 d → due d.pos d.phase → HasRoot s z) →
      s.actsFormed x.2 = true → HasRoot (s.applyAll x.2) z := by
    intro e he need x part s hs good formed
    obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
    obtain ⟨off, offCall, from'⟩ := edges e he need
    rcases part with ⟨at', none_, all, plain⟩ | ⟨on, all⟩
    · refine runs_root laws x.2 (P.wf _ _ hs) formed (fun mem => off (all _ mem)) ?_
      rcases from' with here | binds | ⟨c', called, _⟩
      · exact .inl (good (by rw [at']; exact efn) e.src (.inl ⟨caller, at'⟩) here)
      · exact .inr (binds.more plain)
      · rw [none_] at called
        cases called
    · refine runs_root laws x.2 (P.wf _ _ hs) formed (fun mem => ?_)
        (.inl (good ?_ e.dst (.inr (.edge x.1 e he on)) need))
      · rcases all _ mem with mem | ⟨c', called, mem⟩
        · exact off mem
        · exact offCall c' called mem
      · obtain ⟨t, eq, _⟩ := on
        rw [eq]
        exact efn
  have still : ∀ {acts : List (Act σ)}, (∀ a ∈ acts, a ∈ ([] : List (Act σ))) → acts = [] := fun all =>
    List.eq_nil_iff_forall_not_mem.2 fun a mem => by cases all a mem
  -- What an invariant statement leaves.
  have stated : ∀ {q : SPt} {now : List (Act σ)} {inv : LocalInvariant} {site : String} {s : State σ},
      stateAt c derives q = some s → s.actsFormed now = true → HasRoot (s.applyAll now) z →
      Measured ((s.applyAll now).localInvariant derives inv site) st → HasRoot st z := by
    intro q now inv site s hs formed has m
    have quiet := RootTypes.invariant_quiet laws derives (applyAll_wf laws (P.wf _ _ hs) formed) inv site
    exact root_measured laws m quiet.2 (same_root quiet.1.roots has)
  have entryPoint : ∀ {x : SPt × List (Act σ)},
      Parted ({ fn := f.name, pos := [], tag := "entry" } : SPt) "entry"
        (({ fn := f.name, pos := [], tag := "entry" } : SPt), ([] : List (Act σ))) x →
      x.2 = [] ∧ x.1.fn = f.name ∧ tagClass x.1.tag = 1 := by
    rintro x (⟨at', all, _⟩ | ⟨⟨n, at'⟩, all⟩)
    · exact ⟨still all, by rw [at'], by rw [at']; exact tagClass_entry⟩
    · exact ⟨still all, by rw [at'], by rw [at']; exact tagClass_entryInvariant n⟩
  rcases table_cases entry hi with ⟨at', eq⟩ | mem' | ⟨at', _⟩ | edgeMem | ⟨q, part, _, found, mem'⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, he, at'⟩
  · -- The entry.
    subst eq
    have same : d = entryOf f := headsFor_same heads (.inr (.entry p (by rw [at']; exact tagClass_entry)))
    subst same
    exact root_measured laws from_.2 (wellFormed_iff.1 ((transfersExtend σ derives laws).1 sig from_.1))
      (first need from_.1)
  · -- The invariant statements before the first point.
    have same : d = entryOf f := headsFor_same heads (.inr (.entry p (entryChain_class (sp := sp) (f := f) mem')))
    subst same
    unfold entryChain at mem'
    rcases (passChain_parts (σ := σ) f (sp.localInvariant f) _ _ _ _ _ _).1 _ mem' with
      none' | ⟨q, now, inv, site, eq, parted⟩
    · cases none'
    · dsimp only at eq
      subst eq
      obtain ⟨s, hs, good, formed, m⟩ := from_
      obtain ⟨none', named, one⟩ := entryPoint parted
      dsimp only at none' named one
      subst none'
      exact stated hs formed (good named _ (.inr (.entry q one)) need) m
  · -- The first point.
    have here : ((SPt.of (entryOf f), .step (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1
        ((entryChain (σ := σ) (sp.localInvariant f) f).2.1.2 ++ bodyConstants σ prm src f)) : SPt × Kernel.Into σ SPt) ∈
          (buildFn prm sp src f settled).table := by
      rw [buildFn_table prm sp src f settled entry]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton.2 rfl)))))
    have same : i = .step (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1
      ((entryChain (σ := σ) (sp.localInvariant f) f).2.1.2 ++ bodyConstants σ prm src f) :=
      congrArg Prod.snd (same_of_nodup_map (fn_nodup prm sp src f settled entry).1 _ hi _ here at')
    subst same
    have same : d = entryOf f := headsFor_same heads (.inl ⟨(entry_point f).2.1, at'⟩)
    subst same
    obtain ⟨s, hs, good, formed, m⟩ := from_
    obtain ⟨none', named, one⟩ := entryPoint
      (passChain_parts (σ := σ) f (sp.localInvariant f) _ _ (entryWith f).2 _ 0 []).2
    have none' : (entryChain (σ := σ) (sp.localInvariant f) f).2.1.2 = [] := none'
    rw [none', List.nil_append] at m formed
    refine root_measured laws m (applyAll_wf laws (P.wf _ _ hs) formed)
      (runs_root laws _ (P.wf _ _ hs) formed ?_ (.inl (good named _ (.inr (.entry _ one)) need)))
    exact bodyConstants_no_leave _ _ _ _ _
  · -- The points of the edges' walks.
    rcases assigned_stage entry edgeMem with ⟨e, he, mem', _⟩ | ⟨a, ha, point, _, _, made, row⟩
    rotate_left
    · -- A read that walks share, or the join before it.
      obtain ⟨g, hg, _, dest, _, slot⟩ := read_origin prm sp src f ha
      have same : d = g.dst := headsFor_same heads
        (.inr (.edge p g hg (onWalk_of_key (List.mem_map.2 ⟨_, slot, point⟩))))
      subst same
      have arrives : ∀ x ∈ takes i, ∀ s, stateAt c derives x.1 = some s →
          (x.1.fn = f.name → ∀ d, HeadsFor prm sp src f x.1 d → due d.pos d.phase → HasRoot s z) →
          s.actsFormed x.2 = true → HasRoot (s.applyAll x.2) z := by
        intro x hx s hs good formed
        obtain ⟨_, _, _, _, b, hb, key, input⟩ := stage_input prm src f (fnReads prm sp src f) made row hx
        have to_ : b.key.2 = g.dst := (congrArg Prod.snd key).trans dest
        rcases input with input | input
        · -- The acts before the read are the walk's of an edge that goes to the same point.
          obtain ⟨b', hb', key', raw⟩ := read_input_key entry hb
          obtain ⟨u, hu, _, dst, _, slot'⟩ := read_origin prm sp src f hb'
          have target : u.dst = g.dst := dst.symm.trans (key'.trans to_)
          have part : PartOf u b'.input := by
            rcases (edge_parts f (sp.localInvariant f) u).1 _ slot' with
              ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, part⟩
            · dsimp only at eq
              cases eq
            · dsimp only at eq
              cases eq
              exact part
          exact walk hu (by rw [target]; exact need) (by rw [input, raw]; exact part) s hs good formed
        · -- The read takes the join before it with no acts.
          subst input
          obtain ⟨u, hu, _, dst, _, slot'⟩ := read_origin prm sp src f hb
          have target : u.dst = g.dst := dst.symm.trans to_
          have on : OnWalk u b.point := onWalk_of_key (List.mem_map.2 ⟨_, slot', rfl⟩)
          have named : b.point.fn = f.name := by
            obtain ⟨t, eq, _⟩ := on
            rw [eq]
            exact (live_at prm sp src f hu).2.1
          exact good named u.dst (.inr (.edge _ u hu on)) (by rw [target]; exact need)
      have form : (∃ q now inv site, i = .invariant q now inv site) ∨ ∃ j fk ins, i = .join j fk ins := by
        obtain ⟨_, _, direct | ⟨_, _, _, _, _, shape, _⟩⟩ := stage_slot entry ha made
        · rw [direct] at row
          have is := congrArg Prod.snd (List.mem_singleton.1 row)
          exact .inl ⟨_, _, _, _, is⟩
        · rw [shape] at row
          rcases List.mem_cons.1 row with eq | row
          · have is := congrArg Prod.snd eq
            exact .inr ⟨_, _, _, is⟩
          · have is := congrArg Prod.snd (List.mem_singleton.1 row)
            exact .inl ⟨_, _, _, _, is⟩
      rcases form with ⟨q, now, inv, site, is⟩ | ⟨j, fk, ins, is⟩
      · subst is
        obtain ⟨s, hs, good, formed, m⟩ := from_
        exact stated hs formed (arrives (q, now) (List.mem_singleton.2 rfl) s hs good formed) m
      · subst is
        obtain ⟨fs, sts, joined, inputs, m⟩ := from_
        have all : ∀ s ∈ sts, WF s ∧ HasRoot s z := by
          intro s hs
          obtain ⟨x, hx, s0, h0, good, formed, rfl⟩ := inputs s hs
          exact ⟨applyAll_wf laws (P.wf _ _ h0) formed, arrives x hx s0 h0 good formed⟩
        exact root_measured laws m (wellFormed_iff.1 ((transfersExtend σ derives laws).2.2.2.2.2.2 j fs sts joined
          fun s hs => (all s hs).1.wellFormed).1) (join_root laws joined fun s hs => (all s hs).2)
    -- The return of a call.
    have on : OnWalk e p := onWalk_of_key (List.mem_map.2 ⟨_, mem', rfl⟩)
    have same : d = e.dst := headsFor_same heads (.inr (.edge p e he on))
    subst same
    obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
    rcases (edge_parts f (sp.localInvariant f) e).1 _ mem' with ⟨c', after, called, eq, all, plain⟩ |
      ⟨q, now, inv, site, eq, part⟩
    · dsimp only at eq
      subst eq
      obtain ⟨s, hs, good, formed, given, taken, m⟩ := from_
      obtain ⟨off, offCall, from'⟩ := edges e he need
      have w := applyAll_wf laws (P.wf _ _ hs) formed
      have w' := (callContinuation_quiet laws w given).2
      refine root_measured laws m (applyAll_wf laws w' taken)
        (runs_root laws after w' taken (fun mem => offCall c' called (all _ mem)) ?_)
      rcases from' with here | binds | ⟨c1, called', binds⟩
      · exact .inl (call_root laws w given (runs_root laws e.acts (P.wf _ _ hs) formed off
          (.inl (good efn e.src (.inl ⟨caller, rfl⟩) here))))
      · exact .inl (call_root laws w given (runs_root laws e.acts (P.wf _ _ hs) formed off (.inr binds)))
      · cases called.symm.trans called'
        exact .inr (binds.more plain)
    · dsimp only at eq
      subst eq
      obtain ⟨s, hs, good, formed, m⟩ := from_
      exact stated hs formed (walk he need part s hs good formed) m
  · -- A loop's header and the points after it.
    obtain ⟨e0, he0, passes, rest, info, shape, _⟩ := headerPart_whole found
    have headed : ∀ {x : SPt × List (Act σ)}, Parted (headerPt f q) "header" (headerPt f q, ([] : List (Act σ))) x →
        x.2 = [] ∧ x.1.fn = f.name ∧ Formed.Toward prm sp src f x.1 e0.dst := by
      rintro x (⟨at', all, _⟩ | ⟨⟨n, at'⟩, all⟩)
      · exact ⟨still all, by rw [at'],
          .header _ e0 he0 (by rw [at']; exact passes) (by rw [at']; exact tagClass_header)⟩
      · exact ⟨still all, by rw [at'],
          .header _ e0 he0 (by rw [at']; exact passes) (by rw [at']; exact tagClass_headerInvariant n)⟩
    rw [shape] at mem'
    rcases List.mem_append.1 mem' with mem' | mem'
    · rcases List.mem_cons.1 mem' with same | mem'
      · have at' : p = headerPt f q := congrArg Prod.fst same
        have is : i = _ := congrArg Prod.snd same
        subst is
        have same : d = e0.dst := headsFor_same heads
          (.inr (.header p e0 he0 (by rw [at']; exact passes) (by rw [at']; exact tagClass_header)))
        subst same
        obtain ⟨nexts, s, hs, good, formed, given, m⟩ := from_
        have has := walk he0 need (edge_parts f (sp.localInvariant f) e0).2 s hs good formed
        obtain ⟨made, has⟩ := header_root laws derives (applyAll_wf laws (P.wf _ _ hs) formed) given has
        exact root_measured laws m made has
      · rcases (passChain_parts (σ := σ) f (sp.localInvariant f) _ _ _ _ _ _).1 _ mem' with
          none' | ⟨q', now, inv, site, eq, parted⟩
        · cases none'
        · obtain ⟨new, list, keys, _⟩ :=
            passChain_facts (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, []) 0 []
          rw [list, List.nil_append] at mem'
          obtain ⟨n, _, at'⟩ := keys _ mem'
          dsimp only at at' eq
          have same : d = e0.dst := headsFor_same heads
            (.inr (.header p e0 he0 (by rw [at']; exact passes) (by rw [at']; exact tagClass_headerInvariant n)))
          subst same
          subst eq
          obtain ⟨s, hs, good, formed, m⟩ := from_
          obtain ⟨none', named, toward⟩ := headed parted
          dsimp only at none' named toward
          subst none'
          exact stated hs formed (good named _ (.inr toward) need) m
    · have same := List.mem_singleton.1 mem'
      have at' : p = SPt.of e0.dst := congrArg Prod.fst same
      have is : i = _ := congrArg Prod.snd same
      subst is
      have same : d = e0.dst := headsFor_same heads (.inl ⟨(live_arrives _ _ _ f e0 he0).2.2.1, at'⟩)
      subst same
      obtain ⟨s, hs, good, formed, m⟩ := from_
      obtain ⟨none', named, toward⟩ := headed
        (passChain_parts (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, []) 0 []).2
      rw [none'] at m
      exact root_measured laws m (P.wf _ _ hs) (good named _ (.inr toward) need)
  · -- A point that is no header's.
    have at' : p = SPt.of t := by rw [← joined_key prm src f _ found, eq]
    have arrives : ∀ x ∈ takes i, due d.pos d.phase → ∀ s, stateAt c derives x.1 = some s →
        (x.1.fn = f.name → ∀ d, HeadsFor prm sp src f x.1 d → due d.pos d.phase → HasRoot s z) →
        s.actsFormed x.2 = true → HasRoot (s.applyAll x.2) z := by
      intro x hx need s hs good formed
      obtain ⟨e, he, dst, _, last⟩ := joined_last found x (by rw [eq]; exact hx)
      -- The end the edges share is the end of one of their walks.
      obtain ⟨u, hu, target, raw⟩ := end_origin entry he
      have same : d = u.dst := headsFor_same heads
        (.inl ⟨(live_arrives _ _ _ f u hu).2.2.1, by rw [at', target, dst]⟩)
      subst same
      have ends : x = (chainOf f (sp.localInvariant f) u).2.2.1 := Eq.trans last raw
      exact walk hu need (by rw [ends]; exact (edge_parts f (sp.localInvariant f) u).2) s hs good formed
    rcases joined_form found with ⟨q, acts, is⟩ | ⟨j, fk, ins, is⟩
    · rw [eq] at is
      dsimp only at is
      subst is
      obtain ⟨s, hs, good, formed, m⟩ := from_
      exact root_measured laws m (applyAll_wf laws (P.wf _ _ hs) formed)
        (arrives (q, acts) (List.mem_singleton.2 rfl) need s hs good formed)
    · rw [eq] at is
      dsimp only at is
      subst is
      obtain ⟨fs, sts, joined, inputs, m⟩ := from_
      have all : ∀ s ∈ sts, WF s ∧ HasRoot s z := by
        intro s hs
        obtain ⟨x, hx, s0, h0, good, formed, rfl⟩ := inputs s hs
        exact ⟨applyAll_wf laws (P.wf _ _ h0) formed, arrives x hx need s0 h0 good formed⟩
      exact root_measured laws m (wellFormed_iff.1 ((transfersExtend σ derives laws).2.2.2.2.2.2 j fs sts joined
        fun s hs => (all s hs).1.wellFormed).1) (join_root laws joined fun s hs => (all s hs).2)
  · -- The ends of the activations.
    exfalso
    rcases at' with ⟨eq, _⟩ | ⟨five, _⟩
    · have on : OnWalk e p := ⟨_, eq, .inl rfl⟩
      rcases heads with ⟨caller, same⟩ | to
      · exact walk_tagged on (by rw [same]; exact tag_of caller)
      · have ends := (exit_edge he).2
        rw [(live_edge (last_toward to (exit_edge he).1 (.inr on)).1).2] at ends
        cases ends
    · rcases heads with ⟨caller, same⟩ | to
      · rw [same, tag_of caller] at five
        cases five
      · rcases toward_class to with c' | c' | c' | c' <;> rw [five] at c' <;> cases c'

end Function

end Kernel.DescribeProof.Scope
