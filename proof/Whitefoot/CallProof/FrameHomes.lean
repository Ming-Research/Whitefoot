module

public import Whitefoot.CallProof.Allocated
public import Whitefoot.CallProof.Renamings
public import Whitefoot.CallProof.Walks

/-! # The names of a frame along an execution [REF-1, PAR-1]

`FrameNaming` says what a frame's code reads. A proof about an execution also
needs that each name's owner led to the frame: it is the frame's own
activation, or that of a frame which launched it, through launches alone
(`NameHome`). A call never passes a name on, so an activation that a call began
names only its own bindings (`NamesAlong.called`), and the owner of a name was
there before anything the frame begins (`NamesAlong.home_allocated`).
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

variable {T K C P : Type}

/-! ## One frame -/

section
variable [FrameNaming P] (g : Frame P)

theorem Frame.rooted_eq : g.rooted = swapOwner g.act (fun x => g.home x) := FrameNaming.root_eq g.point g.act

theorem Frame.naming : CallProof.Naming g.rooted g.rooted := by
  rw [g.rooted_eq]
  exact .exchange g.act _

theorem Frame.view_eq (s : Store) : g.view s = s.renamed g.rooted := by
  rw [g.rooted_eq]
  exact FrameNaming.view_eq g.point g.act s

theorem Frame.seen_eq (u : Sel) : g.seen u = MemberSelections.renamed g.rooted u := by
  rw [g.rooted_eq]
  exact congrFun (FrameNaming.sel_eq g.point g.act) u

theorem Frame.targets_eq (tg : Nat × String → Option Sel) (t : Nat × String) :
    g.seenTargets tg t = (tg t).map (MemberSelections.renamed g.rooted) := by
  rw [g.rooted_eq]
  exact FrameNaming.targets_eq g.point g.act tg t

theorem Frame.home_saved (x : String) : g.home (entryName x) = g.savedAct := FrameNaming.saved_eq g.point g.act x

theorem Frame.rooted_act (x : String) : g.rooted (.binding g.act x) = .binding (g.home x) x := by
  rw [g.rooted_eq]
  simp [swapOwner]

theorem Frame.rooted_home (x : String) : g.rooted (.binding (g.home x) x) = .binding g.act x := by
  rw [← g.rooted_act, g.naming.left]

theorem Frame.rooted_other {a : ActId} {x : String} (own : a ≠ g.act) (home : a ≠ g.home x) :
    g.rooted (.binding a x) = .binding a x := by
  rw [g.rooted_eq]
  simp [swapOwner, own, home]

/-- The entry names of any one activation go to one activation. -/
theorem Frame.rooted_entry (a : ActId) (x : String) : g.rooted (.binding a (entryName x)) =
    .binding (if a = g.act then g.savedAct else if a = g.savedAct then g.act else a) (entryName x) := by
  rw [g.rooted_eq]
  simp only [swapOwner, g.home_saved]
  by_cases one : a = g.act
  · rw [ite_eq_left one, ite_eq_left one]
  · rw [ite_eq_right one, ite_eq_right one]
    by_cases two : a = g.savedAct
    · rw [ite_eq_left two, ite_eq_left two]
    · rw [ite_eq_right two, ite_eq_right two]

/-- What a parameter was passed, under the frame's names. -/
theorem Frame.view_param (s : Store) (x : String) :
    rootSel (g.view s) g.act (.refParam x) = (rootSel s g.savedAct (.refParam x)).map g.seen := by
  rw [g.view_eq, show g.seen = MemberSelections.renamed g.rooted from funext g.seen_eq]
  refine g.naming.param x ?_
  rw [← g.home_saved x]
  exact g.rooted_home _

theorem Frame.view_root (s : Store) (r : Root) :
    (g.view s).root? (g.rooted r) = (s.root? r).map (Held.renamed g.rooted) := by
  rw [g.view_eq]
  exact s.root?_renamed g.naming.inj r

/-- Whether a root holds a reference does not depend on the names. -/
theorem Frame.view_holds (s : Store) (r : Root) : (g.view s).holdsReference (g.rooted r) = s.holdsReference r := by
  unfold Store.holdsReference
  rw [g.view_root]
  cases s.root? r with
  | none => rfl
  | some h => cases h <;> rfl

theorem Frame.rooted_constant (k : String) : g.rooted (.constant k) = .constant k := g.naming.names.constant k

theorem Frame.rooted_state (o : ObjId) : g.rooted (.state o) = .state o := g.naming.names.state o

theorem Frame.rooted_frozen (o : ObjId) : g.rooted (.frozen o) = .frozen o := g.naming.names.frozen o

theorem Frame.rooted_isFrozen (r : Root) : (g.rooted r).isFrozen = r.isFrozen :=
  MemberSelections.frozenRoot g.naming.names ⟨r, []⟩

variable {g}

theorem Frame.rooted_back {r x : Root} (h : g.rooted r = x) : r = g.rooted x := by
  rw [← h]
  exact (g.naming.left r).symm

theorem Frame.rooted_plain (own : ∀ x, g.home x = g.act) : g.rooted = id := by
  rw [g.rooted_eq]
  exact swapOwner_same g.act _ own

theorem Frame.view_plain (own : ∀ x, g.home x = g.act) (s : Store) : g.view s = s := by
  rw [g.view_eq, Frame.rooted_plain own, Store.renamed_id]

theorem Frame.seen_plain (own : ∀ x, g.home x = g.act) (u : Sel) : g.seen u = u := by
  rw [g.seen_eq, Frame.rooted_plain own, MemberSelections.renamed_id]

theorem Frame.saved_plain (own : ∀ x, g.home x = g.act) : g.savedAct = g.act :=
  (g.home_saved "").symm.trans (own _)

theorem Frame.recalled_plain (own : ∀ x, g.home x = g.act) (before now : Store) :
    g.recalled before now = before.recall now g.act := by
  show (g.view before).recall (g.view now) g.act = _
  rw [Frame.view_plain own, Frame.view_plain own]

end

namespace CallProof

/-- A root neither frame reads in its earlier store holds the same for both,
under the first frame's names. -/
theorem recalled_meet [FrameNaming P] {now later before : Store} {fr g : Frame P} {R : Root}
    (one : fr.recalls later now R = false) (two : g.recalls before now R = false) :
    (fr.recalled later now).root? (fr.rooted R) =
      ((g.recalled before now).renamed (fr.rooted ∘ g.rooted)).root? (fr.rooted R) := by
  have left : (fr.recalled later now).root? (fr.rooted R) = (now.root? R).map (Held.renamed fr.rooted) :=
    (recall_other one).trans (fr.view_root now R)
  have right := (g.recalled before now).root?_renamed (g.naming.after fr.naming).inj (g.rooted R)
  have there : (g.recalled before now).root? (g.rooted R) = (now.root? R).map (Held.renamed g.rooted) :=
    (recall_other two).trans (g.view_root now R)
  rw [there, show (fr.rooted ∘ g.rooted) (g.rooted R) = fr.rooted R from congrArg fr.rooted (g.naming.left R)]
    at right
  rw [left, right]
  cases now.root? R with
  | none => rfl
  | some h =>
    rw [Option.map_some, Option.map_some, Option.map_some,
      ← Held.renamed_comp fr.rooted g.rooted (h.renamed g.rooted), g.naming.held]

/-- So does each frozen value: no frame reads one in an earlier store. -/
theorem frozen_meet [FrameNaming P] {now later before : Store} {fr g : Frame P} (o : ObjId) :
    (fr.recalled later now).root? (.frozen o) =
      ((g.recalled before now).renamed (fr.rooted ∘ g.rooted)).root? (.frozen o) := by
  have same := recalled_meet (fr := fr) (g := g) (later := later) (before := before) (now := now) (R := .frozen o)
    (by show (fr.view later).recalls (fr.view now) fr.act (fr.rooted (.frozen o)) = false
        rw [fr.rooted_frozen]
        rfl)
    (by show (g.view before).recalls (g.view now) g.act (g.rooted (.frozen o)) = false
        rw [g.rooted_frozen]
        rfl)
  rwa [fr.rooted_frozen] at same

/-- The two frames of a launch read what their function was passed alike. The
second store is the first frame's, with its names exchanged for the second's:
every cover of the function starts there at the same selection, and the
storage it selects holds the same. -/
theorem arguments_meet [FrameNaming P] [TypeSys T] [ContractReads K] {self : Boundary T K}
    {now later before : Store} {fr g : Frame P} (same : SameArguments self now later fr before g) :
    ∃ b, (∀ x, (fr.rooted ∘ g.rooted) (.binding g.act (entryName x)) = .binding b (entryName x)) ∧
      ∀ w cv x u, (w, cv) ∈ comparedCovers self → cv.root = .refParam x →
        rootSel (fr.recalled later now) fr.act (.refParam x) = some u →
        rootSel ((g.recalled before now).renamed (fr.rooted ∘ g.rooted)) b (.refParam x) = some u ∧
          u.RootsIn fun R => (fr.recalled later now).root? R =
            ((g.recalled before now).renamed (fr.rooted ∘ g.rooted)).root? R := by
  have both := g.naming.after fr.naming
  have entry : ∀ x, (fr.rooted ∘ g.rooted) (.binding g.act (entryName x)) =
      .binding (if g.savedAct = fr.act then fr.savedAct else if g.savedAct = fr.savedAct then fr.act else g.savedAct)
        (entryName x) := by
    intro x
    show fr.rooted (g.rooted (.binding g.act (entryName x))) = _
    rw [g.rooted_act, g.home_saved, fr.rooted_entry]
  refine ⟨_, entry, ?_⟩
  intro w cv x u mem root hu
  have seen : rootSel (fr.view later) fr.act (.refParam x) = some u := (rootSel_recall _ _ _ _).symm.trans hu
  rw [fr.view_param] at seen
  obtain ⟨u, was, rfl⟩ := Option.map_eq_some_iff.mp seen
  obtain ⟨first, roots⟩ := same w cv x u mem root was
  constructor
  · have start : rootSel (g.recalled before now) g.act (.refParam x) = some (g.seen u) := by
      refine (rootSel_recall _ _ _ _).trans ?_
      rw [g.view_param, first, Option.map_some]
    refine (both.param x (entry x)).trans ?_
    rw [start, Option.map_some, renamed_comp, g.seen_eq, g.naming.sel, fr.seen_eq]
  · rw [fr.seen_eq]
    refine roots_renamed roots fun R miss => ?_
    exact recalled_meet miss.1 miss.2

/-! ## One execution -/

/-- A name `x` of frame `h` stands for the binding of activation `owner`, and
why: it is the frame's own, or the frame that launched it at a site named it
so. The owner can be an activation a call began, but no call is a step on the
way. -/
inductive NameHome [FrameNaming P] [Code C P] (prog : Prog T K) (r : Realization T P) (c : C) (env : Env)
    (ms : Nat → Machine P) (p : Nat) (x : String) (owner : ActId) : Frame P → Prop
  | localAt {g : Frame P} : owner = g.act → g.home x = owner → NameHome prog r c env ms p x owner g
  | member {j : Nat} {s : StrandId} {st : Strand P} {g h : Frame P} {fn : String} {i : Nat} {f : Fn T K}
      {b : BodyView T} :
      NameHome prog r c env ms p x owner g → BeginsAt c env (ms j) s st g (ms (j + 1)) h.act → j < p →
      AtNode prog r g.point fn i f b → (b.node i).callSite? = none → h.home x = g.home x →
      NameHome prog r c env ms p x owner h

/-- What the reading of names owes an execution up to turn `p`: each name of a
frame has an owner that led to it (`NameHome`), and every frame of one
activation keeps what its function was passed at one place. It says nothing of
what any name selects, nor of a later access. -/
structure NamesAlong [FrameNaming P] [Code C P] (prog : Prog T K) (r : Realization T P) (c : C) (env : Env)
    (ms : Nat → Machine P) (p : Nat) : Prop where
  homes : ∀ t, t ≤ p → ∀ y ∈ (ms t).strands, ∀ h ∈ y.frames, ∀ x, NameHome prog r c env ms t x (h.home x) h
  steady : ∀ t t', t ≤ p → t' ≤ p → ∀ y ∈ (ms t).strands, ∀ h ∈ y.frames, ∀ y' ∈ (ms t').strands,
    ∀ h' ∈ y'.frames, h.act = h'.act → h.savedAct = h'.savedAct

section
variable [Code C P] {prog : Prog T K} {r : Realization T P} {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- Where each name is the frame's own there is nothing to show. -/
theorem NamesAlong.own : NamesAlong prog r c env ms p where
  homes _ _ _ _ _ _ _ := .localAt rfl rfl
  steady _ _ _ _ _ _ _ _ _ _ _ _ eq := eq

variable [FrameNaming P]

theorem NamesAlong.before (N : NamesAlong prog r c env ms p) {q : Nat} (le : q ≤ p) :
    NamesAlong prog r c env ms q where
  homes t ht := N.homes t (Nat.le_trans ht le)
  steady t t' ht ht' := N.steady t t' (Nat.le_trans ht le) (Nat.le_trans ht' le)

theorem NameHome.mono {x : String} {owner : ActId} {h : Frame P} {q : Nat} (le : p ≤ q)
    (path : NameHome prog r c env ms p x owner h) : NameHome prog r c env ms q x owner h := by
  induction path with
  | localAt eq home => exact .localAt eq home
  | member _ start lt node none_ home ih => exact .member ih start (Nat.lt_of_lt_of_le lt le) node none_ home

theorem NameHome.lookup {x : String} {owner : ActId} {h : Frame P} (path : NameHome prog r c env ms p x owner h) :
    h.home x = owner := by
  induction path with
  | localAt _ home => exact home
  | member _ _ _ _ _ home ih => exact home.trans ih

theorem NameHome.descends {x : String} {owner : ActId} {h : Frame P}
    (path : NameHome prog r c env ms p x owner h) : BegunFrom c env ms p owner h.act := by
  induction path with
  | localAt eq _ =>
    rw [eq]
    exact .self
  | member _ start lt _ _ _ ih => exact .step ih start lt

/-- No launch leads to an activation a call began. -/
theorem NameHome.called (run : RunTo c env ms p) {x : String} {owner : ActId} {h : Frame P}
    (path : NameHome prog r c env ms p x owner h) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {gn : String}
    {k : Nat} {gf : Fn T K} {gb : BodyView T} {site : CallSite} (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) h.act)
    (lt : j < p) (at₀ : AtNode prog r g.point gn k gf gb) (node : (gb.node k).callSite? = some site) :
    owner = h.act := by
  cases path with
  | localAt eq _ => exact eq
  | member _ start less there none_ _ =>
    obtain ⟨_, _, rfl⟩ := begins_once run begins lt start less
    obtain ⟨_, rfl, _, rfl⟩ := at₀.same there
    rw [node] at none_
    cases none_

theorem NameHome.first (run : RunTo c env ms p) {x : String} {owner : ActId} {h : Frame P}
    (path : NameHome prog r c env ms p x owner h) (first : h.act = (startFrame (P := P) c).act) : owner = h.act := by
  cases path with
  | localAt eq _ => exact eq
  | member _ start less _ _ _ => exact absurd first (begun_not_first run start less)

/-- What is begun from an activation that a call began names nothing older. -/
theorem NameHome.within (run : RunTo c env ms p) {x : String} {owner : ActId} {h : Frame P}
    (path : NameHome prog r c env ms p x owner h) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {gn : String}
    {k : Nat} {gf : Fn T K} {gb : BodyView T} {site : CallSite} {act : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act)
    (lt : j < p) (at₀ : AtNode prog r g.point gn k gf gb) (node : (gb.node k).callSite? = some site)
    (from_ : BegunFrom c env ms p act h.act) : BegunFrom c env ms p act owner := by
  induction path with
  | localAt eq _ =>
    rw [eq]
    exact from_
  | member _ start less there none_ _ ih =>
    rcases begun_pred run from_ start less with same | earlier
    · subst same
      obtain ⟨_, _, rfl⟩ := begins_once run begins lt start less
      obtain ⟨_, rfl, _, rfl⟩ := at₀.same there
      rw [node] at none_
      cases none_
    · exact ih earlier

variable (N : NamesAlong prog r c env ms p) (run : RunTo c env ms p)
include N run

/-- The names of any frame of an activation that a call began are its own. -/
theorem NamesAlong.called_at {t : Nat} (le : t ≤ p) {y : Strand P} (hy : y ∈ (ms t).strands) {h : Frame P}
    (hh : h ∈ y.frames) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {gn : String}
    {k : Nat} {gf : Fn T K} {gb : BodyView T} {site : CallSite}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) h.act) (lt : j < t)
    (at₀ : AtNode prog r g.point gn k gf gb) (node : (gb.node k).callSite? = some site) (x : String) :
    h.home x = h.act :=
  (N.homes t le y hy h hh x).called (run.before le) begins lt at₀ node

theorem NamesAlong.called {t : Nat} {s₁ : StrandId} {st₁ : Strand P} {fr : Frame P} (le : t ≤ p)
    (running : RunningFrame c env (ms t) s₁ st₁ fr) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {gn : String}
    {k : Nat} {gf : Fn T K} {gb : BodyView T} {site : CallSite}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) fr.act) (lt : j < t)
    (at₀ : AtNode prog r g.point gn k gf gb) (node : (gb.node k).callSite? = some site) (x : String) :
    fr.home x = fr.act :=
  N.called_at run le (running_mem running).1 (running_mem running).2 begins lt at₀ node x

/-- A callee keeps what it was passed from the step that began it on, whether
or not it has run. -/
theorem NamesAlong.called_saved {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {gn : String} {k : Nat}
    {gf : Fn T K} {gb : BodyView T} {site : CallSite} {act : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p)
    (at₀ : AtNode prog r g.point gn k gf gb) (node : (gb.node k).callSite? = some site) :
    (ms (j + 1)).hasSaved act := by
  obtain ⟨y, hy, h, hh, same⟩ := begins.begun
  subst same
  exact ⟨y, hy, h, hh, Frame.saved_plain fun x => N.called_at run lt hy hh begins (Nat.lt_succ_self j) at₀ node x⟩

theorem NamesAlong.first {t : Nat} {s : StrandId} {st : Strand P} {fr : Frame P} (le : t ≤ p)
    (running : RunningFrame c env (ms t) s st fr) (first : fr.act = (startFrame (P := P) c).act) (x : String) :
    fr.home x = fr.act :=
  (N.homes t le st (running_mem running).1 fr (running_mem running).2 x).first (run.before le) first

theorem NamesAlong.home_allocated {t : Nat} {s : StrandId} {st : Strand P} {fr : Frame P} (le : t ≤ p)
    (running : RunningFrame c env (ms t) s st fr) (x : String) : FrameStep.Allocated (ms t) (fr.home x) :=
  begun_allocated (run.before le)
    (N.homes t le st (running_mem running).1 fr (running_mem running).2 x).descends (running_allocated running)

/-- What is begun from an activation that a call began names nothing older. -/
theorem NamesAlong.within {t : Nat} {s₁ : StrandId} {st₁ : Strand P} {fr : Frame P} (le : t ≤ p)
    (running : RunningFrame c env (ms t) s₁ st₁ fr) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {gn : String}
    {k : Nat} {gf : Fn T K} {gb : BodyView T} {site : CallSite} {act : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p)
    (at₀ : AtNode prog r g.point gn k gf gb) (node : (gb.node k).callSite? = some site)
    (from_ : BegunFrom c env ms p act fr.act) (x : String) : BegunFrom c env ms p act (fr.home x) :=
  ((N.homes t le st₁ (running_mem running).1 fr (running_mem running).2 x).mono le).within run begins lt at₀ node from_

/-- The activation a frame begins is none its names stand for. -/
theorem NamesAlong.rooted_next {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (x : String) :
    g.rooted (.binding act x) = .binding act x := by
  have new := (begun_fresh begins).1
  refine g.rooted_other (fun eq => new ?_) fun eq => new ?_
  · rw [eq]
    exact running_allocated begins.running
  · rw [eq]
    exact N.home_allocated run (Nat.le_of_lt lt) begins.running x

#print axioms NamesAlong.called
#print axioms NamesAlong.rooted_next

end

#print axioms arguments_meet

/-- A storage named by a member's frame, under the names of its starter's. -/
theorem place_back [FrameNaming P] (fr g : Frame P) (w : Place) :
    (w.renamed fr.rooted).renamed (g.rooted ∘ fr.rooted) = w.renamed g.rooted :=
  congrArg (fun R => (⟨g.rooted R, w.path⟩ : Place)) (fr.naming.left w.root)

end CallProof
end Kernel
