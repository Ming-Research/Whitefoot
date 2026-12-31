module

public import Whitefoot.CallProof.RowHits
public import Whitefoot.CallProof.RowNodes
public import Whitefoot.CallProof.Launches

/-! # Comparing adjacent stores of a member through the access [EFF-1] -/

@[expose] public section


namespace Kernel.CallProof

open Joins RowComparison StrandLocal

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
  {prog : Prog T K} {c : C} {env : Env} {r : Realization T P} {ms : Nat → Machine P} {p : Nat}

omit [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] in
private theorem steps_same_store {tc : TypeCells T} {val : Valuation} {E S S' : Store}
    {touch : Place → Prop} {start : Option Sel} {ss : List (StepR T)}
    (h : StepsAlike tc val E S touch start ss) (same : ∀ R, S.root? R = S'.root? R) :
    StepsAlike tc val E S' touch start ss := by
  refine ⟨h.plain, h.part, fun k step w at_ sel => ?_⟩
  rcases h.alike k step w at_ ((fold_same same _ _).trans sel) with touched | alike
  · exact .inl touched
  have get : S.get? w = S'.get? w := RowOperands.get_congr (same _)
  have words : ∀ i, wordAt S w i = wordAt S' w i := fun i => by
    unfold wordAt
    rw [RowOperands.get_congr (p := w.below [i]) (same _)]
  have desc : descriptor S w = descriptor S' w := by simp only [descriptor, words]
  exact .inr ⟨fun t ty len head cap here => alike.words t ty len head cap (desc.trans here),
    fun k t ps here => alike.parts k t ps (get.trans here),
    fun t i v seg here => alike.segments t i v seg (get.trans here)⟩

/-- Use the node's values and captured targets throughout. The restored
entry binding of the parameter agrees with the actual store because the
frame persists from its launch to the access. -/
theorem RowPremises.member_step (R : RowPremises prog c r env ms p)
    {j u q t : Nat} {st : Strand P} {g : Frame P} {members cells next y k}
    (L : MemberLaunch c env ms p j st g members cells next y k)
    {s : StrandId} {z : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (after : j < u) (before : u < t) (qt : q ≤ t) (lt : t < p) (run : RunningFrame c env (ms q) s z fr)
    (live : (ms t).hasFrame fr.act) (first : fr.act = (y, 0)) (at_ : AtNode prog r fr.point fn i f b)
    {a : CodePath} {l : Loc T} (named : NamedPath prog f b i a) {x : String}
    (root : a.root = .refParam x) (res : (r.states fn i).resolve a = some l) :
    LocAlike (r.states fn i).tc (r.val (ms q) fr) (ms u).store (ms (u + 1)).store
      (Touched ms u (u + 1) 0) fr.act (r.targets (ms q) fr) l := by
  have initial : (ms (j + 1)).hasFrame fr.act := first.symm ▸ L.begins.begins.begun
  have qp := Nat.le_trans qt (Nat.le_of_lt lt)
  have has := frame_between R.run after (Nat.le_of_lt before) (Nat.le_of_lt lt) initial live
  have later := frame_between R.run (show j + 1 ≤ u + 1 by omega) before (Nat.le_of_lt lt) initial live
  have same := root_store_same root (R.same_entry qp (by omega) (running_has run) later x)
  have cross := R.crossed (Nat.le_succ u) qp (by omega) has
    (n := 0) (.inl ⟨rfl, rfl⟩) run at_ named root res
  have eq := root_same same fr.act l.known.root
  refine ⟨cross.root.trans eq, ?_, fun a t ss m e => steps_same_store (cross.suffix a t ss m e) same⟩
  rw [← eq]
  exact steps_same_store cross.known same

/-- A summary starts its suffix at the target captured by the node.
An ordinary path starts at the parameter binding. -/
def walkBase (S : Store) (act : ActId) (targets : Nat × String → Option Sel) : Loc T → Option Sel
  | .path path => rootSel S act path.root
  | .cover _ key _ _ => targets key

def walkSteps : Loc T → List (StepR T)
  | .path path => stepsDuringCall path.steps
  | .cover _ _ suffix _ => stepsDuringCall suffix

/-- Only inspect a transition that touched the disputed place. A length
comparison is needed at a page or part, never at an ordinary subscript. -/
def StableCuts (ms : Nat → Machine P) (j q : Nat) (tc : TypeCells T) (val : Valuation)
    (start : Option Sel) (ss : List (StepR T)) (d : Place) : Prop :=
  ∀ u, j < u → u < q → Touched ms u (u + 1) 0 d →
    ∀ (k : Nat) (step : StepR T) (w : Place), ss[k]? = some step → w.covers d = true →
      (ss.take k).foldl (ovStep tc val (ms (j + 1)).store) start = some (.one w) →
      (ss.take k).foldl (ovStep tc val (ms u).store) start = some (.one w) →
      (ss.take k).foldl (ovStep tc val (ms (u + 1)).store) start = some (.one w) →
      ¬ Touched ms u (u + 1) 0 w ∧ (((∃ t i, step = .page t i) ∨ (∃ t p, step = .part t p)) →
        wordAt (ms u).store w Layout.len = wordAt (ms (u + 1)).store w Layout.len)

/-- A contributing location reaches itself, and for a read also the
words of its anchor and suffix. Keep the original location for the
shape and target checks. -/
def Route (tc : TypeCells T) (l h : Loc T) : Prop :=
  h = l ∨ h ∈ l.positionReads tc

namespace Route

variable {tc : TypeCells T} {l h : Loc T}

omit [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] in
theorem root (route : Route tc l h) : h.known.root = l.known.root := by
  rcases route with rfl | mem
  · rfl
  cases l with
  | path p =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  | cover a t ss m =>
    rcases List.mem_append.mp mem with mem | mem <;>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem <;> rfl

omit [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] in
theorem alike (route : Route tc l h) {v : Valuation} {E S : Store} {touch : Place → Prop}
    {act : ActId} {targets : Nat × String → Option Sel} (H : LocAlike tc v E S touch act targets l) :
    LocAlike tc v E S touch act targets h := by
  rcases route with rfl | mem
  · exact H
  cases l with
  | path p =>
    obtain ⟨_, word, rfl⟩ := List.mem_map.mp mem
    exact ⟨H.root, H.known.word word, fun _ _ _ _ e => nomatch e⟩
  | cover a t ss m =>
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, word, rfl⟩ := List.mem_map.mp mem
      exact ⟨H.root, H.known.word word, fun _ _ _ _ e => nomatch e⟩
    · obtain ⟨_, word, rfl⟩ := List.mem_map.mp mem
      refine ⟨H.root, H.known, ?_⟩
      intro _ _ _ _ eq
      cases eq
      exact (H.suffix _ _ _ _ rfl).word word

omit [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] in
theorem plain (route : Route tc l h) (nd : .deref ∉ l.allSteps) : .deref ∉ h.allSteps := by
  have word : ∀ {ss ps : List (StepR T)}, .deref ∉ ss → ps ∈ positionSteps tc ss → .deref ∉ ps := by
    intro ss ps no mem
    obtain ⟨_, _, _, _, _, rfl⟩ := ViewsProof.mem_positionSteps.mp mem
    intro found
    rcases List.mem_append.mp found with left | right
    · exact no (List.mem_of_mem_take left)
    · cases List.mem_singleton.mp right
  rcases route with rfl | mem
  · exact nd
  cases l with
  | path p =>
    obtain ⟨_, hit, rfl⟩ := List.mem_map.mp mem
    exact word nd hit
  | cover a t ss m =>
    have front : .deref ∉ a.steps := fun h => nd (List.mem_append_left _ h)
    have back : .deref ∉ ss := fun h => nd (List.mem_append_right _ h)
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, hit, rfl⟩ := List.mem_map.mp mem
      exact word front hit
    · obtain ⟨_, hit, rfl⟩ := List.mem_map.mp mem
      exact fun h => (List.mem_append.mp h).elim front (word back hit)

omit [TypeSys T] [ContractReads K] [Code C P] in
theorem captured {a : RPlace T} {key : Nat × String} {ss : List (StepR T)} {m : PathCrossings}
    (route : Route tc l (.cover a key ss m)) {v : Valuation} {S : Store} {act : ActId}
    {tg : Nat × String → Option Sel} (held : l.heldAt tc v S act tg = true)
    (target : l.targetHeld tc v S act tg = true) {u : Sel} (hu : tg key = some u) :
    ∃ z, rootSel S act a.root = some z ∧ ∀ ok : Root → Prop, z.RootsIn ok → u.RootsIn (fun R => R.isFrozen = false → ok R) := by
  rcases route with rfl | mem
  · exact target_roots held target hu
  cases l with
  | path p =>
    obtain ⟨_, _, e⟩ := List.mem_map.mp mem
    cases e
  | cover anchor t suffix measured =>
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, _, e⟩ := List.mem_map.mp mem
      cases e
    · obtain ⟨_, _, e⟩ := List.mem_map.mp mem
      cases e
      exact target_roots held target hu

end Route

theorem RowPremises.member_walk (R : RowPremises prog c r env ms p)
    {j q t : Nat} {st : Strand P} {g : Frame P} {members cells next y k}
    (L : MemberLaunch c env ms p j st g members cells next y k)
    {s : StrandId} {z : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (after : j < q) (qt : q ≤ t) (lt : t < p) (run : RunningFrame c env (ms q) s z fr)
    (live : (ms t).hasFrame fr.act) (first : fr.act = (y, 0)) (at_ : AtNode prog r fr.point fn i f b)
    {a : CodePath} {whole l : Loc T} (named : NamedPath prog f b i a) {x : String}
    (root : a.root = .refParam x) (res : (r.states fn i).resolve a = some whole)
    (route : Route (r.states fn i).tc whole l)
    {d : Place} {write : Bool} {endSel : Sel}
    (nf : d.root.isFrozen = false)
    (stable : StableCuts ms j t (r.states fn i).tc (r.val (ms q) fr)
      (walkBase (ms q).store fr.act (r.targets (ms q) fr) l) (walkSteps l) d)
    (sel : l.duringCall.select (r.states fn i).tc (r.val (ms q) fr) (ms t).store fr.act
      (r.targets (ms q) fr) = some endSel)
    (hit : ∃ w ∈ endSel.accessed write, w.covers d = true) :
    ∃ startSel, l.duringCall.select (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
      (r.targets (ms q) fr) = some startSel ∧
      (∃ w ∈ startSel.accessed write, w.covers d = true) ∧ (∀ w, endSel = .one w → startSel = .one w) := by
  have initial : (ms (j + 1)).hasFrame fr.act := first.symm ▸ L.begins.begins.begun
  have base : ∀ u, j < u → u ≤ t →
      walkBase (ms u).store fr.act (r.targets (ms q) fr) l =
        walkBase (ms q).store fr.act (r.targets (ms q) fr) l := by
    intro u lo hi
    have has := frame_between R.run lo hi (Nat.le_of_lt lt) initial live
    have same := R.same_entry (Nat.le_trans qt (Nat.le_of_lt lt)) (Nat.le_trans hi (Nat.le_of_lt lt)) (running_has run) has x
    have rooted := route.root.trans ((R.paths.rooted fn i a whole res).trans root)
    cases l with
    | cover => rfl
    | path path =>
      change path.root = _ at rooted
      simp only [walkBase, rooted]
      exact referent_congr same
  let stores := fun h : Nat => (ms (j + 1 + h)).store
  let touch := fun h : Nat => Touched ms (j + 1 + h) (j + 1 + h + 1) 0
  let start := walkBase (ms q).store fr.act (r.targets (ms q) fr) l
  let n := t - (j + 1)
  have end_ : j + 1 + n = t := Nat.add_sub_of_le (Nat.le_trans after qt)
  have alike : ∀ h < n, StepsAlike (r.states fn i).tc (r.val (ms q) fr)
      (stores h) (stores (h + 1)) (touch h) start (walkSteps l) := by
    intro h bound
    have lo : j < j + 1 + h := by omega
    have hi : j + 1 + h < t := by omega
    have cross := route.alike (R.member_step L lo hi qt lt run live first at_ named root res)
    unfold start
    rw [← base (j + 1 + h + 1) (by omega) hi]
    cases l with
    | path path => exact cross.known.during
    | cover path key suffix m => exact (cross.suffix path key suffix m rfl).during
  have wide : stepsDuringCall (walkSteps l) = walkSteps l := by
    cases l <;> exact during_twice _
  have last : (walkSteps l).foldl (ovStep (r.states fn i).tc (r.val (ms q) fr) (stores n)) start = some endSel := by
    unfold stores start
    rw [end_]
    rw [← base t (Nat.lt_of_lt_of_le after qt) (Nat.le_refl _)]
    cases l <;> exact sel
  obtain ⟨startSel, selected, covered, same⟩ := StepsAlike.backToLaunch nf alike
    (fun h bound ⟨_, touched, covers⟩ =>
      stable _ (by omega) (show j + 1 + h < t by omega) (touched.under covers)) wide last hit
  refine ⟨startSel, ?_, covered, same⟩
  unfold start at selected
  rw [← base (j + 1) (Nat.lt_succ_self _) (Nat.le_trans after qt)] at selected
  cases l <;> exact selected

omit [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] in
/-- A walk without dereferences reads only its starting roots and frozen values. -/
theorem walk_roots_same {tc : TypeCells T} {val : Valuation} {S E : Store} {ss : List (StepR T)}
    {start : Option Sel} (plain : .deref ∉ ss)
    (frozen : ∀ o, S.root? (.frozen o) = E.root? (.frozen o))
    (same : ∀ u, start = some u → u.RootsIn (fun R => S.root? R = E.root? R)) :
    ss.foldl (ovStep tc val S) start = ss.foldl (ovStep tc val E) start := by
  induction ss generalizing start with
  | nil => rfl
  | cons step ss ih =>
    cases start with
    | none => rw [walk_sees.foldl_none, walk_sees.foldl_none]
    | some z =>
      have roots := same z rfl
      have one : ovStep tc val S (some z) step = ovStep tc val E (some z) step := by
        apply sel_store
        rintro q rfl
        exact roots.1 q List.mem_cons_self
      rw [List.foldl_cons, List.foldl_cons, ← one]
      exact ih (fun mem => plain (List.mem_cons_of_mem _ mem))
        (fun _ hx => step_roots roots (fun e => plain (e ▸ List.mem_cons_self)) hx (closed_of_frozen frozen))

/-- Recalling the member's references at the contributing node cannot
change the selected storage at the access. A captured target is checked
against its anchor where the node ran. -/
theorem RowPremises.member_select (R : RowPremises prog c r env ms p)
    {q t : Nat} {s : StrandId} {z : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (qt : q ≤ t) (tp : t ≤ p) (run : RunningFrame c env (ms q) s z fr)
    (live : (ms t).hasFrame fr.act) (at_ : AtNode prog r fr.point fn i f b)
    {a : CodePath} {whole l : Loc T} (named : NamedPath prog f b i a) {x : String}
    (root : a.root = .refParam x) (res : (r.states fn i).resolve a = some whole)
    (route : Route (r.states fn i).tc whole l)
    (held : whole.heldAt (r.states fn i).tc (r.val (ms q) fr) (ms q).store fr.act (r.targets (ms q) fr) = true)
    (target : whole.targetHeld (r.states fn i).tc (r.val (ms q) fr) (ms q).store fr.act (r.targets (ms q) fr) = true) :
    l.duringCall.select (r.states fn i).tc (r.val (ms q) fr) ((ms q).store.recall (ms t).store fr.act)
      fr.act (r.targets (ms q) fr) =
    l.duringCall.select (r.states fn i).tc (r.val (ms q) fr) (ms t).store fr.act (r.targets (ms q) fr) := by
  have qp := Nat.le_trans qt tp
  have known := route.root.trans ((R.paths.rooted fn i a whole res).trans root)
  have plain := route.plain (R.parts fn f b i a whole at_.fn at_.body named res).1
  have roots : ∀ u, rootSel (ms q).store fr.act l.known.root = some u →
      u.RootsIn (fun w => ((ms q).store.recall (ms t).store fr.act).root? w = (ms t).store.root? w) := by
    rw [known]
    intro u hu
    exact roots_imp (roots_and (R.refs.referents q q fr.act x u qp qp (running_has run) hu)
      (R.refs.referents q t fr.act x u qp tp (running_has run) hu))
      (fun _ no => recall_other (recalls_none no.1 no.2))
  cases l with
  | path path =>
    change path.root = _ at known
    change (stepsDuringCall path.steps).foldl (ovStep (r.states fn i).tc (r.val (ms q) fr)
      ((ms q).store.recall (ms t).store fr.act)) (rootSel ((ms q).store.recall (ms t).store fr.act) fr.act path.root) =
      (stepsDuringCall path.steps).foldl (ovStep (r.states fn i).tc (r.val (ms q) fr) (ms t).store)
        (rootSel (ms t).store fr.act path.root)
    rw [rootSel_recall]
    have same : rootSel (ms t).store fr.act path.root = rootSel (ms q).store fr.act path.root := by
      rw [known]
      exact referent_congr (R.same_entry qp tp (running_has run) live x)
    rw [same]
    exact walk_roots_same (deref_during plain) (fun _ => recall_other rfl) roots
  | cover anchor key suffix m =>
    refine walk_roots_same (ss := stepsDuringCall suffix) (start := r.targets (ms q) fr key)
      (deref_during (fun h => plain (List.mem_append_right _ h))) (fun _ => recall_other rfl) ?_
    intro u hu
    obtain ⟨v, hv, below⟩ := route.captured held target hu
    refine roots_imp (below _ (roots v hv)) ?_
    intro R imp
    cases R with
    | frozen o => exact recall_other rfl
    | _ => exact imp rfl

end Kernel.CallProof
