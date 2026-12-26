import Whitefoot.OwnProofs.CallEntry
import Whitefoot.OwnProofs.CallerShaped
import Whitefoot.OwnProofs.ExitFrames
import Whitefoot.OwnProofs.Narrowing
import Whitefoot.OwnProofs.OpenBelow
import Whitefoot.OwnProofs.OpenStateShaped
import Whitefoot.OwnProofs.StartStore
import Whitefoot.OwnProofs.StateHeld
import Whitefoot.OwnProofs.StateLanding
import Whitefoot.OwnProofs.StatementBindingsTyped
import Whitefoot.OwnProofs.StateRuns
import Whitefoot.OwnProofs.WaitingWrites

/-!
# Part L4, block F, part 3 (#930): the calls a stack remembers

A reference an activation holds selects nothing newer (`EarlierRefs`), so an
older frame observes nothing of a newer one (`BelowView`). Each frame of each
strand of a reached machine remembers the row that called it (`StackBelow`),
from which a return finds the place its result goes to
(`Realized.StepFrom.returnSite`). None of this asks the program to be
sequential.
-/

namespace Kernel

open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)

variable {C P Ty : Type}

/-! ## Activation numbers

A reference reaches only bindings of its own strand, no newer than its own
activation, so a bound on activation numbers alone, of whatever strand, closes
the older part of a store under references. -/

/-- A root no newer than the activations below `n`: a binding of one of
them, or a root that is no binding. -/
def RootBelow (n : Nat) : Root → Prop
  | .binding a _ => a.2 < n
  | _ => True

/-- Captured targets can outlive the value at a place. Their binding
roots stay below the bound, including an empty range's base. -/
def SelectionBelow (n : Nat) : Option Sel → Prop
  | none => True
  | some (.one p) => RootBelow n p.root
  | some (.elems b es) => RootBelow n b.root ∧ ∀ q ∈ es, RootBelow n q.root

/-- At each call boundary the part of the store belonging to older
activations is closed under references. A callee can install references
in its own bindings, but only values in an older binding. -/
def EarlierRefs (n : Nat) (store : Store) : Prop :=
  ∀ z ∈ store.roots, RootBelow n z.1 → SelectionBelow n z.2.sel?

private def TargetsBelow (n : Nat) (ts : List Place) (base : Option Place) : Prop :=
  (∀ q ∈ ts, RootBelow n q.root) ∧ ∀ b, base = some b → RootBelow n b.root

section
variable {n : Nat} {st : Store} {act : ActId}

theorem selection_targets {v : Held} {ts : List Place} (ht : v.targets = some ts) :
    SelectionBelow n v.sel? ↔ TargetsBelow n ts v.base := by
  cases v <;> simp [Held.targets] at ht
  all_goals subst ts; simp [SelectionBelow, Held.sel?, TargetsBelow, Held.base, and_comm]

private theorem EarlierRefs.get (h : EarlierRefs n st) {p : Place} {w : Held}
    (hp : RootBelow n p.root) (hw : st.get? p = some w) : SelectionBelow n w.sel? := by
  by_cases he : p.path = []
  · have hr : st.root? p.root = some w := by simpa [Store.get?, he] using hw
    exact h _ (ov_root?_mem hr) hp
  · obtain ⟨v, rfl⟩ := ov_get_deep he hw
    trivial

private theorem EarlierRefs.root (h : EarlierRefs n st) (ha : act.2 < n) (r : SRoot) :
    SelectionBelow n (rootSel st act r) := by
  cases r with
  | binding _ => exact ha
  | constant _ => trivial
  | state _ => simp only [rootSel]; split <;> trivial
  | refParam x =>
    simp only [rootSel]
    split
    · rename_i q hq
      exact h _ (ov_root?_mem hq) ha
    · rename_i b es he
      exact h _ (ov_root?_mem he) ha
    · trivial

variable [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}

private theorem EarlierRefs.step (h : EarlierRefs n st) {o : Option Sel}
    (ho : SelectionBelow n o) (s : StepR Ty) :
    SelectionBelow n (ovStep tc val st o s) := by
  cases o with
  | none => trivial
  | some sel =>
    rw [ov_step_some]
    cases sel with
    | one p =>
      by_cases hs : s = .deref
      · subst s
        simp only [selStep]
        split
        · rename_i q hq
          exact h.get ho hq
        · rename_i b es he
          exact h.get ho he
        · exact ho
      rcases ov_one_shape (tc := tc) (val := val) (st := st) p s hs with
        he | ⟨k, rest, he⟩ | ⟨es, he, slots⟩
      · rw [he]; trivial
      · rw [he]; exact ho
      · rw [he]
        refine ⟨ho, fun q hq => ?_⟩
        obtain ⟨_, rfl⟩ := slots q hq
        exact ho
    | elems b es =>
      by_cases hs : s = .deref
      · subst s; exact ho
      rcases ov_elems_shape (tc := tc) (val := val) (st := st) b es s hs with
        he | ⟨q, hq, he⟩ | ⟨es', sub, he⟩
      · rw [he]; trivial
      · rw [he]; exact ho.2 q hq
      · rw [he]; exact ⟨ho.1, fun q hq => ho.2 q (sub.subset hq)⟩

private theorem EarlierRefs.path (h : EarlierRefs n st) (ha : act.2 < n) (p : RPlace Ty) :
    SelectionBelow n (concretize tc val st act p) := by
  rw [ov_conc_fold]
  exact Joins.fold_inv (SelectionBelow n) (h.root ha p.root) (fun _ ho s _ => h.step ho s)

end

/-! ## What an older frame can observe

The argument fold may install references into existing storage. It
cannot change any binding of an earlier activation. The activation
bound on captured selections lets us follow even a path that reads
through several bindings. -/

theorem RootBelow.outside {act : ActId} {r : Root} (hr : RootBelow act.2 r) :
    ∀ x, r ≠ .binding act x := by
  intro x hx
  subst r
  exact Nat.lt_irrefl _ hr

def KeepsHeldValid (n : Nat) (u : Store) (tr tr' : History) : Prop :=
  ∀ r, RootBelow n r → ∀ w ts, u.root? r = some w → w.targets = some ts →
    refValid tr r = true → refValid tr' r = true

private theorem earlier_not_ended {act : ActId} {u : Store} {r : Root}
    (hr : RootBelow act.2 r) : r ∉ u.activationRoots act := by
  intro hm
  obtain ⟨⟨q, w⟩, _, he⟩ := List.mem_filterMap.mp hm
  cases q with
  | binding a x =>
    by_cases ha : a = act
    · subst a
      exact RootBelow.outside hr x (by simpa using he.symm)
    · simp [ha] at he
  | _ => cases he

/-- Every reference an activation below `n` holds depends on key sets
rooted below it. -/
def KeysBelow (n : Nat) (store : Store) : Prop :=
  ∀ r v, RootBelow n r → store.root? r = some v → ∀ q ∈ v.selectors, RootBelow n q.root

/-- No reference of an activation below `n` selects a newer one, where each
reaches only its own activation and earlier ones of the same strand. -/
theorem EarlierRefs.of_accessible {t : Store} (refs : ∀ r v ts, (r, v) ∈ t.roots → v.targets = some ts →
      ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible a)) (n : Nat) :
    EarlierRefs n t := by
  rintro ⟨r, v⟩ hz below
  cases ht : v.targets with
  | none =>
    cases v with
    | owned => exact True.intro
    | ref => cases ht
    | range => cases ht
  | some ts =>
    obtain ⟨a, x, rfl, roots⟩ := refs r v ts hz ht
    have near : ∀ {q : Root}, ExitFacts.accessible a q → RootBelow n q := by
      intro q acc
      cases q with
      | binding b y => exact Nat.lt_of_le_of_lt acc.2 below
      | _ => trivial
    exact (selection_targets ht).mpr ⟨fun q hq => near (roots.1 q hq), fun b hb =>
      near (roots.2 b (by simp [Held.support, RefSupport.places, hb]))⟩

/-- In a row's store no reference of an activation below `n` selects a newer
one (`StackOrder.refsAfterRow`). -/
theorem earlierAfterRow [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {sid : StrandId}
    {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent} {ctl : Control P} (h : R.Reached m)
    (run : RunningFrame R.code R.env m sid st f) (res : R.result m st f = .ok t evs ctl) (n : Nat) :
    EarlierRefs n t :=
  .of_accessible (fun _ _ _ hv ht => StackOrder.refsAfterRow h run res hv ht) n

/-- Each activation's key sets are no newer than it, where its references
reach no newer one. -/
theorem KeysBelow.of_accessible {t : Store} (refs : ∀ r v ts, (r, v) ∈ t.roots → v.targets = some ts →
      ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible a)) (n : Nat) :
    KeysBelow n t := by
  intro r v below hv q hq
  cases ht : v.targets with
  | none => cases v <;> simp [Held.targets, Held.selectors] at ht hq
  | some ts =>
    obtain ⟨a, x, rfl, roots⟩ := refs r v ts (ov_root?_mem hv) ht
    have near := roots.2 q (List.mem_append_right _ hq)
    cases hr : q.root with
    | binding b y =>
      rw [hr] at near
      exact Nat.lt_of_le_of_lt near.2 below
    | _ => trivial

/-- A row's store keeps each activation's key sets no newer than it
(`StackOrder.refsAfterRow`). -/
theorem keysAfterRow [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {sid : StrandId}
    {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent} {ctl : Control P} (h : R.Reached m)
    (run : RunningFrame R.code R.env m sid st f) (res : R.result m st f = .ok t evs ctl) (n : Nat) :
    KeysBelow n t :=
  .of_accessible (fun _ _ _ hv ht => StackOrder.refsAfterRow h run res hv ht) n

/-- Ending the current activation cannot affect a reference still held
below it. The recorded base matters even if no element was selected. -/
theorem EarlierRefs.endValid {m : Machine P} {act : ActId}
    (h : EarlierRefs act.2 m.store) (keys : KeysBelow act.2 m.store) (record : m.record = true)
    (logged : ∀ r w ts, m.store.root? r = some w → w.targets = some ts →
      ∃ i, lastBind m.trace r = some (i, ts, w.support)) (s : StrandId) :
    KeepsHeldValid act.2 m.store m.trace (m.emit s (activationEnd m act)).trace := by
  intro r hr w ts hw ht hv
  obtain ⟨i, last⟩ := logged r w ts hw ht
  have below := (selection_targets ht).mp (h _ (ov_root?_mem hw) hr)
  have sub : ∀ x ∈ (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r),
      x ∈ m.store.activationRoots act := fun x hx => (List.mem_filter.mp hx).1
  unfold activationEnd
  generalize (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) = ends at sub ⊢
  have away (q : Place) (hq : RootBelow act.2 q.root) :
      ends.any (fun x => q.root == x) = false := by
    refine List.any_eq_false.mpr fun x hx => ?_
    have ne : q.root ≠ x := by
      intro eq
      subst x
      exact earlier_not_ended (act := act) hq (sub _ hx)
    simp [ne]
  have keep : ends.contains r = false := by
    cases he : ends.contains r with
    | false => rfl
    | true => exact False.elim (earlier_not_ended hr (sub _ (List.contains_iff_mem.mp he)))
  simp only [Machine.emit, record, ↓reduceIte]
  cases ends with
  | nil => simpa using hv
  | cons a roots =>
    have one (t : History) (e : Event) : t ++ [e].toArray = t.push e := by
      rw [history_cons]
      simp
    rw [List.map_cons, List.map_nil, one]
    apply Creation.valid_push last hv ⟨s, .scopeEnd (a :: roots), m.originOf s, false⟩
      (by simp [Creation.last_push])
    intro ev hit
    change some (.scopeEnd (a :: roots) : InvEv Place Root) = some ev at hit
    cases hit
    refine ⟨List.any_eq_false.mpr ?_, ?_, keep⟩
    · intro q hq ended
      exact Bool.false_ne_true ((away q (below.1 q hq)).symm.trans ended)
    · refine List.any_eq_false.mpr fun q hq ended => ?_
      have low : RootBelow act.2 q.root := by
        rcases List.mem_append.mp hq with hb | hk
        · exact below.2 q (by simpa [Held.support] using hb)
        · exact keys r w hr hw q hk
      exact Bool.false_ne_true ((away q low).symm.trans ended)

structure BelowView (n : Nat) (u v : Store) : Prop where
  root : ∀ r, RootBelow n r → v.root? r = u.root? r
  existsAt : ∀ p : Place, RootBelow n p.root → v.placeExists p = u.placeExists p
  members : ∀ a : ActId, a.2 < n → ∀ x w, (.binding a x, w) ∈ v.roots → (.binding a x, w) ∈ u.roots

namespace BelowView

variable {n : Nat} {u v : Store} {act : ActId}

theorem bind (u : Store) (fresh : ActId) (args : List (String × Held)) :
    BelowView fresh.2 u (bindArgs u fresh args) := by
  refine ⟨fun r hr => bindArgs_other u fresh args r (RootBelow.outside hr),
    fun _ hp => bindArgs_exists u fresh args (RootBelow.outside hp), ?_⟩
  intro a ha x w hm
  rcases bindArgs_roots u fresh args _ hm with h | ⟨y, z, _, he⟩
  · exact h
  · cases he
    exact False.elim (Nat.lt_irrefl _ ha)

theorem drop (u : Store) (act : ActId) : BelowView act.2 u (u.dropActivation act) := by
  have same (r : Root) (hr : RootBelow act.2 r) :
      (u.dropActivation act).root? r = u.root? r := by
    unfold Store.root? Store.dropActivation
    rw [own_find?_filter_of_keeps _ _ (by
      rintro ⟨s, w⟩ hs
      have he : s = r := beq_iff_eq.mp hs
      subst s
      cases r with
      | binding a x =>
        apply bne_iff_ne.mpr
        intro eq
        subst a
        exact Nat.lt_irrefl _ hr
      | _ => rfl)]
  refine ⟨same, ?_, fun _ _ _ _ hm => (List.mem_filter.mp hm).1⟩
  intro p hp
  have existsRoot : (u.dropActivation act).rootExists p.root = u.rootExists p.root := by
    cases he : p.root with
    | binding a x =>
      have hn : a ≠ act := by
        intro eq
        subst a
        exact RootBelow.outside hp x he
      change (u.acts.filter (· != act)).contains a = u.acts.contains a
      have sameAct : (u.acts.filter (· != act)).contains a = true ↔ u.acts.contains a = true := by
        rw [List.contains_iff_mem, List.mem_filter, List.contains_iff_mem]
        simp [hn]
      cases hv : (u.acts.filter (· != act)).contains a <;> cases hu : u.acts.contains a <;>
        rw [hv, hu] at sameAct <;> simp at sameAct ⊢
    | _ => rfl
  simp only [Store.placeExists, existsRoot, Store.holds, Store.get?, same p.root hp]

/-- Committing an owned result in the resuming activation leaves every
older root unchanged, including the prefixes used to test existence. -/
theorem commit (u : Store) (act : ActId) (name : String) (value : Owned) :
    BelowView act.2 u (u.setRoot (.binding act name) (some (.owned value))) := by
  refine ⟨fun _ hr => Store.root?_setRoot_other _ _ (RootBelow.outside hr name), ?_, ?_⟩
  · intro p hp
    have same := Store.root?_setRoot_other u (some (.owned value)) (RootBelow.outside hp name)
    have existsRoot : (u.setRoot (.binding act name) (some (.owned value))).rootExists p.root =
        u.rootExists p.root := by cases p.root <;> rfl
    simp only [Store.placeExists, existsRoot, Store.holds, Store.get?, same]
  · intro a ha x w hm
    rcases List.mem_cons.mp hm with he | old
    · have eq : Root.binding a x = .binding act name := congrArg Prod.fst he
      exact False.elim (RootBelow.outside (r := .binding a x) (act := act) ha name eq)
    exact (List.mem_filter.mp old).1

/-- Any pending sites removed at this step are outside the activations
under consideration. In particular a local result cannot fill a hole
in any value an older frame sees. -/
def Outside (n : Nat) (extra : List Place) : Prop :=
  ∀ d ∈ extra, ¬RootBelow n d.root

theorem noChange (n : Nat) : Outside n [] := by simp [Outside]

private theorem Outside.exempt {extra : List Place} (he : Outside n extra)
    {q : Place} (hq : RootBelow n q.root) (holes : List Place) :
    exemptUnder q (extra ++ holes) = exemptUnder q holes := by
  induction extra with
  | nil => rfl
  | cons d ds ih =>
    have ne : d.root ≠ q.root := by
      intro eq
      exact he d List.mem_cons_self (eq.symm ▸ hq)
    have hd : q.covers d = false := by simp [Place.covers, ne]
    have hq' : d.covers q = false := by simp [Place.covers, Ne.symm ne]
    rw [List.cons_append]
    exact Eq.trans (by simp [exemptUnder, hd, hq'])
      (ih fun z hz => he z (List.mem_cons_of_mem _ hz))

variable (h : BelowView n u v) (ha : act.2 < n) (hr : EarlierRefs n u)

include h

private theorem get {q : Place} (hq : RootBelow n q.root) :
    v.get? q = u.get? q := by
  simp only [Store.get?, h.root _ hq]

private theorem word {q : Place} (hq : RootBelow n q.root) (i : Nat) :
    wordAt v q i = wordAt u q i := by
  unfold wordAt
  rw [h.get (q := q.below [i]) hq]

/-- The type a place below the view has where the store lays it out. -/
private theorem typedAt_eq [DecidableEq Ty] {rt rt' : Root → Option Ty}
    (ht : ∀ r, RootBelow n r → rt' r = rt r)
    {d : Place} (hd : RootBelow n d.root) (tc : TypeCells Ty) (t : Ty) :
    typedAt tc v rt' t d = typedAt tc u rt t d := by
  obtain ⟨r, p⟩ := d
  have hg := h.get (q := ⟨r, []⟩) hd
  have hrt := ht r hd
  cases r <;> simp only [typedAt, typeUnder, hrt, hg]

/-- The declared types of the roots of a stack whose frames lie below the
view read the same bindings in both stores. -/
theorem rootTy_eq {R : Realized C P Ty} {frames : List (Frame P)}
    (hf : ∀ w ∈ frames, w.act.2 < n) (r : Root) :
    R.rootTy frames v r = R.rootTy frames u r := by
  cases r with
  | state o =>
    unfold Realized.rootTy stackRootTy
    show List.findSome? _ frames = List.findSome? _ frames
    apply findSome?_congr_mem
    intro w hw
    have e : ∀ x, v.root? (.binding w.act x) = u.root? (.binding w.act x) :=
      fun x => h.root _ (show RootBelow n (.binding w.act x) from hf w hw)
    simp only [e]
  | _ => rfl

/-- Below the view, walking to a slot's storage and reading its descriptor
use only the unchanged root. A newer binding has no declared type in the
waiting stack, so it fails the result check in both stores. The view reaches
the storage of the entry's caller. -/
theorem pendingPosition_frames [DecidableEq Ty] {R : Realized C P Ty} {frames : List (Frame P)} (some_ : frames ≠ [])
    (hf : ∀ w ∈ frames, w.act.2 < n) (d : Place) (t : Ty) :
    pendingPosition R.tc v (R.rootTy frames v) t d =
      pendingPosition R.tc u (R.rootTy frames u) t d := by
  obtain ⟨r, p⟩ := d
  by_cases hd : RootBelow n r
  · have same (q : Place) (hr : q.root = r) : v.get? q = u.get? q :=
      h.get (q := q) (hr.symm ▸ hd)
    have storage (path : Path) :
        RowEdit.storageAt R.tc v (R.rootTy frames v) ⟨r, path⟩ =
          RowEdit.storageAt R.tc u (R.rootTy frames u) ⟨r, path⟩ := by
      have walk (a : Ty) := RowEdit.route_eq (tc := R.tc) ⟨r, []⟩ a path same
      simp only [RowEdit.storageAt, RowEdit.addressTy, h.rootTy_eq (R := R) hf r, walk]
    have words (path : Path) : descriptor v ⟨r, path⟩ = descriptor u ⟨r, path⟩ := by
      simp only [descriptor, h.word (q := ⟨r, path⟩) hd]
    have last : lastPart v ⟨r, p⟩ = lastPart u ⟨r, p⟩ := by
      simp only [lastPart, same ⟨r, p.dropLast⟩ rfl]
    unfold pendingPosition
    rw [h.typedAt_eq (fun r' _ => h.rootTy_eq (R := R) hf r') (d := ⟨r, p⟩) hd R.tc t, last]
    unfold slotFilled
    split
    · simp only [storage, words]
    · rfl
  · cases r with
    | binding a x =>
      have hnone : ∀ s, R.rootTy frames s (.binding a x) = none := by
        intro s
        have hn : frames.find? (·.act == a) = none := by
          apply List.find?_eq_none.mpr
          intro w hw he
          exact hd (show a.2 < n by rw [← beq_iff_eq.mp he]; exact hf w hw)
        have none_ : R.nodeOf.callerTy (.binding a x) = none := by
          obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil frames some_
          have newer : a ≠ ([], 0) := fun eq =>
            hd (show a.2 < n by rw [eq]; exact Nat.zero_lt_of_lt (hf w hw))
          exact ite_eq_right newer
        simp [Realized.rootTy, stackRootTy, hn, none_]
      simp only [pendingPosition, typedAt, hnone, Bool.false_and]
    | _ => exact absurd trivial hd

include ha in
theorem binding (x : String) :
    v.root? (.binding act x) = u.root? (.binding act x) :=
  h.root _ ha

include ha in
private theorem rootSelection (r : SRoot) :
    rootSel v act r = rootSel u act r := by
  cases r <;> simp only [rootSel, h.binding ha]

include ha in
private theorem activation {r : Root} (hm : r ∈ v.activationRoots act) :
    ∃ x, r = .binding act x ∧ r ∈ u.activationRoots act := by
  obtain ⟨⟨r', w⟩, hw, he⟩ := List.mem_filterMap.mp hm
  cases r' with
  | binding a x =>
    by_cases eq : a = act
    · subst a
      refine ⟨x, ?_, List.mem_filterMap.mpr ⟨_, h.members act ha x w hw, he⟩⟩
      simpa using he.symm
    · simp [eq] at he
  | _ => cases he

include ha in
private theorem passed (hp : passedRefsOutside u act = true) :
    passedRefsOutside v act = true := by
  apply List.all_eq_true.mpr
  rintro ⟨r,w⟩ hw
  cases r with
  | binding a x =>
    by_cases eq : a = act
    · subst a
      exact List.all_eq_true.mp hp _ (h.members act ha x w hw)
    · simp [passedOutside, eq]
  | _ => rfl

variable [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}

private theorem step {sel : Option Sel} (hs : SelectionBelow n sel) (s : StepR Ty) :
    ovStep tc val v sel s = ovStep tc val u sel s := by
  cases sel with
  | none => rfl
  | some y =>
    rw [ov_step_some, ov_step_some]
    cases y with
    | elems => cases s <;> rfl
    | one q =>
      have hq : RootBelow n q.root := hs
      have hd : descriptor v q = descriptor u q := by simp only [descriptor, h.word hq]
      cases s <;> simp only [selStep, h.get hq, hd]

include hr in
private theorem steps {sel : Option Sel} (hs : SelectionBelow n sel) (ss : List (StepR Ty)) :
    ss.foldl (ovStep tc val v) sel = ss.foldl (ovStep tc val u) sel := by
  induction ss generalizing sel with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons, List.foldl_cons, h.step hs]
    exact ih (hr.step hs s)

include ha hr in
private theorem path (p : RPlace Ty) :
    concretize tc val v act p = concretize tc val u act p := by
  rw [ov_conc_fold, ov_conc_fold, h.rootSelection ha]
  exact h.steps hr (hr.root ha p.root) p.steps

include ha hr in
private theorem len (p : RPlace Ty) : lenOf tc val v act p = lenOf tc val u act p := by
  have ho := hr.path (tc := tc) (val := val) ha p
  unfold lenOf
  rw [h.path ha hr]
  cases he : concretize tc val u act p with
  | none => rfl
  | some sel =>
    cases sel with
    | elems => rfl
    | one q =>
      rw [he] at ho
      exact h.word (q := q) ho Layout.len

omit [DecidableEq Ty] in
private theorem stepShaped {sel : Sel} (hs : SelectionBelow n (some sel)) (s : StepR Ty) :
    sel.stepShaped tc val v s = sel.stepShaped tc val u s := by
  cases sel with
  | elems => cases s <;> rfl
  | one q =>
    have hq : RootBelow n q.root := hs
    have hd : descriptor v q = descriptor u q := by simp only [descriptor, h.word hq]
    cases s <;> simp only [Sel.stepShaped, Sel.lenShaped, h.get hq, hd]

include ha hr in
private theorem shaped (p : RPlace Ty) :
    shapedAlong tc val v act p = shapedAlong tc val u act p := by
  unfold shapedAlong
  congr 1
  funext n
  cases p.steps[n]? with
  | none => rfl
  | some s =>
    have ho := hr.path (tc := tc) (val := val) ha (p.take n)
    rw [h.path ha hr]
    cases hc : concretize tc val u act (p.take n) with
    | none => rfl
    | some sel =>
      rw [hc] at ho
      simp only [Option.all_some]
      exact h.stepShaped ho s

include ha hr in
private theorem pageBound (p : RPlace Ty) (t : Ty) (k : Nat) :
    (concretize tc val u act p).any (Sel.pageBound tc v t k) =
      (concretize tc val u act p).any (Sel.pageBound tc u t k) := by
  have ho := hr.path (tc := tc) (val := val) ha p
  cases hc : concretize tc val u act p with
  | none => rfl
  | some sel =>
    rw [hc] at ho
    cases sel with
    | elems => rfl
    | one q =>
      have hq : RootBelow n q.root := ho
      simp only [Option.any_some, Sel.pageBound, h.word hq]

include ha hr in
private theorem location (l : Loc Ty) (ts : List Place) (base : Option Place) :
    locHolds tc val v act l ts base = locHolds tc val u act l ts base := by
  have hc : concretizesB tc val v act l = concretizesB tc val u act l := by
    funext q
    cases l <;> simp only [concretizesB, h.path ha hr]
  have hb : l.boundedAt tc val v act = l.boundedAt tc val u act := by
    simp only [Loc.boundedAt, boundedIn, Query.holds, h.len ha hr, h.shaped ha hr, h.path ha hr,
      h.pageBound ha hr]
  unfold locHolds
  rw [hb]
  cases l <;> simp only [locSelects, hc, h.path ha hr]

variable {rt rt' : Root → Option Ty}
  (ht : ∀ r, RootBelow n r → rt' r = rt r)

omit [DecidableEq Ty] in
private theorem fit {extra : List Place} (he : Outside n extra)
    {q : Place} (hq : RootBelow n q.root) (tc : TypeCells Ty) (holes : List Place) (t : Ty) :
    holdsFitExcept tc v t q holes = holdsFitExcept tc u t q (extra ++ holes) := by
  simp only [holdsFitExcept, h.get hq, he.exempt hq]

omit [DecidableEq Ty] in
private theorem selected {extra : List Place} (he : Outside n extra)
    {sel : Option Sel} (hs : SelectionBelow n sel) (tc : TypeCells Ty)
    (holes : List Place) (t : Ty) :
    selFitsExcept tc v holes t sel = selFitsExcept tc u (extra ++ holes) t sel := by
  cases sel with
  | none => rfl
  | some y =>
    cases y with
    | one q => exact h.fit he (q := q) hs tc holes t
    | elems b es =>
      simp only [selFitsExcept]
      cases tc.rangeElem? t with
      | none => rfl
      | some e => exact own_all_congr (fun q hq => h.fit he (q := q) (hs.2 q hq) tc holes e)

include ht in
private theorem typed {q : Place} (hq : RootBelow n q.root) (tc : TypeCells Ty) (t : Ty) :
    typedAt tc v rt' t q = typedAt tc u rt t q := by
  have hg := h.get (q := ⟨q.root, []⟩) hq
  have eq := ht q.root hq
  unfold typedAt
  cases he : q.root <;> rw [he] at hg eq <;> simp only [eq, typeUnder, hg]

include ha hr ht in
private theorem bindingType (tc : TypeCells Ty) (t : Ty) (x : String) :
    bindingTyped tc v rt' act t x = bindingTyped tc u rt act t x := by
  simp only [bindingTyped, h.binding ha]
  cases hw : u.root? (.binding act x) with
  | none => rfl
  | some w =>
    have hs : SelectionBelow n w.sel? := hr _ (ov_root?_mem hw) ha
    cases w with
    | owned => rfl
    | ref q => exact h.typed ht (q := q) hs tc t
    | range b es =>
      cases tc.elem t with
      | none => rfl
      | some e => exact own_all_congr (fun q hq => h.typed ht (q := q) (hs.2 q hq) tc e)

omit [DecidableEq Ty] in
private theorem keysLive (hk : KeysBelow n u) {r : Root} (below : RootBelow n r) {w : Held}
    (hw : u.root? r = some w) : selectorRootsLive v w = selectorRootsLive u w :=
  own_all_congr fun q hq => by rw [h.get (hk r w below hw q hq)]

include ha hr ht in
private theorem bindingWords (tc : TypeCells Ty) (t : Ty) (x : String) :
    bindingWord tc v rt' act t x = bindingWord tc u rt act t x := by
  refine bindingWord_congr (h.binding ha x) fun p ks hw => ?_
  have hs : SelectionBelow n (Held.ref p ks).sel? := hr _ (ov_root?_mem hw) ha
  exact ⟨ht p.root hs, h.get (q := ⟨p.root, []⟩) hs⟩

include ha hr in
omit [DecidableEq Ty] in
private theorem fits (hk : KeysBelow n u) {extra : List Place} (outside : Outside n extra)
    {b : Body Ty} {a : AState Ty} {holes : List Place}
    (hf : fitsIn tc u b act (extra ++ holes) a = true) : fitsIn tc v b act holes a = true := by
  have same (x : String) := h.fit outside (q := Place.binding act x) ha tc holes
  have entry (x : String) (t : Ty) :
      selFitsExcept tc v holes t (rootSel v act (.refParam x)) =
        selFitsExcept tc u (extra ++ holes) t (rootSel u act (.refParam x)) := by
    rw [h.rootSelection ha]
    exact h.selected outside (hr.root ha _) tc holes t
  simp only [fitsIn, temporariesFit, Bool.and_eq_true] at hf ⊢
  refine ⟨⟨?_, ?_⟩, List.all_eq_true.mpr ?_⟩
  · simpa only [liveFit, same] using hf.1.1
  · simpa only [entryTargetsFit, entry] using hf.1.2
  · intro r hm
    obtain ⟨x, rfl, hx⟩ := h.activation ha hm
    have before := List.all_eq_true.mp hf.2 _ hx
    simp only [h.binding ha]
    cases hw : u.root? (.binding act x) with
    | none => simpa only [hw] using before
    | some w =>
      have hs : SelectionBelow n w.sel? := hr _ (ov_root?_mem hw) ha
      have he := h.selected outside hs tc holes
      have hl := h.keysLive hk (r := .binding act x) ha hw
      rw [hw] at before
      cases hi : (List.range b.params.length).find? (tempName "arg" · == x) with
      | none => simpa only [hi] using before
      | some i =>
        cases w with
        | owned _ => simpa only [hi, same] using before
        | ref _ | range _ _ => simpa only [hi, he, hl] using before

include ha in
omit [DecidableEq Ty] in
private theorem owners {extra : List Place} {b : Body Ty} {a : AState Ty} {holes releasing : List Place}
    (ho : ownersLive u b act (extra ++ holes) releasing a = true) :
    ownersLive v b act holes releasing a = true := by
  simp only [ownersLive, Bool.and_eq_true, List.all_eq_true] at ho ⊢
  constructor
  · intro r hm
    obtain ⟨x, rfl, hx⟩ := h.activation ha hm
    simpa only [h.binding ha] using ho.1 _ hx
  · intro q hq
    have before := ho.2 q (List.mem_append.mpr (.inr hq))
    cases he : q.root with
    | binding a x =>
      by_cases eq : a = act
      · subst a
        have hb : RootBelow n q.root := by rw [he]; exact ha
        rw [he] at before
        simpa only [h.get hb] using before
      · simp [eq]
    | _ => rfl

include ha hr ht in
theorem frame (hk : KeysBelow n u) {extra : List Place} (outside : Outside n extra)
    {b : Body Ty} {a : AState Ty} {holes releasing : List Place}
    {tr tr' : History} (hv : KeepsHeldValid n u tr tr')
    (hw : rangesWellFormed v = true)
    (hag : frameAgrees tc val u tr rt b act (extra ++ holes) releasing a = true) :
    frameAgrees tc val v tr' rt' b act holes releasing a = true := by
  have old := hag
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at old ⊢
  obtain ⟨⟨⟨hf, ho⟩, ⟨⟨hap, hty⟩, hp, _⟩⟩, _⟩ := old
  refine ⟨⟨⟨h.fits ha hr hk outside hf, h.owners ha (extra := extra) ho⟩, ⟨⟨?_, ?_⟩, h.passed ha hp, hw⟩⟩,
    List.all_eq_true.mpr ?_⟩
  · simpa only [rowsApartHeld, h.binding ha] using hap
  · simpa only [refsTyped, entriesTyped, holderTyped, argTyped, h.bindingType ha hr ht,
      h.bindingWords ha hr ht] using hty
  · intro g hg
    cases hi : g.invalid with
    | some => rfl
    | none =>
      obtain ⟨w, ts, hx, hts, hl, he, ht0, hfit⟩ := holder_of_frameAgrees hag hg hi
      have hs : SelectionBelow n w.sel? := hr _ (ov_root?_mem hx) ha
      have targets := (selection_targets hts).mp hs
      have he' : ts.all v.placeExists = true := by
        apply List.all_eq_true.mpr
        intro q hq
        rw [h.existsAt q (targets.1 q hq)]
        exact List.all_eq_true.mp he q hq
      have hf' : heldFits tc v holes b g.name w = true := by
        simpa only [heldFits, h.selected outside hs tc holes,
          h.keysLive hk (r := .binding act g.name) ha hx] using hfit
      simp only [Option.isSome_none, Bool.false_or, h.binding ha, hx, hts,
        h.location ha hr, hl, he', hv (.binding act g.name) ha w ts hx hts ht0, hf', Bool.true_and]

include ha in
omit [DecidableEq Ty] in
theorem writes (b : Body Ty) :
    writeEntryPlaces v b act = writeEntryPlaces u b act := by
  simp only [writeEntryPlaces, h.binding ha]

include ha in
theorem prepared (hp : noPreparedRefs u act = true) : noPreparedRefs v act = true := by
  unfold noPreparedRefs at hp ⊢
  apply List.all_eq_true.mpr
  rintro ⟨r, w⟩ hw
  cases r with
  | binding a x =>
    by_cases eq : a = act
    · subst a
      exact List.all_eq_true.mp hp _ (h.members act ha x w hw)
    · simp [eq]
  | _ => rfl

include ha in
theorem waits {above : ActId}
    (hab : ∀ b : Body Ty, writeEntryPlaces v b above = writeEntryPlaces u b above)
    {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j fa : Nat} {dests : List Place}
    (hw : waitsHeld tc prog pr u fn j act fa above dests = true) :
    waitsHeld tc prog pr v fn j act fa above dests = true := by
  cases hf : prog[fn]? <;> cases hg : prog[fa]? <;>
    simp only [waitsHeld, hf, hg, Bool.and_eq_true] at hw ⊢ <;> try contradiction
  refine ⟨⟨hw.1.1, h.prepared ha hw.1.2⟩, ?_⟩
  simpa only [waitingRefs, h.writes ha, hab, h.binding ha] using hw.2

end BelowView

/-! ## The call saved below each frame

Several nodes may have the same successor. Remember the actual calling
row, its destination and its resume point. Execution can change the
callee's current point while preserving its function, including on a
self transfer. No agreement hypothesis about that earlier row is needed.
The fact is an instance of the induction over a run in `FrameSteps.lean`, so
it holds of the frames of every strand. -/

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m N : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {u v : Store} {t t' : History} {es : List RowEvent}

/-- The row that called a frame saves the frame's destinations and the point
where the frame below it waits. Each reference an entry binding of that
caller holds is as `entries` says, from the store where that row started. A
strand's first frame saves nothing, and of what its function may write
through a reference `first` holds. -/
private def CalledBy (R : Realized C P Ty) (entries : Store → ActId → Prop) (first : Prop) (fn : Option Nat)
    (dests : List Place) : List (Frame P) → Prop
  | [] => dests = [] ∧ first
  | g :: _ =>
    ∃ m s st f store evs entry args,
      R.Reached m ∧ RunningFrame R.code R.env m s st f ∧ f.act = g.act ∧
      R.result m st f = .ok store evs (.call entry args dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = fn ∧ entries m.store g.act

/-- Each reference an entry binding of `a` holds, with its last record, is one
the binding held in `s`. -/
private def EntriesRecorded (u : Store) (t : History) (s : Store) (a : ActId) : Prop :=
  ∀ x k ts support r, lastBind t (.binding a (entryName x)) = some (k, ts, support) →
    ExitHistory.RootPoints u a (entryName x) r →
    ∃ w, s.root? (.binding a (entryName x)) = some w ∧ w.targets = some ts ∧ w.support = support

private theorem CalledBy.mono {p q : Store → ActId → Prop} {k l : Prop} {fn : Option Nat} {dests : List Place}
    {rest : List (Frame P)} (h : CalledBy R p k fn dests rest) (weaken : ∀ g ∈ rest, ∀ s, p s g.act → q s g.act)
    (first : rest = [] → k → l) : CalledBy R q l fn dests rest := by
  cases rest with
  | nil => exact ⟨h.1, first rfl h.2⟩
  | cons g gs =>
    obtain ⟨m, s, st, f, store, evs, entry, args, reach, run, act, res, callee, entries⟩ := h
    exact ⟨m, s, st, f, store, evs, entry, args, reach, run, act, res, callee,
      weaken g List.mem_cons_self _ entries⟩

private theorem EntriesRecorded.keep {s : Store} {a : ActId} (h : EntriesRecorded u t s a)
    (hk : FrameSteps.Holds u t v t' a) : EntriesRecorded v t' s a := by
  intro x k ts support r last points
  obtain ⟨selects, quiet⟩ := hk
  exact h x k ts support r ((quiet _).symm.trans last) (selects _ _ points)

omit [Code C P] [DecidableEq Ty] in
private theorem held_eq {v w : Held} {ts : List Place} (hv : v.targets = some ts) (hw : w.targets = some ts)
    (same : v.support = w.support) : v = w := by
  cases v <;> cases w <;> simp_all [Held.targets, Held.support, Held.base, Held.selectors]
  exact List.singleton_inj.mp (hv.trans hw.symm)

/-! ### What a strand's first frame may write

A function a start names takes only values, so its row has no entry. The
entry's function may write through a reference, and what it is passed reaches
its caller's bindings only: its row writes no named constant
(`EntryArguments.constants`), and no reference of a start reaches a state
(`EntryStart.admits`). A self transfer passes the next activation nothing
wider. -/

/-- The bindings whose references an entry of the row is read from: the
parameter's entry target and its argument temporary. -/
private def writeNames (b : Body Ty) (e : RowEntry) : List String :=
  entryName e.path.param :: ((b.params.findIdx? (·.1 == e.path.param)).map (tempName "arg")).toList

omit [DecidableEq Ty] in
private theorem writeEntry_held {b : Body Ty} {a : ActId} {q : Place} (hq : q ∈ writeEntryPlaces u b a) :
    ∃ e ∈ b.row, e.cat = .writes ∧ ∃ n ∈ writeNames b e, ∃ w, u.root? (.binding a n) = some w ∧
      q ∈ heldRowPlaces e.path (some w) := by
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hq
  by_cases hw : e.cat = .writes
  · simp only [hw, beq_self_eq_true, ↓reduceIte] at hm
    obtain ⟨n, hn, hp⟩ := List.mem_flatMap.mp hm
    refine ⟨e, he, hw, n, hn, ?_⟩
    cases get : u.root? (.binding a n) with
    | none =>
      rw [get] at hp
      simp at hp
    | some w =>
      rw [get] at hp
      exact ⟨w, rfl, hp⟩
  · simp [hw] at hm

/-- The place lies in a binding of the entry's caller, and `a` is an
activation of the root context. -/
private def Lent (R : Realized C P Ty) (a : ActId) (q : Place) : Prop :=
  a.1 = [] ∧ ∃ x, q.root = .binding ([], 0) x ∧ CallerAct R ([], 0)

/-- Binding `n` of activation `a` holds a reference, and `w` is the one its
last record names. -/
private def LastRef (u : Store) (t : History) (a : ActId) (n : String) (w : Held) : Prop :=
  (∃ k ts, lastBind t (.binding a n) = some (k, ts, w.support) ∧ w.targets = some ts) ∧
    ∃ r, ExitHistory.RootPoints u a n r

private theorem LastRef.back {a : ActId} {n : String} {w : Held} (hk : FrameSteps.Holds u t v t' a)
    (h : LastRef v t' a n w) : LastRef u t a n w := by
  obtain ⟨⟨k, ts, last, targets⟩, r, points⟩ := h
  exact ⟨⟨k, ts, (hk.2 n).symm.trans last, targets⟩, r, hk.1 n r points⟩

private theorem LastRef.held (logged : ExitHistory.Logged u t) {a : ActId} {n : String} {w : Held}
    (h : LastRef u t a n w) : u.root? (.binding a n) = some w := by
  obtain ⟨⟨k, ts, last, targets⟩, r, w', ts', get, targets', _⟩ := h
  obtain ⟨_, _, last', _⟩ := logged _ w' ts' get targets'
  rw [last] at last'
  simp only [Option.some.injEq, Prod.mk.injEq] at last'
  obtain ⟨_, rfl, support⟩ := last'
  rw [held_eq targets targets' support]
  exact get

private theorem lastRef_of (logged : ExitHistory.Logged u t) {a : ActId} {n : String} {w : Held} {path : RowPath}
    {q : Place} (get : u.root? (.binding a n) = some w) (hq : q ∈ heldRowPlaces path (some w)) :
    LastRef u t a n w := by
  obtain ⟨x, hx, _⟩ := heldRowPlaces_target hq
  cases targets : w.targets with
  | none => simp [targets] at hx
  | some ts =>
    obtain ⟨k, _, last, _⟩ := logged _ w ts get targets
    exact ⟨⟨k, ts, last, targets⟩, x.root, w, ts, get, targets, .inl (.inl ⟨x, by simpa [targets] using hx, rfl⟩)⟩

/-- Each place the row of function `fn` may write in activation `a` is one of
the entry's caller. -/
private def WritesLent (R : Realized C P Ty) (u : Store) (a : ActId) (fn : Option Nat) : Prop :=
  ∀ i b, fn = some i → R.prog[i]? = some b → ∀ q ∈ writeEntryPlaces u b a, Lent R a q

/-- The same, read from the records of the references. -/
private def WritesRecorded (R : Realized C P Ty) (u : Store) (t : History) (a : ActId) (fn : Option Nat) : Prop :=
  ∀ i b, fn = some i → R.prog[i]? = some b → ∀ e ∈ b.row, e.cat = .writes → ∀ n ∈ writeNames b e,
    ∀ w, LastRef u t a n w → ∀ q ∈ heldRowPlaces e.path (some w), Lent R a q

omit [DecidableEq Ty] in
private theorem WritesRecorded.keep {a : ActId} {fn : Option Nat} (h : WritesRecorded R u t a fn)
    (hk : FrameSteps.Holds u t v t' a) : WritesRecorded R v t' a fn :=
  fun i b eq body e he hw n hn w bound => h i b eq body e he hw n hn w (bound.back hk)

omit [DecidableEq Ty] in
private theorem WritesRecorded.lent (logged : ExitHistory.Logged u t) {a : ActId} {fn : Option Nat}
    (h : WritesRecorded R u t a fn) : WritesLent R u a fn := by
  intro i b eq body q hq
  obtain ⟨e, he, hw, n, hn, w, get, places⟩ := writeEntry_held hq
  exact h i b eq body e he hw n hn w (lastRef_of logged get places) q places

omit [DecidableEq Ty] in
private theorem WritesLent.recorded (logged : ExitHistory.Logged u t) {a : ActId} {fn : Option Nat}
    (h : WritesLent R u a fn) : WritesRecorded R u t a fn := by
  intro i b eq body e he hw n hn w bound q hq
  refine h i b eq body q (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
  simp only [hw, beq_self_eq_true, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨n, hn, by rw [bound.held logged]; exact hq⟩

/-- What the calls of a run keep of a frame in activation `a`, of function
`fn`, over the frames `rest`. -/
private def Saved (R : Realized C P Ty) (u : Store) (t : History) (a : ActId) (fn : Option Nat)
    (dests : List Place) (rest : List (Frame P)) : Prop :=
  CalledBy R (EntriesRecorded u t) (WritesRecorded R u t a fn) fn dests rest

private theorem Saved.keep {a : ActId} {fn : Option Nat} {dests : List Place} {rest : List (Frame P)}
    (h : Saved R u t a fn dests rest) (own : FrameSteps.Holds u t v t' a)
    (hk : ∀ g ∈ rest, FrameSteps.Holds u t v t' g.act) : Saved R v t' a fn dests rest :=
  CalledBy.mono h (fun g hg _ old => old.keep (hk g hg)) fun _ old => old.keep own

/-- The last record of a binding that holds a reference is that reference's. -/
private theorem EntriesRecorded.held (logged : ExitHistory.Logged u t) {s : Store} {a : ActId}
    (h : EntriesRecorded u t s a) : CallScope.EntriesFrom s u a := by
  intro x w ts hr ht
  obtain ⟨k, _, last, _⟩ := logged _ w ts hr ht
  obtain ⟨r, selects⟩ : ∃ r, ExitHistory.Selects ts w.base r := by
    cases w with
    | owned => cases ht
    | ref q =>
      cases ht
      exact ⟨q.root, .inl ⟨q, List.mem_singleton_self q, rfl⟩⟩
    | range b => exact ⟨b.root, .inr ⟨b, rfl, rfl⟩⟩
  obtain ⟨w', hw', targets, support⟩ := h x k ts w.support r last ⟨w, ts, hr, ht, .inl selects⟩
  rw [held_eq ht targets support.symm]
  exact hw'

/-- A row goes on in its function. -/
private theorem row_stays {ctl : Control P} (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl) :
    ∃ fn j, ∃ node : Node Ty, R.nodeOf f.point = some (fn, j) ∧ Strands.ControlStays R.nodeOf fn node ctl := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, _, hn, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  refine ⟨fn, j, node, point,
    Strands.controlMatches_stays (cx := ctxAt R.tc (R.pr fn) b j) hn ?_ acts.2⟩
  intro g k last
  have typed := (callsTyped_at reach.1.2.2.2.1 body (List.mem_of_getElem? hn) (Ev.mem_of_getLast? last)).1
  simp only [evTyped, Bool.and_eq_true, beq_iff_eq] at typed
  exact typed.1

private theorem called_lands {h : List ObjId} {callers : List (Frame P)} {ctl : Control P} {fn j : Nat}
    {node : Node Ty} (point : R.nodeOf f.point = some (fn, j))
    (stays : Strands.ControlStays R.nodeOf fn node ctl)
    (base : Saved R u t f.act ((R.nodeOf f.point).map Prod.fst) f.dests callers) :
    FrameSteps.Lands
      (fun u t _ g rest => Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest)
      (fun u t _ g rest => Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest)
      u t h f callers ctl := by
  have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) →
      Saved R u t f.act ((R.nodeOf n).map Prod.fst) f.dests callers := by
    rintro n ⟨k, hk⟩
    rw [point] at base
    rw [hk]
    exact base
  cases ctl
  case goto n => exact go n stays
  case scopeExit n => exact go n stays
  case call n => exact go n stays.2
  case ret => exact True.intro
  case create kind walk value dest n =>
    cases kind
    · exact go n stays
    all_goals exact stays.elim
  case start n _ => exact go n stays
  case join n =>
    obtain ⟨k, hk, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case joinOne n =>
    obtain ⟨k, hk, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case share n => exact go n stays
  case atomicBegin n =>
    obtain ⟨⟨k, hk, _⟩, _⟩ := stays
    exact ⟨go n ⟨k, hk⟩, base⟩
  case atomicEnd n => exact go n stays
  all_goals exact stays.elim

/-- A call leaves the caller's entry bindings with the references its row
started with. -/
private theorem call_entries_recorded {entry n : P} {args : List (String × Held)} {dests : List Place}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es (.call entry args dests n)) (after : R.Reached N)
    (store : N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args) :
    EntriesRecorded N.store N.trace m.store f.act := by
  rintro x k ts support r last ⟨w, us, get, ht, _⟩
  obtain ⟨_, _, last', _⟩ := ExitHistory.recordedAt after _ w us get ht
  rw [last] at last'
  simp only [Option.some.injEq, Prod.mk.injEq] at last'
  obtain ⟨_, rfl, rfl⟩ := last'
  have ne : f.act ≠ (f.origin, (m.counts f.origin).acts) := by
    intro eq
    have lt := (StateRuns.top_frame reach run).2.2
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  refine ⟨w, ?_, ht, rfl⟩
  rw [store] at get
  exact CallScope.EntriesFrom.calls reach run res x w _ (CallScope.EntriesFrom.bind ne args x w _ get ht) ht

/-- The function a start names takes only values [WAIT-2]. -/
private theorem start_values {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es (.start entry args dest n walk)) :
    ∀ i b, (R.nodeOf entry).map Prod.fst = some i → R.prog[i]? = some b →
      ∀ x ty, (x, ty, BindMode.ref) ∉ b.params := by
  obtain ⟨fn, j, _, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b₀, body, _, hn, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  unfold controlMatches at control
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b₀ j) a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  simp only [Bool.and_eq_true] at control
  have last := control.2
  split at last
  · rename_i callee _ _ he
    simp only [Bool.and_eq_true] at last
    intro i b eq found x ty mem
    rw [beq_iff_eq.mp last.1.1.1] at eq
    obtain rfl : callee = i := Option.some.inj eq
    have typed := typed_last_event reach.1.2.2.2.1 body hn he
    simp only [evTyped, found, Bool.and_eq_true] at typed
    have own := List.all_eq_true.mp typed.1.2 _ mem
    have ne : (BindMode.ref == BindMode.own) = false := by decide
    exact Bool.false_ne_true (ne.symm.trans own)
  · cases last

/-- What the entry is passed reaches, of what its row may write, bindings of
its caller only. -/
private theorem start_lent (reach : R.Reached (Machine.start R.code)) :
    WritesLent R (Machine.start R.code : Machine P).store (Code.entryStart (P := P) R.code).act
      ((R.nodeOf (Code.entry R.code)).map Prod.fst) := by
  intro i b eq body q hq
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
  rw [point] at eq
  obtain rfl : 0 = i := Option.some.inj eq
  have real := StartState.realized reach.1
  obtain ⟨_, _, _, _, _, w, get, places⟩ := writeEntry_held hq
  obtain ⟨x, hx, rfl⟩ := heldRowPlaces_target places
  cases targets : w.targets with
  | none => simp [targets] at hx
  | some ts =>
    have hx : x ∈ ts := by simpa [targets] using hx
    have admits := (StartState.reference get targets).2.2 x (.inl hx)
    cases root : x.root with
    | binding a y =>
      rw [root] at admits
      obtain ⟨rfl, mem⟩ : a = ([], 0) ∧
          y ∈ (Code.entryStart (P := P) R.code).caller.map (fun z : String × Owned => z.1) := admits
      refine ⟨EntryStart.act_fst _, y, root, rfl, fun none_ => ?_⟩
      rw [none_] at mem
      simp at mem
    | constant c => exact ((real.args b body).constants _ hq c root).elim
    | frozen o =>
      rw [root] at admits
      obtain ⟨i, z, _, found, kind⟩ : ∃ i z, o = (([], i) : ObjId) ∧
        (Code.entryStart (P := P) R.code).objects[i]? = some z ∧ z.kind = .frozen := admits
      rw [(real.objects i z found).1] at kind
      cases kind
    | state o =>
      rw [root] at admits
      exact False.elim admits
    | word o =>
      rw [root] at admits
      exact False.elim admits

/-- A row writes, through the references its frame is left with, no more than
it might before (`above_narrow`). -/
private theorem row_lent {ctl : Control P} (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (h : WritesLent R m.store f.act ((R.nodeOf f.point).map Prod.fst)) :
    WritesLent R u f.act ((R.nodeOf f.point).map Prod.fst) := by
  intro i b eq body q hq
  have top : f ∈ st.frames := by
    obtain ⟨_, _, _, _, _, callers, stack⟩ := run
    rw [stack]
    exact List.mem_cons_self
  cases point : R.nodeOf f.point with
  | none => simp [point] at eq
  | some place =>
    obtain ⟨fn, j⟩ := place
    have same : fn = i := by simpa [point] using eq
    subst same
    obtain ⟨p, hp, cover⟩ := WaitingKept.above_narrow .whole reach run res top point body q hq
    obtain ⟨id, x, root, lent⟩ := h fn b eq body p hp
    exact ⟨id, x, (ov_covers_iff.mp cover).1.trans root, lent⟩

/-- The saved call as a fact of the induction over a run. -/
private def callTracking (R : Realized C P Ty) : FrameSteps.Tracking R R.facts where
  At u t _ g rest := CalledBy R (EntriesRecorded u t) ((R.nodeOf g.point).map Prod.fst) g.dests rest
  Wait u t _ g rest := CalledBy R (EntriesRecorded u t) ((R.nodeOf g.point).map Prod.fst) g.dests rest
  Closed _ := True
  keep hk _ k := Saved.keep k (hk _ List.mem_cons_self) fun x hx => hk x (List.mem_cons_of_mem _ hx)
  keepWait hk k := Saved.keep k (hk _ List.mem_cons_self) fun x hx => hk x (List.mem_cons_of_mem _ hx)
  children _ k := k
  childrenWait _ k := k
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := ⟨rfl, (start_lent reach).recorded (ExitHistory.recordedAt reach)⟩
  landing := @fun m s st f _ u es _ reach run stack res _ input => by
    obtain ⟨_, _, _, point, stays⟩ := row_stays reach run res
    refine called_lands point stays (CalledBy.mono input (fun g hg _ old => old.keep
      (FrameSteps.row_holds reach run res _ ?_)) fun _ old => ?_)
    · have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
      rw [stack] at order
      have lt := ((List.pairwise_cons.mp order).1 g hg).2
      exact fun eq => Nat.ne_of_lt lt (congrArg Prod.snd eq)
    · exact (row_lent reach run res (old.lent (ExitHistory.recordedAt reach))).recorded
        (ExitHistory.recordedAfter reach run res)
  call := @fun m s st f _ u es entry _ args _ _ reach run _ res _ after store _ => by
    have kept := call_entries_recorded reach run res after store
    exact ⟨m, s, st, f, u, es, entry, args, reach, run, rfl, res, rfl, kept⟩
  start := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ reach run _ res _ _ _ _ => by
    refine ⟨rfl, fun i b eq body e he _ => ?_⟩
    have rows : rowsOnRefParams R.prog = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reach.1.2.1).2).1
    obtain ⟨t, ht⟩ := rowParameter rows (List.mem_of_getElem? body) he
    exact (start_values reach run res i b eq body _ t ht).elim

/-- The saved call of each frame, with the caller's entry references read in
the store `now`, and what a first frame may write there. -/
private def Calls (R : Realized C P Ty) (now : Store) : List (Frame P) → Prop
  | [] => True
  | f :: fs => CalledBy R (fun s a => CallScope.EntriesFrom s now a)
        (WritesLent R now f.act ((R.nodeOf f.point).map Prod.fst)) ((R.nodeOf f.point).map Prod.fst) f.dests fs ∧
      Calls R now fs

private theorem calls_running (logged : ExitHistory.Logged u t) {h : List ObjId} {fs : List (Frame P)}
    (k : FrameSteps.Stack (callTracking R) u t h s fs) : Calls R u fs := by
  induction fs with
  | nil => exact True.intro
  | cons g rest ih =>
    simp only [FrameSteps.Stack] at k
    have saved : Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest := k.1.2.2
    exact ⟨CalledBy.mono saved (fun _ _ _ old => old.held logged) fun _ old => old.lent logged, ih k.2⟩

private theorem calls_waiting (logged : ExitHistory.Logged u t) {h h' : List ObjId} {p : P}
    {fs : List (Frame P)} (k : FrameSteps.Stack (callTracking R) u t h s (FrameSteps.resume p fs))
    (top : FrameSteps.WaitTop (callTracking R) u t h' fs) : Calls R u fs := by
  cases fs with
  | nil => exact True.intro
  | cons g rest =>
    simp only [FrameSteps.resume, FrameSteps.Stack] at k
    have saved : Saved R u t g.act ((R.nodeOf g.point).map Prod.fst) g.dests rest := top
    exact ⟨CalledBy.mono saved (fun _ _ _ old => old.held logged) fun _ old => old.lent logged,
      calls_running logged k.2⟩

private theorem reached_calls (h : R.Reached m) (live : m.ended = none) (mem : st ∈ m.strands) :
    Calls R m.store st.frames := by
  have logged := ExitHistory.recordedAt h
  have ready := FrameSteps.ready (callTracking R) h live mem
  unfold FrameSteps.Ready at ready
  cases mode : st.mode with
  | run =>
    simp only [mode] at ready
    exact calls_running logged ready
  | joining ids cells p =>
    simp only [mode] at ready
    exact calls_waiting logged ready.2.1 ready.2.2
  | atomic o hd seen p =>
    simp only [mode] at ready
    exact calls_waiting logged ready.2.1 ready.2.2
  | host => simp only [mode] at ready

/-- The frames of a strand, each newer than every caller, with the call that
began it: its destinations and the point where its caller waits come from one
execution of the caller's row, and each reference an entry binding of the
caller holds in `now` was there when that row started. What the function of
its first frame may write through a reference lies in the storage of the
entry's caller. -/
def StackBelow (R : Realized C P Ty) (now : Store) : Nat → List (Frame P) → Prop
  | _, [] => True
  | n, f :: fs => f.origin = f.act.1 ∧ f.act.2 < n ∧
    CalledBy R (fun s a => CallScope.EntriesFrom s now a)
      (WritesLent R now f.act ((R.nodeOf f.point).map Prod.fst)) ((R.nodeOf f.point).map Prod.fst) f.dests fs ∧
    StackBelow R now f.act.2 fs

theorem StackBelow.lt {now : Store} {n : Nat} {fs : List (Frame P)} (h : StackBelow R now n fs) :
    ∀ f ∈ fs, f.act.2 < n := by
  induction fs generalizing n with
  | nil => simp
  | cons g gs ih =>
    rw [StackBelow] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.2.1
    · exact Nat.lt_trans (ih h.2.2.2 f hf) h.2.1

private theorem stackBelow {now : Store} {fs : List (Frame P)} : ∀ {n : Nat},
    fs.Pairwise (fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2) → (∀ g ∈ fs, g.origin = g.act.1) →
    (∀ g ∈ fs, g.act.2 < n) → Calls R now fs → StackBelow R now n fs := by
  induction fs with
  | nil => exact fun _ _ _ _ => True.intro
  | cons f fs ih =>
    intro n order origins bound calls
    obtain ⟨below, order⟩ := List.pairwise_cons.mp order
    rw [StackBelow]
    exact ⟨origins f List.mem_cons_self, bound f List.mem_cons_self, calls.1,
      ih order (fun g hg => origins g (List.mem_cons_of_mem _ hg)) (fun g hg => (below g hg).2) calls.2⟩

/-- Each strand of a machine a realized run reaches keeps the calls that began
its frames, in every program. -/
theorem Realized.ReachedWith.stack (h : R.ReachedWith R.facts m) (live : m.ended = none) (hs : m.strand? s = some st) :
    StackBelow R m.store (m.counts st.id).acts st.frames := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  refine stackBelow (StackOrder.activationOrder h mem) (StackOrder.frameOrigin h mem) (fun g hg => ?_)
    (reached_calls h live mem)
  rw [← ExitHistory.frame_ids h live mem g hg]
  exact StackOrder.counted h mem hg

end

private theorem claims_state (as : List Access) (m : Machine P) :
    (m.noteClaims as).store = m.store ∧ (m.noteClaims as).origins = m.origins := by
  induction as generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    split <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem afterRow_state (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).store = store ∧
    (m.afterRow s store evs).origins = m.origins ∧
    (m.afterRow s store evs).strands = m.strands := by
  unfold Machine.afterRow
  rw [(claims_state _ _).1, (claims_state _ _).2, Machine.noteClaims_strands]
  unfold Machine.emit
  split <;> exact ⟨rfl, rfl, rfl⟩

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

/-- The activations of a stack's frames decrease. -/
private theorem StackBelow.order : ∀ {now : Store} {n : Nat} {frames : List (Frame P)}, StackBelow R now n frames →
    frames.Pairwise (fun f g => g.act.2 < f.act.2)
  | _, _, [], _ => .nil
  | _, _, _ :: _, stack => by
    rw [StackBelow] at stack
    exact List.pairwise_cons.mpr ⟨StackBelow.lt stack.2.2.2, StackBelow.order stack.2.2.2⟩

/-- A strand's first frame returns to no place, and each place its row may
write lies in the storage of the entry's caller. -/
private theorem StackBelow.first {n : Nat} {above : Frame P} (stack : StackBelow R m.store n [above])
    {fa ja : Nat} {ba : Body Ty} (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    above.dests = [] ∧ ∀ q ∈ writeEntryPlaces m.store ba above.act, Lent R above.act q := by
  rw [StackBelow] at stack
  obtain ⟨_, _, saved, _⟩ := stack
  obtain ⟨none_, lent⟩ := saved
  exact ⟨none_, lent fa ba (by rw [point]; rfl) body⟩

omit [Code C P] [DecidableEq Ty] in
theorem overlaps_of_covers {a b c : Place} (ha : a.covers c = true) (hb : b.covers c = true) :
    a.overlaps b = true := by
  obtain ⟨ra, pa⟩ := ov_covers_iff.mp ha
  obtain ⟨rb, pb⟩ := ov_covers_iff.mp hb
  unfold Place.overlaps
  rcases ov_prefix_total _ _ _ pa pb with ab | ba
  · simp [ov_covers_iff.mpr ⟨rb.symm.trans ra, ab⟩]
  · simp [ov_covers_iff.mpr ⟨ra.symm.trans rb, ba⟩]

omit [Code C P] [DecidableEq Ty] in
/-- Under a whole binding, an exemption is the path of a hole on its root,
so none is a prefix of the path of a place that no hole covers. -/
private theorem exempt_not_prefix {r c : Place} {holes : List Place}
    (hr : r.path = []) (same : c.root = r.root) (clear : ∀ d ∈ holes, d.covers c = false) :
    ∀ p ∈ exemptUnder r holes, ¬ p <+: c.path := by
  intro p mem pre
  obtain ⟨d, hd, eq⟩ := List.mem_filterMap.mp mem
  by_cases cov : r.covers d = true
  · simp only [cov, ↓reduceIte, Option.some.injEq, hr, List.length_nil, List.drop_zero] at eq
    subst eq
    have hit : d.covers c = true :=
      ov_covers_iff.mpr ⟨same.trans (ov_covers_iff.mp cov).1.symm, pre⟩
    rw [clear d hd] at hit
    cases hit
  · simp only [cov, Bool.false_eq_true, ↓reduceIte] at eq
    split at eq
    · rename_i dc
      exfalso
      apply cov
      obtain ⟨root, _⟩ := ov_covers_iff.mp dc
      exact ov_covers_iff.mpr ⟨root.symm, by rw [hr]; exact ⟨_, rfl⟩⟩
    · cases eq

omit [Code C P] [DecidableEq Ty] in
/-- Only a slot of a storage needs a membership proof. -/
private theorem slotFilled_of_storage {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {d : Place}
    (member : ∀ base j u, d = base.below [Layout.slots, j] → RowEdit.storageAt tc s rt base = some u →
      slotFilled tc s rt d = true) :
    slotFilled tc s rt d = true := by
  cases path : d.path.reverse with
  | nil => simp [slotFilled, path]
  | cons j rest =>
    cases rest with
    | nil => simp [slotFilled, path]
    | cons k tail =>
      by_cases eq : k = Layout.slots
      · subst k
        let base : Place := ⟨d.root, tail.reverse⟩
        cases storage : RowEdit.storageAt tc s rt base with
        | none =>
          simp only [base] at storage
          simp [slotFilled, path, storage]
        | some u =>
          have shape : d = base.below [Layout.slots, j] := by
            have rev := congrArg List.reverse path
            simp at rev
            exact congrArg (fun xs => (⟨d.root, xs⟩ : Place)) rev
          exact member base j u shape storage
      · simp [slotFilled, path, eq]

omit [Code C P] [DecidableEq Ty] in
/-- An entry binding's selection is the selection its parameter's root
reads. -/
private theorem entrySel (s : Store) (act : ActId) (x : String) :
    (s.root? (.binding act (entryName x))).bind Held.sel? = rootSel s act (.refParam x) := by
  simp only [rootSel]
  cases s.root? (.binding act (entryName x)) with
  | none => rfl
  | some h => cases h <;> rfl

omit [Code C P] [DecidableEq Ty] in
theorem heldRowPlaces_same {s t : Store} {act : ActId} (path : RowPath)
    (same : rootSel s act (.refParam path.param) = rootSel t act (.refParam path.param)) :
    heldRowPlaces path (s.root? (.binding act (entryName path.param))) =
      heldRowPlaces path (t.root? (.binding act (entryName path.param))) := by
  simp only [heldRowPlaces, entrySel, same]

omit [Code C P] [DecidableEq Ty] in
theorem heldTargets_of_rootSel {s : Store} {act : ActId} {n : String} {x : Sel}
    (h : rootSel s act (.refParam n) = some x) :
    heldTargets s (.binding act (entryName n)) = x.places := by
  unfold heldTargets
  simp only [rootSel] at h
  cases hr : s.root? (.binding act (entryName n)) with
  | none => simp [hr] at h
  | some v =>
    rw [hr] at h
    cases v with
    | owned => simp at h
    | ref q =>
      simp only [Option.some.injEq] at h
      subst h
      rfl
    | range b es =>
      simp only [Option.some.injEq] at h
      subst h
      rfl

omit [Code C P] [DecidableEq Ty] in
private theorem present_of_holdsFit {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    (h : holdsFitExcept tc s t q [] = true) : (s.get? q).isSome = true := by
  simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
    show ([] : List Path).contains [] = false from rfl, Bool.false_or] at h
  split at h
  · rename_i v hv
    simp [hv]
  · cases h

omit [Code C P] [DecidableEq Ty] in
private theorem present_of_selFits {tc : TypeCells Ty} {s : Store} {t : Ty} {x : Sel} {q : Place}
    (h : selFitsExcept tc s [] t (some x) = true) (mem : q ∈ x.places) : (s.get? q).isSome = true := by
  cases x with
  | one y =>
    simp only [Sel.places, List.mem_singleton] at mem
    subst mem
    exact present_of_holdsFit h
  | elems b es =>
    simp only [selFitsExcept] at h
    split at h
    · exact present_of_holdsFit (List.all_eq_true.mp h q (by simpa [Sel.places] using mem))
    · cases h

omit [Code C P] [DecidableEq Ty] in
/-- A slot that holds a value is in its storage's window where the root it
lies under fits its type but at places that do not cover the slot
(`slotOfFit`). -/
private theorem rootSlot {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {base : Place} {j : Nat}
    {u t0 : Ty} {holes : List Place} (start : rt base.root = some t0)
    (storage : RowEdit.storageAt tc s rt base = some u)
    (value : (s.get? (base.below [Layout.slots, j])).isSome = true)
    (fit : holdsFitExcept tc s t0 ⟨base.root, []⟩ holes = true)
    (clear : ∀ d ∈ holes, d.covers (base.below [Layout.slots, j]) = false) :
    slotFilled tc s rt (base.below [Layout.slots, j]) = true := by
  have below (l : Path) : (⟨base.root, []⟩ : Place).below (base.path ++ l) = base.below l := by
    simp [Place.below]
  have self : (⟨base.root, []⟩ : Place).below base.path = base := by simp [Place.below]
  have free := exempt_not_prefix (r := ⟨base.root, []⟩) (c := base.below [Layout.slots, j]) rfl rfl clear
  have top : (exemptUnder ⟨base.root, []⟩ holes).contains [] = false :=
    Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) ⟨_, rfl⟩
  obtain ⟨addr, _⟩ := RowEdit.storage_facts storage
  obtain ⟨t1, found, route⟩ := Option.bind_eq_some_iff.mp addr
  have walk : RowEdit.route tc s ⟨base.root, []⟩ t0 base.path = some u := by
    rw [Option.some.inj (start.symm.trans found)]
    exact route
  simp only [holdsFitExcept, top, Bool.false_or] at fit
  split at fit
  · rename_i v hv
    have read : (v.at? (base.path ++ [Layout.slots, j])).isSome = true := by
      have eq := CallFill.below hv (base.path ++ [Layout.slots, j])
      rw [below] at eq
      rw [eq] at value
      simpa using value
    have here : RowEdit.addressTy tc s rt ⟨base.root, []⟩ = some t0 := by
      simp [RowEdit.addressTy, start, RowEdit.route]
    have result := slotOfFit (tc := tc) (store := s) (rt := rt) base.path hv fit free here walk
      (by rw [self]; exact storage) read
    rw [below] at result
    exact result
  · cases fit

/-- The root the place `z` is in fits its type but at places that do not cover
`z`. -/
def RootFits (R : Realized C P Ty) (m : Machine P) (frames : List (Frame P)) (z : Place) : Prop :=
  ∃ t holes, R.rootTy frames m.store z.root = some t ∧
    holdsFitExcept R.tc m.store t ⟨z.root, []⟩ holes = true ∧ ∀ d ∈ holes, d.covers z = false

/-- The root of a place `z` under one that a frame above the waiting frames
writes fits its type but at places that do not cover `z`. Down the waiting
frames from the writer, each frame either holds the written place in a live
binding of its own activation or covers it by a place it writes itself
(`coverHeld`), and keeps it apart from the results the frame above it saves
(`apartFromDest`), but at a whole local primitive binding, which has no part.
The walk ends at the frame that owns the binding, or below the strand's first
frame, which writes only in the storage of the entry's caller
(`StackBelow.first`). The live binding of the first, and the caller's of the
second (`ReturnPlaces.callerFit`), fits but at the results the frames above it
save. -/
private theorem ownerRoot {frames : List (Frame P)} {n : Nat}
    {z : Place} {t0 : Ty} {act : ActId} {y : String}
    (whole : StackBelow R m.store n frames) (root : z.root = .binding act y)
    (lent : (∃ g ∈ frames, g.act.1 = []) → CallerAct R ([], 0) → ∀ x t,
      R.rootTy frames m.store (.binding ([], 0) x) = some t →
      holdsFitExcept R.tc m.store t ⟨.binding ([], 0) x, []⟩ (frames.flatMap (·.dests)) = true)
    (start : R.rootTy frames m.store z.root = some t0) (parts : R.tc.primitive t0 = false) :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat),
      (∀ g ∈ above :: callers, g ∈ frames) →
      (∀ d ∈ frames.flatMap (·.dests), d ∈ holes ∨ d ∈ (above :: callers).flatMap (·.dests)) →
      R.SuspendedAgree m frames holes above callers → StackBelow R m.store k (above :: callers) →
      (∀ d ∈ holes, d.covers z = false) →
      ∀ fa ja ba, R.nodeOf above.point = some (fa, ja) → R.prog[fa]? = some ba →
      ∀ q ∈ writeEntryPlaces m.store ba above.act, q.covers z = true →
      RootFits R m frames z := by
  intro callers
  induction callers with
  | nil =>
    intro holes above k sub saved _ stack clear fa ja ba point body q hq cover
    obtain ⟨none_, writes⟩ := stack.first point body
    obtain ⟨id, x, qroot, caller⟩ := writes q hq
    have here : z.root = .binding ([], 0) x := (ov_covers_iff.mp cover).1.trans qroot
    refine ⟨t0, frames.flatMap (·.dests), start, ?_, fun d hd => ?_⟩
    · rw [here] at start ⊢
      exact lent ⟨above, sub above List.mem_cons_self, id⟩ caller x t0 start
    · rcases saved d hd with hd | hd
      · exact clear d hd
      · simp [none_] at hd
  | cons g rest ih =>
    intro holes above k sub saved agree stack clear fa ja ba point body q hq cover
    obtain ⟨frame, waits, _, tail⟩ := agree
    obtain ⟨fn, r, fa', ja', gpoint, apoint, held⟩ := waits
    rw [point] at apoint
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj apoint)
    have qroot : q.root = .binding act y := (ov_covers_iff.mp cover).1.symm.trans root
    cases gb : R.prog[fn]? with
    | none => simp [waitsHeld, gb, body] at held
    | some bg =>
      simp only [waitsHeld, gb, body, Bool.and_eq_true] at held
      obtain ⟨_, allows⟩ := held
      split at allows
      · rename_i a ha
        have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allows).1 q hq
        simp only [WaitingView.allows, Bool.and_eq_true] at hv
        obtain ⟨⟨coverH, liveH⟩, apartH⟩ := hv
        have destsClear (notPrim : ∀ t, bg.decl? y = some (t, .own) → act = g.act → R.tc.primitive t = false) :
            ∀ d ∈ above.dests, d.covers z = false := by
          intro d hd
          cases dc : d.covers z with
          | false => rfl
          | true =>
            exfalso
            have droot : d.root = .binding act y := (ov_covers_iff.mp dc).1.symm.trans root
            have prot : d ∈ protectedDest R.tc bg g.act above.dests := by
              refine List.mem_filter.mpr ⟨hd, ?_⟩
              obtain ⟨dr, dp⟩ := d
              change dr = _ at droot
              subst droot
              cases dp with
              | cons i rest => simp
              | nil =>
                cases hdecl : bg.decl? y with
                | none => simp [hdecl]
                | some pair =>
                  obtain ⟨t, mode⟩ := pair
                  cases mode with
                  | ref => simp [hdecl]
                  | own =>
                    by_cases same : act = g.act
                    · simp [hdecl, notPrim t hdecl same]
                    · simp [hdecl, same]
            have apart := List.all_eq_true.mp apartH d prot
            simp [overlaps_of_covers dc cover] at apart
        by_cases owner : act = g.act
        · subst owner
          have ht0 := start
          rw [root] at ht0
          have decl := StackOrder.own_declared (StackBelow.order whole) (sub g (List.mem_cons_of_mem _ List.mem_cons_self)) ht0 gpoint gb
          have live : y ∈ a.live := by simpa [liveHeld, qroot] using liveH
          obtain ⟨fn', j', b', a', gpoint', gbody, gstate, agrees⟩ := frame
          rw [gpoint] at gpoint'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj gpoint')
          rw [gb] at gbody
          obtain rfl := Option.some.inj gbody
          have same : a' = a := by
            have ins := Realized.ins_of_stateAt gb gstate
            rw [ins] at ha
            exact Option.some.inj ha
          subst same
          simp only [frameAgrees, fitsIn, liveFit, Bool.and_eq_true, List.all_eq_true] at agrees
          have fitY := agrees.1.1.1.1.1 y live
          rw [decl] at fitY
          have allClear : ∀ d ∈ holes ++ above.dests, d.covers z = false := by
            intro d hd
            rcases List.mem_append.mp hd with hd | hd
            · exact clear d hd
            · exact destsClear (fun t hdecl _ => by
                rw [decl] at hdecl
                cases hdecl
                exact parts) d hd
          exact ⟨t0, _, start, by rw [root]; exact fitY, allClear⟩
        · have lower : ∃ q' ∈ writeEntryPlaces m.store bg g.act, q'.covers q = true := by
            have ne : (act == g.act) = false := by simpa using owner
            simp only [coverHeld, qroot, ne, Bool.false_or] at coverH
            exact List.any_eq_true.mp coverH
          obtain ⟨q', hq', cq⟩ := lower
          rw [StackBelow] at stack
          refine ih (holes ++ above.dests) g above.act.2 (fun x hx => sub x (List.mem_cons_of_mem _ hx))
            (fun d hd => ?_) tail stack.2.2.2 ?_ fn r bg gpoint gb q' hq' (ov_covers_trans cq cover)
          · rcases saved d hd with hd | hd
            · exact .inl (List.mem_append_left _ hd)
            · rw [List.flatMap_cons] at hd
              rcases List.mem_append.mp hd with hd | hd
              · exact .inl (List.mem_append_right _ hd)
              · exact .inr hd
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact clear d hd
          · exact destsClear (fun _ _ same => (owner same).elim) d hd
      · cases allows

/-- The same of a place in the state of a shared object the strand holds. Down
the waiting frames from the writer, each frame either has the statement open
that holds the object or covers the written place by one it writes itself.
The state has the type of the open statement's binding but at the results the
frames above that statement's frame save (`OpenStates.openFit`), and each
frame between keeps its written place apart from those. A strand's first
frame writes no state (`StackBelow.first`). -/
private theorem stateRoot (h : R.Reached m) {frames : List (Frame P)} {objects : List ObjId}
    {z : Place} {o : ObjId} (root : z.root = .state o) (ho : o ∈ objects)
    (fits : OpenStates.StatesFit R m.store frames objects [])
    (typed : ∀ younger g older, frames = younger ++ g :: older → ∀ t, OpenStates.OpenAs R g t →
      ∀ o ∈ objects, R.rootTy frames m.store (.state o) = some t) :
    ∀ (callers younger : List (Frame P)) (above : Frame P) (k : Nat),
      frames = younger ++ above :: callers →
      R.SuspendedAgree m frames (younger.flatMap (·.dests)) above callers →
      StackBelow R m.store k (above :: callers) →
      (∀ d ∈ younger.flatMap (·.dests), d.covers z = false) →
      ∀ fa ja ba, R.nodeOf above.point = some (fa, ja) → R.prog[fa]? = some ba →
      ∀ q ∈ writeEntryPlaces m.store ba above.act, q.covers z = true →
      RootFits R m frames z := by
  intro callers
  induction callers with
  | nil =>
    intro younger above k _ _ stack _ fa ja ba point body q hq cover
    obtain ⟨_, x, qroot, _⟩ := (stack.first point body).2 q hq
    cases root.symm.trans ((ov_covers_iff.mp cover).1.trans qroot)
  | cons g rest ih =>
    intro younger above k split agree stack clear fa ja ba point body q hq cover
    obtain ⟨_, waits, _, tail⟩ := agree
    obtain ⟨fn, r, fa', ja', gpoint, apoint, held⟩ := waits
    rw [point] at apoint
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj apoint)
    have qroot : q.root = .state o := (ov_covers_iff.mp cover).1.symm.trans root
    cases gb : R.prog[fn]? with
    | none => simp [waitsHeld, gb, body] at held
    | some bg =>
      simp only [waitsHeld, gb, body, Bool.and_eq_true] at held
      obtain ⟨_, allows⟩ := held
      split at allows
      · have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allows).1 q hq
        simp only [WaitingView.allows, Bool.and_eq_true] at hv
        obtain ⟨⟨coverH, _⟩, apartH⟩ := hv
        have next : frames = (younger ++ [above]) ++ g :: rest := by simpa using split
        have dests : (younger ++ [above]).flatMap (·.dests) = younger.flatMap (·.dests) ++ above.dests := by
          simp
        have allClear : ∀ d ∈ (younger ++ [above]).flatMap (·.dests),
            d.covers z = false := by
          rw [dests]
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact clear d hd
          cases dc : d.covers z with
          | false => rfl
          | true =>
            have droot : d.root = .state o := (ov_covers_iff.mp dc).1.symm.trans root
            have prot : d ∈ protectedDest R.tc bg g.act above.dests := by
              refine List.mem_filter.mpr ⟨hd, ?_⟩
              obtain ⟨dr, dp⟩ := d
              change dr = _ at droot
              subst droot
              cases dp <;> simp
            have apart := List.all_eq_true.mp apartH d prot
            simp [overlaps_of_covers dc cover] at apart
        simp only [coverHeld, qroot, Bool.or_eq_true] at coverH
        rcases coverH with opened | lower
        · obtain ⟨x, label⟩ := WaitingWrites.label_of_binder opened
          have label : (bg.opensOnEntry[r]?).bind id = some (some x) := label
          have binder := BinderSet.label_binder r (Pr.label_lt label) x label
          obtain ⟨t, decl⟩ := Guards.binder_ref h.1.2.2.2.1 gb binder
          have inside : OpenStates.OpenAs R g t :=
            ⟨fn, r, bg, x, gpoint, gb, StateLanding.atomic_of_binder binder, label, decl⟩
          have fit := fits _ g rest next t inside o ho
          rw [List.nil_append] at fit
          exact ⟨t, _, by rw [root]; exact typed _ g rest next t inside o ho, by rw [root]; exact fit, allClear⟩
        · obtain ⟨q', hq', cq⟩ := List.any_eq_true.mp lower
          rw [StackBelow] at stack
          exact ih (younger ++ [above]) g above.act.2 next (by rw [dests]; exact tail) stack.2.2.2 allClear
            fn r bg gpoint gb q' hq' (ov_covers_trans cq cover)
      · cases allows

/-- No frame of a reached stack writes a place rooted at a named constant:
down the waiting frames, such a write would be covered by a write of the
frame below (`coverHeld`), and a strand's first frame writes only in the
storage of the entry's caller (`StackBelow.first`) [CONST-2]. -/
theorem writesNotConstant {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat),
      R.SuspendedAgree m frames holes above callers → StackBelow R m.store k (above :: callers) →
      ∀ fa ja ba, R.nodeOf above.point = some (fa, ja) → R.prog[fa]? = some ba →
      ∀ q ∈ writeEntryPlaces m.store ba above.act, ∀ c, q.root ≠ .constant c := by
  intro callers
  induction callers with
  | nil =>
    intro holes above k _ stack fa ja ba point body q hq c root
    obtain ⟨_, x, qroot, _⟩ := (stack.first point body).2 q hq
    cases root.symm.trans qroot
  | cons g rest ih =>
    intro holes above k agree stack fa ja ba point body q hq c root
    obtain ⟨_, waits, _, tail⟩ := agree
    obtain ⟨fn, r, fa', ja', gpoint, apoint, held⟩ := waits
    rw [point] at apoint
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj apoint)
    cases gb : R.prog[fn]? with
    | none => simp [waitsHeld, gb, body] at held
    | some bg =>
      simp only [waitsHeld, gb, body, Bool.and_eq_true] at held
      obtain ⟨_, allows⟩ := held
      split at allows
      · have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allows).1 q hq
        simp only [WaitingView.allows, coverHeld, root, Bool.false_or, Bool.and_eq_true] at hv
        obtain ⟨q', hq', cq⟩ := List.any_eq_true.mp hv.1.1
        rw [StackBelow] at stack
        exact ih (holes ++ above.dests) g above.act.2 tail stack.2.2.2 fn r bg gpoint gb q' hq' c
          ((ov_covers_iff.mp cq).1.symm.trans root)
      · cases allows

/-- An entry binding of the running frame that selects a place in the state of
an object names the object. -/
theorem RowDone.entryNames (d : RowDone C P Ty) {name : String} {E : Place} {o : ObjId}
    (target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName name))) (root : E.root = .state o) :
    StateHeld.Names d.m.trace d.f o := by
  unfold heldTargets at target
  cases held : d.m.store.root? (.binding d.f.act (entryName name)) with
  | none => simp [held] at target
  | some v =>
    rw [held] at target
    cases targets : v.targets with
    | none => simp [targets] at target
    | some ts =>
      obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt d.reached _ _ _ held targets
      exact .inl ⟨name, k, ts, _, last, .inl (.inl ⟨E, by simpa [targets] using target, root⟩)⟩

/-- The strand holds each object whose state an entry binding of the running
frame selects a place of. -/
theorem RowDone.entryHolds (d : RowDone C P Ty) {name : String} {E : Place} {o : ObjId}
    (target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName name))) (root : E.root = .state o) :
    o ∈ d.st.holding := by
  obtain ⟨_, live, found, _, _, callers, frames⟩ := d.running
  exact StateHeld.named_held atomicStackHolds d.reached live found d.f
    (by rw [frames]; exact List.mem_cons_self) o (d.entryNames target root)

omit [Code C P] [DecidableEq Ty] in
theorem openBinder_of_label {b : Body Ty} {j : Nat} {x : String} (label : ExitFacts.labelAt b j = some (some x)) :
    b.openBinder j = some x := by
  unfold ExitFacts.labelAt at label
  unfold Body.openBinder
  cases h : b.opensOnEntry[j]? with
  | none => rw [h] at label; cases label
  | some l =>
    rw [h] at label
    have eq : l = some (some x) := label
    rw [eq]
    rfl

/-- An object whose state a call passes a reference into or saves its
destination in is the one the statement open at the call holds, or one the
frame names. -/
theorem RowDone.callState (d : RowDone C P Ty) {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (ctl : d.ctl = .call entry args dests resume) {o : ObjId}
    (used : (∃ y v ts, (y, v) ∈ args ∧ v.targets = some ts ∧ ExitFacts.UsesState ts v.support o) ∨
      ∃ q ∈ dests, q.root = .state o) :
    d.b.openState d.j d.m.store d.f.act = some ⟨.state o, []⟩ ∨ StateHeld.Names d.m.trace d.f o := by
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  rcases (StateHeld.row_leaves atomicStackHolds d.reached d.running stack d.ran).uses entry args dests
      resume ctl o used with ⟨held, fn, j, b, x, point, body, label⟩ | named
  · left
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans d.point))
    obtain rfl := Option.some.inj (body.symm.trans d.body)
    have opens := openBinder_of_label label
    have label : (d.b.opensOnEntry[d.j]?).bind id = some (some x) := label
    have binder := BinderSet.label_binder d.j (Pr.label_lt label) x label
    have holds := (Hold.hold_inv d.reached).sh d.st (List.mem_of_find?_eq_some d.running.2.2.1)
    rw [stack] at holds
    obtain ⟨o', objects, saved, _⟩ := OpenStates.holding_split [] holds
      ⟨d.fn, d.j, d.b, d.point, d.body, StateLanding.atomic_of_binder binder, label⟩
    rw [objects] at held
    obtain rfl := List.mem_singleton.mp held
    unfold Body.openState
    rw [opens]
    show boundState d.m.store d.f.act x = _
    unfold boundState
    rw [saved]
  · exact .inr named

/-- Under a place the running frame's row writes outside its activation, each
place's root, where it has parts, fits its type but at places that do not cover
that place: a waiting frame that owns the root keeps it so, or the entry's
caller does (`ownerRoot`), and so does the statement that holds the object of a
state (`stateRoot`). -/
theorem writtenRoot {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty} (h : R.Reached m)
    (all : R.AllAgree m) (history : R.AgreedRun m) (running : RunningFrame R.code R.env m s st f) (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) {q z : Place} {t0 : Ty} (start : R.rootTy st.frames m.store z.root = some t0)
    (parts : R.tc.primitive t0 = false) (holds : ∀ o, z.root = .state o → o ∈ st.holding)
    (write : q ∈ writeEntryPlaces m.store b f.act) (cover : q.covers z = true) : RootFits R m st.frames z := by
  obtain ⟨callers, frames⟩ := running.2.2.2.2.2
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have whole := h.stack running.2.1 running.2.2.1
  have stack := whole
  rw [frames] at stack
  have suspended : R.SuspendedAgree m st.frames [] f callers := by
    have agree := all.2 running.2.1 s st running.2.2.1
    rw [running.2.2.2.1, frames] at agree
    rw [frames]
    exact agree.2
  cases root : z.root with
  | binding act y =>
    have lent : (∃ g ∈ st.frames, g.act.1 = []) → CallerAct R ([], 0) → ∀ x t,
        R.rootTy st.frames m.store (.binding ([], 0) x) = some t →
        holdsFitExcept R.tc m.store t ⟨.binding ([], 0) x, []⟩ (st.frames.flatMap (·.dests)) = true := by
      rintro ⟨g, hg, id⟩ caller x t type
      rw [ReturnPlaces.caller_type h mem (fun _ hk => hk) caller] at type
      exact (ReturnPlaces.callerFit h history st mem).fit (List.ne_nil_of_mem hg)
        ((ExitHistory.frame_ids h running.2.1 mem g hg).symm.trans id) x t type
    exact ownerRoot whole root lent start parts callers [] f _ (fun g hg => by rw [frames]; exact hg)
      (fun d hd => .inr (by rw [frames] at hd; exact hd)) suspended stack (fun _ hd => by cases hd)
      fn j b point body q write cover
  | state o =>
    have fits := (OpenStates.openFit h history st mem).1
    have typed : ∀ younger g older, st.frames = younger ++ g :: older → ∀ t, OpenStates.OpenAs R g t →
        ∀ o ∈ st.holding, R.rootTy st.frames m.store (.state o) = some t :=
      fun younger g older split t opened o ho => OpenStates.state_type h mem
        ((Hold.hold_inv h).sh st mem) (fun _ hk => hk)
        (by rw [split]; exact List.mem_append_right _ List.mem_cons_self) split opened ho
    exact stateRoot h root (holds o root) fits typed callers [] f _ frames suspended stack
      (fun _ hd => by cases hd) fn j b point body q write cover
  | constant c =>
    exact (writesNotConstant callers [] f _ suspended stack fn j b point body q write c
      ((ov_covers_iff.mp cover).1.symm.trans root)).elim
  | _ =>
    rw [root] at start
    simp [Realized.rootTy, stackRootTy] at start

/-- A slot outside the running frame's activation, under a place its row
writes and holding a value where the row starts, is in its storage's window
there, since its root fits its type but at places that do not cover the slot
(`writtenRoot`). -/
theorem RowDone.entrySlot (d : RowDone C P Ty)
    (all : d.R.AllAgree d.m) {t z : Place} (value : (d.m.store.get? t).isSome = true)
    (holds : ∀ o, t.root = .state o → o ∈ d.st.holding)
    (write : z ∈ writeEntryPlaces d.m.store d.b d.f.act) (cover : z.covers t = true) :
    slotFilled d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) t = true := by
  apply slotFilled_of_storage
  intro base j u shape storage
  subst shape
  obtain ⟨addr, outer, _, _⟩ := RowEdit.storage_facts storage
  obtain ⟨t0, start, route0⟩ := Option.bind_eq_some_iff.mp addr
  have parts : d.R.tc.primitive t0 = false := by
    cases hp : d.R.tc.primitive t0
    · rfl
    · have nil := RowEdit.primitive_leaf hp route0
      rw [nil] at route0
      have eq : t0 = u := Option.some.inj route0
      subst eq
      rw [(Bool.or_eq_false_iff.mp outer).1] at hp
      cases hp
  obtain ⟨t1, _, ty, fit, clear⟩ :=
    writtenRoot (z := base.below [Layout.slots, j]) d.reached all d.history d.running d.point d.body start parts
      holds write cover
  exact rootSlot ty storage value fit clear

/-- A reached entry target holds a value where the row starts: the frame
agrees there with no place exempt (`entryTargetsFit`). -/
theorem RowDone.entryValue (d : RowDone C P Ty) {name : String} {t : Ty} {E : Place}
    (param : (name, t, BindMode.ref) ∈ d.b.params) (inRow : d.b.inRow name = true)
    (target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName name))) :
    (d.m.store.get? E).isSome = true := by
  have ag := d.agrees
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at ag
  have fit := List.all_eq_true.mp ag.1.1.1.1.2 _ param
  have own : (BindMode.ref == BindMode.own) = false := by decide
  simp only [own, inRow, Bool.not_true, Bool.false_or] at fit
  rw [← entrySel] at fit
  unfold heldTargets at target
  cases hr : d.m.store.root? (.binding d.f.act (entryName name)) with
  | none => simp [hr] at target
  | some v =>
    rw [hr] at target fit
    cases v with
    | owned => simp [Held.targets] at target
    | ref q => exact present_of_selFits fit (by simpa [Held.targets, Sel.places] using target)
    | range b es => exact present_of_selFits fit (by simpa [Held.targets, Sel.places] using target)

/-- A machine that steps has not ended. -/
theorem Realized.StepFrom.live (h : R.StepFrom m s st m') : m.ended = none := by
  obtain ⟨_, _, hss⟩ := stepBy_next h.2.2.2.1
  exact (stepStrand_next_shape hss).1

/-- After a row no reference of an activation selects a newer one, and each
frame of the strand is older than the activation a call would begin. -/
theorem Realized.StepFrom.rowBound {ctl : Control P}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs ctl) :
    (∀ n, EarlierRefs n store) ∧
      ∀ g ∈ st.frames, g.act.2 < ((m.afterRow st.id store evs).counts f.origin).acts := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some h.2.2.1
  refine ⟨earlierAfterRow h.1 (h.running hp hm hs) hr, fun g hg => ?_⟩
  have top : f ∈ st.frames := by
    rw [hs]
    exact List.mem_cons_self
  have ids := ExitHistory.frame_ids h.1 h.live mem
  rw [Machine.afterRow_counts, StackOrder.frameOrigin h.1 mem f top, ids f top, ← ids g hg]
  exact StackOrder.counted h.1 mem hg

/-- The number used by the call is fresh even after the row has run.
No current frame has it and no old binding can survive under it. -/
theorem Realized.StepFrom.callFresh {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    let a : ActId := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts)
    a ∉ store.acts ∧ (∀ x, store.root? (.binding a x) = none) ∧
      (∀ x v, (.binding a x, v) ∉ store.roots) ∧ (∀ g ∈ st.frames, g.act ≠ a) := by
  intro a
  have old : a ∉ m.store.acts := by
    intro mem
    have bound : ((m.afterRow st.id store evs).counts f.origin).acts < (m.counts f.origin).acts :=
      (PlaceFrame.reached h.1.2.2.1).2.2.number _ mem
    rw [Machine.afterRow_counts] at bound
    exact Nat.lt_irrefl _ bound
  have none := StatementBindings.fresh_root h.1 hr old
  refine ⟨?_, none, fun x v mem => ?_, fun g hg he => ?_⟩
  · rw [(PlaceFrame.rowFrame hr).1]
    exact old
  · have look := none x
    simp only [Store.root?, Option.map_eq_none_iff, List.find?_eq_none] at look
    exact look _ mem (by simp)
  · have lt := (h.rowBound hp hm hs hr).2 g hg
    rw [he] at lt
    exact Nat.lt_irrefl _ lt

/-- A range the row passes to a call has its base outside the activation the
call begins. -/
theorem basesOutside (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) (b : Body Ty) :
    BasesOutside b (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts) args := by
  have passed : StackOrder.ArgumentsOutside (f.origin, (m.counts f.origin).acts) args :=
    (ExitHistory.row_landing reach run hr (StateRuns.top_frame reach run).2.1).2
  rw [Machine.afterRow_counts]
  intro x t _ base elems keys mem
  exact List.all_eq_true.mp (passed _ mem elems rfl).2 base
    (by simp [Held.support, Held.base, RefSupport.places])

/-- The saved destination is the one passed by a real call of this
function, with this resume point. A return cannot redirect that place. The
references the caller's entry bindings hold are those its row started with. -/
theorem Realized.Reached.returnSite (h : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st)
    (hs : st.frames = f :: g :: fs) :
    (∀ p, st.reached p = p) ∧ (∀ u ∈ g :: fs, u.act ≠ f.act) ∧
    ∃ prev sid caller site post events entry args,
      R.Reached prev ∧ RunningFrame R.code R.env prev sid caller site ∧ site.act = g.act ∧
      R.result prev caller site = .ok post events (.call entry args f.dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = (R.nodeOf f.point).map Prod.fst ∧
      CallScope.EntriesFrom prev.store m.store g.act := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have straight := ((reached_strands h.1 h.2.2.1).2.2 st mem).redirect
  have hf := h.stack live found
  rw [hs, StackBelow] at hf
  refine ⟨?_, ?_, hf.2.2.1⟩
  · intro p
    unfold Strand.reached Strand.reach
    split <;> simp [straight, Place.redirectBy]
  · intro u hu he
    have hlt := hf.2.2.2.lt u hu
    rw [he] at hlt
    exact Nat.lt_irrefl _ hlt

theorem Realized.StepFrom.returnSite (h : R.StepFrom m s st m') (hs : st.frames = f :: g :: fs) :
    (∀ p, st.reached p = p) ∧ (∀ u ∈ g :: fs, u.act ≠ f.act) ∧
    ∃ prev sid caller site post events entry args,
      R.Reached prev ∧ RunningFrame R.code R.env prev sid caller site ∧ site.act = g.act ∧
      R.result prev caller site = .ok post events (.call entry args f.dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = (R.nodeOf f.point).map Prod.fst ∧
      CallScope.EntriesFrom prev.store m.store g.act :=
  h.1.returnSite h.live h.2.2.1 hs

omit [Code C P] in
/-- Both ordinary calls and atomic updates end a node, save a successor
of that node and enter the function named by its last event. -/
theorem callEdge {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hn : b.nodes[j]? = some node)
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true) :
    ∃ k fa e ws, R.nodeOf resume = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) ∧
      R.nodeOf entry = some (fa, 0) ∧ node.evs.getLast? = some e ∧ e.callee = some (fa, ws) ∧
      args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [] := by
  let c := ctxAt R.tc (R.pr fn) b j
  have edge (hh : (match R.nodeOf resume with
      | some (i, k) => i == fn &&
        (((c.body.nodes[c.node]?).map fun n => n.succ.contains k || n.back == some k).getD false)
      | none => false) = true) :
      ∃ k, R.nodeOf resume = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
    cases hu : R.nodeOf resume with
    | none => simp [hu] at hh
    | some pair =>
      obtain ⟨i, k⟩ := pair
      simp [hu, c, ctxAt, hn] at hh
      exact ⟨k, by rw [hh.1], hh.2⟩
  unfold controlMatches at hc
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [Bool.and_eq_true] at hc
  have hh := hc.2
  split at hh
  · rename_i fa params ws d he
    simp only [Bool.and_eq_true] at hh
    obtain ⟨k, hk, hed⟩ := edge hh.2
    exact ⟨k, fa, _, ws, hk, hed, beq_iff_eq.mp hh.1.1.1, he, rfl, beq_iff_eq.mp hh.1.1.2⟩
  · rename_i p fa params ws he
    simp only [Bool.and_eq_true] at hh
    obtain ⟨k, hk, hed⟩ := edge hh.1.2
    exact ⟨k, fa, _, ws, hk, hed, beq_iff_eq.mp hh.1.1.1, he, rfl, beq_iff_eq.mp hh.1.1.2⟩
  · cases hh

/-- Recover the receiving place from the actual call of `fn`. In an
update the selection and its variant checks belong to the calling
row, even if a later write changes the store used to interpret the path. Each
reference an entry binding of the caller holds in `now` is the one it held
where that row started. -/
def Realized.ResultSite (R : Realized C P Ty) (now : Store) (g : Frame P) (fn : Nat) (d : Place) (t : Ty) : Prop :=
  ∃ (fi k next : Nat) (b : Body Ty) (node : Node Ty),
  ∃ prev sid caller site post events entry args,
    R.nodeOf g.point = some (fi, next) ∧ (next ∈ node.succ ∨ node.back = some next) ∧
    R.prog[fi]? = some b ∧
    b.nodes[k]? = some node ∧ R.Reached prev ∧ RunningFrame R.code R.env prev sid caller site ∧
    R.nodeOf site.point = some (fi, k) ∧ site.act = g.act ∧
    R.result prev caller site = .ok post events (.call entry args [d] g.point) ∧
    CallScope.EntriesFrom prev.store now g.act ∧
    ((∃ as ws name, node.evs.getLast? = some (.call fn as ws (some name) false) ∧
        b.decl? name = some (t, .own) ∧ d = Place.binding g.act name) ∨
     (∃ p as ws, node.evs.getLast? = some (.update p fn as ws) ∧
        b.placeTy R.tc p = some t ∧ argumentLayoutTyped R.tc b p = true ∧
        variantsProved (fun q => q.holds R.tc (R.val prev site) post site.act) p = true ∧
        resolvePlace R.tc b (R.val prev site) post site.act p = some (.one d)))

/-- A saved destination requires a declared result of its type. -/
theorem Realized.Reached.savedResult {fn j : Nat} {cb : Body Ty} {d : Place}
    (h : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st) (hs : st.frames = f :: g :: fs)
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some cb)
    (hd : f.dests = [d]) : ∃ t, cb.result = some t ∧ R.ResultSite m.store g fn d t := by
  obtain ⟨_, _, prev, sid, caller, site, post, events, entry, args, hprev, hrun, hact, hr, heq, kept⟩ :=
    h.returnSite live found hs
  obtain ⟨fi, k, hsite, hz⟩ := realizes_at h.1 hrun
  unfold Realized.result at hr
  rw [hr] at hz
  rw [hd] at hr
  obtain ⟨c, a, node, hat, ha, hl⟩ := stepRealizes_ok hz
  obtain ⟨b, hbody, _, hnode, hctx⟩ := nodeAt?_some hat
  have ht := h.1.2.2.2.1
  have callee (i : Nat) (hi : (R.nodeOf entry == some (i, 0)) = true) : i = fn := by
    rw [beq_iff_eq.mp hi, hn] at heq
    exact Option.some.inj heq
  simp only [stepActs, Bool.and_eq_true] at ha
  have hc := ha.2
  have hedge := hc
  rw [hctx] at hedge
  obtain ⟨next, _, _, _, hresume, edge, _⟩ :=
    callEdge (R := R) (m := prev) (f := site) hnode hedge
  unfold controlMatches at hc
  generalize nodeReleases c a node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [Bool.and_eq_true] at hc
  have hh := hc.2
  split at hh
  · rename_i i eargs writes dest he
    simp only [Bool.and_eq_true] at hh
    have hi := callee i hh.1.1.1
    have hd' := beq_iff_eq.mp hh.1.2
    have hty := typed_last_event ht hbody hnode he
    cases dest with
    | none => simp [hd] at hd'
    | some name =>
      have hdest : d = Place.binding site.act name := by simpa [hd] using hd'
      rw [hi] at he hty
      cases hdecl : b.decl? name with
      | none => simp [evTyped, hb, hdecl] at hty
      | some decl =>
        obtain ⟨t, mode⟩ := decl
        cases mode with
        | ref => simp [evTyped, hb, hdecl] at hty
        | own =>
          cases hv : cb.result with
          | none => simp [evTyped, hb, hdecl, hv] at hty
          | some u =>
            simp only [evTyped, hb, hdecl, hv, Bool.and_eq_true] at hty
            have htu : t = u := beq_iff_eq.mp hty.2.1
            subst u
            refine ⟨t, rfl, fi, k, next, b, node, prev, sid, caller, site, post, events, entry, args,
              hresume, edge, hbody, hnode, hprev, hrun, hsite, hact, hr, kept, .inl ⟨eargs, writes, name, he, hdecl, ?_⟩⟩
            rw [hdest, hact]
  · rename_i p i eargs writes he
    simp only [Bool.and_eq_true] at hh
    have hi := callee i hh.1.1.1
    have hty := typed_last_event ht hbody hnode he
    cases hp : b.placeTy R.tc p with
    | none => simp [evTyped, hi, hb, hp] at hty
    | some t =>
      simp only [evTyped, hi, hb, hp, Bool.and_eq_true] at hty
      have hm := (stepLeaves_parts hl).callArgsMatch
      rw [hd] at hm
      obtain ⟨hvariant, d', hd', hsel⟩ := callArgsMatch_update he hm
      obtain rfl := (List.cons.inj hd').1
      rw [hctx] at hvariant hsel
      rw [hi] at he
      obtain ⟨⟨⟨hlayout, hresult⟩, _⟩, _⟩ := hty
      refine ⟨t, beq_iff_eq.mp hresult, fi, k, next, b, node, prev, sid, caller, site, post, events,
        entry, args, hresume, edge, hbody, hnode, hprev, hrun, hsite, hact, hr, kept,
        .inr ⟨p, eargs, writes, he, hp, hlayout, hvariant, hsel⟩⟩
  · cases hh

omit [Code C P] [DecidableEq Ty] in
private theorem toList_short (o : Option Place) : o.toList = [] ∨ ∃ d, o.toList = [d] := by
  cases o
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- A call saves at most one result destination: a call's binding or an
update's one place. -/
theorem Realized.Reached.savedDests (h : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st)
    (hs : st.frames = f :: g :: fs) : f.dests = [] ∨ ∃ d, f.dests = [d] := by
  obtain ⟨_, _, prev, sid, caller, site, post, events, entry, args, _, hrun, _, hr, _⟩ :=
    h.returnSite live found hs
  obtain ⟨fi, k, _, hz⟩ := realizes_at h.1 hrun
  unfold Realized.result at hr
  rw [hr] at hz
  obtain ⟨c, a, node, _, ha, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at ha
  have hc := ha.2
  unfold controlMatches at hc
  generalize nodeReleases c a node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [Bool.and_eq_true] at hc
  have hh := hc.2
  split at hh
  · simp only [Bool.and_eq_true] at hh
    rw [beq_iff_eq.mp hh.1.2]
    exact toList_short _
  · simp only [Bool.and_eq_true] at hh
    have hq := hh.2
    split at hq
    · exact .inr ⟨_, by assumption⟩
    · cases hq
  · cases hh

theorem savedDests (h : R.StepFrom m s st m')
    (hs : st.frames = f :: g :: fs) : f.dests = [] ∨ ∃ d, f.dests = [d] :=
  h.1.savedDests h.live h.2.2.1 hs

/-- A successful return to a destination has a value to write, of the
type promised at the call. -/
theorem Realized.StepFrom.received {fn j : Nat} {cb : Body Ty} {d : Place} {r : List Owned}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: g :: fs) (hr : R.result m st f = .ok store evs (.ret r))
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some cb) (hd : f.dests = [d]) :
    ∃ t v, cb.result = some t ∧ r = [v] ∧ fitsTy R.tc t v = true ∧ R.ResultSite m.store g fn d t := by
  obtain ⟨t, ht, hsite⟩ := h.1.savedResult h.live h.2.2.1 hs hn hb hd
  obtain ⟨v, hv, hfit⟩ := h.returnValue hp hm hs hr hn hb ht
  exact ⟨t, v, ht, hv, hfit, hsite⟩

end

end Kernel
