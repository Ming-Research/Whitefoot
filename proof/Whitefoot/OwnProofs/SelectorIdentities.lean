module

public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OwnProofs.ReleaseOwners

/-!
# Part L4, block D. The identities of key sets are apart from those of targets [REF-1, PRE-1]

A loop head names what a key set it rebinds selects by the machine name
`$keys` before the reference variable's name, and what a target it rebinds
selects by the variable's own name. So no location a reference selects names
an identity of a key set, neither as a cover nor as a captured symbol. A key
set a reference depends on is a location of its holder's target or a head's
description: a cover with a key set's identity has no suffix, and any other
cover has an identity of an earlier head.
-/

@[expose] public section


namespace Kernel
namespace SelectorIdentities

open Joins

variable {Ty : Type}

/-- A location as a reference selects it, its identity of a head before `n`. -/
def Plain (n : Nat) (l : Loc Ty) : Prop :=
  (∀ i ∈ l.syms, i.keyed = false) ∧
    match l with
    | .path _ => True
    | .cover _ t _ _ => machineName t.2 = false ∧ t.1 < n

/-- A location as a reference depends on it. -/
def KeyLoc (n : Nat) : Loc Ty → Prop
  | .path _ => True
  | .cover _ t suf _ => (machineName t.2 = true ∧ suf = []) ∨ (machineName t.2 = false ∧ t.1 < n)

/-- A description whose targets have identities of heads before `n` and whose
key sets, where they are a target's location, of heads before `m`. -/
structure Separate (n m : Nat) (h : Holder Ty) : Prop where
  name : machineName h.name = false
  targets : ∀ l ∈ h.targets, Plain n l
  selectors : ∀ d ∈ h.dependencies, KeyLoc m d.selector

def AllSeparate (n m : Nat) (xs : List (Holder Ty)) : Prop := ∀ x ∈ xs, Separate n m x

/-- What the events of a node name: no name of the machine, and no identity
of a key set (`namesFormed`). -/
def Named (e : Ev Ty) : Prop :=
  (∀ x ∈ e.names, machineName x = false) ∧ ∀ x ∈ e.headNames, machineName x = false

variable {n m k : Nat} {l : Loc Ty} {xs ys : List (Holder Ty)} {a : AState Ty}

theorem keys_machine (x : String) : machineName ("$keys" ++ x) = true := by
  have h : ("$keys" ++ x).startsWith "$" = true := by
    rw [String.startsWith_string_iff, String.toList_append]
    exact ⟨['k', 'e', 'y', 's'] ++ x.toList, rfl⟩
  unfold machineName
  exact Bool.or_eq_true_iff.mpr (Or.inl h)

theorem Plain.weaken (h : Plain n l) (le : n ≤ k) : Plain k l := by
  refine ⟨h.1, ?_⟩
  cases l with
  | path => trivial
  | cover => exact ⟨h.2.1, Nat.lt_of_lt_of_le h.2.2 le⟩

theorem KeyLoc.weaken (h : KeyLoc n l) (le : n ≤ k) : KeyLoc k l := by
  cases l with
  | path => trivial
  | cover => exact Or.imp id (fun g => ⟨g.1, Nat.lt_of_lt_of_le g.2 le⟩) h

theorem Plain.keyLoc (h : Plain n l) : KeyLoc n l := by
  cases l with
  | path => trivial
  | cover => exact Or.inr h.2

theorem Separate.weaken {x : Holder Ty} {n' m' : Nat} (h : Separate n m x) (hn : n ≤ n') (hm : m ≤ m') :
    Separate n' m' x :=
  ⟨h.name, fun l hl => (h.targets l hl).weaken hn, fun d hd => (h.selectors d hd).weaken hm⟩

theorem Separate.invalid {x : Holder Ty} (h : Separate n m x) (w : Option String) :
    Separate n m { x with invalid := w } := ⟨h.name, h.targets, h.selectors⟩

theorem AllSeparate.bind (ha : AllSeparate n m a.holders) (x : String) : AllSeparate n m (a.bind x).holders := ha

theorem AllSeparate.kill (ha : AllSeparate n m a.holders) (x : String) : AllSeparate n m (a.kill x).holders := ha

theorem AllSeparate.exit (ha : AllSeparate n m a.holders) (ns : List String) :
    AllSeparate n m (a.exit ns).holders :=
  fun x hx => ha x (List.mem_filter.mp hx).1

theorem AllSeparate.bindRef (ha : AllSeparate n m a.holders) {x : String} (hx : machineName x = false)
    {ls : List (Loc Ty)} (hl : ∀ l ∈ ls, Plain n l) (subjects : RefSubjects Ty := {}) {capturedRange : Bool}
    {deps : List (SelectionDep Ty)} (hd : ∀ d ∈ deps, KeyLoc m d.selector) :
    AllSeparate n m (a.bindRef x ls subjects capturedRange deps).holders := by
  intro g hg
  rcases List.mem_append.mp hg with hm | hm
  · exact ha g (List.mem_filter.mp hm).1
  · rw [List.mem_singleton.mp hm]
    exact ⟨hx, hl, hd⟩

theorem entry (b : Body Ty) (hb : ∀ p ∈ b.params, machineName p.1 = false) (n m : Nat) :
    AllSeparate n m (entryState b).holders := by
  unfold entryState
  apply fold_inv (fun s : AState Ty => AllSeparate n m s.holders) (by simp [AllSeparate])
  rintro s hs ⟨x, t, md⟩ hm
  cases md with
  | own => exact hs
  | ref =>
    exact hs.bindRef (hb _ hm) (by intro l hl; rw [List.mem_singleton.mp hl]; exact ⟨by simp [Loc.syms], trivial⟩) {}
      (by simp)

/-! ## Locations an event resolves -/

theorem Plain.extend (h : Plain n l) {ss : List (StepR Ty)}
    (hs : ∀ i ∈ ss.flatMap StepR.syms, i.keyed = false) : Plain n (l.extend ss) := by
  cases l with
  | path p =>
    refine ⟨?_, trivial⟩
    intro i hi
    simp only [Loc.extend, Loc.syms, RPlace.extend, List.flatMap_append] at hi
    rcases List.mem_append.mp hi with g | g
    · exact h.1 i g
    · exact hs i g
  | cover p t suf _ =>
    refine ⟨?_, h.2⟩
    intro i hi
    simp only [Loc.extend, Loc.syms, List.flatMap_append] at hi
    rcases List.mem_append.mp hi with g | g
    · exact h.1 i (List.mem_append.mpr (.inl g))
    · rcases List.mem_append.mp g with g | g
      · exact h.1 i (List.mem_append.mpr (.inr g))
      · exact hs i g

theorem plain_path {p : RPlace Ty} (hp : ∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false) :
    Plain n (.path p) := ⟨hp, trivial⟩

theorem resolved (ha : AllSeparate n m a.holders) {p : RPlace Ty}
    (hp : ∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false) : ∀ l ∈ resolve a p, Plain n l := by
  intro l hl
  unfold resolve at hl
  split at hl
  · rename_i r rest _ hs
    split at hl
    · rename_i h hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      refine ((ha h (List.mem_of_find?_eq_some hf)).targets u hu).extend ?_
      intro i hi
      exact hp i (by rw [hs, List.flatMap_cons]; exact List.mem_append.mpr (.inr hi))
    · rw [List.mem_singleton.mp hl]
      exact plain_path hp
  · rw [List.mem_singleton.mp hl]
    exact plain_path hp

theorem inherited (ha : AllSeparate n m a.holders) (p : RPlace Ty) :
    ∀ d ∈ dependenciesOf a p, KeyLoc m d.selector := by
  intro d hd
  unfold dependenciesOf at hd
  split at hd
  · split at hd
    · rename_i h hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
      exact (ha h (List.mem_of_find?_eq_some hf)).selectors u hu
    · simp at hd
  · simp at hd

theorem extend_syms {p : RPlace Ty} {ss : List (StepR Ty)}
    (hp : ∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false)
    (hs : ∀ i ∈ ss.flatMap StepR.syms, i.keyed = false) :
    ∀ i ∈ (p.extend ss).steps.flatMap StepR.syms, i.keyed = false := by
  intro i hi
  simp only [RPlace.extend, List.flatMap_append] at hi
  exact (List.mem_append.mp hi).elim (hp i) (hs i)

theorem headName_place {e : Ev Ty} (h : Named e) {p : RPlace Ty} (hp : p ∈ e.places) :
    ∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false := by
  intro i hi
  cases i with
  | «at» => rfl
  | header j g r path ep =>
    refine h.2 g ?_
    unfold Ev.headNames
    dsimp only
    exact List.mem_filterMap.mpr ⟨_, List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, hp, hi⟩)), rfl⟩

section
variable [DecidableEq Ty]

theorem AllSeparate.invalidate (ha : AllSeparate n m a.holders) (c : Ctx Ty) (e : InvEv (Loc Ty) String)
    (why : String) : AllSeparate n m (a.invalidate c e why).holders := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split
  · exact (ha y hy).invalid _
  · exact ha y hy

theorem AllSeparate.write (ha : AllSeparate n m a.holders) (c : Ctx Ty) (p : RPlace Ty) :
    AllSeparate n m (writeEffect c a p).holders := by
  unfold writeEffect
  split
  · exact ha
  · exact fold_inv (fun s : AState Ty => AllSeparate n m s.holders) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem AllSeparate.consume (ha : AllSeparate n m a.holders) (c : Ctx Ty) (p : RPlace Ty) :
    AllSeparate n m (consumeEffect c a p).holders := by
  unfold consumeEffect
  split
  · exact ha.invalidate _ _ _
  · exact fold_inv (fun s : AState Ty => AllSeparate n m s.holders) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem AllSeparate.leaf (ha : AllSeparate n m a.holders) (c : Ctx Ty) (l : Leaf Ty) :
    AllSeparate n m (useLeaf c a l).1.holders := by
  cases l with
  | lit => exact ha
  | use p sp =>
    simp only [useLeaf]
    split
    · exact ha
    · cases sp with
      | bare => exact ha
      | move =>
        cases consumeRejection c p <;>
          cases countedRejection c c.counted ((Kernel.resolve a p).map Loc.root) <;>
          first | exact ha | exact ha.consume c p

theorem AllSeparate.leaves (ha : AllSeparate n m a.holders) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    AllSeparate n m (useLeaves c a ls).1.holders := by
  unfold useLeaves
  apply fold_inv (fun z : AState Ty × List OwnRejection => AllSeparate n m z.1.holders) ha
  rintro ⟨s, rs⟩ hs l _
  exact AllSeparate.leaf hs c l

theorem AllSeparate.window (ha : AllSeparate n m a.holders) (c : Ctx Ty) (p : RPlace Ty) (w : Ty)
    (f : Loc Ty → Loc Ty → Bool) : AllSeparate n m (endWindowRefs c a p w f).holders := by
  unfold endWindowRefs
  exact fold_inv (fun s : AState Ty => AllSeparate n m s.holders) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem AllSeparate.call (ha : AllSeparate n m a.holders) (c : Ctx Ty) (args : List (Arg Ty))
    (ws : List (RPlace Ty)) (d : List String) : AllSeparate n m (callStep c a args ws d).1.holders := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : AllSeparate n m z.1.holders := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => AllSeparate n m pair.1.holders) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact AllSeparate.leaf hs c l
    | ref => exact hs
  cases z with
  | mk s rs =>
    have hw : AllSeparate n m (ws.foldl (writeEffect c) s).holders :=
      fold_inv (fun s : AState Ty => AllSeparate n m s.holders) (show AllSeparate n m s.holders from hz)
        (fun _ h _ _ => h.write _ _)
    simp only
    exact fold_inv (fun s : AState Ty => AllSeparate n m s.holders) (fold_inv (fun s : AState Ty => AllSeparate n m s.holders) hw (fun _ h _ _ => h.window _ _ _ _))
      (fun _ h _ _ => (h.write _ _).bind _)

theorem AllSeparate.pop (ha : AllSeparate n m a.holders) (c : Ctx Ty) (p : RPlace Ty) (x : String) :
    AllSeparate n m (popStep c a p x).1.holders := by
  unfold popStep
  split
  · exact ha
  · split
    · exact ((ha.window _ _ _ _).write _ _).bind _
    · have noted : AllSeparate n m (a.recordWrite (Kernel.resolve a p)).holders := ha
      exact ((noted.invalidate _ _ _).write _ _).bind _

theorem AllSeparate.form (ha : AllSeparate n m a.holders) (c : Ctx Ty) {x : String} (hx : machineName x = false)
    {p : RPlace Ty} (hp : ∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false) :
    AllSeparate n m (formRef c a x p).1.holders := by
  unfold formRef
  split
  · exact ha
  · exact ha.bindRef hx (resolved ha hp) _ (inherited ha p)

theorem AllSeparate.event (ha : AllSeparate n n a.holders) (c : Ctx Ty) {e : Ev Ty} (he : Named e) :
    AllSeparate n n (evStep c a e).1.holders := by
  cases e with
  | init | share => exact ((ha.leaves _ _).write _ _).bind _
  | close x y => exact ((ha.leaves c [.use (wholeOf y) .move]).write _ _).bind _
  | joinOne | input | handle => exact (ha.write _ _).bind _
  | atomicBegin x h g =>
    refine AState.bindStates_keeps (I := fun s => AllSeparate n n s.holders) ha fun s hs y hy => ?_
    exact hs.bindRef (he.1 y.1 (Ev.begun_names (List.mem_map.mpr ⟨y, hy, rfl⟩)))
      (by intro l hl; rw [List.mem_singleton.mp hl]; exact ⟨by simp [Loc.syms], trivial⟩) {} (by simp)
  | atomicEnd => exact ha.invalidate _ _ _
  | assign p s =>
    have h := ha.leaves c s.leaves
    simp only [evStep]
    split <;> first | exact h | skip
    split <;> first | exact h | exact h.write _ _ | exact (h.bind _).write _ _
  | update p f args ws =>
    have h := ha.call c args ws []
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact h | exact h.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact (ha.write _ _).write _ _
  | read | prepareRef | decide | test | storeRef | branch | join => exact ha
  | start _ args _ => exact ha.leaves c args
  | formRef x p => exact ha.form c (he.1 x (by simp [Ev.names])) (headName_place he (by simp [Ev.places]))
  | formEntries x p keys i =>
    have hx := he.1 x (by simp [Ev.names])
    have hi : i.keyed = false := by
      cases i with
      | «at» => rfl
      | header j g r path ep =>
        refine he.2 g ?_
        unfold Ev.headNames
        dsimp only
        exact List.mem_filterMap.mpr ⟨_, List.mem_append.mpr (.inr List.mem_cons_self), rfl⟩
    have step : ∀ i' ∈ ([.keys i] : List (StepR Ty)).flatMap StepR.syms, i'.keyed = false := by
      intro i' hm
      simp only [List.flatMap_cons, List.flatMap_nil, StepR.syms, List.append_nil, List.mem_singleton] at hm
      rw [hm]
      exact hi
    have hp := headName_place he (p := p) (by simp [Ev.places])
    have hk := headName_place he (p := keys) (by simp [Ev.places])
    simp only [evStep]
    split
    · unfold AState.bindEntries
      refine ha.bindRef hx ?_ _ ?_
      · intro l hl
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
        exact (resolved ha hp u hu).extend step
      · intro d hd
        rcases List.mem_append.mp (List.mem_eraseDups.mp hd) with old | fresh
        · exact inherited ha _ d old
        · obtain ⟨t, _, hf⟩ := List.mem_flatMap.mp fresh
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
          rcases List.mem_append.mp hs with direct | via
          · exact (resolved ha hk s direct).keyLoc
          · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp via
            exact inherited ha _ d' hd'
    all_goals exact ha
  | formRange x p lo hi =>
    have captured : ∀ i ∈ [lo, hi], i.keyed = false := by
      intro i hm
      cases i with
      | «at» => rfl
      | header j g r path ep =>
        refine he.2 g ?_
        unfold Ev.headNames
        dsimp only
        exact List.mem_filterMap.mpr ⟨_, List.mem_append.mpr (.inr hm), rfl⟩
    simp only [evStep, formRange]
    split
    · exact ha
    · refine ha.form c (he.1 x (by simp [Ev.names]))
        (extend_syms (headName_place he (p := p) (by simp [Ev.places])) ?_)
      intro i hm
      exact captured i (by simpa [StepR.syms] using hm)
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · unfold selectRef
      apply fold_inv (fun s : AState Ty => AllSeparate n n s.holders) ha
      rintro s hs ⟨x, i⟩ hm
      refine hs.bindRef (subjects := _) (he.1 x ?_) ?_ (inherited ha _)
      · simp only [Ev.names, List.mem_append]
        exact .inr (List.mem_map.mpr ⟨(x, i), hm, rfl⟩)
      · intro l hl
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
        exact (resolved ha (headName_place he (p := p) (by simp [Ev.places])) u hu).extend (by simp [StepR.syms])
  | select | destructure =>
    simp only [evStep]
    apply fold_inv (fun s : AState Ty => AllSeparate n n s.holders) (ha.leaf c _)
    exact fun _ h _ _ => (h.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c (s.flatMap Src.leaves)
  | pop => exact ha.pop _ _ _
  | scopeExit => exact (ha.invalidate _ _ _).exit _

theorem AllSeparate.events (ha : AllSeparate n n a.holders) (c : Ctx Ty) (es : List (Ev Ty))
    (he : ∀ e ∈ es, Named e) : AllSeparate n n (es.foldl (fun s e => (evStep c s e).1) a).holders :=
  fold_inv (fun s : AState Ty => AllSeparate n n s.holders) ha (fun _ h e hm => h.event c (he e hm))

/-! ## Joins and heads -/

theorem AllSeparate.join (hx : AllSeparate n m xs) (hy : AllSeparate n m ys) :
    AllSeparate n m (joinHolders xs ys) := by
  intro x hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    have hu' := hx u hu
    split
    · rename_i v hv
      have hv' := hy v (List.mem_of_find?_eq_some hv)
      refine ⟨hu'.name, ?_, ?_⟩
      · intro l hl
        change l ∈ (u.targets ++ v.targets).eraseDups at hl
        exact (List.mem_append.mp (List.mem_eraseDups.mp hl)).elim (hu'.targets l) (hv'.targets l)
      · intro d hd
        change d ∈ (u.dependencies ++ v.dependencies).eraseDups at hd
        exact (List.mem_append.mp (List.mem_eraseDups.mp hd)).elim (hu'.selectors d) (hv'.selectors d)
    · exact ⟨hu'.name, hu'.targets, hu'.selectors⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have hv' := hy v (List.mem_filter.mp hv).1
    exact ⟨hv'.name, hv'.targets, hv'.selectors⟩

theorem joined {es : List (List (Holder Ty))} (h : ∀ hs ∈ es, AllSeparate n m hs) :
    AllSeparate n m (joinEdges es) := by
  cases es with
  | nil => intro x hx; simp [joinEdges] at hx
  | cons xs es =>
    exact fold_inv (AllSeparate n m) (h xs (by simp)) (fun _ g ys hy => g.join (h ys (by simp [hy])))

omit [DecidableEq Ty] in
theorem header_syms (h : Nat) (g : String) (r : SRoot) (pre : List StepTag) (ss : List (StepR Ty)) :
    ∀ i ∈ (headerSteps h g r pre ss).flatMap StepR.syms, i.keyed = machineName g := by
  induction ss generalizing pre with
  | nil => simp [headerSteps]
  | cons s ss ih =>
    intro i hi
    simp only [headerSteps, List.flatMap_cons] at hi
    rcases List.mem_append.mp hi with hi | hi
    · cases s <;> simp [StepR.atHeader, StepR.syms] at hi
      all_goals first
        | (subst hi; rfl)
        | (rcases hi with rfl | rfl <;> rfl)
    · exact ih _ i hi

omit [DecidableEq Ty] in
theorem Plain.atHeader (l : Loc Ty) {g : String} (hg : machineName g = false) (j : Nat) :
    Plain (j + 1) (l.atHeader j g) := by
  cases l with
  | path p => exact ⟨fun i hi => (header_syms j g p.root [] p.steps i hi).trans hg, trivial⟩
  | cover p t suf _ =>
    refine ⟨fun i hi => ?_, hg, Nat.lt_succ_self j⟩
    simp only [Loc.atHeader, Loc.syms, List.flatMap_nil, List.append_nil] at hi
    exact (header_syms j g p.root [] p.steps i hi).trans hg

theorem AllSeparate.atHeader {j : Nat} (h : AllSeparate j j xs) (rb : List String) :
    AllSeparate (j + 1) j (xs.map (Holder.atHeader j rb)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have old := h y hy
  unfold Holder.atHeader
  split
  · refine ⟨old.name, ?_, ?_⟩
    · intro l hl
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
      exact Plain.atHeader u old.name j
    · intro d hd
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hd)
      show KeyLoc j (u.selector.atHeader j ("$keys" ++ y.name))
      cases u.selector with
      | path => trivial
      | cover => exact Or.inl ⟨keys_machine _, rfl⟩
  · exact old.weaken (Nat.le_succ j) (Nat.le_refl j)

/-- What a contribution leaves is a location of the description, the incoming
path, or a cover of the holder's own whose anchor the incoming location's
known path extends. -/
theorem contribute_cases (t : Nat × String) (ls : List (Loc Ty)) (l : Loc Ty) :
    ∀ u ∈ contribute t ls l, u ∈ ls ∨ (u = l ∧ ∃ p, l = .path p) ∨
      ∃ p crossed, u = .cover p t [] crossed ∧ p.steps <+: l.known.steps := by
  intro u hu
  unfold contribute at hu
  split at hu
  · exact .inl hu
  let same := ls.filter (·.root == l.root)
  let cov : Loc Ty := .cover ⟨l.root, anchor same l.known.steps⟩ t []
    (l.throughMeasure || same.any Loc.throughMeasure)
  change u ∈ (if same.isEmpty then ls ++ [l.asOwn t] else
    if same == [cov] then ls else ls.filter (·.root != l.root) ++ [cov]) at hu
  split at hu
  · rcases List.mem_append.mp hu with hm | hm
    · exact .inl hm
    · rw [List.mem_singleton.mp hm]
      cases l with
      | path p => exact .inr (.inl ⟨rfl, p, rfl⟩)
      | cover p s suf _ => exact .inr (.inr ⟨p, _, rfl, List.prefix_refl _⟩)
  split at hu
  · exact .inl hu
  · rcases List.mem_append.mp hu with hm | hm
    · exact .inl (List.mem_filter.mp hm).1
    · rw [List.mem_singleton.mp hm]
      exact .inr (.inr ⟨_, _, rfl, (anchor_pre same l.known.steps).1⟩)

/-- Every symbol of every location names no key set's identity. -/
def SymsPlain (ls : List (Loc Ty)) : Prop := ∀ l ∈ ls, ∀ i ∈ l.syms, i.keyed = false

omit [DecidableEq Ty] in
theorem anchored {p : RPlace Ty} {t : Nat × String} {crossed : Bool} {l : Loc Ty} (hp : p.steps <+: l.known.steps)
    (hl : ∀ i ∈ l.syms, i.keyed = false) : ∀ i ∈ (Loc.cover p t [] crossed).syms, i.keyed = false := by
  intro i hi
  have hi' : i ∈ p.steps.flatMap StepR.syms := by
    simpa only [Loc.syms, List.flatMap_nil, List.append_nil] using hi
  obtain ⟨rest, eq⟩ := hp
  apply hl i
  apply Loc.mem_syms_of_known
  rw [← eq, List.flatMap_append]
  exact List.mem_append.mpr (.inl hi')

theorem SymsPlain.contribute (t : Nat × String) {ls : List (Loc Ty)} (h : SymsPlain ls) {l : Loc Ty}
    (hl : ∀ i ∈ l.syms, i.keyed = false) : SymsPlain (Kernel.contribute t ls l) := by
  intro u hu
  rcases contribute_cases t ls l u hu with old | ⟨rfl, _⟩ | ⟨p, _, rfl, hp⟩
  · exact h u old
  · exact hl
  · exact anchored hp hl

theorem plain_contribute {j : Nat} {g : String} (hg : machineName g = false) {ls : List (Loc Ty)}
    (h : ∀ l ∈ ls, Plain (j + 1) l) (l : Loc Ty) (hl : ∀ i ∈ l.syms, i.keyed = false) :
    ∀ u ∈ contribute (j, g) ls l, Plain (j + 1) u := by
  intro u hu
  rcases contribute_cases (j, g) ls l u hu with old | ⟨rfl, p, rfl⟩ | ⟨p, _, rfl, hp⟩
  · exact h u old
  · exact ⟨hl, trivial⟩
  · exact ⟨anchored hp hl, hg, Nat.lt_succ_self j⟩

theorem keyLoc_part {j : Nat} {g : String} (hg : machineName g = true) {same : List (Loc Ty)}
    (hs : ∀ x ∈ same, KeyLoc n x) (l : Loc Ty) : KeyLoc n (summarizePart (j, g) same l) := by
  unfold summarizePart
  split
  · cases l with
    | path => trivial
    | cover => exact Or.inl ⟨hg, rfl⟩
  · rename_i nonempty
    split
    · rename_i all
      cases same with
      | nil => simp at nonempty
      | cons x xs =>
        have eq : x = l := by simpa using List.all_eq_true.mp all x List.mem_cons_self
        rw [← eq]
        exact hs x List.mem_cons_self
    · exact Or.inl ⟨hg, rfl⟩

theorem keyLoc_contribute {j : Nat} (name : String) {cur : List (SelectionDep Ty)}
    (h : ∀ d ∈ cur, KeyLoc m d.selector) (d : SelectionDep Ty) :
    ∀ u ∈ contributeDep j name cur d, KeyLoc m u.selector := by
  intro u hu
  unfold contributeDep at hu
  split at hu
  · exact h u hu
  dsimp only at hu
  split at hu
  · exact h u hu
  · rcases List.mem_append.mp hu with hm | hm
    · exact h u (List.mem_filter.mp hm).1
    · rw [List.mem_singleton.mp hm]
      refine keyLoc_part (keys_machine name) ?_ d.selector
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact h w (List.mem_filter.mp hw).1

/-- The symbols a head's summary contributes are those of the backedges'
locations, which name no identity of a key set. -/
def SummaryPlain (xs : List (Holder Ty)) : Prop :=
  ∀ x ∈ xs, SymsPlain x.targets

theorem AllSeparate.entering {j : Nat} (h : AllSeparate (j + 1) j xs) (rb : List String) :
    AllSeparate (j + 1) j (xs.map (Holder.joinEntering j rb)) := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have old := h e he
  refine ⟨?_, ?_, ?_⟩
  · rw [Holder.joinEntering_name]
    exact old.name
  · exact joinEntering_inv (I := fun ls : List (Loc Ty) => ∀ l ∈ ls, Plain (j + 1) l) j rb e old.targets
      (by simp)
      (fun _ hls l hl => plain_contribute old.name hls l (old.targets l hl).1)
  · rw [Holder.joinEntering_dependencies]
    exact old.selectors

theorem enter {j : Nat} (h : AllSeparate (j + 1) j xs) (live : List String) {summary : List (Holder Ty)}
    (hs : SummaryPlain summary) : AllSeparate (j + 1) j (enterHolders j live xs summary) := by
  intro x hx
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hx
  have old := h e he
  cases hf : summary.find? (·.name == e.name) with
  | none =>
    simp only [hf] at eq
    subst x
    exact old
  | some g =>
    simp only [hf] at eq
    subst x
    refine ⟨old.name, ?_, ?_⟩
    · exact fold_inv (fun ls : List (Loc Ty) => ∀ l ∈ ls, Plain (j + 1) l) old.targets
        (fun _ hls l hl => plain_contribute old.name hls l (hs g (List.mem_of_find?_eq_some hf) l hl))
    · exact fold_inv (fun ds : List (SelectionDep Ty) => ∀ d ∈ ds, KeyLoc j d.selector) old.selectors
        (fun _ hds d _ => keyLoc_contribute _ hds d)

theorem AllSeparate.keys {j : Nat} (h : AllSeparate n j xs) (rb : List String) :
    AllSeparate n j (xs.map (Holder.joinKeySets j rb)) := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have old := h e he
  refine ⟨?_, ?_, ?_⟩
  · rw [Holder.joinKeySets_name]
    exact old.name
  · rw [Holder.joinKeySets_targets]
    exact old.targets
  · unfold Holder.joinKeySets
    split
    · intro d hd
      apply fold_inv (fun ls : List (Loc Ty) => ∀ l ∈ ls, KeyLoc j l) (by simp) ?_ _ (joinSelectors_mem hd).1
      intro ls hls l _ u hu
      rcases contribute_cases _ ls l u hu with old | ⟨rfl, p, rfl⟩ | ⟨p, _, rfl, _⟩
      · exact hls u old
      · trivial
      · exact Or.inl ⟨keys_machine _, rfl⟩
    · exact old.selectors

omit [DecidableEq Ty] in
theorem SummaryPlain.keep {old new : List (Holder Ty)} (ho : SummaryPlain old) (hn : SummaryPlain new) :
    SummaryPlain (keepHolders old new) := by
  intro x hx
  rcases List.mem_append.mp hx with hm | hm
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    cases hf : new.find? (·.name == g.name) with
    | none => exact ho g hg
    | some y => exact hn y (List.mem_of_find?_eq_some hf)
  · exact hn x (List.mem_filter.mp hm).1

theorem SummaryPlain.header {old : List (Holder Ty)} (ho : SummaryPlain old) (cur : List (Holder Ty)) (h : Nat)
    {backs : List (AState Ty)} (hb : ∀ s ∈ backs, SummaryPlain s.holders) :
    SummaryPlain (headerHolders old cur h backs) := by
  intro x hx
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
  unfold summarizeHolder
  dsimp only
  apply fold_inv (fun y : Holder Ty => SymsPlain y.targets)
  · cases hf : old.find? (·.name == g.name) with
    | none => intro l hl; simp at hl
    | some y => exact ho y (List.mem_of_find?_eq_some hf)
  · intro y hy s hs
    unfold addBack
    dsimp only
    have found : SymsPlain ((s.holders.find? (·.name == g.name)).getD
        (unboundOnEdge { name := g.name, targets := [] })).targets := by
      cases hf : s.holders.find? (·.name == g.name) with
      | none => intro l hl; simp [unboundOnEdge] at hl
      | some z => exact hb s hs z (List.mem_of_find?_eq_some hf)
    exact fold_inv SymsPlain hy
      (fun _ h l hl => h.contribute _ (found l (List.mem_filter.mp hl).1))

theorem AllSeparate.summary (h : AllSeparate n m xs) (j : Nat) (rb : List String) :
    SummaryPlain (xs.map (Holder.atHeader j rb)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have old := h y hy
  unfold Holder.atHeader
  split
  · intro l hl
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
    exact (Plain.atHeader u old.name j).1
  · exact fun l hl => (old.targets l hl).1

/-! ## The settled pass -/

/-- What `namesFormed` asks of one body. -/
structure BodyNamed (b : Body Ty) : Prop where
  params : ∀ p ∈ b.params, machineName p.1 = false
  events : ∀ n ∈ b.nodes, ∀ e ∈ n.evs, Named e

omit [DecidableEq Ty] in
theorem bodyNamed {prog : OwnProgram Ty} {b : Body Ty} (hn : namesFormed prog = true) (hb : b ∈ prog) :
    BodyNamed b := by
  have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
  refine ⟨?_, ?_⟩
  · intro p hp
    have hm : p.1 ∈ (b.params ++ b.locals).map (·.1) :=
      List.mem_map.mpr ⟨p, List.mem_append.mpr (.inl hp), rfl⟩
    simpa using List.all_eq_true.mp hall p.1
      (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hm))))
  · intro n hn' e he
    refine ⟨ReleaseOwners.event_names hn hb n hn' e he, ?_⟩
    intro x hx
    have hm : x ∈ b.nodes.flatMap (·.evs.flatMap Ev.headNames) :=
      List.mem_flatMap.mpr ⟨n, hn', List.mem_flatMap.mpr ⟨e, he, hx⟩⟩
    simpa using List.all_eq_true.mp hall x
      (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hm))))))

theorem input_separate (c : Ctx Ty) (hb : BodyNamed c.body) {ps : List (AState Ty)}
    {summary : List (Holder Ty)} (hs : SummaryPlain summary)
    (h : ∀ a ∈ ps, AllSeparate c.node c.node a.holders) :
    AllSeparate (c.node + 1) c.node (passInput c ps summary).1.holders := by
  unfold passInput
  split
  · exact (enter (((entry c.body hb.params c.node c.node).atHeader _).entering _) _ hs).keys _
  · have hj : AllSeparate c.node c.node (joinEdges (ps.map (·.holders))) := by
      apply joined
      intro hs' hm
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hm
      exact h s hs'
    split
    · exact (enter ((hj.atHeader _).entering _) _ hs).keys _
    · exact fun x hx => (hj x hx).weaken (Nat.le_succ _) (Nat.le_refl _)

theorem pass_separate (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) {b : Body Ty} (hb : BodyNamed b)
    {extra : Summaries Ty} (hex : ∀ j, SummaryPlain (summaryAt extra j)) (j : Nat) (hj : j < b.nodes.length) :
    let p := runPass tc pr b extra
    AllSeparate (j + 1) j (input tc pr b extra p j).1.holders ∧
      AllSeparate (j + 1) (j + 1) (output tc pr b extra p j).1.holders := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    let p := runPass tc pr b extra
    have hi : AllSeparate (j + 1) j (input tc pr b extra p j).1.holders := by
      apply input_separate (ctxAt tc pr b j) hb (hex j)
      intro a ha
      obtain ⟨i, hm, he⟩ := List.mem_filterMap.mp ha
      have lt := earlier hm
      have le := Nat.lt_trans lt hj
      rw [(recorded tc pr b extra le).after] at he
      have eq : (output tc pr b extra p i).1 = a := Option.some.inj he
      rw [← eq]
      exact fun x hx => ((ih i lt le).2 x hx).weaken lt lt
    refine ⟨hi, ?_⟩
    unfold output
    rw [passEvents_fst]
    refine AllSeparate.events (fun x hx => (hi x hx).weaken (Nat.le_refl _) (Nat.le_succ _)) _ _ ?_
    intro e he
    rw [List.getElem?_eq_getElem hj] at he
    exact hb.events _ (List.getElem_mem hj) e he

theorem next_plain (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) {b : Body Ty} (hb : BodyNamed b)
    {extra : Summaries Ty} (hex : ∀ j, SummaryPlain (summaryAt extra j)) :
    ∀ j, SummaryPlain (summaryAt (nextSummaries b (runPass tc pr b extra) extra) j) := by
  intro j
  by_cases hj : j ∈ heads b
  · have hj' := head_lt hj
    rw [next_at hj (recorded tc pr b extra hj').before]
    apply (hex j).keep
    apply (hex j).header
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hm, he⟩ := List.mem_filterMap.mp ha0
    have lt := List.mem_range.mp (List.mem_filter.mp hm).1
    rw [(recorded tc pr b extra lt).after] at he
    simp only [Option.bind_some, id, Option.some.injEq] at he
    subst a0
    exact (pass_separate tc pr hb hex i lt).2.summary _ _
  · have hn : (nextSummaries b (runPass tc pr b extra) extra).find? (·.1 == j) = none := by
      apply List.find?_eq_none.mpr
      intro pair h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have : i ≠ j := fun e => hj (e ▸ hi)
      simp [this]
    unfold summaryAt
    rw [hn]
    intro x hx
    simp at hx

theorem settle_plain (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) {b : Body Ty} (hb : BodyNamed b)
    (fuel : Nat) {extra : Summaries Ty} (hex : ∀ j, SummaryPlain (summaryAt extra j)) :
    ∀ j, SummaryPlain (summaryAt (settle tc pr b fuel extra).2.1 j) := by
  induction fuel generalizing extra with
  | zero => exact hex
  | succ n ih =>
    intro j
    rw [settle]
    split
    · exact hex j
    · exact ih (next_plain tc pr hb hex) j

/-- The state on entry to a node keeps the identities of key sets apart from
those of targets. -/
theorem analysis_separate {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty} (hb : BodyNamed b)
    {j : Nat} {a : AState Ty} (ha : (analyzeBody tc pr b).pass.ins[j]? = some (some a)) :
    AllSeparate (j + 1) j a.holders := by
  let extra := (settle tc pr b (summaryFuel b) []).2.1
  have hp : (analyzeBody tc pr b).pass = runPass tc pr b extra := settle_pass tc pr b (summaryFuel b) []
  have hex : ∀ j, SummaryPlain (summaryAt extra j) :=
    settle_plain tc pr hb (summaryFuel b) (fun _ x hx => by simp [summaryAt] at hx)
  rw [hp] at ha
  have len : (runPass tc pr b extra).ins.length = b.nodes.length :=
    (recorded_first tc pr b extra _ (Nat.le_refl _)).1
  have hj := (List.getElem?_eq_some_iff.mp ha).1
  rw [len] at hj
  rw [(recorded tc pr b extra hj).before] at ha
  rw [← Option.some.inj (Option.some.inj ha)]
  exact (pass_separate tc pr hb hex j hj).1

end

end SelectorIdentities
end Kernel
