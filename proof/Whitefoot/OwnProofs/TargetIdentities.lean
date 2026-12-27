import Whitefoot.OwnProofs.Joins

/-!
# Part L4, block D, part 5c2. Target identities at heads and across edges [REF-1]

An event may pass a cover to another holder and extend its suffix. Only
entering a head can introduce an identity. Thus on entry the identities
of this head still belong to their own holders, even on a backedge.
-/

namespace Kernel
namespace TargetIdentities

open Joins

variable {Ty : Type} {n j : Nat} {a : AState Ty} {xs ys : List (Holder Ty)}

/-! ## Events keep the upper bound on identities -/

def Below (n : Nat) : Loc Ty → Prop
  | .path _ => True
  | .cover _ t _ _ => t.1 < n

def HoldersBelow (n : Nat) (xs : List (Holder Ty)) : Prop :=
  ∀ x ∈ xs, ∀ l ∈ x.targets, Below n l

def IdsBelow (n : Nat) (a : AState Ty) : Prop := HoldersBelow n a.holders

theorem IdsBelow.weaken (ha : IdsBelow n a) (h : n ≤ j) : IdsBelow j a := by
  intro x hx l hl
  cases l with
  | path => trivial
  | cover => exact Nat.lt_of_lt_of_le (ha x hx _ hl) h

theorem IdsBelow.bind (ha : IdsBelow n a) (x : String) : IdsBelow n (a.bind x) := ha

theorem IdsBelow.kill (ha : IdsBelow n a) (x : String) : IdsBelow n (a.kill x) := ha

theorem IdsBelow.exit (ha : IdsBelow n a) (ns : List String) : IdsBelow n (a.exit ns) :=
  fun x hx => ha x (List.mem_filter.mp hx).1

theorem IdsBelow.bindRef (ha : IdsBelow n a) (x : String) {ls : List (Loc Ty)}
    (hl : ∀ l ∈ ls, Below n l) (subjects : RefSubjects Ty := {}) {capturedRange : Bool} {deps : List (SelectionDep Ty)} :
    IdsBelow n (a.bindRef x ls subjects capturedRange deps) := by
  intro g hg
  rcases List.mem_append.mp hg with hm | hm
  · exact ha g (List.mem_filter.mp hm).1
  · rw [List.mem_singleton.mp hm]
    exact hl

theorem entry (b : Body Ty) (n : Nat) : IdsBelow n (entryState b) := by
  unfold entryState
  apply fold_inv (IdsBelow n) (by simp [IdsBelow, HoldersBelow])
  rintro s hs ⟨x, _, m⟩ _
  cases m with
  | own => exact hs
  | ref => exact hs.bindRef x (by simp [Below])

theorem Below.extend {l : Loc Ty} (h : Below n l) (ss : List (StepR Ty)) :
    Below n (l.extend ss) := by
  cases l <;> exact h

theorem IdsBelow.resolve (ha : IdsBelow n a) (p : RPlace Ty) :
    ∀ l ∈ Kernel.resolve a p, Below n l := by
  unfold Kernel.resolve
  split
  · split
    · rename_i g hg
      intro l hl
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      exact (ha g (List.mem_of_find?_eq_some hg) u hu).extend _
    · simp [Below]
  · simp [Below]

variable [DecidableEq Ty]

theorem IdsBelow.invalidate (ha : IdsBelow n a) (c : Ctx Ty) (e : InvEv (Loc Ty) String) (why : String) :
    IdsBelow n (a.invalidate c e why) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split <;> exact ha y hy

theorem IdsBelow.write (ha : IdsBelow n a) (c : Ctx Ty) (p : RPlace Ty) :
    IdsBelow n (writeEffect c a p) := by
  unfold writeEffect
  split
  · exact ha
  · exact fold_inv (IdsBelow n) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem IdsBelow.consume (ha : IdsBelow n a) (c : Ctx Ty) (p : RPlace Ty) :
    IdsBelow n (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · rename_i x _
    exact (ha.invalidate _ _ _).kill x
  · exact fold_inv (IdsBelow n) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem IdsBelow.leaf (ha : IdsBelow n a) (c : Ctx Ty) (l : Leaf Ty) :
    IdsBelow n (useLeaf c a l).1 := by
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

theorem IdsBelow.leaves (ha : IdsBelow n a) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    IdsBelow n (useLeaves c a ls).1 := by
  unfold useLeaves
  apply fold_inv (fun z : AState Ty × List OwnRejection => IdsBelow n z.1) ha
  rintro ⟨s, rs⟩ hs l _
  exact hs.leaf c l

theorem IdsBelow.window (ha : IdsBelow n a) (c : Ctx Ty) (p : RPlace Ty) (w : Ty)
    (f : Loc Ty → Loc Ty → Bool) : IdsBelow n (endWindowRefs c a p w f) := by
  unfold endWindowRefs
  exact fold_inv (IdsBelow n) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem IdsBelow.call (ha : IdsBelow n a) (c : Ctx Ty) (args : List (Arg Ty)) (ws : List (RPlace Ty))
    (d : Option String) : IdsBelow n (callStep c a args ws d).1 := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : IdsBelow n z.1 := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => IdsBelow n pair.1) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact hs.leaf c l
    | ref => exact hs
  cases z with
  | mk s rs =>
    have hw : IdsBelow n (ws.foldl (writeEffect c) s) :=
      fold_inv (IdsBelow n) (show IdsBelow n s from hz) (fun _ h _ _ => h.write _ _)
    cases d <;> simp only
    · exact fold_inv (IdsBelow n) hw (fun _ h _ _ => h.window _ _ _ _)
    · apply IdsBelow.bind
      apply IdsBelow.write
      exact fold_inv (IdsBelow n) hw (fun _ h _ _ => h.window _ _ _ _)

theorem IdsBelow.pop (ha : IdsBelow n a) (c : Ctx Ty) (p : RPlace Ty) (x : String) :
    IdsBelow n (popStep c a p x).1 := by
  unfold popStep
  split
  · exact ha
  · split
    · exact ((ha.window _ _ _ _).write _ _).bind _
    · have noted : IdsBelow n (a.recordWrite (Kernel.resolve a p)) := ha
      exact ((noted.invalidate _ _ _).write _ _).bind _

theorem IdsBelow.form (ha : IdsBelow n a) (c : Ctx Ty) (x : String) (p : RPlace Ty) :
    IdsBelow n (formRef c a x p).1 := by
  unfold formRef
  split
  · exact ha
  · exact ha.bindRef x (ha.resolve p) _

theorem IdsBelow.event (ha : IdsBelow n a) (c : Ctx Ty) (e : Ev Ty) :
    IdsBelow n (evStep c a e).1 := by
  cases e with
  | init | share => exact ((ha.leaves _ _).write _ _).bind _
  | close x y => exact ((ha.leaves c [.use (wholeOf y) .move]).write _ _).bind _
  | joinOne | input | handle => exact (ha.write _ _).bind _
  | atomicBegin x _ _ =>
    show IdsBelow n (a.bindRef x [.path ⟨.state x, []⟩])
    exact ha.bindRef x (by simp [Below])
  | atomicEnd => exact ha.invalidate _ _ _
  | assign p s =>
    have h := ha.leaves c s.leaves
    simp only [evStep]
    split <;> first | exact h | skip
    split <;> first | exact h | exact h.write _ _ | exact (h.bind _).write _ _
  | update p f args ws =>
    have h := ha.call c args ws none
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact h | exact h.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact (ha.write _ _).write _ _
  | read | test | storeRef | branch | transfer | join => exact ha
  | start _ args _ => exact ha.leaves c args
  | formRef x p => exact ha.form c x p
  | formEntries x p _ _ =>
    simp only [evStep]
    split
    · unfold AState.bindEntries
      apply ha.bindRef
      intro l hl
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      exact (ha.resolve p u hu).extend _
    all_goals exact ha
  | formRange x p lo hi =>
    simp only [evStep, formRange]
    split
    · exact ha
    · exact ha.form c x _
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · unfold selectRef
      apply fold_inv (IdsBelow n) ha
      rintro s hs ⟨x, i⟩ _
      apply hs.bindRef (subjects := _)
      intro l hl
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      exact (ha.resolve p u hu).extend _
  | select | destructure =>
    simp only [evStep]
    apply fold_inv (IdsBelow n) (ha.leaf c _)
    exact fun _ h _ _ => (h.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c ((s.map Src.leaves).getD [])
  | pop => exact ha.pop _ _ _
  | scopeExit => exact (ha.invalidate _ _ _).exit _

/-! ## Forward edges and entry to a head -/

theorem HoldersBelow.join (hx : HoldersBelow n xs) (hy : HoldersBelow n ys) :
    HoldersBelow n (joinHolders xs ys) := by
  intro x hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    split
    · rename_i v hv
      intro l hl
      change l ∈ (u.targets ++ v.targets).eraseDups at hl
      exact (List.mem_append.mp (List.mem_eraseDups.mp hl)).elim
        (hx u hu l) (hy v (List.mem_of_find?_eq_some hv) l)
    · exact hx u hu
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    exact hy v (List.mem_filter.mp hv).1

theorem joined {es : List (List (Holder Ty))} (h : ∀ hs ∈ es, HoldersBelow n hs) :
    HoldersBelow n (joinEdges es) := by
  cases es with
  | nil => simp [joinEdges, HoldersBelow]
  | cons xs es =>
    exact fold_inv (HoldersBelow n) (h xs (by simp)) (fun _ g ys hy => g.join (h ys (by simp [hy])))

end TargetIdentities

namespace TargetIdentities

open Joins

variable {Ty : Type} {j : Nat} {xs : List (Holder Ty)} {name : String} {rb : List String}

/-- Before the events at `j`, a cover of this head still describes its
holder's own selection. For a variable the loop may rebind, every cover
is of this head, so any location selected on arrival can witness sharing. -/
def OwnAt (j : Nat) (rb : List String) (name : String) : Loc Ty → Prop
  | .path _ => True
  | .cover _ t suf _ => t.1 ≤ j ∧ (t.1 = j → t.2 = name ∧ suf = []) ∧ (name ∈ rb → t.1 = j)

def TargetsAt (j : Nat) (rb : List String) (name : String) (ls : List (Loc Ty)) : Prop :=
  ∀ l ∈ ls, OwnAt j rb name l

def OnEntry (j : Nat) (rb : List String) (xs : List (Holder Ty)) : Prop :=
  ∀ x ∈ xs, TargetsAt j rb x.name x.targets

theorem Below.own {l : Loc Ty} (h : Below j l) (hn : name ∉ rb) : OwnAt j rb name l := by
  cases l with
  | path => trivial
  | cover =>
    exact ⟨Nat.le_of_lt h, fun he => absurd he (Nat.ne_of_lt h), fun hm => (hn hm).elim⟩

theorem OnEntry.below {a : AState Ty} (h : OnEntry j rb a.holders) : IdsBelow (j + 1) a := by
  intro x hx l hl
  cases l with
  | path => trivial
  | cover => exact Nat.lt_succ_of_le (h x hx _ hl).1

variable [DecidableEq Ty]

theorem HoldersBelow.atHeader (h : HoldersBelow j xs) (rb : List String) :
    OnEntry j rb (xs.map (Holder.atHeader j rb)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [Holder.atHeader_name]
  unfold Holder.atHeader
  split
  · intro l hl
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
    cases u <;> simp [Loc.atHeader, OwnAt]
  · rename_i hn
    exact fun l hl => (h y hy l hl).own (fun hm => hn (List.contains_iff_mem.mpr hm))

/-- The incoming location may come from any summary. A cover added for
a new root and a cover made by shortening both take the head's identity. -/
theorem TargetsAt.add {ls : List (Loc Ty)} (h : TargetsAt j rb name ls) (l : Loc Ty) :
    TargetsAt j rb name (contribute (j, name) ls l) := by
  unfold contribute
  split
  · exact h
  let same := ls.filter (·.root == l.root)
  let cov : Loc Ty := .cover ⟨l.root, anchor same l.known.steps⟩ (j, name) []
    (l.crossed.or (crossedAny same))
  change TargetsAt j rb name (if same.isEmpty then ls ++ [l.asOwn (j, name)] else
    if same == [cov] then ls else ls.filter (·.root != l.root) ++ [cov])
  split
  · intro u hu
    rcases List.mem_append.mp hu with hm | hm
    · exact h u hm
    · rw [List.mem_singleton.mp hm]
      cases l <;> simp [Loc.asOwn, OwnAt]
  split
  · exact h
  · intro u hu
    rcases List.mem_append.mp hu with hm | hm
    · exact h u (List.mem_filter.mp hm).1
    · rw [List.mem_singleton.mp hm]
      exact ⟨Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem OnEntry.entering (h : OnEntry j rb xs) (names : List String) :
    OnEntry j rb (xs.map (Holder.joinEntering j names)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [Holder.joinEntering_name]
  exact joinEntering_inv (I := TargetsAt j rb y.name) j names y (h y hy)
    (by simp [TargetsAt]) (fun _ hs l _ => hs.add l)

theorem OnEntry.keys (h : OnEntry j rb xs) (names : List String) :
    OnEntry j rb (xs.map (Holder.joinKeySets j names)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [Holder.joinKeySets_name, Holder.joinKeySets_targets]
  exact h y hy

theorem enter (h : OnEntry j rb xs) (live : List String) (summary : List (Holder Ty)) :
    OnEntry j rb (enterHolders j live xs summary) := by
  intro x hx
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hx
  cases hf : summary.find? (·.name == e.name) with
  | none =>
    simp only [hf] at eq
    subst x
    exact h e he
  | some g =>
    simp only [hf] at eq
    subst x
    exact fold_inv (TargetsAt j rb e.name) (h e he) (fun _ hs l _ => hs.add l)

theorem input_ids (c : Ctx Ty) {ps : List (AState Ty)} (summary : List (Holder Ty))
    (h : ∀ a ∈ ps, IdsBelow c.node a) :
    OnEntry c.node (reboundAt c.body c.node) (passInput c ps summary).1.holders := by
  unfold passInput
  split
  · have seed : HoldersBelow c.node (entryState c.body).holders := entry c.body c.node
    exact (enter ((seed.atHeader _).entering _) _ summary).keys _
  · have hj : HoldersBelow c.node (joinEdges (ps.map (·.holders))) := by
      apply joined
      intro hs hm
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
      exact h s hs
    split
    · exact (enter ((hj.atHeader _).entering _) _ summary).keys _
    · rename_i hh
      have hrb : reboundAt c.body c.node = [] := by
        unfold reboundAt
        rw [ite_eq_right hh]
      rw [hrb]
      exact fun x hx l hl => (hj x hx l hl).own (by simp)

/-- Every pass has the property, including the one chosen by `settle`.
Only earlier nodes can supply identities through the forward edges. -/
theorem pass_ids (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (j : Nat) (hj : j < b.nodes.length) :
    let p := runPass tc pr b extra
    OnEntry j (reboundAt b j) (input tc pr b extra p j).1.holders ∧
      IdsBelow (j + 1) (output tc pr b extra p j).1 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    let p := runPass tc pr b extra
    have hi : OnEntry j (reboundAt b j) (input tc pr b extra p j).1.holders := by
      apply input_ids (ctxAt tc pr b j) (summaryAt extra j)
      intro a ha
      obtain ⟨i, hm, he⟩ := List.mem_filterMap.mp ha
      have lt := earlier hm
      have le := Nat.lt_trans lt hj
      rw [(recorded tc pr b extra le).after] at he
      have eq : (output tc pr b extra p i).1 = a := Option.some.inj he
      rw [← eq]
      exact (ih i lt le).2.weaken lt
    refine ⟨hi, ?_⟩
    unfold output passEvents
    apply fold_inv (init := ((input tc pr b extra p j).1, []))
      (fun z : AState Ty × List OwnRejection => IdsBelow (j + 1) z.1) hi.below
    intro z hz e _
    exact hz.event _ e

theorem analysis_input {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty} {a : AState Ty}
    (ha : (analyzeBody tc pr b).pass.ins[j]? = some (some a)) :
    j < b.nodes.length ∧ OnEntry j (reboundAt b j) a.holders := by
  let extra := (settle tc pr b (summaryFuel b) []).2.1
  have hp : (analyzeBody tc pr b).pass = runPass tc pr b extra :=
    settle_pass tc pr b (summaryFuel b) []
  rw [hp] at ha
  have len : (runPass tc pr b extra).ins.length = b.nodes.length :=
    (recorded_first tc pr b extra _ (Nat.le_refl _)).1
  have hj := (List.getElem?_eq_some_iff.mp ha).1
  rw [len] at hj
  rw [(recorded tc pr b extra hj).before] at ha
  rw [← Option.some.inj (Option.some.inj ha)]
  exact ⟨hj, (pass_ids tc pr b extra j hj).1⟩

theorem analysis_output {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty} {a : AState Ty}
    (ha : ((analyzeBody tc pr b).pass.outs[j]?).bind id = some a) : IdsBelow (j + 1) a := by
  let extra := (settle tc pr b (summaryFuel b) []).2.1
  have hp : (analyzeBody tc pr b).pass = runPass tc pr b extra :=
    settle_pass tc pr b (summaryFuel b) []
  rw [hp] at ha
  have len : (runPass tc pr b extra).outs.length = b.nodes.length :=
    (recorded_first tc pr b extra _ (Nat.le_refl _)).2.1
  have hj : j < b.nodes.length := by
    rw [← len]
    cases h : (runPass tc pr b extra).outs[j]? with
    | none => simp [h] at ha
    | some s => exact (List.getElem?_eq_some_iff.mp h).1
  rw [(recorded tc pr b extra hj).after] at ha
  have eq : (output tc pr b extra (runPass tc pr b extra) j).1 = a := Option.some.inj ha
  rw [← eq]
  exact (pass_ids tc pr b extra j hj).2

end TargetIdentities

theorem targetIdentitiesOwn : TargetIdentitiesOwn := by
  intro C P Ty code dec R fn j a _ _ hs x hx p t suf crossed hl
  cases hb : R.prog[fn]? with
  | none => simp [Realized.stateAt, Realized.outAt, Realized.analysis, hb] at hs
  | some b =>
    by_cases hi : R.stateAt fn j = some a
    · have h := (TargetIdentities.analysis_input (Realized.ins_of_stateAt hb hi)).2
      have own := h x hx (.cover p t suf crossed) hl
      exact ⟨own.1, fun _ => own.2.1⟩
    · have ho := hs.resolve_left hi
      simp only [Realized.outAt, Realized.analysis, hb, Option.map_some, Option.bind_some] at ho
      have h := TargetIdentities.analysis_output ho
      exact ⟨Nat.le_of_lt_succ (h x hx (.cover p t suf crossed) hl), fun e => (hi e).elim⟩

namespace TargetIdentities

/-! ## The map on arrival -/

/-- Take this node's identities anew from their holders in the same store. -/
def renew (k : Nat) (store : Store) (act : ActId) (G : TargetMap) : TargetMap :=
  fun t => if t.1 = k then (store.root? (.binding act t.2)).bind Held.sel? else G t

variable {Ty : Type} {tc : TypeCells Ty} {val val' : Valuation}
  {store : Store} {act : ActId} {G : TargetMap} {k : Nat} {held : Held}

/-! The arrival valuation preserves the symbols in the suffix of a
non-rebound cover. These determine both the selection and the length
checks at each step from the old map's selection. -/

theorem formation_congr (sel : Sel) (s : StepR Ty) (h : ∀ i ∈ s.syms, val' i = val i) :
    formationStep tc val' store sel s = formationStep tc val store sel s := by
  have hb : sel.stepBound tc val' store s = sel.stepBound tc val store s := by
    cases s with
    | index t i | segment t i =>
      exact congrArg (fun k : Nat => (sel.len? store).any fun n => decide (k < n))
        (h i (by simp [StepR.syms]))
    | range t lo hi =>
      exact congrArg (fun k : Nat => (sel.len? store).any fun n => decide (k ≤ n))
        (h hi (by simp [StepR.syms]))
    | page t i => exact congrArg (fun k => sel.pageBound tc store t k) (h i (by simp [StepR.syms]))
    | _ => rfl
  unfold formationStep
  rw [hb, stepShaped_congr sel s h, selStep_congr sel s h]

theorem stepsFrom_congr (sel : Sel) (ss : List (StepR Ty))
    (h : ∀ i ∈ ss.flatMap StepR.syms, val' i = val i) :
    stepsFrom tc val' store sel ss = stepsFrom tc val store sel ss := by
  unfold stepsFrom
  generalize some sel = init
  induction ss generalizing init with
  | nil => rfl
  | cons s ss ih =>
    have hs : ∀ i ∈ s.syms, val' i = val i := fun i hi =>
      h i (List.mem_flatMap.mpr ⟨s, List.mem_cons_self, hi⟩)
    have hb : (init.bind fun x => formationStep tc val' store x s) =
        (init.bind fun x => formationStep tc val store x s) := by
      cases init with
      | none => rfl
      | some x => exact formation_congr x s hs
    simp only [List.foldl_cons, hb]
    apply ih
    intro i hi
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨u, List.mem_cons_of_mem _ hu, hm⟩)

section
variable [DecidableEq Ty] {rt : Root → Option Ty}

theorem bases_congr (ss : List (StepR Ty)) (z : Option Sel)
    (he : ∀ i ∈ ss.flatMap StepR.syms, val' i = val i) :
    basesTyped tc val' store rt z ss = basesTyped tc val store rt z ss := by
  induction ss generalizing z with
  | nil => rfl
  | cons a ss ih =>
    have first : ∀ i ∈ a.syms, val' i = val i :=
      fun i hi => he i (List.mem_flatMap.mpr ⟨a, List.mem_cons_self, hi⟩)
    have rest : ∀ i ∈ ss.flatMap StepR.syms, val' i = val i := by
      intro i hi
      obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hi
      exact he i (List.mem_flatMap.mpr ⟨b, List.mem_cons_of_mem _ hb, hm⟩)
    cases z with
    | none => rfl
    | some y => simp only [basesTyped, selStep_congr y a first, ih _ rest]

theorem bases_prefix {ss : List (StepR Ty)} (tail : List (StepR Ty)) (z : Option Sel)
    (h : basesTyped tc val store rt z (ss ++ tail) = true) :
    basesTyped tc val store rt z ss = true := by
  induction ss generalizing z with
  | nil => rfl
  | cons a ss ih =>
    cases z with
    | none => contradiction
    | some y =>
      simp only [List.cons_append, basesTyped, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ h.2⟩

open Joins in
theorem bases_header {g : String} {r : SRoot} {pre : List StepTag}
    {ss : List (StepR Ty)} (z : Option Sel) (ha : HeaderAgree val' val k g r pre ss) :
    basesTyped tc val' store rt z (headerSteps k g r pre ss) = basesTyped tc val store rt z ss := by
  induction ss generalizing pre z with
  | nil => rfl
  | cons a ss ih =>
    simp only [HeaderAgree] at ha
    cases z with
    | none => rfl
    | some y =>
      have eq : RowEdit.slotBase tc store rt y (a.atHeader k g r pre) =
          RowEdit.slotBase tc store rt y a := by cases a <;> rfl
      simp only [headerSteps, basesTyped, eq, selStep_atHeader y a ha.1, ih _ ha.2]

open Joins in
theorem known_header (k : Nat) (g : String) (l : Loc Ty) :
    (l.atHeader k g).knownTyped tc (headerVal k g l.known val) store rt act =
      l.knownTyped tc val store rt act := by
  unfold Loc.knownTyped
  rw [known_atHeader]
  exact bases_header _ (headerVal_agrees k g l.known val 0 [] l.known.steps rfl rfl)

open Joins in
theorem stable_known (tc : TypeCells Ty) (val : Valuation) (store : Store) (rt : Root → Option Ty)
    (act : ActId) (ts : List Place) (base : Option RunBase) :
    Stable (fun l => Joins.Resolved l ∧
      (locHolds tc val store act l ts base && l.knownTyped tc val store rt act) = true) := by
  intro t l p _ h hr hp hm
  obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp h.2
  obtain ⟨hd, hs⟩ := stable_holds tc val store act ts base (t := t) (l := l) (p := p) ⟨h.1, hh⟩ hr hp hm
  refine ⟨hd, Bool.and_eq_true_iff.mpr ⟨hs, ?_⟩⟩
  obtain ⟨tail, eq⟩ := hp
  unfold Loc.knownTyped at ht
  rw [← eq, ← hr] at ht
  exact bases_prefix tail _ ht

/-- What the old map must still supply after a transfer. A cover introduced
by shortening at this node owes nothing to the old map. -/
def ReadsAway (k : Nat) (tc : TypeCells Ty) (val : Valuation) (store : Store) (rt : Root → Option Ty) (G : TargetMap)
    (held : Held) : Loc Ty → Prop
  | .path _ => True
  | .cover p t suf crossed => t.1 ≠ k → Loc.typedBelow tc val store rt G held (.cover p t suf crossed) = true

theorem readsAway {l : Loc Ty} (h : l.typedBelow tc val store rt G held = true) :
    ReadsAway k tc val store rt G held l := by
  cases l with
  | path => trivial
  | cover => exact fun _ => h

theorem ReadsAway.carried {l : Loc Ty} (h : ReadsAway k tc val store rt G held l)
    (he : ∀ i ∈ l.syms, val' i = val i) : ReadsAway k tc val' store rt G held l := by
  cases l with
  | path => trivial
  | cover p t suf _ =>
    intro hn
    have old := h hn
    have hs : ∀ i ∈ suf.flatMap StepR.syms, val' i = val i :=
      fun i hi => he i (List.mem_append.mpr (.inr hi))
    cases hg : G t with
    | none => simp [Loc.typedBelow, Loc.readsBelow, hg] at old
    | some sel =>
      have eq := stepsFrom_congr (tc := tc) (store := store) sel suf hs
      have eb := bases_congr (tc := tc) (store := store) (rt := rt) suf (some sel) hs
      simpa only [Loc.typedBelow, Loc.readsBelow, hg, eq, eb] using old

theorem OwnAt.rebound {name : String} {rb : List String} {l : Loc Ty}
    (h : OwnAt k rb name l) (hm : name ∈ rb) : ReadsAway k tc val store rt G held l := by
  cases l with
  | path => trivial
  | cover => exact fun hne => (hne (h.2.2 hm)).elim

theorem reads_renewed {name : String} {rb : List String} {l : Loc Ty} {ts : List Place}
    (hr : store.root? (.binding act name) = some held) (ht : held.targets = some ts)
    (hwf : rangesWellFormed store = true)
    (own : OwnAt k rb name l) (h : ReadsAway k tc val store rt G held l) :
    l.typedBelow tc val store rt (renew k store act G) held = true := by
  cases l with
  | path => rfl
  | cover p t suf _ =>
    by_cases he : t.1 = k
    · obtain ⟨hn, hs⟩ := own.2.1 he
      subst suf
      have ok := List.all_eq_true.mp hwf _ (ov_root?_mem hr)
      cases held <;>
        simp [Loc.typedBelow, basesTyped, Loc.readsBelow, renew, he, hn, hr, Held.sel?, Sel.wellFormed, stepsFrom,
          Sel.matchesCapture, Held.base, Held.targets] at ht ⊢
      exact ok
    · simpa only [Loc.typedBelow, Loc.readsBelow, renew, ite_eq_right he] using h he

end

end TargetIdentities

namespace Joins

open TargetIdentities

/-- One holder of a state whose targets are shared has its targets shared. -/
theorem shares_holder {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {store : Store}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {G : TargetMap} {a : AState Ty}
    (hs : targetsShared tc val store rt b act G a = true) {y : Holder Ty} (hy : y ∈ a.holders) :
    targetsShared tc val store rt b act G { holders := [y] } = true := by
  unfold targetsShared at hs ⊢
  apply List.all_eq_true.mpr
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact List.all_eq_true.mp hs y hy

/-- For a variable the loop may rebind, the header valuation witnesses
a qualified path and all its covers read from the renewed map. For
every other variable, retain the particular witness that read below the
old map and transport both its anchor and its suffix. Only the holders that
stay valid need their targets shared before. -/
theorem Transfer.shares {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val val' : Valuation}
    {store : Store} {act : ActId} {G : TargetMap} {k : Nat} {o a : AState Ty} {allow : SRoot → Prop}
    {rb : List String} {b : Body Ty} {rootTy : Root → Option Ty}
    (tr : Transfer k (o.atHeader k rb) a) (hg : Good allow o) (hi : OnEntry k rb a.holders)
    (hc : CapturesCarried tc rb a val val' store act) (hwf : rangesWellFormed store = true)
    (layouts : HeaderLayouts tc rb a val' store rootTy act)
    (hs : ∀ y ∈ o.holders, y.invalid = none → (∃ x ∈ a.holders, x.invalid = none ∧ x.name = y.name) →
      targetsShared tc val store rootTy b act G { holders := [y] } = true) :
    targetsShared tc val' store rootTy b act (renew k store act G) a = true := by
  unfold targetsShared at hs ⊢
  apply List.all_eq_true.mpr
  intro x hx
  cases hv : x.invalid with
  | some _ => simp
  | none =>
    obtain ⟨y', hy', hn, hvy, ht⟩ := tr.refs x hx hv
    have mem : y' ∈ o.holders.map (Holder.atHeader k rb) := hy'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    rw [Holder.atHeader_name] at hn
    rw [Holder.atHeader_invalid] at hvy
    have hr := List.all_eq_true.mp (hs y hy hvy ⟨x, hx, hv, hn.symm⟩) y (List.mem_singleton_self y)
    obtain ⟨held, ts, he, hts⟩ : ∃ held ts, store.root? (.binding act x.name) = some held ∧
        held.targets = some ts := by
      simp only [hvy, hn, Option.isSome_none, Bool.false_or] at hr
      cases he : store.root? (.binding act x.name) with
      | none => simp [he] at hr
      | some held =>
        cases hts : held.targets with
        | none => simp [he, hts] at hr
        | some ts => exact ⟨held, ts, rfl, hts⟩
    simp only [Option.isSome_none, Bool.false_or, he, hts]
    simp only [hvy, hn, Option.isSome_none, Bool.false_or, he, hts] at hr
    rcases Bool.or_eq_true_iff.mp hr with frozen | hr
    · exact Bool.or_eq_true_iff.mpr (.inl frozen)
    obtain ⟨qualified, hit⟩ := Bool.and_eq_true_iff.mp hr
    obtain ⟨l, hl, hw⟩ := List.any_eq_true.mp hit
    obtain ⟨hh, hb⟩ := Bool.and_eq_true_iff.mp hw
    have hd := (hg.holders.paths y hy l hl).known
    have mark : y.targets.any (Loc.mayWord b) = true → x.targets.any (Loc.mayWord b) = true := by
      rw [← marks_atHeader k rb]
      intro m
      obtain ⟨u, hu, m⟩ := List.any_eq_true.mp m
      obtain ⟨z, hz, m⟩ := ht.1 (stable_mayWord b) ⟨u, hu, m⟩
      exact List.any_eq_true.mpr ⟨z, hz, m⟩
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    refine Bool.and_eq_true_iff.mpr ⟨qualified_moved hn mark qualified, List.any_eq_true.mpr ?_⟩
    by_cases hm : x.name ∈ rb
    · have hmy : rb.contains y.name = true := by rw [hn]; exact List.contains_iff_mem.mpr hm
      have conv : l.atHeader k y.name ∈ (y.atHeader k rb).targets := by
        unfold Holder.atHeader
        rw [ite_eq_left hmy]
        exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
      let v := headerVal k y.name l.known val
      have kept : (locHolds tc v store act (l.atHeader k y.name) ts held.base &&
          (l.atHeader k y.name).knownTyped tc v store rootTy act) = true := by
        unfold v
        rw [locHolds_atHeader, known_header]
        exact hh
      obtain ⟨u, hu, _, sel⟩ := ht.1 (stable_known tc v store rootTy act ts held.base (t := (k, x.name)))
        ⟨l.atHeader k y.name, conv, resolved_atHeader hd, kept⟩
      have located := layouts x hx hv hm ⟨v, by
        simp only [holderLocated, he, hts]
        exact List.any_eq_true.mpr ⟨u, hu, sel⟩⟩
      simp only [holderLocated, he, hts] at located
      obtain ⟨z, hz, valid⟩ := List.any_eq_true.mp located
      have own := hi x hx z hz
      exact ⟨z, hz, Bool.and_eq_true_iff.mpr ⟨valid, reads_renewed he hts hwf own (own.rebound hm)⟩⟩
    · have hmy : ¬ rb.contains y.name = true := fun e => hm (hn ▸ List.contains_iff_mem.mp e)
      have same : y.atHeader k rb = y := by
        unfold Holder.atHeader
        rw [ite_eq_right hmy]
      rw [same] at ht
      let Q := fun u : Loc Ty =>
        (Resolved u ∧ (locHolds tc val store act u ts held.base &&
          u.knownTyped tc val store rootTy act) = true) ∧ ReadsAway k tc val store rootTy G held u
      have keep : StableAt (k, x.name) Q := by
        intro u p _ hu root pre hm
        exact ⟨stable_known tc val store rootTy act ts held.base (t := (k, x.name)) hu.1 root pre hm,
          fun hne => (hne rfl).elim⟩
      obtain ⟨u, hu, ⟨_, hh'⟩, hb'⟩ := ht.1 keep
        ⟨l, hl, ⟨hd, hh⟩, readsAway hb⟩
      have hval := ((hc x hx hv).2 hm).1 u hu
      have syms : ∀ i ∈ u.known.steps.flatMap StepR.syms, val' i = val i :=
        fun i h => hval i (Loc.mem_syms_of_known h)
      refine ⟨u, hu, Bool.and_eq_true_iff.mpr
        ⟨?_, reads_renewed he hts hwf (hi x hx u hu) (hb'.carried hval)⟩⟩
      unfold Loc.knownTyped at hh' ⊢
      rw [locHolds_congr u ts held.base syms, bases_congr _ _ syms]
      exact hh'

/-- A frame that stays at its node, with the valuation a step carries it to,
reads below its target identities under the map renewed there. -/
theorem shares_stay {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val val' : Valuation}
    {store : Store} {act : ActId} {G : TargetMap} {k : Nat} {a : AState Ty} {rb : List String}
    {b : Body Ty} {rootTy : Root → Option Ty} (hi : OnEntry k rb a.holders)
    (hc : CapturesCarried tc rb a val val' store act) (hwf : rangesWellFormed store = true)
    (layouts : HeaderLayouts tc rb a val' store rootTy act)
    (hs : targetsShared tc val store rootTy b act G a = true) :
    targetsShared tc val' store rootTy b act (renew k store act G) a = true := by
  unfold targetsShared at hs ⊢
  apply List.all_eq_true.mpr
  intro x hx
  have hr := List.all_eq_true.mp hs x hx
  cases hv : x.invalid with
  | some _ => simp
  | none =>
    simp only [hv, Option.isSome_none, Bool.false_or] at hr
    cases he : store.root? (.binding act x.name) with
    | none => simp [he] at hr
    | some held =>
      cases hts : held.targets with
      | none => simp [he, hts] at hr
      | some ts =>
        simp only [he, hts] at hr
        simp only [Option.isSome_none, Bool.false_or, hts]
        rcases Bool.or_eq_true_iff.mp hr with frozen | hr
        · exact Bool.or_eq_true_iff.mpr (.inl frozen)
        obtain ⟨qualified, hit⟩ := Bool.and_eq_true_iff.mp hr
        obtain ⟨l, hl, hw⟩ := List.any_eq_true.mp hit
        obtain ⟨hh, hb⟩ := Bool.and_eq_true_iff.mp hw
        refine Bool.or_eq_true_iff.mpr (.inr ?_)
        refine Bool.and_eq_true_iff.mpr ⟨qualified, List.any_eq_true.mpr ?_⟩
        by_cases hm : x.name ∈ rb
        · have located := layouts x hx hv hm ⟨val, by
            simp only [holderLocated, he, hts]
            exact List.any_eq_true.mpr ⟨l, hl, hh⟩⟩
          simp only [holderLocated, he, hts] at located
          obtain ⟨z, hz, valid⟩ := List.any_eq_true.mp located
          have own := hi x hx z hz
          exact ⟨z, hz, Bool.and_eq_true_iff.mpr ⟨valid, reads_renewed he hts hwf own (own.rebound hm)⟩⟩
        · have hval := ((hc x hx hv).2 hm).1 l hl
          have syms : ∀ i ∈ l.known.steps.flatMap StepR.syms, val' i = val i :=
            fun i h => hval i (Loc.mem_syms_of_known h)
          refine ⟨l, hl, Bool.and_eq_true_iff.mpr
            ⟨?_, reads_renewed he hts hwf (hi x hx l hl) ((readsAway hb).carried hval)⟩⟩
          unfold Loc.knownTyped at hh ⊢
          rw [locHolds_congr l ts held.base syms, bases_congr _ _ syms]
          exact hh

end Joins

/-- An edge keeps the shared targets where the store's ranges are well formed,
from those of the holders that stay valid across it. -/
theorem TargetIdentities.edge_shares {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {fn j k : Nat} {b : Body Ty} {node : Node Ty} {o a : AState Ty} {val val' : Valuation} {store : Store}
    {rootTy : Root → Option Ty} {act : ActId} {G : TargetMap}
    (hc : accepted R.tc R.pr R.prog = true) (hf : programFormed R.tc R.pr R.prog = true)
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (he : k ∈ node.succ ∨ node.back = some k)
    (ho : R.outAt fn j = some o) (ha : R.stateAt fn k = some a)
    (hcarry : CapturesCarried R.tc (reboundAt b k) a val val' store act)
    (hwf : rangesWellFormed store = true)
    (layouts : HeaderLayouts R.tc (reboundAt b k) a val' store rootTy act)
    (hs : ∀ y ∈ o.holders, y.invalid = none → (∃ x ∈ a.holders, x.invalid = none ∧ x.name = y.name) →
      targetsShared R.tc val store rootTy b act G { holders := [y] } = true) :
    targetsShared R.tc val' store rootTy b act (TargetIdentities.renew k store act G) a = true := by
  obtain ⟨ex, hp⟩ := Joins.final_pass hc hf hb
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  simp only [Realized.outAt, Realized.analysis, hb, Option.map_some, Option.bind_some] at ho
  have hin := Realized.ins_of_stateAt hb ha
  have tr := Joins.edge_transfer hp hf hb hn he ho hin
  exact tr.shares (hp.outGood hj ho) (TargetIdentities.analysis_input hin).2 hcarry hwf layouts hs

theorem edgeKeepsSharing : EdgeKeepsSharing := by
  intro C P Ty code dec R fn j k b node o a val val' store trace rootTy act holes releasing G
    hc hf hb hn he ho ha hcarry hagree layouts hs
  have hwf : rangesWellFormed store = true := by
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hagree
    exact hagree.1.2.2.2
  exact ⟨_, TargetIdentities.edge_shares hc hf hb hn he ho ha hcarry hwf layouts
    fun _ hy _ _ => Joins.shares_holder hs hy⟩

theorem startShares : StartShares := by
  intro C P Ty code dec R hr running s strand hst g hg
  let f : Frame P := { point := Code.entry R.code, act := ([], 0), origin := [] }
  let st : Strand P := { id := [], frames := [f] }
  have hm : strand ∈ [st] := List.mem_of_find?_eq_some (show [st].find? (·.id == s) = _ from hst)
  have heq := List.mem_singleton.mp hm
  subst strand
  have hfg : g = f := List.mem_singleton.mp hg
  subst g
  have agree := (startAgrees C P Ty R hr).2 running s st hst
  have hat : R.FrameAgreesAt (Machine.start R.code) [f] f [] (pendingPlaces st.pending) := agree.1
  obtain ⟨fn, j, b, a, hpoint, hb, ha, _⟩ := hat
  have he : R.nodeOf (Code.entry R.code) = some (0, 0) := hr.2.2.2.2.2.2.2.2.2.1
  change R.nodeOf (Code.entry R.code) = _ at hpoint
  rw [he] at hpoint
  cases hpoint
  have hp : entryTakesNothing R.prog = true := hr.2.2.2.2.2.2.2.2.2.2.1
  have hem : b.params = [] := by simpa [entryTakesNothing, hb] using hp
  have hn := (TargetIdentities.analysis_input (Realized.ins_of_stateAt hb ha)).1
  have hin := Realized.stateAt_of (R := R) hb (Joins.entry_empty R.tc (R.pr 0) b hem hn)
  refine ⟨⟨0, 0, b, {}, fun _ => none, he, hb, hin, rfl, ?_, ?_⟩, ?_⟩
  · intro _ member
    cases member
  · rintro q ⟨x, member, _⟩
    rw [hem] at member
    cases member
  · intro fn j b' point body
    have point : R.nodeOf (Code.entry R.code) = some (fn, j) := point
    rw [he] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [hb] at body
    obtain rfl := Option.some.inj body
    refine ⟨fun i x t param => ?_, fun _ _ _ _ _ i u param => ?_⟩
    · rw [hem] at param
      cases param
    · rw [hem] at param
      cases param

end Kernel
