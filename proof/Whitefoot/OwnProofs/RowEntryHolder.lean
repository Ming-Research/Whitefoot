module

public import Whitefoot.OwnProofs.RowEstablished
public import Whitefoot.OwnProofs.LiveTargets

/-!
# Valid holders without a binding record [REF-1, REF-2, SHARE-2]

Between bindings, an event can remove a holder or mark it invalid.
Reading membership backwards from a valid holder therefore recovers
the entire holder, including its captured targets.

The walk over the events is made once, for any fact of the holders that a
scope exit, the end of a reference and the binding of another name keep
(`HolderKept`).
-/

@[expose] public section


namespace Kernel
namespace EntryHolder

open Joins

variable {Ty : Type}

/-- A fact of a state's holders that ends with none of the changes an event
makes to them apart from the binding of `n`: some leave scope, some end, and
one of another name is added. -/
structure HolderKept (n : String) (I : List (Holder Ty) → Prop) : Prop where
  filter : ∀ {hs : List (Holder Ty)} (p : Holder Ty → Bool), I hs → I (hs.filter p)
  invalid : ∀ {hs : List (Holder Ty)} (p : Holder Ty → Bool) (why : String), I hs →
    I (hs.map fun h => if p h then { h with invalid := some why } else h)
  bound : ∀ {hs : List (Holder Ty)} {g : Holder Ty}, n ≠ g.name → I hs → I (hs ++ [g])

/-- Such a fact of a state. -/
def Kept (n : String) (I : List (Holder Ty) → Prop) (a : AState Ty) : Prop :=
  HolderKept n I ∧ I a.holders

variable {n : String} {I : List (Holder Ty) → Prop} {a : AState Ty}

theorem Kept.bind (ha : Kept n I a) (x : String) : Kept n I (a.bind x) := ha

theorem Kept.kill (ha : Kept n I a) (x : String) : Kept n I (a.kill x) := ha

theorem Kept.bindRef (ha : Kept n I a) {x : String} (ne : n ≠ x)
    (ls : List (Loc Ty)) (subjects : RefSubjects Ty) {capturedRange : Bool} {deps : List (SelectionDep Ty)} :
    Kept n I (a.bindRef x ls subjects capturedRange deps) :=
  ⟨ha.1, ha.1.bound ne (ha.1.filter _ ha.2)⟩

theorem Kept.exit (ha : Kept n I a) (names : List String) : Kept n I (a.exit names) :=
  ⟨ha.1, ha.1.filter _ ha.2⟩

theorem Kept.recordWrite (ha : Kept n I a) (targets : List (Loc Ty)) :
    Kept n I (a.recordWrite targets) := ha

variable [DecidableEq Ty]

theorem Kept.invalidate (ha : Kept n I a) (c : Ctx Ty)
    (e : InvEv (Loc Ty) String) (why : String) : Kept n I (a.invalidate c e why) :=
  ⟨ha.1, ha.1.invalid (fun h => h.invalid.isNone && h.endedBy c e) why ha.2⟩

theorem Kept.write (ha : Kept n I a) (c : Ctx Ty) (p : RPlace Ty) :
    Kept n I (writeEffect c a p) := by
  unfold writeEffect
  split
  · exact ha
  · exact fold_inv (Kept n I) ha (fun _ hs _ _ => hs.invalidate _ _ _)

theorem Kept.window (ha : Kept n I a) (c : Ctx Ty) (p : RPlace Ty) (w : Ty)
    (k : Loc Ty → Loc Ty → Bool) : Kept n I (endWindowRefs c a p w k) := by
  unfold endWindowRefs
  exact fold_inv (Kept n I) ha (fun _ hs _ _ => hs.invalidate _ _ _)

theorem Kept.consume (ha : Kept n I a) (c : Ctx Ty) (p : RPlace Ty) :
    Kept n I (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · exact ((ha.invalidate _ _ _).kill _).recordWrite _
  · apply Kept.recordWrite
    exact fold_inv (Kept n I) ha (fun _ hs _ _ => hs.invalidate _ _ _)

theorem Kept.leaf (ha : Kept n I a) (c : Ctx Ty) (l : Leaf Ty) :
    Kept n I (useLeaf c a l).1 := by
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

theorem Kept.leaves (ha : Kept n I a) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    Kept n I (useLeaves c a ls).1 := by
  unfold useLeaves
  apply fold_inv (fun pair : AState Ty × List OwnRejection => Kept n I pair.1) ha
  rintro ⟨s, rs⟩ hs l _
  exact Kept.leaf hs c l

theorem Kept.call (ha : Kept n I a) (c : Ctx Ty) (args : List (Arg Ty))
    (ws : List (RPlace Ty)) (dest : List String) : Kept n I (callStep c a args ws dest).1 := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : Kept n I z.1 := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => Kept n I pair.1) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact Kept.leaf hs c l
    | ref => exact hs
  obtain ⟨s, rs⟩ := z
  have hw : Kept n I (ws.foldl (writeEffect c) s) :=
    fold_inv (Kept n I) (show Kept n I s from hz) (fun _ hs _ _ => hs.write _ _)
  simp only
  exact fold_inv (Kept n I) (fold_inv (Kept n I) hw (fun _ hs _ _ => hs.window _ _ _ _))
    (fun _ hs _ _ => (hs.write _ _).bind _)

theorem Kept.form (ha : Kept n I a) (c : Ctx Ty) {x : String}
    (ne : n ≠ x) (p : RPlace Ty) : Kept n I (formRef c a x p).1 := by
  unfold formRef
  split
  · exact ha
  · exact ha.bindRef ne _ _

theorem Kept.event (ha : Kept n I a) (c : Ctx Ty) (e : Ev Ty)
    (free : n ∉ refWrites e) : Kept n I (evStep c a e).1 := by
  cases e with
  | init | share => exact ((ha.leaves _ _).write _ _).bind _
  | close x y => exact ((ha.leaves c [.use (wholeOf y) .move]).write _ _).bind _
  | assign p s =>
    have hs := ha.leaves c s.leaves
    simp only [evStep]
    split <;> first | exact hs | skip
    split <;> first | exact hs | exact hs.write _ _ | exact (hs.bind _).write _ _
  | update p f args ws =>
    have hs := ha.call c args ws []
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact hs | exact hs.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact (ha.write _ _).write _ _
  | read | prepareRef | decide | test | storeRef | branch | join => exact ha
  | formRef x p => exact ha.form c (x := x) (by simpa [refWrites, Ev.boundRefs, Ev.begun] using free) p
  | formRange x p lo hi =>
    simp only [evStep, formRange]
    split
    · exact ha
    · exact ha.form c (x := x) (by simpa [refWrites, Ev.boundRefs, Ev.begun] using free) _
  | formEntries x m keys i =>
    have ne : n ≠ x := by simpa [refWrites, Ev.boundRefs, Ev.begun] using free
    simp only [evStep]
    split
    · unfold AState.bindEntries
      exact ha.bindRef ne _ _
    all_goals exact ha
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · unfold selectRef
      apply fold_inv (Kept n I) ha
      rintro s hs ⟨x, i⟩ mem
      have ne : n ≠ x := by
        intro eq
        apply free
        simp only [refWrites, Ev.boundRefs, Ev.begun, List.append_nil]
        exact List.mem_map.mpr ⟨(x, i), mem, eq.symm⟩
      exact hs.bindRef ne _ _
  | select | destructure =>
    simp only [evStep]
    apply fold_inv (Kept n I) (ha.leaf c _)
    exact fun _ hs _ _ => (hs.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c (s.flatMap Src.leaves)
  | pop base x =>
    simp only [evStep, popStep]
    split
    · exact ha
    · split
      · exact ((ha.window _ _ _ _).write _ _).bind _
      · exact (((ha.recordWrite (resolve a base)).invalidate _ _ _).write _ _).bind x
  | scopeExit => exact (ha.invalidate _ _ _).exit _
  | start => exact ha.leaves _ _
  | joinOne | input | handle => exact (ha.write _ _).bind _
  | atomicBegin x p g =>
    refine AState.bindStates_keeps ha fun s hs y hy => hs.bindRef (x := y.1) (fun eq => free ?_) _ _
    exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, eq.symm⟩)
  | atomicEnd => exact ha.invalidate _ _ _

/-- The events of a node that bind no reference `n` keep the fact. -/
theorem kept_of_unbound {input : AState Ty} (kept : HolderKept n I) (start : I input.holders) (c : Ctx Ty)
    (es : List (Ev Ty)) (free : n ∉ es.flatMap refWrites) :
    I (es.foldl (fun s e => (evStep c s e).1) input).holders := by
  have all : Kept n I (es.foldl (fun s e => (evStep c s e).1) input) := by
    apply fold_inv (Kept n I) (show Kept n I input from ⟨kept, start⟩)
    intro s hs e he
    exact Kept.event hs c e fun name => free (List.mem_flatMap.mpr ⟨e, he, name⟩)
  exact all.2

omit [DecidableEq Ty] in
/-- A valid holder was there before. -/
theorem earlier_kept (h : Holder Ty) (input : List (Holder Ty)) :
    HolderKept h.name fun hs => h.invalid = none → h ∈ hs → h ∈ input where
  filter _ ha valid mem := ha valid (List.mem_filter.mp mem).1
  invalid p why ha valid mem := by
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
    change (if p g then _ else g) = h at eq
    split at eq
    · rw [← eq] at valid
      simp at valid
    · exact ha valid (eq ▸ hg)
  bound ne ha valid mem := by
    rcases List.mem_append.mp mem with old | fresh
    · exact ha valid old
    · exact (ne (congrArg Holder.name (List.mem_singleton.mp fresh))).elim

theorem earlier_of_unbound {h : Holder Ty} {input : AState Ty} (c : Ctx Ty) (es : List (Ev Ty))
    (free : h.name ∉ es.flatMap refWrites) (valid : h.invalid = none)
    (mem : h ∈ (es.foldl (fun s e => (evStep c s e).1) input).holders) : h ∈ input.holders :=
  kept_of_unbound (earlier_kept h input.holders) (fun _ m => m) c es free valid mem

end EntryHolder

/-- A valid holder absent from the row's binding records came from entry. -/
theorem rowEntryHolder : RowEntryHolder := by
  intro C P Ty _ _ d h mem valid free
  rw [d.output_after] at mem
  exact EntryHolder.earlier_of_unbound (h := h) (input := d.input) d.context d.node.evs
    (fun name => free (d.toRowRun.binds_of_refWrites name)) valid mem

end Kernel
