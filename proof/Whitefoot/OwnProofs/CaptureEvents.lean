module

public import Whitefoot.OwnProofs.SelectorIdentities
public import Whitefoot.OwnProofs.Continuing

/-! # Excluding one captured symbol through an ownership row [REF-1]

Before the introduction point every holder is tracked. On paths returning
to an earlier head only the names that loop cannot bind need tracking.
A tracked binder therefore always has all its possible sources tracked.
-/

@[expose] public section


namespace Kernel.CaptureFresh

open Joins

variable {Ty : Type} {a : AState Ty} {i : Sym} {Q : String → Prop}

def Free (i : Sym) (l : Loc Ty) : Prop := i ∉ l.syms

structure Clean (i : Sym) (x : Holder Ty) : Prop where
  targets : ∀ l ∈ x.targets, Free i l
  selectors : ∀ d ∈ x.dependencies, Free i d.selector

def All (i : Sym) (Q : String → Prop) (xs : List (Holder Ty)) : Prop :=
  ∀ x ∈ xs, Q x.name → Clean i x

/-- Only the written operands from which a new target or selector can arise. -/
def operands (e : Ev Ty) : List Sym :=
  (e.places.flatMap fun p => p.steps.flatMap StepR.syms) ++
    match e with
    | .formRange _ _ lo hi => [lo, hi]
    | .formEntries _ _ _ k => [k]
    | _ => []

theorem Free.extend {l : Loc Ty} (h : Free i l) {ss : List (StepR Ty)}
    (hs : i ∉ ss.flatMap StepR.syms) : Free i (l.extend ss) := by
  cases l <;> simp [Free, Loc.extend, Loc.syms, RPlace.extend] at h ⊢ <;> simp_all

theorem resolved (ha : All i Q a.holders) (all : ∀ x, Q x) {p : RPlace Ty}
    (hp : i ∉ p.steps.flatMap StepR.syms) : ∀ l ∈ resolve a p, Free i l := by
  intro l hl
  unfold resolve at hl
  split at hl
  · rename_i r rest _ hs
    split at hl
    · rename_i h hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      refine ((ha h (List.mem_of_find?_eq_some hf) (all _)).targets u hu).extend ?_
      intro hi
      exact hp (by rw [hs, List.flatMap_cons]; exact List.mem_append.mpr (.inr hi))
    · rw [List.mem_singleton.mp hl]
      exact hp
  · rw [List.mem_singleton.mp hl]
    exact hp

theorem inherited (ha : All i Q a.holders) (all : ∀ x, Q x) (p : RPlace Ty) :
    ∀ d ∈ dependenciesOf a p, Free i d.selector := by
  intro d hd
  unfold dependenciesOf at hd
  split at hd
  · split at hd
    · rename_i h hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
      exact (ha h (List.mem_of_find?_eq_some hf) (all _)).selectors u hu
    · simp at hd
  · simp at hd

theorem All.bindRef (ha : All i Q a.holders) {x : String} {ls : List (Loc Ty)}
    (subjects : RefSubjects Ty) {capturedRange : Bool} {deps : List (SelectionDep Ty)}
    (fresh : Q x → (∀ l ∈ ls, Free i l) ∧ ∀ d ∈ deps, Free i d.selector) :
    All i Q (a.bindRef x ls subjects capturedRange deps).holders := by
  intro g hg
  rcases List.mem_append.mp hg with hm | hm
  · exact ha g (List.mem_filter.mp hm).1
  · rw [List.mem_singleton.mp hm]
    exact fun q => ⟨(fresh q).1, (fresh q).2⟩

theorem entry (b : Body Ty) : All i Q (entryState b).holders := by
  unfold entryState
  apply fold_inv (fun s : AState Ty => All i Q s.holders) (by simp [All])
  rintro s hs ⟨x, t, md⟩ _
  cases md with
  | own => exact hs
  | ref => exact hs.bindRef {} (by simp [Free, Loc.syms])

theorem All.bind (ha : All i Q a.holders) (x : String) : All i Q (a.bind x).holders := ha

theorem All.kill (ha : All i Q a.holders) (x : String) : All i Q (a.kill x).holders := ha

theorem All.exit (ha : All i Q a.holders) (ns : List String) :
    All i Q (a.exit ns).holders :=
  fun x hx => ha x (List.mem_filter.mp hx).1

variable [DecidableEq Ty]

theorem All.invalidate (ha : All i Q a.holders) (c : Ctx Ty) (e : InvEv (Loc Ty) String)
    (why : String) : All i Q (a.invalidate c e why).holders := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split
  · exact fun q => ⟨(ha y hy q).targets, (ha y hy q).selectors⟩
  · exact ha y hy

theorem All.write (ha : All i Q a.holders) (c : Ctx Ty) (p : RPlace Ty) :
    All i Q (writeEffect c a p).holders := by
  unfold writeEffect
  split
  · exact ha
  · exact fold_inv (fun s : AState Ty => All i Q s.holders) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem All.consume (ha : All i Q a.holders) (c : Ctx Ty) (p : RPlace Ty) :
    All i Q (consumeEffect c a p).holders := by
  unfold consumeEffect
  split
  · exact ha.invalidate _ _ _
  · exact fold_inv (fun s : AState Ty => All i Q s.holders) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem All.leaf (ha : All i Q a.holders) (c : Ctx Ty) (l : Leaf Ty) :
    All i Q (useLeaf c a l).1.holders := by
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

theorem All.leaves (ha : All i Q a.holders) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    All i Q (useLeaves c a ls).1.holders := by
  unfold useLeaves
  apply fold_inv (fun z : AState Ty × List OwnRejection => All i Q z.1.holders) ha
  rintro ⟨s, rs⟩ hs l _
  exact All.leaf hs c l

theorem All.window (ha : All i Q a.holders) (c : Ctx Ty) (p : RPlace Ty) (w : Ty)
    (f : Loc Ty → Loc Ty → Bool) : All i Q (endWindowRefs c a p w f).holders := by
  unfold endWindowRefs
  exact fold_inv (fun s : AState Ty => All i Q s.holders) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem All.call (ha : All i Q a.holders) (c : Ctx Ty) (args : List (Arg Ty))
    (ws : List (RPlace Ty)) (d : List String) : All i Q (callStep c a args ws d).1.holders := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : All i Q z.1.holders := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => All i Q pair.1.holders) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact All.leaf hs c l
    | ref => exact hs
  cases z with
  | mk s rs =>
    have hw : All i Q (ws.foldl (writeEffect c) s).holders :=
      fold_inv (fun s : AState Ty => All i Q s.holders) (show All i Q s.holders from hz)
        (fun _ h _ _ => h.write _ _)
    simp only
    exact fold_inv (fun s : AState Ty => All i Q s.holders) (fold_inv (fun s : AState Ty => All i Q s.holders) hw (fun _ h _ _ => h.window _ _ _ _))
      (fun _ h _ _ => (h.write _ _).bind _)

theorem All.pop (ha : All i Q a.holders) (c : Ctx Ty) (p : RPlace Ty) (x : String) :
    All i Q (popStep c a p x).1.holders := by
  unfold popStep
  split
  · exact ha
  · split
    · exact ((ha.window _ _ _ _).write _ _).bind _
    · have noted : All i Q (a.recordWrite (Kernel.resolve a p)).holders := ha
      exact ((noted.invalidate _ _ _).write _ _).bind _


theorem All.form (ha : All i Q a.holders) (c : Ctx Ty) {x : String} {p : RPlace Ty}
    (new : Q x → (∀ y, Q y) ∧ i ∉ p.steps.flatMap StepR.syms) :
    All i Q (formRef c a x p).1.holders := by
  unfold formRef
  split
  · exact ha
  · exact ha.bindRef _ fun q => ⟨resolved ha (new q).1 (new q).2, inherited ha (new q).1 p⟩

theorem All.event (ha : All i Q a.holders) (c : Ctx Ty) {e : Ev Ty}
    (src : ∀ x ∈ e.boundRefs, Q x → (∀ y, Q y) ∧ i ∉ operands e) :
    All i Q (evStep c a e).1.holders := by
  cases e with
  | init | share => exact ((ha.leaves _ _).write _ _).bind _
  | close x y => exact ((ha.leaves c [.use (wholeOf y) .move]).write _ _).bind _
  | joinOne | input | handle => exact (ha.write _ _).bind _
  | atomicBegin x h g =>
    refine AState.bindStates_keeps (I := fun s => All i Q s.holders) ha fun s hs y hy => ?_
    exact hs.bindRef {} (by simp [Free, Loc.syms])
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
  | formRef x p => exact ha.form c (fun q => by simpa [operands, Ev.places] using src x List.mem_cons_self q)
  | formEntries x p keys k =>
    simp only [evStep]
    split
    · unfold AState.bindEntries
      apply ha.bindRef _
      intro q
      obtain ⟨all, fresh⟩ := src x List.mem_cons_self q
      simp only [operands, Ev.places, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, not_or, List.mem_singleton] at fresh
      constructor
      · intro l hl
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
        exact (resolved ha all (p := p) fresh.1.1 u hu).extend (by simp [StepR.syms, fresh.2])
      · intro d hd
        rcases List.mem_append.mp (List.mem_eraseDups.mp hd) with old | new
        · exact inherited ha all _ d old
        · obtain ⟨t, _, hf⟩ := List.mem_flatMap.mp new
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
          rcases List.mem_append.mp hs with direct | via
          · exact resolved ha all (p := keys) fresh.1.2 s direct
          · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp via
            exact inherited ha all _ d' hd'
    all_goals exact ha
  | formRange x p lo hi =>
    simp only [evStep, formRange]
    split
    · exact ha
    · apply ha.form c
      intro q
      simpa [operands, Ev.places, RPlace.extend, StepR.syms] using src x List.mem_cons_self q
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · unfold selectRef
      apply fold_inv (fun s : AState Ty => All i Q s.holders) ha
      rintro s hs ⟨x, k⟩ hm
      apply hs.bindRef _
      intro q
      obtain ⟨all, fresh⟩ := src x (List.mem_map.mpr ⟨(x, k), hm, rfl⟩) q
      simp only [operands, Ev.places, List.flatMap_cons, List.flatMap_nil, List.append_nil] at fresh
      refine ⟨?_, inherited ha all _⟩
      intro l hl
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      exact (resolved ha all (p := p) fresh u hu).extend (by simp [StepR.syms])
  | select | destructure =>
    simp only [evStep]
    apply fold_inv (fun s : AState Ty => All i Q s.holders) (ha.leaf c _)
    exact fun _ h _ _ => (h.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c (s.flatMap Src.leaves)
  | pop => exact ha.pop _ _ _
  | scopeExit => exact (ha.invalidate _ _ _).exit _


theorem All.events (ha : All i Q a.holders) (c : Ctx Ty) (es : List (Ev Ty))
    (src : ∀ e ∈ es, ∀ x ∈ e.boundRefs, Q x → (∀ y, Q y) ∧ i ∉ operands e) :
    All i Q (es.foldl (fun s e => (evStep c s e).1) a).holders :=
  fold_inv (fun s : AState Ty => All i Q s.holders) ha (fun _ h e hm => h.event c (src e hm))

end Kernel.CaptureFresh
