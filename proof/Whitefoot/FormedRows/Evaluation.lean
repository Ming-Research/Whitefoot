module

public import Whitefoot.DescriptorShape
public import Whitefoot.FormedRows.Paths

/-!
# Form through evaluation of operands

The fuel of a statement is four times its token count plus eight. The six
mutually recursive readers spend at most two calls per token, leaving room
for the second row to replace each offset by a two-token move. The additive
constants account for moving from an atom to a run or a place without
necessarily passing a token.
-/

@[expose] public section


namespace Kernel.FormedRows

variable {P : Type} {K : Control P → Prop}

private theorem run_ends {sub : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (hk : ∀ v, RowEnds K Other (k v)) : RowEnds K Other (withRun sub base lo hi k) := by
  simp only [withRun]
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact hk _
    | (apply RowEnds.read; intro)
    | split

private theorem count_ends {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) (v : Held) :
    RowEnds K Other (withCount k v) := by
  unfold withCount
  split
  · exact hk _
  · exact .outside _ (by decide +kernel)

private theorem pages_end {size : Nat} {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) (v : Held) :
    RowEnds K Other (withPageCount size k v) := by
  unfold withPageCount
  split
  · exact hk _
  · exact .outside _ (by decide +kernel)

private theorem entries_ends {k : Place → List Place → Row P} (hk : ∀ p ks, RowEnds K Other (k p ks)) (v : Held) :
    RowEnds K Other (withEntriesLength k v) := by
  unfold withEntriesLength
  split
  · exact hk _ _
  · exact .outside _ (by decide +kernel)

private theorem ends_keyBytes {ps : List Place} {k : Prelude.MapKey → Row P} (hk : ∀ key, RowEnds K Other (k key)) :
    RowEnds K Other (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons p ps ih =>
    refine .read _ _ fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih fun key => hk (b :: key)
      | none => exact .outside _ (by decide +kernel)
    | ref | range => exact .outside _ (by decide +kernel)

private theorem ends_mapEntries {p q : KeyedPlace} {k : Held → Row P} (hk : ∀ h, RowEnds K Other (k h)) :
    RowEnds K Other (Row.mapEntries p.borrowed q.borrowed k) := by
  refine .read _ _ fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact hk _
    | none => exact .outside _ (by decide +kernel)
  | ref | range => exact .outside _ (by decide +kernel)

def Steps (ss : List Tree) := ∀ s ∈ ss, StepShape s

theorem Steps.tail {s ss} (h : Steps (s :: ss)) : Steps ss :=
  fun _ mem => h _ (List.mem_cons_of_mem _ mem)

theorem Steps.head {s ss} (h : Steps (s :: ss)) : StepShape s := h _ List.mem_cons_self

structure Evaluation (K : Control P → Prop) (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) : Prop where
  atom : ∀ {a}, AtomShape a → 2 * a.tokens.length + 4 ≤ fuel →
    ∀ {k : Held → Row P}, (∀ v, RowEnds K Other (k v)) → RowEnds K Other (withAtom prm src act scope fuel a k)
  place : ∀ {p}, PlaceShape p → 2 * p.tokens.length + 2 ≤ fuel →
    ∀ {k : KeyedPlace → Row P}, (∀ q, RowEnds K Other (k q)) → RowEnds K Other (withPlace prm src act scope fuel p k)
  steps : ∀ {ss}, Steps ss → 2 * (Tree.tokensList ss).length + 1 ≤ fuel →
    ∀ {p} {k : KeyedPlace → Row P}, (∀ q, RowEnds K Other (k q)) →
      RowEnds K Other (withSteps prm src act scope fuel p ss k)
  run : ∀ {r n}, RunShape r n → 2 * n + 3 ≤ fuel →
    ∀ {k : Held → Row P}, (∀ v, RowEnds K Other (k v)) → RowEnds K Other (withRunOf prm src act scope fuel r k)
  range : ∀ {s ss}, StepShape s → hasNode s.kids "range_tail" = true → Steps ss →
    2 * (Tree.tokensList (s :: ss)).length ≤ fuel →
    ∀ {v} {k : KeyedPlace → Row P}, (∀ q, RowEnds K Other (k q)) →
      RowEnds K Other (withRangeStep prm src act scope fuel v s ss k)
  element : ∀ {ss}, Steps ss → 2 * (Tree.tokensList ss).length + 2 ≤ fuel →
    ∀ {v} {k : KeyedPlace → Row P}, (∀ q, RowEnds K Other (k q)) →
      RowEnds K Other (withElement prm src act scope fuel v ss k)

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

private theorem read_ends (ih : Evaluation K prm src act scope fuel) {p} (h : PlaceShape p)
    (le : 2 * p.tokens.length + 3 ≤ fuel) {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) :
    RowEnds K Other (withAtom prm src act scope (fuel + 1) (.node "atom" [p]) k) := by
  have shape := h
  cases h with
  | base x ss steps =>
    simp only [withAtom, Tree.kids]
    conv => arg 3; whnf
    cases read : measured? prm src (.node "place" (.node "pbase" [.leaf x] :: ss)) with
    | none => exact ih.place shape (by omega) fun q => .read _ _ hk
    | some pair =>
      obtain ⟨b, m⟩ := pair
      obtain ⟨base, bound⟩ := shape.measure read
      cases m with
      | constant => exact ih.place base (by omega) fun _ => hk _
      | word => exact ih.place base (by omega) fun _ => .read _ _ hk
      | pages path size =>
        conv => arg 3; whnf
        cases paged : pagedOwner? b with
        | none => exact .outside _ (by decide +kernel)
        | some owner =>
          obtain ⟨owned, len⟩ := base.paged paged
          exact ih.place owned (by omega) fun _ => .read _ _ (pages_end hk)
      | elements =>
        conv => arg 3; whnf
        cases run : runBorrow? b with
        | some r => exact ih.run (base.run run) (by omega) (count_ends hk)
        | none =>
          conv => arg 3; whnf
          cases held : referentHolder? b with
          | none =>
            conv => arg 3; whnf
            cases descriptorBorrow? (prm.storage src) b with
            | none => exact .outside _ (by decide +kernel)
            | some d =>
              refine ih.atom (.borrow _ rfl base) ?_ (count_ends hk)
              have shorter := measured_shorter read
              simp only [Tree.tokens, Tree.tokensList, List.append_nil, List.cons_append, List.nil_append, List.length_cons]
              omega
          | some q =>
            obtain ⟨holder, len⟩ := base.holder held
            exact ih.place holder (by omega) fun _ => .read _ _ (count_ends hk)
      | entries =>
        conv => arg 3; whnf
        cases held : referentHolder? b with
        | none => exact .outside _ (by decide +kernel)
        | some q =>
          obtain ⟨holder, len⟩ := base.holder held
          exact ih.place holder (by omega) fun _ => .read _ _ (entries_ends fun _ _ => .read _ _ hk)

private theorem before_step {p s : Tree} (h : PlaceShape p) (last : p.kids.getLast? = some s)
    (many : 1 < s.kids.length) :
    PlaceShape (.node p.prod p.kids.dropLast) ∧
      (Tree.node p.prod p.kids.dropLast).tokens.length ≤ p.tokens.length ∧ StepShape s := by
  cases h with
  | base x ss steps =>
    rcases List.eq_nil_or_concat ss with rfl | ⟨before,z,rfl⟩
    · cases last
      exact (Nat.lt_irrefl 1 many).elim
    · rw [List.concat_eq_append] at steps last ⊢
      simp only [Tree.kids, ← List.cons_append, List.getLast?_concat, Option.some.injEq] at last
      subst s
      refine ⟨?_,?_,steps z (by simp)⟩
      · simp only [Tree.prod, Tree.kids, ← List.cons_append, List.dropLast_concat]
        exact .base _ _ fun s mem => steps s (List.mem_append_left _ mem)
      · simp only [Tree.kids, ← List.cons_append, List.dropLast_concat]
        simp [Tree.tokens, Tree.tokensList_append, Tree.tokensList]

private theorem descriptor_ends {d : DescriptorBorrow} {q : KeyedPlace} {i : Held}
    {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) :
    RowEnds K Other (withDescriptor d q i k) := by
  unfold withDescriptor
  split
  · exact .outside _ (by decide +kernel)
  · refine .read _ _ fun v => ?_
    split
    · exact .outside _ (by decide +kernel)
    · exact run_ends hk

private theorem borrow_ends (ih : Evaluation K prm src act scope fuel) {p} (h : PlaceShape p)
    (le : 2 * p.tokens.length + 3 ≤ fuel) {t : Tok} {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) :
    RowEnds K Other (withAtom prm src act scope (fuel + 1)
      (.node "atom" [.node "borrow_expr" [.leaf t, p]]) k) := by
  simp only [withAtom, Tree.kids]
  conv => arg 3; whnf
  cases run : runBorrow? p with
  | some r => exact ih.run (h.run run) le hk
  | none =>
    conv => arg 3; whnf
    cases selected : entriesBorrow? (prm.key src) p with
    | some pair =>
      obtain ⟨m, q⟩ := pair
      obtain ⟨mapShape, mapBound, setShape, setBound⟩ := h.selection selected
      exact ih.place mapShape (by omega) fun _ =>
        ih.place setShape (by omega) fun _ => ends_mapEntries hk
    | none =>
      conv => arg 3; whnf
      split
      · rename_i b read
        obtain ⟨base, bound⟩ := h.measure read
        cases held : referentHolder? b with
        | none => exact .outside _ (by decide +kernel)
        | some q =>
          obtain ⟨holder, len⟩ := base.holder held
          exact ih.place holder (by omega) fun _ => .read _ _ (entries_ends fun _ _ => hk _)
      · split
        · rename_i d desc
          obtain ⟨s,last,shape⟩ := descriptor_shape desc
          rcases shape with ⟨_,_,kids,e,b⟩ | ⟨_,a,_,kids,e,b⟩
          · obtain ⟨base,len,_⟩ := before_step h last (by simp [kids])
            rw [b,e]
            exact ih.place base (by omega) fun _ => descriptor_ends hk
          · obtain ⟨base,len,step⟩ := before_step h last (by simp [kids])
            have small := token_bound (List.mem_of_getLast? last)
            have arg : AtomShape (.node "atom" a) ∧ (Tree.node "atom" a).tokens.length < p.tokens.length := by
              cases step <;> simp [Tree.kids] at kids
              obtain ⟨_,rfl,_⟩ := kids
              exact ⟨by assumption, by simp [Tree.tokens, Tree.tokensList] at small ⊢; omega⟩
            have good : PlaceShape d.base ∧ d.base.tokens.length ≤ p.tokens.length := by
              rcases b with b | ⟨u,_,_,prev,pair,b⟩
              · rw [b]; exact ⟨base,len⟩
              · obtain ⟨owner,bound,_⟩ := before_step base (s := u) prev (by simp [pair])
                rw [b]; exact ⟨owner,Nat.le_trans bound len⟩
            rw [e]
            exact ih.place good.1 (by have := good.2; omega) fun _ =>
              ih.atom arg.1 (by have := arg.2; omega) fun _ => descriptor_ends hk
        · exact ih.place h (by omega) fun _ => hk _

private theorem range_ends (ih : Evaluation K prm src act scope fuel) {s ss} (hs : StepShape s)
    (range : hasNode s.kids "range_tail" = true) (tail : Steps ss)
    (le : 2 * (Tree.tokensList (s :: ss)).length ≤ fuel + 1)
    {v} {k : KeyedPlace → Row P} (hk : ∀ q, RowEnds K Other (k q)) :
    RowEnds K Other (withRangeStep prm src act scope (fuel + 1) v s ss k) := by
  cases hs with
  | range l dots u lo hi =>
    obtain ⟨_, rfl⟩ := lo.node
    simp only [Tree.tokensList, Tree.tokens, List.length_append, List.length_cons, List.length_nil] at le
    rw [withRangeStep]
    exact ih.atom lo (by simp only [Tree.tokens]; omega) fun _ =>
      ih.atom hi (by omega) fun _ => run_ends fun _ => ih.element tail (by omega) hk
  | index _ _ a =>
    obtain ⟨_, rfl⟩ := a.node
    cases range
  | _ => cases range

private theorem element_ends (ih : Evaluation K prm src act scope fuel) {ss} (steps : Steps ss)
    (le : 2 * (Tree.tokensList ss).length + 2 ≤ fuel + 1)
    {v} {k : KeyedPlace → Row P} (hk : ∀ q, RowEnds K Other (k q)) :
    RowEnds K Other (withElement prm src act scope (fuel + 1) v ss k) := by
  cases ss with
  | nil => exact .outside _ (by decide +kernel)
  | cons s ss =>
    have tail := steps.tail
    cases steps.head with
    | index l r a =>
      obtain ⟨_, rfl⟩ := a.node
      simp only [Tree.tokensList, Tree.tokens, List.length_append, List.length_cons, List.length_nil] at le
      rw [withElement]
      apply ih.atom a (by simp only [Tree.tokens]; omega)
      intro i
      repeat' first | exact .outside _ (by decide +kernel) | exact ih.steps tail (by omega) hk | split
    | range _ _ _ lo _ =>
      obtain ⟨_, rfl⟩ := lo.node
      exact .outside _ (by decide +kernel)
    | _ => exact .outside _ (by decide +kernel)

private theorem slot_ends {sub : Subscript} {p : Place} {i : Nat} {k : Place → Row P}
    (hk : ∀ q, RowEnds K Other (k q)) : RowEnds K Other (withSlot sub p i k) := by
  simp only [withSlot]
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact hk _
    | (apply RowEnds.read; intro)
    | split

private theorem deref_ends (ih : Evaluation K prm src act scope fuel) {ss} (steps : Steps ss)
    (le : 2 * (Tree.tokensList ss).length + 2 ≤ fuel) {p : KeyedPlace} {t : Tok}
    {k : KeyedPlace → Row P} (hk : ∀ q, RowEnds K Other (k q)) :
    RowEnds K Other (withSteps prm src act scope (fuel + 1) p (.node "psuffix" [.leaf t] :: ss) k) := by
  simp only [withSteps, Tree.kids]
  refine .read _ _ fun h => ?_
  cases h with
  | ref => exact ih.steps steps (by omega) hk
  | owned => exact .outside _ (by decide +kernel)
  | range b es ks =>
    cases ss with
    | nil => exact .outside _ (by decide +kernel)
    | cons s ss =>
      let v := Held.range b es ks
      change RowEnds K Other (if hasNode s.kids "range_tail" then
        withRangeStep prm src act scope fuel v s ss k
        else withElement prm src act scope fuel v (s :: ss) k)
      split
      · exact ih.range steps.head (by assumption) steps.tail (by omega) hk
      · exact ih.element steps le hk

private theorem steps_ends (ih : Evaluation K prm src act scope fuel) {ss} (steps : Steps ss)
    (le : 2 * (Tree.tokensList ss).length + 1 ≤ fuel + 1) {p : KeyedPlace}
    {k : KeyedPlace → Row P} (hk : ∀ q, RowEnds K Other (k q)) :
    RowEnds K Other (withSteps prm src act scope (fuel + 1) p ss k) := by
  cases ss with
  | nil => exact hk p
  | cons s ss =>
    have tail := steps.tail
    have positive := steps.head.positive
    have rest : 2 * (Tree.tokensList ss).length + 2 ≤ fuel := by
      rw [Tree.tokensList, List.length_append] at le
      omega
    cases steps.head with
    | deref t => exact deref_ends ih tail rest hk
    | field | payload =>
      simp only [withSteps, Tree.kids]
      split
      · exact ih.steps tail (by omega) hk
      · exact .outside _ (by decide +kernel)
    | index l u a =>
      obtain ⟨_, rfl⟩ := a.node
      simp only [Tree.tokensList, Tree.tokens, List.length_append, List.length_cons, List.length_nil] at le
      rw [withSteps]
      conv => arg 3; whnf
      repeat' first
        | exact .outside _ (by decide +kernel)
        | exact ih.steps tail (by omega) hk
        | exact slot_ends fun _ => ih.steps tail (by omega) hk
        | (apply ends_keyBytes; intro)
        | (apply ih.atom a (by simp only [Tree.tokens]; omega); intro)
        | split
    | @range l dots u _ b lo hi =>
      obtain ⟨a, rfl⟩ := lo.node
      let step := Tree.node "psuffix" [.leaf l, .node "atom" a, .node "range_tail" [.leaf dots, b], .leaf u]
      have bound : 2 * (Tree.tokensList (step :: ss)).length ≤ fuel := by
        exact Nat.le_of_succ_le_succ le
      rw [withSteps]
      exact ih.range (.range l dots u lo hi) rfl tail bound hk

theorem evaluation (K : Control P → Prop) (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) : Evaluation K prm src act scope fuel := by
  induction fuel with
  | zero =>
    constructor
    case range =>
      intro s ss hs _ _ le
      have := hs.positive
      rw [Tree.tokensList, List.length_append] at le
      omega
    all_goals intros; omega
  | succ fuel ih =>
    refine ⟨?_, ?_, fun {_} h le {_ _} hk => steps_ends ih h le hk, ?_,
      fun {_ _} h range tail le {_ _} hk => range_ends ih h range tail le hk,
      fun {_} h le {_ _} hk => element_ends ih h le hk⟩
    · intro a h le k hk
      cases h with
      | literal t _ ok =>
        simp only [withAtom, Tree.kids]
        split
        · exact hk _
        · exact .outside _ (ok _ (by assumption))
      | read h =>
        simp only [Tree.tokens, Tree.tokensList, List.append_nil] at le
        exact read_ends ih h (by omega) hk
      | move t h =>
        simp only [Tree.tokens, Tree.tokensList, List.append_nil, List.cons_append, List.nil_append, List.length_cons] at le
        rw [withAtom]
        exact ih.place h (by omega) fun q => .consume q.place k hk
      | borrow t _ h =>
        simp only [Tree.tokens, Tree.tokensList, List.append_nil, List.cons_append, List.nil_append, List.length_cons] at le
        exact borrow_ends ih h (by omega) hk
    · intro p h le k hk
      cases h with
      | base x ss steps =>
        simp only [Tree.tokens, Tree.tokensList, List.append_nil, List.cons_append, List.nil_append, List.length_cons] at le
        simp only [withPlace, Tree.kids]
        split
        · exact ih.steps steps (by omega) hk
        · exact .outside _ (out_of_scope _)
    · intro r n h le k hk
      rw [withRunOf]
      have := h.base_lt
      have := h.lo_lt
      have := h.hi_lt
      apply ih.place h.base (by omega)
      intro q
      have args : ∀ base, RowEnds K Other (withAtom prm src act scope fuel r.lo fun lo =>
          withAtom prm src act scope fuel r.hi fun hi => withRun (prm.subscript src r.step) base lo hi k) :=
        fun _ => ih.atom h.lower (by omega) fun _ => ih.atom h.upper (by omega) fun _ => run_ends hk
      unfold withRunBase
      split
      · exact .read _ _ args
      · exact args _

end Kernel.FormedRows
