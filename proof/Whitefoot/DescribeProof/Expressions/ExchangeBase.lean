module

public import Whitefoot.DescribeProof.Expressions.ExchangeSteps
public import Whitefoot.DescribeProof.Expressions.PlaceWalks

/-!
# Moves below a reference or a run base [OP-11, REF-4]

The binding read contributes no consumption. The walk below it can
consume offsets in either a single referent or a range of elements.
-/

@[expose] public section


namespace Kernel.DescribeProof.ExchangeWords

open FormsProof

variable {σ : StateSetting} {rd : ActReads σ} {Q : Type} {r : StrandReach}
  {prm : RowParams} {src : Source} {act : ActId} {s t : Store} {acc evs : List RowEvent}
  {c : Control Q} {n : Nat}

theorem reading {as : List (Act σ)} (tail : ExchangeWords act s t as) (x root : String) :
    ExchangeWords act s t (.read x root [] :: as) := by
  refine ⟨tail.emptied, ?_, tail.stays⟩
  intro y ver mem
  rcases List.mem_cons.1 mem with eq | later
  · cases eq
  · exact tail.word y ver later

theorem below (keys : rd.key = prm.key src) (atoms : ∀ m < n, AtomWords Q r prm src act rd m)
    {fuel : Nat} (le : fuel ≤ n) {depth j : Nat} {name : String} {rest : List Tree}
    {as : List (Act σ)} {path : SPath} (made : stepsActs rd name depth j rest = some (as, path))
    {h : Held} {k : KeyedPlace → Row Q}
    (ok : execRow r (afterReferent prm src act rd.names fuel rest h k) s acc = .ok t evs c) :
    ReachedAt act as r s t evs c k := by
  cases h with
  | owned _ => cases ok
  | ref p ks => exact steps keys atoms fuel le _ _ _ _ _ _ made ⟨p, ks⟩ _ _ _ ok
  | range b es ks =>
    cases rest with
    | nil => cases ok
    | cons step rest =>
      have plain := (steps_shapes made step List.mem_cons_self).plain
      simp only [afterReferent, plain, Bool.false_eq_true, ↓reduceIte] at ok
      cases fuel with
      | zero => rw [withElement_zero, execRow] at ok; cases ok
      | succ fuel => exact element keys (fun m hm => atoms m (Nat.lt_of_le_of_lt hm le)) made ok

theorem referent (keys : rd.key = prm.key src) (atoms : ∀ m < n, AtomWords Q r prm src act rd m)
    {fuel : Nat} (le : fuel ≤ n) {depth : Nat} {name root : String} {rest : List Tree}
    {as : List (Act σ)} {path : SPath} (made : stepsActs rd name depth 0 rest = some (as, path))
    {step : Tree} {tok : Tok} (kids : step.kids = [.leaf tok]) {k : KeyedPlace → Row Q}
    (ok : execRow r (withSteps prm src act rd.names fuel { place := Place.binding act root }
      (step :: rest) k) s acc = .ok t evs c) :
    ReachedAt act (.read (name ++ " reference") root [] :: as) r s t evs c k := by
  cases fuel with
  | zero => rw [withSteps_zero, execRow] at ok; cases ok
  | succ fuel =>
    rw [withSteps_referent kids] at ok
    obtain ⟨h, _, next⟩ := read_ran ok
    obtain ⟨u, p, events, words, done⟩ := below keys atoms (Nat.le_of_succ_le le) made (h := h) next
    exact ⟨u, p, events, words.reading _ _, done⟩

private theorem empty_steps {name : String} {depth : Nat} {as : List (Act σ)} {path : SPath}
    (made : stepsActs rd name depth 0 [] = some (as, path)) : as = [] := by
  cases depth with
  | zero => rw [stepsActs] at made; cases made
  | succ _ =>
    rw [stepsActs] at made
    exact (congrArg Prod.fst (Option.some.inj made)).symm

/-- The remaining machine fuel is computed from the branch actually
taken. It bounds the endpoint walks that follow the base. -/
theorem base {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
    (keys : rd.key = prm.key src) (atoms : ∀ m < n, AtomWords Q r prm src act rd m)
    {fuel : Nat} (le : fuel ≤ n) {name root : String} {above : List Tree}
    {as : List (Act (R.setting program))} {q : PlaceAt}
    (parts : BaseActs rd name root above as q) {J : Held × Nat → Row Q}
    (ok : execRow r (withBase prm src act rd.names (Place.binding act root) fuel above J)
      s acc = .ok t evs c) :
    ∃ u h left more, left < fuel ∧ ExchangeWords act s u as ∧
      execRow r (J (h, left)) u more = .ok t evs c := by
  cases fuel with
  | zero => rw [withBase, execRow] at ok; cases ok
  | succ fuel =>
    rcases parts with ⟨depth, made, _⟩ | ⟨tok, step, mid, tail, depth, rfl, kids, made, rfl, _⟩
    · cases above with
      | nil =>
        obtain rfl := empty_steps made
        rw [withBase] at ok
        exact ⟨s, .ref (Place.binding act root) [], fuel, acc, Nat.lt_succ_self _, ⟨Emptied.refl _, fun _ _ mem => (by cases mem), fun _ _ at_ _ => at_⟩, ok⟩
      | cons step mid =>
        have no := (steps_shapes made step List.mem_cons_self).not_referent
        rw [withBase_steps (a := step) (by rw [no]; decide)] at ok
        obtain ⟨u, p, events, words, done⟩ := steps keys atoms _ le _ _ _ _ _ _ made _ _ _ _ ok
        exact ⟨u, p.borrowed, fuel - mid.length - 1, events, by omega, words, done⟩
    · have is : isReferentStep step = true := by unfold isReferentStep; rw [kids]
      rw [withBase_referent is] at ok
      obtain ⟨h, a, next⟩ := read_ran ok
      cases mid with
      | nil =>
        obtain rfl := empty_steps made
        have empty : ExchangeWords act s s ([] : List (Act (R.setting program))) :=
          ⟨Emptied.refl _, fun _ _ mem => (by cases mem), fun _ _ at_ _ => at_⟩
        exact ⟨s, h, leftBelow fuel h, _, Nat.lt_succ_of_le (left_below fuel h), empty.reading _ _, next⟩
      | cons y ys =>
        obtain ⟨u, p, events, words, done⟩ := below keys atoms (Nat.le_of_succ_le le) made (h := h)
          (k := fun p => J (p.borrowed, fuel - ys.length - 1 - 1)) next
        exact ⟨u, p.borrowed, fuel - ys.length - 1 - 1, events, by omega, words.reading _ _, done⟩

end Kernel.DescribeProof.ExchangeWords
