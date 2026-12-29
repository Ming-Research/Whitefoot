import Whitefoot.OwnProofs.NamedAccess

/-! # Building the two access checks from individual member instructions -/

namespace Kernel.NamedRows

variable {T : Type} [DecidableEq T]

structure Checks (T : Type) where
  c : Ctx T
  v : Valuation
  entry : Store
  before : Nat → Option Store
  types : Store → Root → Option T
  act : ActId
  dests : List Place
  static : List (SAccess T)

namespace Checks

variable (d : Checks T)

def remaining (prior tail : List RowEvent) : Prop :=
  let k := (RowEvent.accesses prior).length
  accessesHeldFrom d.c d.v d.entry d.before d.types d.act prior tail (d.static.drop k) = true ∧
  accessesMatch d.c.tc d.v d.entry (fun n => d.before (n + k)) d.act d.dests
    (RowEvent.accesses tail) (d.static.drop k) = true

def one (prior : List RowEvent) (a : Access) : Prop :=
  let k := (RowEvent.accesses prior).length
  ∃ sa now, d.static[k]? = some sa ∧ d.before k = some now ∧
    accessMatches d.c.tc d.v d.entry now d.act d.dests a sa = true ∧
    accessHeld d.c d.v d.entry now (d.types now) d.act prior a sa = true

theorem binding {prior tail extra : List RowEvent} (empty : RowEvent.accesses extra = [])
    (rest : d.remaining (prior ++ extra) tail) : d.remaining prior (extra ++ tail) := by
  induction extra generalizing prior with
  | nil => simpa using rest
  | cons e es ih =>
    cases e with
    | access => simp [RowEvent.accesses] at empty
    | refBind r ts b =>
      have h := ih (prior := prior ++ [.refBind r ts b]) empty (by simpa using rest)
      simp only [remaining, RowEvent.accesses_append, RowEvent.accesses, List.filterMap_cons,
        List.filterMap_nil, List.append_nil, List.cons_append, accessesHeldFrom] at h ⊢
      exact h

theorem prepend {prior tail : List RowEvent} {a : Access} {w : Option Held}
    (checked : d.one prior a) (rest : d.remaining (prior ++ [.access a w]) tail) :
    d.remaining prior (.access a w :: tail) := by
  obtain ⟨sa, now, at_, store, matches_, held⟩ := checked
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  have count : (RowEvent.accesses (prior ++ [.access a w])).length =
      (RowEvent.accesses prior).length + 1 := by rw [RowEvent.accesses_append, List.length_append]; rfl
  unfold remaining at rest ⊢
  simp only [count] at rest
  simp only [List.drop_eq_getElem_cons lt, eq, accessesHeldFrom, store, Option.any_some, held, Bool.true_and]
  refine ⟨rest.1, ?_⟩
  change accessesMatch _ _ _ _ _ _ (a :: RowEvent.accesses tail) (sa :: _) = true
  rw [accessesMatch, Nat.zero_add, store, Option.any_some, matches_, Bool.true_and]
  simpa only [Nat.add_assoc, Nat.add_comm 1] using rest.2

theorem complete {P : Type} {R : StrandReach} {r : Row P} {s t es ctl}
    (ran : execRow R r s [] = .ok t es ctl)
    (count : (RowEvent.accesses es).length = d.static.length)
    (each : ∀ {row now prior a added next after}, RowPrefix R r s row now prior →
      RowAdvance R row now a added next after → execRow R next after (prior ++ added) = .ok t es ctl →
      d.one prior a) :
    accessesHeld d.c d.v d.entry d.before d.types d.act es d.static = true ∧
    accessesMatch d.c.tc d.v d.entry d.before d.act d.dests (RowEvent.accesses es) d.static = true := by
  have all : ∀ tail, d.remaining es tail → d.remaining [] (es ++ tail) := by
    refine execRow_induction R r s t es ctl ran
      (fun _ prior => ∀ tail, d.remaining prior tail → d.remaining [] (prior ++ tail)) ?_ ?_
    · exact fun _ h => h
    · intro row now prior a added next after past move finish ih tail rest
      rw [List.append_assoc]
      apply ih
      have checked := each past move finish
      have single := move.one_access
      obtain ⟨w, extra, rfl⟩ := move.starts
      apply d.prepend checked
      have empty : RowEvent.accesses extra = [] := (List.cons.inj
        (show a :: RowEvent.accesses extra = [a] from single)).2
      exact d.binding empty (by simpa using rest)
  have done_ : d.remaining es [] := by
    unfold remaining
    rw [count, List.drop_length]
    exact ⟨rfl, rfl⟩
  rw [← List.append_nil es]
  exact all [] done_

end Checks

#print axioms Checks.complete

end Kernel.NamedRows
