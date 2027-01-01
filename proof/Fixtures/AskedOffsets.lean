import Whitefoot.SiteLaunches

/-! # The questions about two places of one offset at most

The judge asks of two such places how their offsets compare. Where the values
the two members read are known, each question that has a true answer is told
apart here from one that has not, without the derivation. -/

namespace MemberProbe.CopyCases

open Kernel

/-- The value of a symbol of two sides, where the side has an offset. -/
def known_ (m n : Nat) (p q : SitePlace) : Sym → Option Nat
  | .at 0 => if p.offsets.length = 1 then some m else none
  | .at 1 => if q.offsets.length = 1 then some n else none
  | _ => none

/-- A question whose answer the known values give. -/
def told (m n : Nat) (p q : SitePlace) : Query String → Bool
  | .le a b => a == b || ((known_ m n p q a).any fun x => (known_ m n p q b).any fun y => decide (x ≤ y))
  | .lt a b => (known_ m n p q a).any fun x => (known_ m n p q b).any fun y => decide (x < y)
  | .ne a b => (known_ m n p q a).any fun x => (known_ m n p q b).any fun y => x != y
  | _ => false

def queries : List (Query String) := [0, 1].flatMap fun a => [0, 1].flatMap fun b =>
  [.ne (.at a) (.at b), .lt (.at a) (.at b), .le (.at a) (.at b)]

theorem told_holds {m n : Nat} {p q : SitePlace} {v v' : Valuation} (first : p.offsets.length = 1 → v (.at 0) = m)
    (second : q.offsets.length = 1 → v' (.at 0) = n) {x : Query String} (h : told m n p q x = true)
    (tc : TypeCells String) (st : Store) (act : ActId) : x.holds tc (joinSides v v') st act = true := by
  have value : ∀ {a : Sym} {c : Nat}, known_ m n p q a = some c → joinSides v v' a = c := by
    intro a c eq
    unfold known_ at eq
    split at eq
    · split at eq
      · rename_i one
        cases eq
        exact first one
      · cases eq
    · split at eq
      · rename_i one
        cases eq
        exact second one
      · cases eq
    · cases eq
  have both : ∀ {a b : Sym} {f : Nat → Nat → Bool},
      ((known_ m n p q a).any fun x => (known_ m n p q b).any fun y => f x y) = true →
        f (joinSides v v' a) (joinSides v v' b) = true := by
    intro a b f h
    obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).mp h
    obtain ⟨y, hy, h⟩ := (Option.any_eq_true _ _).mp h
    rw [value hx, value hy]
    exact h
  cases x with
  | ne a b => exact both (f := fun x y => x != y) h
  | lt a b => exact both (f := fun x y => decide (x < y)) h
  | le a b =>
    rcases Bool.or_eq_true_iff.mp h with same | h
    · rw [eq_of_beq same]
      exact decide_eq_true (Nat.le_refl _)
    · exact both (f := fun x y => decide (x ≤ y)) h
  | _ => cases h

theorem symbol_known {p q : SitePlace} (hp : p.offsets.length ≤ 1) (hq : q.offsets.length ≤ 1) {a : Sym} {t : Term}
    (h : offsetTerm p q a = some t) : a = .at 0 ∨ a = .at 1 := by
  cases a with
  | header => cases h
  | «at» n =>
    obtain ⟨o, get, _⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp get
    have small : n / 2 < 1 := by
      split at lt <;> omega
    match n, small with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr rfl
    | n + 2, small => omega

/-- Two places with one offset at most are asked a question of the list. -/
theorem query_known {src : Source} {R : SoloReader src} {ask : Option (List Stated)} {p q : SitePlace} (hp : p.offsets.length ≤ 1)
    (hq : q.offsets.length ≤ 1) {x : Query String} (plain : x.isApart = false)
    (h : siteAnswers R ask p q x = true) : x ∈ queries := by
  have pair : ∀ (op : Cmp) (a b : Sym) (f : Rel → Bool), (questionRel.pair p q op a b).any f = true →
      (a = .at 0 ∨ a = .at 1) ∧ (b = .at 0 ∨ b = .at 1) := by
    intro op a b f h
    unfold questionRel.pair at h
    split at h
    · rename_i s t hs ht
      exact ⟨symbol_known hp hq hs, symbol_known hp hq ht⟩
    · cases h
  unfold siteAnswers answersIn answered at h
  cases x with
  | ne a b => rcases pair _ _ _ _ h with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
  | lt a b => rcases pair _ _ _ _ h with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
  | le a b => rcases pair _ _ _ _ h with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
  | apart => cases plain
  | _ => cases h

/-- Where a place is accessed and the offsets it has, without what it names. The
judge's questions about two offsets, and about whether both accesses are made,
read no more. -/
def spot (p : SitePlace) : SitePlace :=
  { place := ⟨.binding "", []⟩, offsets := p.offsets, fn := p.fn, path := p.path, depth := p.depth, here := p.here,
    withheld := p.withheld }

theorem never_spot {src : Source} (R : SoloReader src) (p q : SitePlace) :
    siteNever R none p q = siteNever R none (spot p) (spot q) := rfl

theorem term_spot (p q : SitePlace) (a : Sym) : offsetTerm p q a = offsetTerm (spot p) (spot q) a := by
  have side : ∀ c : Bool, (if c then q else p).offsets = (if c then spot q else spot p).offsets := by
    intro c
    cases c <;> rfl
  cases a with
  | «at» n =>
    unfold offsetTerm
    dsimp only
    rw [side]
  | header => rfl

theorem pair_spot (p q : SitePlace) (op : Cmp) (a b : Sym) :
    questionRel.pair p q op a b = questionRel.pair (spot p) (spot q) op a b := by
  unfold questionRel.pair
  rw [term_spot p q a, term_spot p q b]

theorem answers_spot {src : Source} (R : SoloReader src) (p q : SitePlace) {x : Query String} (plain : x.isApart = false) :
    siteAnswers R none p q x = siteAnswers R none (spot p) (spot q) x := by
  have of_rel : questionRel p q x = questionRel (spot p) (spot q) x := by
    cases x with
    | ne a b => exact pair_spot p q .ne a b
    | lt a b => exact pair_spot p q .lt a b
    | le a b => exact pair_spot p q .le a b
    | _ => rfl
  have states : pairStates R none p q = pairStates R none (spot p) (spot q) := rfl
  have by_rel : ∀ (p q : SitePlace) (holds : Rel → Bool), answered src p q holds x = (questionRel p q x).any holds := by
    intro p q holds
    cases x with
    | apart a b => exact Bool.noConfusion plain
    | _ => rfl
  unfold siteAnswers answersIn
  rw [by_rel, by_rel, of_rel, states]

end MemberProbe.CopyCases
