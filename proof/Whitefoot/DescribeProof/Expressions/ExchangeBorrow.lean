import Whitefoot.DescribeProof.Expressions.ExchangeAtomWords
import Whitefoot.DescribeProof.Expressions.Borrows

/-!
# From a borrowed exchange operand to its actual place walk [OP-11]

A key-set borrow produces a range. Only exclude that last step.
An earlier selection can still supply the reference being indexed.
-/

namespace Kernel.DescribeProof

open FormsProof

variable {σ : StateSetting} {rd : ActReads σ} {name : String} {p step : Tree}

private theorem exchange_step_key {o c : Tok} {ak : List Tree}
    (shape : step.kids = [.leaf o, .node "atom" ak, .leaf c]) :
    ∀ {steps : List Tree} {fuel j : Nat} {acts : List (Act σ)} {path : SPath},
      stepsActs rd name fuel j steps = some (acts, path) → step ∈ steps → rd.key step = none
  | [], _, _, _, _, _, mem => by cases mem
  | _ :: _, 0, _, _, _, found, _ => by rw [stepsActs] at found; cases found
  | _ :: _, _ + 1, _, _, _, found, mem => by
    rcases steps_cons found with ⟨_, _, _, _, _, _, _, _, _, _, key, _, tail, _⟩ |
      ⟨s, _, wild, plain, tail, _⟩
    · rcases List.mem_cons.1 mem with eq | later
      · rw [eq]; exact key
      · exact exchange_step_key shape tail later
    · rcases List.mem_cons.1 mem with eq | later
      · rw [← eq] at wild
        rcases wild_shape wild plain with ⟨_, _, kids, _⟩ | ⟨_, _, _, _, kids, _⟩ <;>
          rw [shape] at kids <;> cases kids
      · exact exchange_step_key shape tail later

theorem exchange_no_set_borrow {fuel : Nat} {as : List (Act σ)} {at_ : PlaceAt}
    (made : placeActs rd name fuel p = some (as, at_)) : entriesBorrow? rd.key p = none := by
  cases chosen : entriesBorrow? rd.key p with
  | none => rfl
  | some pair =>
    obtain ⟨s, o, ak, c, last, shape, key⟩ := entriesBorrow?_last chosen
    cases fuel with
    | zero => rw [placeActs] at made; cases made
    | succ fuel =>
      obtain ⟨x, _, path, kids, _, ways⟩ := place_cases made
      rw [kids] at last
      have mem : s ∈ path := by
        rcases List.mem_cons.1 (List.mem_of_getLast? last) with eq | later
        · rw [eq] at shape; cases shape
        · exact later
      rcases ways with ⟨_, steps, _⟩ | ⟨_, _, _, _, rfl, first, steps, _⟩ |
        ⟨above, head, rest, _, _, _, _, rfl, _, range, _, _, steps, _⟩
      · rw [exchange_step_key shape steps mem] at key; cases key
      · rcases List.mem_cons.1 mem with eq | later
        · rw [eq, first] at shape; cases shape
        · rw [exchange_step_key shape steps later] at key; cases key
      · change ((Tree.node "pbase" [.leaf x] :: above) ++ head :: rest).getLast? = some s at last
        rw [List.getLast?_append] at last
        cases rest with
        | nil =>
          have eq : some head = some s := last
          cases eq
          rw [shape] at range
          simp [hasNode, Tree.prod] at range
        | cons y ys =>
          rw [List.getLast?_cons_cons] at last
          cases here : (y :: ys).getLast? with
          | none => simp at here
          | some z =>
            rw [here] at last
            have eq : some z = some s := last
            cases eq
            rw [exchange_step_key shape steps (List.mem_of_getLast? here)] at key
            cases key

theorem exchange_borrow_words {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
    {Q : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {a o : Tree} {fuel depth : Nat} {as : List (Act (R.setting program))} {at_ : PlaceAt}
    {s t : Store} {es : List RowEvent} {h : Held}
    (keys : rd.key = prm.key src) (measures : rd.measure = measured? prm src) (plain : r.redirect = [])
    (kids : a.kids = [.node "borrow_expr" [o, p]]) (single : runBorrow? p = none)
    (measure : ∀ b, measured? prm src p ≠ some (b, .entries))
    (made : placeActs rd name depth p = some (as, at_))
    (walk : Walks (Q := Q) r s (withAtom prm src act rd.names fuel a) (.gives t es h)) :
    ExchangeWords act s t as := by
  have one := exchange_no_set_borrow made
  rw [keys] at one
  have ok : execRow r (withAtom prm src act rd.names fuel a (fun _ => .finish (.ret []))) s [] =
      .ok t es (Control.ret (P := Q) []) := walk (fun _ => .finish (.ret [])) []
  cases fuel with
  | zero => rw [withAtom, execRow] at ok; cases ok
  | succ fuel =>
    rw [withAtom_borrow kids single one measure] at ok
    cases fuel with
    | zero => rw [withPlace_zero, execRow] at ok; cases ok
    | succ fuel =>
      obtain ⟨_, _, _, words, last⟩ := ExchangeWords.place_ran keys
        (fun m _ => ExchangeWords.atoms keys measures plain m) (Nat.le_refl fuel) made ok
      rw [execRow] at last
      cases last
      exact words

end Kernel.DescribeProof
