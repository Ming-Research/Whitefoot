module

public import Whitefoot.DescribeProof.Expressions.ExchangeCount
public import Whitefoot.DescribeProof.Expressions.PlaceReads

/-!
# The integer consumed at each nested offset [OP-11, REF-4]

The machine and the symbolic walk have independent fuel. Induct on
the machine fuel. A successful integer use excludes a borrow even
when the borrowed place has offsets of its own.
-/

@[expose] public section


namespace Kernel.DescribeProof.ExchangeWords

open FormsProof

variable {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
  {Q : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}

private theorem not_borrow {a : Tree} {s t : Store} {es : List RowEvent} {z : Int} {fuel : Nat}
    (walk : Walks (Q := Q) r s (withAtom prm src act rd.names fuel a)
      (.gives t es (.owned (.int 64 false z)))) : ¬ Borrowing a := by
  intro borrowed
  let k : Held → Row Q := fun h => match h with
    | .owned _ => .finish (.ret [])
    | _ => .outside "expected an integer offset"
  have stop : Stops r (withAtom prm src act rd.names fuel a k) := by
    apply stops_borrow borrowed
    intro h no
    cases h with
    | owned v => exact absurd rfl (no v)
    | ref | range => exact stops_outside _
  exact stop s [] t es (.ret []) (walk k [])

theorem atoms (keys : rd.key = prm.key src) (measures : rd.measure = measured? prm src)
    (plain : r.redirect = []) (fuel : Nat) : AtomWords Q r prm src act rd fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro name depth a as x made s t es h walk demand
    obtain ⟨z, rfl⟩ := demand
    have ok : execRow r (withAtom prm src act rd.names fuel a
        (fun _ => .finish (.ret []))) s [] = .ok t es (Control.ret (P := Q) []) :=
      walk (fun _ => .finish (.ret [])) []
    cases fuel with
    | zero => rw [withAtom, execRow] at ok; cases ok
    | succ fuel =>
      have smaller : ∀ m < fuel, AtomWords Q r prm src act rd m :=
        fun m lt => ih m (Nat.lt_succ_of_lt lt)
      cases depth with
      | zero => rw [atomActs] at made; cases made
      | succ d =>
        rw [atomActs] at made
        split at made
        · rename_i token kids
          simp only [withAtom, kids] at ok
          cases value : literalValue token with
          | error why => rw [value] at made; cases made
          | ok v =>
            rw [value] at made ok
            obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 made
            cases eq
            have same : s = t := by cases ok; rfl
            subst t
            exact ⟨Emptied.refl _, fun _ _ mem => (by simp at mem), fun _ _ at_ _ => at_⟩
        · rename_i amp p kids
          exact absurd (show Borrowing a from ⟨amp, p, kids⟩) (not_borrow (rd := rd) walk)
        · cases made
        · rename_i o p kids
          have moves : atomActs rd name (d + 1) (.node "atom" [.leaf o, p]) = some (as, x) := by
            rw [atomActs]
            exact made
          have same : (withAtom prm src act rd.names (fuel + 1) a : (Held → Row Q) → Row Q) =
              withAtom prm src act rd.names (fuel + 1) (.node "atom" [.leaf o, p]) := by
            funext k
            rw [withAtom_move kids, withAtom_move (n := .node "atom" [.leaf o, p]) rfl]
          rw [same] at walk
          exact moved moves plain walk ⟨z, rfl⟩
        · rename_i p notLeaf _ noBorrow kids
          cases p with
          | leaf token => exact (notLeaf token rfl).elim
          | node pr ps =>
            have notBorrow : pr ≠ "borrow_expr" := by intro eq; subst pr; exact noBorrow ps rfl
            rw [measures] at made
            cases measure : measured? prm src (.node pr ps) with
            | none =>
              rw [measure] at made
              obtain ⟨⟨_, q⟩, place_, rest⟩ := Option.bind_eq_some_iff.1 made
              obtain ⟨op, read, eq⟩ := Option.bind_eq_some_iff.1 rest
              cases eq
              exact offset_read keys smaller measure place_ read kids notBorrow walk
            | some pair =>
              obtain ⟨b, how⟩ := pair
              rw [measure] at made
              obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.1 made
              cases eq
              cases how with
              | constant n => exact offset_measure keys smaller measure (.inl ⟨n, rfl⟩) found kids notBorrow walk
              | word path => exact offset_measure keys smaller measure (.inr ⟨path, rfl⟩) found kids notBorrow walk
              | elements => exact offset_length keys smaller measure (.inl rfl) found kids notBorrow walk
              | entries => exact offset_length keys smaller measure (.inr rfl) found kids notBorrow walk
        · cases made

/-- A listed exchange operand supplies both source readings. The
integer evidence is local to this walk, including its nested offsets. -/
theorem listed {sp : SourceStateParams (R.setting program)} {fn : SourceFn} {pt : SourcePt}
    {tree : Tree} {top : Nat} {q : SPos} {written : Tree → Tree}
    (row : (tree, rd, top, q, written) ∈ rowReads prm sp src fn pt) (plain : r.redirect = [])
    {depth fuel : Nat} {name : String} {p : Tree} {at_ : PlaceAt} {kp : KeyedPlace}
    {as : List (Act (R.setting program))} {s t : Store} {es : List RowEvent}
    (found : placeActs rd name depth p = some (as, at_))
    (walk : Walks (Q := Q) r s (withPlace prm src act rd.names fuel p) (.gives t es kp)) :
    ExchangeWords act s t as :=
  place (reading_key row) (fun m _ => atoms (reading_key row) (reading_measure row) plain m) found walk

end Kernel.DescribeProof.ExchangeWords
