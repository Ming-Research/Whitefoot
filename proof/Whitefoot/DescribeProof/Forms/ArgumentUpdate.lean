import Whitefoot.DescribeProof.Expressions.MovedTarget
import Whitefoot.DescribeProof.Forms.ArgumentPrefix
import Whitefoot.OwnProofs.RowPart

/-!
# Borrowed arguments after taking the target of an update (#2122, #2154)

The row finishes or stops in an operation. An earlier read or consumption therefore
cannot have failed in the actual store. Compare the operand with its
own continuation to the same operand ending in a control naming its
value. This keeps the actual prefix for the separation proof and tells
us the value even if the next argument stops.
-/

namespace Kernel.FormsProof

open DescribeProof

variable {P : Type} {r : StrandReach} {start : Row P} {initial : Store} {q : Place}

private theorem cut_runs {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix r start initial row s acc) : execRow r start initial [] = execRow r row s acc := by
  induction path with
  | entry => rfl
  | step _ move ih => exact ih.trans (move.runs _)

private def ReplayAt (r : StrandReach) (start : Row P) (initial : Store) (q : Place)
    (row marked : Row P) : Prop :=
  ∀ {s t acc}, RowPrefix r start initial row t acc → DescribeProof.Took q acc → SameOff q s t →
    ∀ {result}, execRow r row t acc = result → (∀ why, result = .stuck why → stuckOwner why = some .operations) →
    ∀ {pre s' events ctl}, execRow r marked s pre = .ok s' events ctl →
      ∃ t', execRow r marked t pre = .ok t' events ctl ∧ SameOff q s' t'

private theorem replay_operands (apart : ApartFrom r start initial q) :
    OperandRelation (ReplayAt r start initial q) where
  outside := by
    intro why s t acc path took same reason ran owner pre s' events ctl done
    cases done
  read := by
    intro p k l ih s t acc path took same why ran owner pre s' events ctl done
    have off := (apart path took rfl).1
    rw [execRow] at ran
    split at ran
    · next x ok there =>
      simp only [execRow, same.defined off there ok, (same.holds _ off).trans there] at done
      obtain ⟨u, value, after⟩ := ih x (path.step (.read rfl ok there)) (took.more _) same ran owner
        (pre := pre ++ [.access { kind := .read, place := p.redirectBy r.redirect } none]) done
      exact ⟨u, by simp only [execRow, ok, there]; exact value, after⟩
    · exact absurd (owner _ ran.symm) (by decide +kernel)
  consume := by
    intro p k l mark ih s t acc path took same why ran owner pre s' events ctl done
    have off := (apart path took rfl).1
    rw [execRow] at ran
    split at ran
    · next x t' ok there put =>
      have held := (same.holds _ off).trans there
      obtain ⟨u, wrote⟩ := FirstAccess.put_none (s := s) (q := p.redirectBy r.redirect)
        (by unfold Store.holds; rw [held]; rfl)
      simp only [execRow, same.defined off there ok, held, wrote] at done
      let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
      obtain ⟨v, value, after⟩ := ih x (path.step (.consume rfl ok there put)) (took.more _)
        (same.put off wrote put) ran owner (pre := pre ++ [.access a (if mark then some x else none)]) done
      exact ⟨v, by simp only [execRow, ok, there, put]; exact value, after⟩
    · exact absurd (owner _ ran.symm) (by decide +kernel)

variable {prm : RowParams} {src : Source} {act : ActId} {names : List (String × String)} {fuel : Nat}
  {args : List Tree} {k : List Held → Row P} {u s : Store} {acc : List RowEvent}

private theorem cut_took {left cont t events}
    (cut : ArgumentCut r prm src act names fuel args k u acc left cont t events)
    (took : DescribeProof.Took q acc) : DescribeProof.Took q events := by
  induction cut with
  | first => exact took
  | next _ _ ih => exact ih.more _

/-- A completed direct borrow still names a place when the symbolic
walk keeps the target that the actual update has taken. -/
theorem PrefixBorrows.replay (present : PrefixBorrows r prm src act names fuel args k u acc)
    (path : RowPrefix r start initial (withAtoms prm src act names fuel args k) u acc)
    (apart : ApartFrom r start initial q) (took : DescribeProof.Took q acc) (same : SameOff q s u)
    {result : RowResult P} (ran : execRow r (withAtoms prm src act names fuel args k) u acc = result)
    (owner : ∀ why, result = .stuck why → stuckOwner why = some .operations) :
    PrefixBorrows r prm src act names fuel args k s acc := by
  refine present.transfer (SameOff q) same (fun h => h.places) ?_
  intro a rest fin t evs before cut off after more h walk
  have actual := cut.prefix path
  have stop := (cut_runs actual).symm.trans ((cut_runs path).trans ran)
  have taken := cut_took cut took
  let cont := fun x => withAtoms prm src act names fuel rest (ArgumentTail fin x)
  let mark := fun x => Row.finish (heldMark (P := P) x)
  have rel : ∀ x, ReplayAt r start initial q (cont x) (mark x) := by
    intro x b c records reached moved same' reason result op pre last events ctl done
    change RowResult.ok b pre (heldMark x) = RowResult.ok last events ctl at done
    cases done
    exact ⟨c, rfl, same'⟩
  have both : ReplayAt r start initial q (withAtom prm src act names fuel a cont)
      (withAtom prm src act names fuel a mark) :=
    ((replay_operands apart).operands prm src act names fuel).1 a cont mark rel
  have done : execRow r (withAtom prm src act names fuel a mark) before [] =
      .ok after more (heldMark h) := walk mark []
  obtain ⟨last, read, same'⟩ := both actual taken off stop owner done
  obtain ⟨result, step, _⟩ := ends_atom (P := P) (r := r) prm src act names fuel a t
  cases result with
  | stops reason =>
    have bad := (step mark []).symm.trans read
    cases bad
  | gives final events x =>
    have eq : RowResult.ok final events (heldMark (P := P) x) = .ok last more (heldMark h) :=
      (step mark []).symm.trans read
    obtain ⟨rfl, rfl, namesEq⟩ := RowResult.ok.inj eq
    obtain rfl := heldMark_names _ _ namesEq
    exact ⟨_, step, same'⟩

theorem PrefixBorrows.update (present : PrefixBorrows r prm src act names fuel args k u acc)
    (path : RowPrefix r start initial (withAtoms prm src act names fuel args k) u acc)
    (apart : ApartFrom r start initial q) (took : DescribeProof.Took q acc) (same : SameOff q s u)
    {why : String} (ran : execRow r (withAtoms prm src act names fuel args k) u acc = .stuck why)
    (owner : stuckOwner why = some .operations) :
    PrefixBorrows r prm src act names fuel args k s acc :=
  present.replay path apart took same ran (by intro _ eq; cases eq; exact owner)

theorem PrefixBorrows.success (present : PrefixBorrows r prm src act names fuel args k u acc)
    (path : RowPrefix r start initial (withAtoms prm src act names fuel args k) u acc)
    (apart : ApartFrom r start initial q) (took : DescribeProof.Took q acc) (same : SameOff q s u)
    {store events c} (ran : execRow r start initial [] = .ok store events c) :
    PrefixBorrows r prm src act names fuel args k s acc :=
  present.replay path apart took same ((cut_runs path).symm.trans ran) (by intro _ eq; cases eq)

end Kernel.FormsProof
