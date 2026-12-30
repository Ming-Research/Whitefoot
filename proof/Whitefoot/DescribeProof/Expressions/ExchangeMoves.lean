import Whitefoot.DescribeProof.Expressions.ExchangeConsumed
import Whitefoot.DescribeProof.Expressions.StoresLeft
import Whitefoot.DescribeProof.PassedLive

/-!
# Whole consumptions before the two exchange reads [OP-11]

A later successful read witnesses that its root survived every
consumption. Use the suffix of the same walk after each move.
-/

namespace Kernel.DescribeProof

open FormsProof PassedLive

variable {σ : StateSetting} {act : ActId} {bs : List (Act σ)}
  {S : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}

private theorem exchange_survived {q : Place} {h : Held} :
    ∀ {as : List (Act σ)} {st : State σ} {c : ArrivalAt σ} {inputs : SValuation → Prop},
      Formed.ArgumentActs as → st.actsFormed as = true → ActsTaken σ st as c b inputs out →
      (∃ w, out w) → (∀ x k p, Act.write x [] .consumed k ∈ as → c.place x = some p → p.path = []) →
      b.store.get? q = some h →
      ∀ x k p, Act.write x [] .consumed k ∈ as → c.place x = some p → q.root ≠ p.root
  | [], _, _, _, _, _, _, _, _, _, _, _, _, mem, _ => by cases mem
  | op :: ops, st, c, inputs, args, formed, taken, given, whole, read, x, k, p, mem, pos => by
    obtain ⟨one, rest⟩ := RootTypes.formed_cons formed
    obtain ⟨d, mid, head, tail⟩ := taken_split [op] (ys := ops) taken
    obtain ⟨v, batch, _, cv, _, took⟩ := one_covered head (PassedLive.taken_from tail given)
    have places := operand_act_place (args op List.mem_cons_self) one took cv.2.1
    have later : Formed.ArgumentActs ops := fun z hz => args z (List.mem_cons_of_mem _ hz)
    have all : ∀ r j y, Act.write r [] .consumed j ∈ ops → d.place r = some y → y.path = [] :=
      fun r j y hy at_ => whole r j y (List.mem_cons_of_mem _ hy) (by rw [← places]; exact at_)
    rcases List.mem_cons.1 mem with eq | inside
    · subst op
      obtain ⟨y, hy, put, _⟩ := PassedLive.move_taken one took cv.2.1
      have eq : p = y := Option.some.inj (pos.symm.trans hy)
      subst p
      have stored := operands_back later rest tail given all read
      intro same
      obtain ⟨r, path⟩ := y
      obtain rfl : path = [] := whole x k _ List.mem_cons_self hy
      have set : c.store.setRoot r none = d.store := Option.some.inj put
      have gone : d.store.root? q.root = none := by
        rw [same, ← set]
        exact Store.root?_setRoot_self _ _ _
      rw [FrameStep.get?_of_root?_none gone] at stored
      cases stored
    · exact exchange_survived later rest tail given all read x k p inside (by rw [places]; exact pos)

/-- Pin the move to the binding in this activation. In particular
a different activation's binding of the same name cannot stand in. -/
theorem exchange_move_root {rd : ActReads σ} {name : String} {fuel : Nat} {operand : Tree} {right : PlaceAt}
    (made : placeActs rd name fuel operand = some (bs, right))
    (placed : NamesPlaced rd.names act S a prior)
    {v : SValuation} (input : prior v) (cv : CoversUnder σ S a v)
    (formed : S.actsFormed bs = true) (taken : ActsTaken σ S bs a b prior out) (given : ∃ w, out w)
    {q : Place} {h : Held} (read : b.store.get? q = some h)
    {x k : String} (used : Act.write x [] .consumed k ∈ bs) :
    a.place x = some (Place.binding act x) ∧ q.root ≠ (Place.binding act x).root := by
  have binding : ∀ r j, Act.write r [] .consumed j ∈ bs → a.place r = some (Place.binding act r) := by
    intro r j mem
    rcases ((operands_empty rd fuel).place _ _ _ made _ mem).2 with leaves | ⟨tok, _, _, scope, eq⟩
    · cases leaves
    · cases eq
      exact placed v input cv tok r scope
  have args : Formed.ArgumentActs bs := (Formed.argument_walks rd fuel).place _ _ _ made
  refine ⟨binding x k used, exchange_survived args formed taken given ?_ read x k _ used (binding x k used)⟩
  intro r j p mem pos
  cases Option.some.inj (pos.symm.trans (binding r j mem))
  rfl

end Kernel.DescribeProof
