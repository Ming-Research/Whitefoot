module

public import Whitefoot.DescribeProof.Expressions.ExchangeConsumed
public import Whitefoot.DescribeProof.Expressions.ExchangeOffsets
public import Whitefoot.DescribeProof.Expressions.StoresLeft
public import Whitefoot.DescribeProof.PassedLive

/-!
# Whole consumptions before the two exchange reads [OP-11]

A later successful read witnesses that its root survived every
consumption. Use the suffix of the same walk after each move.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof PassedLive

variable {σ : StateSetting} {act : ActId} {bs : List (Act σ)}
  {S : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}

/-- Each consumed name holds a word in some store obtained by emptying
places in the initial store. The walk supplies the order of the moves. -/
structure ExchangeWords (act : ActId) (s t : Store) (acts : List (Act σ)) : Prop where
  emptied : Emptied s t
  word : ∀ x k, Act.write x [] .consumed k ∈ acts → ∃ u z, Emptied s u ∧
    u.root? (.binding act x) = some (.owned (.int 64 false z))
  /-- What a root holds is still there after the walk, but where it was a word. -/
  stays : ∀ r h, s.root? r = some h → (∀ z, h ≠ .owned (.int 64 false z)) → t.root? r = some h

namespace ExchangeWords

variable {s t u : Store} {cs : List (Act σ)}

theorem append (first : ExchangeWords act s t bs) (second : ExchangeWords act t u cs) :
    ExchangeWords act s u (bs ++ cs) := by
  refine ⟨first.emptied.trans second.emptied, ?_, fun r h at_ no => second.stays r h (first.stays r h at_ no) no⟩
  intro x k mem
  rcases List.mem_append.1 mem with left | right
  · exact first.word x k left
  · obtain ⟨atMove, z, before, old⟩ := second.word x k right
    exact ⟨atMove, z, first.emptied.trans before, old⟩

theorem moved {Q : Type} {rd : ActReads σ} {name x : String} {depth fuel : Nat}
    {o : Tok} {p : Tree} {reach : StrandReach} {prm : RowParams} {src : Source}
    {events : List RowEvent} {h : Held}
    (made : atomActs rd name depth (.node "atom" [.leaf o, p]) = some (bs, x))
    (plain : reach.redirect = [])
    (walk : Walks (Q := Q) reach s (withAtom prm src act rd.names fuel (.node "atom" [.leaf o, p]))
      (.gives t events h))
    (demand : ∃ z, h = .owned (.int 64 false z)) : ExchangeWords act s t bs := by
  obtain ⟨z, rfl⟩ := demand
  obtain ⟨root, rfl, _, old, put, _⟩ := exchange_moved_atom made plain walk
  have set : s.setRoot (.binding act root) none = t := Option.some.inj put
  subst t
  refine ⟨Emptied.take _ _, ?_, fun r h at_ no => ?_⟩
  case refine_2 =>
    by_cases here : r = .binding act root
    · subst here
      exact absurd (Option.some.inj (at_.symm.trans old)) (no z)
    · exact (Store.root?_setRoot_other s none here).trans at_
  intro r k mem
  rcases List.mem_cons.1 mem with impossible | rest
  · cases impossible
  · cases List.mem_singleton.1 rest
    exact ⟨s, z, Emptied.refl s, old⟩

end ExchangeWords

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

/-- A local selector can have been established before the first
operand ran. A whole-root move cannot turn its backing aggregate
into the integer observed at a later offset. -/
theorem exchange_moves {rd : ActReads σ} {name : String} {fuel : Nat} {operand : Tree} {right : PlaceAt}
    (made : placeActs rd name fuel operand = some (bs, right))
    (placed : NamesPlaced rd.names act S a prior)
    {v : SValuation} (input : prior v) (cv : CoversUnder σ S a v)
    (formed : S.actsFormed bs = true) (taken : ActsTaken σ S bs a b prior out) (given : ∃ w, out w)
    {q : Place} {h : Held} (read : b.store.get? q = some h)
    (words : ExchangeWords act a.store b.store bs)
    {Ty : Type} [DecidableEq Ty] {entry : Store} {body : Body Ty} (apart : entryKeysApart entry body act)
    {g : Held} (sources : ∀ t ∈ g.selectors, EntryKey entry body act t ∨
      ∃ s, Emptied s a.store ∧ selectorBacked (s.get? t) = true) :
    ∀ x k y, Act.write x [] .consumed k ∈ bs → a.place x = some y →
      q.root ≠ y.root ∧ (∃ z, a.store.root? y.root = some (.owned (.int 64 false z))) ∧
      ∀ t ∈ g.selectors, t.root ≠ y.root := by
  intro x k y used pos
  obtain ⟨location, away⟩ := exchange_move_root made placed input cv formed taken given read used
  have eq : y = Place.binding act x := Option.some.inj (pos.symm.trans location)
  subst y
  obtain ⟨s, z, before, integer⟩ := words.word x k used
  have old : a.store.root? (.binding act x) = some (.owned (.int 64 false z)) := by
    rcases before.roots (.binding act x) with same | gone
    · exact same.symm.trans integer
    · rw [gone] at integer
      cases integer
  refine ⟨away, ⟨z, old⟩, ?_⟩
  intro t ht
  change t.root ≠ .binding act x
  rcases sources t ht with inherited | ⟨u, lead, backed⟩
  · have outside := (apart t inherited).1
    intro same
    simp [outsideAct, same] at outside
  · rcases lead.roots (.binding act x) with same | gone
    · exact exchange_index_misses (same.symm.trans old) backed
    · rw [gone] at old
      cases old

end Kernel.DescribeProof
