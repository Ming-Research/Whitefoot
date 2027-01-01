module

public import Whitefoot.Step

/-!
# What a code's points owe a join

The keys of the starts a point owes, and how a row's control keeps them.
`JoinsOwed.lean` proves from them that every start is joined.
-/

@[expose] public section

namespace Kernel

variable {P K : Type}

/-- What a code's points owe: the starts a point owes a join, each by a key;
whether the activation at a point may have contexts whose results no binding
receives; and the place that receives the result of the start with a key. What
the contexts kept rest on nothing else: `starts` and `near` say besides which
points' rows may start or join a context at all, and which points a row may go
on at in its own activation, for a member of a site, whose rows do neither.
The keys at a binding start and its join identify the same statement. -/
structure Owing (P K : Type) where
  owes : P → K → Prop
  whole : P → Prop
  place : ActId → K → Place
  launches : P → K → Prop
  joins : P → K → Prop
  starts : P → Prop
  near : P → P → Prop

namespace Owing

variable (w : Owing P K)

/-- The point owes no start a join. -/
def Clear (p : P) : Prop := ∀ k, ¬ w.owes p k

/-- Point `n` owes what `p` does. -/
def Same (p n : P) : Prop := (∀ k, w.owes n k ↔ w.owes p k) ∧ (w.whole p → w.whole n) ∧ w.near p n

/-- A control of the row at `p` changes what is owed as it changes which
contexts the activation has started and not joined. -/
def Keeps (p : P) (act : ActId) : Control P → Prop
  | .goto n => w.Same p n
  | .call e _ _ r => w.Clear e ∧ w.Same p r
  | .ret _ => w.Clear p ∧ ¬ w.whole p
  | .tail e _ _ => w.Clear e ∧ w.Clear p ∧ ¬ w.whole p
  | .start e _ (some d) n _ => w.Clear e ∧ w.starts p ∧ ∃ k, d = w.place act k ∧ ¬ w.owes p k ∧
      (∀ k', w.owes n k' ↔ w.owes p k' ∨ k' = k) ∧ (w.whole p → w.whole n) ∧ w.launches p k ∧ w.near p n
  | .start e _ none n _ => w.Clear e ∧ w.starts p ∧ w.Same p n ∧ w.whole n
  | .join n => w.Clear n ∧ w.near p n
  | .joinOne d n => w.starts p ∧ ∃ k, d = w.place act k ∧ w.owes p k ∧
      (∀ k', w.owes n k' ↔ w.owes p k' ∧ k' ≠ k) ∧ (w.whole p → w.whole n) ∧ w.near p n ∧ w.joins p k
  | .overlap ms _ n => (∀ e ∈ ms, w.Clear e.1) ∧ w.Same p n
  | .create _ _ _ _ n => w.Same p n
  | .share _ _ n => w.Same p n
  | .close _ _ _ => False
  | .scopeExit _ _ n => w.Same p n
  | .atomicBegin _ _ n => w.Same p n
  | .atomicEnd n => w.Same p n
  | .host _ _ _ _ _ n => w.Same p n
  | .input _ _ => False
  | .endExecution .. => True

end Owing

end Kernel
