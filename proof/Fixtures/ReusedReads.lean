import Fixtures.StateCounterexamples
import Fixtures.StatementInstances

/-!
# The type of an older value that a read names again

A read of a place that the state has read already names the older value. It makes no
node, so `NewNodesTaken` asks nothing of it, and `ActTaken` asks that the value has its
node's type (`ValueTyped`). Here `a` holds two integers and the state has the read `r1`
of `a[i]`, a `u64`. The same place is read directly and through a reference that `r`
holds. An integer of another width or sign is a content in range, which the store has
there too, and neither read of it is taken.
-/

namespace ReusedReads

open Kernel RelProbe StateProbe StateCounter StatementInstances

instance : DecidableEq cx.Ty := inferInstanceAs (DecidableEq T)

/-- `ActTaken` has no direct read whose value does not have its type. -/
theorem read_refused {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {name root : String}
    {path : SPath} (ill : valueTypedB (st.perform (.read name root path)) v name = false) :
    ¬ ActTaken σ st v a b (.read name root path) := by
  intro taken
  rw [valueTypedB_iff.2 taken.2.2.2.2.2.2] at ill
  cases ill

/-- Nor one through a reference. -/
theorem through_refused {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {name ref : String}
    {path : SPath} (ill : valueTypedB (st.readThrough name ref path) v name = false) :
    ¬ ActTaken σ st v a b (.readThrough name ref path) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, typed⟩
  rw [valueTypedB_iff.2 typed] at ill
  cases ill

/-- After `let r = &a[i];`. -/
def st : Cx := ReusedReadNoContent.st.applyAll
  [.form "b" "a" [.index "i"] (T.ref u64) none, .declare "r" "r" "b" "r0"]

/-- `a` holds `w` twice, and `r` a valid reference to the second. -/
def a (w : Owned) : ArrivalAt cx :=
  { arriveCx [("a", .owned (.fullArray [w, w])),
      ("r", .ref ((pl "a").below (cx.toRelSetting.slotPath (T.arr u64) 1)))] with
    history := ([rootOf "r"] : List Root) }

def v (w : Owned) : SValuation := val (a w) [("entry a", .fullArray [w, w])] [("i", o 1)]

def direct : Act cx := .read "x" "a" [.index "i"]
def through : Act cx := .readThrough "x" "b" []

/-- Whether the read names `r1`, which holds what the store has at the place, and makes
no node. This is what `ActTaken` asked of its value before. -/
def namesOlder (act : Act cx) (w : Owned) : Bool :=
  (st.perform act).canon "x" == "r1" && newNodesB st (v w) act &&
    sameHeld (contentIn (evalAll cx (v w) (st.perform act)) "r1") (some (.owned w))

def typed (act : Act cx) (w : Owned) : Bool := valueTypedB (st.perform act) (v w) "x"

def taken (act : Act cx) (w : Owned) : Bool := (takeActs (v w) st [act] (a w) (v w)).isSome

#guard st.WellFormed && direct.formedIn st && through.formedIn st
#guard [direct, through].all fun act => namesOlder act (u 2) && typed act (u 2) && taken act (u 2)
-- The same number with 32 bits, and with a sign.
#guard [direct, through].all fun act => [Owned.int 32 false 2, .int 64 true 2].all fun w =>
  namesOlder act w && !typed act w && !taken act w

end ReusedReads
