import Fixtures.Lowering

/-!
# What part L4 gives its neighbours, put to the machine

`derefStep` reads through a range reference; `resolvePlace` keeps the index a
reference captured at its formation after the binding that gave it is
written; and `edgeReleasesFor` orders the releases of an edge that leaves two
scopes, innermost first and in reverse declaration order within each.
-/

namespace OwnFixture

open Kernel

/-- The slot `k` of the storage binding `a` of activation 0. -/
def slotOf (k : Nat) : Place := (Place.binding ([], 0) "a").below [Layout.slots, k]

#guard derefStep (.range [slotOf 0, slotOf 1, slotOf 2]) (.index 1) == some (.inl (slotOf 1))
#guard derefStep (.range [slotOf 0, slotOf 1, slotOf 2]) .len == some (.inr 3)
#guard derefStep (.ref (slotOf 0)) .whole == some (.inl (slotOf 0))
#guard derefStep (.range [slotOf 0]) .whole == none

/-- A body that formed `r = &a[i]` while `i` was 1, and then set `i` to 0. -/
def capturedBody : Body T :=
  { locals := [("a", "Array<u64>", .own), ("i", "u64", .own), ("r", "u64", .ref)],
    syms := [(7, "i")],
    nodes := [
      nd [.init "a" (.leaf (lit (storage 3 3 0 [some (u 0), some (u 1), some (u 2)])))] [1],
      nd [.init "i" (.leaf (lit (u 1)))] [2],
      nd [.formRef "r" (at_ "a" [.index "Array<u64>" 7])] [3],
      nd [.assign (B "i") (.leaf (lit (u 0))), .scopeExit []] [4],
      nd [.read (via "r")] []] }

/-- The store at the read: `i` holds 0, and `r` the slot it selected. -/
def capturedStore : Store :=
  { roots := [(.binding ([], 0) "a", .owned (storage 3 3 0 [some (u 0), some (u 1), some (u 2)])),
              (.binding ([], 0) "i", .owned (u 0)),
              (.binding ([], 0) "r", .ref (slotOf 1))] }

/-- The values of the symbols now: `i`'s symbol is 0. -/
def nowVal : Valuation := fun s => if s == 7 then 0 else s

#guard ((resolvePlace cells capturedBody nowVal capturedStore ([], 0) (via "r")).map Sel.places) ==
  some [slotOf 1]

/-- A body of three bindings, `c` in a scope inside that of `a` and `b`. -/
def nestedBody : Body T :=
  { locals := [("a", "Box<u64>", .own), ("b", "u64", .own), ("c", "Box<u64>", .own)] }

#guard (edgeReleasesFor cells nestedBody { scope := ["a", "b", "c"], live := ["a", "b", "c"] }
    [["c"], ["a", "b"]] ([], 0)).2.map (·.1) ==
  [Place.binding ([], 0) "c", Place.binding ([], 0) "b", Place.binding ([], 0) "a"]

#guard (edgeReleasesFor cells nestedBody { scope := ["a", "b", "c"], live := ["a", "c"] }
    [["c"], ["a", "b"]] ([], 0)).2.map (·.1) ==
  [Place.binding ([], 0) "c", Place.binding ([], 0) "a"]

#guard (edgeReleasesFor cells nestedBody { scope := ["a", "b", "c"], live := ["a", "b", "c"] }
    [["c"], ["a", "b"]] ([], 0)).1 ==
  [Root.binding ([], 0) "c", Root.binding ([], 0) "a", Root.binding ([], 0) "b"]

end OwnFixture
