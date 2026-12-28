import Fixtures.WaitingReads
import Fixtures.KeyReads

/-!
# Handle resolution before a guard (#2225)

Separate the source edge, which depends on the shape of the target,
from the ownership check on an actual binding read.
-/

namespace HandleTransfers

open Kernel Fixture FirstCaseProbe

private def target (text : String) : Option (Source × SourceFn × Tree) := do
  let tree ← DeclaredPlaces.treeOf ("fn test(cell: &Shared<u8>, table: Array<Shared<u8>, 2>, k: &u64) -> result: u8 reads(cell), reads(k) waits {\n" ++
    "  atomic value = &" ++ text ++ " {\n    return value^;\n  }\n}\n")
  let src := readSource tree
  let f ← src.fn? "test"
  let (_, p) ← (atomicTargets (← stmtAt f.body [0])).head?
  return (src, f, p)

/-- Supply the type of the target so a failed edge cannot be due to
the first case's limited lookup of array types. -/
private def transfer (text : String) : Option (Bool × Bool × Bool × Bool) := do
  let (src, f, p) ← target text
  let ty ← firstCaseTyOf ["Shared", "<", "u8", ">"]
  let params := { stateParamsOf firstCaseParams src with exprTy := fun _ _ _ => some (.owned ty) }
  let pt := sp "test" [0]
  let (_, rd, fuel, _, _) ← (rowReads firstCaseParams params src f pt).head?
  let (_, path) ← placeActs rd "handle" fuel p
  let edges := symEdgesOf firstCaseParams params src f pt
  let code := srcCode firstCaseParams params src
  let here := (code.transfers firstCaseDerives).filter fun (q, _, _) => q == SPt.of pt
  return (path.through.isSome, !edges.isEmpty, !here.isEmpty, here.any fun (_, st, acts) =>
    st.isSome && acts.any fun | .read _ "k" [] => true | _ => false)

#guard transfer "cell^" == some (true, false, false, false)
#guard transfer "table[k^]" == some (false, true, true, true)

open OwnFixture OwnCounter

/-- Exercise the reference part of resolution against a real map-key
access. The store of the arrival differs at an unrelated binding.
This checks the first read only, independently of the later byte reads. -/
private def captured (wrong : Bool) : Option (Bool × Bool × Bool × Bool) := do
  let (src, fn, p) ← target "table[k^]"
  let L := KeyReads.keyed .form 1 3
  let (m, f, _) ← stepAt L (0, 4)
  let (st, _) ← rootFrame m
  let (c, a, _) ← nodeAt? cells L.prog L.pr 0 4
  let val := fun i : Sym => if i == 5 then Sparse.index [97, 255] else i.own
  let path : RPlace T := at_ "table" [.key 5]
  let sa ← (resolveAccesses (keyWidths val) c a path).head?
  let arrival := m.store.setRoot (.binding f.act "other") (some (.owned .unit))
  let row : Row SourcePt := withPlace firstCaseParams src f.act (scopeAt fn [0]) 80 p
    fun _ => .outside "end of handle resolution"
  let .read q _ := row | none
  let h ← arrival.get? q
  let actual ← m.store.get? q
  guard (q == Place.binding f.act "k" && h.targets.isSome && sameHeld (some h) (some actual))
  let acc : Access := { kind := .read, place := if wrong then Place.binding f.act "table" else q }
  return (accessMatches cells val m.store m.store f.act [] acc sa,
    accessHeld c val m.store m.store (stackRootTy L.prog { node := some } st.frames m.store) f.act [] acc sa,
    Kernel.refValid m.trace q.root, Kernel.refValid #[] q.root)

#guard captured false == some (true, true, true, false)
#guard captured true == some (false, true, true, false)

end HandleTransfers
