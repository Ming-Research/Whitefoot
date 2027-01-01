import Fixtures.KeyReads
import Fixtures.TypedWalks

/-!
# Handle resolution before a guard (#2225)

Separate the source edge, which depends on the shape of the target,
from the ownership check on an actual binding read.
-/

namespace HandleTransfers

open Kernel Fixture FirstCaseProbe

private def target (text : String) (indexedGuard : Bool := false) : Option (Source × SourceFn × Tree) := do
  let args := if indexedGuard then "k: u64, mask: Array<Bool, 2>" else "k: &u64"
  let tree ← DeclaredPlaces.treeOf ("fn test(cell: &Shared<u8>, table: Array<Shared<u8>, 2>, " ++ args ++ ") -> result: u8 reads(cell), reads(k) waits {\n" ++
    "  atomic value = &" ++ text ++ " {\n    return value^;\n  }\n}\n")
  let src := readSource tree
  let f ← src.fn? "test"
  let (_, p) ← (atomicTargets (← stmtAt f.body [0])).head?
  return (src, f, p)

private def targetPositions : Option (Bool × Bool) := do
  let (_, f, p) ← target "table[k] when mask[k]" true
  return (TypedWalks.typed f [0] (placeExpr p), TypedWalks.typed f [0, 0, 0] (placeExpr p))

#guard targetPositions == some (true, false)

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
  -- A stable parameter still has a reference operand. Read it before
  -- reading the handle at its referent and opening the state [SHARE-2].
  if text == "cell^" then
    guard (here.any fun (_, st, acts) =>
      st.isSome && match acts with
        | .read _ "cell" [] :: .read _ root [] :: .atomic state .. :: .form _ formed [] _ none ::
            .declare "value" binder .. :: _ =>
          root == referentName "cell" && state == referentName binder && formed == state
        | _ => false)
  return (path.through.isSome, !edges.isEmpty, !here.isEmpty, here.any fun (_, st, acts) =>
    st.isSome && acts.any fun | .read _ "k" [] => true | _ => false)

#guard transfer "cell^" == some (true, true, true, false)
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
  let .read q more := row | none
  let h ← arrival.get? q
  -- A range cannot be read whole as a numeric offset. This match
  -- supplies no evidence of a successful atomic begin.
  let .outside "a range reference's referent read whole" := more h | none
  let actual ← m.store.get? q
  guard (q == Place.binding f.act "k" && h.targets.isSome && sameHeld (some h) (some actual))
  let acc : Access := { kind := .read, place := if wrong then Place.binding f.act "table" else q }
  return (accessMatches cells val m.store m.store f.act [] acc sa,
    accessHeld c val m.store m.store (stackRootTy L.prog { node := some } st.frames m.store) f.act [] acc sa,
    Kernel.refValid m.trace q.root, Kernel.refValid #[] q.root)

#guard captured false == some (true, true, true, false)
#guard captured true == some (false, true, true, false)

/-- The name in HandlesRead is arbitrary. With the guard's name the
header's entire offset computation occurs again after the declaration.
As in transfer, this probes edge construction only. -/
private def laterOffset : Option Bool := do
  let (src, fn, p) ← target "table[k] when mask[k]" true
  let ty ← firstCaseTyOf ["Shared", "<", "u8", ">"]
  let params := { stateParamsOf firstCaseParams src with exprTy := fun _ _ _ => some (.owned ty) }
  let pt := sp "test" [0]
  let (_, rd, fuel, _, _) ← (rowReads firstCaseParams params src fn pt).head?
  let ([.read name "k" []], _) ← placeActs rd s!"{pt.pos}.{pt.phase} guard" fuel p | none
  let code := srcCode firstCaseParams params src
  return (code.transfers firstCaseDerives).any fun (q, st, acts) =>
    q == SPt.of pt && st.isSome && match acts with
    | .read first "k" [] :: .read .. :: .atomic .. :: .form .. :: .declare .. ::
        .read second "k" [] :: _ => first != name && second == name
    | _ => false

#guard laterOffset == some true

-- A prefix alone cannot identify the next store without an admitted
-- valuation. This does not assert that such inputs arise in Standing.
example {σ : StateSetting} (st : State σ) (a b : ArrivalAt σ) (act : Act σ) :
    ∃ out, ActsTaken σ st [act] a b (fun _ => False) out :=
  ⟨_, .cons st act [] a b b _ _ (permit := .vacuous fun _ no _ => no) (fun _ impossible => impossible.elim) (.nil ..)⟩

private def occupied (m : Machine SourcePt) : Option Bool := do
  let child ← m.strand? [0]
  let .atomic o _ _ _ := child.mode | none
  let f :: _ := child.frames | none
  let fn ← firstCaseSource.fn? f.point.fn
  let (_, p) ← (atomicTargets (← stmtAt fn.body f.point.pos)).head?
  let row : Row SourcePt := withPlace firstCaseParams firstCaseSource f.readAct
    (scopeAt fn f.point.pos) 80 p fun q => .read q.place fun _ => .outside "done"
  let .read place _ := row | none
  let .owned (.handle id) ← m.store.get? place | none
  return m.ended.isNone && child.pending.isEmpty && id == o &&
    m.strands.any (fun y => y.id != child.id && y.holding.contains o) &&
    waitsAtAtomic firstCaseEnv m [0] o

#guard (List.range 6).any fun n =>
  ((stepsAlong firstCaseCode firstCaseEnv
    (waitsAtZeroSchedule ++ [[0]] ++ List.replicate n []) (Machine.start firstCaseCode)).bind occupied) == some true

end HandleTransfers
