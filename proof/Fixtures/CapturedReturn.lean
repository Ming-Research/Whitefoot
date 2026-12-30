import Fixtures.BodyReturns
import Fixtures.SelectedReferences

/-! # A postcondition on the count that a call argument captured [REF-4] -/

namespace CapturedReturn

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

-- The two equal dereference prefixes serve different reads. Neither order
-- may lend an element read the count's justification.
private def purposes (a b : Term) : List (Option (String × Bool)) :=
  let s := Stated.rel (.cmp .eq a b)
  let os := s.owedSelections.map (ScopedRead.obligation .postcondition 0)
  (ExitOccurrence.ofList os).map (·.lengthPrefix)

private def countOfR := Term.measure (.deref (.name "r")) "len"
private def firstOfR := Term.index (.deref (.name "r")) (.lit 64 false 0)

#guard purposes countOfR firstOfR == [some ("r", false), none, none, none]
#guard purposes firstOfR countOfR == [none, none, some ("r", false), none]
#guard purposes (.entry countOfR) (.measure (.deref (.entry (.name "r"))) "len") ==
  [some ("r", true), none, some ("r", true), none]

private def needsCountOnly (a b : Term) : List Bool :=
  let s := Stated.rel (.cmp .eq a b)
  (ExitOccurrence.ofList (owedFrom .postcondition 0 [s])).map fun o =>
    o.onlyLengths "r" false

#guard needsCountOnly countOfR firstOfR == [true, true, false, false, false]
#guard needsCountOnly firstOfR countOfR == [false, false, true, true, false]
#guard needsCountOnly countOfR (.lit 64 false 2) == [true, true, true]

def sourceText := program
  ("fn replace(r: &[u64], v: &Array<u64, 3>) -> made: u64 writes(v) contract {\n" ++
   "  requires r^.len == 2_u64;\n  ensures r^.len == 2_u64;\n} {\n" ++
   "  let fresh = array_filled::<u64, 3>(value: 9_u64);\n" ++
   "  set v^ = fresh;\n  return 4_u64;\n}\n\n")
  ["  let a = array_filled::<u64, 3>(value: 1_u64);",
   "  let got = replace(r: &a[0_u64..2_u64], v: &a);", "  let again = got;"]

structure Seen where
  count : Option Int
  emptyStore : Option Int
  missing : Option Int
  reads : List Bool
  holds : List Bool
  deriving Repr

def observe : Except String Seen := do
  let r ← followRun DeclaredPlaces.params sourceText
  let σ := tracedOf r.d
  let code : SourceCode := { source := r.src, params := r.prm }
  let some decl := r.params.declared "replace" | throw "missing declaration"
  let some (store, passed, h, rs, last) := r.carries.zipIdx.findSome? fun (k, i) => do
    let g ← atPoint k.prev
    let strand ← k.prev.strand? []
    let .ok store _ (.call entry passed _ resume) :=
      execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] | none
    guard (entry.fn == "replace")
    let later := r.carries.drop (i + 1)
    let (h, rs, last) ← BodyReturns.calleeEnd code g.act later
    guard (later.any fun n => (atPoint n.prev).any fun f => f.act == g.act && f.point == resume)
    return (store, passed, h, rs, last)
    | throw "no completed call of replace"
  let some (.range base es _) := passed.lookup "r" | throw "missing range"
  let some (.ref p _) := passed.lookup "v" | throw "missing array"
  unless base.toPlace == p && es.length == 2 && es.all (fun q =>
      sameHeld (store.get? q) (some (.owned (.int 64 false 1))) &&
      sameHeld (last.store.get? q) (some (.owned (.int 64 false 9)))) do
    throw "wrong selection or replacement"
  let params ← decl.ctx.params.mapM fun (x, ty) => do
    let some held := passed.lookup x | throw s!"missing argument {x}"
    return ({ name := x, root := .binding h.act (entryName x), held, ty } : RootEntry σ.toRelSetting)
  let c := decl.contract
  let result : RootEntry σ.toRelSetting :=
    ⟨c.result, .binding h.act c.result, .owned (packResults rs), decl.resultTy⟩
  let frame := returnFrame σ params result store last.store last.trace
  let root := Root.binding h.act (entryName "r")
  unless (lastBind last.trace root).isSome && !σ.refValid last.trace root do
    throw "expected a bound range invalidated by replacement"
  let len := countOfR
  let owed := owedAtExit c ⟨none⟩ false (fun _ => none)
  unless (ExitOccurrence.ofList owed).map (·.lengthPrefix) == [some ("r", false), none, none] do
    throw "missing standalone prefix or unexpected exit obligations"
  let empty := { last.store with roots := [] }
  let lost := { frame with roots := frame.roots.filter (·.name != "r") }
  let keyed := { frame with roots := frame.roots.map fun e =>
    if e.name == "r" then { e with held := .range p.keyedBase es [p] } else e }
  unless frame.retainedLength "r" == some 2 && (frame.bind "r" 7).retainedLength "r" == none &&
      (lost.retainedLength "r").isNone && (keyed.retainedLength "r").isNone do
    throw "the retained argument must be an unshadowed ordinary range"
  let mixed := ExitOccurrence.ofList (owedFrom .postcondition 0
    [.rel (.cmp .eq countOfR firstOfR)])
  unless mixed.map (ExitOccurrence.readsHeld σ c frame) == [true, true, false, false, false] &&
      !(ExitOccurrence.ofList owed).any (ExitOccurrence.readsHeld σ c lost) &&
      !(ExitOccurrence.ofList owed).any (ExitOccurrence.readsHeld σ c keyed) do
    throw "a count cannot justify an element, missing argument or invalid Entries read"
  return {
    count := evalInt σ.toRelSetting frame len
    emptyStore := evalInt σ.toRelSetting { frame with entry := empty, now := empty } len
    missing := evalInt σ.toRelSetting lost len
    reads := (ExitOccurrence.ofList owed).map (ExitOccurrence.readsHeld σ c frame)
    holds := owed.map fun o => match o with
      | .defined _ _ t => t.definedIn σ.toRelSetting frame
      | .holds _ _ s _ => decideStated σ.toRelSetting frame s
      | _ => false }

#eval expectRun "captured count after whole replacement" (fun (s : Seen) =>
  s.count == some 2 && s.emptyStore == some 2 && s.missing.isNone &&
  s.reads == [true, true, true] && s.holds == [true, true, true]) observe

end CapturedReturn
