import Fixtures.BodyReturns
import Fixtures.SelectedReferences
import Whitefoot.StateJudgments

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

-- A length used as an index has its own prefix. Changing the
-- indexed parameter changes only the need for that parameter's target.
private def indexedByCount (x : String) := Term.index (.deref (.name x)) countOfR

#guard purposes (indexedByCount "r") (.lit 64 false 9) == [none, some ("r", false), none, none]
#guard needsCountOnly (indexedByCount "r") (.lit 64 false 9) == [false, true, true, false, false]
#guard needsCountOnly (indexedByCount "v") (.lit 64 false 9) == [false, true, true, true, true]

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
  let some (store, passed, entered, h, rs, last, back, caller) := r.carries.zipIdx.findSome? fun (k, i) => do
    let g ← atPoint k.prev
    let strand ← k.prev.strand? []
    let .ok store _ (.call entry passed _ resume) :=
      execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] | none
    guard (entry.fn == "replace")
    let later := r.carries.drop (i + 1)
    let entered := (← later.head?).prev.trace
    let (h, rs, last) ← BodyReturns.calleeEnd code g.act later
    let (back, caller) ← later.findSome? fun n => do
      let f ← atPoint n.prev
      guard (f.act == g.act && f.point == resume)
      return (n, f)
    return (store, passed, entered, h, rs, last, back, caller)
    | throw "no completed call of replace"
  let some sig := (r.src.fn? "replace").bind r.params.entry | throw "no entry signature"
  unless sig.captures "r" && !sig.captures "v" && (decl.sig "replace").captures "r" do
    throw "the entry and the call must identify the range independently of the array"
  let [exitPoint] := r.sym.exits.filter (·.point.fn == "replace") | throw "expected one replace exit"
  let derive : State σ → Obligation → Bool := ObligationProblem.derives
  let some st := stateAt r.sym derive exitPoint.point | throw "missing replace exit state"
  let view := exitState sig st (st.canon exitPoint.value)
  let original := owedAtExit sig.contract exitPoint.info false (fun _ => none)
  unless original.length == 3 && (ExitOccurrence.ofList original).all (ExitOccurrence.derived sig derive view) &&
      !(exitRejections r.params r.src r.sym derive).any (·.point.fn == "replace") do
    throw "an original exit obligation failed before count substitution"
  let resumed ← r.stateOf caller
  let memo := evalAll σ (r.value back caller) resumed
  let arrival := r.read back caller
  let values := frameOf σ resumed memo arrival.entry arrival.store arrival.history
  let supplied := resumed.facts.any fun fact =>
    match fact.source, fact.stated with
    | .call, .rel (.cmp .eq (.name x) (.lit 64 false 2)) =>
      fact.plain && fact.id.endsWith "postcondition 0" && contentIndex memo x == some 2 &&
        decideStated σ.toRelSetting values fact.stated &&
        resumed.nodes.any fun node => match node.kind with
          | .val (.extent arg) =>
            node.name == x && sameHeld (contentIn memo arg) (passed.lookup "r")
          | _ => false
    | _, _ => false
  unless supplied do throw "the caller lacks the instantiated count of the passed range"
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
  unless σ.refValid entered root do throw "expected a valid range at the call"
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
  let evalCount := fun (g : RelFrame σ.toRelSetting) (t : Term) =>
    evalInt σ.toRelSetting g (t.norm.withCounts (contractCount σ c g))
  unless evalCount frame (.entry len) == some 2 &&
      (evalCount frame firstOfR).isNone && (evalCount keyed len).isNone &&
      (evalInt σ.toRelSetting frame len).isNone do
    throw "only contract counts can outlive the selection"
  -- The new array has a slot at offset two. The stale range cannot
  -- be indexed even at the in-bounds offset (count - 1).
  let lastOfR := Term.index (.deref (.name "r")) (.sub len (.lit 64 false 1))
  unless evalCount frame (indexedByCount "v") == some 9 &&
      (evalCount lost (indexedByCount "v")).isNone &&
      evalCount frame (.sub len (.lit 64 false 1)) == some 1 && (evalCount frame lastOfR).isNone do
    throw "a count supplies an index but cannot restore the target"
  return {
    count := evalCount frame len
    emptyStore := evalCount { frame with entry := empty, now := empty } len
    missing := evalCount lost len
    reads := (ExitOccurrence.ofList owed).map (ExitOccurrence.readsHeld σ c frame)
    -- Each obligation in the frame its derivation is read in, where the count's
    -- argument is valid. It was at the call, so the call's history has it so.
    holds := owed.map fun o => o.decideIn σ.toRelSetting { frame with history := entered } }

#eval expectRun "captured count after whole replacement" (fun (s : Seen) =>
  s.count == some 2 && s.emptyStore == some 2 && s.missing.isNone &&
  s.reads == [true, true, true] && s.holds == [true, true, true]) observe

end CapturedReturn
