import Fixtures.ViewsAgree

/-!
# What forming a reference to a ring's element reads

The slot `r^[i]` names depends on the ring's stored `head`, so forming
`&r^[i]` reads `r[i]` [REF-1]: chapter 9's view of the node contributes that
read (`Ev.formationReads`), and the function's row declares it [EFF-2].
-/

namespace FormedElements

open Kernel OwnFixture ViewsFixture Probe.Calls

/-- `main`, which passes a ring of `3`, `4` and `5` in slots 1 to 3 of 4 and `0`
to `f1`. -/
def ringCaller : Body T where
  locals := [("w", "Ring<u64>", .own)]
  nodes := [
    nd [.init "w" (.leaf (lit (storage 3 4 1 [none, some (u 3), some (u 4), some (u 5)])))] [1],
    nd [.call 1 [.ref (B "w"), .own (lit (u 0))] [] [] false] [2],
    nd [.scopeExit [["w"]]] [3],
    nd [retStatus 0] []]

/-- `f1(r: &Ring<u64>, i: u64)`, whose first node is `first` and contributes
`formed`, and whose others are `rest`; and further functions `more`. -/
def ringFn (row : List RowEntry) (row9 : EffRow) (first : Ev T) (first9 : NodeView T) (formed : List PathAccess)
    (rest : List (Node T)) (rest9 : List ViewsFixture.View) (more : List (Body T × Fn T Clause) := []) : Both where
  low := { prog := [ringCaller,
      { params := [("r", "Ring<u64>", .ref), ("i", "u64", .own)],
        locals := [("e", "u64", .ref), ("g", "u64", .ref)],
        row, syms := [(.at 100, "i")], offsetPlaces := [(.at 100, some (B "i"))], nodes := nd [first] [1] :: rest }] ++ more.map (·.1),
           facts := [(1, .ltLen (.at 100) (via "r"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Ring<u64>", valP "i" "u64"] row9) ((first9, [1], formed) :: rest9)] ++ more.map (·.2)
  nodes := [[0, 1, 2, 3], List.range (rest.length + 1)] ++ more.map fun f => List.range f.1.nodes.length

/-- `r^[i]`, and the read of `r[i]`. -/
def element : RPlace T := via "r" [.index "Ring<u64>" (.at 100)]
def elementRead : List PathAccess := [rd (par "r" [.index "i"])]
def readsElement : EffRow := [ent .reads "r" [.index "i"]]

/-- `let e = &r^[i];` and nothing that uses `e`. -/
def formed (row : List RowEntry) (row9 : EffRow) (contributes : List PathAccess) : Both :=
  ringFn row row9 (.formRef "e" element) .other contributes
    [nd [.scopeExit [["e", "i"]]] [2], nd [retUnit] []] [step 2, done]

/-- `let e = &r^[i]; let g = e;`, whose second statement contributes nothing. -/
def renamed : Both :=
  ringFn [rowReads "r"] readsElement (.formRef "e" element) .other elementRead
    [nd [.formRef "g" (via "e")] [2], nd [.scopeExit [["e", "g", "i"]]] [3], nd [retUnit] []]
    [step 2, step 3, done]

/-- `f2(&r^[i])`, where `f2` has an empty row, and `offsets` the reads the call lists for `i`. -/
def passed (contributes : List PathAccess) (offsets : List (Nat × CodePath) := [(0, own "i")]) : Both :=
  ringFn [rowReads "r"] readsElement (.call 2 [.ref element] [] [] false)
    (.call { callee := fnName 2, args := [.ref [par "r" [.index "i"]]], borrowOffsets := offsets } 0) contributes
    [nd [.scopeExit [["i"]]] [2], nd [retUnit] []] [step 2, done]
    [({ params := [("x", "u64", .ref)], nodes := [nd [retUnit] []] }, fn 2 (bnd [refP "x" "u64"] []) [done])]

#eval expectNone "a reference to a ring's element, formed under a row that names the element"
  (formed [rowReads "r"] readsElement elementRead).failures
#eval expectNone "a reference formed earlier, renamed without a further read" renamed.failures
#eval expectNone "a reference to a ring's element formed as an argument" (passed elementRead).failures

/- A call that lists no read of the offset, another place's, or one of an argument it has not. -/
#eval expectEq "a call whose offset's read is left out or misattributed"
  ([[], [(0, own "g")], [(1, own "i")], [(0, own "i"), (0, own "g")]].map fun reads => (passed elementRead reads).refusedBy)
  [["arguments"], ["arguments"], ["arguments"], ["arguments"]]

/- A view that gives another element's read, or none, is not one of the program. -/
#eval expectEq "a formation whose node contributes a read of another element"
  (formed [rowReads "r"] readsElement [rd (par "r" [.index "zero"])]).refusedBy ["formations"]
#eval expectEq "a formation whose node contributes no read"
  ([formed [rowReads "r"] readsElement [], passed []].map (·.refusedBy))
  [["accesses", "formations"], ["accesses", "formations"]]

/- Under an empty row, chapter 9 refuses the function for its undeclared read. -/
#guard match (formed [] [] elementRead).prog[1]? with
  | some f =>
    match fnCheck (formed [] [] elementRead).prog ((formed [] [] elementRead).states f.name) f with
    | some (.eff2 (.undeclared _)) => true
    | _ => false
  | none => false

end FormedElements
