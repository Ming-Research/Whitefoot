import Fixtures.SelectedReferences

/-!
# Runs of elements, parts and exchanges, along real runs

Programs whose references are to a run of an array's elements (`v[lo..hi]`), to a
part a reference reaches, or to a run no variable holds, taken act by act as in
`SelectedReferences.lean`. At each arrival on each edge two statements are decided:
each live reference selects one target, the place it holds (`ReferencesSelect`),
and the store has values of the referent's type where a root's valid reference
refers to (`ReferentsTyped`).

The controls judge each program again with what is there put wrong: a reference
to another place than the one held, a run of another place than the array it is of, and a
store with no value of the type at the places referred to. Each has to fail.
-/

namespace SelectedRuns

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-! ## What a valid reference refers to -/

/-- `ReferentThere`, decided. -/
def referentThereB (σ : StateSetting) (s : Store) (ty : σ.Ty) (h : Held) : Bool :=
  match h with
  | .ref p _ => (ownedAt s p).any fun w => typedHeld σ (.owned w) ty
  | .range b es _ => decide es.Nodup && es.all (b.covers ·) &&
      (σ.element ty).any fun el => es.all fun p => (ownedAt s p).any fun w => typedHeld σ (.owned w) el
  | .owned _ => false

theorem referentThereB_sound {σ : StateSetting} {s : Store} {ty : σ.Ty} {h : Held}
    (there : referentThereB σ s ty h = true) : ReferentThere σ s ty h := by
  cases h with
  | owned _ => cases there
  | ref p _ =>
    have one : ((ownedAt s p).any fun w => typedHeld σ (.owned w) ty) = true := there
    obtain ⟨w, held, one⟩ := any_some one
    exact ⟨w, held, one⟩
  | range b es _ =>
    simp only [referentThereB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at there
    obtain ⟨⟨apart, inside⟩, typed⟩ := there
    refine ⟨_, rfl, apart, inside, ?_⟩
    cases elem : σ.element ty with
    | none => rw [elem] at typed; cases typed
    | some el =>
      rw [elem] at typed
      refine ⟨el, elem, fun p at_ => ?_⟩
      have one : ((ownedAt s p).any fun w => typedHeld σ (.owned w) el) = true := List.all_eq_true.1 typed p at_
      obtain ⟨w, held, one⟩ := any_some one
      exact ⟨w, held, one⟩

/-- Where a root's valid reference refers to no value of its type, after some acts
of an edge, and how many references were judged. A control has `spoil` change the
store at the places a reference selects. -/
def untyped (prm : RowParams) (text : String) (spoil : Bool := false) : Except String (Nat × List String) := do
  let r ← followRun prm text
  let edges ← r.edges
  for e in edges do
    for ((n, now, _, _), act) in e.passed.zip e.acts do
      match act with
      | .formRange _ _ _ _ _ (.interval _ _ _ (some _)) _ | .slice .. =>
        unless act.formedIn now do throw s!"{e.edge}, after {n}: unformed slice"
      | _ => pure ()
  let judged := edges.flatMap fun e => e.passed.flatMap fun (n, now, b, w) =>
    let memo := evalAll _ w now
    now.roots.filterMap fun (root, ver) => do
      let ty ← (now.tyOf ver).bind (tracedOf r.d).referent
      guard (now.placesKnown ver)
      let p ← b.place root
      guard ((tracedOf r.d).refValid b.history p.root)
      let h ← contentIn memo ver
      let store := if spoil then ((h.targets.getD []).foldl (fun s q => (s.put q (some (.owned .unit))).getD s) b.store)
        else b.store
      return (referentThereB (tracedOf r.d) store ty h, s!"{e.edge}, after {n}: {root}")
  return (judged.length, (judged.filter (!·.1)).map (·.2))

/-- Another reference than the one held: to a place below it, or a run taken of a
place below the array. `targetAt` compares the elements of a run as places of the
array and not their order, which `sliceAt` and `rangeAt` fix as the run is formed. -/
def elsewhere : Held → Held
  | .ref p ks => .ref (p.below [0]) ks
  | .range b es ks => .range { b with path := b.path ++ [0] } es ks
  | h => h

/-- The runs whose selected target has a path, after some acts of an edge: how many
there are, and those the target still leads to once the array's place holds no value. A
value has to be there for its slots to be the run's elements (`targetAt`). -/
def emptied (prm : RowParams) (text : String) : Except String (Nat × List String) := do
  let r ← followRun prm text
  let edges ← r.edges
  let judged := edges.flatMap fun e => e.passed.flatMap fun (n, now, b, w) =>
    let memo := evalAll _ w now
    now.roots.flatMap fun (root, ver) =>
      match (now.tyOf ver).bind (tracedOf r.d).referent, contentIn memo ver with
      | some ty, some (.range base es ks) =>
        ((now.targetsOf now.nodes.length ver).filter fun t => t.selected w memo && !t.path.isEmpty &&
          targetAt (tracedOf r.d) now w b.store t (.range base es ks) ty).map fun t =>
            ((b.store.put base.toPlace none).any fun s =>
              !targetAt (tracedOf r.d) now w s t (.range base es ks) ty, s!"{e.edge}, after {n}: {root}")
      | _, _ => []
  return (judged.length, (judged.filter (!·.1)).map (·.2))

/-- Whether the code of a program refers to no length of selected entries, as the proof of
the two statements asks (`Reader.NoLengthReferences`). -/
def withoutLengths (prm : RowParams) (text : String) : Except String Bool := do
  let r ← followRun prm text
  return (r.sym.transfers ObligationProblem.derives).all fun (_, st, acts) => st.all (·.formsNoLength acts)

/-- What is wrong with a program: an act not taken, a live reference that does
not select its target or refers to no value of its type, and a control that does
not fail. -/
def wrong (text : String) (prm : RowParams := DeclaredPlaces.params) : List String :=
  let live := fun (fs : List SelectedReferences.Failure) => (fs.filter fun f => f.live && f.known).map SelectedReferences.Failure.text
  (match failures prm text with
    | .error e => [e]
    | .ok fs => live fs) ++
  (match untyped prm text with
    | .error e => [e]
    | .ok (n, bad) => (if n == 0 then ["no reference is judged"] else []) ++ bad.map fun x => s!"{x}: no value of the type") ++
  (match failures prm text elsewhere with
    | .error e => [e]
    | .ok fs => if (live fs).isEmpty then ["another place is taken for the one held"] else []) ++
  (match withoutLengths prm text with
    | .error e => [e]
    | .ok plain => if plain then [] else ["a length of selected entries is referred to"]) ++
  match untyped prm text true with
    | .error e => [e]
    | .ok (_, bad) => if bad.isEmpty then ["a value of another type is taken for one of the referent's"] else []

/-! ## The programs -/

private def threes := "  let v = array_filled::<u64, 3>(value: 1_u64);"

private def rowDecl := "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n" ++
  "fn make_row(first: u64) -> made: Row pure {\n  let zeros = array_filled::<u64, 3>(value: first);\n" ++
  "  return Row(used: 2_u64, cells: zeros);\n}\n\n"

private def markDecl := "fn mark(part: &[u64]) -> made: u64 writes(part) {\n  set part^[0_u64] = 9_u64;\n  return 3_u64;\n}\n\n"

private def bumpedDecl := "fn bumped(current: u64) -> result: u64 pure {\n  return current +wrap 1_u64;\n}\n\n"

/-- A callee with its own reference to a parameter's referent and to a part of it. -/
private def nineDecl := "fn nine(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 4_u64;\n}\n\n"

/-- An array of arrays, and a callee with a run of its elements. -/
private def grid := [threes, "  let grid = array_filled::<Array<u64, 3>, 2>(value: v);"]
private def editDecl (body : List String) := "fn edit(part: &[Array<u64, 3>], i: u64) -> made: u64 writes(part)" ++
  " contract {\n  requires i < part^.len;\n} {\n" ++ "".intercalate (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

/-! ## The slots a run argument brings to the callee -/

private def argument (body : List String) (arg : String) := program
  "fn count(part: &[u64]) -> made: u64 reads(part) {\n  let n = part^.len;\n  return n;\n}\n\n"
  (body ++ [s!"  let n = count(part: {arg});", "  let g = n;"])

/-- Read the actual parameter at the first point of the callee. Compare the
captured places with the caller's array offsets as well as checking the slot
condition of `ArgumentsLed`. Even for an empty run, try its base as an element. -/
private def entrySlots (text : String) (path offsets : Path) : Except String (Bool × Bool × Bool) := do
  let r ← followRun DeclaredPlaces.params text
  let some (k, f) := r.carries.findSome? (fun k =>
    (atPoint k.prev).bind fun f => if f.point.fn == "count" then some (k, f) else none)
    | .error "no entry to count"
  let some fn := r.src.fn? f.point.fn | .error "no function count"
  let some sig := r.params.entry fn | .error "no signature for count"
  let [(x, tx, true)] := sig.params | .error "expected one reference parameter"
  let some ty := (tracedOf r.d).referent tx | .error "no referent type"
  let a := r.read k f
  let some p := a.place x | .error "no binding for part"
  let some (.range b es _) := a.store.get? p | .error "no run in part"
  let slot := fun (e : Place) => b.covers e && (slotUnder (tracedOf r.d) ty (e.path.drop b.path.length)).isSome
  let expected := offsets.map fun i => b.toPlace.below [Layout.slots, i]
  return (b.path == path && es == expected, es.all slot, slot b.toPlace)

#eval expectRun "passing a slice of a run" (· == (true, true, false))
  (entrySlots (argument [threes, "  let s = &v[0_u64..3_u64];"] "&s^[1_u64..3_u64]") [] [1, 2])
#eval expectRun "passing a run of the second row" (· == (true, true, false))
  (entrySlots (argument (grid ++ ["  let rows = &grid[0_u64..2_u64];"]) "&rows^[1_u64][0_u64..1_u64]")
    [Layout.slots, 1] [0])
#eval expectRun "passing an empty run" (· == (true, true, false))
  (entrySlots (argument [threes] "&v[1_u64..1_u64]") [] [])

/-! ## A bound without a contract read of the element -/

private def boundOnly := program
  ("fn pick(xs: &Array<u64, 3>, i: u64) -> made: u64 pure contract {\n" ++
   "  requires i < 3_u64;\n} {\n  let slot = &xs^[i];\n  return i;\n}\n\n")
  [threes, "  let n = pick(xs: &v, i: 1_u64);", "  let g = n;"]

/-- At the formation itself the version and the store must both lead
to the selected slot. A further field of the integer makes both walks
fail, which still satisfies `leadsAlike` alone. -/
private def formations (text : String) : Except String (List (Bool × Bool × Bool)) := do
  let r ← followRun DeclaredPlaces.params text
  let some sig := (r.src.fn? "pick").bind r.params.entry | .error "missing signature"
  unless sig.contract.requires.length == 1 do throw "missing requirement"
  let edges ← r.edges
  return edges.flatMap fun e => (e.passed.zip e.acts).filterMap fun ((_, now, a, v), act) => do
    let .form _ root [.index i] ty none := act | none
    guard (now.formal? root).isSome
    let path := [SStep.index i]
    let bad := path ++ [.field "missing"]
    let σ := tracedOf r.d
    return (extentAt σ now v a root path ty none,
      leadsAlike σ now v a root bad, extentAt σ now v a root bad ty none)

#eval expectRun "a requirement bounds the index without reading the slot"
  (· == [(true, true, false)]) (formations boundOnly)

/-! ## The parent of a slice -/

private def fromResult := program
  ("fn upper() -> made: u64 pure contract {\n  ensures made == 2_u64;\n} {\n  return 2_u64;\n}\n\n")
  [threes, "  let hi = upper();", "  let part = &v[0_u64..hi];", "  let tail = &part^[0_u64..1_u64];",
   "  let g = tail^.len;"]

/-- Keep the real formation and try it also with a parent read from a
join, whose target carries the join's condition. A run of such a parent is
taken through the parent's value (`.slice`) and not of its root. Both branches
have the right type. When one has no known place, the other still gives a target
matching the formation. -/
private def parentChecks : Except String (List (Bool × Bool × Bool × Bool × Bool)) := do
  let r ← followRun DeclaredPlaces.params fromResult
  let edges ← r.edges
  return edges.flatMap fun e => (e.passed.zip e.acts).filterMap fun ((_, now, _, _), act) => do
    let .formRange name len root path ty (.interval mode lo hi (some parent)) term := act | none
    let joined := fun (other : String) =>
      let base := now.addNode "unknown" (.ver .base) ty
      let both := base.addNode "joined" (.ver (.joined "fork" [parent, other])) ty
      both.addNode "copy" (.val (.read "joined" [])) ty
    let ofRoot := Act.formRange (σ := tracedOf r.d) name len root path ty (.interval mode lo hi (some "copy")) term
    let probe := Act.slice (σ := tracedOf r.d) name len "copy" mode lo hi ty term
    let missing := joined "unknown"
    return (act.formedIn now, probe.formedIn (joined parent), ofRoot.formedIn (joined parent),
      !(missing.targetsOf missing.nodes.length "copy").isEmpty && !missing.placesKnown "copy",
      probe.formedIn missing)

#eval expectRun "a parent with a target on only one arm"
  (· == [(true, true, false, true, false)]) parentChecks

private def temporaryExchange := program ""
    [threes, "  let a = 5_u64;", "  let p = &a;", "  swap(first: p, second: &v[1_u64..3_u64][1_u64]);", "  let e = p^;",
     "  let g = e;"]

-- Only the second write uses an unbound range. Keep p and all root
-- versions unchanged. A skipped comparison must fail this control.
#eval expect "wrong temporary range at the second swap write"
  (fun fs => (fs.filter fun f => f.live && f.known).length == 1)
  (failures DeclaredPlaces.params temporaryExchange (temporary := fun h =>
    match h with
    | .range .. => elsewhere h
    | _ => h))

private def nestedPart := "&grid[0_u64..2_u64][1_u64][1_u64..3_u64]"

private def nestedWrite := program markDecl
  (grid ++ ["  let x = mark(part: " ++ nestedPart ++ ");", "  let g = grid[1_u64][1_u64];"])

-- A completed machine run alone does not check formation at the continuation.
private def nestedFormation : Except String (List (Bool × Bool × Bool)) := do
  let r ← followRun DeclaredPlaces.params nestedWrite
  let states := Kernel.statesOf r.sym ObligationProblem.derives
  return r.sym.table.filterMap fun (pt, input) => do
    let .continuation p before info _ := input | none
    guard (info.callee == "mark")
    let st ← states.lookup p
    return (st.actsFormed before, info.argumentsFormed (st.applyAll before),
      SymCode.formedAt r.sym ObligationProblem.derives (fun q => states.lookup q) pt)

#eval expectRun "forming the writable slice of a selected row" (· == [(true, true, true)]) nestedFormation

private def boundedMark (elem : String) :=
  "fn mark(part: &[" ++ elem ++ "]) -> made: u64 writes(part) contract {\n" ++
  "  requires 0_u64 < part^.len;\n} {\n  set part^[0_u64] = 9_" ++ elem ++ ";\n  return 3_u64;\n}\n\n"

/-- Check the argument before entering the callee. A wrong formal can
fail before the comparison with the storage behind the slice. -/
private def nestedTypes (decl : String) : Except String (Bool × Bool × Bool) := do
  let some tree := treeOf (program decl (grid ++ ["  let x = mark(part: " ++ nestedPart ++ ");"]))
    | throw "no source tree"
  let code := symOf tree
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let [(point, before, info)] := code.table.filterMap (fun (_, input) => do
      let .continuation p acts call _ := input | none
      guard (call.callee == "mark")
      return (p, acts, call)) | throw "expected one mark call"
  let some start := stateAt code srcDerives point | throw "missing input"
  unless start.actsFormed before do throw "unformed argument acts"
  let st := start.applyAll before
  let [(x, ty)] := info.ctx.params | throw "expected one formal"
  let [write] := σ.rowWrites info.callee | throw "missing write"
  let some (ref, row) := info.actualWrite st.canon write | throw "missing actual"
  let [target] := st.targetsOf st.nodes.length ref | throw "expected one target"
  let .interval .contiguous _ _ (some parent) := target.capture | throw "missing parent"
  let some wrong := refTy (.array .u8 3) | throw "missing byte array reference type"
  let changed := { st with nodes := st.nodes.map fun node =>
    if node.name == parent then { node with ty := wrong } else node }
  let some actual := st.tyOf ref | throw "missing actual type"
  let some run := σ.referent actual | throw "missing run type"
  let some backing := st.versionType target.root target.path | throw "missing backing storage"
  let some base := (st.tyOf parent).bind σ.referent | throw "missing parent storage"
  let some el := σ.element run | throw "missing actual element type"
  unless write.1 == x && target.writable && row.typedAt σ run &&
      st.tyOf parent == refTy (.array .u64 3) && changed.tyOf parent == some wrong &&
      changed.tyOf ref == some actual && changed.placesKnown ref &&
      changed.versionType target.root target.path == some backing &&
      !(st.targetsOf st.nodes.length parent).isEmpty &&
      !(changed.targetsOf changed.nodes.length parent).isEmpty &&
      st.runBackingElement target backing == some el &&
      changed.runBackingElement target backing == some (.int .u8) &&
      !σ.sameTy el (.int .u8) do throw "invalid type control"
  if σ.sameTy ty actual && !info.argumentsFormed st then
    let names := fun t => (typeNames t).getD []
    let elem := fun t => ((σ.element t).bind typeNames).getD []
    throw (s!"mark writes {write.1} via {ref}, parent {parent}, root {target.root} " ++
      s!"version {(st.rootVer target.root).getD "missing"}, path {pathText target.path}, " ++
      s!"root path type {names backing} with element {elem backing}, " ++
      s!"parent type {names base} with element {elem base}, argument element {names el}")
  return (σ.sameTy ty actual, info.argumentsFormed st, info.argumentsFormed changed)

#eval expectRun "only the parent has the wrong element type"
  (· == (true, true, false)) (nestedTypes markDecl)
#eval expectRun "a u64 slice passed to a bounded u64 slice parameter"
  (· == (true, true, false)) (nestedTypes (boundedMark "u64"))
#eval expectRun "a u64 slice passed to a bounded byte slice parameter"
  (· == (false, false, false)) (nestedTypes (boundedMark "u8"))

-- Keep the binding in both programs so only the actual argument changes.
#eval show IO Unit from do
  let decl := "fn mark(part: &[u64]) -> made: unit writes(part) {\n  set part^[0_u64] = 9_u64;\n  return unit;\n}\n\n"
  let bad := [nestedPart, "tail"].flatMap fun arg =>
    let text := program decl (grid ++ ["  let tail = " ++ nestedPart ++ ";",
      "  mark(part: " ++ arg ++ ");", "  let e = 1_u64;"])
    if (treeOf text).isSome then unfinished arg text else [arg ++ ": no source tree"]
  unless bad.isEmpty do throw (IO.userError (" | ".intercalate bad))

/-- Both actuals select row 1 at offset 0 of the outer interval. Compare
the caller's capture and the callee's binding with the caller's grid. -/
private def shiftedWrite (bound : Bool) : Except String Unit := do
  let part := "&grid[1_u64..2_u64][0_u64][1_u64..3_u64]"
  let arg := if bound then "tail" else part
  let text := program (boundedMark "u64") (grid ++ ["  set grid[1_u64][2_u64] = 7_u64;",
    "  let tail = " ++ part ++ ";", "  let x = mark(part: " ++ arg ++ ");",
    "  let g = grid[1_u64][1_u64];"])
  let r ← followRun DeclaredPlaces.params text
  let σ := tracedOf r.d
  let [(point, before, info)] := r.sym.table.filterMap (fun (_, input) => do
      let .continuation p acts call _ := input | none
      guard (call.callee == "mark")
      return (p, acts, call)) | throw "expected one mark continuation"
  let some (i, k, f) := r.carries.zipIdx.findSome? (fun (k, i) => do
      let f ← atPoint k.prev
      guard (SPt.of f.point == point)
      return (i, k, f)) | throw "missing caller"
  let later := r.carries.drop (i + 1)
  let some (entry, g) := later.findSome? (fun k => do
      let g ← atPoint k.prev
      guard (g.point.fn == "mark")
      return (k, g)) | throw "missing mark entry"
  let some (next, h) := later.findSome? (fun k => do
      let h ← atPoint k.prev
      guard (h.act == f.act)
      return (k, h)) | throw "missing caller after mark"
  let st ← r.stateOf f
  let some (a, v) := takeActsWith recorded (r.value next h) st before (r.read k f) (r.value k f)
    | throw "argument acts not taken"
  let now := st.applyAll before
  let [(param, actual)] := info.refs | throw "expected one reference argument"
  let ref := now.canon actual
  let memo := evalAll σ v now
  let [t] := (now.targetsOf now.nodes.length ref).filter (RefTarget.selected v memo)
    | throw "expected one selected target"
  let some ty := (now.tyOf ref).bind σ.referent | throw "missing referent type"
  let base := Place.binding f.act (binderName "grid" [1])
  let row := fun i => base.below [Layout.slots, i]
  let cells := fun i => [1, 2].map fun j => (row i).below [Layout.slots, j]
  let expected := Held.range ((row 1).run.advance 1) (cells 1)
  let fits := fun held => t.fits σ v memo now.tyOf held
  unless fits expected && targetAt σ now v a.store t expected ty &&
      contentIn memo ref == some expected do throw "wrong caller selection"
  if fits (.range ((row 0).run.advance 1) (cells 0)) || fits (.range (row 1).run (cells 1)) ||
      fits (.range ((row 1).run.advance 1) (cells 1).reverse) then
    throw "selection accepted another row, start or order"
  let incoming := r.read entry g
  let some p := incoming.place param | throw "missing part binding"
  unless incoming.store.get? p == some expected do throw "wrong mark argument"
  for i in [0, 1] do
    for j in [0, 1, 2] do
      let q := (row i).below [Layout.slots, j]
      let old : Int := if i == 1 && j == 2 then 7 else 1
      let new := if i == 1 && j == 1 then 9 else old
      unless a.store.get? q == some (.owned (.int 64 false old)) &&
          next.prev.store.get? q == some (.owned (.int 64 false new)) do
        throw s!"unexpected write at grid[{i}][{j}]"

#eval show IO Unit from do
  for bound in [false, true] do
    match shiftedWrite bound with
    | .ok _ => pure ()
    | .error why => throw (IO.userError s!"shifted slice, bound={bound}: {why}")

private def programs : List (String × String) := [
  ("writing a slice of a row selected inside a slice", nestedWrite),
  ("a slot outside the contract reads", boundOnly),
  ("a parent whose endpoint is a call result", fromResult),
  ("a parent rebound in a loop", program ""
    [threes, "  let part = &v[0_u64..2_u64];", "  for (i in 0_u64..2_u64) {",
     "    let tail = &part^[0_u64..1_u64];", "    let n = tail^.len;", "    set part = &v[1_u64..3_u64];",
     "  }", "  let g = part^.len;"]),
  ("a field, an element and a part of a reference", program rowDecl
    ["  let s = make_row(first: 1_u64);", "  let r = &s;", "  let c = &r^.cells;", "  let i = 2_u64;", "  let e = &c^[i];",
     "  set e^ = 5_u64;", "  set r^.used = 7_u64;", "  let u = &r^.used;", "  let a = u^;", "  let b = e^;", "  let g = b;"]),
  ("a payload", program choiceDecl
    ["  let m = Taken(amount: 1_u64, spare: 2_u64);", "  let r = &m;", "  match r^ {", "    Missing() => {", "    }",
     "    Taken(amount: x, spare: y) => {", "      set x^ = y^;", "    }", "  }", "  let e = m.Taken.amount;", "  let g = e;"]),
  ("a run read and written", program ""
    [threes, "  let part = &v[1_u64..3_u64];", "  let a = part^[0_u64];", "  set part^[0_u64] = 9_u64;",
     "  let b = part^[1_u64];", "  let n = part^.len;", "  let g = n;"]),
  ("a run between endpoints that change", program ""
    [threes, "  let i = 1_u64;", "  let j = 3_u64;", "  let part = &v[i..j];", "  set i = 0_u64;", "  set j = 0_u64;",
     "  set part^[0_u64] = 9_u64;", "  let g = i;"]),
  ("a run with no element", program ""
    [threes, "  let k = 1_u64;", "  let r = &k;", "  let part = &v[1_u64..1_u64];", "  let q = part;", "  let n = q^.len;",
     "  let e = r^;", "  let g = n;"]),
  ("a run taken of a run and a copy of one", program ""
    [threes, "  let part = &v[0_u64..3_u64];", "  let rest = &part^[1_u64..3_u64];", "  let q = rest;", "  set q^[0_u64] = 9_u64;",
     "  let a = part^[1_u64];", "  let one = &rest^[1_u64..2_u64];", "  set one^[0_u64] = 4_u64;", "  let g = a;"]),
  ("a run taken of a field of a reference", program rowDecl
    ["  let s = make_row(first: 1_u64);", "  let r = &s;", "  let part = &r^.cells[1_u64..3_u64];", "  set part^[1_u64] = 5_u64;",
     "  let e = r^.used;", "  let g = e;"]),
  ("a run a call writes and one a loop forms", program markDecl
    [threes, "  let part = &v[1_u64..3_u64];", "  let x = mark(part: part);", "  for (i in 0_u64..2_u64) {",
     "    let y = mark(part: &v[0_u64..2_u64]);", "    set part = &v[0_u64..2_u64];", "  }", "  let a = v[1_u64];", "  let g = a;"]),
  ("a run two arms deliver", program ""
    [threes, "  let k = 3_u64;", "  let part = if k == 3_u64 {", "    give &v[1_u64..3_u64];", "  } else {",
     "    give &v[0_u64..2_u64];", "  }", "  set part^[0_u64] = 9_u64;", "  let rest = &part^[0_u64..1_u64];", "  let a = rest^[0_u64];",
     "  let g = a;"]),
  ("an exchange through a run no variable holds", temporaryExchange),
  ("an exchange of an element of a part with one of a run", program rowDecl
    ["  let s = make_row(first: 1_u64);", "  let r = &s.cells;", threes, "  let i = 1_u64;",
     "  swap(first: &r^[i], second: &v[1_u64..3_u64][0_u64]);", "  let e = r^[1_u64];", "  let g = e;"]),
  ("an exchange with a field of a reference a loop binds again", program pairDecl
    ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let t = Pair(left: 3_u64, right: 4_u64);", "  let k = 5_u64;",
     "  let p = &k;", "  let r = &s;", "  for (i in 0_u64..2_u64) {", "    swap(first: p, second: &r^.right);", "    set r = &t;",
     "  }", "  let e = r^.right;", "  let g = e;"]),
  ("an element of a run of a reference a loop binds again updated in place", program bumpedDecl
    [threes, "  let w = array_filled::<u64, 3>(value: 2_u64);", "  let r = &v;", "  for (i in 0_u64..2_u64) {",
     "    set r^[1_u64..3_u64][0_u64] = bumped(current: r^[1_u64..3_u64][0_u64]);", "    set r = &w;", "  }",
     "  let e = r^[1_u64];", "  let g = e;"]),
  ("an element of a run updated in place", program bumpedDecl
    [threes, "  let p = &v[1_u64];", "  set v[1_u64..3_u64][0_u64] = bumped(current: v[1_u64..3_u64][0_u64]);", "  let e = p^;",
     "  let g = e;"]),
  ("an element of a parameter's run updated in place", program (bumpedDecl ++
      "fn step(part: &[u64]) -> made: u64 writes(part) {\n  let one = &part^[0_u64];\n" ++
      "  set part^[0_u64..2_u64][1_u64] = bumped(current: part^[0_u64..2_u64][1_u64]);\n  let e = one^;\n  return e;\n}\n\n")
    [threes, "  let x = step(part: &v[1_u64..3_u64]);", "  let a = v[2_u64];", "  let g = a;"]),
  ("a run of the array an element of a parameter's run is", program (editDecl
      ["let tail = &part^[i][1_u64..3_u64];", "set tail^[0_u64] = 9_u64;", "let one = &tail^[1_u64];", "return one^;"])
    (grid ++ ["  let x = edit(part: &grid[0_u64..2_u64], i: 1_u64);", "  let a = grid[1_u64][1_u64];", "  let g = a;"])),
  ("a run of the array a reference into a parameter's run refers to", program (editDecl
      ["let slot = &part^[i];", "let tail = &slot^[1_u64..3_u64];", "set tail^[0_u64] = 9_u64;", "let one = &tail^[1_u64];",
       "return one^;"])
    (grid ++ ["  let x = edit(part: &grid[0_u64..2_u64], i: 1_u64);", "  let a = grid[1_u64][1_u64];", "  let g = a;"])),
  ("a run of a run of the array an element of a parameter's run is", program (editDecl
      ["let run = &part^[i][0_u64..3_u64];", "let tail = &run^[1_u64..2_u64];", "set tail^[0_u64] = 9_u64;", "return run^[2_u64];"])
    (grid ++ ["  let x = edit(part: &grid[0_u64..2_u64], i: 1_u64);", "  let a = grid[1_u64][1_u64];", "  let g = a;"])),
  ("a run of the array an element of a run is", program ""
    (grid ++ ["  let part = &grid[0_u64..2_u64];", "  let tail = &part^[1_u64][1_u64..3_u64];", "  set tail^[0_u64] = 9_u64;",
     "  let a = grid[1_u64][1_u64];", "  let g = a;"])),
  ("a value updated in place while a reference is to it and to a part", program (pairDecl ++
      "fn turned(old: Pair) -> made: Pair pure {\n  return Pair(left: old.right, right: old.left);\n}\n\n")
    ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let r = &s;", "  set s = turned(old: s);", "  let e = r^.left;",
     "  let g = e;"]),
  ("a reference and a part of it in one call", program (pairDecl ++
      "fn beside(slot: &u64, whole: &Pair) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 4_u64;\n}\n\n")
    ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let r = &s;", "  let x = beside(slot: &s.left, whole: r);", "  let e = r^.left;",
     "  let g = e;"]),
  ("a parameter bound again and its part", program (pairDecl ++ nineDecl ++
      "fn on(whole: &Pair) -> made: u64 writes(whole) {\n  let l = &whole^.left;\n  let x = nine(slot: l);\n" ++
      "  let k = Pair(left: 3_u64, right: 4_u64);\n  set whole = &k;\n  let y = whole^.left;\n  set l^ = y;\n  return x;\n}\n\n")
    ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let x = on(whole: &s);", "  let e = s.left;", "  let g = e;"])]

#eval show IO Unit from do
  let bad := programs.flatMap fun (what, text) => (wrong text).map fun x => s!"{what}: {x}"
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

-- A run's array has a value at its place.
#eval show IO Unit from do
  let text := program (editDecl
      ["let tail = &part^[i][1_u64..3_u64];", "set tail^[0_u64] = 9_u64;", "let one = &tail^[1_u64];", "return one^;"])
    (grid ++ ["  let x = edit(part: &grid[0_u64..2_u64], i: 1_u64);", "  let a = grid[1_u64][1_u64];", "  let g = a;"])
  match emptied DeclaredPlaces.params text with
  | .error e => throw (IO.userError e)
  | .ok (n, bad) =>
    if n == 0 then throw (IO.userError "no run is judged")
    unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end SelectedRuns
