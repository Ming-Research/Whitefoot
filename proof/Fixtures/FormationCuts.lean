import Fixtures.ReferenceKeys
import Fixtures.RootKeys
import Fixtures.InPlaceEnds
import Fixtures.CountedSubscripts
import Whitefoot.DescribeProof.Expressions.Formation

/-!
# What a row and its acts form a reference of (#2226)

`ReferencesForm` compares the place and the key sets of a reference the row forms with
those of the act that gives the state its reference. Here whole programs run, and at the
act that forms the reference a statement binds, the act's place and key sets are compared
with what the binding holds in the store the row left. `failing` decides the clauses of
`FormationFacts` at the same cut. The function's references are entered under a key set
(`RootKeys.entering`), so that the key sets compared are not all empty.

The controls at the end change one thing each and fail the clause it belongs to.
-/

namespace FormationCuts

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences DescribeProof

/-- The clauses of `FormationFacts` that fail, from the cut before the place is found to
the one where the reference is formed to `q` under `keys`. -/
def failing {σ : StateSetting} (start : State σ) (b : ArrivalAt σ) (st : State σ) (a : ArrivalAt σ)
    (v : SValuation) (q : PlaceAt) (keys : List Place) : List String :=
  let memo := evalAll σ v st
  let whole := fun (path : SPath) (r : String) => path.isEmpty && (st.projectionOf r).isNone
  let content := fun (r : String) => ((st.rootVer r).bind (contentValue memo)).isSome
  let keysOf := fun (x : String) => ((contentIn memo x).map Held.selectors).getD []
  let say := fun (ok : Bool) (what : String) => if ok then [] else [what]
  say (countedB st v q.path) "subscripts" ++ match q.root, q.through with
  | some r, _ =>
    say (formalValid start b r && formalValid st a r) "validity" ++ say (leadsAlike σ st v a r q.path) "path" ++
      say (!whole q.path r || content r) "content" ++
      say ((st.projectionOf r).all fun ref => keysOf ref == rootKeys st a r) "keys" ++
      say (tagsAlike σ st v a r ((placeUnder σ st v r q.path).map (.ref · []))) "tags"
  | none, some ref =>
    let chosen := (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v memo)
    let own : Held := .ref (Place.binding ([], 0) ref) keys
    chosen.flatMap fun t =>
      say (t.capture.isRun || t.capture.isSaved || t.projection == st.projectionOf t.root) "projection" ++
        say (!whole (t.path ++ q.path) t.root || content t.root) "content" ++
        say (FormsProof.partKeys st memo (st.canon ref) (some own) t == keys) "keys" ++
        say ((throughPlace σ st v a.store ref t q.path).all fun p => tagsAlike σ st v a t.root (some (.ref p []))) "tags"
  | none, none => ["no place"]

/-! ## Along runs -/

/-- A reference a statement binds. -/
structure Formed where
  fn : String
  binding : String
  /-- Whether the act forms it through another reference, whose root the source does not know. -/
  through : Bool
  /-- The root and the path of the place. -/
  root : String
  path : Path
  /-- Whether it is under a key set. -/
  keyed : Bool
  /-- What differs: the row's reference from the act's, or a clause that fails. -/
  wrong : List String := []
  deriving BEq, Repr

def rootText : Root → String
  | .binding _ x => RootKeys.bare x
  | .state _ => "state"
  | .constant x => x
  | .frozen _ => "frozen"
  | .word _ => "word"

/-- The place an act forms a reference to, the name it gives, the place as the walk finds
it and the key sets the act gives. -/
def formedTo {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) :
    Act σ → Option (String × PlaceAt × Place × List Place)
  | .form name r path _ _ => (placeUnder σ st v r path).map fun p =>
      (name, { root := some r, path }, p, rootKeys st a r)
  | .refPart name ref path _ =>
    let memo := evalAll σ v st
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v memo) with
    | [t] => (throughPlace σ st v a.store ref t path).map fun p =>
        let keys := FormsProof.partKeys st memo (st.canon ref) (contentIn memo (st.canon ref)) t
        (name, { root := none, path, through := some ref }, p, keys)
    | _ => none
  | _ => none

/-- The binding later acts put the value named `x` in. -/
def boundTo {σ : StateSetting} (x : String) (later : List (Act σ)) : Option String :=
  later.findSome? fun
    | .declare _ root y _ => if y == x then some root else none
    | .write root [] (.value y) _ => if y == x then some root else none
    | _ => none

/-- Each reference a statement binds along the run of a program, its functions `fns`
entered under a key set. `alter` changes what the binding holds in the row's store. -/
def along (fns : List String) (text : String) (prm : RowParams := DeclaredPlaces.params)
    (alter : String → Held → Held := fun _ h => h) : Except String (List Formed) := do
  let r ← followRun prm text (RootKeys.entering fns)
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) => do
    let some f := atPoint k.prev | return []
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function {f.point.fn}"
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) =>
      e.dst == g.point
    let found ← edges.mapM fun (e : SymEdge (tracedOf r.d)) =>
      e.acts.zipIdx.mapM fun ((act, n) : Act (tracedOf r.d) × Nat) => do
        let name? := match act with
          | .form name .. | .refPart name .. => some name
          | _ => none
        let some root := name?.bind fun x => boundTo x (e.acts.drop (n + 1)) | return none
        let at_ := s!"{f.point.fn} {f.point.pos}, act {n}"
        let some (b, w) := takeActsWith recorded (r.value k' g) st (e.acts.take n) (r.read k f) (r.value k f)
          | .error s!"{at_}: the acts before it are not taken"
        let now := st.applyAll (e.acts.take n)
        let some (_, q, p, keys) := formedTo now b w act | .error s!"{at_}: no place"
        let a' := r.read k' g
        let row := ((a'.place root).bind a'.store.get?).map (alter (RootKeys.bare root))
        let differs := match row with
          | some (.ref p' keys') => (if p' == p then [] else ["the row's place"]) ++
              if keys' == keys then [] else ["the row's key sets"]
          | _ => ["no reference in the row's store"]
        let wrong := differs ++ failing st (r.read k f) now b w q keys
        return some { fn := fn.name, binding := RootKeys.bare root, through := q.root.isNone,
                      root := rootText p.root, path := p.path, keyed := !keys.isEmpty, wrong }
    return (found.flatten.filterMap id)
  return found.flatten

def slot (i : Nat) : Path := [Layout.slots, i]

/-- The whole of a parameter, also through a copy borrowed again, a field through the
copy, an element of an array and one of a run, a part of that element, whose root the
source does not know, and a local binding, which no key set selects. -/
def places : String := program (pairDecl ++
  "fn f(p: &Pair, xs: &Array<u64, 3>, part: &[Pair], i: u64) -> made: u64 reads(p), reads(xs), reads(part) {\n" ++
  "  let a = &p^;\n  let b = &a^;\n  let c = &b^.right;\n  let d = &xs^[i];\n  let e = &part^[i];\n" ++
  "  let g = &e^.right;\n  let n = 3_u64;\n  let h = &n;\n  return n;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let w = array_filled::<u64, 3>(value: 4_u64);",
   "  let v = array_filled::<Pair, 2>(value: s);",
   "  let e = f(p: &s, xs: &w, part: &v[0_u64..2_u64], i: 1_u64);", "  let k = e;"]

def placesFormed (keyed : Bool) : List Formed := [
  { fn := "f", binding := "a", through := false, root := "s", path := [], keyed },
  { fn := "f", binding := "b", through := false, root := "s", path := [], keyed },
  { fn := "f", binding := "c", through := false, root := "s", path := [1], keyed },
  { fn := "f", binding := "d", through := false, root := "w", path := slot 1, keyed },
  { fn := "f", binding := "e", through := false, root := "v", path := slot 1, keyed },
  { fn := "f", binding := "g", through := true, root := "v", path := slot 1 ++ [1], keyed },
  { fn := "f", binding := "h", through := false, root := "n", path := [], keyed := false }]

#eval expectRun "places" (· == placesFormed true) (along ["f"] places)
#eval expectRun "places under no key set" (· == placesFormed false) (along [] places)

-- What a binding holds is compared: another place, and a key set left out.
#eval expectRun "another place in the row's store"
  (fun fs => (fs.filter (!·.wrong.isEmpty)).map (fun x => (x.binding, x.wrong)) == [("c", ["the row's place"])])
  (along ["f"] places DeclaredPlaces.params fun b h => match h with
    | .ref p ks => if b == "c" then .ref { p with path := [0] } ks else h
    | _ => h)
#eval expectRun "a key set left out of the row's store"
  (fun fs => (fs.filter (!·.wrong.isEmpty)).map (fun x => (x.binding, x.wrong)) == [("g", ["the row's key sets"])])
  (along ["f"] places DeclaredPlaces.params fun b h => if b == "g" then RootKeys.withKeys [] h else h)

/-- The reference two formations go through, assigned between them. -/
def rebound : String := program (pairDecl ++
  "fn f(p: &Pair, q: &Pair) -> made: u64 reads(p), reads(q) {\n  let r = p;\n  let a = &r^.left;\n" ++
  "  set r = q;\n  let b = &r^.left;\n  return 3_u64;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let t = Pair(left: 5_u64, right: 6_u64);",
   "  let e = f(p: &s, q: &t);", "  let k = e;"]

#eval expectRun "rebound" (· == [
    { fn := "f", binding := "a", through := true, root := "s", path := [0], keyed := true },
    { fn := "f", binding := "b", through := true, root := "t", path := [0], keyed := true }])
  (along ["f"] rebound)

/-- A formation through a copy made before a call that is passed a part of the referent. -/
def called : String := program (pairDecl ++
  "fn take(slot: &u64) -> made: u64 reads(slot) {\n  let e = slot^;\n  return e;\n}\n\n" ++
  "fn f(p: &Pair) -> made: u64 reads(p) {\n  let a = p;\n  let e = take(slot: &p^.left);\n" ++
  "  let b = &a^.right;\n  return e;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let e = f(p: &s);", "  let k = e;"]

#eval expectRun "called" (· == [
    { fn := "f", binding := "b", through := false, root := "s", path := [1], keyed := true }])
  (along ["f"] called)

/-- Two parameters at one array [EFF-5]. The row names only `x`, so after the write
through it the version of `r^` keeps the element the store no longer has, and each
reference is formed below that version: of an element, of an element of a run taken
before the write, and of a field of either. No key set is added here: the values recorded
along a run (`StateWitness.lean`) hold none for a reference formed directly, which `b` is
formed through. -/
def behind : String := program (pairDecl ++
  "fn f(x: &Pair, r: &Array<Pair, 2>) -> made: u64 writes(x) {\n  let s = &r^[0_u64..2_u64];\n" ++
  "  let t = Pair(left: 9_u64, right: 9_u64);\n  set x^ = t;\n  let a = &r^[1_u64];\n  let b = &a^.right;\n" ++
  "  let c = &s^[1_u64];\n  let d = &c^.left;\n  return 3_u64;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let v = array_filled::<Pair, 2>(value: s);",
   "  let e = f(x: &v[1_u64], r: &v);", "  let k = e;"]

#eval expectRun "behind" (fun fs => fs.all (·.wrong.isEmpty) && fs.map (fun x => (x.binding, x.root, x.path)) ==
    [("a", "v", slot 1), ("b", "v", slot 1 ++ [1]), ("c", "v", slot 1), ("d", "v", slot 1 ++ [0])])
  (along [] behind)

/-- A payload below a parameter, and one of the variant a write through it puts there.
The tag above the place is the one the match read [REF-2]. -/
def payloads : String := program (pairDecl ++ "enum Choice {\n  Low(one: Pair);\n  High(two: Pair);\n}\n\n" ++
  "fn pick(count: u64) -> made: Choice pure {\n  let t = Pair(left: count, right: 3_u64);\n" ++
  "  if count == 0_u64 {\n    return Low(one: t);\n  }\n  return High(two: t);\n}\n\n" ++
  "fn f(p: &Choice) -> made: u64 writes(p) {\n" ++
  "  match p^ {\n    Low(one: a) => {\n      let b = &a^.right;\n    }\n    High(two: m) => {\n    }\n  }\n" ++
  "  set p^ = pick(count: 1_u64);\n" ++
  "  match p^ {\n    Low(one: n) => {\n    }\n    High(two: c) => {\n      let d = &c^.left;\n    }\n  }\n" ++
  "  return 3_u64;\n}\n\n")
  ["  let s = pick(count: 0_u64);", "  let e = f(p: &s);", "  let k = e;"]

#eval expectRun "payloads" (fun fs => fs.all (·.wrong.isEmpty) && fs.map (fun x => (x.binding, x.root, x.path)) ==
    [("a", "s", [0]), ("b", "s", [0, 1]), ("c", "s", [0]), ("d", "s", [0, 0])])
  (along [] payloads)

/-- The whole state an atomic statement opens under a guard: the reference the statement
binds to it, and one its block forms. -/
def guarded : String := SelectedReferences.waiting ""
  ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);",
   "  atomic value = &cell when value^ == 3_u64 {", "    let w = &value^;", "    let u = w^;", "  }", "  let e = p^;"]

#eval expectRun "guarded" (· == [
    { fn := "main", binding := "p", through := false, root := "a", path := [], keyed := false },
    { fn := "main", binding := "value", through := false, root := "state", path := [], keyed := false },
    { fn := "main", binding := "w", through := false, root := "state", path := [], keyed := false }])
  (along [] guarded atomicParams)

/-! ## Where no reference is formed

Neither a guard nor the target of an assignment borrows a single place, and the target is
what a row still evaluates after a call it makes in place [SET-1]. -/

/-- The names that acts give the references they form below a place. -/
def forms {σ : StateSetting} (acts : List (Act σ)) : List String := acts.filterMap fun
  | .form name .. | .refPart name .. => some name
  | _ => none

/-- Whether the guard of `guarded` reads the state, by the acts after those that bind it,
and what these form. -/
def guardForms : Option (Bool × List String) := do
  let tree ← treeOf guarded
  let src := readSource tree
  let f ← src.fn? "main"
  let acts := (symEdgesOf atomicParams (tracedParams tree) src f { fn := "main", pos := [3] }).flatMap (·.acts)
  let guard := (acts.dropWhile fun | .declare .. => false | _ => true).drop 1
  return (guard.any fun | .read _ root _ => RootKeys.bare root == "value^" | _ => false, forms guard)

#guard guardForms == some (true, [])

/-- What the acts after each call made in place read, and what they form. -/
def afterCalls (text : String) : Option (List (Bool × List String)) := do
  let tree ← treeOf text
  let c := Kernel.srcCode InPlaceResults.params (InPlaceResults.reading tree) (readSource tree)
  return c.table.filterMap fun
    | (_, .continuation _ _ _ after) =>
      if after.any fun | .read .. => true | _ => false then some (true, forms after) else none
    | _ => none

#guard afterCalls InPlaceEnds.element == some [(true, [])]

/-! ## One change each -/

section Controls

open StateCounter RelProbe StateProbe ReferenceKeys.Acts

def wholeOf (root : String) : PlaceAt := { root := some root, path := [] }

-- `&p^`, and the same once `p` has ended.
#guard failing entry arrival entry arrival valuation (wholeOf (referentName "p")) keys == []
#guard failing entry { arrival with history := [] } entry { arrival with history := [] } valuation
  (wholeOf (referentName "p")) keys == ["validity"]
-- It has to be valid at both cuts.
#guard failing entry { arrival with history := [] } entry arrival valuation (wholeOf (referentName "p")) keys ==
  ["validity"]

-- A subscript that is no `u64`, since nothing gives it a value.
#guard failing entry arrival entry arrival valuation
  { root := some (referentName "p"), path := [.index "missing"] } keys == ["subscripts"]

-- `&x`, and the same once `x` was moved.
def moved : Cx := owner.perform (.write "x" [] .consumed "x1")
#guard failing owner owned owner owned (val owned []) (wholeOf "x") [] == []
#guard failing moved owned moved owned (val owned []) (wholeOf "x") [] == ["content"]

/-- `&e^.lo`, where `e` is an element of a run. -/
def ofElement : PlaceAt := { root := none, path := [.field "lo"], through := some "e" }

#guard failing Slice.selected Slice.start Slice.selected Slice.start (Slice.input keys) ofElement keys == []
-- The run the element was taken of holds no key set.
#guard failing Slice.selected Slice.start Slice.selected Slice.start (Slice.input []) ofElement keys == ["keys"]

/-- The same parts under another tag. -/
def otherTag : Owned → Owned
  | .agg hp t ps => .agg hp (t + 1) ps
  | w => w

/-- An arrival whose store has `w` at `d`, where the version of `p^` is as before. -/
def storing (b : ArrivalAt cx) (w : Owned) : ArrivalAt cx :=
  { b with store := b.store.setRoot (rootOf "d") (some (.owned w)) }

-- The store has another tag at the referent than the version. A field is below it. The
-- referent itself is not, and other numbers under the same tag change nothing.
def retagged : ArrivalAt cx := storing arrival (otherTag (pairV 3 7 9))
def fieldOf (root : String) : PlaceAt := { root := some root, path := [.field "lo"] }
#guard failing entry arrival entry arrival valuation (fieldOf (referentName "p")) keys == []
#guard failing entry retagged entry retagged valuation (fieldOf (referentName "p")) keys == ["tags"]
#guard failing entry retagged entry retagged valuation (wholeOf (referentName "p")) keys == []
#guard failing entry (storing arrival (pairV 4 8 1)) entry (storing arrival (pairV 4 8 1)) valuation
  (fieldOf (referentName "p")) keys == []

-- The same through `e`, element 1 of the array: its own tag counts, not its neighbour's.
def elementsAre (x y : Owned) : ArrivalAt cx := storing Slice.start (.fullArray [x, y])
#guard failing Slice.selected (elementsAre (pairV 1 2 3) (otherTag (pairV 4 5 6))) Slice.selected
  (elementsAre (pairV 1 2 3) (otherTag (pairV 4 5 6))) (Slice.input keys) ofElement keys == ["tags"]
#guard failing Slice.selected (elementsAre (otherTag (pairV 1 2 3)) (pairV 4 5 6)) Slice.selected
  (elementsAre (otherTag (pairV 1 2 3)) (pairV 4 5 6)) (Slice.input keys) ofElement keys == []

/-- The target of `e` with the projection of another root. -/
def misprojected : Cx :=
  { Slice.selected with nodes := Slice.selected.nodes.map fun n => match n.kind with
      | .val (.ref ts) => if n.name == "e" then
          { n with kind := .val (.ref (ts.map fun t => { t with projection := some "other" })) } else n
      | _ => n }
#guard failing misprojected Slice.start misprojected Slice.start (Slice.input keys) ofElement keys == ["projection"]

/-- What fails of `&xs[i]`, with `i` made by `made`. -/
def indexed (made : Act cx) : List String :=
  let st := CountedSubscripts.array.perform made
  let v := val CountedSubscripts.entered []
  failing st CountedSubscripts.entered st CountedSubscripts.entered v { root := some "xs", path := [.index "i"] } []

#guard indexed CountedSubscripts.wide == []
#guard indexed CountedSubscripts.narrow == ["subscripts"]

end Controls

#print axioms Kernel.DescribeProof.Formation.references_form_of

end FormationCuts
