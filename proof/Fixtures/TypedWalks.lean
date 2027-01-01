import Fixtures.RowActsInstances
import Whitefoot.DescribeProof.Expressions.Listed
import Whitefoot.DescribeProof.Expressions.BorrowStores
import Whitefoot.SecondCaseBodies
import Whitefoot.DescribeProof.Expressions.Handles

/-!
# The types the walks of a row are said to give (#1998)

`ExpressionsTake` speaks of the expressions and places the reading types, each
at the position it types them at, and says that the node of a value has the
type of its expression. The instances here show what that takes of the
statements.

- `SameRow`: two results of one row over the same operands are one value only
  at one type. A model that gave the second name the older value whatever its
  type would give an expression's name a node of another type.
- `Content`: that a name has a content, and a node of the expression's type,
  does not make the content a value of that type (`StandsFor`).
- `Guard`, `HeaderPlace`: a guard is typed in its block and not at its
  statement, and what a header invariant reads is not typed at all.
- `Outside`: the places a row evaluates outside an expression are all among
  those the statements speak of: written ones as typed trees, and those the
  rows build as bare places (`barePlace`).
- `Left`: a name whose binding an edge has left is a bare place, so the
  statements speak of its walk. They say where it is only while it is in use
  (`PlaceAt.InUse`), and here it is not.
- `Roots`: the roots of the states of both whole programs, and of programs
  that move a part and match through a reference, have the source's types
  after every prefix of the acts of every edge (`SourceRootsTyped`).
- `one_argument`: a call with one named argument binds the value of its
  atom at the parameter, including a borrow whose target is present.
-/

namespace TypedWalks

open Kernel Fixture

/-! ## One row applied again -/

namespace SameRow

abbrev cx : StateSetting := StateCounter.cx

/-- The value that the second name stands for, and whether its type is `ty`,
where a row is applied twice to the same operands, at `u64` and then at `ty`. -/
def again (ty : cx.Ty) : String × Bool :=
  let acts : List (Act cx) := [.lit "a" (u64V 1) RelProbe.u64, .lit "b" (u64V 2) RelProbe.u64,
    .row "x" "sum" ["a", "b"] RelProbe.u64, .row "y" "sum" ["a", "b"] ty]
  let st := ({} : State cx).applyAll acts
  (st.canon "y", (st.tyOf (st.canon "y")).any fun t => cx.sameTy t ty)

#guard again RelProbe.u64 == ("x", true)
-- One value at two types would leave `y` a node of type `u64`.
#guard again RelProbe.T.bool == ("y", true)

end SameRow

/-! ## A content that is no value of its expression's type -/

namespace Content

open SameRow (cx)

/-- A state whose `x` is a `u8` that a literal gives the integer 1 of `bits`
bits. -/
def holding (bits : Nat) : State cx :=
  { nodes := [{ name := "x", kind := .val (.lit (.int bits false 1)), ty := RelProbe.T.int 8 false }] }

/-- A reading that gives each expression the type `u8`. -/
def rd : ActReads cx := { names := [], litTy := fun _ => none, exprTy := fun _ => some (RelProbe.T.int 8 false) }

def e : Tree := .node "expr" []

/-- The name has the content, and its node the expression's type, whatever the
width of the integer. -/
theorem named (bits : Nat) (v : SValuation) :
    contentIn (evalAll cx v (holding bits)) ((holding bits).canon "x") = some (.owned (.int bits false 1)) ∧
      TypedAfter rd (holding bits) [] e "x" := by
  refine ⟨rfl, fun t given => ?_⟩
  cases given
  rfl

/-- An integer of 8 bits is what the name stands for. -/
theorem stands (v : SValuation) : StandsFor rd (holding 8) e "x" v (.owned (.int 8 false 1)) := by
  refine ⟨(named 8 v).1, fun t given => ?_⟩
  cases given
  decide +kernel

/-- One of 64 bits is not, though the name has it. -/
theorem refused (v : SValuation) : ¬ StandsFor rd (holding 64) e "x" v (.owned (.int 64 false 1)) := by
  intro all
  have typed := all.2 _ rfl
  have wrong : typedHeld cx (.owned (.int 64 false 1)) (RelProbe.T.int 8 false) = false := by decide +kernel
  rw [wrong] at typed
  cases typed

end Content

/-! ## What the statements speak of -/

/-- Whether the reading types a tree at a position. -/
def typed (f : SourceFn) (q : SPos) (e : Tree) : Bool := (typedExprs f).any fun x => x.1 == q && x.2.same e

/-- The condition of `ExpressionsTake.places` on a place. -/
def admitted (f : SourceFn) (q : SPos) (written : Tree → Tree) (p : Tree) : Bool :=
  typed f q (written (placeExpr p)) || barePlace p

namespace Guard

/-- For each reading of the atomic statement of the first whole program: where
its types are read, and whether the guard is typed there. -/
def readings : List (SPos × Bool) :=
  ((firstCaseSource.fn? "wait_until_set").bind fun f => do
    let g ← atomicGuard? (← stmtAt f.body [0])
    return (rowReads firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstCaseSource f
      { fn := f.name, pos := [0], phase := 0 }).map fun (_, _, _, q, w) => (q, typed f q (w g))).getD []

#guard readings == [([0], false), ([0, 0, 0], true)]

/-- Where the reading gives a guard the truth type, as it does in its block,
the acts give its value a node of that type. -/
theorem truth {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (takes : ExpressionsTake R src env start m prior) {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {callers : List (Frame SourcePt)} {o : ObjId} {header : Atomic} {seen next} (live : m.ended = none) (here : m.strand? s = some strand)
    (idle : strand.pending = []) (waits : strand.mode = .atomic o header seen next)
    (runs : strand.frames = f :: callers)
    (alone : (header.held o).any (fun i => m.strands.any fun y => y.id != strand.id && y.holding.contains i) = false)
    {fn : SourceFn} (found : (R.source src).fn? f.point.fn = some fn)
    {tree rd fuel q w}
    (reads : (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {g : Tree} (guard : atomicGuard? tree = some g) (listed : (q, w g) ∈ typedExprs fn)
    (condition : rd.exprTy g = some (R.setting src).truth) {name acts x}
    (given : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name g =
      some (acts, x)) {st a held} (row : InRow R src m prior s f [] acts st a held) :
    (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some (R.setting src).truth :=
  (takes.guards live s f strand callers o header seen next here idle waits runs alone fn found tree rd fuel q w reads g
    guard listed name acts x given st a held row).1 _ condition

end Guard

/-- The function `main` of a program, with its statement at a position. -/
def mainAt (text : String) (pos : SPos) : Option (SourceFn × Tree) := do
  let f ← (readSource (← DeclaredPlaces.treeOf text)).fn? "main"
  return (f, (← stmtAt f.body pos).stmt)

namespace HeaderPlace

/-- A field read in a loop's header invariant. -/
def text : String := DeclaredPlaces.program DeclaredPlaces.pairDecl
  ["  let s = make_pair(first: 1_u64);", "  loop (", "    invariant one: s.left <= 1_u64", "  ) {", "  }"]

/-- The places with a step among the loop's own nodes, and how many of them
the statements speak of. -/
def places : Option (Nat × Nat) :=
  (mainAt text [1]).map fun (f, s) =>
    let ps := s.own.filter fun p => p.prod == "place" && p.kids.length > 1
    (ps.length, (ps.filter (admitted f [1] id)).length)

#guard places == some (1, 0)

end HeaderPlace

namespace Outside

/-- The places a row of the statement evaluates outside an expression: that of
a `set` or of a destructuring, those an atomic statement borrows, the one a
`match` reads through, and those an exchange refers to. -/
def places (s : Tree) : List Tree :=
  s.kids.filter (·.prod == "place") ++
    (s.kids.filter (·.prod == "expr")).filterMap scrutineeThrough? ++
    ((s.kids.filter (·.prod == "call")).filterMap fun c => exchangedPlaces c.kids).flatMap fun (p, q) => [p, q]

/-- At a phase of a statement of `main`, for each reading that has places
outside an expression: whether each is typed, and whether the statements speak
of it. -/
def found (text : String) (pos : SPos) (phase : Nat) : List (Bool × Bool) :=
  ((DeclaredPlaces.treeOf text).bind fun tree => do
    let src := readSource tree
    let f ← src.fn? "main"
    let reads := rowReads DeclaredPlaces.params (DeclaredPlaces.declaredParams tree none) src f
      { fn := f.name, pos, phase }
    return reads.flatMap fun (t, _, _, q, w) => (places t).map fun p => (typed f q (w (placeExpr p)), admitted f q w p)).getD []

open DeclaredPlaces in
def program (body : List String) : String := DeclaredPlaces.program (choiceDecl ++ pairDecl ++ purseDecl) body

-- The part `s.token` and the slot `%held0` its second row takes apart.
#guard found (program ["  let s = make_purse(first: 6_u64);",
  "  let Token(number: n, mark: m) = move s.token;"]) [1] afterPartMove == [(true, true), (false, true)]
#guard found (program ["  let s = make_pair(first: 6_u64);", "  let Pair(left: n, right: m) = s;"]) [1] 0 == [(true, true)]
#guard found (program ["  let s = make_pair(first: 6_u64);", "  set s.left = 1_u64;"]) [1] 0 == [(true, true)]
#guard found (program ["  let c = choose(count: 6_u64);", "  let r = &c;", "  match r^ {", "    Missing() => {", "    }",
  "    Taken(amount: a, spare: b) => {", "    }", "  }"]) [2] 0 == [(true, true)]
-- An exchange of two references: neither referent is written.
#guard found (program ["  let c = 1_u64;", "  let d = 2_u64;", "  let first = &c;", "  let second = &d;",
  "  swap(first: first, second: second);"]) [4] 0 == [(false, true), (false, true)]
-- The object the first whole program takes, under both readings.
#guard ((firstCaseSource.fn? "wait_until_set").bind fun f => (stmtAt f.body [0]).map fun s =>
  (places s.stmt).map fun p => typed f [0] (placeExpr p)) == some [true]

end Outside

namespace Left

def text : String := DeclaredPlaces.program "" ["  loop {", "    let x = 1_u64;", "    continue;", "  }"]

/-- For the place `x` at the `continue`, over each edge from there: whether it
is a bare place whose walk takes no act and is reached through no reference,
and whether the state has its root before the acts of the edge and after. -/
def roots : Option (List (Bool × Bool × Bool)) := do
  let tree ← DeclaredPlaces.treeOf text
  let src := readSource tree
  let f ← src.fn? "main"
  let (pos, _) ← (statementsOf f).find? fun x => x.2.stmt.prod == "continue_stmt"
  let (_, rd, fuel, _, _) ← (rowReads DeclaredPlaces.params (DeclaredPlaces.declaredParams tree none) src f
    { fn := f.name, pos, phase := 0 }).head?
  let x ← tree.tokens.find? (·.text == "x")
  let p := Tree.node "place" [.node "pbase" [.leaf x]]
  let (acts, q) ← placeActs rd "x" fuel p
  let root ← q.root
  return ((DeclaredPlaces.symOf tree).transfers srcDerives).filterMap fun (at_, st, edge) =>
    if at_.fn == f.name && at_.pos == pos then
      st.map fun st => (barePlace p && acts.isEmpty && q.through.isNone, (st.rootVer root).isSome,
        ((st.applyAll edge).rootVer root).isSome)
    else none

#guard roots == some [(true, true, false)]

variable {σ : StateSetting} {q : PlaceAt} {r : String} {st : State σ}

/-- No storage is the place there, though the store may still have it. Said of
every bare place, `ExpressionsTake.places` would be false of `x`. -/
theorem nowhere (named : q.root = some r) (gone : st.rootVer r = none) (a : ArrivalAt σ) (v : SValuation) (p : Place) :
    ¬ q.Is st a v p := by
  intro is
  have found := (is.1 r named).1
  cases place : v.place r <;> simp [placeUnder, placeAtPath, place, gone] at found

/-- The statement leaves it out. -/
theorem unused (named : q.root = some r) (own : q.through = none) (gone : st.rootVer r = none) (later : List (Act σ)) :
    ¬ q.InUse st later := by
  intro used
  have there := used.1 own r named
  simp [gone] at there

/-- It also leaves out a place with steps after the last act that goes to it. -/
theorem passed (steps : q.path ≠ []) : ¬ q.InUse st [] := by
  intro used
  rcases used.2.1 with none_ | ⟨_, mem, _⟩
  · exact steps none_
  · cases mem

end Left

/-! ## The types of a state's roots -/

namespace Roots

section Comparing

variable {σ : StateSetting}

def same : Option σ.Ty → Option σ.Ty → Bool
  | some a, some b => σ.sameTy a b
  | none, none => true
  | _, _ => false

/-- The type the source gives each binding: a parameter's, or what the
statement that introduces it does; and each constant a body names. -/
def rootTypes (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : List (String × σ.Ty) :=
  (((sp.entry f).map (·.params)).getD []).map (fun (x, ty, _) => (x, ty)) ++
    ((statementsOf f).flatMap fun (pos, s) => introduced prm sp src f pos s).filterMap (fun (b, ty) => ty.map (b, ·)) ++
    (usedConstantNames σ prm src f).filterMap fun c => (σ.constant c).map fun x => (State.constRootName c, x.1)

/-- The roots of a state that have not the source's type, by the clause of
`RootsTyped` they are of, with the number of roots compared. -/
def wrongIn (sp : SourceStateParams σ) (f : SourceFn) (roots constants : List String) (held : List (String × Tree))
    (rootTy : String → Option σ.Ty) (pos : SPos) (st : State σ) : Nat × List (String × String) :=
  let compare := fun (clause root : String) (ty : Option σ.Ty) => (st.rootVer root).map fun ver =>
    if same (st.tyOf ver) ty then none else some (clause, root)
  let found := roots.filterMap (fun b => compare "binding" b (rootTy b)) ++
    (roots.flatMap fun b => (referentName b :: (referentAt f pos b).toList).filterMap fun r =>
      compare "referent" r ((rootTy b).bind σ.referent)) ++
    held.filterMap (fun (x, a) => compare "held" (binderName x pos) (operandTy sp f pos (heldAtom a))) ++
    constants.filterMap fun c => compare "constant" (State.constRootName c) (rootTy (State.constRootName c))
  (found.length, found.filterMap id)

/-- The same over every prefix of the acts of every edge of a function, with
whether the map of binding types meets the source's equations. -/
def wrong (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) (rootTy : SourceFn → String → Option σ.Ty) :
    List (Bool × Bool × List (String × String)) :=
  let all := c.transfers derives
  src.fns.map fun f =>
    let roots := bindingRoots f
    let found := (all.filter (·.1.fn == f.name)).flatMap fun (p, st, acts) =>
      match st with
      | none => []
      | some st =>
        let held := ((heldMoves prm src f p.pos p.phase).flatMap (·.held)).filter fun x =>
          typed f p.pos (atomExpr (heldAtom x.2))
        (List.range (acts.length + 1)).map fun n =>
          wrongIn sp f roots (usedConstantNames σ prm src f) held (rootTy f) p.pos (st.applyAll (acts.take n))
    ((typeEquations prm sp src f (rootTy f) fun _ => none).all fun (a, b) => a.isSome && same a b,
      (found.map (·.1)).sum > 0, (found.flatMap (·.2)).eraseDups)

/-- Each binding's type as `rootTypes` gives it. -/
def given (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (b : String) : Option σ.Ty :=
  List.lookup b (rootTypes prm sp src f)

end Comparing

def first := wrong firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstCaseSource firstCaseSym
  firstCaseDerives
def second := wrong secondCaseParams (secondCaseStateParams secondCaseSource) secondCaseSource secondCaseSym
  secondCaseDerives

#guard (first (given firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstCaseSource)).all
  (· == (true, true, []))
#guard (second (given secondCaseParams (secondCaseStateParams secondCaseSource) secondCaseSource)).all
  (· == (true, true, []))
-- A map that types no binding meets neither.
#guard (first fun _ _ => none).all fun (meets, _, bad) => !meets && !bad.isEmpty

/-- The comparison over a program that declares its types. -/
def declared (body : List String) : List (Bool × Bool × List (String × String)) :=
  ((DeclaredPlaces.treeOf (Outside.program body)).map fun tree =>
    let sp := DeclaredPlaces.declaredParams tree none
    let src := readSource tree
    wrong DeclaredPlaces.params sp src (DeclaredPlaces.symOf tree) srcDerives (given DeclaredPlaces.params sp src)).getD []

-- A part held and then taken apart.
#guard (declared ["  let s = make_purse(first: 6_u64);", "  let Token(number: n, mark: m) = move s.token;",
  "  let x = n;"]).map (·.2) == List.replicate 4 (true, [])
-- A binder that refers to a payload, and a write through a reference.
#guard (declared ["  let c = choose(count: 6_u64);", "  let r = &c;", "  let k = 0_u64;", "  match r^ {",
  "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {", "      set k = a^;", "      set b^ = k;",
  "    }", "  }"]).map (·.2) == List.replicate 4 (true, [])

end Roots

open Kernel.DescribeProof

/-- The argument's name in the state stands for the value handed to the
parameter in the call. The continuation sees the corresponding row value. -/
theorem one_argument {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {Q : Type} {E : Prop}
    {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
    {written : Tree → Tree} (atoms : ∀ n, AtomsTo K fn rd q written n)
    {a : Tree} (is : a.prod = "atom") (typed : (q, written (atomExpr a)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written a)
    {fuel fuel' : Nat} {param name x : String} {acts later : List (Act (R.setting src))}
    (gives : atomActs rd name fuel' a = some (acts, x))
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {acc : List RowEvent} {k : List (String × Held) → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withArgs (R.params src) (R.source src) f.readAct rd.names fuel [(param, a)] k) acc st b)
    (present : BorrowPresent K (atomExpr a)
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) b.store) :
    Evaluated K (withArgs (R.params src) (R.source src) f.readAct rd.names fuel [(param, a)]) k acts
      (fun st _ v args => ∃ h, args = [(param, h)] ∧ StandsFor rd st (atomExpr a) x v h)
      (fun xs ys => ∃ h g, xs = [(param, h)] ∧ ys = [(param, g)] ∧ Alike E h g) [] acc st b held := by
  have walk : (withArgs (R.params src) (R.source src) f.readAct rd.names fuel [(param, a)] :
      (List (String × Held) → Row Q) → Row Q) =
      fun j => withAtom (R.params src) (R.source src) f.readAct rd.names fuel a fun h => j [(param, h)] := by
    funext j
    show withAtoms (R.params src) (R.source src) f.readAct rd.names fuel [a] (fun hs => j ([param].zip hs)) = _
    simp only [withAtoms] <;> rfl
  rw [walk] at row ⊢
  have first := atom_evaluated atoms (fuel := fuel) (k := fun h => k [(param, h)]) is typed origin gives edge placed row
    present
  exact first.map (g := fun h => [(param, h)]) (g' := fun h => [(param, h)])
    (fun _ _ _ h says => ⟨h, rfl, says⟩) fun h g alike => ⟨h, g, rfl, rfl, alike⟩

/-! ## A held atom while the row is ahead of its acts (#2124) -/

namespace Ahead

def root : Root := .binding ([], 0) "pair"
def before : Store :=
  { acts := [([], 0)], roots := [(root, .owned (.agg false 0 (.full .unit (.full .unit .nil))))] }
def afterTake : Store :=
  { acts := [([], 0)], roots := [(root, .owned (.agg false 0 (.vacant (.full .unit .nil))))] }

#guard (before.get? ⟨root, [0]⟩).isSome && (afterTake.get? ⟨root, [0]⟩).isNone
#guard afterTake.placeExists ⟨root, [0]⟩ && afterTake.placeExists ⟨root, [1]⟩

theorem different_stores : PlacesRemain afterTake before :=
  (PlacesRemain.refl before).take (p := ⟨root, [0]⟩) rfl

/-- At the successful end of the paired walks the row writes the held
atom to a binding. Use that write's selection at the row's store and
apply the expression clause to the walk from the arrival. -/
theorem held_atom {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (values : ValuesTake R src env start m prior)
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} (ready : Ready m s f)
    (found : m.strand? s = some strand) {fn : SourceFn} (fn_ : (R.source src).fn? f.point.fn = some fn)
    (ordinary : (R.code src).preparationNames f.point = none)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    (reads : (tree, rd, fuel, f.point.pos, id) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {ak : List Tree} (inside : (f.point.pos, atomExpr (.node "atom" ak)) ∈ typedExprs fn)
    {name x : String} {acts : List (Act (R.setting src))}
    (gives : atomActs rd name fuel (.node "atom" ak) = some (acts, x))
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}
    (row : InRow R src m prior s f acc acts st a held) {k : Held → Row SourcePt} {s0 s1 t : Store}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) k) s0 acc)
    (kept : KeepsComplete s0 a.store) {events : List RowEvent} {h : Held}
    (walk : Walks (Q := SourcePt) strand.reach a.store
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak)) (.gives t events h))
    (remain : PlacesRemain s1 t)
    (bound : borrowedOutright (atomExpr (.node "atom" ak)) ≠ none → ∀ p keys, h = .ref p keys → BoundBorrow s1 p keys) :
    WalkTaken st acts a held (fun events b => ValidOn m s f.readAct acc events st a (st.applyAll acts) b)
      (fun _ v y => StandsFor rd (st.applyAll acts) (atomExpr (.node "atom" ak)) x v y) [] (.gives t events h) := by
  have taken := (values s f strand ready found fn fn_ tree rd fuel f.point.pos id reads
    (atomExpr (.node "atom" ak)) inside .plain name acts x gives st a held acc row).2
  exact taken ordinary ⟨k, s0, path, kept⟩ _ walk (bound_at_end remain bound)

end Ahead

namespace Handles

open DescribeProof

/-- Resolving either h^ or h^.field reads the binding of h. Even if
the object is occupied, exactly the validity of h is needed here. -/
theorem via_reference (m : Machine SourcePt) (act : ActId) (t : Store) (name : String)
    (prm : RowParams) (src : Source) (caret dot field : Tok) (idx : Nat)
    (step : prm.step src (.node "step" [.leaf dot, .leaf field]) = some idx)
    (p : Place) (ks : List Place) (get : t.get? (Place.binding act name) = some (.ref p ks))
    (project : Bool) :
    HandleReads m act t (withSteps prm src act [] 4 { place := Place.binding act name }
      (.node "step" [.leaf caret] :: if project then [.node "step" [.leaf dot, .leaf field]] else [])
      fun _ => .outside "end of handle resolution") ↔
      Kernel.refValid m.trace (.binding act name) = true := by
  unfold Place.binding at get
  cases project <;>
    simp [withSteps, Tree.kids, HandleReads, get, derefStep, step, Place.binding, Held.targets]

end Handles

end TypedWalks
