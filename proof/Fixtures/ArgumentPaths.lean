import Whitefoot.ArgumentStatements
import Whitefoot.CallProof.Covers
import Whitefoot.CallProof.Walks
import Fixtures.ComparedCalls

/-!
# An element of a window passed beside the window

`f(v: &a[i], w: &a)` with the row `reads(v), writes(w.len), writes(w.next)`
appends to `w` twice and reads `v`. At its second append `w.next` is another
slot than the one the call compared, and `v` is still the element passed. The
run is decided at each of its machines, for a window that is the caller's own
and for one the caller reaches through a reference parameter: the premises
`RowApartSound` and `ArgumentsStillSelect` take of the arguments hold there,
and so does what they give of the callee's covers (`CoversApart`).
`PathsResolveByStep` is proved of the reading. The same call as the one that
starts an execution is `EntryCall.Made`. A third run ends `f`'s first activation
by a self-tail transfer: what it was passed is kept while the activation the
transfer began runs. A started call passes values alone (`StartArgsAreValues`),
so it has no referents to keep.

Each premise fails where it should: of an activation that has ended, whose
caller has taken elements back; of one in use through a transfer, whose
successor takes elements away; of a parameter that refers to another window
later; of a position that has another value than at the call; and of a reading
that resolves a path the call substitutes to another place, a cover to another
field at a later node, or two nodes by two tables of cells.
-/

namespace ArgumentPathCases

open Kernel Probe Probe.Calls

/-! ## The program -/

def num (z : Int) : Held := .owned (.int 64 false z)

/-- A window of six slots that holds `n` elements. -/
def windowOf (n : Nat) : Held :=
  ComparedCalls.held n 0 ((List.range 6).map fun i => if i < n then some 7 else none)

/-- The arguments a step passes, each reference at its parameter's entry
target as well (`entryName`). -/
def passing (args : List (String × Held)) : List (String × Held) :=
  args.flatMap fun (x, h) => match h with
    | .owned _ => [(x, h)]
    | _ => [(x, h), (entryName x, h)]

def element (p : Place) : Place := p.below [Layout.slots, 3]

def withRef (h : Held) (k : Place → Row Pt) : Row Pt :=
  match h with
  | .ref p _ => k p
  | _ => .outside "not a reference"

def push : List (ActId → Row Pt) := [
  fun a => .read (v a "w") fun w => withRef w fun p => .read (p.below [Layout.len]) fun
    | .owned (.int _ _ n) => .write (p.below [Layout.slots, n.toNat]) (num 9)
        (.write (p.below [Layout.len]) (num (n + 1)) (.finish (.goto (2, 1))))
    | _ => .outside "not a length",
  fun _ => .finish (.ret []) ]

/-- `f`. Before its second append it makes `w`'s entry target refer to `b`,
which no source can, where `rebinds` says so. -/
def twice (rebinds : Bool) : List (ActId → Row Pt) := [
  fun a => .read (v a "w") fun w =>
    let call := .finish (.call (2, 0) (passing [("w", w)]) [] (1, 1))
    if rebinds then .write (v a (entryName "w")) (.ref (v ([], 0) "b")) call else call,
  fun a => .read (v a "w") fun w => .finish (.call (2, 0) (passing [("w", w)]) [] (1, 2)),
  fun a => .read (v a "v") fun e => withRef e fun p => .read p fun _ => .finish (.goto (1, 3)),
  fun _ => .finish (.ret []) ]

/-- `mid`, which passes an element of the window its parameter refers to. -/
def mid : List (ActId → Row Pt) := [
  fun a => .read (v a "x") fun x => withRef x fun p =>
    .finish (.call (1, 0) (passing [("v", .ref (element p)), ("w", x)]) [] (3, 1)),
  fun _ => .finish (.ret []) ]

/-- `main`: it makes the window, calls, then takes back three elements. -/
def main (call : ActId → Row Pt) : List (ActId → Row Pt) := [
  fun a => .write (v a "a") (windowOf 4) (.write (v a "b") (windowOf 4) (.finish (.goto (0, 1)))),
  call,
  fun a => .write (v a "a") (windowOf 3) (.finish (.goto (0, 3))),
  fun _ => .finish (.ret [statusOwned 0]) ]

def direct (rebinds : Bool := false) : Script :=
  ⟨[main fun a => .finish (.call (1, 0) (passing [("v", .ref (element (v a "a"))), ("w", .ref (v a "a"))]) [] (0, 2)),
    twice rebinds, push, mid]⟩

def through : Script :=
  ⟨[main fun a => .finish (.call (3, 0) (passing [("x", .ref (v a "a")), ("i", num 3)]) [] (0, 2)),
    twice false, push, mid]⟩

/-- `f` that ends by a self-tail transfer while the window has a free slot
(`tailingBody`). Once it is full, the last activation takes three elements away
where `takes` says so, which its row does not state. -/
def tailing (takes : Bool := false) : Script :=
  ⟨[main fun a => .finish (.call (1, 0) (passing [("v", .ref (element (v a "a"))), ("w", .ref (v a "a"))]) [] (0, 2)),
    [ fun a => .read (v a "w") fun w => .finish (.call (2, 0) (passing [("w", w)]) [] (1, 1)),
      fun a => .read (v a "w") fun w => withRef w fun p => .read (p.below [Layout.len]) fun
        | .owned (.int _ _ n) =>
          if n < 6 then .finish (.goto (1, 2))
          else if takes then .write (p.below [Layout.len]) (num 3) (.finish (.goto (1, 3)))
          else .finish (.goto (1, 3))
        | _ => .outside "not a length",
      fun a => .read (v a "v") fun e => .read (v a "w") fun w =>
        .finish (.tail (1, 0) (passing [("v", e), ("w", w)]) []),
      fun a => .read (v a "v") fun e => withRef e fun p => .read p fun _ => .finish (.goto (1, 4)),
      fun _ => .finish (.ret []) ],
    push, mid]⟩

/-! ## What chapter 9 reads of it -/

/-- A body whose nodes run one after another. -/
def inOrder (nodes : List (NodeView FTy)) (contributes : Nat → List PathAccess := fun _ => []) : BodyView FTy :=
  { nodes, statements := List.range nodes.length, entry := 0, normalExit := nodes.length + 1,
    returnSink := nodes.length, vertices := nodes.length + 2,
    succ := fun i => if i < nodes.length then [i + 1] else [], contributes }

def par (x : String) (steps : List RStep := []) : CodePath := ⟨.refParam x, steps⟩

def appends (x : String) : EffRow := [ent .writes x [.measure "len"], ent .writes x [.part .next]]

def pushFn : Fn FTy Clause :=
  { name := "push", boundary := bnd [refP "w"] (appends "w"),
    body := some (inOrder [.other, .ret []] fun i =>
      if i == 0 then [⟨true, par "w" [.measure "len"]⟩, ⟨true, par "w" [.part .next]⟩] else []) }

def pushes : NodeView FTy := .call { callee := "push", args := [.ref [par "w"]] } 0

def twiceBody : BodyView FTy :=
  inOrder [pushes, pushes, .other, .ret []] fun i => if i == 2 then [⟨false, par "v"⟩] else []

def twiceFn : Fn FTy Clause :=
  { name := "f", boundary := bnd [refP "v", refP "w"] (ent .reads "v" [] :: appends "w"), body := some twiceBody }

/-- `f` has no clause, and no type of the fixture carries an invariant. -/
theorem no_contract_read (rd : ContractRead) : rd ∉ twiceFn.boundary.contractReads := by
  have none_ : twiceFn.boundary.contractReads = [] := List.isEmpty_iff.mp (by decide +kernel)
  rw [none_]
  exact List.not_mem_nil

def site (window : CodePath) : CallSite :=
  { callee := "f", args := [.ref [{ window with steps := window.steps ++ [.index "i"] }], .ref [window]] }

def midFn : Fn FTy Clause :=
  { name := "mid", boundary := bnd [refP "x", valP "i"] (ent .reads "x" [.index "i"] :: appends "x"),
    body := some (inOrder [.call (site (par "x")) 0, .ret []]) }

def mainBody (call : CallSite) : BodyView FTy := inOrder [.other, .call call 0, .other, .ret [(.owned, .record)]]

def program (call : CallSite) : Prog FTy Clause :=
  [{ name := "main", boundary := bnd [] [] (results := [.record]), body := some (mainBody call) }, twiceFn, pushFn,
    midFn]

def callsDirect : CallSite := site (loc "a")
def callsThrough : CallSite := { callee := "mid", args := [.ref [loc "a"], .byValue false none [] "i"] }

/-- `f` with a self-tail transfer: it appends, and transfers to itself with the
references it was passed until the window is full, then reads `v`. -/
def tailingBody : BodyView FTy :=
  { nodes := [pushes, .other,
      .tail { callee := "f", args := [.ref [par "v"], .ref [par "w"]] } { goodTail with liveOwned := [] },
      .other, .ret []],
    statements := List.range 5, entry := 0, normalExit := 6, returnSink := 5, vertices := 7,
    succ := fun i => ([[1], [2, 3], [5], [4], [5]][i]?).getD [],
    contributes := fun i => if i == 1 then [⟨false, par "w" [.measure "len"]⟩]
      else if i == 3 then [⟨false, par "v"⟩] else [] }

def tailingProgram : Prog FTy Clause :=
  (program callsDirect).map fun f => if f.name == "f" then { f with body := some tailingBody } else f

/-! ## The reading -/

/-- A step resolved over the fixture's names, `len` the window's word. -/
def placed : RStep → StepR FTy
  | .measure n => .measure (if n == "len" then Layout.len else nameIx n)
  | s => stepOf s

/-- A path with no unknown descendant resolved step by step. -/
def exact (p : CodePath) : Option (Loc FTy) :=
  if p.steps.any RStep.isBelow = true then none else some (.path ⟨p.root, p.steps.map placed⟩)

/-- The reading of a script's points: function and node by their numbers, `i`
the position 3 and proved below the window's length. -/
def reading (resolve : CodePath → Option (Loc FTy)) (at_ : Frame Pt → Nat := fun _ => 3) : Realization FTy Pt where
  site pt := (["main", "f", "push", "mid"][pt.1]?).map fun n => (n, pt.2)
  entry _ := none
  states _ _ :=
    { tc := callCells
      pr := fun q => match q with
        | .ltLen k base => k == symIx "i" && (base == ⟨.binding "a", []⟩ || base == ⟨.refParam "x", []⟩)
        | _ => false
      resolve
      opened := [] }
  val _ fr _ := at_ fr
  variantOf _ _ := none
  okTag := 0
  errTag := 1

def usual : Realization FTy Pt := reading exact

#guard (program callsDirect).all fun f => (fnCheck (program callsDirect) (usual.states f.name) f).isNone
#guard (program callsThrough).all fun f => (fnCheck (program callsThrough) (usual.states f.name) f).isNone
#guard tailingProgram.all fun f => (fnCheck tailingProgram (usual.states f.name) f).isNone
-- Chapter 7's rows end before a window's part, so its judgment of this call
-- refuses it.
#guard !coarseCallsOk (program callsDirect) usual.states
#guard !coarseCallsOk (program callsThrough) usual.states

/-! ## `PathsResolveByStep` of the reading -/

theorem exact_some {p : CodePath} {l : Loc FTy} (h : exact p = some l) :
    p.steps.any RStep.isBelow = false ∧ l = .path ⟨p.root, p.steps.map placed⟩ := by
  unfold exact at h
  split at h
  · cases h
  · rename_i no
    exact ⟨Bool.eq_false_iff.mpr no, (Option.some.inj h).symm⟩

theorem exact_of {p : CodePath} (no : p.steps.any RStep.isBelow = false) :
    exact p = some (.path ⟨p.root, p.steps.map placed⟩) := by
  simp [exact, no]

theorem no_deref {ss : List RStep} (no : ss.any RStep.isBelow = false) :
    (ss.map placed).contains StepR.deref = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨s, mem, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  cases s with
  | below g x =>
    have some_ : ss.any RStep.isBelow = true := List.any_eq_true.mpr ⟨_, mem, rfl⟩
    rw [no] at some_
    cases some_
  | _ => simp [placed, stepOf] at eq

theorem subst_shapes (callee : Boundary FTy Clause) (args : List CallArg) (ss : List RStep) :
    SameShapes (ss.map placed) ((ss.map (substStep callee args)).map placed) := by
  unfold SameShapes
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    cases s <;> rfl

theorem kept_shapes (σ τ : Term → Term) (ss : List FootStep) :
    SameShapes ((keepOrWiden (ss.map (FootStep.rename σ))).map placed)
      ((keepOrWiden (ss.map (FootStep.rename τ))).map placed) := by
  unfold SameShapes
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | plain s => exact congrArg (List.cons (placed s).shape) ih
    | position s f =>
      have kept : ∀ vs, ({ f with values := vs } : PosFacts).kept = f.kept := fun _ => rfl
      simp only [List.map_cons, FootStep.rename, keepOrWiden, kept]
      cases f.kept with
      | false => rfl
      | true => cases s <;> exact congrArg (List.cons _) ih

theorem joined {a : CodePath} {ss : List RStep} {l : Loc FTy} {ts : List (StepR FTy)}
    (h : exact { a with steps := a.steps ++ ss } = some l) (same : SameShapes ts (ss.map placed)) :
    ∃ l' us, exact a = some l' ∧ l = l'.extend us ∧ SameFrom l'.endsMany ts us := by
  have no : (a.steps ++ ss).any RStep.isBelow = false := (exact_some h).1
  rw [List.any_append, Bool.or_eq_false_iff] at no
  refine ⟨_, ss.map placed, exact_of no.1, ?_, CallProof.from_shapes same _⟩
  rw [(exact_some h).2]
  simp [Loc.extend, RPlace.extend]

theorem steps_of {root : SRoot} {ss : List RStep} {p : RPlace FTy} (h : exact ⟨root, ss⟩ = some (.path p)) :
    p.steps = ss.map placed :=
  congrArg RPlace.steps (Loc.path.inj (exact_some h).2)

def noAliases (prog : Prog FTy Clause) : Bool :=
  prog.all fun f => f.body.all fun b => b.aliases.isEmpty

theorem trivialProjection {prog : Prog FTy Clause} (h : noAliases prog = true) (r : Realization FTy Pt) :
    ProjectionAgrees prog r := by
  intro fn f b i hf hb m fr site a ha x root n hn
  have all := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
  rw [hb] at all
  have empty : b.aliases = [] := List.isEmpty_iff.mp (show b.aliases.isEmpty = true from all)
  have same : b.rowSteps i a = a.path.steps := by
    unfold BodyView.rowSteps
    rw [empty]
    split
    · rfl
    induction a.path.steps with
    | nil => rfl
    | cons s ss ih => rw [List.map_cons, ih]; cases s <;> rfl
  left
  simp only [CodePath.upTo, BodyView.rowAccess, same]

/-- Every node marked as a direct self transfer names its own function. -/
def tailsSelf (prog : Prog FTy Clause) : Bool :=
  prog.all fun f => f.body.all fun b => b.nodes.all fun
    | .tail site facts => !facts.directSelf || site.callee == f.name
    | _ => true

theorem tail_self {prog : Prog FTy Clause} (h : tailsSelf prog = true) {gn : String} {g : Fn FTy Clause}
    {b : BodyView FTy} {k : Nat} {site : CallSite} {facts : TailFacts} (hg : prog.fn? gn = some g)
    (hb : g.body = some b) (hk : b.node k = .tail site facts) (direct : facts.directSelf = true) :
    site.callee = gn := by
  have all := List.all_eq_true.mp h g (List.mem_of_find?_eq_some hg)
  rw [hb] at all
  have all : ∀ x ∈ b.nodes, _ := List.all_eq_true.mp all
  unfold BodyView.node at hk
  rw [List.getD_eq_getElem?_getD] at hk
  cases at_ : b.nodes[k]? with
  | none =>
    rw [at_] at hk
    cases hk
  | some x =>
    rw [at_] at hk
    cases (show x = .tail site facts from hk)
    have own : (!facts.directSelf || site.callee == g.name) = true := all _ (List.mem_of_getElem? at_)
    rw [direct] at own
    have name : (g.name == gn) = true := List.find?_some (p := fun f : Fn FTy Clause => f.name == gn) hg
    exact (eq_of_beq (show (site.callee == g.name) = true from own)).trans (eq_of_beq name)

/-- Whether no path of a reference argument takes a part or a measure, or
starts at a state. -/
def plainArgs (prog : Prog FTy Clause) : Bool :=
  prog.all fun f => f.body.all fun b => b.nodes.all fun n => n.callSite?.all fun site => site.args.all fun
    | .ref paths => paths.all fun a => ((a.steps.map placed).all fun t => !t.isNamed) &&
        match a.root with
          | .state _ => false
          | _ => true
    | _ => true

theorem plain_arg {prog : Prog FTy Clause} (h : plainArgs prog = true) {gn : String} {g : Fn FTy Clause}
    {b : BodyView FTy} {k : Nat} {site : CallSite} {paths : List CodePath} {a : CodePath}
    (hg : prog.fn? gn = some g) (hb : g.body = some b) (hk : (b.node k).callSite? = some site)
    (arg : .ref paths ∈ site.args) (ha : a ∈ paths) :
    PlainSteps (a.steps.map placed) ∧ ∀ s, a.root ≠ .state s := by
  have all := List.all_eq_true.mp h g (List.mem_of_find?_eq_some hg)
  rw [hb] at all
  have all : ∀ x ∈ b.nodes, _ := List.all_eq_true.mp all
  have node := all _ (CallProof.call_node_mem hk)
  rw [hk] at node
  have args := List.all_eq_true.mp (show site.args.all _ = true from node) _ arg
  obtain ⟨steps, start⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (show paths.all _ = true from args) a ha)
  refine ⟨fun t mem => ?_, fun s root => ?_⟩
  · have one := List.all_eq_true.mp steps t mem
    simpa using one
  · rw [root] at start
    cases start

/-- Resolution step by step has the laws, in every program whose self-tail
transfers name their own functions and which passes no part and no measure. -/
theorem resolves {prog : Prog FTy Clause} (tails : tailsSelf prog = true) (plain : plainArgs prog = true)
    (names : noAliases prog = true) (at_ : Frame Pt → Nat) :
    PathsResolveByStep prog (reading exact at_) where
  cells _ _ _ _ := rfl
  rooted fn i a l h := by
    rw [(exact_some h).2]
    rfl
  resolved fn i a l h := by
    rw [(exact_some h).2]
    exact no_deref (exact_some h).1
  appended fn i a ss l _ h := by
    have no : (a.steps ++ ss).any RStep.isBelow = false := (exact_some h).1
    rw [List.any_append, Bool.or_eq_false_iff] at no
    refine ⟨_, ss.map placed, exact_of no.1, ?_, List.length_map _⟩
    rw [(exact_some h).2]
    simp [Loc.extend, RPlace.extend]
  cut fn i a n l h := by
    have no : (a.steps.take n ++ a.steps.drop n).any RStep.isBelow = false := by
      rw [List.take_append_drop]
      exact (exact_some h).1
    rw [List.any_append, Bool.or_eq_false_iff] at no
    refine ⟨_, exact_of (p := { a with steps := a.steps.take n }) no.1, ?_⟩
    rw [(exact_some h).2]
    exact ⟨rfl, (List.take_prefix n a.steps).map placed⟩
  covers fn f b i w c _ _ _ _ no := ⟨_, exact_of no⟩
  own fn f b i w c x l _ _ _ _ root h := by
    refine ⟨c.steps.map placed, ?_, fun j _ => ⟨c.steps.map placed, ?_, rfl⟩⟩
    · rw [(exact_some h).2, root]
    · exact (exact_of (exact_some h).1).trans (by rw [root])
  call gn g gb k site f b i ch w c q x ts l _ _ _ _ _ _ _ compared root _ h h' := by
    cases compared with
    | row e mem =>
      cases root
      refine joined h' ?_
      rw [show ts = e.steps.map placed from steps_of h]
      exact subst_shapes _ _ _
    | read rd own _ _ _ =>
      cases root
      refine joined h' ?_
      rw [show ts = (rd.stepsAt true f.boundary (selfArgs f.boundary)
        ((rd.read.param, ⟨.refParam rd.read.param, []⟩) :: own)).map placed from steps_of h]
      exact kept_shapes _ _ _
  called gn g gb k site f b i paths a e l l' _ _ _ _ _ _ _ _ _ _ h h' := by
    refine ⟨_, exact_of (p := { a with steps := a.steps ++ e.steps.map (substStep f.boundary site.args) }) ?_⟩
    rw [List.any_append, (exact_some h').1, Bool.false_or, List.any_map]
    have no : e.steps.any RStep.isBelow = false := (exact_some h).1
    rw [← no]
    refine congrArg (e.steps.any ·) (funext fun s => ?_)
    cases s <;> rfl
  passed gn g gb k site paths a l hg hb _ hk arg ha h := by
    rw [(exact_some h).2]
    exact (plain_arg plain hg hb hk arg ha).1
  opened gn g gb k site paths a s hg hb _ hk arg ha root := ((plain_arg plain hg hb hk arg ha).2 s root).elim
  selfTail gn g gb k site facts hg hb hk direct := tail_self tails hg hb hk direct
  projection := trivialProjection names _

theorem direct_resolves : PathsResolveByStep (program callsDirect) usual :=
  resolves (by decide +kernel) (by decide +kernel) (by decide +kernel) _
theorem through_resolves : PathsResolveByStep (program callsThrough) usual :=
  resolves (by decide +kernel) (by decide +kernel) (by decide +kernel) _

theorem tailing_resolves : PathsResolveByStep tailingProgram usual :=
  resolves (by decide +kernel) (by decide +kernel) (by decide +kernel) _

/-- A reading that resolves the length of the window the call passes to that of
another window. -/
def elsewhere (p : CodePath) : Option (Loc FTy) :=
  if p = loc "a" [.measure "len"] then exact (loc "b" [.measure "len"]) else exact p

example (prog : Prog FTy Clause) : ¬ PathsResolveByStep prog (reading elsewhere) := by
  intro h
  have root := h.rooted "main" 1 (loc "a" [.measure "len"]) (.path ⟨.binding "b", [.measure Layout.len]⟩)
    (by decide +kernel)
  exact absurd root (by decide +kernel)

/-- And one that resolves it to another word of the same window. -/
def otherWord (p : CodePath) : Option (Loc FTy) :=
  if p = loc "a" [.measure "len"] then some (.path ⟨.binding "a", [.measure Layout.cap]⟩) else exact p

def chosen (x : String) : CodePath := if x = "v" then loc "a" [.index "i"] else loc "a"

example : ¬ PathsResolveByStep (program callsDirect) (reading otherWord) := by
  intro h
  obtain ⟨l', us, first, second, shapes⟩ := h.call "main" _ (mainBody callsDirect) 1 callsDirect twiceFn twiceBody 0
    chosen _ _ _ "w" [.measure Layout.len] (.path ⟨.binding "a", [.measure Layout.cap]⟩) rfl rfl (by decide +kernel)
    rfl rfl rfl (by decide +kernel) (.row (ent .writes "w" [.measure "len"]) (by decide +kernel)) rfl
    (by
      intro y paths given
      by_cases hv : y = "v"
      · subst hv
        cases given
        decide +kernel
      · by_cases hw : y = "w"
        · subst hw
          cases given
          decide +kernel
        · have none_ : twiceFn.boundary.argument callsDirect.args y = none := by
            simp [Boundary.argument, twiceFn, bnd, refP, List.findIdx?_cons, Ne.symm hv, Ne.symm hw]
          rw [none_] at given
          cases given)
    (by decide +kernel) (by decide +kernel)
  have at_ : ((reading otherWord).states "main" 1).resolve (chosen "w") = some (.path ⟨.binding "a", []⟩) := by
    decide +kernel
  cases Option.some.inj (first.symm.trans at_)
  cases (congrArg (fun l : Loc FTy => l.known.steps) second : [StepR.measure Layout.cap] = [] ++ us)
  rcases shapes.1 with same | same
  · exact absurd same (by decide +kernel)
  · exact absurd same.2 (by decide +kernel)

/-- A function whose row reads one field of its parameter. -/
def reader : Prog FTy Clause :=
  [{ name := "f", boundary := bnd [refP "v"] [ent .reads "v" [.field "left"]],
     body := some (inOrder [.other, .ret []]) }]

/-- A path with another field in place of each it names. -/
def otherField (p : CodePath) : CodePath :=
  { p with steps := p.steps.map fun | .field _ => .field "right" | s => s }

/-- A reading that resolves the function's cover to that field at its first node
and to another field after it. -/
def drifting : Realization FTy Pt :=
  { usual with states := fun fn i =>
      { usual.states fn i with resolve := fun p => if i == 0 then exact p else exact (otherField p) } }

example : PathsResolveByStep reader usual := resolves (by decide +kernel) (by decide +kernel) (by decide +kernel) _

example : ¬ PathsResolveByStep reader drifting := by
  intro h
  obtain ⟨ts, first, each⟩ := h.own "f" _ (inOrder [.other, .ret []]) 0 false (par "v" [.field "left"]) "v"
    (.path ⟨.refParam "v", [.field (nameIx "left")]⟩) rfl rfl (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel)
  obtain ⟨us, second, same⟩ := each 1 (by decide +kernel)
  have at_ : (drifting.states "f" 1).resolve (par "v" [.field "left"]) =
      some (.path ⟨.refParam "v", [.field (nameIx "right")]⟩) := by decide +kernel
  have one : [StepR.field (nameIx "left")] = ts := congrArg (fun l : Loc FTy => l.known.steps) first
  have two : us = [StepR.field (nameIx "right")] :=
    congrArg (fun l : Loc FTy => l.known.steps) (Option.some.inj (second.symm.trans at_))
  subst one two
  have same : [StepR.field (nameIx "left")].map StepR.shape =
    ([StepR.field (nameIx "right")].map StepR.shape : List (StepR FTy)) := same
  exact absurd same (by decide +kernel)

/-- A reading whose table of cells is another at a function's second node. -/
def twoTables : Realization FTy Pt :=
  { usual with states := fun fn i =>
      { usual.states fn i with tc := if i == 0 then callCells else { callCells with word := .record } } }

example (prog : Prog FTy Clause) : ¬ PathsResolveByStep prog twoTables := by
  intro h
  have same : FTy.u64 = FTy.record := congrArg TypeCells.word (h.cells "f" 0 "f" 1)
  cases same

/-! ## The run, machine by machine -/

def runFrom (c : Script) : Nat → Machine Pt → List (Machine Pt)
  | 0, m => [m]
  | n + 1, m => m :: ((stepBy c {} m []).map (runFrom c n)).getD []

def run (c : Script) : List (Machine Pt) := runFrom c 40 (Machine.start c)

def top (m : Machine Pt) : Option (Frame Pt) := do
  let st ← m.strand? []
  guard (m.ended.isNone && st.pending.isEmpty)
  st.frames.head?

/-- A step that begins an activation: the machine before it and its frame, the
machine after, the activation and the number of the machine after. -/
structure Begun where
  before : Machine Pt
  frame : Frame Pt
  after : Machine Pt
  act : ActId
  number : Nat

def begun (ms : List (Machine Pt)) : List Begun :=
  (List.range ms.length).filterMap fun j => do
    let before ← ms[j]?
    let after ← ms[j + 1]?
    let frame ← top before
    let next ← (after.strand? []).bind (·.frames.head?)
    guard (before.strands.all fun y => y.frames.all fun h => h.act != next.act)
    return { before, frame, after, act := next.act, number := j + 1 }

/-- Whether an activation has a frame. -/
def hasFrame (m : Machine Pt) (act : ActId) : Bool := m.strands.any fun y => y.frames.any fun h => h.act == act

/-- The activations a chain of the steps `bs` begins from `act`, itself first
(`BegunFrom`). The first number bounds the chain. -/
def descends (bs : List Begun) : Nat → ActId → List ActId
  | 0, act => [act]
  | n + 1, act => act :: (bs.filter (·.frame.act == act)).flatMap fun b => descends bs n b.act

/-- `InUse`: the activation, or one begun from it, has a frame. -/
def inUse (bs : List Begun) (m : Machine Pt) (act : ActId) : Bool := (descends bs bs.length act).any (hasFrame m)

/-- `Sel.IsPrefix`, decided. -/
def begins : Sel → Sel → Bool
  | .one p, .one q => p == q
  | .elems p xs, .elems q ys => p == q && xs.isPrefixOf ys && (!p.keyed || xs == ys)
  | _, _ => false

/-- `RPlace.Stands`, decided: what a place that meets its conditions selects. -/
def standing (now : Store) (act : ActId) (p : RPlace FTy) : Option Sel :=
  if p.heldAt callCells (fun _ => 3) now act then concretize callCells (fun _ => 3) now act p else none

section
variable (prog : Prog FTy Clause) (r : Realization FTy Pt) (ms : List (Machine Pt))

/-- What is decided of the activation a step began, with the call's place and
its callee's boundary. -/
def ofCall (b : Begun) (f : String → Nat → CallSite → Boundary FTy Clause → Bool) : Bool :=
  (do let (gn, k) ← r.site b.frame.point
      let g ← prog.fn? gn
      let body ← g.body
      let site ← (body.node k).callSite?
      let callee ← boundaryOf prog site.callee
      return f gn k site callee).getD false

/-- `PassedPathsStandAt`: each argument is one path here, the one `PassedPaths`
names. -/
def passed : Bool :=
  (begun ms).all fun b => ofCall prog r b fun gn k site callee =>
    callee.refParams.all fun x => match callee.argument site.args x with
      | some (.ref [a]) => r.standsAt b.before b.frame gn k a &&
          (r.selectedAt b.before b.frame gn k a).any fun u' =>
            (rootSel b.after.store b.act (.refParam x)).any fun u => begins u u'
      | _ => false

/-- `ActivationKeepsArguments` of the activation of `b` at machine `m`, at each
machine from its beginning to number `last` at which it runs. -/
def keeps (b : Begun) (m : Machine Pt) (last : Nat) : Bool :=
  ofCall prog r b fun gn k site callee =>
    let now := b.before.store.recall m.store b.frame.act
    let o := r.states gn k
    let val := r.val b.before b.frame
    heldWellFormed now b.frame.act &&
    (List.range (last + 1)).all fun j => (ms[j]?).all fun n => j < b.number || !(top n).any (·.act == b.act) ||
      (comparedCovers callee).all fun (_, cv) => match cv.root with
        | .refParam x => (rootSel n.store b.act (.refParam x)).all fun u =>
            (match callee.argument site.args x with
             | some (.ref [a]) =>
               (u.places ++ (u.base?.map RunBase.toPlace).toList).all (fun p =>
                 !n.store.recalls m.store b.act p.root && !b.before.store.recalls m.store b.frame.act p.root) &&
               (o.resolve a).any fun l =>
                 l.heldAt o.tc val now b.frame.act (fun _ => none) &&
                   l.targetHeld o.tc val now b.frame.act (fun _ => none) &&
                   (l.select o.tc val now b.frame.act (fun _ => none)).any (begins u)
             | _ => false)
        | _ => true

/-- `ArgumentsStillSelectAt` at every machine of the run. -/
def argumentsKept : Bool :=
  let bs := begun ms
  (List.range ms.length).all fun j => (ms[j]?).all fun m => bs.all fun b =>
    j < b.number || !inUse bs m b.act || keeps prog r ms b m j

/-- `CoverPositionsKeptAt`, of the rows' positions. -/
def positionsKept : Bool :=
  (begun ms).all fun b => ofCall prog r b fun gn k site callee =>
    (ms.drop b.number).all fun n => (top n).all fun fr => fr.act != b.act ||
      (r.site fr.point).any fun (fn, i) => callee.row.all fun e => match callee.argument site.args e.root with
        | some (.ref [a]) =>
          (do let .path own ← (r.states fn i).resolve ⟨.refParam e.root, e.steps⟩ | none
              let .path at_ ← (r.states gn k).resolve
                { a with steps := a.steps ++ e.steps.map (substStep callee site.args) } | none
              return own.steps.map (fun (s : StepR FTy) => s.syms.map (r.val n fr)) ==
                (at_.steps.drop a.steps.length).map fun (s : StepR FTy) => s.syms.map (r.val b.before b.frame)).getD false
        | _ => false

/-- `Sel.Outside`: what `x` selects lies nowhere below `w`, and is no range of
its elements. -/
def outside (w : Place) (x : Sel) : Bool :=
  (!w.covers x.storage || w == x.storage) && x.base?.all fun b => b.toPlace != w

/-- `CoversApart` of the running frame, its four clauses. -/
def coversApart (m : Machine Pt) : Bool :=
  (top m).all fun fr => (r.site fr.point).any fun (fn, i) => (boundaryOf prog fn).any fun self =>
    let covers := (comparedCovers self).filterMap fun (w, c) => match (r.states fn i).resolve c with
      | some (.path p) => some (w, p)
      | _ => none
    (covers.all fun (w, p) => covers.all fun (w', q) => p.root == q.root || !(w || w') ||
      ((standing m.store fr.act q).all fun y =>
        ((standing m.store fr.act p).all fun x =>
          (x.reach.all fun a => y.reach.all fun b => !a.overlaps b) &&
            (x.reach.all fun a => y.base?.all fun b => !a.covers b) &&
            y.reach.all fun a => x.base?.all fun b => !a.covers b) &&
        (List.range (p.steps.length + 1)).all fun n => (standing m.store fr.act (p.take n)).all fun z =>
          !y.holds z.storage) &&
      match q.steps.getLast? with
      | some (.part _ part) => !part.holdsLast ||
        ((standing m.store fr.act (q.take (q.steps.length - 1))).all fun z => z.base?.isSome ||
          (List.range (p.steps.length + 1)).all fun n => (p.steps.take n).any StepR.isNamed ||
            (standing m.store fr.act (p.take n)).all (outside z.storage))
      | _ => true) &&
    self.row.all fun e => e.cat != .writes || (rootSel m.store fr.act (.refParam e.root)).all fun u =>
      (u.places ++ (u.base?.map RunBase.toPlace).toList).all fun p => match p.root with
        | .constant _ => false
        | _ => true

end

/-- Every reference the run's store holds is well formed for each frame
(`FramesHoldReferencesAt`). -/
def referencesHeld (ms : List (Machine Pt)) : Bool :=
  ms.all fun m => m.strands.all fun y => y.frames.all fun h => heldWellFormed m.store h.act

-- Both runs reach the entry's return.
#guard ((run (direct)).getLast?).any (·.ended.isSome)
#guard ((run through).getLast?).any (·.ended.isSome)
#guard (begun (run (direct))).length == 3
#guard (begun (run through)).length == 4

#guard passed (program callsDirect) usual (run (direct))
#guard passed (program callsThrough) usual (run through)
#guard argumentsKept (program callsDirect) usual (run (direct))
#guard argumentsKept (program callsThrough) usual (run through)
#guard positionsKept (program callsDirect) usual (run (direct))
#guard positionsKept (program callsThrough) usual (run through)
#guard referencesHeld (run (direct))
#guard referencesHeld (run through)
#guard (run (direct)).all (coversApart (program callsDirect) usual)
#guard (run through).all (coversApart (program callsThrough) usual)

/-! ### A caller that ended by a self-tail transfer -/

#guard ((run (tailing)).getLast?).any (·.ended.isSome)
#guard (begun (run (tailing))).map (·.frame.point) == [(0, 1), (1, 0), (1, 2), (1, 0)]
#guard passed tailingProgram usual (run (tailing))
#guard argumentsKept tailingProgram usual (run (tailing))
#guard positionsKept tailingProgram usual (run (tailing))
#guard referencesHeld (run (tailing))
#guard (run (tailing)).all (coversApart tailingProgram usual)

/-- At the last activation's read of `v`, of the activation begun from `point`:
whether it has a frame, whether it is in use, whether the store still holds the
references of the one that began it, and whether its arguments are kept. -/
def afterTransfer (takes : Bool) (point : Pt) : Option (Bool × Bool × Bool × Bool) := do
  let ms := run (tailing takes)
  let j ← ms.findIdx? fun m => (top m).any (·.point == (1, 3))
  let m ← ms[j]?
  let b ← (begun ms).find? (·.frame.point == point)
  return (hasFrame m b.act, inUse (begun ms) m b.act, m.store.holdsReference (.binding b.frame.act (entryName "v")),
    keeps tailingProgram usual ms b m j)

-- The first activation has ended and is in use through the one it began.
#guard afterTransfer false (0, 1) == some (false, true, false, true)
-- The one the transfer began: its caller's references are gone from the store,
-- and its paths are read with them as they were at the transfer.
#guard afterTransfer false (1, 2) == some (true, true, false, true)
-- Where the last activation takes the elements away, the path `a[i]` that
-- `main` passed is past the window's length, though the activation it was passed
-- to has ended: only its use through the transfer shows it. The transfer's path
-- is the parameter `v`, which has no subscript to be past a length.
#guard afterTransfer true (0, 1) == some (false, true, false, false)
#guard afterTransfer true (1, 2) == some (true, true, false, true)
#guard !argumentsKept tailingProgram usual (run (tailing true))

/-! ### The slot the second append writes -/

/-- The machine at the second append, `f` at its node 1. -/
def atSecond (c : Script) : Option (Machine Pt) := (run c).find? fun m => (top m).any (·.point == (1, 1))

/-- The places of `f`'s cover `w.next` at the second append. -/
def appendedAt (c : Script) : Option (List Place) := do
  let m ← atSecond c
  let fr ← top m
  return usual.placesAt m fr "f" 1 (par "w" [.part .next])

/-- And those of the path the call substituted for it, at the call. -/
def comparedAt (c : Script) (point : Pt) (fn : String) (a : CodePath) : Option (List Place) := do
  let m ← (run c).find? fun m => (top m).any (·.point == point)
  let g ← top m
  return usual.placesAt m g fn point.2 a

def slot (n : Nat) : Place := (v ([], 0) "a").below [Layout.slots, n]

#guard comparedAt (direct) (0, 1) "main" (loc "a" [.part .next]) == some [slot 4]
#guard appendedAt (direct) == some [slot 5]
#guard comparedAt through (3, 0) "mid" (par "x" [.part .next]) == some [slot 4]
#guard appendedAt through == some [slot 5]

/-! ### Where the premises fail -/

/-- Whether the arguments of the call from `point` are kept at the machine at
which `main` returns, after it took three elements back. -/
def keptAtReturn (c : Script) (prog : Prog FTy Clause) (point : Pt) : Option (Bool × Bool) := do
  let ms := run c
  let j ← ms.findIdx? fun m => (top m).any (·.point == (0, 3))
  let m ← ms[j]?
  let b ← (begun ms).find? (·.frame.point == point)
  return (inUse (begun ms) m b.act, keeps prog usual ms b m j)

-- `f` has ended, and `a[3]` with it: `InUse` is needed.
#guard keptAtReturn (direct) (program callsDirect) (0, 1) == some (false, false)
#guard keptAtReturn through (program callsThrough) (3, 0) == some (false, false)

-- A parameter that refers to another window at a later machine.
#guard !argumentsKept (program callsDirect) usual (run (direct true))

-- A position of `mid`'s row that has another value in `mid` than at the call.
#guard !positionsKept (program callsThrough) (reading exact fun fr => if fr.point.1 == 3 then 2 else 3) (run through)

-- A write of the whole window is not apart from the element.
#guard !(run (direct)).all (coversApart
  ((program callsDirect).map fun f => if f.name == "f" then
    { f with boundary := bnd [refP "v", refP "w"] [ent .reads "v" [], ent .writes "w" []] } else f) usual)

/-! ## The call that starts an execution

The same call of `f` as the one that starts an execution: its caller holds the
window, and `f`'s activation begins with `v` at the element and `w` at the
window. The machine's start has no caller here, so the stores are written
out: at the start, and after `f` has appended twice. -/

namespace Entry

def caller : ActId := ([], 0)
def entered : ActId := ([], 1)

def storeOf (n : Nat) : Store where
  roots := [(.binding caller "a", windowOf n), (.binding entered (entryName "v"), .ref (slot 3)),
    (.binding entered (entryName "w"), .ref (v caller "a"))]
  acts := [entered, caller]

/-- The call, whose caller proved `i` below the window's length. -/
def call : EntryCall FTy where
  site := callsDirect
  state := { usual.states "main" 1 with pr := fun q => q == .ltLen (symIx "i") ⟨.binding "a", []⟩ }
  val := fun _ => 3
  act := caller
  passed := chosen

theorem parameters {w : Bool} {cv : CodePath} {x : String} (mem : (w, cv) ∈ comparedCovers twiceFn.boundary)
    (root : cv.root = .refParam x) : x = "v" ∨ x = "w" := by
  have all : ∀ c ∈ comparedCovers twiceFn.boundary, c.2.root = .refParam "v" ∨ c.2.root = .refParam "w" := by
    decide +kernel
  rcases all _ mem with h | h
  · exact .inl (SRoot.refParam.inj (root.symm.trans h))
  · exact .inr (SRoot.refParam.inj (root.symm.trans h))

theorem one_miss {q : Place} {ok : Root → Prop} (h : ok q.root) : (Sel.one q).RootsIn ok :=
  ⟨fun p hp => by cases List.mem_singleton.mp hp; exact h, fun b hb => by cases hb⟩

/-- Whether a selection is one place. -/
def isOne : Option Sel → Place → Bool
  | some (.one p), q => p == q
  | _, _ => false

theorem one_of {o : Option Sel} {q : Place} (h : isOne o q = true) : o = some (.one q) := by
  unfold isOne at h
  split at h
  · exact congrArg (fun p => some (Sel.one p)) (eq_of_beq h)
  · cases h

theorem element_passed : rootSel (storeOf 4) entered (.refParam "v") = some (.one (slot 3)) :=
  one_of (by decide +kernel)

theorem window_passed : rootSel (storeOf 4) entered (.refParam "w") = some (.one (v caller "a")) :=
  one_of (by decide +kernel)

/-- The two paths still select what was passed after the callee appended
twice. -/
theorem selects {ok : String → Prop} {n : Nat} (h : n = 4 ∨ n = 6) :
    call.Selects ok twiceFn.boundary (storeOf 4) entered (storeOf n) := by
  rcases h with rfl | rfl <;> refine ⟨by decide +kernel, fun w cv x u mem root hu => ?_⟩ <;>
    rcases parameters mem root with rfl | rfl
  · cases hu.symm.trans element_passed
    exact ⟨⟨[chosen "v"], by decide +kernel⟩, one_miss (by decide +kernel), fun _ => ⟨_, .one (slot 3),
      exact_of (p := chosen "v") (by decide +kernel), by decide +kernel, by decide +kernel,
      one_of (by decide +kernel), Sel.IsPrefix.refl _⟩⟩
  · cases hu.symm.trans window_passed
    exact ⟨⟨[chosen "w"], by decide +kernel⟩, one_miss (by decide +kernel), fun _ => ⟨_, .one (v caller "a"),
      exact_of (p := chosen "w") (by decide +kernel), by decide +kernel, by decide +kernel,
      one_of (by decide +kernel), Sel.IsPrefix.refl _⟩⟩
  · cases hu.symm.trans element_passed
    exact ⟨⟨[chosen "v"], by decide +kernel⟩, one_miss (by decide +kernel), fun _ => ⟨_, .one (slot 3),
      exact_of (p := chosen "v") (by decide +kernel), by decide +kernel, by decide +kernel,
      one_of (by decide +kernel), Sel.IsPrefix.refl _⟩⟩
  · cases hu.symm.trans window_passed
    exact ⟨⟨[chosen "w"], by decide +kernel⟩, one_miss (by decide +kernel), fun _ => ⟨_, .one (v caller "a"),
      exact_of (p := chosen "w") (by decide +kernel), by decide +kernel, by decide +kernel,
      one_of (by decide +kernel), Sel.IsPrefix.refl _⟩⟩

theorem positions : ∀ e ∈ twiceFn.boundary.row,
    (e.steps.map placed).map (fun s => s.syms.map fun _ => (3 : Nat)) =
      ((e.steps.map (substStep twiceFn.boundary callsDirect.args)).map placed).map fun s =>
        s.syms.map fun _ => (3 : Nat) := by
  decide +kernel

/-- PROG-3's start of `f` is this call. -/
theorem made : call.Made twiceFn.boundary (usual.states "f" 0) (fun _ => 3) (storeOf 4) entered where
  unopened := rfl
  judged := Option.isNone_iff_eq_none.mp (by decide +kernel)
  answers q yes := by
    cases eq_of_beq (show (q == .ltLen (symIx "i") ⟨.binding "a", []⟩) = true from yes)
    decide +kernel
  chosen y paths given := by
    by_cases hv : y = "v"
    · subst hv
      cases given
      decide +kernel
    · by_cases hw : y = "w"
      · subst hw
        cases given
        decide +kernel
      · have none_ : twiceFn.boundary.argument callsDirect.args y = none := by
          simp [Boundary.argument, twiceFn, bnd, refP, List.findIdx?_cons, Ne.symm hv, Ne.symm hw]
        cases none_.symm.trans given
  selects := selects (.inl rfl)
  owned y := .inl ⟨"a", by
    show (chosen y).root = .binding "a"
    unfold chosen
    split <;> rfl⟩
  plain y l h := by
    rw [(exact_some h).2]
    show PlainSteps ((chosen y).steps.map placed)
    unfold chosen
    split
    · intro t mem
      cases List.mem_singleton.mp mem
      rfl
    · exact fun t mem => by cases mem
  cells := rfl
  rooted a l h := by
    rw [(exact_some h).2]
    rfl
  steps w cv q x ts l' compared _ root res hq := by
    cases compared with
    | row e mem =>
      cases root
      have eq : ts = e.steps.map placed := steps_of res
      have no : ((chosen e.root).steps ++ e.steps.map (substStep twiceFn.boundary callsDirect.args)).any
          RStep.isBelow = false := (exact_some hq).1
      have at_ : l' = .path ⟨(chosen e.root).root,
          ((chosen e.root).steps ++ e.steps.map (substStep twiceFn.boundary callsDirect.args)).map placed⟩ :=
        (exact_some hq).2
      have nd := no_deref (exact_some res).1
      rw [List.any_append, Bool.or_eq_false_iff] at no
      subst eq
      refine ⟨fun m => ?_, _, (e.steps.map (substStep twiceFn.boundary callsDirect.args)).map placed,
        exact_of no.1, ?_, CallProof.from_shapes (subst_shapes _ _ _) _, positions e mem⟩
      · cases (List.contains_iff_mem.mpr m).symm.trans nd
      · have passed : call.passed e.root = chosen e.root := rfl
        rw [at_]
        simp [passed, Loc.extend, RPlace.extend]
    | read rd _ mem _ _ => exact absurd mem (no_contract_read rd)

/-- So what `f`'s row names is apart once it has appended twice. -/
example (lawful : LawfulCells callCells) :
    CoversApart (fun _ => True) twiceFn.boundary (usual.states "f" 0) (fun _ => 3) ((storeOf 4).recall (storeOf 6) entered) entered :=
  CallProof.entry_apart made lawful (selects (.inr rfl)) fun _ _ => trivial

-- A start that passes a range of the window, an empty one included, beside
-- the window, for a row that writes the window, is no call EFF-5 accepts.
#guard (eff5Check (call.state.withRow (Boundary.outside : Boundary FTy Clause))
  (bnd [refP "v", refP "w"] [ent .reads "v" [], ent .writes "w" []])
  { callee := "f", args := [.ref [loc "a" [.range "i" "i"]], .ref [loc "a"]] }).isSome

-- Nor is one that passes an element beside the window for a row that takes
-- the window's last element.
#guard (eff5Check (call.state.withRow (Boundary.outside : Boundary FTy Clause))
  (bnd [refP "v", refP "w"] [ent .reads "v" [], ent .writes "w" [.part .last]]) callsDirect).isSome

end Entry

end ArgumentPathCases
