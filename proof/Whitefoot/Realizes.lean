import Whitefoot.Release

/-!
# Code that realizes a checked program

The statements of this part speak of any code of the machine that realizes
an accepted program: each step at a point of a function's node makes exactly
the accesses the node's events make, at the machine's places its static
locations select, in order, and ends with the control the node's events give:
the releases `edgeReleases` derives on each edge that leaves scopes, with the
walk of each released place's type, a call that starts its callee's entry,
and a creation that carries its state type's walk. The code the construct
table produces (part L2) is such code; this file defines the relation, not a
translation into code.
-/

namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-- One access a node's step makes: its kind and the locations its place may
be. -/
structure SAccess (Ty : Type) where
  kind : AccessKind
  locs : List (Loc Ty)

/-- The location of a binding's whole value. -/
def bindingLoc (x : String) : Loc Ty := .path ⟨.binding x, []⟩

/-- A read of the binding a captured symbol is taken from. -/
def symRead (b : Body Ty) (i : Sym) : List (SAccess Ty) :=
  match b.syms.find? (·.1 == i) with
  | some (_, x) => [⟨.read, [bindingLoc x]⟩]
  | none => []

/-- Whether a location selects a range's elements rather than one place. -/
def Loc.elems (l : Loc Ty) : Bool :=
  let last :=
    match l with
    | .path p => p.steps.getLast?
    | .cover a _ suf => (a.steps ++ suf).getLast?
  match last with
  | some (.range ..) | some (.page ..) | some (.segAll _) | some (.segment ..) => true
  | _ => false

/-- A read of a descriptor word of the storage the locations select. -/
def wordRead (ls : List (Loc Ty)) (w : Nat) : SAccess Ty := ⟨.read, ls.map (·.extend [.measure w])⟩

/-- The reads resolving a written place makes, in order: the reference
variable it reads through or the handle binding whose object's state it
reaches, then, step by step, the binding each captured symbol is read from,
and the descriptor words a subscript, range, page or part step reads from the
storage before it. -/
def resolveAccesses (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : List (SAccess Ty) :=
  let head : List (SAccess Ty) :=
    match holderOf c p, p.root with
    | some r, _ => [⟨.read, [bindingLoc r]⟩]
    | none, .state h => [⟨.read, [bindingLoc h]⟩]
    | none, _ => []
  let (d, written) := writtenSteps c p
  head ++ (List.range written.length).flatMap fun n =>
    let pre := resolve st (p.take (d + n))
    let one := !pre.any Loc.elems
    let reads := fun (t : Ty) =>
      if one && (c.tc.subscript t).reads then [wordRead pre Layout.head, wordRead pre Layout.cap] else []
    match written[n]? with
    | some (.index t i) => symRead c.body i ++ reads t
    | some (.range t lo hi) => symRead c.body lo ++ symRead c.body hi ++ reads t
    | some (.page t k) => symRead c.body k ++ [wordRead pre Layout.len] ++ reads t
    | some (.part _ _) => [wordRead pre Layout.len, wordRead pre Layout.head, wordRead pre Layout.cap]
    | _ => []

/-- The accesses of an operand: its resolution, then a read of a bare place
or a consumption. -/
def leafAccesses (c : Ctx Ty) (st : AState Ty) : Leaf Ty → List (SAccess Ty)
  | .lit _ => []
  | .use p .bare => resolveAccesses c st p ++ [⟨.read, resolve st p⟩]
  | .use p .move => resolveAccesses c st p ++ [⟨.consume, resolve st p⟩]

/-- The temporary a node's step puts a value in that its control releases. -/
def tempName (kind : String) (i : Nat) : String := s!"${kind}{i}"

/-- The proper parts a consumption of an own-rooted place leaves, with their
types, and the owner's remaining node last: the owner ceases to exist and
each of its other owned parts takes its derived release [WIN-3], before the
value that holds it [STOR-3]. -/
def siblingReleases (c : Ctx Ty) (p : RPlace Ty) : List (Loc Ty × Ty) :=
  match ownRoot c p, p.root with
  | some x, .binding _ =>
    if p.steps.isEmpty then [] else
    match c.body.decl? x with
    | some (t, _) =>
      let rec go : Ty → List (StepR Ty) → List (StepR Ty) → List (Loc Ty × Ty)
        | _, _, [] => []
        | u, pre, s :: rest =>
          let sib : List (Loc Ty × Ty) :=
            match s with
            | .field i =>
              (List.range (c.tc.fields u).length).filterMap fun k =>
                if k == i then none else ((c.tc.fields u)[k]?).map fun w => (.path ⟨.binding x, pre ++ [.field k]⟩, w)
            | .payload v i =>
              let fs := ((c.tc.variants u)[v]?).getD []
              (List.range fs.length).filterMap fun k =>
                if k == i then none else (fs[k]?).map fun w => (.path ⟨.binding x, pre ++ [.payload v k]⟩, w)
            | _ => []
          match stepTy c.tc u s with
          | some w => sib ++ go w (pre ++ [s]) rest
          | none => sib
      go t [] p.steps ++ [(bindingLoc x, t)]
    | none => []
  | _, _ => []

/-- The parts the owner of a consumed operand leaves [WIN-3]. -/
def leafSiblings (c : Ctx Ty) : Leaf Ty → List (Loc Ty × Ty)
  | .use p .move => siblingReleases c p
  | _ => []

/-- The releases a node's step owes besides an edge's: the parts a
consumption out of a field leaves, wherever the consumed operand is written,
an initializer, an assignment's right-hand side, an argument, a returned or
shared value, or a selection's or destructuring's operand [WIN-3]; the
displaced old value of an assignment [WIN-4]; and the fields a consuming
arm's or destructuring's `..` covers [OWN-13]; each with its type. -/
def evTempReleases (c : Ctx Ty) (st : AState Ty) : Ev Ty → List (Loc Ty × Ty)
  | .init _ s => s.leaves.flatMap (leafSiblings c)
  | .assign p s =>
    let st' := (useLeaves c st s.leaves).1
    let parts := s.leaves.flatMap (leafSiblings c)
    match targetJudgment c st' p, c.body.placeTy c.tc p with
    | .displaces, some t => parts ++ [(bindingLoc (tempName "old" 0), t)]
    | _, _ => parts
  | .select l v _ cov =>
    let covered : List (Loc Ty × Ty) :=
      if l.consumes then
        let fs := ((leafTy c l).bind fun t => (c.tc.variants t)[v]?).getD []
        cov.filterMap fun i => (fs[i]?).map fun t => (bindingLoc (tempName "cov" i), t)
      else []
    leafSiblings c l ++ covered
  | .destructure l _ cov =>
    let covered : List (Loc Ty × Ty) :=
      if l.consumes then
        let fs := ((leafTy c l).map c.tc.fields).getD []
        cov.filterMap fun i => (fs[i]?).map fun t => (bindingLoc (tempName "cov" i), t)
      else []
    leafSiblings c l ++ covered
  | .call _ args _ _ _ => args.flatMap fun
    | .own l => leafSiblings c l
    | .ref _ => []
  | .ret s _ => ((s.map Src.leaves).getD []).flatMap (leafSiblings c)
  | .share _ s _ => s.leaves.flatMap (leafSiblings c)
  | .update _ _ args _ => args.flatMap fun
    | .own l => leafSiblings c l
    | .ref _ => []
  | _ => []

/-- Whether an atomic update's first argument consumes its target: it does
unless the target's type has copy, when the spelling reads it [OP-12,
OWN-16]. -/
def targetConsumed (c : Ctx Ty) (p : RPlace Ty) : Bool :=
  !((c.body.placeTy c.tc p).map c.tc.copy).getD false

/-- The accesses of one event, in the order its step makes them. An
assignment over a live owned place reads the old value into a temporary and
writes the new one over it, so the place never holds no value and a reference
to it stays valid [REF-2]; the node's control releases the temporary. An
atomic update's first argument consumes or reads its target, as its spelling
does, then the other arguments are evaluated; the callee's return writes its
result to the target [OP-12]. A self transfer moves each argument temporary
into its parameter, and a reference also into the binding that keeps the
target the next activation is passed (`entryName`). -/
def evAccesses (c : Ctx Ty) (st : AState Ty) : Ev Ty → List (SAccess Ty)
  | .init x s => s.leaves.flatMap (leafAccesses c st) ++ [⟨.write, [bindingLoc x]⟩]
  | .assign p s =>
    let st' := (useLeaves c st s.leaves).1
    let old : List (SAccess Ty) :=
      match targetJudgment c st' p with
      | .displaces => [⟨.read, resolve st' p⟩, ⟨.write, [bindingLoc (tempName "old" 0)]⟩]
      | _ => []
    s.leaves.flatMap (leafAccesses c st) ++ resolveAccesses c st' p ++ old ++ [⟨.write, resolve st' p⟩]
  | .update p _ args _ =>
    resolveAccesses c st p ++ [⟨if targetConsumed c p then .consume else .read, resolve st p⟩] ++
      args.flatMap fun
        | .own l => leafAccesses c st l
        | .ref q => resolveAccesses c st q
  | .swap p q =>
    resolveAccesses c st p ++ resolveAccesses c st q ++
      [⟨.read, resolve st p⟩, ⟨.read, resolve st q⟩, ⟨.write, resolve st p⟩, ⟨.write, resolve st q⟩]
  | .read p => resolveAccesses c st p ++ [⟨.read, resolve st p⟩]
  | .formRef r p => resolveAccesses c st p ++ [⟨.write, [bindingLoc r]⟩]
  | .formRange r b lo hi =>
    match c.body.placeTy c.tc b with
    | some t => resolveAccesses c st (b.extend [.range t lo hi]) ++ [⟨.write, [bindingLoc r]⟩]
    | none => []
  | .test p _ => resolveAccesses c st p ++ [⟨.read, resolve st p⟩]
  | .branch p => resolveAccesses c st p ++ [⟨.read, resolve st p⟩]
  | .selectRef p _ bs => resolveAccesses c st p ++ bs.map fun (x, _) => ⟨.write, [bindingLoc x]⟩
  | .select l _ bs cov =>
    leafAccesses c st l ++ bs.map (fun (x, _) => ⟨.write, [bindingLoc x]⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (tempName "cov" i)]⟩ else [])
  | .destructure l bs cov =>
    leafAccesses c st l ++ bs.map (fun (x, _) => ⟨.write, [bindingLoc x]⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (tempName "cov" i)]⟩ else [])
  | .call _ args _ _ tail =>
    (args.flatMap fun
      | .own l => leafAccesses c st l
      | .ref p => resolveAccesses c st p) ++
    (if tail then (List.range args.length).map fun i => ⟨.write, [bindingLoc (tempName "arg" i)]⟩ else [])
  | .ret s _ => ((s.map Src.leaves).getD []).flatMap (leafAccesses c st)
  | .storeRef _ _ => []
  | .pop b x =>
    let ls := resolve st b
    let t := c.body.placeTy c.tc b
    resolveAccesses c st b ++
      [wordRead ls Layout.len, wordRead ls Layout.head, wordRead ls Layout.cap,
       ⟨.consume, match t with
         | some t => ls.map (·.extend [.part t .last])
         | none => []⟩,
       ⟨.write, [bindingLoc x]⟩, ⟨.write, ls.map (·.extend [.measure Layout.len])⟩]
  | .share _ s _ => s.leaves.flatMap (leafAccesses c st)
  | .scopeExit _ => []
  | .transfer _ n =>
    (List.range n).flatMap fun i =>
      ⟨.consume, [bindingLoc (tempName "arg" i)]⟩ ::
        match c.body.params[i]? with
        | some (x, _, .ref) => [⟨.write, [bindingLoc x]⟩, ⟨.write, [bindingLoc (entryName x)]⟩]
        | some (x, _, _) => [⟨.write, [bindingLoc x]⟩]
        | none => [⟨.write, []⟩]

/-- The accesses of a node's events, each judged in the state its
predecessors leave. -/
def nodeAccesses (c : Ctx Ty) (st : AState Ty) : List (Ev Ty) → List (SAccess Ty)
  | [] => []
  | e :: es => evAccesses c st e ++ nodeAccesses c (evStep c st e).1 es

/-- The releases a node's step owes, in order: each event's own, then, when
its last event leaves scopes, the edge's (`edgeReleases`), each with its
type; and the bindings that leave scope there. -/
def nodeReleases (c : Ctx Ty) : AState Ty → List (Ev Ty) → List (Loc Ty × Ty) × List String
  | _, [] => ([], [])
  | st, [.scopeExit scopes] =>
    ((edgeReleases c.body st scopes).map fun (x, t) => (bindingLoc x, t), scopes.flatten)
  | st, e :: es =>
    let (rs, ends) := nodeReleases c (evStep c st e).1 es
    (evTempReleases c st e ++ rs, ends)

/-- Whether an event ends its node's step with a control of its own: a scope
exit, a return, a call that is not a self-tail transfer, an atomic update, a
shared object's creation, a transfer, or a branch or variant test choosing
the successor. -/
def Ev.endsStep : Ev Ty → Bool
  | .scopeExit _ | .ret .. | .update .. | .share .. | .transfer .. | .branch _ | .test .. => true
  | .call _ _ _ _ tail => !tail
  | _ => false

/-- The callee and the substituted written paths of an event that calls a
function and resumes after it: a call that is not a self-tail transfer, or an
atomic update. -/
def Ev.callee : Ev Ty → Option (Nat × List (RPlace Ty))
  | .call f _ ws _ false => some (f, ws)
  | .update _ f _ ws => some (f, ws)
  | _ => none

/-- The owned operands of a call's arguments. -/
def ownOperands (args : List (Arg Ty)) : List (Leaf Ty) :=
  args.filterMap fun a =>
    match a with
    | .own l => some l
    | .ref _ => none

/-- The operands an event uses as values. -/
def Ev.operands : Ev Ty → List (Leaf Ty)
  | .init _ s | .assign _ s | .share _ s _ => s.leaves
  | .ret (some s) _ => s.leaves
  | .select l .. | .destructure l .. => [l]
  | .call _ args .. | .update _ _ args _ => ownOperands args
  | _ => []

/-- Whether an operand names a reference variable with no referent step. A
reference variable is not storage [REF-1], so the construct table writes a
use of one as a rebinding (`formRef` through it), a reference argument, a
returned reference or a stored one [REF-3], and never as a value. -/
def namesRefAsValue (c : Ctx Ty) : Leaf Ty → Bool
  | .use p _ =>
    match p.root, p.steps with
    | .binding r, [] => c.body.isRef r
    | _, _ => false
  | .lit _ => false

/-- Whether a node's events can be the accesses and the control of one step
of the machine: an event that ends a step with a control of its own
(`Ev.endsStep`) is the node's last, and a node whose last event ends with a
control other than a scope exit owes no release, since a step releases only
through a scope-exit control. So every release a node owes, a scope exit's
included, is its step's (`nodeReleases`), and the construct table evaluates an
operand whose consumption leaves parts of its owner [WIN-3], or an assignment
that displaces a value [WIN-4], in a node before a return, a call, an update,
a creation, a transfer or a branch. No operand is a reference variable
(`namesRefAsValue`). -/
def nodeFormed (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : Bool :=
  let lastReleases : Bool :=
    match evs.getLast? with
    | some (.scopeExit _) | none => true
    | some e => !e.endsStep || (nodeReleases c st evs).1.isEmpty
  evs.dropLast.all (fun e => !e.endsStep) && lastReleases &&
    evs.all fun e => !(e.operands.any (namesRefAsValue c))

/-- Whether every edge of a body is the structural graph's: a successor is a
later node of the body, and a backedge returns to a node not after its own. -/
def Body.edgesFormed (b : Body Ty) : Bool :=
  (List.range b.nodes.length).all fun j =>
    match b.nodes[j]? with
    | some node =>
      node.succ.all (fun k => decide (j < k) && decide (k < b.nodes.length)) &&
        (match node.back with
         | some h => decide (h ≤ j)
         | none => true)
    | none => true

/-- Whether a written place is one a body's code names: rooted at a binding
the body declares or a constant it names, a referent step only first and only
below a reference variable, and steps below a binding's own storage only
where the binding is own-mode. -/
def Body.placeFormed (b : Body Ty) (p : RPlace Ty) : Bool :=
  match p.root, p.steps with
  | .binding x, [] => (b.decl? x).isSome
  | .binding x, .deref :: rest => b.isRef x && !rest.contains .deref
  | .binding x, steps => b.isOwn x && !steps.contains .deref
  | .constant c, steps => b.consts.any (·.1 == c) && !steps.contains .deref
  | _, _ => false

/-- The place an operand names. -/
def Leaf.place? : Leaf Ty → Option (RPlace Ty)
  | .use p _ => some p
  | .lit _ => none

/-- The place an argument names. -/
def Arg.place? : Arg Ty → Option (RPlace Ty)
  | .ref p => some p
  | .own l => l.place?

/-- Every written place of an event. -/
def Ev.named : Ev Ty → List (RPlace Ty)
  | .init _ s => s.leaves.filterMap Leaf.place?
  | .assign p s => p :: s.leaves.filterMap Leaf.place?
  | .update p _ args ws => p :: ws ++ args.filterMap Arg.place?
  | .swap p q => [p, q]
  | .read p => [p]
  | .formRef _ p => [p]
  | .formRange _ p _ _ => [p]
  | .test p _ => [p]
  | .selectRef p _ _ => [p]
  | .select l _ _ _ => l.place?.toList
  | .destructure l _ _ => l.place?.toList
  | .call _ args ws _ _ => ws ++ args.filterMap Arg.place?
  | .ret s r => ((s.map Src.leaves).getD []).filterMap Leaf.place? ++ r.toList
  | .storeRef _ into => [into]
  | .pop p _ => [p]
  | .share _ s _ => s.leaves.filterMap Leaf.place?
  | .scopeExit _ => []
  | .branch p => [p]
  | .transfer _ _ => []

/-- Whether every written place of every event of a body is formed
(`Body.placeFormed`). -/
def Body.placesFormed (b : Body Ty) : Bool :=
  b.nodes.all fun node => node.evs.all fun e => e.named.all b.placeFormed

/-- The symbols a step holds. -/
def StepR.syms : StepR Ty → List Sym
  | .index _ i | .segment _ i | .page _ i => [i]
  | .range _ lo hi => [lo, hi]
  | _ => []

/-- The symbols a location's steps hold. -/
def Loc.syms : Loc Ty → List Sym
  | .path p => p.steps.flatMap StepR.syms
  | .cover a _ suf => a.steps.flatMap StepR.syms ++ suf.flatMap StepR.syms

/-- The symbols a node's step reads from their bindings: those of the steps
of its events' written places, and a range formation's endpoints, that the
body gives a binding (`Body.syms`). A symbol with no binding is a literal. -/
def Body.captures (b : Body Ty) (node : Node Ty) : List Sym :=
  (node.evs.flatMap fun e =>
    (e.named.flatMap fun p => p.steps.flatMap StepR.syms) ++
      (match e with
       | .formRange _ _ lo hi => [lo, hi]
       | _ => [])).filter fun s => b.syms.any (·.1 == s)

/-- Whether no location of a reference variable a state holds valid holds a
symbol the node's step reads again (`Body.captures`): a symbol in a location
keeps the value its formation read [REF-1]. -/
def capturesFresh (b : Body Ty) (st : AState Ty) (node : Node Ty) : Bool :=
  let caps := b.captures node
  st.holders.all fun h => h.invalid.isSome || h.targets.all fun l => l.syms.all fun s => !caps.contains s

/-- Whether every reached node of every function of a program reads no symbol
again that a valid reference variable's location holds on entry to it
(`capturesFresh`). -/
def programCapturesFresh (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).all fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node => capturesFresh b st node
        | _, _ => true

/-- Whether every reached node of every function of a program is formed
(`nodeFormed`), judged in the state the analysis gives on entry to it. -/
def programFormed (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).all fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node =>
          nodeFormed { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } st node.evs
        | _, _ => true

/-- The places a call's or an update's arguments supply, each with whether
its argument consumes it: an owned argument's place, consumed when written
`move`; a reference argument's target; and an update's target, its first
argument, consumed unless its type has copy (`targetConsumed`). -/
def Ev.argPlaces (c : Ctx Ty) (e : Ev Ty) : List (Bool × RPlace Ty) :=
  let ofArgs := fun (args : List (Arg Ty)) => args.filterMap fun
    | .own (.use q sp) => some (sp == .move, q)
    | .ref q => some (false, q)
    | .own (.lit _) => none
  match e with
  | .call _ args _ _ _ => ofArgs args
  | .update p _ args _ => (targetConsumed c p, p) :: ofArgs args
  | _ => []

/-- Whether every argument of an event that consumes its place is apart, by
the one overlap judgment [OWN-7], from every other argument's place or
target, each resolved in the state before the event. -/
def argumentsApart (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) : Bool :=
  let sel : List (Bool × List (Loc Ty)) := (e.argPlaces c).map fun (k, q) => (k, resolve st q)
  let pairApart := fun (i j : Nat) =>
    match sel[i]?, sel[j]? with
    | some (true, ls), some (_, ms) => ls.all fun l => ms.all fun m => !overlapsLoc c.tc c.proves l m
    | _, _ => true
  (List.range sel.length).all fun i => (List.range sel.length).all fun j => i == j || pairApart i j

/-- Whether the arguments of every call and update of a node's events are
apart (`argumentsApart`). -/
def nodeArgsApart (c : Ctx Ty) : AState Ty → List (Ev Ty) → Bool
  | _, [] => true
  | st, e :: es => argumentsApart c st e && nodeArgsApart c (evStep c st e).1 es

/-- Whether every call and update of every reached node of a program keeps
each argument that consumes its place apart from the places and targets of
its other arguments. It is the part of [EFF-5]'s comparison of a call's
accesses in pairs, a consumption counting as a write [EXEC-3], that a run
needs: an argument consuming a place another argument reads or names leaves
that argument, or the callee through it, a place that holds no value, an
update's target included, whose old value its first argument takes [OP-12].
Part L6 judges EFF-5; here it is a premise of `RealizesProgram`. -/
def programArgsApart (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).all fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node =>
          nodeArgsApart { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } st node.evs
        | _, _ => true

/-- Whether a place's last step forms a range reference [REF-4]: a range, a
page, a segment or the selector `all`. -/
def RPlace.formsRange (p : RPlace Ty) : Bool :=
  match p.steps.getLast? with
  | some (.range ..) | some (.page ..) | some (.segment ..) | some (.segAll _) => true
  | _ => false

/-- Whether a reference argument naming the place `p`, of type `tp`, is one a
reference parameter of type `tk` takes: two references agree in kind exactly
when they are of one kind with one referent or element type [TYPE-8], so the
place is of the parameter's type, or the argument forms a range
(`RPlace.formsRange`) of the parameter's element type. -/
def tyAgrees (tc : TypeCells Ty) (p : RPlace Ty) (tp tk : Ty) : Bool :=
  tp == tk || (p.formsRange && (tc.elem tp).isSome && tc.elem tp == tc.elem tk)

/-- Whether a call's arguments are one for each parameter of the callee's
body `cb` from parameter `off` on, each of the parameter's mode, a reference
argument naming a place of a type the parameter takes (`tyAgrees`). -/
def argsTyped (tc : TypeCells Ty) (b cb : Body Ty) (args : List (Arg Ty)) (off : Nat) : Bool :=
  args.length + off == cb.params.length &&
    (List.range args.length).all fun i =>
      match args[i]?, cb.params[i + off]? with
      | some (.ref p), some (_, tk, .ref) =>
        (match b.placeTy tc p with
         | some tp => tyAgrees tc p tp tk
         | none => false)
      | some (.own _), some (_, _, .own) => true
      | _, _ => false

/-- Whether an event of function `fn`, whose body is `b`, is typed as its
callee's signature says: a call's arguments (`argsTyped`), a call's
destination of the callee's result type, a self-tail call and its transfer
naming the function itself, a transfer moving every parameter, an update's
target of the type of the callee's result and first parameter, and a return
of a value wherever the function declares a result. -/
def evTyped (tc : TypeCells Ty) (prog : Program Ty) (fn : Nat) (b : Body Ty) : Ev Ty → Bool
  | .call f args _ dest tail =>
    match prog[f]? with
    | some cb =>
      argsTyped tc b cb args 0 && (!tail || f == fn) &&
        (match dest with
         | some d =>
           (match b.decl? d, cb.result with
            | some (t, .own), some r => t == r
            | _, _ => false)
         | none => true)
    | none => false
  | .update p f args _ =>
    match prog[f]?, b.placeTy tc p with
    | some cb, some tp =>
      cb.result == some tp && ((cb.params[0]?).map (·.2.1)) == some tp && argsTyped tc b cb args 1
    | _, _ => false
  | .ret s _ => b.result.isNone || s.isSome
  | .transfer f n => f == fn && n == b.params.length
  | _ => true

/-- Whether every event of every function of a program is typed as its
callee's signature says (`evTyped`): the part of the typing of calls and
returns [FN-1, FN-6, FN-10, OP-12] a run needs, so that the value a call's
destination receives, and the places a reference parameter selects, are of
the types the callee and the caller declare. Part L6 judges it; here it is a
premise of `RealizesProgram`. -/
def callsTyped (tc : TypeCells Ty) (prog : Program Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | some b => b.nodes.all fun node => node.evs.all (evTyped tc prog fn b)
    | none => true

/-- Whether a location names a place under a reference parameter's target. -/
def Loc.fromRefParam : Loc Ty → Bool
  | .path ⟨.refParam _, _⟩ => true
  | .cover ⟨.refParam _, _⟩ _ _ => true
  | _ => false

/-- Whether `ok` holds of every event of every reached node of every function
of a program, given the function, its body, the node's context and the
analysis's state just before the event. -/
def programEvsAll (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty)
    (ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).all fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node =>
          let c : Ctx Ty := { tc, pr := pr fn, body := b, node := j, counted := countedAt b j }
          (node.evs.foldl (fun (acc : Bool × AState Ty) e => (acc.1 && ok fn b c acc.2 e, (evStep c acc.2 e).1))
            (true, st)).1
        | _, _ => true

/-- Whether every reference argument of every self-tail call of a program
names, in the state before the call, only places under the function's own
reference parameters, never storage its activation owns [FN-10, condition 2]:
the transfer that follows ends that storage. Part L6 judges FN-10; here it is
a premise of `RealizesProgram`. -/
def tailArgsFromParams (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  programEvsAll tc pr prog fun _ _ _ st e =>
    match e with
    | .call _ args _ _ true =>
      args.all fun
        | .ref p => (resolve st p).all Loc.fromRefParam
        | .own _ => true
    | _ => true

/-- The entries of callee `cb`'s effect row at a call whose arguments `args`
are its parameters from `off` on: each with its argument's position, its
kind, and its path substituted with the argument's place [EFF-5]. An owned
parameter has no entry [EFF-1]. -/
def substRow (cb : Body Ty) (args : List (Arg Ty)) (off : Nat) : List (Nat × RowCat × RPlace Ty) :=
  (List.range args.length).flatMap fun (i : Nat) =>
    match (args[i]? : Option (Arg Ty)), cb.params[i + off]? with
    | some (Arg.ref p), some (x, _, _) =>
      (cb.row.filter (·.path.param == x)).map fun e => (i, e.cat, e.path.subst p)
    | _, _ => []

/-- The callee's substituted effect row and the written paths an event that
calls records: a call, a self-tail call included, or an atomic update, whose
arguments are its callee's parameters from the second on, its first being
the target. -/
def Ev.calledRow (prog : Program Ty) : Ev Ty → Option (List (Nat × RowCat × RPlace Ty) × List (RPlace Ty))
  | .call f args ws _ _ => (prog[f]?).map fun cb => (substRow cb args 0, ws)
  | .update _ f args ws => (prog[f]?).map fun cb => (substRow cb args 1, ws)
  | _ => none

/-- Whether a location rooted at a reference parameter lies under an entry of
that parameter in a row, a `writes` entry where `write`: the entry's place is
the location's known prefix of its length, judged one place. A location
rooted elsewhere is no row's. -/
def underRow (tc : TypeCells Ty) (pr : Query Ty → Bool) (row : List RowEntry) (write : Bool) (l : Loc Ty) :
    Bool :=
  match l.root with
  | .refParam x =>
    row.any fun e =>
      let w : RPlace Ty := e.path.place
      e.path.param == x && (!write || e.cat == .writes) && decide (w.steps.length ≤ l.known.steps.length) &&
        judge tc pr w (l.known.take w.steps.length) == .same
  | _ => true

/-- Whether every function's effect row covers what its body reaches through
its reference parameters [EFF-1, EFF-2]: every access a node makes there, a
write or a consumption under a `writes` entry; every entry of a callee's row,
substituted at the call, the callee's `writes` under a `writes` entry; and an
atomic update's target, which its commit writes, under a `writes` entry.
Locations are resolved in the state before each event. Part L6 judges the
rows; here it is a premise of `RealizesProgram`. -/
def rowsCover (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  programEvsAll tc pr prog fun _ b c st e =>
    let under := fun (write : Bool) (l : Loc Ty) => underRow c.tc c.proves b.row write l
    (evAccesses c st e).all (fun acc => acc.locs.all (under (acc.kind != .read))) &&
    (match e.calledRow prog with
     | some (sub, _) => sub.all fun (_, k, p) => (resolve st p).all (under (k == .writes))
     | none => true) &&
    (match e with
     | .update p .. => (resolve st p).all (under true)
     | _ => true)

/-- Whether every call and atomic update records as its written paths
exactly its callee's `writes` entries, substituted at the call [EFF-5]: the
paths the callee may write through its arguments, which the call's judgment
reads in place of the callee's body. Part L6 judges it; here it is a premise
of `RealizesProgram`. -/
def writesFromRows (prog : Program Ty) : Bool :=
  prog.all fun b => b.nodes.all fun node => node.evs.all fun e =>
    match e.calledRow prog with
    | some (sub, ws) =>
      let want := sub.filterMap fun (_, k, p) => if k == .writes then some p else none
      ws.all (want.contains ·) && want.all (ws.contains ·)
    | none => true

/-- Whether every call and atomic update keeps each `writes` entry of its
callee's row apart from every entry of another reference parameter, each
substituted at the call, by the one overlap judgment [OWN-7] in the state
before the event [EFF-5]: a pair with a write is compared, and entries of one
argument are not. Two places rooted at two reference parameters of the caller
are apart where the caller's state answers that they are (`Query.apart`).
Part L6 judges EFF-5; here it is a premise of `RealizesProgram`. -/
def refArgsApart (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  programEvsAll tc pr prog fun _ _ c st e =>
    match e.calledRow prog with
    | some (sub, _) =>
      sub.all fun (i, k, p) => k != .writes || sub.all fun (i', _, q) => i == i' ||
        (resolve st p).all fun l => (resolve st q).all fun m => !overlapsLoc c.tc c.proves l m
    | none => true

/-- The state before a node's last event. -/
def stateBeforeLast (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : AState Ty :=
  evs.dropLast.foldl (fun s e => (evStep c s e).1) st

/-- Whether the machine's accesses of a step are, in order, the node's: of
the same kind, at a place one of the node's locations selects. -/
def accessesMatch (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) :
    List Access → List (SAccess Ty) → Bool
  | [], [] => true
  | a :: as, s :: ss =>
    a.kind == s.kind && s.locs.any (fun l => concretizesB tc val st act l a.place) &&
      accessesMatch tc val st act as ss
  | _, _ => false

/-- Whether the releases a scope exit carries are, in order, the node's: at
a place the node's location selects, each with the walk of the location's
type on the value it holds. -/
def releasesMatch (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) :
    List (Loc Ty × Ty) → List (Place × (Owned → List ObjId)) → Bool
  | [], [] => true
  | (l, t) :: ls, (q, w) :: rs =>
    concretizesB tc val st act l q &&
      (match st.get? q with
       | some (.owned v) => w v == releaseWalk tc t v
       | _ => true) &&
      releasesMatch tc val st act ls rs
  | _, _ => false

/-- The control a node's events end with, going on at a successor of the
node or at the loop head its backedge returns to; a call binds the names
`Body.boundNames` gives, and a return carries a value exactly where its
node's returns one. -/
def controlMatches {P : Type} (c : Ctx Ty) (fn : Nat) (prog : Program Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Valuation) (st0 : AState Ty) (evs : List (Ev Ty)) (store : Store) (act : ActId)
    (ctl : Control P) : Bool :=
  let next := fun (p : P) => match nodeOf p with
    | some (f, k) => f == fn && (((c.body.nodes[c.node]?).map fun nd => nd.succ.contains k || nd.back == some k).getD false)
    | none => false
  let (rels, ends) := nodeReleases c st0 evs
  match ctl with
  | .scopeExit es rs n =>
    es == ends.map (Root.binding act) && releasesMatch c.tc val store act rels rs && next n
  | .call entry args dest resume =>
    let params := fun (f : Nat) => ((prog[f]?).map Body.boundNames).getD []
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.call f _ _ d false) =>
       nodeOf entry == some (f, 0) && args.map (·.1) == params f &&
         dest == d.map (Place.binding act) && next resume
     | some (.update p f _ _) =>
       nodeOf entry == some (f, 0) && args.map (·.1) == params f && next resume &&
         (match dest with
          | some q => (resolve (stateBeforeLast c st0 evs) p).any fun l => concretizesB c.tc val store act l q
          | none => false)
     | _ => false)
  | .ret r =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.ret s _) => r.isSome == s.isSome
     | _ => false)
  | .create .shared w v dest n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.share x _ t) =>
       w v == releaseWalk c.tc t v && fitsTy c.tc t v && dest == Place.binding act x && next n
     | _ => false)
  | .goto n =>
    rels.isEmpty &&
    (match evs.getLast? with
     | some (.transfer f _) => nodeOf n == some (f, 0)
     | _ => next n)
  | _ => false

/-- Whether a reference with targets `ts` and range base `base` is one that a
location selects in a store: the place, or the elements with their base, a
path selects, or places under a cover's anchor. -/
def locHolds (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty)
    (ts : List Place) (base : Option Place) : Bool :=
  match l with
  | .path p =>
    match concretize tc val st act p with
    | some (.one q) => ts == [q] && base.isNone
    | some (.elems b es) => ts == es && base == some b
    | none => false
  | .cover a _ _ =>
    ts.all (concretizesB tc val st act l) &&
      (match base with
       | some b =>
         concretizesB tc val st act l b ||
           (match concretize tc val st act a with
            | some (.elems b' _) => b' == b
            | _ => false)
       | none => true)

/-- The reference variables an event binds. -/
def Ev.boundRefs : Ev Ty → List String
  | .formRef r _ | .formRange r .. => [r]
  | .selectRef _ _ bs => bs.map (·.1)
  | _ => []

/-- The locations of the last of a node's events that binds reference
variable `x`, in the state just after it. -/
def boundTargets (c : Ctx Ty) (x : String) : AState Ty → List (Ev Ty) → Option (List (Loc Ty))
  | _, [] => none
  | st, e :: es =>
    let st' := (evStep c st e).1
    match boundTargets c x st' es with
    | some ls => some ls
    | none => if e.boundRefs.contains x then (st'.holders.find? (·.name == x)).map (·.targets) else none

/-- The first self-tail call among a node's events, with the state before it. -/
def tailCallArgs (c : Ctx Ty) : AState Ty → List (Ev Ty) → Option (AState Ty × List (Arg Ty))
  | _, [] => none
  | st, .call _ args _ _ true :: _ => some (st, args)
  | st, e :: es => tailCallArgs c (evStep c st e).1 es

/-- Whether a reference that a step of activation `act` writes into a whole
root, which its record `refBind r ts base` gives, is one the node gives. It
is a binding of the step's own activation: a reference never escapes the
function that formed or received it [REF-3]. And it is either a reference
variable an event of the node binds, which the locations it is bound to in
the state after that event select [REF-1]; or a self-tail call's argument
temporary, which a location of the call's reference argument selects; or a
value the step itself read or consumed, written unchanged, as a transfer
moves an argument into a parameter. Locations are concretized in the store
before the step, where the formation reads them. -/
def refBindMatches (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) (st0 : AState Ty)
    (evs : List (Ev Ty)) (accs : List Access) (r : Root) (ts : List Place) (base : Option Place) : Bool :=
  match r with
  | .binding a x =>
    a == act &&
      (match boundTargets c x st0 evs with
      | some ls => ls.any fun l => locHolds c.tc val st act l ts base
      | none =>
        let tail : Bool :=
          match tailCallArgs c st0 evs with
          | some (sa, args) =>
            (List.range args.length).any fun i =>
              x == tempName "arg" i &&
                (match args[i]? with
                 | some (.ref p) => (resolve sa p).any fun l => locHolds c.tc val st act l ts base
                 | _ => false)
          | none => false
        let copied : Bool :=
          accs.any fun acc =>
            acc.kind != .write &&
              (match st.get? acc.place with
               | some h => h.targets == some ts && h.base == base
               | none => false)
        tail || copied)
  | _ => false

/-- Whether every reference a step writes into a whole root is one the node
gives (`refBindMatches`). -/
def refBindsMatch (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) (st0 : AState Ty)
    (evs : List (Ev Ty)) (rows : List RowEvent) : Bool :=
  let accs := RowEvent.accesses rows
  rows.all fun
    | .refBind r ts base => refBindMatches c val st act st0 evs accs r ts base
    | .access _ => true

/-- Whether a call's argument values are the event's arguments, against the
callee's parameter types: an owned argument's an owned value of its
parameter's type's shape (`fitsTy`), and a reference argument's a reference
one of its locations selects, in the state `sa` before the event and the store
before the step [REF-1]. -/
def argsMatch (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) (sa : AState Ty) :
    List Ty → List (Arg Ty) → List Held → Bool
  | [], [], [] => true
  | t :: ts, .own _ :: as, h :: hs =>
    (match h with
     | .owned v => fitsTy c.tc t v
     | _ => false) && argsMatch c val st act sa ts as hs
  | _ :: ts, .ref p :: as, h :: hs =>
    (match h.targets with
     | some ts' => (resolve sa p).any fun l => locHolds c.tc val st act l ts' h.base
     | none => false) && argsMatch c val st act sa ts as hs
  | _, _, _ => false

/-- The declared types of a function's parameters. -/
def paramTys (prog : Program Ty) (f : Nat) : List Ty :=
  ((prog[f]?).map fun b => b.params.map (·.2.1)).getD []

/-- Whether two held values are the same reference: the same targets and
range base. -/
def Held.sameRef (a b : Held) : Bool := a.targets.isSome && a.targets == b.targets && a.base == b.base

/-- Whether the values a call binds past its callee `cb`'s parameters are,
in order, the references its reference parameters take: each one's entry
target (`Body.boundNames`). -/
def entryArgsMatch (cb : Body Ty) (args : List (String × Held)) : Bool :=
  let n := cb.params.length
  let want := (cb.params.zip (args.take n)).filterMap fun (p, (_, h)) => if p.2.2 == .ref then some h else none
  let got := (args.drop n).map (·.2)
  got.length == want.length && (got.zip want).all fun (a, b) => a.sameRef b

/-- Whether the arguments a call or an update passes are its event's
(`argsMatch`), an update's first being its target's owned value, of the
callee's first parameter's type's shape, and each reference parameter's entry
target is the reference it takes (`entryArgsMatch`). -/
def callArgsMatch {P : Type} (c : Ctx Ty) (prog : Program Ty) (val : Valuation) (st : Store) (act : ActId)
    (st0 : AState Ty) (evs : List (Ev Ty)) (ctl : Control P) : Bool :=
  let sa := stateBeforeLast c st0 evs
  let entries := fun (f : Nat) (args : List (String × Held)) =>
    match prog[f]? with
    | some cb => entryArgsMatch cb args
    | none => false
  match ctl, evs.getLast? with
  | .call _ args _ _, some (.call f eargs _ _ false) =>
    argsMatch c val st act sa (paramTys prog f) eargs ((args.take (paramTys prog f).length).map (·.2)) &&
      entries f args
  | .call _ args _ _, some (.update _ f eargs _) =>
    (match paramTys prog f, args.take (paramTys prog f).length with
     | t :: ts, (_, .owned v) :: rest => fitsTy c.tc t v && argsMatch c val st act sa ts eargs (rest.map (·.2))
     | _, _ => false) && entries f args
  | _, _ => true

/-- Whether, after a step whose node ends with a self transfer, each reference
parameter and the binding that keeps its entry target hold the same
reference: the transfer passes the next activation its targets [FN-10]. -/
def entryHeld (c : Ctx Ty) (store : Store) (act : ActId) (evs : List (Ev Ty)) : Bool :=
  match evs.getLast? with
  | some (.transfer _ _) =>
    c.body.params.all fun (x, _, m) =>
      m != .ref ||
        match store.root? (.binding act x), store.root? (.binding act (entryName x)) with
        | some a, some b => a.sameRef b
        | _, _ => false
  | _ => true

/-- The place a step's control leaves to be written by a later step: a
call's destination, which its callee's return writes, an update's target,
which holds the target's value only once the update commits, and a creation's
handle binding. -/
def Control.pendingDest {P : Type} : Control P → Option Place
  | .call _ _ dest _ => dest
  | .create _ _ _ dest _ => some dest
  | _ => none

/-- Whether the place `q` holds an owned value of type `t`'s shape, but at
the places of `holes` (`fitsTyExcept`, `exemptUnder`): a place at or under one
of `holes` may hold anything or nothing. -/
def holdsFitExcept (tc : TypeCells Ty) (store : Store) (t : Ty) (q : Place) (holes : List Place) : Bool :=
  let ps := exemptUnder q holes
  ps.contains [] ||
    (match store.get? q with
     | some (.owned v) => fitsTyExcept tc t v ps
     | _ => false)

/-- The selection a reference holds: its place, or its base and elements. -/
def Held.sel? : Held → Option Sel
  | .ref q => some (.one q)
  | .range b es => some (.elems b es)
  | _ => none

/-- Whether the values of activation `act` of body `b` are of their types'
shapes (`fitsTy`) against the analysis's state `a`, but at the places of
`holes`, which pending steps write: each own-mode binding `a` holds live holds
a value of its declared type; the target each reference parameter the body's
row reaches (`Body.inRow`) was passed on entry is a place, or elements,
holding values of its referent or element type; and each argument temporary
of a self-tail call holds, for parameter `i` of
`b`, an owned value of its type or a reference to places holding values of its
referent or element type. No value holds a reference [EXEC-1], and a window's
shape is its whole state [WIN-1]. -/
def fitsIn (tc : TypeCells Ty) (store : Store) (b : Body Ty) (act : ActId) (holes : List Place) (a : AState Ty) :
    Bool :=
  let fit := fun (t : Ty) (q : Place) => holdsFitExcept tc store t q holes
  let selFits := fun (t : Ty) (sel : Option Sel) =>
    match sel with
    | some (.one q) => fit t q
    | some (.elems _ es) =>
      (match tc.elem t with
       | some e => es.all (fit e)
       | none => false)
    | none => false
  (a.live.all fun x =>
    match b.decl? x with
    | some (t, .own) => fit t (Place.binding act x)
    | _ => true) &&
  (b.params.all fun (x, t, m) => m == .own || !b.inRow x || selFits t (rootSel store act (.refParam x))) &&
  ((store.activationRoots act).all fun r =>
    match r with
    | .binding _ x =>
      !x.startsWith "$arg" ||
        (match (List.range b.params.length).find? (tempName "arg" · == x), store.root? r with
         | _, none => true
         | some i, some (.owned _) =>
           (match b.params[i]? with
            | some (_, t, .own) => fit t (Place.binding act x)
            | _ => false)
         | some i, some h =>
           (match b.params[i]? with
            | some (_, t, .ref) => selFits t h.sel?
            | _ => false)
         | none, some _ => false)
    | _ => true)

/-- Whether the values a step leaves are of their types' shapes (`fitsIn`),
against the state after the node's events, but at the places `holes` the
step's control writes later (`Control.pendingDest`). -/
def fitsAfter (c : Ctx Ty) (store : Store) (act : ActId) (st0 : AState Ty) (evs : List (Ev Ty))
    (holes : List Place) : Bool :=
  fitsIn c.tc store c.body act holes (evs.foldl (fun s e => (evStep c s e).1) st0)

/-- Whether a return's value is of the shape of the function's declared result
type, where it declares one. -/
def retFits {P : Type} (c : Ctx Ty) (ctl : Control P) : Bool :=
  match ctl, c.body.result with
  | .ret (some v), some t => fitsTy c.tc t v
  | _, _ => true

/-- The context, the analysis's state on entry and the node that a step of
a frame at node `j` of function `fn` is judged against. -/
def nodeAt? (tc : TypeCells Ty) (prog : Program Ty) (pr : Nat → Nat → Query Ty → Bool) (fn j : Nat) :
    Option (Ctx Ty × AState Ty × Node Ty) :=
  match prog[fn]? with
  | none => none
  | some b =>
    match ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id, b.nodes[j]? with
    | some st0, some node => some ({ tc, pr := pr fn, body := b, node := j, counted := countedAt b j }, st0, node)
    | _, _ => none

/-- Whether a step's own actions are its node's: its row's accesses and its
control, judged against the state `st0` on entry to the node. -/
def stepActs {P : Type} (c : Ctx Ty) (fn : Nat) (prog : Program Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Valuation) (st : Store) (act : ActId) (st0 : AState Ty) (node : Node Ty) (store : Store)
    (evs : List RowEvent) (ctl : Control P) : Bool :=
  accessesMatch c.tc val st act (RowEvent.accesses evs) (nodeAccesses c st0 node.evs) &&
    controlMatches c fn prog nodeOf val st0 node.evs store act ctl

/-- Whether what a step leaves is what its node gives: the references it
writes and passes are those the node forms (`refBindsMatch`,
`callArgsMatch`), a self transfer passing each reference parameter's entry
target with it (`entryHeld`), and the values it leaves, passes and returns
are of their types' shapes (`callArgsMatch`, `fitsAfter`, `retFits`), judged
against the state after the node's events. -/
def stepLeaves {P : Type} (c : Ctx Ty) (prog : Program Ty) (val : Valuation) (st : Store) (act : ActId)
    (st0 : AState Ty) (node : Node Ty) (store : Store) (evs : List RowEvent) (ctl : Control P) : Bool :=
  refBindsMatch c val st act st0 node.evs evs &&
    callArgsMatch c prog val st act st0 node.evs ctl &&
    entryHeld c store act node.evs &&
    fitsAfter c store act st0 node.evs ctl.pendingDest.toList &&
    retFits c ctl

/-- Whether one step of a frame at node `j` of function `fn` realizes the
node: its own actions are the node's (`stepActs`), and what it leaves is
what the node gives (`stepLeaves`). A step that is not defined makes no
access; the statements say when that cannot happen. -/
def stepRealizes {P : Type} (tc : TypeCells Ty) (val : Valuation) (prog : Program Ty)
    (nodeOf : P → Option (Nat × Nat)) (pr : Nat → Nat → Query Ty → Bool) (fn j : Nat) (st : Store)
    (act : ActId) (res : RowResult P) : Bool :=
  match nodeAt? tc prog pr fn j with
  | none => false
  | some (c, st0, node) =>
    match res with
    | .ok store evs ctl =>
      stepActs c fn prog nodeOf val st act st0 node store evs ctl &&
        stepLeaves c prog val st act st0 node store evs ctl
    | .stuck _ => true

/-- A frame of a strand runs a row at a point of the program, in an
execution that has not ended: the return that ends the execution leaves its
strand's frame at the return's node, past the step that ran it. -/
def RunningFrame {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) : Prop :=
  Reaches c env (Machine.start c) m ∧ m.ended = none ∧ m.strand? s = some st ∧ st.pending = [] ∧
    st.mode = .run ∧ ∃ rest, st.frames = f :: rest

/-- Whether the entry function takes no parameter. The machine starts the
entry with no binding (`Machine.start`), so the statements of this part speak
of such an entry; an entry that takes arguments [PROG-3] is covered once the
machine's start binds them. -/
def entryTakesNothing (prog : Program Ty) : Bool :=
  match prog[0]? with
  | some b => b.params.isEmpty
  | none => true

/-- Every creation a step of a running frame makes carries, as a function,
the derived walk of the state type its node's sharing names [STOR-3]: the
walk the object's end of life applies to whatever state the object then
holds. A function is no value a step can compare, so this is a premise of its
own beside `stepRealizes`, which compares the walk at the created value. -/
def CreationsWalkTheirType {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (prog : Program Ty) (nodeOf : P → Option (Nat × Nat)) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    RunningFrame c env m s st f →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.create k w v d n) →
    ∃ (fn j : Nat) (b : Body Ty) (node : Node Ty) (x : String) (src : Src Ty) (t : Ty),
      nodeOf f.point = some (fn, j) ∧ prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      node.evs.getLast? = some (.share x src t) ∧ w = releaseWalk tc t

/-- Code `c` realizes the accepted program `prog`, whose nodes are formed
(`programFormed`), whose calls keep a consumed argument apart from the others
(`programArgsApart`), are typed as their callees' signatures say
(`callsTyped`), pass a self transfer only its reference parameters' places
(`tailArgsFromParams`), stay within their effect rows (`rowsCover`), record
their callees' substituted `writes` entries as their written paths
(`writesFromRows`) and keep a written entry apart from another parameter's
(`refArgsApart`), these six part L6's: its entry is the entry function's node
0, an entry that takes no parameter (`entryTakesNothing`), every step of a
running frame realizes the frame's node under the valuation `val` gives the
run's captured symbols there, and every creation carries its type's walk
(`CreationsWalkTheirType`). -/
def RealizesProgram {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : Prop :=
  accepted tc pr prog = true ∧ programFormed tc pr prog = true ∧ programArgsApart tc pr prog = true ∧
  callsTyped tc prog = true ∧ tailArgsFromParams tc pr prog = true ∧
  rowsCover tc pr prog = true ∧ writesFromRows prog = true ∧ refArgsApart tc pr prog = true ∧
  nodeOf (Code.entry c) = some (0, 0) ∧ entryTakesNothing prog = true ∧
  (∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P), RunningFrame c env m s st f →
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc (val m f) prog nodeOf pr fn j m.store f.act
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true) ∧
  CreationsWalkTheirType c env tc prog nodeOf

/-- The state's facts are true where they are proved: every question the
derivation answers yes at a frame's node holds in the machine's store, under
the run's valuation. Parts L8 and L9 discharge it. -/
def ProvesHolds {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat),
    RunningFrame c env m s st f → nodeOf f.point = some (fn, j) →
    ∀ q, pr fn j q = true → q.holds tc (val m f) m.store f.act = true

/-- The premises of every statement about runs of this part: the code
realizes the accepted program, the state's facts hold where proved, the run
keeps its trace, and it has no race [EXEC-4], which part L12 proves of an
accepted program. -/
def RunPremises {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  RealizesProgram c env tc pr prog nodeOf val ∧ ProvesHolds c env tc pr nodeOf val ∧
    Reaches c env (Machine.start c) m ∧ m.record = true ∧ ¬ Race m.trace

end Kernel
