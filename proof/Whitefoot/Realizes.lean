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
be, with the first consumption of an in-place update identified [OP-12], and
the written place it is at, which the step resolves when it makes the access
(`accessHeld`); `none` for an access of a whole binding, whose place the
locations give. -/
structure SAccess (Ty : Type) where
  kind : AccessKind
  locs : List (Loc Ty)
  updateTarget : Bool
  place : Option (RPlace Ty)

/-- The location of a binding's whole value. -/
def bindingLoc (x : String) : Loc Ty := .path ⟨.binding x, []⟩

/-- A read of the binding a captured symbol is taken from. -/
def symRead (b : Body Ty) (i : Sym) : List (SAccess Ty) :=
  match b.syms.find? (·.1 == i) with
  | some (_, x) => [⟨.read, [bindingLoc x], false, none⟩]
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

/-- A read of descriptor word `w` of the storage the locations select, the
storage written place `p` names. -/
def wordRead (ls : List (Loc Ty)) (p : RPlace Ty) (w : Nat) : SAccess Ty :=
  ⟨.read, ls.map (·.extend [.measure w]), false, some (p.extend [.measure w])⟩

/-- The reads resolving a written place makes, in order: the reference
variable it reads through or the handle binding whose object's state it
reaches, then, step by step, the binding each captured symbol is read from,
and the descriptor words a subscript, range, page or part step reads from the
storage before it. -/
def resolveAccesses (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : List (SAccess Ty) :=
  let head : List (SAccess Ty) :=
    match holderOf c p, p.root with
    | some r, _ => [⟨.read, [bindingLoc r], false, none⟩]
    | none, .state h => [⟨.read, [bindingLoc h], false, none⟩]
    | none, _ => []
  let (d, written) := writtenSteps c p
  head ++ (List.range written.length).flatMap fun n =>
    let base := p.take (d + n)
    let pre := resolve st base
    let one := !pre.any Loc.elems
    let reads := fun (t : Ty) =>
      if one && (c.tc.subscript t).reads then [wordRead pre base Layout.head, wordRead pre base Layout.cap] else []
    match written[n]? with
    | some (.index t i) => symRead c.body i ++ reads t
    | some (.range t lo hi) => symRead c.body lo ++ symRead c.body hi ++ reads t
    | some (.page t k) => symRead c.body k ++ [wordRead pre base Layout.len] ++ reads t
    | some (.part _ _) =>
      [wordRead pre base Layout.len, wordRead pre base Layout.head, wordRead pre base Layout.cap]
    | _ => []

/-- The accesses of an operand: its resolution, then a read of a bare place
or a consumption. -/
def leafAccesses (c : Ctx Ty) (st : AState Ty) : Leaf Ty → List (SAccess Ty)
  | .lit _ => []
  | .use p .bare => resolveAccesses c st p ++ [⟨.read, resolve st p, false, some p⟩]
  | .use p .move => resolveAccesses c st p ++ [⟨.consume, resolve st p, false, some p⟩]

/-- The temporary a node's step puts a value in that its control releases. -/
def tempName (kind : String) (i : Nat) : String := s!"${kind}{i}"

/-- Whether a binding's name is that of an argument temporary of a self-tail
call (`tempName "arg" i`): `temporariesFit` fits such a temporary to its
parameter's type, and the frame invariant's `passedOutside` holds what it
passes outside its activation. -/
def isArgName (n : String) : Bool := n.startsWith "$arg"

/-- The temporary that holds field `i` which a consuming arm or destructuring,
the event at index `k` of its node, covers with `..`: one per event and field,
so two such events of one node fill two temporaries. -/
def coverName (k i : Nat) : String := tempName s!"cov{k}_" i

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
          -- Descend where this field occurs in the enclosing walk [STOR-3].
          let i := match s with
            | .field i | .payload _ i => i
            | _ => 0
          match stepTy c.tc u s with
          | some w => sib.take i ++ go w (pre ++ [s]) rest ++ sib.drop i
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
arm's or destructuring's `..` covers [OWN-13]; each with its type. The event
is the node's at index `k`, which names its temporaries, so no two events of
a node fill one. -/
def evTempReleases (c : Ctx Ty) (st : AState Ty) (k : Nat) : Ev Ty → List (Loc Ty × Ty)
  | .init _ s => s.leaves.flatMap (leafSiblings c)
  | .assign p s =>
    let st' := (useLeaves c st s.leaves).1
    let parts := s.leaves.flatMap (leafSiblings c)
    match targetJudgment c st' p, c.body.placeTy c.tc p with
    | .displaces, some t => parts ++ [(bindingLoc (tempName "old" k), t)]
    | _, _ => parts
  | .select l v _ cov =>
    let covered : List (Loc Ty × Ty) :=
      if l.consumes then
        let fs := ((leafTy c l).bind fun t => (c.tc.variants t)[v]?).getD []
        cov.filterMap fun i => (fs[i]?).map fun t => (bindingLoc (coverName k i), t)
      else []
    leafSiblings c l ++ covered
  | .destructure l _ cov =>
    let covered : List (Loc Ty × Ty) :=
      if l.consumes then
        let fs := ((leafTy c l).map c.tc.fields).getD []
        cov.filterMap fun i => (fs[i]?).map fun t => (bindingLoc (coverName k i), t)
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
target the next activation is passed (`entryName`). The event is the node's
at index `k`, which names its temporaries (`evTempReleases`). -/
def evAccesses (c : Ctx Ty) (st : AState Ty) (k : Nat) : Ev Ty → List (SAccess Ty)
  | .init x s => s.leaves.flatMap (leafAccesses c st) ++ [⟨.write, [bindingLoc x], false, none⟩]
  | .assign p s =>
    let st' := (useLeaves c st s.leaves).1
    let old : List (SAccess Ty) :=
      match targetJudgment c st' p with
      | .displaces =>
        [⟨.read, resolve st' p, false, some p⟩, ⟨.write, [bindingLoc (tempName "old" k)], false, none⟩]
      | _ => []
    s.leaves.flatMap (leafAccesses c st) ++ resolveAccesses c st' p ++ old ++ [⟨.write, resolve st' p, false, some p⟩]
  | .update p _ args _ =>
    let take := targetConsumed c p
    resolveAccesses c st p ++ [⟨if take then .consume else .read, resolve st p, take, some p⟩] ++
      args.flatMap fun
        | .own l => leafAccesses c st l
        | .ref q => resolveAccesses c st q
  | .swap p q =>
    resolveAccesses c st p ++ resolveAccesses c st q ++
      [⟨.read, resolve st p, false, some p⟩, ⟨.read, resolve st q, false, some q⟩,
       ⟨.write, resolve st p, false, some p⟩, ⟨.write, resolve st q, false, some q⟩]
  | .read p => resolveAccesses c st p ++ [⟨.read, resolve st p, false, some p⟩]
  | .formRef r p => resolveAccesses c st p ++ [⟨.write, [bindingLoc r], false, none⟩]
  | .formRange r b lo hi =>
    match c.body.placeTy c.tc b with
    | some t => resolveAccesses c st (b.extend [.range t lo hi]) ++ [⟨.write, [bindingLoc r], false, none⟩]
    | none => []
  | .test p _ => resolveAccesses c st p ++ [⟨.read, resolve st p, false, some p⟩]
  | .branch p => resolveAccesses c st p ++ [⟨.read, resolve st p, false, some p⟩]
  | .selectRef p _ bs => resolveAccesses c st p ++ bs.map fun (x, _) => ⟨.write, [bindingLoc x], false, none⟩
  | .select l _ bs cov =>
    leafAccesses c st l ++ bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none⟩ else [])
  | .destructure l bs cov =>
    leafAccesses c st l ++ bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none⟩ else [])
  | .call _ args _ _ tail =>
    (args.flatMap fun
      | .own l => leafAccesses c st l
      | .ref p => resolveAccesses c st p) ++
    (if tail then (List.range args.length).map fun i => ⟨.write, [bindingLoc (tempName "arg" i)], false, none⟩
     else [])
  | .ret s _ => ((s.map Src.leaves).getD []).flatMap (leafAccesses c st)
  | .storeRef _ _ => []
  | .pop b x =>
    let ls := resolve st b
    let t := c.body.placeTy c.tc b
    resolveAccesses c st b ++
      [wordRead ls b Layout.len, wordRead ls b Layout.head, wordRead ls b Layout.cap,
       ⟨.consume, (match t with
         | some t => ls.map (·.extend [.part t .last])
         | none => []), false, t.map fun t => b.extend [.part t .last]⟩,
       ⟨.write, [bindingLoc x], false, none⟩,
       ⟨.write, ls.map (·.extend [.measure Layout.len]), false, some (b.extend [.measure Layout.len])⟩]
  | .share _ s _ => s.leaves.flatMap (leafAccesses c st)
  | .scopeExit _ => []
  | .transfer _ n =>
    (List.range n).flatMap fun i =>
      ⟨.consume, [bindingLoc (tempName "arg" i)], false, none⟩ ::
        match c.body.params[i]? with
        | some (x, _, .ref) =>
          [⟨.write, [bindingLoc x], false, none⟩, ⟨.write, [bindingLoc (entryName x)], false, none⟩]
        | some (x, _, _) => [⟨.write, [bindingLoc x], false, none⟩]
        | none => [⟨.write, [], false, none⟩]

/-- The accesses of a node's events from the one at index `k` on, each judged
in the state its predecessors leave. -/
def nodeAccessesFrom (c : Ctx Ty) (k : Nat) (st : AState Ty) : List (Ev Ty) → List (SAccess Ty)
  | [] => []
  | e :: es => evAccesses c st k e ++ nodeAccessesFrom c (k + 1) (evStep c st e).1 es

/-- The accesses of a node's events, each judged in the state its
predecessors leave. -/
def nodeAccesses (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : List (SAccess Ty) :=
  nodeAccessesFrom c 0 st evs

/-- The releases a node's step owes from its event at index `k` on, in
order: each event's own, then, when its last event leaves scopes, the edge's
(`edgeReleases`), each with its type; and the bindings that leave scope
there. -/
def nodeReleasesFrom (c : Ctx Ty) (k : Nat) : AState Ty → List (Ev Ty) → List (Loc Ty × Ty) × List String
  | _, [] => ([], [])
  | st, [.scopeExit scopes] =>
    ((edgeReleases c.body st scopes).map fun (x, t) => (bindingLoc x, t), scopes.flatten)
  | st, e :: es =>
    let (rs, ends) := nodeReleasesFrom c (k + 1) (evStep c st e).1 es
    (evTempReleases c st k e ++ rs, ends)

/-- The releases a node's step owes, in order (`nodeReleasesFrom`), and the
bindings that leave scope there. -/
def nodeReleases (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : List (Loc Ty × Ty) × List String :=
  nodeReleasesFrom c 0 st evs

/-- Whether an event ends its node's step with a control of its own: a scope
exit, a return, a call that is not a self-tail transfer, an atomic update, a
shared object's creation, a transfer, or a branch or variant test choosing
the successor. -/
def Ev.endsStep : Ev Ty → Bool
  | .scopeExit _ | .ret .. | .update .. | .share .. | .transfer .. | .branch _ | .test .. => true
  | .call _ _ _ _ tail => !tail
  | _ => false

/-- Whether an event is a self transfer. -/
def Ev.isTransfer : Ev Ty → Bool
  | .transfer .. => true
  | _ => false

/-- A self-tail call captures its arguments before the transfer [FN-10]. -/
def Ev.isTail : Ev Ty → Bool
  | .call _ _ _ _ true => true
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

/-- The binding a place names whole: a binding with no step. -/
def RPlace.wholeBinding (p : RPlace Ty) : Option String :=
  match p.root, p.steps with
  | .binding x, [] => some x
  | _, _ => none

/-- The bindings an event writes whole with a value: an initialization's, a
creation's and an end take's binding, the binders of an own-place selection or
a destructuring, a call's destination, and a target of an assignment, an
exchange or an atomic update written with no step. A formation, a selection
through a reference and a transfer write a reference variable's binding with
a reference; no other event writes a binding whole. -/
def Ev.valueWrites : Ev Ty → List String
  | .init x _ | .share x _ _ | .pop _ x => [x]
  | .select _ _ bs _ | .destructure _ bs _ => bs.map (·.1)
  | .call _ _ _ (some d) _ => [d]
  | .assign p _ | .update p _ _ _ => p.wholeBinding.toList
  | .swap p q => p.wholeBinding.toList ++ q.wholeBinding.toList
  | _ => []

/-- Search for a whole write of `x` without building the suffix's list of writes. -/
def writesBinding (events : List (Ev Ty)) (x : String) : Bool :=
  events.any fun e => e.valueWrites.contains x

omit [DecidableEq Ty] in
theorem writesBinding_iff (events : List (Ev Ty)) (x : String) :
    writesBinding events x = true ↔ (events.flatMap Ev.valueWrites).contains x = true := by
  simp only [writesBinding, List.any_eq_true, List.contains_iff_mem, List.mem_flatMap]

/-- A field move leaves the rest of its owner in place for the releases at
the end of this step. No event may fill that binding again in this step,
including the event whose operand moved the field. The construct table can
hold a right side in a fresh binding across the releases and reinitialize
the old binding in the following node [WIN-3, OWN-17, SET-1]. -/
def releasesBeforeReuse (c : Ctx Ty) : List (Ev Ty) → Bool
  | [] => true
  | e :: es =>
    (e.operands.all fun
      | .use p .move => p.steps.isEmpty || !(ownRoot c p).any (writesBinding (e :: es))
      | _ => true) && releasesBeforeReuse c es

/-- A reference formation, including a call or update argument, may have
a referent step only through the reference variable at its root [TYPE-7,
REF-1]. Resolution replaces that step with the variable's targets, so every
remaining step stays under its root [OWN-7]. -/
def Ev.referentFormed (c : Ctx Ty) (e : Ev Ty) : Bool :=
  let formed := fun p => !(writtenSteps c p).2.contains .deref
  match e with
  | .formRef _ p | .formRange _ p .. | .selectRef p .. => formed p
  | .call _ args .. | .update _ _ args _ => args.all fun
    | .ref p => formed p
    | .own _ => true
  | _ => true

/-- Whether a node's events can be the accesses and the control of one step
of the machine: an event that ends a step with a control of its own
(`Ev.endsStep`) is the node's last, and a node whose last event ends with a
control other than a scope exit owes no release, since a step releases only
through a scope-exit control. So every release a node owes, a scope exit's
included, is its step's (`nodeReleases`), and the construct table evaluates an
operand whose consumption leaves parts of its owner [WIN-3], or an assignment
that displaces a value [WIN-4], in a node before a return, a call, an update,
a creation, a transfer or a branch. A reference variable is not storage
[REF-1], so no operand is one (`namesRefAsValue`). A path binding a
reference, including an argument, may have a referent step only where
resolution replaces it (`Ev.referentFormed`) [TYPE-7, REF-1]. The body declares as own
both every binding live on entry [OWN-17] and every binding an event writes
whole with a value (`Ev.valueWrites`). This includes a name first bound
in a return node, where there is no successor to check it on entry.
Each node has one set of argument temporaries, so at most one self-tail
call can capture into them. A transfer is its node's only event. A scope
exit ends the preceding node so its releases run before the handover
[FN-10]. No other event in the transfer's node can leave a value or an
owner behind for the next activation's entry. -/
def nodeFormed (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : Bool :=
  let lastReleases : Bool :=
    match evs.getLast? with
    | some (.scopeExit _) | none => true
    | some e => !e.endsStep || (nodeReleases c st evs).1.isEmpty
  evs.dropLast.all (fun e => !e.endsStep) && lastReleases &&
    decide (evs.countP Ev.isTail ≤ 1) &&
    releasesBeforeReuse c evs &&
    (evs.all fun e => !(e.operands.any (namesRefAsValue c))) &&
    (evs.all fun e => e.valueWrites.all c.body.isOwn) &&
    (!evs.any Ev.isTransfer || evs.length == 1) &&
    evs.all (Ev.referentFormed c) &&
    st.live.all c.body.isOwn

/-- Whether every reached node of every function of a program is formed
(`nodeFormed`), judged in the state the analysis gives on entry to it. -/
def programNodesFormed (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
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

/-- Whether a name is one the machine gives a binding of its own: the binding
that keeps a reference parameter's entry target (`entryName`), a node's
temporary (`tempName`, `coverName`) or an overlapped member's copy of a cell
(`copyPlace`), each beginning with `$` or `%`. -/
def machineName (x : String) : Bool := x.startsWith "$" || x.startsWith "%"

/-- The binding a root names: a binding, a reference parameter, or the
binding whose handle names an object's state; a named constant is no
binding. -/
def SRoot.name? : SRoot → Option String
  | .binding x => some x
  | .refParam x => some x
  | .state h => some h
  | .constant _ => none

/-- The binding names an operand names. -/
def Leaf.names : Leaf Ty → List String
  | .use p _ => p.root.name?.toList
  | .lit _ => []

/-- The binding names an argument names. -/
def Arg.names : Arg Ty → List String
  | .own l => l.names
  | .ref p => p.root.name?.toList

/-- The binding names an event names: the roots of its places, operands and
arguments, and the names it binds, initializes, receives into or ends. -/
def Ev.names : Ev Ty → List String
  | .init x s => x :: s.leaves.flatMap Leaf.names
  | .assign p s => p.root.name?.toList ++ s.leaves.flatMap Leaf.names
  | .update p _ args ws =>
    p.root.name?.toList ++ args.flatMap Arg.names ++ ws.flatMap fun q => q.root.name?.toList
  | .swap p q => p.root.name?.toList ++ q.root.name?.toList
  | .read p => p.root.name?.toList
  | .formRef r p => r :: p.root.name?.toList
  | .formRange r b _ _ => r :: b.root.name?.toList
  | .test p _ => p.root.name?.toList
  | .selectRef p _ bs => p.root.name?.toList ++ bs.map (·.1)
  | .select l _ bs _ => l.names ++ bs.map (·.1)
  | .destructure l bs _ => l.names ++ bs.map (·.1)
  | .call _ args ws dest _ => args.flatMap Arg.names ++ (ws.flatMap fun q => q.root.name?.toList) ++ dest.toList
  | .ret s r => ((s.map Src.leaves).getD []).flatMap Leaf.names ++ ((r.map fun q => q.root.name?.toList).getD [])
  | .storeRef r into => r :: into.root.name?.toList
  | .pop b x => x :: b.root.name?.toList
  | .share x s _ => x :: s.leaves.flatMap Leaf.names
  | .scopeExit scopes => scopes.flatten
  | .branch p => p.root.name?.toList
  | .transfer _ _ => []

/-- Whether no name a body of the program declares, reads a captured symbol
from or names in an event is a name the machine gives a binding of its own
(`machineName`): a path rooted at a reference parameter's target reads the
parameter's entry binding (`rootSel`), and a node's step writes its
temporaries, so a body that named one of them would read or overwrite what
the machine keeps there. A source name is of a name class that begins with
neither character [FORM-3], so the construct table gives every name a body
declares or names this form. Each call binds distinct names [TYPE-6]:
parameters have distinct names and `entryName` prefixes the reference
parameters' names with `$in`. Otherwise binding one argument can overwrite
another before the callee starts. -/
def namesFormed (prog : Program Ty) : Bool :=
  prog.all fun b =>
    decide b.boundNames.Nodup &&
      ((b.params ++ b.locals).map (·.1) ++ b.syms.map (·.2) ++ b.nodes.flatMap (·.evs.flatMap Ev.names)).all
        fun x => !machineName x

/-- Whether a place's last step forms a range reference [REF-4]: a range, a
page, a segment or the selector `all`. -/
def RPlace.formsRange (p : RPlace Ty) : Bool :=
  match p.steps.getLast? with
  | some (.range ..) | some (.page ..) | some (.segment ..) | some (.segAll _) => true
  | _ => false

/-- The element type for a reference holding selected elements [TYPE-7,
TYPE-12]. Such a reference admits offsets and slices. A type that admits
window parts, pages or segments instead needs a single storage descriptor,
even when the selection is empty. -/
def TypeCells.rangeElem? (tc : TypeCells Ty) (t : Ty) : Option Ty :=
  if tc.window t = true ∨ 0 < tc.pageSize t ∨ tc.segmented t = true then none else tc.elem t

/-- A reference formation or argument agrees with its declaration [TYPE-8].
A page, segment or slice retains the base type in `stepTy`, so even equal
types must pass the range check when the place forms a range [REF-4]. -/
def tyAgrees (tc : TypeCells Ty) (p : RPlace Ty) (tp tk : Ty) : Bool :=
  if p.formsRange then (tc.elem tp).isSome && tc.elem tp == tc.rangeElem? tk
  else tp == tk

/-- The root of a path selecting slots [REF-1]. A written reference goes
through its binding. A direct entry target requires a parameter reached
by the row [EFF-1]. Its mode must come from the same first declaration
as its type in `Body.placeTy`. -/
def slotRootTyped (b : Body Ty) (p : RPlace Ty) : Bool :=
  match p.root with
  | .binding x => b.isOwn x || (b.isRef x && p.steps.head? == some .deref)
  | .refParam x => b.inRow x && (b.params.find? (·.1 == x)).map (·.2.2) == some .ref
  | .constant x => b.consts.any (·.1 == x)
  | .state _ => false

/-- A field of a struct, or a payload field of the selected variant,
with a declared type [TYPE-2]. -/
def fieldStepTyped (tc : TypeCells Ty) (t : Ty) (s : StepR Ty) : Bool :=
  (tc.elem t).isNone && (stepTy tc t s).isSome &&
    match s with
    | .field _ => (tc.variants t).isEmpty
    | .payload .. => true
    | _ => false

/-- A measure step at a place of type `t`: one of the storage's descriptor
words, `len`, `cap` or `head`, and the place's last step [TYPE-2]. -/
def measureStepTyped (tc : TypeCells Ty) (t : Ty) (m : Nat) (last : Bool) : Bool :=
  (tc.elem t).isSome && decide (m < Layout.slots) && last

/-- The step at offset `n` in a path selecting slots [OP-4, TYPE-12].
A page, segment or window part needs its own storage descriptor
[REF-4, TYPE-10]. Within elements already selected an index or a new
range uses offsets alone [TYPE-8]. -/
def slotStepTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) (n : Nat) : Bool :=
  let base := p.take n
  match b.placeTy tc base, p.steps[n]? with
  | some t, some s =>
    let descriptor (u : Ty) (supported : Bool) :=
      (tc.elem t).isSome && t == u && (supported && !base.steps.getLast?.any StepR.selectsElems)
    match s with
    | .deref => n == 0 && (match p.root with | .binding x => b.isRef x | _ => false)
    | .field _ | .payload .. => fieldStepTyped tc t s
    | .measure m => measureStepTyped tc t m (n + 1 == p.steps.length)
    | .index u _ | .range u .. => (tc.elem t).isSome && (base.formsRange || t == u)
    | .page u _ => descriptor u (decide (0 < tc.pageSize t))
    | .segAll u | .segment u _ => descriptor u (tc.segmented t)
    | .part u _ => descriptor u (tc.window t)
  | _, _ => false

/-- Slot paths have a typed root and every prefix leads to the type
used by its next step. Other places need no slot judgment. -/
def stepsTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) : Bool :=
  !p.steps.any StepR.isSlot ||
    (slotRootTyped b p && (List.range p.steps.length).all (slotStepTyped tc b p))

/-- Whether each step of place `p` is of the layout its base's type has
[TYPE-2]: a field step at a struct and a payload step at an enum, each a
declared field (`fieldStepTyped`), and a measure, as the last step, at a
storage (`measureStepTyped`). The other steps are judged where the place
selects slots (`stepsTyped`). A prefix with no type, one rooted at an object's
state, is not judged: a statement's state is written only within it. -/
def layoutTyped (tc : TypeCells Ty) (b : Body Ty) (p : RPlace Ty) : Bool :=
  (List.range p.steps.length).all fun n =>
    match b.placeTy tc (p.take n), p.steps[n]? with
    | some t, some s =>
      match s with
      | .field _ | .payload .. => fieldStepTyped tc t s
      | .measure m => measureStepTyped tc t m (n + 1 == p.steps.length)
      | _ => true
    | _, _ => true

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
of a value wherever the function declares a result; and as the reference
variables it binds are declared: a formation's place of the variable's type,
or a range of its element type (`tyAgrees`), and each binder of a selection
through a reference of its payload field's type [TYPE-8]; and a creation's
binding of a type that holds a handle, the type of the handle a creation
gives [EXEC-2]. An end take names its window and implicitly selects
the last filled slot, as in `evAccesses` [WIN-2, OP-10, OP-17]. -/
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
  | .formRef r p =>
    match b.decl? r, b.placeTy tc p with
    | some (t, .ref), some tp => tyAgrees tc p tp t
    | _, _ => false
  | .formRange r base lo hi =>
    match b.decl? r, b.placeTy tc base with
    | some (t, .ref), some tb =>
      let p := base.extend [.range tb lo hi]
      stepsTyped tc b p && tyAgrees tc p tb t
    | _, _ => false
  | .pop base _ =>
    match b.placeTy tc base with
    | some t => stepsTyped tc b (base.extend [.part t .last])
    | none => false
  | .selectRef p v bs =>
    match b.placeTy tc p with
    | some tp =>
      bs.all fun (x, i) =>
        match b.decl? x with
        | some (t, .ref) => stepTy tc tp (.payload v i) == some t
        | _ => false
    | none => false
  | .share x _ _ =>
    match b.decl? x with
    | some (tx, _) => tc.handle tx
    | none => false
  | _ => true

/-- Each event agrees with the callee's signature and its bindings'
declarations (`evTyped`) [FN-1, FN-6, FN-10, OP-12, TYPE-8, EXEC-2].
The steps of every place the event names, including a value operand,
carry the required storage types (`stepsTyped`), and each step is of the
layout its base's type has (`layoutTyped`) [TYPE-2]. Part L6 supplies these
facts to `RealizesProgram`. -/
def callsTyped (tc : TypeCells Ty) (prog : Program Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | some b => b.nodes.all fun node => node.evs.all fun e =>
        evTyped tc prog fn b e && e.places.all (stepsTyped tc b) && e.places.all (layoutTyped tc b)
    | none => true

/-- The event and each of its operands are typed at the same program point. -/
theorem callsTyped_at {tc : TypeCells Ty} {prog : Program Ty} {fn : Nat}
    {b : Body Ty} {node : Node Ty} {e : Ev Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hn : node ∈ b.nodes) (he : e ∈ node.evs) :
    evTyped tc prog fn b e = true ∧ (∀ p ∈ e.places, stepsTyped tc b p = true) ∧
      ∀ p ∈ e.places, layoutTyped tc b p = true := by
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  unfold callsTyped at ht
  have h := List.all_eq_true.mp ht fn (List.mem_range.mpr hfn)
  simp only [hb, List.all_eq_true, Bool.and_eq_true] at h
  have hx := h node hn e he
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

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

/-- Whether every edge of a body is one of the structural graph part L2's
construct table lowers a body to: a successor is a later node of the body,
and a backedge returns to a node not after its own. The pass joins at a node
the states after its forward predecessors only (`preds`) and at a loop head
the states its backedges deliver (`backPreds`), so an edge of another kind
reaches a node whose state on entry is not judged against it. -/
def Body.edgesFormed (b : Body Ty) : Bool :=
  (List.range b.nodes.length).all fun j =>
    match b.nodes[j]? with
    | some node =>
      node.succ.all (fun k => decide (j < k) && decide (k < b.nodes.length)) &&
        (match node.back with
         | some h => decide (h ≤ j)
         | none => true)
    | none => true

/-- Whether two states have one scope, as sets of bindings. -/
def AState.sameScope (s t : AState Ty) : Bool :=
  s.scope.all t.scope.contains && t.scope.all s.scope.contains

/-- Whether a node's events include a transfer. -/
def Node.transfers (node : Node Ty) : Bool :=
  node.evs.any Ev.isTransfer

/-- Whether the scopes of every function's states agree where its edges meet,
which part L2's construct table owes, since it closes a binding's scope on the
edge that leaves it: the forward predecessors of a node have one scope; every
backedge leaves the scope its loop's head has where the loop is entered; and
after a transfer's node no own-mode binding but one of a primitive type is
live. The judgment agrees liveness at a join only over the bindings in scope in
every predecessor (`joinLive`) and at a loop head only over those in scope
where the loop is entered (`loopAgreement`), and judges nothing at a transfer,
so without this a binding live on one edge only is out of scope where the
edges meet and no scope exit releases it. -/
def scopesClosed (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | none => true
    | some b =>
      let an := analyzeBody tc (pr fn) b
      let outAt := fun (i : Nat) => (an.pass.outs[i]?).bind id
      (List.range b.nodes.length).all fun j =>
        let joins : Bool :=
          match (preds b j).filterMap outAt with
          | s :: rest => rest.all s.sameScope
          | [] => true
        let backs : Bool :=
          match (an.pass.ins[j]?).bind id with
          | some enter => (backPreds b j).all fun e => ((outAt e).map enter.sameScope).getD true
          | none => true
        let transfer : Bool :=
          match b.nodes[j]?, outAt j with
          | some node, some o =>
            !node.transfers ||
              o.live.all fun x =>
                match b.decl? x with
                | some (t, .own) => tc.primitive t
                | _ => true
          | _, _ => true
        joins && backs && transfer

/-- Whether every result a control writes lands on a place that owns
nothing, which part L2's construct table owes, since realization does not
judge which values a step overwrites: the binding a sharing writes its handle
to, and the destination of a call that is no self-tail call, is not live
before the event or is of a primitive type; and an update's target, which its
callee's return writes, is consumed by its first argument (`targetConsumed`)
or is of a primitive type. -/
def resultsLandDead (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  programEvsAll tc pr prog fun _ b c st e =>
    let primitive := fun (x : String) =>
      match b.decl? x with
      | some (t, _) => tc.primitive t
      | none => false
    match e with
    | .share x _ _ => !st.live.contains x || primitive x
    | .call _ _ _ (some d) false => !st.live.contains d || primitive d
    | .update p .. => targetConsumed c p || ((b.placeTy tc p).map tc.primitive).getD false
    | _ => true

/-- Whether every entry of every body's effect row names a reference
parameter of the body: a row is declared only on reference parameters
[EFF-1], and each entry is read below the target its parameter was passed
(`entryName`), which a parameter of another mode has none of. Part L6 judges
EFF-1. -/
def rowsOnRefParams (prog : Program Ty) : Bool :=
  prog.all fun b => b.row.all fun e => b.params.any fun (x, _, m) => x == e.path.param && m == .ref

/-- Whether a program has the form part L2's construct table gives it: every
reached node is formed (`programNodesFormed`), every edge of every body is the
structural graph's (`Body.edgesFormed`), its scopes agree where its edges meet
(`scopesClosed`), and every result a control writes lands on a place that owns
nothing (`resultsLandDead`); and its rows name only reference parameters
(`rowsOnRefParams`), the form chapter 6 gives a row. -/
def programFormed (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  programNodesFormed tc pr prog && prog.all (·.edgesFormed) && scopesClosed tc pr prog &&
    resultsLandDead tc pr prog && rowsOnRefParams prog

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

/-- Whether the path or cover anchor used for attribution is resolved
[REF-1, OWN-7] and, for a reference parameter, lies under an entry of that
parameter in the row, a `writes` entry where `write`. A remaining referent
step could select a different root from the one the row judges [EFF-2]. -/
def underRow (tc : TypeCells Ty) (pr : Query Ty → Bool) (row : List RowEntry) (write : Bool) (l : Loc Ty) :
    Bool :=
  !l.known.hasDeref &&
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
    -- A node's temporaries are bindings, which no row covers, so their index does not matter.
    (evAccesses c st 0 e).all (fun acc => acc.locs.all (under (acc.kind != .read))) &&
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

/-- An update whose first argument copies its target compares that read
with every substituted write [EFF-5, OP-12]. A consumption already compares
the whole argument places in `argumentsApart`. -/
def copyTargetApart (c : Ctx Ty) (st : AState Ty) (e : Ev Ty)
    (sub : List (Nat × RowCat × RPlace Ty)) : Bool :=
  match e with
  | .update p .. =>
    targetConsumed c p ||
      (resolve st p).all fun l => sub.all fun (_, k, q) =>
        k != .writes || (resolve st q).all fun r => !overlapsLoc c.tc c.proves l r
  | _ => true

/-- Whether every call and atomic update keeps each `writes` entry of its
callee's row apart from every entry of another reference parameter, each
substituted at the call, by the one overlap judgment [OWN-7] in the state
before the event [EFF-5], including the first argument of a copying update
(`copyTargetApart`). Two places rooted at two reference parameters of the caller
are apart where the caller's state answers that they are (`Query.apart`).
Part L6 judges EFF-5; here it is a premise of `RealizesProgram`. -/
def refArgsApart (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  programEvsAll tc pr prog fun _ _ c st e =>
    match e.calledRow prog with
    | some (sub, _) =>
      copyTargetApart c st e sub &&
        sub.all fun (i, k, p) => k != .writes || sub.all fun (i', _, q) => i == i' ||
          (resolve st p).all fun l => (resolve st q).all fun m => !overlapsLoc c.tc c.proves l m
    | none => true

/-- Whether a step selects a descriptor word. -/
def StepR.isMeasure : StepR Ty → Bool
  | .measure _ => true
  | _ => false

/-- Whether a location names a place through a descriptor word: a path, or a
cover's anchor or suffix, with a `measure` step. -/
def Loc.throughMeasure : Loc Ty → Bool
  | .path p => p.steps.any StepR.isMeasure
  | .cover a _ suf => (a.steps ++ suf).any StepR.isMeasure

/-- Whether every event of every reached node of a program leaves the
descriptor words of a storage unwritten [TYPE-2, condition on measures]: no
place an assignment's target, an atomic update's target or either operand of
an exchange resolves to, in the state before the event, ends at or passes
through a measure. An update's commit writes its target [OP-12] and an
exchange writes both its operands [OP-11], as an assignment writes its
target. A window operation writes its measures itself (`pop`), and a row may
name a measure among its writes [EFF-2], which a caller's argument is
substituted below, so neither is judged here. A named constant admits no
write at all (`Access.admitted`), so no premise is needed for one. Part L6
judges TYPE-2; here it is a premise of `RealizesProgram`.

It also takes no reference at such a place, which is stricter than TYPE-2:
none bound to a reference variable, by a formation or a selection through a
reference, and none passed as a call's or an update's reference argument,
whatever the callee's row says of its parameter. A reference to a descriptor
word is outside the model: no place of a storage's descriptor has a typed
position (`typeAtPath`), so the frame invariant does not tell a word from a
part of the storage's element type, and a write through a reference the
invariant does not follow, a waiting frame's or one a summarized description
covers, would not be seen to reach the word. A summarized description keeps
every readonly restriction crossed at formation [REF-1], and the analysis's
cover does not: where a write through a reference variable is judged, a
cover's tail is not known, so the write is not seen to pass through the
measure a formation in the loop bound it to (`summarizedMeasure` in the
fixtures). A program may form a reference to a measure and read through it,
or pass one to a parameter its callee only reads (`lenRead` in the
fixtures); no statement speaks of such a program. -/
def measuresKept (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) : Bool :=
  programEvsAll tc pr prog fun _ _ _ st e =>
    let kept := fun (p : RPlace Ty) => (resolve st p).all fun l => !l.throughMeasure
    let argsKept := fun (args : List (Arg Ty)) =>
      args.all fun
        | .ref q => kept q
        | .own _ => true
    match e with
    | .assign p _ => kept p
    | .update p _ args _ => kept p && argsKept args
    | .swap p q => kept p && kept q
    | .call _ args _ _ _ => argsKept args
    | .formRef _ p => kept p
    | .formRange _ base _ _ => kept base
    | .selectRef p _ _ => kept p
    | _ => true

/-- The state before a node's last event. -/
def stateBeforeLast (c : Ctx Ty) (st : AState Ty) (evs : List (Ev Ty)) : AState Ty :=
  evs.dropLast.foldl (fun s e => (evStep c s e).1) st

/-- The concrete access realizes one static access, with the entry store
used for the subscript bounds and the control's destination for OP-12. -/
def accessMatches (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (dest : Option Place)
    (a : Access) (s : SAccess Ty) : Bool :=
  a.kind == s.kind && a.updateTarget == s.updateTarget && (!a.updateTarget || dest == some a.place) &&
    s.locs.any (fun l => concretizesB tc val st act l a.place && l.boundedAt tc val st act)

/-- Whether the machine's accesses of a step are, in order, the node's: of
the same kind and update mark, a marked access at the pending destination
[OP-12], at a place one of the node's locations selects. On the exact
path or cover anchor, `Loc.boundedAt` checks each subscript below its
base's `len` and each range's end at most it [OP-4, REF-4]. -/
def accessesMatch (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (dest : Option Place) :
    List Access → List (SAccess Ty) → Bool
  | [], [] => true
  | a :: as, s :: ss =>
    accessMatches tc val st act dest a s &&
      accessesMatch tc val st act dest as ss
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
    -- The scope exit that cleans up a self-tail call precedes the transfer.
    !evs.any Ev.isTransfer && es == ends.map (Root.binding act) && releasesMatch c.tc val store act rels rs && next n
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

/-- An exact selection includes the base even when a range is empty. -/
def selectionMatches (ts : List Place) (base : Option Place) (sel : Option Sel) : Bool :=
  match sel with
  | some (.one q) => ts == [q] && base.isNone
  | some (.elems b es) => ts == es && base == some b
  | none => false

/-- Whether a reference with targets `ts` and range base `base` is one that a
location selects in a store: the place, or the elements with their base, a
path selects, or places under a cover's anchor, with a range's base under the
anchor too or, where the anchor is itself a range, that range's base, which a
range formed again below the anchor's elements keeps (`selStep`). -/
def locSelects (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty)
    (ts : List Place) (base : Option Place) : Bool :=
  match l with
  | .path p => selectionMatches ts base (concretize tc val st act p)
  | .cover a _ _ =>
    ts.all (concretizesB tc val st act l) &&
      (match base with
       | some b =>
         concretizesB tc val st act l b ||
           (match concretize tc val st act a with
            | some (.elems b' _) => b' == b
            | _ => false)
       | none => true)

/-- Whether a reference with targets `ts` and range base `base` is one that a
location selects in a store (`locSelects`), with its known prefix bounded
there (`Loc.boundedAt`) [OP-4, REF-4]. A ring can map an offset past its
capacity to the same slot as an offset below it, so the places alone do
not establish the bound. A segment step fails this check on an exact path
or a cover's anchor. A segment in the suffix of a cover can still select
the range passed at a call (`argsMatch`). -/
def locHolds (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty)
    (ts : List Place) (base : Option Place) : Bool :=
  locSelects tc val st act l ts base && l.boundedAt tc val st act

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

/-- The first self-tail call and its input state. In a formed node this
is the only call that can write the argument temporaries. -/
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
temporary, which a location of the call's reference argument selects
(`tailArgsHeld` says which reference of those); or, at a transfer's node, a
value the step itself read or consumed, written unchanged, as a transfer
moves an argument into a parameter [FN-10]. A step of another node writes
no reference it read: a tail call passes the reference its argument's place
names, not another its node read. Static locations are concretized in the
store before the step. `bindingPrefix` checks each named write against
its captured selection and `boundRefsHeld` checks the final store. -/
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
          ((evs.getLast?.map Ev.isTransfer).getD false) &&
            accs.any fun acc =>
              acc.kind != .write &&
                (match st.get? acc.place with
                 | some h => h.targets == some ts && h.base == base
                 | none => false)
        tail || copied)
  | _ => false

/-- A named formation awaiting its write. The prefix length includes the
event that captured the selection, so `boundTargets` reads its locations
even if the same name is rebound later. -/
structure PendingRef where
  name : String
  through : Nat
  selection : Option Sel

/-- A cover alone cannot distinguish different selections beneath its
anchor. Match the place or the range's base and ordered elements [REF-1,
REF-4] before consuming the binder. Argument temporaries and transfer
copies have no named formation and use the whole node. -/
def bindingPrefix (evs : List (Ev Ty)) (pending : List PendingRef)
    (ts : List Place) (base : Option Place) : Root → Option (Nat × List PendingRef)
  | .binding _ x =>
    if evs.any (fun e => e.boundRefs.contains x) then
      match pending with
      | w :: rest =>
        if x == w.name && selectionMatches ts base w.selection then some (w.through, rest) else none
      | [] => none
    else some (evs.length, pending)
  | _ => none

/-- Each named formation must have its own record, including one whose
result a later write replaces. Access records do not consume binders. -/
def refWritesMatch (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) (st0 : AState Ty)
    (evs : List (Ev Ty)) (accs : List Access) : List PendingRef → List RowEvent → Bool
  | pending, [] => pending.isEmpty
  | pending, .access _ _ :: rows => refWritesMatch c val st act st0 evs accs pending rows
  | pending, .refBind r ts base :: rows =>
    match bindingPrefix evs pending ts base r with
    | none => false
    | some (n, rest) =>
      refBindMatches c val st act st0 (evs.take n) accs r ts base &&
        refWritesMatch c val st act st0 evs accs rest rows

/-- The selection a reference holds: its place, or its base and elements. -/
def Held.sel? : Held → Option Sel
  | .ref q => some (.one q)
  | .range b es => some (.elems b es)
  | _ => none

/-- Resolve a written place [REF-1] with the most recent earlier binding
of each name. The lookup returns `none` for a name still using its entry
reference and `some none` for a binding whose resolution failed. A range
binding captures both its base and its ordered elements. -/
def resolvePlaceWith (step : Sel → StepR Ty → Option Sel) (b : Body Ty) (st : Store) (act : ActId)
    (refs : String → Option (Option Sel)) (p : RPlace Ty) : Option Sel :=
  let visit := fun (acc : Option Sel) s => acc.bind fun sel => step sel s
  let direct := fun (q : RPlace Ty) => q.steps.foldl visit (rootSel st act q.root)
  match p.root, p.steps with
  | .binding r, .deref :: rest =>
    if b.isRef r then
      let start : Option Sel :=
        match refs r with
        | some sel => sel
        | none => (st.root? (.binding act r)).bind Held.sel?
      rest.foldl visit start
    else direct p
  | _, _ => direct p

/-- The run-time resolution of a written place in the given store [REF-1].
A referent step through a reference variable uses its captured selection.
Only the remaining steps evaluate their own symbols under `val`. -/
def resolvePlace (tc : TypeCells Ty) (b : Body Ty) (val : Valuation) (st : Store) (act : ActId)
    (p : RPlace Ty) : Option Sel :=
  resolvePlaceWith (selStep tc val st) b st act (fun _ => none) p

/-- The selection a record `refBind` of a reference with targets `ts` and
range base `base` gives: what `Held.sel?` gives of the reference recorded. -/
def recordSel (ts : List Place) (base : Option Place) : Option Sel :=
  match base, ts with
  | some b, es => some (.elems b es)
  | none, [q] => some (.one q)
  | none, _ => none

/-- The selections the reference variables of activation `act` hold after
the records `prior` of a row, newest first: each record `refBind` of a
reference written into a binding of the activation, as `resolvePlaceWith`
reads the bindings of a node. -/
def boundSoFar (act : ActId) (prior : List RowEvent) : List (String × Option Sel) :=
  prior.foldl (fun acc e =>
    match e with
    | .refBind (.binding a x) ts base => if a == act then (x, recordSel ts base) :: acc else acc
    | _ => acc) []

/-- Whether an access a step makes after the records `prior` of its row is
at the written place of the static access it realizes, resolved as the step
makes it [REF-1]: a referent step through a reference variable reads what the
variable holds then, the reference a record of the row bound it to or, with
none, the one it held on entry (`boundSoFar`, `resolvePlaceWith`), and every
other step reads the store the step started from, as `accessMatches` does.
Each step is `resolvePlace`'s `selStep`: an access forms no reference, so it
owes no formation's bound (`formationStep`).
A location of the access may be a loop head's cover, which selects every
place under its anchor, a storage's descriptor words included; this asks for
the place the variable's reference selects. An access of a whole binding
carries no written place, and its locations give its place. -/
def accessHeld (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) (prior : List RowEvent)
    (a : Access) (s : SAccess Ty) : Bool :=
  match s.place with
  | some p =>
    let refs := fun x => (boundSoFar act prior).lookup x
    match resolvePlaceWith (selStep c.tc val st) c.body st act refs p with
    | some sel => sel.places.contains a.place
    | none => false
  | none => true

/-- `accessHeld` of each access among a row's records `es`, each with the
records before it, `prior` and those of `es` before it, against the static
accesses `ss` in order. Where the static accesses run out, `accessesMatch`
judges the step. -/
def accessesHeldFrom (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) :
    List RowEvent → List RowEvent → List (SAccess Ty) → Bool
  | _, [], _ => true
  | prior, .refBind r ts base :: es, ss => accessesHeldFrom c val st act (prior ++ [.refBind r ts base]) es ss
  | prior, .access a v :: es, s :: ss =>
    accessHeld c val st act prior a s && accessesHeldFrom c val st act (prior ++ [.access a v]) es ss
  | _, .access _ _ :: _, [] => true

/-- Whether each access of a row's records is at the written place of its
static access, resolved as the step makes it (`accessHeld`). -/
def accessesHeld (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) (evs : List RowEvent)
    (ss : List (SAccess Ty)) : Bool :=
  accessesHeldFrom c val st act [] evs ss

/-- The place an event forms for reference variable `x` it binds: a
formation's place, a range formation's base extended by its range step, or a
selection's payload field. -/
def Ev.formedPlace (c : Ctx Ty) (x : String) : Ev Ty → Option (RPlace Ty)
  | .formRef r p => if r == x then some p else none
  | .formRange r b lo hi =>
    if r == x then (c.body.placeTy c.tc b).map fun t => b.extend [.range t lo hi] else none
  | .selectRef p v bs => (bs.find? (·.1 == x)).map fun (_, i) => p.extend [.payload v i]
  | _ => none

/-- Check the bounds on the selection at formation [OP-4, REF-4]. A write
or rebinding can shorten the source after row entry. A ring's slot map
can wrap an out-of-bounds index, and `List.take` can truncate a range.
For an index into captured elements, `selStep` already uses checked lookup. -/
def formationStep (tc : TypeCells Ty) (val : Valuation) (st : Store) (sel : Sel)
    (s : StepR Ty) : Option Sel :=
  match sel, s with
  | .one _, .index _ i =>
    if (sel.len? st).any (fun n => decide (val i < n)) then selStep tc val st sel s else none
  | _, .range _ _ hi =>
    if (sel.len? st).any (fun n => decide (val hi ≤ n)) then selStep tc val st sel s else none
  | _, _ => selStep tc val st sel s

/-- Which store gives the descriptor at this formation [OP-4, REF-4]? The row
records the places of ordinary writes, without their values. Use the input
if no earlier access changed the descriptor, or the output if no later one
did. A row that writes it on both sides must split at a write. A segment
extent can depend on the whole value. A captured range carries its own
elements and needs no descriptor. -/
def formationStore (st store : Store) (accs : List Access) (count : Nat)
    (sel : Sel) (s : StepR Ty) : Option Store := do
  let .one q := sel | return st
  let reads : List Place := match s with
    | .index .. | .range .. | .page .. | .segAll .. | .part .. =>
      [q.below [Layout.len], q.below [Layout.head], q.below [Layout.cap]]
    | .segment .. => [q]
    | _ => []
  if reads.isEmpty then return st
  let changes := fun (a : Access) => a.writes && reads.any a.place.overlaps
  if !(accs.take count).any changes then return st
  guard (!(accs.drop count).any changes)
  return store

/-- Bindings resolved so far, newest first. The accesses matched by
`stepActs` have the same order and number as `evAccesses`, so the count
splits the actual accesses just before the next event. -/
structure RefPrefix (Ty : Type) where
  state : AState Ty
  index : Nat := 0
  count : Nat := 0
  refs : List PendingRef := []

def RefPrefix.lookup (pre : RefPrefix Ty) (x : String) : Option (Option Sel) :=
  (pre.refs.find? (·.name == x)).map PendingRef.selection

/-- Resolve a formation or a self-tail argument before the next event.
A descriptor can change between two bindings of the same variable. -/
def RefPrefix.resolveAt (pre : RefPrefix Ty) (c : Ctx Ty) (val : Valuation)
    (st store : Store) (act : ActId) (accs : List Access) : RPlace Ty → Option Sel :=
  let step := fun sel s => (formationStore st store accs pre.count sel s).bind fun view =>
    formationStep c.tc val view sel s
  resolvePlaceWith step c.body st act pre.lookup

/-- All payload binders of one event read the same earlier bindings.
Keep them in reverse order with their event's prefix length. -/
def eventRefs (c : Ctx Ty) (pre : RefPrefix Ty) (read : RPlace Ty → Option Sel)
    (e : Ev Ty) : List PendingRef :=
  e.boundRefs.foldl (fun ws x => ⟨x, pre.index + 1, (e.formedPlace c x).bind read⟩ :: ws) pre.refs

/-- Follow the events preceding a formation, retaining every selection,
including a failed one shadowed by a later write [REF-1, REF-4]. -/
def refsBefore (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (a : AState Ty) (accs : List Access) (es : List (Ev Ty)) : RefPrefix Ty :=
  es.foldl (fun (pre : RefPrefix Ty) e =>
    { state := (evStep c pre.state e).1
      index := pre.index + 1
      count := pre.count + (evAccesses c pre.state pre.index e).length
      refs := eventRefs c pre (pre.resolveAt c val st store act accs) e }) { state := a }

/-- A final formation writes only reference bindings. Its source uses
the preceding bindings and the descriptor in the output store. -/
def formationBase (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (pre : RefPrefix Ty) : RPlace Ty → Option Sel :=
  resolvePlaceWith (formationStep c.tc val store) c.body st act pre.lookup

/-- The ordered selections used by both the record and final store checks. -/
def formedRefs (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (a : AState Ty) (evs : List (Ev Ty)) (rows : List RowEvent) : List PendingRef :=
  let pre := refsBefore c val st store act a (RowEvent.accesses rows) evs.dropLast
  match evs.getLast? with
  | none => []
  | some e => eventRefs c pre (formationBase c val st store act pre) e

/-- Match each recorded binding against its own event and selection. -/
def refBindsMatch (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) (st0 : AState Ty)
    (evs : List (Ev Ty)) (rows : List RowEvent) (refs : List PendingRef) : Bool :=
  refWritesMatch c val st act st0 evs (RowEvent.accesses rows) refs.reverse rows

/-- Whether a held reference is the selection `sel`: a plain reference its
one place, a range reference its base and elements. -/
def Held.selects : Held → Sel → Bool
  | .ref q, .one p => q == p
  | .range b es, .elems b' es' => b == b' && es == es'
  | _, _ => false

/-- Each formation must succeed, even one a later binding replaces.
Each reference variable an event of a node binds (`Ev.boundRefs`)
holds, in the store `store` the step leaves, a reference that one of the
locations it is bound to selects in the store `st` before the step, and that
is exactly the selection captured at its last binding (`formedRefs`)
[REF-1]. A location may be a loop head's cover, which selects every place
under its anchor and no length, so the location alone does not fix the
reference. -/
def boundRefsHeld (c : Ctx Ty) (val : Valuation) (st : Store) (act : ActId) (st0 : AState Ty)
    (evs : List (Ev Ty)) (store : Store) (refs : List PendingRef) : Bool :=
  refs.all (·.selection.isSome) &&
  (evs.flatMap Ev.boundRefs).all fun x =>
    match store.root? (.binding act x), boundTargets c x st0 evs with
    | some h, some ls =>
      (match h.targets with
       | some ts => ls.any fun l => locHolds c.tc val st act l ts h.base
       | none => false) &&
      ((refs.find? (·.name == x)).bind PendingRef.selection).any h.selects
    | _, _ => false

/-- The reference argument captured in temporary `x`, and the state in
which the call forms it. Self calls use the enclosing signature, so each
argument index has the same mode at every capture [FN-10]. -/
def capturedRef? (c : Ctx Ty) (st0 : AState Ty) (evs : List (Ev Ty)) (x : String) :
    Option (AState Ty × RPlace Ty) := do
  guard (isArgName x)
  let (sa, args) ← tailCallArgs c st0 evs
  let i ← (List.range args.length).find? (tempName "arg" · == x)
  let .ref p ← args[i]? | none
  return (sa, p)

/-- Look for the last write of the temporary, newest first. A reference
write records the binding immediately after the access (`RowEvent.ofWrite`).
A whole write or consumption with no binding hides any previous one. -/
def recordedSelection (r : Root) (sel : Sel) : List RowEvent → Bool
  | [] => false
  | .refBind q ts base :: rest =>
    if q == r then selectionMatches ts base (some sel) else recordedSelection r sel rest
  | .access a _ :: rest =>
    !(a.writes && a.place == ⟨r, []⟩) && recordedSelection r sel rest

/-- A self-tail argument is resolved where it is captured, even if a
later event rebinds the source. Its temporary holds that selection and
has a fresh binding record in this row [REF-1, REF-4, FN-10]. -/
def tailArgsHeld (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId) (st0 : AState Ty)
    (evs : List (Ev Ty)) (rows : List RowEvent) : Bool :=
  match tailCallArgs c st0 evs with
  | some (_, args) =>
    let accs := RowEvent.accesses rows
    let prior := evs.takeWhile fun e => !e.isTail
    let pre := refsBefore c val st store act st0 accs prior
    let rev := rows.reverse
    (List.range args.length).all fun i =>
      match args[i]? with
      | some (.ref p) =>
        let r := Root.binding act (tempName "arg" i)
        (pre.resolveAt c val st store act accs p).any fun sel =>
          recordedSelection r sel rev && (store.root? r).any (·.selects sel)
      | _ => true
  | none => true

/-- An owned argument fits its parameter's type. A reference argument must
match a bounded static location in the input store `st` and hold the
selection of the actual argument at the call [REF-1, REF-4]. A cover can
include storage and its elements, so the parameter must also admit a
range when one is passed [TYPE-7]. A join can give the argument several
locations. Resolve it and check each range end in the store the row
leaves, so a binding made earlier in this node takes effect.
The call ends the row and `programArgsApart` keeps consumed arguments apart
from the reference. -/
def argsMatch (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId) (sa : AState Ty) :
    List Ty → List (Arg Ty) → List Held → Bool
  | [], [], [] => true
  | t :: ts, .own _ :: as, h :: hs =>
    (match h with
     | .owned v => fitsTy c.tc t v
     | _ => false) && argsMatch c val st store act sa ts as hs
  | t :: ts, .ref p :: as, h :: hs =>
    (match h.targets with
     | some ts' => (h.base.isNone || (c.tc.rangeElem? t).isSome) &&
         (resolve sa p).any fun l => locHolds c.tc val st act l ts' h.base
     | none => false) &&
      (resolvePlaceWith (formationStep c.tc val store) c.body store act (fun _ => none) p).any h.selects &&
      argsMatch c val st store act sa ts as hs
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

/-- The value taken at the marked access, even when the row changed
the target earlier. A consuming update passes exactly that value [OP-12]. -/
def updateArgMatches (rows : List RowEvent) (v : Owned) : Bool :=
  let taken : List (Option Held) := rows.filterMap fun
    | .access a old => if a.updateTarget then some old else none
    | .refBind .. => none
  match taken with
  | [some (.owned old)] => decide (v = old)
  | _ => false

/-- The first operand and the writeback name the place selected at the
call [OP-12]. A marked take records its old value and leaves a hole. A
copy leaves the value in place, since later consumptions are apart from
the target (`programArgsApart`). Its read follows the earlier events and
the accesses resolving the target, before any other argument's reads. -/
def updateMatches (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId) (st0 sa : AState Ty)
    (evs : List (Ev Ty)) (rows : List RowEvent) (p : RPlace Ty) (dest : Option Place) (v : Owned) : Bool :=
  match resolvePlace c.tc c.body val store act p with
  | some (.one q) =>
    dest == some q &&
      if targetConsumed c p then updateArgMatches rows v
      else
        let i := (nodeAccesses c st0 evs.dropLast).length + (resolveAccesses c sa p).length
        match (RowEvent.accesses rows)[i]?, store.get? q with
        | some a, some (.owned old) => a.kind == .read && a.place == q && decide (v = old)
        | _, _ => false
  | _ => false

/-- Whether the arguments a call or an update passes are its event's
(`argsMatch`), an update's first being its target's owned value, of the
callee's first parameter's type's shape, and each reference parameter's entry
target is the reference it takes (`entryArgsMatch`). -/
def callArgsMatch {P : Type} (c : Ctx Ty) (prog : Program Ty) (val : Valuation) (st store : Store) (act : ActId)
    (st0 : AState Ty) (evs : List (Ev Ty)) (rows : List RowEvent) (ctl : Control P) : Bool :=
  let sa := stateBeforeLast c st0 evs
  let entries := fun (f : Nat) (args : List (String × Held)) =>
    match prog[f]? with
    | some cb => entryArgsMatch cb args
    | none => false
  match ctl, evs.getLast? with
  | .call _ args _ _, some (.call f eargs _ _ false) =>
    argsMatch c val st store act sa (paramTys prog f) eargs ((args.take (paramTys prog f).length).map (·.2)) &&
      entries f args
  | .call _ args dest _, some (.update p f eargs _) =>
    (match paramTys prog f, args.take (paramTys prog f).length with
     | t :: ts, (_, .owned v) :: rest =>
       fitsTy c.tc t v && updateMatches c val store act st0 sa evs rows p dest v &&
         argsMatch c val st store act sa ts eargs (rest.map (·.2))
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

/-- Whether, after a step whose node ends with a self transfer, each
parameter holds what the transfer passes it [FN-10]: a value parameter a
value of its declared type's shape (`holdsFitExcept`, with no place exempt),
and a reference parameter the reference its argument temporary held in the
store `st` before the step. The state after the transfer's node holds no
parameter live, so `fitsAfter` reads none of them. -/
def transferLeaves (c : Ctx Ty) (st store : Store) (act : ActId) (evs : List (Ev Ty)) : Bool :=
  match evs.getLast? with
  | some (.transfer _ _) =>
    (List.range c.body.params.length).all fun i =>
      match c.body.params[i]? with
      | some (x, t, .own) => holdsFitExcept c.tc store t (Place.binding act x) []
      | some (x, _, .ref) =>
        (match store.root? (.binding act x), st.root? (.binding act (tempName "arg" i)) with
         | some a, some h => a.sameRef h
         | _, _ => false)
      | none => true
  | _ => true

/-- Whether a selection a reference of type `t` holds is of `t`'s shape but at
the places of `holes` (`holdsFitExcept`): a reference's place holds a value of
type `t`, and a range requires a type admitting selected elements
(`TypeCells.rangeElem?`) with a fitting value at each element. -/
def selFitsExcept (tc : TypeCells Ty) (store : Store) (holes : List Place) (t : Ty) : Option Sel → Bool
  | some (.one q) => holdsFitExcept tc store t q holes
  | some (.elems _ es) =>
    match tc.rangeElem? t with
    | some e => es.all fun q => holdsFitExcept tc store e q holes
    | none => false
  | none => false

/-- Live own-mode bindings have their declared shapes. -/
def liveFit (tc : TypeCells Ty) (store : Store) (b : Body Ty) (act : ActId) (holes : List Place) (a : AState Ty) :
    Bool :=
  a.live.all fun x =>
    match b.decl? x with
    | some (t, .own) => holdsFitExcept tc store t (Place.binding act x) holes
    | _ => true

/-- The reference parameters the row reaches select values of their types on entry. -/
def entryTargetsFit (tc : TypeCells Ty) (store : Store) (b : Body Ty) (act : ActId) (holes : List Place) : Bool :=
  b.params.all fun (x, t, m) =>
    m == .own || !b.inRow x || selFitsExcept tc store holes t (rootSel store act (.refParam x))

/-- Each argument temporary present has its parameter's mode and shape. -/
def temporariesFit (tc : TypeCells Ty) (store : Store) (b : Body Ty) (act : ActId) (holes : List Place) : Bool :=
  let fit := fun (t : Ty) (q : Place) => holdsFitExcept tc store t q holes
  let selFits := selFitsExcept tc store holes
  (store.activationRoots act).all fun r =>
    match r with
    | .binding _ x =>
      !isArgName x ||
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
    | _ => true

/-- Whether the values of activation `act` of body `b` are of their types'
shapes (`fitsTy`) against the analysis's state `a`, but at the places of
`holes`, which pending steps write: each own-mode binding `a` holds live holds
a value of its declared type; the target each reference parameter the body's
row reaches (`Body.inRow`) was passed on entry is a place, or elements,
holding values of its referent or element type (`selFitsExcept`); and each
argument temporary of a self-tail call holds, for parameter `i` of
`b`, an owned value of its type or a reference to places holding values of its
referent or element type. No value holds a reference [EXEC-1], and a window's
shape is its whole state [WIN-1]. -/
def fitsIn (tc : TypeCells Ty) (store : Store) (b : Body Ty) (act : ActId) (holes : List Place) (a : AState Ty) :
    Bool :=
  liveFit tc store b act holes a && entryTargetsFit tc store b act holes && temporariesFit tc store b act holes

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

/-- Whether a step's own actions match its node's accesses and control,
judged against the state `st0` on entry to the node. A claim [SHARE-3]
cannot write a reference, even if the binding leaves scope in this row.
It records no binding. A formation [REF-1], capture of a reference argument
and handoff to its parameter [FN-10] each need a new binding even if the
target stays the same.
Each access is at the written place of its node's access as the step
resolves it then (`accessesHeld`), and at a place its locations select
(`accessesMatch`). -/
def stepActs {P : Type} (c : Ctx Ty) (fn : Nat) (prog : Program Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Valuation) (st : Store) (act : ActId) (st0 : AState Ty) (node : Node Ty) (store : Store)
    (evs : List RowEvent) (ctl : Control P) : Bool :=
  let capturesRef := fun (q : Place) =>
    match q with
    | ⟨.binding a x, []⟩ => a == act && (capturedRef? c st0 node.evs x).isSome
    | _ => false
  (evs.all fun
    | .access a value =>
      !a.claim || ((value.bind Held.targets).isNone &&
        !(node.evs.any (fun e => e.boundRefs.any fun x => a.place == Place.binding act x) ||
          capturesRef a.place ||
          (node.transfers && c.body.params.any fun (x, _, mode) =>
            mode == .ref && a.place == Place.binding act x)))
    | .refBind .. => true) &&
    accessesHeld c val st act evs (nodeAccesses c st0 node.evs) &&
    accessesMatch c.tc val st act ctl.pendingDest (RowEvent.accesses evs) (nodeAccesses c st0 node.evs) &&
    controlMatches c fn prog nodeOf val st0 node.evs store act ctl

/-- A frame waiting for a callee has no references prepared for its
own self transfer [FN-10]. Even an empty range captures a base. -/
def noPreparedRefs (store : Store) (act : ActId) : Bool :=
  store.roots.all fun
    | (.binding a name, h) => a != act || !isArgName name || h.targets.isNone
    | _ => true

/-- The caller suspends after all the events of a call or update. -/
def Control.canSuspend {P : Type} (ctl : Control P) (store : Store) (act : ActId) : Bool :=
  match ctl with
  | .call .. => noPreparedRefs store act
  | _ => true

/-- Whether what a step leaves is what its node gives: the references it
writes and passes are those the node forms (`refBindsMatch`,
`callArgsMatch`), each reference variable the node binds holding one
(`boundRefsHeld`), a self transfer passing each parameter what its argument
temporary held and each reference parameter's entry target with it
(`transferLeaves`, `entryHeld`), the values it leaves, passes and returns
are of their types' shapes (`callArgsMatch`, `fitsAfter`, `retFits`), judged
against the state after the node's events, and a self-tail call's argument
temporaries hold what its reference arguments' places name
(`tailArgsHeld`). A suspending row leaves none of these references
(`Control.canSuspend`). -/
def stepLeaves {P : Type} (c : Ctx Ty) (prog : Program Ty) (val : Valuation) (st : Store) (act : ActId)
    (st0 : AState Ty) (node : Node Ty) (store : Store) (evs : List RowEvent) (ctl : Control P) : Bool :=
  let refs := formedRefs c val st store act st0 node.evs evs
  refBindsMatch c val st act st0 node.evs evs refs &&
    boundRefsHeld c val st act st0 node.evs store refs &&
    callArgsMatch c prog val st store act st0 node.evs evs ctl &&
    entryHeld c store act node.evs &&
    transferLeaves c st store act node.evs &&
    fitsAfter c store act st0 node.evs ctl.pendingDest.toList &&
    retFits c ctl &&
    tailArgsHeld c val st store act st0 node.evs evs &&
    ctl.canSuspend store act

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

/-- The captured symbols the references a state holds valid name in the known
prefixes of their locations (`StepR.syms`): the symbols whose values a frame's
agreement with the state reads (`frameAgrees`). -/
def AState.heldSyms (a : AState Ty) : List Sym :=
  a.holders.flatMap fun h =>
    if h.invalid.isSome then [] else h.targets.flatMap fun l => l.known.steps.flatMap StepR.syms

/-- A step of a run keeps the values of the captured symbols a frame's
agreement reads: a frame that waits keeps the value of every symbol, and the
first frame of a strand keeps the value of each symbol that a reference the
analysis holds valid on entry to its node names (`AState.heldSyms`), against
the frame of the same activation in the machine the step starts from. A
captured symbol keeps the value its formation read [REF-1], and a step may
give a symbol no valid reference names a new value, as one formation of a
loop's body does in each iteration. It holds where the code gives each
formation its own symbols. -/
def CapturesKept {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m m' : Machine P) (s t t' : StrandId) (st st' : Strand P) (g g' : Frame P),
    Reaches c env (Machine.start c) m → stepBy c env m s = some m' →
    m.strand? t = some st → g ∈ st.frames → m'.strand? t' = some st' → g'.act = g.act →
    (∀ rest, st'.frames = g' :: rest → ∀ fn j b a, nodeOf g'.point = some (fn, j) → prog[fn]? = some b →
      (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) → ∀ i ∈ a.heldSyms, val m' g' i = val m g i) ∧
    (∀ g0 rest, st'.frames = g0 :: rest → g' ∈ rest → val m' g' = val m g)

/-- The subscript cells are lawful: a cell that says distinct offsets select
distinct slots (`injective`) does so below a window's length whenever the
length is at most the capacity, the form of part L3's `SlotMapInjective`. -/
def LawfulSubscripts (tc : TypeCells Ty) : Prop :=
  ∀ t, (tc.subscript t).injective = true → ∀ h c n, n ≤ c →
    ∀ i k, i < n → k < n → (tc.subscript t).slot h c i = (tc.subscript t).slot h c k → i = k

/-- The `len` a storage value stores, its part 0 [WIN-1]. -/
def storedLen : Owned → Option Nat
  | .agg _ _ (.full (.int _ _ n) _) => some n.toNat
  | _ => none

/-- The cells of the type property table chapter 7 reads are lawful
[TYPE-12]: every offset within capacity maps inside it, even for a cell
that promises no injectivity (`LawfulSubscripts` governs injectivity).
A type whose row gives a range kind, is paged or is a run of segments
has an injective slot map, so that the elements a range, a page, a
segment or `all` selects are distinct slots. A segment's extent in a
run of segments of [WIN-1]'s shape lies within its `len` [OP-4].
Construction fixes the boundaries [OP-13, REF-4]. Editing an element or
any part of it preserves every extent, even while a take leaves a hole.
Replacing the entire run may give it different boundaries.
No primitive type is a handle [TYPE-1], so a primitive value owns
nothing where a binding stays live or is overwritten (`scopesClosed`,
`resultsLandDead`). Part L3, which models the table, discharges these facts. -/
def LawfulCells (tc : TypeCells Ty) : Prop :=
  LawfulSubscripts tc ∧
  (∀ t, (tc.elem t).isSome = true → ∀ h c i, i < c → (tc.subscript t).slot h c i < c) ∧
  (∀ t, tc.rangeKind t ≠ none → (tc.subscript t).injective = true) ∧
  (∀ t, 0 < tc.pageSize t → (tc.subscript t).injective = true) ∧
  (∀ t, tc.segmented t = true → (tc.subscript t).injective = true ∧
    (∀ (v : Owned) (i a b : Nat), windowShaped tc t v = true → tc.segmentExtent t v i = some (a, b) →
      ∃ n, storedLen v = some n ∧ a ≤ b ∧ b ≤ n) ∧
    ∀ (v v' : Owned) (j : Nat) (rest : Path) (w : Option Owned),
      v.setAt (Layout.slots :: j :: rest) w = some v' → ∀ i, tc.segmentExtent t v i = tc.segmentExtent t v' i) ∧
  (∀ t, tc.primitive t = true → tc.handle t = false)

omit [DecidableEq Ty] in
/-- A slot edit preserves both the extent of each segment and which indices have one. -/
theorem LawfulCells.segmentExtent_setAt {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (ht : tc.segmented t = true) {v v' : Owned} {j : Nat} {rest : Path} {w : Option Owned}
    (edit : v.setAt (Layout.slots :: j :: rest) w = some v') (i : Nat) :
    tc.segmentExtent t v i = tc.segmentExtent t v' i :=
  (h.2.2.2.2.1 t ht).2.2 v v' j rest w edit i

omit [DecidableEq Ty] in
/-- The capacity bound supplied by the type table, independent of injectivity. -/
theorem LawfulCells.slot_lt {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (he : (tc.elem t).isSome = true) (head cap i : Nat) (hi : i < cap) :
    (tc.subscript t).slot head cap i < cap := h.2.1 t he head cap i hi

omit [DecidableEq Ty] in
/-- A primitive type cannot be a handle type [TYPE-1]. -/
theorem LawfulCells.primitive_not_handle {tc : TypeCells Ty} (h : LawfulCells tc) (t : Ty)
    (ht : tc.primitive t = true) : tc.handle t = false := h.2.2.2.2.2 t ht

/-- Code `c` realizes the accepted program `prog`, whose nodes are formed,
whose edges are the structural graph's, whose scopes agree where its edges
meet, whose controls write results only over places that own nothing and
whose rows name only reference parameters (`programFormed`), whose calls
keep a consumed argument apart from the others
(`programArgsApart`), whose events and place steps are typed (`callsTyped`),
whose calls pass a self transfer only its reference parameters' places
(`tailArgsFromParams`), stay within their effect rows (`rowsCover`), record
their callees' substituted `writes` entries as their written paths
(`writesFromRows`) and keep a written entry apart from another parameter's
(`refArgsApart`), these six part L6's, whose calls bind distinct names and
whose source names avoid the machine's bindings (`namesFormed`), and which write no measure
and take no reference to one (`measuresKept`): its entry is the entry function's node 0, an entry that
takes no parameter (`entryTakesNothing`), every step of a running frame
realizes the frame's node under the valuation `val` gives the run's captured
symbols there, every creation carries its type's walk
(`CreationsWalkTheirType`), each step keeps the values of the captured
symbols the frames' agreement reads (`CapturesKept`), and the type cells it
is judged under are lawful (`LawfulCells`). The valuation is given with the
code, and parts L8 and L9 discharge `CapturesKept` as they do `ProvesHolds`;
part L3 discharges `LawfulCells`. Each is a conjunct here, beside the others
every statement takes, so that every statement about runs has it. -/
def RealizesProgram {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : Prop :=
  accepted tc pr prog = true ∧ programFormed tc pr prog = true ∧ programArgsApart tc pr prog = true ∧
  callsTyped tc prog = true ∧ tailArgsFromParams tc pr prog = true ∧
  rowsCover tc pr prog = true ∧ writesFromRows prog = true ∧ refArgsApart tc pr prog = true ∧
  namesFormed prog = true ∧ measuresKept tc pr prog = true ∧
  nodeOf (Code.entry c) = some (0, 0) ∧ entryTakesNothing prog = true ∧
  (∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P), RunningFrame c env m s st f →
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc (val m f) prog nodeOf pr fn j m.store f.act
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true) ∧
  CreationsWalkTheirType c env tc prog nodeOf ∧ CapturesKept c env tc pr prog nodeOf val ∧ LawfulCells tc

/-- The state's facts are true where they are proved: every question the
derivation answers yes at a frame's node holds in the machine's store, under
the run's valuation. Parts L8 and L9 discharge it. -/
def ProvesHolds {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat),
    RunningFrame c env m s st f → nodeOf f.point = some (fn, j) →
    ∀ q, pr fn j q = true → q.holds tc (val m f) m.store f.act = true

/-- Whether a store holds each named constant a body of the program declares,
with a value of its declared type's shape: a reference may name a path rooted
at a named constant [REF-1], and a valid reference selects a place of its
type's shape. The statements take it of the store an execution starts with,
where a constant is bound before any step [CONST-2], and no step writes a
constant (`Access.admitted`). The machine's start (`Machine.start`) holds no
constant yet, so this holds of the start of a run of a program whose bodies
declare none, and of no other until the start holds the program's
constants. -/
def constantsHeld (tc : TypeCells Ty) (prog : Program Ty) (st : Store) : Bool :=
  prog.all fun b => b.consts.all fun (c, t) =>
    match st.get? ⟨.constant c, []⟩ with
    | some (.owned v) => fitsTy tc t v
    | _ => false

/-- The premises of every statement about runs of this part: the code
realizes the accepted program, the state's facts hold where proved, the run
keeps its trace, it has no race [EXEC-4], which part L12 proves of an accepted
program, and the store the execution starts with holds the program's named
constants (`constantsHeld`), so every store it reaches does
(`constantsHeld_reached`). -/
def RunPremises {C P : Type} [Code C P] (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : Program Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  RealizesProgram c env tc pr prog nodeOf val ∧ ProvesHolds c env tc pr nodeOf val ∧
    Reaches c env (Machine.start c) m ∧ m.record = true ∧ ¬ Race m.trace ∧
    constantsHeld tc prog (Machine.start c).store = true

end Kernel
