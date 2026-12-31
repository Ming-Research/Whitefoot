module

public import Whitefoot.StateSourceCode

/-!
# The requirements a call owes, derived in the caller's state (REL-6, part L8)

At each call a program makes, REL-6 owes each requirement of the callee,
with the call's arguments for the callee's parameters, derived by the one
derivation in the state at the call [REL-6, DER-1]. Part L8's symbolic code
records each call at its continuation point (`Into.continuation`): the
call's point, the acts that evaluate its arguments, and what the call is
given. A call that `spawn` starts owes them at its start, where the starting
strand evaluates the arguments [WAIT-3]. The code records it there
(`SrcCode.starts`). Its join is a continuation too, which only gives a
binding statement the result and the postconditions [CALL-6]: by then the
state may know more than it did at the start, such as what another join gave.
`callRejections` checks the requirements of these calls (`SrcCode.owedCalls`),
and after them the type invariants each callee's parameters carry [REL-3].
Before using it for source acceptance, check the flow into each reachable
point, and match source calls against the same list. An incomplete
projection gives no source verdict, and neither does one with a step that is
not formed (`unformedSteps`).
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-- The edges a point needs, by their number, and the ends of its activation,
where the statement's form says them [STATE-1, STATE-4]. A test needs an
edge for each outcome, both of a conditional and every arm of a `match`, which
has one at least [GRAM-4]. A
conditional and a `match` test their value at `testPhase`. A propagation, from
the point that has its operand's value, needs the edge of a success, and that
of a failure where the return the failure makes goes on (`leavesVia`) [ERR-3]. A return needs its edge where
it goes on too, or where its expression enters a function or makes an object
first, one expression of a result list at a time (`listStage?`), as does the
join of the calls its activation started (phase 14). Where
one of these ends the activation, and at the release that ends one (phase 4),
the end is needed. -/
def neededEdges (prm : RowParams) (src : Source) (f : SourceFn) (s : Tree) (p : SourcePt) :
    Option (List Nat × List Nat) :=
  let stmt := s.stmt
  let scope := scopeAt f p.pos
  let tests := p.phase == testPhase prm src p.fn scope stmt
  -- The second row of a statement that moves a part is its phase-0 row.
  let own := if p.phase == afterPartMove then 0 else p.phase
  let ends := p.phase == 0 && (partMove? scope stmt).isSome
  let goesOn := (leavesVia prm f stmt { p with phase := own }
    (takenAt prm src p.fn f.body stmt p.pos own)).isSome
  match (testKind? stmt).getD stmt.prod, p.phase with
  | _, 4 => some ([], [0])
  | _, 14 => some ([0], [])
  | _, 9 => some (if goesOn then ([0], []) else ([], [0]))
  | "for_stmt", 2 => some ([0, 1], [])
  | "if_stmt", _ => if tests then some ([0, 1], []) else none
  | "match_stmt", _ => if tests then some (List.range (max 1 (armsOf stmt).length), []) else none
  | "let_stmt", _ => (propagated? stmt).bind fun e =>
      if p.phase != valuePhase prm src p.fn scope stmt (some e) then none
      else some (if goesOn then ([0, 1], []) else ([0], [1]))
  | "return_stmt", _ =>
      let first := own == 0 && (stmt.kids.filter (·.prod == "expr")).any fun e =>
        callsFunction prm src p.fn e || (objectOf prm src e).isSome
      let transfer := match stmt.kids.filter (·.prod == "expr") with
        | [e] => (tailArgs prm src f e).isSome
        | _ => false
      if transfer && !ends && (own == 0 || own == 16) then
        some (if own == 0 && startsWhole f.body then ([0], []) else ([], [0]))
      else if (listStage? prm src p.fn stmt p.phase).isSome then some ([0], [])
      else if ends then none else some (if goesOn || first then ([0], []) else ([], [0]))
  | _, _ => none

/-- Points where the symbolic projection stops short [STATE-1, STATE-4].
Start with every function entry and follow the destinations of the
reachable edges recorded by `buildFn`. Each needs a state, and the edges and
ends its statement's form asks (`neededEdges`): an end has to be listed among
the code's (`SrcCode.exits`) with its point in the table, since the returned
value and what it is made of are judged there. Every other point must
continue. -/
def incompleteFlow (prm : RowParams) (src : Source) (c : SrcCode σ) (states : List (SPt × State σ)) :
    List SourcePt :=
  let entered := (src.fns.map entryOf ++ c.arrivals.map (·.1.2)).eraseDups
  entered.filter fun p =>
    if (states.lookup (SPt.of p)).isNone then true
    else
      match (src.fn? p.fn).bind (fun f => (stmtAt f.body p.pos).map (f, ·)) with
      | none => true
      | some (f, s) =>
        let edges := c.arrivals.flatMap fun (key, es) => if key.1 == p then es else []
        match neededEdges prm src f s p with
        | some (ks, exits) => !(ks.all fun k => edges.any (·.choice == some k)) ||
            !(exits.all fun k => c.exits.any fun x =>
              x.arrive.src == p && x.arrive.choice == some k && c.table.any (·.1 == x.point))
        | none => edges.isEmpty

/-- Every continuation of a symbolic code, in the code's order: its point, the
acts that evaluate the call's arguments and what the call is given. -/
def SrcCode.continuations (c : SrcCode σ) : List (SPt × List (Act σ) × CallInfo σ) :=
  c.order.filterMap fun q =>
    match SymCode.into c q with
    | .continuation p before info _ => some (p, before, info)
    | _ => none

/-- Every call that owes its callee's requirements, where it owes them
[REL-3, REL-6]: each continuation of an ordinary call, then each start of a
call. The continuation at a start's join (phase 5) owes nothing. -/
def SrcCode.owedCalls (c : SrcCode σ) : List (SPt × List (Act σ) × CallInfo σ) :=
  c.continuations.filter (·.1.phase != 5) ++ c.starts

/-- Calls missing from the list that `callRejections` visits [REL-3, REL-6].
Read the sites from each statement's own syntax, independently of the
edges that argument evaluation can project. A call of a function has to be
listed even when its declaration could not be read, and so has one of a
library or host function, by the name of the instance the call names, or as
written where it names none.
Operations executed directly by the rows owe a check here only if their
declaration has requirements or type invariants at its boundary.
Match each occurrence once by caller, position and resolved callee: a
statement that moves a part calls from its second row, and a result list that
holds a call has a phase for each of its expressions (`listStage?`). -/
def missingCalls (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ) :
    List (SPt × String) :=
  let written : List (SPt × String) := src.fns.flatMap fun f =>
    (fnPositions f).flatMap fun pos =>
      match stmtAt f.body pos with
      | none => []
      | some s =>
        let p : SPt := { fn := f.name, pos }
        s.stmt.own.filterMap fun call =>
          if call.prod != "call" then none
          else
            match resolveCall prm src call with
            | .function g => some (p, g)
            | .operation row =>
              if (sp.declared row).any (fun d => !d.contract.requires.isEmpty ||
                  !(invariantPositions σ.toRelSetting d.ctx).isEmpty) then some (p, row) else none
            | .external g => some (p, ((instanceAt prm f.name call).map (·.name)).getD g)
            | .unresolved why => some (p, why)
            | _ => none
  c.owedCalls.foldl (fun (pending : List (SPt × String)) (p, _, info) =>
    pending.erase ({ p with phase := if p.phase == afterPartMove || p.phase == 16 || 20 ≤ p.phase then 0 else p.phase }, info.callee))
    written

/-- Check the source projection against the targets that `callReadMap`
actually writes [CALL-6, STATE-3]. Each outgoing edge, one that ends the
activation among them, must record the write,
whose roots the arrival finds by the reference's value (`writtenRoots`), one
root for each of its targets. A write of a selection is recorded as one of the
whole referent is: the arrival's input is the root's content after the call,
of which the call's version takes the selected places. -/
def writesRecorded (c : SrcCode σ) (p : SPt) (st : State σ) (info : CallInfo σ) : Bool :=
  let writes := callWrites σ info st.canon
  if writes.isEmpty then true
  else
    let edges := (c.arrivals.flatMap fun (key, es) => if SPt.of key.1 == p then es else []) ++
      (c.exits.map (·.arrive)).filter fun e => SPt.of e.src == p
    !edges.isEmpty && writes.zipIdx.all fun ((ref, _), i) =>
      let targets := st.targetsOf st.nodes.length ref
      !targets.isEmpty &&
        edges.all fun e => e.result == some info.result &&
          e.writes.any fun (ver, r) => ver == info.writeName i && st.canon r == ref

/-- A continuation supplies a usable caller state only if its argument
acts are formed, the evaluated arguments match the declaration and
the arrival records each substituted write [CALL-6]. No binding in scope has the
name of a constant of the setting: the callee's clauses are asked in the
caller's state, where a binding of that name would be read for the constant.
TYPE-6 refuses such a binding only beside a constant live where it is declared.
It accepts one beside another function's const generic or another module's
constant of its spelling, so the reader has to give those constants names no
binding has (`ChapterInput.consts`), or this refuses a program the specification
accepts. The same is asked of a start, which writes nothing: WAIT-3 passes every
argument by value. The acts use no reference they could have ended
(`State.temporariesKept`), which is asked here for a start, whose acts no edge into a
point has. -/
def unformedCalls (c : SrcCode σ) (states : List (SPt × State σ)) : List (SPt × String) :=
  (c.continuations ++ c.starts).filterMap fun (p, before, info) =>
    let formed := (states.lookup p).any fun st =>
      let here := st.applyAll before
      st.actsFormed before && info.argumentsFormed here && writesRecorded c p here info &&
        (here.bindingsApart (here.names.map (·.1)) && st.temporariesKept [] before)
    if formed then none else some (p, info.callee)

/-- The points whose state a step does not give: the transfer into the point
is not formed in the states before it (`SymCode.formedAt`), so what its state
holds need not be true at an arrival. Such a program has no verdict. -/
def unformedSteps (c : SrcCode σ) (derives : State σ → Obligation → Bool) (states : List (SPt × State σ)) :
    List SPt :=
  c.order.filter fun p => !SymCode.formedAt c derives (fun q => states.lookup q) p

/-- An ordered symbolic code without an unformed step is formed. -/
theorem codeFormed_of {c : SrcCode σ} {derives : State σ → Obligation → Bool} (ordered : SymCode.Ordered c)
    (h : unformedSteps c derives (statesOf c derives) = []) : CodeFormed σ c derives := by
  refine ⟨ordered, fun p hp => ?_⟩
  have hn : ¬ (!SymCode.formedAt c derives (stateAt c derives) p) = true := List.filter_eq_nil_iff.1 h p hp
  cases hb : SymCode.formedAt c derives (stateAt c derives) p with
  | true => rfl
  | false =>
    rw [hb] at hn
    exact absurd rfl hn

/-- The state with a binding of its own for the value `v`, and the term that
reads it, the literal itself for a literal: a derivation reads a relation by
the names in scope. The binding's root and version are named after `root` and
`ver`, the root apart from every root the state's nodes read, so no node's
content reads the place of a root that has none, and from every root a name
reads, so no name but the binding's own comes to have a value. Only a judgment
sees it. -/
def State.bindOperand (st : State σ) (root ver v : String) : State σ × Term :=
  match st.termOf v with
  | .name x =>
    let r := st.unused root (st.names.map (·.1) ++ st.names.map (·.2) ++ st.nodeRoots)
    (st.declare r r x (st.unused ver [r]), .name r)
  | literal => (st, literal)

/-- The caller's view and the terms substituted at the call [REL-3, REL-6].
`State.valuesFor` reads binding names. Give each nonliteral a fresh binding
to its evaluated value, so a later argument can change the original root
without changing that value. For a reference this preserves the captured
path and reads its target at the version just before the call. Each
binding's root is named apart from the roots the state's nodes read
(`State.bindOperand`), as the exit's view names its roots (`exitView`). -/
def callArgView (st : State σ) (info : CallInfo σ) : State σ × List Term :=
  info.contract.params.foldr (fun x (acc : State σ × List Term) =>
    let (view, args) := acc
    match info.values.lookup x <|> info.refs.lookup x with
    | some v =>
      let (view, arg) := view.bindOperand ("call argument " ++ x) ("call version " ++ x) v
      (view, arg :: args)
    | none => (view, .name ("%unpassed " ++ x) :: args)) (st, [])

/-- The callee's signature as its caller reads it: a parameter is a reference
where its type has a referent. -/
def CallInfo.sig (info : CallInfo σ) : EntrySig σ :=
  { fn := info.callee, contract := info.contract, ctx := info.ctx,
    params := info.ctx.params.map fun (x, ty) => (x, ty, (σ.referent ty).isSome) }

/-- What a call owes, in REL-3's order: the callee's written requirements,
then the type invariants its parameters carry. -/
def CallInfo.owed (info : CallInfo σ) (args : List Term) : List Obligation :=
  owedAtCall info.contract args ++ invariantsOwedAtCall σ info.sig args

-- spec REL-6 4e37cfe44de95632
-- spec REL-6 c2ff1bbd001b0b01
-- spec REL-6 f1ddeebb896af379
/-- The REL-6 rejection of one call, if it has one: the first requirement of
its callee (`CallInfo.owed`), that the one derivation does not derive in
the state at the call after the acts that evaluate its arguments. Where the
call's point has no state, nothing is derived there, so the call's first
requirement is named. -/
def callRejection (derives : State σ → Obligation → Bool) (here : Option (State σ)) (before : List (Act σ))
    (info : CallInfo σ) : Option Rejection6 :=
  match here with
  | some st =>
    let (view, args) := callArgView (st.applyAll before) info
    rejectAt (stateDerivation σ derives) view info.site (info.owed args)
  | none =>
    (info.owed (info.contract.params.map fun x => .name ("%unpassed " ++ x))).head?.map
      fun o => { site := info.site, obligation := o }

/-- The REL-6 rejections of every call of a symbolic code that owes
requirements (`SrcCode.owedCalls`): each call whose callee's requirements are
not all derived in its caller's state names the first that is not. -/
def callRejections (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List Rejection6 :=
  c.owedCalls.filterMap fun (p, before, info) => callRejection derives (stateAt c derives p) before info

end Kernel
