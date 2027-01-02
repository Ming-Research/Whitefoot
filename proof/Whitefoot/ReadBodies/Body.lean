module

public import Whitefoot.ReadBodies.Stmts
public import Whitefoot.ReadBodies.Life
public import Whitefoot.RelRead
public import Whitefoot.StateJoin
public import Whitefoot.StateSources
public import Whitefoot.InvariantReads

/-!
# The body of a function (GRAM-13, STOR-3, PRF-1)

The nodes of a body are those of the points its rows can take, in one forward
order: a statement's points before its blocks, the blocks, then its points
after them. The joins due at a statement stand before it, and those due at a
block's end after the block's last statement [WAIT-3]. An edge that goes to no
later node is a loop's backedge.

A node lists what the relations at it read (`InvariantReadsListed`): a loop's
invariants, its separation certificate and its endpoints at the node its header
is, a local invariant and its certificate at the node after it, or, at the end
of a block, at the node that leaves the block, after its events.
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

/-- A point of a function. -/
abbrev BodyPt := SPos × Nat

/-! ## The order of the points -/

/-- The points of the joins due at a place of a block: one for each start,
then the one that goes on from the last of them. -/
def joinPoints (body : List Tree) (b : SPos) (ss : List Tree) (key : Option Nat) : List BodyPt :=
  let js := joinsAt body b ss key
  js.map (fun j => (b ++ [j], 5)) ++ (js.getLast?.map fun j => (b ++ [j], 6)).toList

/-- The phases of a statement's points before its blocks and after them, each
in an order that only a loop's backedge goes against. -/
def phasesOf (s : Tree) : List Nat × List Nat :=
  let s := s.stmt
  let leaves := (List.range (max 2 (blocksOf s).length)).map leavePhase
  match s.prod with
  | "for_stmt" => ([0, 2, leavePhase 0], [3, leavePhase 1])
  | "atomic_stmt" => ([0], [7, 8])
  | "return_stmt" =>
    let stages := (List.range (2 * (s.kids.filter (·.prod == "expr")).length)).map (20 + ·)
    ([0, 16, afterPartMove] ++ stages ++ [1, 17, 12, 13, 14, 9, 4], [])
  | _ => ([0, afterPartMove, discardPhase, 15, 1] ++ leaves ++ [12, 13, 14, 9, 4], [])

/-- The points of a block in order. `fuel` bounds the nesting. -/
def orderIn (body : List Tree) : Nat → List Tree → SPos → List BodyPt
  | 0, _, _ => []
  | fuel + 1, ss, b =>
    (((List.range ss.length).zip ss).flatMap fun (i, s) =>
      let p := b ++ [i]
      let (before, after) := phasesOf s
      let blocks := blocksOf s
      joinPoints body b ss (some i) ++ before.map (p, ·) ++
        ((List.range blocks.length).zip blocks).flatMap (fun (k, blk) => orderIn body fuel blk (p ++ [k])) ++
        after.map (p, ·)) ++ joinPoints body b ss none

/-- Every point a body's rows may take, in order. -/
def bodyOrder (body : List Tree) : List BodyPt := orderIn body (Tree.sizeList body) body []

/-! ## The points a body reaches -/

/-- A point with no reading, and why. -/
structure UnreadPoint where
  fn : String
  pos : SPos
  phase : Nat
  why : Unread
  deriving Repr, DecidableEq, Inhabited

/-- The nodes of a body in the making: its points in order, each with its own. -/
abbrev Drafts (Ty : Type) := List (BodyPt × List (Draft Ty))

/-- The points an edge of a node goes to. -/
def Draft.points (d : Draft Ty) : List BodyPt :=
  d.next.filterMap fun
    | .point q ph _ => some (q, ph)
    | .part _ => none

/-- The points reached from `todo`, with those among them that have no
reading. -/
def reachedGo (read : BodyPt → Except Unread (List (Draft Ty))) :
    Nat → List BodyPt → List BodyPt → List (BodyPt × Unread) → List BodyPt × List (BodyPt × Unread)
  | _, [], seen, bad => (seen, bad)
  | 0, p :: _, seen, bad => (seen, bad ++ [(p, .form "more edges than the body's points give")])
  | fuel + 1, p :: todo, seen, bad =>
    if seen.contains p then reachedGo read fuel todo seen bad
    else match read p with
      | .ok ds => reachedGo read fuel (ds.flatMap Draft.points ++ todo) (p :: seen) bad
      | .error why => reachedGo read fuel todo (p :: seen) (bad ++ [(p, why)])

/-- The first node of a point as a reading that starts from `m` gives it. -/
def readPoint (inp : Inputs Ty) (f : SourceFn) (types : BodyTypes Ty) (p : BodyPt) (m : Made Ty) :
    Except Unread (Made Ty) := do
  let (_, m') ← (pointNodes inp f types p.1 p.2).run { m with evs := [], done := [] }
  return m'

/-! ## What relations read -/

/-- The places a relation's terms read, by the names in scope where it is
written. A name bound in the relation, or that no binding has, is none. -/
def readPlaces (scope : List (String × String)) (us : List ReadUse) : List (RPlace Ty) :=
  us.filterMap fun u =>
    if u.scope.any (·.var == u.root) then none else (scope.lookup u.root).map u.placeOf

/-- What the relations an edge passes read: a local invariant with the steps of
its certificate, or a loop's header. -/
def passedReads (f : SourceFn) : Passed → Except Unread (List (RPlace Ty))
  | .invariant p => do
    let some i := (stmtAt f.body p).bind fun s => RelRead.localInvariant s.stmt
      | throw (.form "an invariant statement of no form")
    return readPlaces (scopeAt f p) ((Stated.rel i.rel).readUses ++ (i.certificate.getD []).flatMap ProofUse.readUses)
  | .header q => do
    let some s := (stmtAt f.body q).map (·.stmt) | throw (.form "a header of no loop")
    let some invs := (s.kids.filter (·.prod == "header_invariant")).mapM RelRead.headerInvariant
      | throw (.form "a header invariant of no form")
    let steps := ((RelRead.separation s).map (·.steps)).getD []
    if (s.kids.any (·.prod == "apart_clause")) && (RelRead.separation s).isNone then
      throw (.form "a separation certificate of no form")
    let uses := (invs.map HeaderInvariant.stated).flatMap Stated.readUses ++ steps.flatMap ProofUse.readUses
    -- The counter holds its value at the header by the loop's own rule.
    let own := if s.prod == "for_stmt" then
        countedCaptures q ++ (bindsIn s 0).map (binderName · (q ++ [0]))
      else []
    return own.map wholeOf ++ readPlaces (scopeAt f q) uses

/-- Whether the relations an edge to the point `q` passes at `p` are judged as
control comes to that point: a loop's header, and an invariant that stands
before the statement there. -/
def judgedBefore (q : BodyPt) : Passed → Bool
  | .header _ => true
  | .invariant p =>
    (p.dropLast == q.1.dropLast && p.getLast?.getD 0 < q.1.getLast?.getD 0) ||
      (q.2 == emptyBodyPhase && p.dropLast == q.1 ++ [0])

/-- The reads of a relation judged after a node's events: before its scope
exit, once the bindings that are out of scope at the relation have ended. -/
def readsAfter (f : SourceFn) (evs : List (Ev Ty)) (p : SPos) (places : List (RPlace Ty)) : List (ClauseRead Ty) :=
  let here := rootsBefore f p
  let at_ := (evs.findIdx? Ev.isScopeExit).getD evs.length
  let left := match evs[at_]? with
    | some (.scopeExit scopes) => (scopes.takeWhile fun xs => !xs.all here.contains).length
    | _ => 0
  places.map fun place => { place, after := at_, left }

/-! ## The body -/

/-- A body with what was read to make it: the first node of each point, the
atom each symbol captures, and the events of each return that would owe no
release, with the scope and liveness at each node. -/
structure ReadBody (Ty : Type) where
  body : Body Ty := {}
  points : List (BodyPt × Nat) := []
  captures : List (Sym × SPos × Nat × Tree) := []
  /-- The atom the source writes for each symbol that a held value gives [WIN-3]. -/
  written : List (Sym × Tree) := []
  selections : List (Sym × RPlace Ty) := []
  direct : List (Nat × List (Ev Ty)) := []
  life : LifePass := { ins := [], outs := [] }

/-- Why a body has no numbers: only a loop's backedge goes to no later node. -/
def whyBackward : String := "an edge back to a point that is no loop's head"

/-- The bodies' nodes from their drafts, point by point, `applies` telling the
events that apply a window row themselves. -/
def number (applies : Ev Ty → Bool) (f : SourceFn) (sig : Body Ty) (pts : Drafts Ty) (m : Made Ty) :
    Except (BodyPt × Unread) (ReadBody Ty) := do
  let starts := (pts.foldl (init := (([] : List (BodyPt × Nat)), 0)) fun (acc, n) (p, ds) =>
    (acc ++ [(p, n)], n + ds.length)).1
  let all : List (BodyPt × Nat × Draft Ty) := pts.flatMap fun (p, ds) => ds.map fun d => (p, (starts.lookup p).getD 0, d)
  let passes : List (Nat × List (Next × Nat)) ← (all.zipIdx).mapM fun ((p, base, d), j) => do
    let edges ← d.next.mapM fun e => match e with
      | .point q ph _ => match starts.lookup (q, ph) with
        | some n => pure (e, n)
        | none => throw (p, Unread.form "an edge to a point outside the body's order")
      | .part i => pure (e, base + i)
    return (j, edges)
  let entry := (entryWith f).2
  let mut nodes : List (Node Ty) := []
  for ((p, _, d), j) in all.zipIdx do
    let edges := ((passes.lookup j).getD []).map (·.2)
    if ((passes.lookup j).getD []).any fun (e, n) => n ≤ j && !(match e with
        | .point _ _ passed => passed.any fun
          | .header _ => true
          | .invariant _ => false
        | .part _ => false) then
      throw (p, Unread.form whyBackward)
    let backs := (edges.filter (· ≤ j)).eraseDups
    if backs.length > 1 then throw (p, Unread.form "a node with two backedges")
    let into : List Passed := (if j == 0 then entry else []) ++ passes.flatMap fun (_, es) => es.flatMap fun
      | (.point q ph passed, n) => if n == j then passed.filter (judgedBefore (q, ph)) else []
      | (.part _, _) => []
    let out : List Passed := d.next.flatMap fun
      | .point q ph passed => passed.filter fun x => !judgedBefore (q, ph) x
      | .part _ => []
    let ins ← (into.eraseDups.mapM (passedReads f)).mapError (p, ·)
    let outs ← (out.eraseDups.mapM fun x => do
      let places ← passedReads f x
      match x with
      | .invariant q => return readsAfter f d.evs q places
      | .header _ => return []).mapError (p, ·)
    nodes := nodes ++ [{ evs := d.evs, succ := edges.filter (j < ·), back := backs.head?, counted := d.counted,
                         reads := ins.flatten.map (fun place => { place }) ++ outs.flatten }]
  let body : Body Ty := { sig with
    locals := m.locals, consts := m.consts, syms := m.syms, offsets := m.offsets, capturedFrom := m.capturedFrom, nodes
    rowCalls := (nodes.zipIdx.filter fun (n, _) => n.evs.any applies).map (·.2) }
  return {
    body, life := lifeOf body
    points := starts, captures := m.captures, written := m.written, selections := m.selections
    direct := all.zipIdx.filterMap fun ((_, _, d), j) => d.direct.map (j, ·) }

/-- Scope and liveness where a node's scope exit stands, as a state of the
analysis that holds nothing else, and the scopes the exit leaves; at the
node's end where it has none. -/
def ReadBody.leaving (b : ReadBody Ty) (j : Nat) : Option (AState Ty × List (List String)) := do
  let node ← b.body.nodes[j]?
  let s ← (b.life.ins[j]?).bind id
  let s := (node.evs.takeWhile (!·.isScopeExit)).foldl (Life.step b.body) s
  let scopes := (node.evs.findSome? fun
    | .scopeExit ss => some ss
    | _ => none).getD []
  return ({ scope := s.scope, live := s.live }, scopes)

/-- Return candidates with no release owed at the first numbering. -/
def ReadBody.directReturns (b : ReadBody Ty) : List (Nat × List (Ev Ty)) :=
  b.direct.filter fun (j, _) => (b.leaving j).any fun (s, scopes) => (edgeReleases b.body s scopes).isEmpty

/-- The points of a body in which each return that keeps its values and owes
no release returns at once, as its row does [STOR-3]. The point that would
take the values back is left out. -/
def ReadBody.returnsAtOnce (b : ReadBody Ty) (pts : List (BodyPt × List (Draft Ty))) : List (BodyPt × List (Draft Ty)) :=
  let done := b.directReturns
  let out : List (BodyPt × List (Draft Ty × Bool)) := pts.map fun (p, ds) =>
    let n := (b.points.lookup p).getD 0
    (p, ds.zipIdx.map fun ((d, i) : Draft Ty × Nat) => match done.lookup (n + i) with
      | some evs => (({ evs } : Draft Ty), true)
      | none => (d, false))
  let gone : List BodyPt := out.filterMap fun (p, ds) => if ds.any (·.2) then some (p.1, 4) else none
  (out.filter fun x => !gone.contains x.1).map fun (p, ds) => (p, ds.map (·.1))

/-- What adds nodes between those read from a function: nothing, or the
launches of its overlap sites (`placeLaunches`, `Launches.lean`). -/
abbrev Placing (Ty : Type) := SourceFn → Drafts Ty → Except (BodyPt × Unread) (Drafts Ty)

def unreadAt (f : SourceFn) (x : BodyPt × Unread) : UnreadPoint :=
  { fn := f.name, pos := x.1.1, phase := x.1.2, why := x.2 }

/-- Build and place the reachable drafts before either numbering pass. -/
def readDrafts (inp : Inputs Ty) (f : SourceFn) (place : Placing Ty) :
    Except (List UnreadPoint) (Body Ty × Drafts Ty × Made Ty) := do
  let entry : BodyPt := ((entryWith f).1.pos, 0)
  let entry : BodyPt := (entry.1, (entryWith f).1.phase)
  let unread := unreadAt f
  let some types := inp.types f.name | throw [unread (entry, .untyped s!"the function {f.name}")]
  let some (_, sig) := inp.sigs.find? (·.1 == f.name) | throw [unread (entry, .callee f.name)]
  let order := bodyOrder f.body
  let read := fun p => (readPoint inp f types p { edgesOnly := true }).map (·.done)
  let (seen, bad) := reachedGo read (4 * order.length + 8) [entry] [] []
  if !bad.isEmpty then throw (bad.map unread)
  match seen.find? fun p => !order.contains p with
  | some p => throw [unread (p, .form "a point outside the body's order")]
  | none => pure ()
  let mut m : Made Ty := {}
  let mut pts : Drafts Ty := []
  for p in order.filter seen.contains do
    m ← (readPoint inp f types p m).mapError fun why => [unread (p, why)]
    pts := pts ++ [(p, m.done)]
  pts ← (place f pts).mapError fun x => [unread x]
  return (sig, pts, m)

/-- Read the body of a function of the source, or the points of it that have
no reading. -/
def readBody (inp : Inputs Ty) (f : SourceFn) (place : Placing Ty := fun _ ds => .ok ds) : Except (List UnreadPoint) (ReadBody Ty) := do
  let unread := unreadAt f
  let (sig, pts, m) ← readDrafts inp f place
  let kept ← (number inp.appliesRow f sig pts m).mapError fun x => [unread x]
  (number inp.appliesRow f sig (kept.returnsAtOnce pts) m).mapError fun x => [unread x]

/-- The bodies of a program with their points, or the points without a
reading. A function with no source body keeps the one its signature has. -/
structure ReadBodies (Ty : Type) where
  prog : OwnProgram Ty
  parts : List (String × Option (ReadBody Ty))

/-- Read every function a program's signatures hold. A function of the source
that they do not hold leaves the program without bodies. -/
def readBodies (inp : Inputs Ty) (place : Placing Ty := fun _ ds => .ok ds) : Except (List UnreadPoint) (ReadBodies Ty) :=
  let rs := inp.sigs.map fun (name, sig) =>
    (name, sig, (inp.src.fn? name).map (readBody inp · place))
  let unsigned := inp.src.fns.filter fun f => (inp.index f.name).isNone
  let bad := (unsigned.map fun f => ({ fn := f.name, pos := [], phase := 0, why := .callee f.name } : UnreadPoint)) ++
    rs.flatMap fun (_, _, r) => match r with
      | some (.error us) => us
      | _ => []
  if bad.isEmpty then
    .ok { prog := rs.map fun (_, sig, r) => match r with
            | some (.ok b) => b.body
            | _ => sig
          parts := rs.map fun (name, _, r) => (name, r.bind (·.toOption)) }
  else .error bad

/-- The first node at a point of a function's body. -/
def ReadBodies.nodeAt (r : ReadBodies Ty) (fn : String) (p : BodyPt) : Option (Nat × Nat) :=
  (r.parts.findIdx? (·.1 == fn)).bind fun i =>
    ((r.parts[i]?).bind (·.2)).bind fun b => (b.points.lookup p).map (i, ·)

/-- The node of a point of the source's own rows. -/
def ReadBodies.bodyNode (r : ReadBodies Ty) (pt : SourcePt) : Option (Nat × Nat) := r.nodeAt pt.fn (pt.pos, pt.phase)

/-! ## Signatures -/

/-- The path of an effect row's entry below a parameter of a type: its fields,
payload fields and stored measures, cut before the first step of another kind,
which widens it to the place before [EFF-5]. -/
def rowSteps (I : ChapterInput) : MT → List Tree → List RowStep
  | _, [] => []
  | t, s :: rest =>
    match s.kids with
    | [.leaf _, .leaf x] =>
      match I.field t x.text with
      | some (i, u) => .field i :: rowSteps I u rest
      | none =>
        match t with
        | .owned u => match measureOf I u x.text with
          | some (.word [w]) => [.measure w]
          | _ => []
        | _ => []
    | [.leaf _, .leaf v, .leaf _, .leaf x] =>
      match (I.tagged t).bind (fun vs => indexIn v.text (vs.map (·.name))), I.payloadField t v.text x.text with
      | some k, some (i, u) => .payload k i :: rowSteps I u rest
      | _, _ => []
    | _ => []

/-- A function's signature as chapter 7 holds it: its parameters, its results
and its effect row, from the declaration's record and the row its tree
writes. -/
def signatureOf (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (I : ChapterInput) (i : Modules.Inst)
    (decl : Tree) : Option (Body Kernel.Ty) := do
  let (m, f, d) ← Modules.definitionOf p i.fn
  let sc := NameScope.of pr l3 p m f d
  let (σ, ρ) ← instanceArgs I.inv (typeBinders d.header.generics).length i.tys
  let φ ← instanceFns I.inv i.fns
  let mts := d.header.params.map fun x => (x.name, MT.subst σ ρ φ (paramMT sc x))
  let params ← mts.mapM fun (x, t) => (held t).map fun (t, mode) => (x, t, mode)
  let results ← d.header.results.mapM fun x =>
    match MT.subst σ ρ φ (paramMT sc x) with
    | .owned t => some t
    | t => (held t).map (·.1)
  let effects := ((decl.kids.find? (·.prod == "effects")).map fun e => e.kids.filter (·.prod == "effect")).getD []
  let row ← effects.mapM fun e => do
    let path ← e.kids.find? (·.prod == "effect_path")
    let x ← firstLeaf? ((path.kids.find? (·.prod == "epbase")).map Tree.kids |>.getD [])
    let t ← mts.lookup x.text
    let below := match t with
      | .ref (.one u) => MT.owned u
      | t => t
    return ({ cat := if hasLeaf e.kids "writes" then .writes else .reads
              path := { param := x.text, steps := rowSteps I below path.kids.tail } } : RowEntry)
  return ({ params, results, row } : Body Kernel.Ty)

end Kernel.ReadBodies
