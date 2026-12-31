module

public import Whitefoot.WrittenArguments

/-! # FN-6 on the finite graph of written applications

Both the unit graph and a module's judgment start with the selected
templates. Sites locate diagnostics. They do not select modules. -/

@[expose] public section


namespace Kernel
open Modules (Params Program ModId Site DeclRef)

namespace L3.WrittenGraph

section Paths
variable {α β : Type} [DecidableEq α]

def distinct (xs : List α) := xs.eraseDups

def atKey (xs : List (α × β)) (k : α) : List β :=
  xs.filterMap fun (a, b) => if a = k then some b else none

def groups (xs : List (α × β)) : List (α × List β) :=
  (distinct (xs.map Prod.fst)).map fun k => (k, atKey xs k)

abbrev Paths (α : Type) := List (α × List α)

/-- The adjacency list is indexed by destination. A route omits its
initial vertex, so the empty route witnesses a self-edge's return. -/
def incoming (es : List (α × α)) : Paths α := groups (es.map Prod.swap)

def predecessors (adj : Paths α) (y : α) := (atKey adj y).flatten

def extend (adj seen : Paths α) (y : α) (p : List α) : Paths α :=
  let known := seen.map Prod.fst
  let fresh := (predecessors adj y).filter fun x => decide (x ∉ known)
  seen ++ (distinct fresh).map fun x => (x, y :: p)

/-- Each round processes a new vertex. The query and all edge sources
cover every vertex that can be discovered. -/
def walk (adj : Paths α) : Nat → List α → Paths α → Paths α
  | 0, _, seen => seen
  | n + 1, done, seen =>
    match seen.find? (fun row => decide (row.1 ∉ done)) with
    | none => seen
    | some (y, p) => walk adj n (y :: done) (extend adj seen y p)

def paths (es : List (α × α)) (queries : List α) : List ((α × α) × List α) :=
  let adj := incoming es
  (distinct queries).flatMap fun q =>
    (walk adj (es.length + 1) [] [(q, [])]).map fun (x, p) => ((q, x), p)

end Paths

abbrev Template := DeclRef × NameScope

/-- The declarations of the modules the caller names, in that order. A
module's restricted input need not form the unit the module belongs to,
so the program's own unit does not select them. -/
def templates (pr : Params) (l3 : L3Params) (p : Program) (ms : List ModId) : List Template :=
  ms.flatMap fun m =>
    (moduleDecls p m).filterMap fun (f, d) =>
      if d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum then
        some (.decl m d.name, NameScope.of pr l3 p m f d)
      else none

/-! ## Supplying calls and type occurrences -/

abbrev Place := Site × Argument × Site

/-- Read exactly one type application from a prefix stream. A call,
construction or binding has its own judgment on the outer head. -/
def tokenPlaces (sc : NameScope) (root : Nat) (pt : Point) (s : Site) (tok : Nat)
    (suffix : Modules.TyW) : List Place :=
  match suffix with
  | .name q n :: rest =>
    if tok ≠ 0 ∨ (sc.d.isTypeRoot root = true ∧ (root ≠ 0 ∨ sc.d.bindsTo = none)) then
      match groupTarget sc pt s q, takeItems (rest.length + 1) n rest with
      | none, some (items, _) =>
        let o := (sc.d.sitesAt root tok s).argument
        match FullArguments.read sc pt o [.name q n :: items.flatten] with
        | some [.nominal id xs] => [(s, .nominal id xs, o)]
        | _ => []
      | _, _ => []
    else []
  | _ => []

def rootPlaces (sc : NameScope) (root : Nat) : List Place :=
  Discovery.through sc.d.constRoots[root]? fun (pt, ts, s) =>
    (List.range ts.length).flatMap fun tok => tokenPlaces sc root pt s tok (ts.drop tok)

/-- Rename the types, retaining all member signature positions even
when several of them become the same application. -/
def renamePlaces (s : Site) (env : List Argument) (rows : List Place) : List Place :=
  let shared := ShareCommon.shareCommon' rows
  let roots := shared.map fun row => row.2.1
  let table := ArgumentTable.compute none (Discovery.renameStep env) (ArgumentTable.visitList roots [])
  shared.filterMap fun (_, a, o) =>
    (ArgumentTable.get none table a).map fun b => (s, b, o)

def memberPlaces (sc : NameScope) : List Place :=
  Discovery.positions sc.d.header.generics fun gi g =>
    Discovery.through (groupScope sc g) fun (_, src) =>
      let rows := Discovery.positions src.d.members fun mi mem =>
        Discovery.positions (signatureTypes mem.sig) fun pi _ =>
          rootPlaces src (memberRoot src.d mi pi)
      renamePlaces sc.d.site (forwards sc gi g) rows

def places (sc : NameScope) : List Place :=
  let heads := Discovery.calls FullArguments.read sc ++ Discovery.constructions FullArguments.read sc
  (List.range sc.d.constRoots.length).flatMap (rootPlaces sc) ++
    (memberPlaces sc ++ heads.map fun (s, a) => (s, a, s))

/-- A function actual can itself pass another function. Follow only
function children, since a nominal has its own supplying span. -/
def suppliesStep (wanted a : Argument) (child : Argument → Bool) : Bool :=
  decide (a = wanted) || a.children.any fun b => b.kind == .fn && child b

def origins (sources : List (Argument × Site)) (s : Site) (a : Argument) : List Site :=
  let xs := ArgumentTable.visitList (sources.map Prod.fst) []
  let table := ArgumentTable.compute false (suppliesStep a) xs
  let hits := sources.filterMap fun (top, o) =>
    if ArgumentTable.get false table top then some o else none
  if hits.isEmpty then [s] else distinct hits

structure Edge where
  dst : DeclRef
  args : List Argument
  site : Site
  origin : Site

def application (s o : Site) : Argument → Option Edge
  | .function r xs => some ⟨r, xs, s, o⟩
  | .nominal (.program m n) xs => some ⟨.decl m n, xs, s, o⟩
  | _ => none

def edgesAt (s : Site) (roots : List Argument) (sources : List (Argument × Site)) : List Edge :=
  let (nodes, rows) := ShareCommon.shareCommon' (ArgumentTable.order roots, sources)
  nodes.flatMap fun a => (origins rows s a).filterMap fun o => application s o a

-- spec FN-6 e18573e4a8c7c598
-- spec FN-6 a9f8b326674d95fb
/-- Keep each semantic application once per supplying occurrence.
Equal arguments at different positions share their computation. -/
def edgesOf (sc : NameScope) : List Edge :=
  let sources := places sc
  (groups (Discovery.uses FullArguments.read sc)).flatMap fun (s, roots) =>
    edgesAt s roots (atKey sources s)

abbrev WrittenUse := Template × Edge

def writes (ts : List Template) : List WrittenUse :=
  ts.flatMap fun t => (edgesOf t.2).map (t, ·)

abbrev Slot := DeclRef × Nat
abbrev Supplier := NameScope × Site × DeclRef × List Argument

/-- A slot index counts function parameters only, as in substitution.
Forwarding never changes the scope or location of a concrete supply. -/
def slots (ws : List WrittenUse) : List (WrittenUse × Nat × Argument) :=
  ws.flatMap fun w =>
    Discovery.positions (w.2.args.filter fun a => a.kind == .fn) fun j a => [(w, j, a)]

def seeds (ss : List (WrittenUse × Nat × Argument)) : List (Slot × Supplier) :=
  ss.filterMap fun (w, j, a) =>
    match a with
    | .function f ys => some ((w.2.dst, j), w.1.2, w.2.origin, f, ys)
    | _ => none

def forwardsTo (ss : List (WrittenUse × Nat × Argument)) : List (Slot × Slot) :=
  ss.filterMap fun (w, j, a) =>
    match a with
    | .fnParam k => some ((w.1.1, k), (w.2.dst, j))
    | _ => none

def calls (ts : List Template) : List (Slot × Site) :=
  ts.flatMap fun (r, sc) =>
    (Discovery.calls FullArguments.read sc).filterMap fun (s, a) =>
      match a with
      | .fnParam j => some ((r, j), s)
      | _ => none

/-- Resolve every concrete origin of a called slot, including the slot
itself. A forwarding cycle with no seed contributes no supply. -/
def supplies (ws : List WrittenUse) (qs : List Slot) : List (Slot × Supplier) :=
  let ss := slots ws
  let bs := seeds ss
  (paths (forwardsTo ss) qs).flatMap fun ((q, x), _) =>
    (atKey bs x).map (q, ·)

structure Request where
  src : DeclRef
  site : Site
  owner : NameScope
  origin : Site
  dst : DeclRef
  args : List Argument

def requests (ts : List Template) : List Request :=
  let ws := writes ts
  let cs := calls ts
  let answers := supplies ws (cs.map Prod.fst)
  (ws.map fun ((r, sc), e) => Request.mk r e.site sc e.origin e.dst e.args) ++
    cs.flatMap fun (q, s) =>
      (atKey answers q).map fun (owner, origin, dst, args) => Request.mk q.1 s owner origin dst args

/-- Join receiving declarations last. A formal can be supplied on an
edge for which no receiving template is in the selected modules. -/
def build (pr : Params) (l3 : L3Params) (p : Program) (ms : List ModId) : List Dependency :=
  let ts := templates pr l3 p ms
  (requests ts).flatMap fun e =>
    (atKey ts e.dst).map fun recv => ⟨e.src, e.dst, e.site, e.origin, e.args, e.owner, recv⟩

-- spec FN-6 d6536124b7de98df
-- spec FN-6 1a4b61b2ae3d5769
-- spec FN-6 1b046819f7be569b
-- spec FN-6 9bdce45ed481d0f1
/-- Check the full expanded ordinal, using the header at the origin of
the actual even for a call through a formal. -/
def changes (e : Dependency) : List (Nat × Argument) :=
  let t := ArgumentTable.closedTable e.args
  let ks := header e.scope
  let ds := header e.receiver
  Discovery.positions t.roots fun i a =>
    if ArgumentTable.check ks ds (ArgumentTable.get false t.table) i a then [] else [(i, a)]

def candidates (es : List Dependency) (m : ModId) : List (Dependency × Nat × Argument) :=
  es.flatMap fun e =>
    if e.scope.m = m then (changes e).map (e, ·) else []

def report (e : Dependency) (i : Nat) (a : Argument) (p : List DeclRef) : Modules.Rejection :=
  { rule := "FN-6", site := e.origin
    payload := (e.src :: e.dst :: p).map DeclRef.text ++ [ArgumentTable.render a]
    repair := some s!"At this use, replace expanded argument {i+1} with a closed argument of the required kind satisfying the callee's bounds." }

-- spec FN-6 2b19aadefcab17d0
-- spec FN-6 549124de5248f861
-- spec FN-6 0888c86fc6517fec
-- spec FN-6 52b576ad75051afe
-- spec FN-6 22b538a12d51fbbc
-- spec FN-6 9467d5c464795320
/-- Only changed arguments need a return path. Every edge, including
those forwarding all parameters unchanged, can supply part of the path. -/
def faults (es : List Dependency) (m : ModId) : List Staged :=
  let bad := candidates es m
  let routes := paths (es.map fun e => (e.src, e.dst)) (bad.map fun b => b.1.src)
  bad.flatMap fun (e, i, a) =>
    (atKey routes (e.src, e.dst)).map fun p => (.semantic, report e i a p)

end L3.WrittenGraph
end Kernel
