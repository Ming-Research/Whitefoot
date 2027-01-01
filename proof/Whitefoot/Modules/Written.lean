module

public import Whitefoot.Modules.View

/-! # The paths and arguments a record writes

Selection and typing read the same occurrences, including the arguments of
calls before typing has computed their instance keys. -/

@[expose] public section


namespace Kernel
open Modules (DeclView Site Param FnSigW AtomW ExprW CallW TyW WTok)

/-- A point where a name is written: the declaration's header (`none`) or
statement `j` of its body. -/
abbrev Point := Option Nat

namespace Modules

/-- The elements of a list with their positions, from 0. -/
def indexed {α : Type} (l : List α) : List (Nat × α) := (List.range l.length).zip l

/-- The declarations among a list of items. -/
def itemDecls (items : List ItemView) : List DeclView :=
  items.filterMap fun
    | .decl d => some d
    | _ => none

def RecordView.decls (r : RecordView) : List DeclView := itemDecls r.items

def ItemView.mapDecl (g : DeclView → DeclView) : ItemView → ItemView
  | .decl d => .decl (g d)
  | i => i

def RecordView.mapDecls (r : RecordView) (g : DeclView → DeclView) : RecordView :=
  { r with items := r.items.map (ItemView.mapDecl g) }

/-- Project a shared record into the scope of its reader [MOD-8]. -/
def RecordView.forModule (r : RecordView) (m : ModId) : RecordView :=
  r.mapDecls fun d => { d with typing := d.typing.filter (·.1 == m) }

def RecordView.usesIn (r : RecordView) (m : ModId) : List Use :=
  r.uses ++ r.decls.flatMap fun d => (d.typingIn m).uses

def RecordView.aliases (r : RecordView) : List AliasView :=
  r.items.filterMap fun
    | .aliasItem a => some a
    | _ => none

end Modules

open Modules (indexed)

/-! ## The calls a body writes -/

/-- Every call a statement writes, in written order: an expression's call
and a binder list's or an expression statement's. -/
def Modules.StmtW.calls (s : StmtW) : List CallW :=
  let ofExpr : ExprW → List CallW := fun
    | .call c => [c]
    | _ => []
  match s.kind with
  | .letE _ e | .letProp _ e | .give e | .assign _ e _ => ofExpr e
  | .letList _ c | .call c => [c]
  | .ret es => es.flatMap ofExpr
  | .guardS e | .ifS e _ _ | .matchS e _ => ofExpr e
  | _ => []

/-- The calls a declaration's body writes, each with the statement it is in. -/
def Modules.DeclView.writtenCalls (d : DeclView) : List (Nat × CallW) :=
  (indexed d.stmts).flatMap fun (i, s) => s.calls.map fun c => (i, c)

/-- The atoms an expression writes itself. An atom that is an offset inside one
of their places is not listed: it only selects a place. Its literals are
`Modules.StmtW.offsetLiterals`. -/
def Modules.ExprW.atoms : ExprW → List AtomW
  | .atom a => [a]
  | .infix _ l r _ => [l, r]
  | .call c => c.args.map (·.2)

/-- The expressions a statement writes. -/
def Modules.StmtW.exprs (s : StmtW) : List ExprW :=
  match s.kind with
  | .letE _ e | .letProp _ e | .give e | .assign _ e _ | .guardS e | .ifS e _ _ | .matchS e _ => [e]
  | .call c | .letList _ c => [.call c]
  | .ret es => es
  | .atomicS hs _ => hs.map fun h => .atom (.borrow h.source)
  | .forLoop _ _ lo hi _ => [.atom lo, .atom hi]
  | _ => []

mutual
/-- The literals written inside an atom: itself, or those of its place. -/
def Modules.AtomW.literals : AtomW → List AtomW
  | .lit text suffix site => [.lit text suffix site]
  | .read p => Modules.PlaceW.offsetLiterals p
  | .move p => Modules.PlaceW.offsetLiterals p
  | .borrow p => Modules.PlaceW.offsetLiterals p

/-- The literals written in the offsets and range bounds of a place, at any
depth [GRAM-5]. -/
def Modules.PlaceW.offsetLiterals : Modules.PlaceW → List AtomW
  | ⟨_, steps, _⟩ => Modules.stepsLiterals steps

def Modules.stepsLiterals : List Modules.PStep → List AtomW
  | [] => []
  | step :: rest => Modules.PStep.literals step ++ Modules.stepsLiterals rest

def Modules.PStep.literals : Modules.PStep → List AtomW
  | .index i => Modules.AtomW.literals i
  | .range lo hi => Modules.AtomW.literals lo ++ Modules.AtomW.literals hi
  | .field _ => []
  | .payload _ _ => []
  | .referent => []
end

/-- The literals a statement writes in the offsets of its places: those of its
expressions, an assignment's target and a destructuring's source. -/
def Modules.StmtW.offsetLiterals (s : StmtW) : List AtomW :=
  ((s.exprs.flatMap Modules.ExprW.atoms).flatMap fun
    | .lit .. => []
    | .read p | .move p | .borrow p => p.offsetLiterals) ++
    match s.kind with
    | .assign target _ _ => target.offsetLiterals
    | .letDestr _ _ _ _ src _ => src.offsetLiterals
    | _ => []

/-- The atoms whose literals a statement writes: its expressions' own, then the
literals in its places' offsets. -/
def Modules.StmtW.literalAtoms (s : StmtW) : List AtomW :=
  s.exprs.flatMap Modules.ExprW.atoms ++ s.offsetLiterals

/-- Keep locations out of type identity. Offsets count the tokens of
one written type or application, including the head of a call. -/
def Modules.DeclView.sitesAt (d : DeclView) (root tok : Nat) (parent : Site) : Modules.ArgumentSites :=
  (d.argumentSites.lookup (root, tok)).getD { argument := parent }

abbrev ConstRoot := Point × TyW × Site

def appRoot (pt : Point) (s : Site) (head : Nat → WTok) (args : List TyW) : ConstRoot :=
  (pt, head args.length :: args.flatten, s)

/-- Header roots preceding the nested signatures. A binding supplies its
application from root zero in its own record. -/
def Modules.DeclView.constHeaderPrefix (d : DeclView) : List ConstRoot :=
  (d.bindsTo.toList.map fun (q, args) => appRoot none d.site (WTok.name q) args) ++
    ((d.header.params ++ d.header.results).map fun x => (none, x.ty, d.site))

/-- Nested signature roots in argument-site order, with their enclosing site
and whether each root is a result. -/
def Modules.DeclView.signatureTypeRoots (d : DeclView) : List (Site × Param × Bool) :=
  let ofSig (site : Site) (sig : FnSigW) :=
    (sig.params.map fun p => (site, p, false)) ++ (sig.results.map fun p => (site, p, true))
  (d.header.generics.filterMap (·.fnSig)).flatMap (ofSig d.site) ++
    d.members.flatMap (fun mem => ofSig mem.site mem.sig)

/-- The header roots of a declaration in argument-site order. -/
def Modules.DeclView.constHeader (d : DeclView) : List ConstRoot :=
  d.constHeaderPrefix ++ (d.signatureTypeRoots.map fun (site, p, _) => (none, p.ty, site)) ++
    d.fields.map (fun f => (none, f.ty, f.site)) ++
    (if d.constTy.isEmpty then [] else [(none, d.constTy, d.site)])

/-- A cvalue is a prefix stream. Every constructor, including one
inside a list or a field, owns a separate application. -/
def Modules.DeclView.initializerCalls (d : DeclView) : List CallW :=
  let ctors : List (Modules.Path × List TyW × Option String) := d.cvalue.filterMap fun
    | .construct q args v _ => some (q, args, v)
    | _ => none
  let start := d.constHeader.length
  (indexed ctors).map fun (i, q, args, v) =>
    { callee := q, bare := args, member := v, site := (d.sitesAt (start + i) 0 d.site).argument }

/-- The applications between the header types and the const formal types
in argumentSites order. Their outer heads have separate judgments. -/
def Modules.DeclView.applicationRoots (d : DeclView) : List ConstRoot :=
  let calls := d.writtenCalls.flatMap fun (i, c) =>
    (if c.targs.isEmpty then [] else [appRoot (some i) c.site (fun n => WTok.fnArg c.callee n) c.targs]) ++
    (if c.bare.isEmpty then [] else [appRoot (some i) c.site (WTok.name c.callee) c.bare])
  let destructures := (indexed d.stmts).flatMap fun (i, s) =>
    match s.kind with
    | .letDestr q args _ _ _ _ => [appRoot (some i) s.site (WTok.name q) args]
    | _ => []
  d.initializerCalls.map (fun c => appRoot none c.site (WTok.name c.callee) c.bare) ++
    calls ++ destructures ++ d.entries.map (fun e =>
      (none, WTok.fnArg e.fn e.targs.length e.qualifier.length :: (e.qualifier ++ e.targs).flatten, e.site))

/-- FN-2 checks the outer name of a written type too. A const formal's
type and a literal suffix follow the applications, at their original sites. -/
def Modules.DeclView.isTypeRoot (d : DeclView) : Nat → Bool :=
  let first := d.constHeader.length
  let after := first + d.applicationRoots.length
  fun root => root < first || after ≤ root

theorem Modules.DeclView.isTypeRoot_of_header {d : DeclView} {root : Nat}
    (h : root < d.constHeader.length) : d.isTypeRoot root = true := by
  simp [Modules.DeclView.isTypeRoot, h]

/-- The roots in argumentSites order. Join names and lists stored
separately before walking their tokens. A literal suffix has no enclosing
application of its own. -/
def Modules.DeclView.constRoots (d : DeclView) : List ConstRoot :=
  let suffixes : List ConstRoot := (indexed d.stmts).flatMap fun (i, s) =>
    s.literalAtoms.filterMap fun
      | .lit _ sfx site => if sfx.isEmpty then none else some (some i, sfx, site)
      | _ => none
  d.constHeader ++ d.applicationRoots ++
    (d.header.generics.filter (·.kind == "const")).map (fun g => (none, g.ty, d.site)) ++ suffixes

/-- Every type a declaration writes, with the point that writes it and the
site of the construct that writes it: its parameters' and results' types
and its const parameters' types at the declaration, each field's at the
field, a const item's at the item, and in its body each literal's suffix,
each destructuring's type arguments and each call's type arguments. A literal
written in an offset is one of them. -/
def Modules.DeclView.writtenTypes (d : DeclView) : List (Point × TyW × Site) :=
  ((d.header.params ++ d.header.results).map fun x => (none, x.ty, d.site)) ++
  ((d.header.generics.filter (·.kind == "const")).map fun g => (none, g.ty, d.site)) ++
  d.fields.map (fun fl => (none, fl.ty, fl.site)) ++
  (if d.constTy.isEmpty then [] else [(none, d.constTy, d.site)]) ++
  (indexed d.stmts).flatMap (fun (i, s) =>
    (s.literalAtoms.filterMap fun
      | .lit _ sfx site => if sfx.isEmpty then none else some (some i, sfx, site)
      | _ => none) ++
    match s.kind with
    | .letDestr _ bare _ _ _ _ => bare.map fun t => (some i, t, s.site)
    | _ => []) ++
  d.writtenCalls.flatMap fun (i, c) => (c.bare ++ c.targs).map fun t => (some i, t, c.site)

namespace L3

def signatureTypes (sig : Modules.FnSigW) : List Modules.TyW :=
  (sig.params ++ sig.results).map (·.ty)

def formalTypes (d : Modules.DeclView) : List Modules.TyW :=
  (d.header.generics.filterMap (·.fnSig)).flatMap signatureTypes

/-- Inspect raw tokens before group expansion. A binding entry has a
callee of its own. Only the arguments it writes can contain raw tokens. -/
def nonInitializerItems (d : Modules.DeclView) : List (Point × Modules.TyW × Site) :=
  let atSite (s : Site) (items : List Modules.TyW) := items.map fun w => ((none : Point), w, s)
  d.writtenTypes ++ atSite d.site (formalTypes d) ++
    d.members.flatMap (fun mem => atSite mem.site (signatureTypes mem.sig)) ++
    d.entries.flatMap (fun e => atSite e.site (e.qualifier ++ e.targs)) ++
    atSite d.site ((d.bindsTo.map Prod.snd).getD [])

/-- Keep the constructor spelling for path coverage and the original
prefix stream for raw token positions. -/
def rawItems (d : Modules.DeclView) : List (Point × Modules.TyW × Site) :=
  nonInitializerItems d ++
    d.initializerCalls.map fun c => (none, Modules.WTok.name c.callee c.bare.length :: c.bare.flatten, c.site)

/-- A variant name need not be a type. Its application belongs to
construction lookup, and each written actual expands in its own right. -/
def expansionItems (d : Modules.DeclView) : List (Point × Modules.TyW × Site) :=
  nonInitializerItems d ++ d.initializerCalls.flatMap fun c =>
    c.bare.map fun w => (none, w, c.site)

def rawIn (pt : Point) (s : Site) :
    Modules.TyW → List (Point × Site × Modules.Path × Nat × Nat × Modules.TyW)
  | [] => []
  | .fnArg q k a :: rest => (pt, s, q, k, a, rest) :: rawIn pt s rest
  | _ :: rest => rawIn pt s rest

def rawTokens (d : Modules.DeclView) : List (Point × Site × Modules.Path × Nat × Nat × Modules.TyW) :=
  let tokens := (rawItems d).flatMap fun (pt, w, s) => rawIn pt s w
  (Modules.indexed tokens).map fun (i, pt, s, q, k, a, rest) =>
    (pt, (d.rawArgSites.lookup i).getD s, q, k, a, rest)

end L3
end Kernel

namespace Kernel.Modules

def WTok.path? : WTok → Option Path
  | .name q _ | .fnArg q _ _ => some q
  | _ => none

def Path.callablePaths (q : Path) : List Path :=
  q :: (if q.comps.length < 2 then [] else [{ q with comps := q.comps.dropLast }])

def WTok.paths : WTok → List Path
  | .fnArg q .. => q.callablePaths
  | tok => tok.path?.toList

def UseKind.path? : UseKind → Option Path
  | .path _ q => some q
  | _ => none

/-- Only the direct callee still carries a path after typing. Function
arguments carry resolved references. Their written paths and spans come
from the call or binding that supplied them, through `rawItems` and
`rawTokens`. -/
def Callee.paths : Callee → List Path
  | .func q _ _ => [q]
  | _ => []

/-- Paths supplied by the source, independent of its typing. -/
def DeclView.paths (d : DeclView) : List Path :=
  d.writtenCalls.map (fun c => c.2.callee) ++
  d.entries.flatMap (·.fn.callablePaths) ++ d.header.generics.filterMap (·.group) ++
  d.bindsTo.toList.map (·.1) ++
  d.clientNames.filterMap (fun u => u.1.kind.path?) ++
  d.stmts.filterMap (fun s => match s.kind with
    | .letDestr q _ _ _ _ _ => some q
    | _ => none) ++
  (L3.rawItems d).flatMap (fun it => it.2.1.flatMap WTok.paths)

def DeclView.pathsIn (d : DeclView) (m : ModId) : List Path :=
  (d.typingIn m).calls.flatMap (fun c => c.callee.paths) ++ d.paths

def RecordView.references (r : RecordView) (m : ModId) : List Path :=
  r.uses.filterMap (fun u => u.kind.path?) ++ r.decls.flatMap (·.pathsIn m)

def Use.pathSite? (u : Use) : Option (Path × Site) :=
  u.kind.path?.map (·, u.site)

/-- A view can give the path's span on the construct or as a separate
use within it. Keep every explicit use. Only use the enclosing site when
it represents the path itself and no separate use supplies its span. -/
def pathAt (uses : List (Path × Site)) (q : Path) (parent : Site) (span : Option Site) :
    Option (Path × Site) :=
  match span with
  | some s => some (q, s)
  | none =>
    if uses.any (fun (p, s) => p == q && s.file == parent.file &&
        decide (parent.start ≤ s.start ∧ s.stop ≤ parent.stop)) then none
    else some (q, parent)

/-- MOD-10 uses the same two token indices as typing. A binding entry or
a call with type arguments has a head at offset zero of its application
root. Other callees and group introductions carry their own path spans.
Nested function arguments use the raw spans absent from typed templates. -/
def DeclView.pathSites (d : DeclView) (m : ModId) (uses : List (Path × Site) := []) : List (Path × Site) :=
  let calls := d.writtenCalls
  let clients := d.clientNames.filterMap (fun u => u.1.pathSite?)
  let templates := (d.typingIn m).calls.flatMap fun c =>
    c.callee.paths.filterMap fun q =>
      if calls.any (fun w => w.2.site == c.site && w.2.callee == q) then none
      else pathAt uses q c.site none
  let applications := (indexed d.constRoots).flatMap fun (root, _, ts, parent) =>
    (indexed ts).filterMap fun (j, t) =>
      match j, t with
      | _, .name q _ | 0, .fnArg q _ _ => some (q, (d.sitesAt root j parent).argument)
      | _, _ => none
  templates ++
    (calls.filterMap fun (_, c) =>
      if c.bare.isEmpty && c.targs.isEmpty then pathAt uses c.callee c.site c.calleeSite else none) ++
    d.header.generics.filterMap (fun g =>
      g.group.bind fun q => pathAt (clients ++ uses) q d.site g.groupSite) ++
    clients ++ applications ++
    (L3.rawTokens d).map (fun (_, s, q, _, _, _) => (q, s))

/-- Keep each occurrence with its own source coordinate in either role. -/
def RecordView.pathSites (r : RecordView) (m : ModId) : List (Path × Site) :=
  let uses := r.uses.filterMap Use.pathSite?
  uses ++ r.items.flatMap fun
    | .aliasItem a => (pathAt uses a.path a.site a.pathSite).toList
    | .decl d => d.pathSites m uses
    | .heap _ => []

end Kernel.Modules
