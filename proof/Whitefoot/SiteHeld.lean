module

public import Whitefoot.SiteStates

/-!
# Type range facts at a loop launch

An entry or a delivery adds one fact per REL-3 position. Keep the
position beside the actual clause as read at launch. The binder stands
for the value at that position, even after a write changes its root.
-/

@[expose] public section


namespace Kernel

structure RangeOrigin where
  source : FactSource
  id : String
  root : String
  lifted : Lifted MT
  written : Stated

structure LaunchRange where
  origin : RangeOrigin
  rank : Nat
  receiver : String
  fact : Fact

namespace LaunchRange

/-- Enumerate before selecting ranges. A relation occupies a position
in the same sequence. Use the substitutions L8 made at that boundary. -/
def origins (src : Source) (f : SourceFn) (code : SrcCode (siteStateSetting src)) : List RangeOrigin :=
  let σ := siteStateSetting src
  let positions := fun (ctx : PlaceCtx σ.toRelSetting) kind =>
    (invariantPositions σ.toRelSetting ctx).filter (·.2.2 == kind)
  let entries := ((siteStateParams src).entry f).toList.flatMap fun sig =>
    ((positions sig.ctx .requirement).zip (entryInvariants σ sig)).zipIdx.map fun ((p, body), i) =>
      RangeOrigin.mk .entry s!"entry invariant {i}" p.1 p.2.1 body
  entries ++ code.continuations.flatMap fun (_, _, info) =>
    ((positions info.ctx .postcondition).zip info.carriedPosts).zipIdx.map fun ((p, body), i) =>
      RangeOrigin.mk .call s!"{info.site} invariant {i}" p.1 p.2.1 body

/-- Recover the declared rank from the active list. Require the entire
mapped clause, including the guards and extra binders of a lifted fact. -/
def capture (d : SiteTypes) (o : RangeOrigin) (g : Fact) : Option LaunchRange := do
  let c := o.lifted
  let live := (d.declared c.owner).zipIdx.filter fun (i, _) => !d.inactive c.owner i
  let (i, rank) ← live[c.rank]?
  guard (i.name == c.inv.name && i.binder == c.inv.binder && i.stated.same c.inv.stated)
  let receiver ← g.stated.names.find? fun v =>
    let value := fun x => if x == o.root then some v else none
    g.stated.same (o.written.toValues { name := value, deref := value })
  return { origin := o, rank, receiver, fact := g }

/-- An absent or conditional fact grants nothing. If an actual plain
fact has no reading, do not turn that into a failed derivation. -/
def atLaunch (src : Source) (f : SourceFn) (code : SrcCode (siteStateSetting src))
    (st : State (siteStateSetting src)) : Option (List LaunchRange) :=
  let d := SiteTypes.read src
  if d.table.all (fun tbl => tbl.all fun e => e.2.invariants.isEmpty) then some [] else
    let pairs := (origins src f code).flatMap fun o =>
      match o.lifted.inv with
      | .rel .. => []
      | .range .. =>
        (st.facts.filter fun g => g.source == o.source && g.id == o.id && g.plain).map (o, ·)
    pairs.mapM fun (o, g) => do
      guard (g.stated.names.all st.isVal)
      capture d o g

/-- Check the bindings in the consuming state too. A saved association
alone cannot show that this state's frame has the values of a fact. -/
def factPresent {σ : StateSetting} (st : State σ) (g : Fact) : Bool :=
  g.plain && st.facts.any (·.same g) && g.stated.names.all fun x =>
    st.isVal x && (((st.names.lookup (heldName x)).bind st.rootVer).bind st.valueOf == some x)

def present {σ : StateSetting} (st : State σ) (h : LaunchRange) : Bool :=
  factPresent st h.fact

/-- The path of a written selection, carrying its subscript terms in
source order. One fresh index suffices since a type range already has
at least one bound variable and INV-2 admits two in total. -/
def selection (index : String) : Term → Option (String × SPath × List Term)
  | .name x => some (x, [], [])
  | .field t f => (selection index t).map fun (x, p, vs) => (x, p ++ [.field f], vs)
  | .payload t v f => (selection index t).map fun (x, p, vs) => (x, p ++ [.payload v f], vs)
  | .index t i => (selection index t).map fun (x, p, vs) => (x, p ++ [.index index], vs ++ [i])
  | _ => none

/-- Keep the subscript expressions as written, before the base is
resolved to a value. A dereference may have disappeared in that reading. -/
def arguments : Term → List Term
  | .field t _ | .payload t .. => arguments t
  | .index t i => arguments t ++ [i]
  | _ => []

/-- Keep a literal visible to STATE-3's comparison of two offsets. A
compound written index has no literal identity. Its fresh name can only
match the same selection on the carried path. -/
def offset {σ : StateSetting} (st : State σ) (fresh : String) : List Term → State σ × String
  | [.lit bits signed z] =>
    (st.addNode fresh (.val (.lit (.int bits signed z))) (σ.int bits signed), fresh)
  | [.name i] => (st, st.canon i)
  | _ => (st, fresh)

/-- A copy can have a shorter written path than the path from the
receiver. Recover the subscript from the source of that copy. Only a
literal or a value bound in the consuming state may fill the binder. -/
def recovered {σ : StateSetting} (st : State σ) (i : String) : Option Term :=
  match st.termOf i with
  | .name x => do
    guard (st.isVal x && (((st.names.lookup (heldName x)).bind st.rootVer).bind st.valueOf == some x))
    return .name (heldName x)
  | t => some t

/-- Compare the two complete reads after tracing copies and writes.
INV-2 allows at most one path binder beside a range invariant. The
written index, when present, retains its own definedness obligation. -/
def indices {σ : StateSetting} (st : State σ) (h : LaunchRange) (v : Term) : Option (List Term) := do
  let (st, m) := st.valuesFor v.names
  let fresh := st.unused "%apart index"
  let (x, path, vs) ← selection fresh (v.toValues m [])
  guard (st.isVal x && decide (vs.length ≤ 1))
  let (st, i) := offset st fresh vs
  let p := path.canonical (fun _ => i)
  let source := fun root path => st.readSource st.nodes.length (st.canon root) path
  let (a, pa) := source x p
  let (index, terms) ← match h.origin.lifted.subscripts with
    | 0 => some (i, [])
    | 1 => do
      -- A whole-element write can replace the written subscript by the
      -- source's, even when both are literals of the same value.
      let j ← pa.subscripts.getLast? <|> vs.head?.map (fun _ => i)
      if j == i && !vs.isEmpty then some (i, arguments v)
      else (recovered st j).map fun t => (j, [t])
    | _ => none
  let (_, q, _) ← selection index (h.origin.lifted.partTerm (.name h.receiver))
  let (b, pb) := source h.receiver q
  guard ((a == b && pa == pb) || (p.isEmpty && q.isEmpty && st.oneValue st.nodes.length x h.receiver))
  return terms

/-- Read exactly the bindings installed by the certificate in both
the entering state and the states for the pairs of accesses. -/
def saved : ReadMap := { name := fun x => some (heldName x) }

def savedFact (σ : StateSetting) (g : Fact) : Option RangeClause :=
  match g.stated.checkedValues σ saved with
  | some (.range actual) => some actual
  | _ => none

def savedRange (σ : StateSetting) (h : LaunchRange) : Option RangeClause :=
  savedFact σ h.fact

/-- The guard is about the written declaration. Its rank in the
unfiltered declaration was fixed when the candidate was captured. -/
def matchesDeclaration (h : LaunchRange) (owner : MT) (binder : String) (c : RangeClause) : Bool :=
  let i := h.origin.lifted.inv
  owner.same h.origin.lifted.owner && binder == i.binder && i.stated.same (.range c)

/-- Instantiate the actual fact, with its path binders before the
written range values. The argument denoting the receiver was consumed
by the identity check. -/
def instanceOf {σ : StateSetting} (st : State σ) (h : LaunchRange) (owner : MT)
    (binder : String) (c : RangeClause) (v : Term) (args : List Term) : Option Stated :=
  if h.matchesDeclaration owner binder c && h.present st then do
    let subs ← h.indices st v
    let actual ← h.savedRange σ
    (NamedFact.range actual).instanceAt? (subs ++ args)
  else none

end LaunchRange

end Kernel
