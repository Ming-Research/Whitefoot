module

public import Whitefoot.ContractMeasures
public import Whitefoot.ObligationProblem.Translate
public import Whitefoot.StateProof.ReadMap.Source

/-!
# The derivation of an obligation in a state (parts L8 and L9)

`derives` maps each name an obligation reads to a value of the state
(`State.valuesFor`), as a fact written over such names enters a state, and
asks `derivesValues` of the clause over those values.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open ReadMapProof

variable {σ : StateSetting}

mutual
/-- `Shaped`, decided. -/
def shapedB (V : List String) : Term → Bool
  | .lit .. | .flt .. | .name _ => true
  | .entry t => t.isRead && shapedB V t
  | .field t _ | .payload t _ _ | .measure t _ => shapedB V t
  | .deref t => (bareName t).all (!V.contains ·) && shapedB V t
  | .index t i | .add t i | .sub t i | .mul t i => shapedB V t && shapedB V i
  | .row _ _ args => shapedTsB V args

def shapedTsB (V : List String) : Terms → Bool
  | .nil => true
  | .cons t r => shapedB V t && shapedTsB V r
end

/-- `RelShaped`, decided. -/
def relShapedB (V : List String) : Rel → Bool
  | .truth1 _ a => relShapedB V a
  | .truth2 _ a b => relShapedB V a && relShapedB V b
  | .cmp _ a b | .defined _ a b | .paired a b => shapedB V a && shapedB V b
  | .isV t _ _ | .bare t => shapedB V t
  | .unchanged t => t.isRead && t.selectsReferent && shapedB V t

/-- `BindersShaped`, decided. -/
def bindersShapedB : List String → List Binder → Bool
  | _, [] => true
  | V, b :: bs => shapedB V b.lo && shapedB V b.hi && bindersShapedB (b.var :: V) bs

/-- `StatedShaped`, decided. -/
def statedShapedB : Stated → Bool
  | .rel r => relShapedB [] r
  | .range c => bindersShapedB [] c.binders && (c.guards ++ c.concl).all (relShapedB (c.binders.map (·.var)))

/-- The names a map gives that are known to hold values of their types: each
name's own value whose type is no reference's, and the referent of a reference
that is no range, where it is no formal's. -/
def mappedTyped (st t : State σ) (m : ReadMap) (us : List ReadUse) : List String :=
  (us.filterMap fun u =>
    match u.selection with
    | none => (m.name u.root).filter fun y => (t.tyOf y).any fun ty => (σ.referent ty).isNone
    | some _ => if (m.length u.root).isNone && !st.selectsFormal u.root then u.mapped m else none).eraseDups

/-- Each available selection names an owned value, including a range's
captured length or the projection used to read an element. -/
def mappedMade (m : ReadMap) (us : List ReadUse) : List String :=
  (us.filterMap fun u =>
    if u.selection.isSome then u.mapped m else none).eraseDups

/-- A comparison that holds without a condition evaluated both sides.
A range instance may use one of their values even when the goal does not. -/
def comparedNames (fact : Fact) : List String :=
  match fact.cond, fact.route, fact.stated with
  | [], none, .rel (.cmp _ a b) => evaluated a ++ evaluated b
  | _, _, _ => []

/-- A whole read of a current binding, with no frame default, has the
binding's type when the state has already evaluated it. A synthetic
referent has no binding of its own [STATE-6]. -/
def observedRoots (st : State σ) : List String :=
  ((st.facts.flatMap comparedNames).eraseDups).filter fun x =>
    match st.node? x with
    | some ⟨_, .val (.read ver []), ty⟩ =>
      (σ.constant x).isNone && (defaultHeld σ ty).isNone &&
      (st.tyOf ver).any (σ.sameTy ty) && st.names.any fun e =>
        st.names.lookup e.1 == some e.2 && st.rootVer e.2 == some ver
    | _ => false

/-- A computed value has content only if each operand had its type.
Nodes precede their operands, so one pass also reaches nested applications. -/
def typedOperands : List (SNode σ) → List String → List String
  | [], known => known
  | n :: ns, known =>
    match n.kind with
    | .val (.row _ args) =>
      typedOperands ns (if known.contains n.name then (args ++ known).eraseDups else known)
    | _ => typedOperands ns known

/-- Resolve numerical occurrences after the original values and inputs
have been fixed. Entry reads still use the source state's entry versions. -/
def pointMeasures (st t : State σ) (m : ReadMap) (us : List ReadUse) :=
  ContractMeasures.prepare t m (entryVersion st) us

/-- Clauses over the values of a state, as each judgment of them reads them. -/
structure PreparedClauses (σ : StateSetting) where
  state : State σ
  typed : List String
  made : List String
  held : List Stated
  prems : List Stated
  goal : Stated

/-- The clauses of a question over the values of a state: each read of them has
a value there, and each measure of a mapped observation is read at the node
checked against its version (`pointMeasures`). The names the map gave keep
their evidence; an added node is known only to hold a value. -/
def prepareWith (st : State σ) (hs ps : List Stated) (g : Stated) (asked : List ReadUse) : Option (PreparedClauses σ) :=
  let us := (hs ++ ps ++ [g]).flatMap Stated.readUses
  let (t, raw) := st.valuesFor (us.map (·.root)) (entryVersion st) (some asked) (parts := true)
  let m : ReadMap := { raw with requests := some us }
  match hs.mapM (Stated.checkedValues σ m · []), ps.mapM (Stated.checkedValues σ m · []),
      g.checkedValues σ m [] with
  | some hs', some ps', some g' =>
    let (out, bs) := pointMeasures st t m us
    if out.WellFormed then
      some {
        state := out
        typed := typedOperands out.nodes (mappedTyped st t m us ++ observedRoots st)
        made := mappedMade m us ++ ContractMeasures.suppliedNames out bs
        held := hs'.map (ContractMeasures.stated bs)
        prems := ps'.map (ContractMeasures.stated bs)
        goal := ContractMeasures.stated bs g' }
    else none
  | _, _, _ => none

/-- Whether clauses may be read in a state: it is formed, no read is of a name
in scope that a constant has too, and each clause is of the form. -/
def readable (st : State σ) (cs : List Stated) : Bool :=
  st.WellFormed && (cs.flatMap Stated.readUses).all
    (fun u => (st.names.lookup u.root).isNone || (σ.constant u.root).isNone) &&
    cs.all statedShapedB

/-- Whether a clause, under clauses that hold with their reads defined and
premises, is derived in a state: they may be read there, each read has a value,
and the one derivation derives the clause over those values. -/
def derivesAsking (st : State σ) (hs ps : List Stated) (g : Stated) (asked : List ReadUse) : Bool :=
  readable st (hs ++ ps ++ [g]) &&
    (prepareWith st hs ps g asked).any fun c => derivesValues c.state c.typed c.prems c.goal c.held c.made

def prepareClauses (st : State σ) (hs ps : List Stated) (g : Stated) :=
  prepareWith st hs ps g ((hs ++ ps ++ [g]).flatMap Stated.readUses)

/-- With no other evidence request the occurrences exactly as written. -/
def derivesStated (st : State σ) (hs ps : List Stated) (g : Stated) : Bool :=
  derivesAsking st hs ps g ((hs ++ ps ++ [g]).flatMap Stated.readUses)

/-- Compare all subscripts of a single path. Keep the base and each
non-index step fixed. A separate comparison is built for each candidate. -/
def pathCondition : Term → Term → Option Rel
  | .deref x, .deref y =>
    if x.beq y then some (.cmp .eq (.lit 64 false 0) (.lit 64 false 0)) else none
  | .index a i, .index b j => (pathCondition a b).map fun r => .truth2 .band r (.cmp .eq i j)
  | .field a x, .field b y | .measure a x, .measure b y =>
    if x == y then pathCondition a b else none
  | .payload a v x, .payload b w y =>
    if v == w && x == y then pathCondition a b else none
  | _, _ => none

/-- A comparison may introduce an entry parameter that the goal does
not mention. Only a read of its current version with an unconditional
type fact witnesses the presence of that name. -/
def positionSource (st : State σ) (us : List ReadUse) (u : ReadUse) : Bool :=
  u.selection.isNone && (us.any (fun a => a.root == u.root && a.selection.isNone) ||
    ((st.names.lookup u.root).bind st.rootVer).any fun ver =>
      st.nodes.any fun n => st.readPlain n.name && match n.kind with
        | .val (.read v []) => v == ver
        | _ => false)

/-- Resolve the reference as valuesFor does. Restrict the comparison
to the descriptor at that capture before building the disjunction.
A stale frozen position would otherwise force mapLeg to reject even
the other, usable observations in the same request. -/
def currentObservations (st : State σ) (x : String) : List ReadUse := Id.run do
  let some root := st.names.lookup x | return []
  let some ver := st.rootVer root | return []
  if !st.isVer ver then return []
  let key := st.readKey ver []
  let view := st.readInto key root []
  let ref := view.canon key
  let some t := view.singleTarget ref | return []
  let some d := view.formal? t.root | return []
  if d.parameter != x || d.capture != ref || !t.path.isEmpty ||
      !(t.capture == .plain || t.capture.isRun) then return []
  let usable := fun (req : Bool) (w : ReadUse) =>
    State.observes σ d req (view.depKept d) w w w.term w.term
  return d.requirements.filter (usable true) ++ d.postconditions.filter (usable false)

def pathChoices (st : State σ) (u : ReadUse) : List (ReadUse × Rel) :=
  if u.scope.isEmpty && u.selection == some false && u.term.belowSlot then
    (currentObservations st u.root).filterMap fun w => do
      guard (w.root == u.root && w.selection == some false && w.scope.isEmpty && w.term.belowSlot)
      let r ← pathCondition u.term w.term
      return (w, r)
  else []

def onePath : List (ReadUse × Rel) → Option Rel
  | [] => none
  | (_, r) :: rest => some (match onePath rest with
    | none => r
    | some s => .truth2 .bor r s)

/-- Ask only the original state about scalar positions. The comparison
cannot appeal to the goal or recursively request the same selection.
The ordinary version check still tests every candidate for activation,
frozen dependencies, capture and observation by this formal. -/
def pathRequests (st : State σ) (us : List ReadUse) (u : ReadUse) : List ReadUse :=
  let choices := pathChoices st u
  match onePath choices with
  | some r => if (r.readUses []).all (positionSource st us) && derivesStated st [] [] (.rel r)
    then choices.map Prod.fst else [u]
  | none => [u]

/-- Include the reads of proved type information in the request map.
Only the preceding state justifies a replacement in that map. The state's own
check comes last, for the questions that do replace a read. -/
def derivesSelected (st : State σ) (hs ps : List Stated) (g : Stated) : Bool :=
  let us := (hs ++ ps ++ [g]).flatMap Stated.readUses
  us.any (fun u => u.selection == some false && u.term.belowSlot) &&
    let asked := us.flatMap (pathRequests st us)
    !(State.listSame ReadUse.same us asked) && st.WellFormed && derivesAsking st hs ps g asked

/-! ## Reads through a reference parameter

The version of a parameter's referent agrees with the store at the parts the
function's clauses read and at no other [STATE-6], so the state does not say
that it holds a whole value of its type. The frame an obligation is asked in
does: a valid reference to one place leads to a value of its type there, and
each element of a range one leads to a value of the element type. So a read
below it has a value where its subscripts lie inside the lengths and each
variant it names is the one held. -/

/-- A read through a parameter's referent or a captured run. A local
run also supplies typed elements when the clause reads through it. -/
def heldReferent (run : Bool) (st : State σ) (us : List ReadUse) (x : String) (a : Bool) : Option σ.Ty :=
  if (run || st.selectsFormal x) && us.any (fun u => u.root == x && u.selection == some a) then
    match (st.names.lookup x).bind st.rootVer with
    | some ver =>
      if st.readsTarget ver && (st.targetsOf st.nodes.length ver).all (fun t => t.capture.isRun == run) then
        (st.tyOf ver).bind σ.referent
      else none
    | none => none
  else none

/-- Whether a read of a range begins at an element of it or at its length. A
range has neither fields nor payloads. -/
def entersRun : Term → Bool
  | .field t _ | .payload t _ _ =>
    match t with
    | .deref _ => false
    | _ => entersRun t
  | .index t _ | .measure t _ => entersRun t
  | _ => true

/-- Whether a read is one the clauses make, or begins where one of them does and
a range admits it, or goes through such a reference: the value that leads to has
its type, and so has each part a read of it reaches. -/
def sourced (st : State σ) (us : List ReadUse) (u : ReadUse) : Bool :=
  us.any u.same || (entersRun u.term && us.any fun b => b.root == u.root && b.selection == u.selection) ||
    match u.selection with
    | some a => (heldReferent false st us u.root a).isSome ||
        (entersRun u.term && (heldReferent true st us u.root a).isSome)
    | none => false

/-- A relation at the tuples of some binders at which guards hold: a relation
alone where there are neither. -/
def inScope (bs : List Binder) (gs : List Rel) (r : Rel) : Stated :=
  if bs.isEmpty && gs.isEmpty then .rel r else .range { name := "", binders := bs, guards := gs, concl := [r] }

/-- Relations that hold there with their reads defined, as clauses. -/
def knownAt (bs : List Binder) (gs : List Rel) (rs : List Rel) : List Stated :=
  if bs.isEmpty && gs.isEmpty then rs.map .rel
  else if rs.isEmpty then [] else [.range { name := "", binders := bs, guards := gs, concl := rs }]

/-- What a term that has a value of a type states of it: its range, or that it
holds one of its variants. -/
def heldRels (σ : StateSetting) (ty : σ.Ty) (t : Term) : List Rel :=
  match σ.range ty, σ.variants ty with
  | some (lo, hi), _ => [.cmp .le (.lit 64 true lo) t, .cmp .le t (.lit 64 true hi)]
  | none, some (v :: vs) => [vs.foldl (fun r w => .truth2 .bor r (.isV t false w)) (.isV t false v)]
  | none, some [] => []
  | none, none => [.paired t t]

/-- A name no source name spells. -/
def baseProbe : String := "%base"

/-- The length of a value of a type: the literal the type fixes, or the value's
measure, with that it has one. -/
def lenBelow (σ : StateSetting) (ty : σ.Ty) (t : Term) : List Rel × Term :=
  match fixedLen σ ty (.name baseProbe) with
  | some l => ([], l)
  | none => ([.paired (.measure t "len") (.measure t "len")], .measure t "len")

/-- The type of a range a term reads the elements of. -/
def runType (st : State σ) (us : List ReadUse) (bs : List Binder) : Term → Option σ.Ty
  | .deref (.name x) => if bs.any (·.var == x) then none else heldReferent true st us x false
  | .deref (.entry (.name x)) => if bs.any (·.var == x) then none else heldReferent true st us x true
  | _ => none

/-- Whether an index is shown to lie below a length, given with what is known
of it, at the tuples of some binders at which guards hold. -/
def insideLen (ask : List Stated → Stated → Bool) (bs : List Binder) (gs ks : List Rel) (len : List Rel × Term)
    (i : Term) : Bool :=
  ask (knownAt bs gs ks) (inScope bs gs (.cmp .le (.lit 64 false 0) i)) &&
    ask (knownAt bs gs (len.1 ++ ks)) (inScope bs gs (.cmp .lt i len.2))

/-- The type of a read below such a referent that has a value at the tuples of
some binders at which guards hold. `ask` says whether a clause is derived, from
others that hold with their reads defined. A bound variable has no referent. -/
def heldType (st : State σ) (us : List ReadUse) (ask : List Stated → Stated → Bool) (bs : List Binder)
    (gs : List Rel) : Term → Option σ.Ty
  | .deref t =>
    match t with
    | .name x => if bs.any (·.var == x) then none else heldReferent false st us x false
    | .entry (.name x) => if bs.any (·.var == x) then none else heldReferent false st us x true
    | _ => none
  | .field t f => (heldType st us ask bs gs t).bind fun ty => (σ.field ty f).map (·.2)
  | .payload t vn f =>
    (heldType st us ask bs gs t).bind fun ty =>
      if ask (knownAt bs gs (heldRels σ ty t)) (inScope bs gs (.isV t false vn)) then (σ.payloadField ty vn f).map (·.2) else none
  | .index t i =>
    let ks := ((heldType st us ask bs gs i).map fun e => heldRels σ e i).getD []
    match runType st us bs t with
    | some ty => (σ.element ty).bind fun el =>
      let len := Term.measure t "len"
      if insideLen ask bs gs ks ([.paired len len], len) i then some el else none
    | none => (heldType st us ask bs gs t).bind fun ty => (σ.element ty).bind fun el =>
      if σ.selectsElement ty && insideLen ask bs gs ks (lenBelow σ ty t) i then some el else none
  | _ => none

/-- Whether such a read, or a measure of one, has a value. -/
def heldValue (st : State σ) (us : List ReadUse) (ask : List Stated → Stated → Bool) (bs : List Binder)
    (gs : List Rel) (t : Term) : Bool :=
  (heldType st us ask bs gs t).isSome ||
    match t with
    | .measure u m => (heldType st us ask bs gs u).any fun ty => σ.hasMeasure ty m
    | _ => false

/-- What is known of such a read. -/
def heldFacts (st : State σ) (us : List ReadUse) (ask : List Stated → Stated → Bool) (bs : List Binder)
    (gs : List Rel) (t : Term) : List Rel :=
  match heldType st us ask bs gs t with
  | some ty => heldRels σ ty t
  | none => if heldValue st us ask bs gs t then [.paired t t] else []

/-- Whether a clause is derived from premises and clauses that hold with their
reads defined, where each read of those and of the clause is sourced. -/
def derivesFrom (st : State σ) (us : List ReadUse) (ps hs : List Stated) (g : Stated) : Bool :=
  (hs.flatMap Stated.readUses).all (sourced st us) && (derivesStated st hs ps g || derivesSelected st hs ps g)

/-- `derivesFrom` of a clause of its own. -/
def asks (st : State σ) (us : List ReadUse) (ps hs : List Stated) (s : Stated) : Bool :=
  s.readUses.all (sourced st us) && derivesFrom st us ps hs s

/-- The values a term reads a variant's field of. -/
def variantValues : Term → List Term
  | .payload t _ _ => variantValues t ++ [t]
  | .field t _ | .index t _ | .measure t _ => variantValues t
  | _ => []

/-- Check each newly reached base in the original scope. In particular a
measure inside an index has its own base, even below another formal. -/
def heldMeasureVisit (σ : StateSetting) (baseType : Term → Option σ.Ty) (p : MeasureKey) :
    Tr σ (MeasureVisit σ) :=
  .ok ⟨none, match baseType p.1 with
    | some ty => if σ.hasMeasure ty p.2 then σ.fullMeasureFacts ty p.2 p.1 (.measure p.1 p.2) else []
    | none => []⟩

def heldMeasures (σ : StateSetting) (baseType : Term → Option σ.Ty) (ts : List Term) : List Rel :=
  let todo := measuresIn ts
  match measureClosure (heldMeasureVisit σ baseType) (measureWork σ baseType todo) [] todo with
  | .ok visits => visits.flatMap fun v => v.2.rels
  | .error _ => []

/-- What is known of the terms of some reads at the tuples of some binders at
which guards hold, in one clause: an instance takes a value for each binder from
the clause's own reads, so a clause for each term would have none for a binder
that another term selects [DER-1]. A read of a variant's field needs that the
value holding it is present, which the bounds of that value's tag say
(`partMade`), so what is known of that value is stated with it. -/
def heldOf (st : State σ) (us : List ReadUse) (ask : List Stated → Stated → Bool) (bs : List Binder)
    (gs : List Rel) (reads : List ReadUse) : List Stated :=
  let ts := distinctTerms (reads.map (·.term))
  let vs := (ts.filter fun t => !(variantValues t).isEmpty && heldValue st us ask bs gs t).flatMap variantValues
  knownAt bs gs ((distinctTerms (ts ++ vs)).flatMap (heldFacts st us ask bs gs) ++
    heldMeasures σ (heldType st us ask bs gs) ts)

/-- That a binder's range has integers for its ends wherever the variables
before it lie in theirs: each end compared with itself. -/
def endsOwed (pre : List Binder) (b : Binder) : Stated :=
  .range { name := "", binders := pre, guards := [], concl := [.cmp .le b.lo b.lo, .cmp .le b.hi b.hi] }

/-- What is known, beside `hs`, of the reads a clause makes under its binders:
of each binder's ends under the binders before it, of the guards under them
all, and of the conclusions where the guards hold. It goes on below a binder
whose range is shown to have a value. -/
def heldUnder (st : State σ) (us : List ReadUse) (ask : List Stated → List Stated → Stated → Bool)
    (c : RangeClause) : List Stated → List Binder → List Binder → List Stated
  | hs, pre, [] =>
    let hs := hs ++ heldOf st us (ask hs) pre [] (c.guards.flatMap (Rel.readUses pre))
    hs ++ heldOf st us (ask hs) pre c.guards (c.concl.flatMap (Rel.readUses pre))
  | hs, pre, b :: rest =>
    let hs := hs ++ heldOf st us (ask hs) pre [] (b.lo.readUses pre ++ b.hi.readUses pre)
    if ask hs [] (endsOwed pre b) then heldUnder st us ask c hs (pre ++ [b]) rest else hs

/-- The reads a clause makes under binders their terms do not name. -/
def closedUses (s : Stated) : List ReadUse :=
  s.readUses.filter fun u => !u.term.names.any fun x => u.scope.any (·.var == x)

/-- The same of a clause that may have no binders. What is known of a read that
names no binder is stated outside them all: as a clause over a binder that no
read of it selects, it would have no instance [DER-1]. -/
def heldIn (st : State σ) (us : List ReadUse) (ask : List Stated → List Stated → Stated → Bool) (hs : List Stated) :
    Stated → List Stated
  | .rel r => hs ++ heldOf st us (ask hs) [] [] (r.readUses [])
  | .range c => heldUnder st us ask c (hs ++ heldOf st us (ask hs) [] [] (closedUses (.range c))) [] c.binders

/-- Whether a clause is derived from premises, with what is known of its reads
through a reference parameter. -/
def derivesHeld (st : State σ) (ps : List Stated) (g : Stated) : Bool :=
  derivesStated st [] ps g || (derivesSelected st [] ps g ||
    let us := (ps ++ [g]).flatMap Stated.readUses
    us.any (fun u => u.selection.any fun a => (heldReferent false st us u.root a).isSome ||
        (heldReferent true st us u.root a).isSome) &&
      derivesFrom st us ps ((ps ++ [g]).foldl (heldIn st us fun hs ks => asks st us ps (hs ++ ks)) []) g)

/-- Whether each range of some binders is shown to have a value under those
before it. -/
def rangesValued (ask : List Stated → Stated → Bool) : List Binder → List Binder → Bool
  | _, [] => true
  | pre, b :: rest => ask [] (endsOwed pre b) && rangesValued ask (pre ++ [b]) rest

/-- What holds of a read wherever it is defined [REL-4]: its subscript selects an
existing element, and the value whose payload it reads holds that variant. -/
def definedGuards : Term → List Rel
  | .index t i => [.cmp .le (.lit 64 false 0) i, .cmp .lt i (.measure t "len")]
  | .payload t vn _ => [.isV t false vn]
  | _ => []

/-- One conclusion of a range clause, at the tuples at which the clause says it
holds: those at which its reads and the guards' are defined [REL-3]. What is known
of those reads there is a guard as well, as an instance of a clause of its own would
need a subscript that selects it [DER-1]. Nothing is asked of the values a read only
passes through: a parameter's version agrees with the store at the clauses' own reads
alone [STATE-6]. -/
def whereRead (st : State σ) (us : List ReadUse) (ask : List Stated → Stated → Bool) (c : RangeClause) (r : Rel) :
    RangeClause :=
  let ts := distinctTerms (c.guards.flatMap Rel.reads ++ r.reads)
  let gs := c.guards ++ ts.flatMap definedGuards
  let rs := distinctTerms ((c.guards.flatMap (Rel.readUses c.binders) ++ r.readUses c.binders).map (·.term))
  { c with guards := gs ++ rs.flatMap (heldFacts st us ask c.binders gs), concl := [r] }

/-- Whether each conclusion of a range clause is derived at those tuples. -/
def derivesWhereRead (st : State σ) (ps : List Stated) (c : RangeClause) : Bool :=
  let us := (ps ++ [Stated.range c]).flatMap Stated.readUses
  !c.concl.isEmpty && c.concl.all fun r =>
    let g := Stated.range (whereRead st us (asks st us ps) c r)
    g.readUses.all (sourced st us) && derivesHeld st ps g

/-- Whether a clause is derived as it is stated. A range clause's conclusions are
so where their reads are defined, which obligations of their own ask. -/
def derivesHolds (st : State σ) (ps : List Stated) : Stated → Bool
  | .rel r => derivesHeld st ps (.rel r)
  | .range c => derivesHeld st ps (.range c) || derivesWhereRead st ps c

/-- What asks that a read is defined under binders. A read is defined where it
has a value, which the comparison of it with itself asks. A range's referent
selection has none: it is defined where its reference is valid [REL-4], so where
the state resolves the reference (`rangeReferent`), and no binder hides its
name, only the binders are left to ask, each that its ends have values. -/
def definedQuestion (st : State σ) (bs : List Binder) (t : Term) : Stated :=
  if (t.throughParameter?.any fun p => bs.all (·.var != p.1)) && rangeReferent st t then
    .range { name := "", binders := bs, guards := [], concl := [] }
  else .range { name := "", binders := bs, guards := [], concl := [.paired t t] }

/-- The one derivation of an obligation in a state. A read outside every range
is defined where it has a value, which the comparison of it with itself asks, or
which the reference parameter it goes through gives (`heldValue`), and a range
where its reference is one (`rangeReferent`). One under binders is asked as
`definedQuestion` says. -/
def derives (st : State σ) : Obligation → Bool
  | .holds _ _ s _ | .routed _ _ s => derivesHolds st [] s
  | .entails ps g => derivesHolds st ps g
  | .defined _ _ t =>
    !t.hasStep || rangeReferent st t || derivesStated st [] [] (.rel (.paired t t)) ||
      heldValue st (t.readUses []) (asks st (t.readUses []) []) [] [] t
  | .scopedDefined _ _ bs t =>
    let g := Stated.range { name := "", binders := bs, guards := [], concl := [.paired t t] }
    let ask := asks st g.readUses []
    derivesHeld st [] (definedQuestion st bs t) || (rangesValued ask [] bs && heldValue st g.readUses ask bs [] t)

end Kernel.ObligationProblem
