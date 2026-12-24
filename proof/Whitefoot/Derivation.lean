import Whitefoot.Theory

/-!
# The one derivation (DER-1, DER-2, DER-3)

The derivation of an obligation: its problem, completed by steps 1 and 2
(instances and definitions), decided by step 4 over the theory step of
`Theory.lean`, with DER-2's two ceilings on the problem's size and DER-3's
basis, the theory step alone on the state's facts.

Three readings, where the rules leave something open (recorded in
`research/investigations/spec-redesign/LEAN-L9.md`):

- (a) DER-1 step 1 forms instances "after step 2 has added every definition",
  while step 2 opens the values instances name. The model opens definitions,
  forms the first round of instances, opens again, forms the second round,
  and opens again; DER-2's atoms are counted after the last opening.
- (b) A fact's condition "over the branches taken" is a list of selector
  equalities, one for each join it depends on and the case it took
  (`Join`). A fact with a condition holds in a branch once the branch's
  literals entail its condition, as an instance's premises are entailed, so
  no join's choice is split for it. A selector is no value, and a
  well-formed problem names it only in conditions (`Problem.WellFormed`).
- (c) The negation of an owed range clause: fresh values for its bound
  variables, each within its range, the guards holding, and the disjunction,
  over the conclusions, of that conclusion's own reads defined and the
  conclusion false. Refuting it adds the clause as a range fact.

Every order the derivation could choose is a parameter (`Strategy`): the
theory step's orders, which open item a branch is split on next, and which
join choice a round of probing tries next. No order is fixed in the model;
DER-1 says no order changes the outcome, and `DerChoiceFree` states it.
-/

namespace Kernel.Der

/-! ## Steps 1 and 2: the problem completed -/

/-- A literal that holds where its premises do: an instance's conclusion
under its ranges, guards and the definedness of the reads it depends on, or
a fact under its condition. -/
structure Impl where
  prem : List Lit
  concl : Lit
  deriving DecidableEq

/-- The read of a written version, opened by its cases [STATE-3], or a
computed truth value, opened by its two: each case is the literals that
select it and give the value there. -/
structure Def where
  atom : Atom
  cases : List (List Lit)

/-- A join's choice for one value it defines: one case for each case of the
join, its selector equality, conditions and value. -/
structure Choice where
  join : Nat
  sel : Atom
  atom : Atom
  /-- the values the choice names besides `atom`: those its join's inputs'
  facts name and those its cases name, its selector apart, fixed when it is
  opened (`openChoice`), so probing, which drops cases, keeps them -/
  names : List Atom
  cases : List (List Lit)

/-- The ceiling a problem exceeds [DER-2]. -/
inductive Ceiling where
  | atoms
  | instances
  deriving DecidableEq

/-- The problem as steps 1 and 2 complete it. -/
structure St where
  reads : List Read
  next : Atom
  /-- the facts with no condition and the obligation's negation -/
  lits : List Lit
  /-- the join bounds and the type ranges -/
  bounds : List Lit
  /-- the facts with a condition -/
  facts : List Impl
  /-- the instances formed -/
  insts : List Impl
  defs : List Def
  choices : List Choice
  /-- the atoms already opened -/
  seen : List Atom
  /-- each instance formed: its range fact's index and its tuple -/
  formed : List (Nat × List Affine)
  /-- each instance formed below an unchanged atom: the index of the fact
  that states it, the instance asserting it, and the path below its place -/
  below : List (Nat × Impl × List Step) := []

/-- The atom of the read of `ver` along `path`, a new one when the problem
has no such read. -/
def St.register (st : St) (ver : Nat) (path : List Step) : Atom × St :=
  match st.reads.find? (fun r => r.ver == ver && r.path == path) with
  | some r => (r.atom, st)
  | none => (st.next, { st with reads := st.reads ++ [⟨st.next, ver, path⟩], next := st.next + 1 })

def implAtoms (ims : List Impl) : List Atom :=
  ims.flatMap (fun i => litAtoms i.prem ++ i.concl.atoms)

def casesAtoms (cs : List (List Lit)) : List Atom := cs.flatMap litAtoms

/-- The atoms a value of the problem is reached through: named by its
literals, its facts and instances, or a definition or join choice already
opened, and the subscripts of the reads among them. -/
def St.named (st : St) : List Atom :=
  let direct := litAtoms st.lits ++ implAtoms st.facts ++ implAtoms st.insts ++
    st.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++
    st.choices.flatMap (fun c => c.atom :: casesAtoms c.cases)
  direct ++ (st.reads.filter (fun r => direct.contains r.atom)).flatMap (fun r => pathAtoms r.path)

-- spec DER-2 1764f4b4b716f848
/-- DER-2's count of a problem's atoms: its distinct atoms, and for each
exclusion its expression atom and one atom for each distinct member of its
set. -/
def St.atomCount (st : St) : Nat :=
  let all := litAtoms st.lits ++ litAtoms st.bounds ++ implAtoms st.facts ++ implAtoms st.insts ++
    st.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++
    st.choices.flatMap (fun c => c.sel :: c.atom :: c.names ++ casesAtoms c.cases) ++
    readAtoms st.reads
  let lits := st.lits ++ st.bounds ++ st.facts.flatMap (fun i => i.prem ++ [i.concl]) ++
    st.insts.flatMap (fun i => i.prem ++ [i.concl]) ++
    st.defs.flatMap (fun d => d.cases.flatMap id) ++
    st.choices.flatMap (fun c => c.cases.flatMap id)
  let excls := dedup ((lits.flatMap Lit.clos).filterMap (fun l => match l with
    | .excl e s => some (e, s)
    | _ => none))
  (distinctSorted all).length + excls.foldl (fun n x => n + 1 + (dedup x.2).length) 0

/-- The value of a read at or below a written place: the written integer
at the place itself, the written aggregate's content along the rest of the
path below it, and none for a value of its own or above the place. -/
def atValue (st : St) (r : Read) (place : List Step) (w : WVal) : List Lit × St :=
  if r.path.length < place.length then ([], st)
  else
    let rest := r.path.drop place.length
    match w with
    | .atom x => if rest.isEmpty then ([.eq (Affine.var r.atom - Affine.var x)], st) else ([], st)
    | .read v' p' =>
      let (b, st') := st.register v' (p' ++ rest)
      ([.eq (Affine.var r.atom - Affine.var b)], st')
    | .own => ([], st)

-- spec DER-1 a128a940e814d4b5
/-- The choice of the join `jn` for the value or read `a`, with its cases.
It names the values the join's inputs' facts name and the values all of its
cases name, the selector and `a` apart, a condition being a fact of its
input: a case probing later drops still counts toward its nearness. -/
def openChoice (jn : Join) (a : Atom) (cases : List (List Lit)) : Choice :=
  ⟨jn.id, jn.sel, a, jn.names ++ (casesAtoms cases).filter (fun x => x != jn.sel && x != a), cases⟩

-- spec DER-1 2930eb7459e76546
/-- Opens one read the problem reaches by its version's definition: a
written version by STATE-3's cases over where the read's path meets the
written place, and a joined version as a choice among the version each case
of its join passes. -/
def openRead (p : Problem) (st : St) (r : Read) : St :=
  match p.vers.find? (fun d => d.1 == r.ver) with
  | none => st
  | some (_, .write old place w) =>
    let common := r.path.zip place
    let conflict := common.any (fun q => match q with
      | (.sel a, .sel b) => a != b
      | (.sub _, .sub _) => false
      | _ => true)
    let diffs := common.filterMap (fun q => match q with
      | (.sub a, .sub b) => some (a - b)
      | _ => none)
    if conflict then
      let (o, st) := st.register old r.path
      { st with defs := st.defs ++ [⟨r.atom, [[.eq (Affine.var r.atom - Affine.var o)]]⟩] }
    else
      -- the case at or below the written place: every subscript agrees
      let (valLits, st) := atValue st r place w
      let atCase := diffs.map Lit.eq ++ valLits
      -- the cases apart from it: some subscript differs, and the read is the old version's
      if diffs.isEmpty then { st with defs := st.defs ++ [⟨r.atom, [atCase]⟩] }
      else
        let (o, st) := st.register old r.path
        let apart := diffs.map (fun d => [.ne d, .eq (Affine.var r.atom - Affine.var o)])
        { st with defs := st.defs ++ [⟨r.atom, atCase :: apart⟩] }
  | some (_, .joined j vers) =>
    match p.joins.find? (fun jn => jn.id == j) with
    | none => st
    | some jn =>
      let (cases, st) := (List.range jn.cases.length).foldl (fun (acc : List (List Lit) × St) (i : Nat) =>
        let conds := Lit.eq (Affine.var jn.sel - Affine.ofConst (i : Int)) :: jn.cases.getD i []
        match vers.getD i none with
        | some v' =>
          let (b, st') := acc.2.register v' r.path
          (acc.1 ++ [conds ++ [.eq (Affine.var r.atom - Affine.var b)]], st')
        | none => (acc.1 ++ [conds], acc.2)) ([], st)
      { st with choices := st.choices ++ [openChoice jn r.atom cases] }

-- spec DER-1 2930eb7459e76546
/-- The choice a joined value opens: one case for each case of its join,
its selector equality, conditions and the value it passes. -/
def openValue (jn : Join) (a : Atom) (vs : List (Option Affine)) : Choice :=
  openChoice jn a ((List.range jn.cases.length).map (fun (i : Nat) =>
    (Lit.eq (Affine.var jn.sel - Affine.ofConst (i : Int)) :: jn.cases.getD i []) ++
      (match vs.getD i none with
      | some x => [.eq (Affine.var a - x)]
      | none => [])))

-- spec DER-1 2930eb7459e76546
/-- The definition a computed truth value opens: it holds `True` and the
relation it states holds, or it holds `False` and that relation's negation
does. -/
def TruthDef.opened (t : TruthDef) : Def :=
  ⟨t.tag, [[.eq (Affine.var t.tag - Affine.ofConst (t.yes : Int)), t.stated],
    [.eq (Affine.var t.tag - Affine.ofConst (t.no : Int)), t.stated.neg]]⟩

/-- One pass of step 2: every read, computed truth value and joined value
reached and not yet opened is opened. -/
def openPass (p : Problem) (st : St) : St :=
  let named := st.named
  let st := st.reads.foldl (fun st r =>
    if st.seen.contains r.atom || !named.contains r.atom then st
    else openRead p { st with seen := r.atom :: st.seen } r) st
  let st := p.truths.foldl (fun st t =>
    if st.seen.contains t.tag || !named.contains t.tag then st
    else { st with seen := t.tag :: st.seen, defs := st.defs ++ [t.opened] }) st
  p.joins.foldl (fun st jn => jn.values.foldl (fun st v =>
    if st.seen.contains v.1 || !named.contains v.1 then st
    else { st with seen := v.1 :: st.seen, choices := st.choices ++ [openValue jn v.1 v.2] }) st) st

/-- How far step 2 has got: the problem's atoms and the atoms opened. -/
def St.progress (st : St) : Nat := st.atomCount + st.seen.length

/-- What is left of the most step 2 can get to: the opened are among the
atoms, so while the problem holds at most 4096 atoms its progress is at most
8192. -/
def St.room (st : St) : Nat := 8193 - st.progress

-- spec DER-1 2930eb7459e76546
-- spec DER-2 1764f4b4b716f848
/-- Step 2: passes until one opens nothing, or until the problem holds more
than 4096 atoms, which puts it over DER-2's atoms' ceiling; every pass that
opens something adds an atom or an opened one, and the opened are among the
atoms, so this ends. -/
def openAll (p : Problem) (st : St) : St :=
  let st' := openPass p st
  if st'.atomCount ≤ 4096 then
    match below St.room st' st with
    | some ⟨st'', _⟩ => openAll p st''
    | none => st'
  else st'
termination_by st.room

/-- A substitution of atoms by expressions. -/
def substGet (σ : List (Atom × Affine)) (a : Atom) : Affine :=
  match σ.find? (fun t => t.1 == a) with
  | some t => t.2
  | none => Affine.var a

/-- A literal with the substitution made in each of its expressions, a
domain atom's components and an unchanged atom's subscripts included. -/
def Lit.subst (σ : List (Atom × Affine)) (l : Lit) : Lit :=
  l.map (Affine.bind (substGet σ))

def Step.subst (σ : List (Atom × Affine)) : Step → Step
  | .sel l => .sel l
  | .sub e => .sub (e.bind (substGet σ))

/-- The bound variables replaced by `ts` and each of the fact's reads, in
order, by the problem's read at its path with the bound variables and the
fact's earlier reads replaced, registered where the problem has none. -/
def bindSchema (st : St) (s : Schema) (ts : List Affine) : List (Atom × Affine) × St :=
  let σ0 := (s.vars.map (·.atom)).zip ts
  s.reads.foldl (fun (acc : List (Atom × Affine) × St) r =>
    let (a, st') := acc.2.register r.ver (r.path.map (Step.subst acc.1))
    ((r.atom, Affine.var a) :: acc.1, st')) (σ0, st)

/-- The literals that put the bound variables, replaced by `ts`, within
their ranges. -/
def rangeLits (s : Schema) (σ : List (Atom × Affine)) (ts : List Affine) : List Lit :=
  (s.vars.zip ts).foldl (fun acc vt =>
    acc ++ [Lit.le (vt.1.lo.bind (substGet σ) - vt.2)] ++
      (match vt.1.hi with
      | some h => [Lit.le (vt.2 - h.bind (substGet σ) + 1)]
      | none => [])) []

-- spec DER-1 4dc7d437503cfa63
/-- An instance of a range fact at a tuple: each conclusion, with the
definedness of the reads it depends on, asserted where its ranges, its
guards and that definedness hold [REL-4]. -/
def instantiate (st : St) (s : Schema) (ts : List Affine) : List Impl × St :=
  let (σ, st) := bindSchema st s ts
  let pre := rangeLits s σ ts ++ s.guards.map (Lit.subst σ)
  (s.concls.map (fun c => ⟨pre ++ c.2.map (Lit.subst σ), Lit.subst σ c.1⟩), st)

def stepAt? (path : List Step) (k : Nat) : Option Step := path[k]?

/-- The value a read of the problem gives the bound variable `x` through the
fact's read `t`, whose subscript at position `k` is `x` bare: the read must
be of the same version and shape, with each other subscript that names no
bound variable written identically. -/
def matchAt (s : Schema) (t : Read) (k : Nat) (r : Read) : Option Affine :=
  let bound := s.vars.map (·.atom)
  let agrees := (List.range t.path.length).all (fun j =>
    j == k || (match stepAt? t.path j, stepAt? r.path j with
      | some (.sel a), some (.sel b) => a == b
      | some (.sub e), some (.sub f) => e.atoms.any (fun a => bound.contains a) || e == f
      | _, _ => false))
  if r.ver == t.ver && r.path.length == t.path.length && agrees then
    match stepAt? r.path k with
    | some (.sub e) => some e
    | _ => none
  else none

/-- The values the reads `reads` select for the bound variable `x` through
the fact's own reads whose subscript is `x` bare. -/
def triggerValues (s : Schema) (x : Atom) (reads : List Read) : List Affine :=
  s.reads.foldl (fun acc t =>
    acc ++ (List.range t.path.length).foldl (fun acc2 k =>
      match stepAt? t.path k with
      | some (.sub e) =>
        if e == Affine.var x then acc2 ++ reads.filterMap (matchAt s t k) else acc2
      | _ => acc2) []) []

/-- The two whole reads an unchanged atom equates, each a version and the
path of the atom's place; none of any other literal. -/
def Lit.sides : Lit → List (Nat × List Step)
  | .same v p v' p' true => [(v, p), (v', p')]
  | _ => []

-- spec DER-1 4dc7d437503cfa63
/-- The values the reads `reads` select for the bound variable `x` through
the places the fact's unchanged atoms name: a read at such a place or below
it, in either version, selects as one of the fact's own reads does. -/
def sideValues (s : Schema) (x : Atom) (reads : List Read) : List Affine :=
  (s.concls.flatMap (fun c => c.1.sides)).flatMap (fun t =>
    (List.range t.2.length).flatMap (fun k =>
      match stepAt? t.2 k with
      | some (.sub e) =>
        if e == Affine.var x then
          reads.filterMap (fun r => matchAt s ⟨0, t.1, t.2⟩ k { r with path := r.path.take t.2.length })
        else []
      | _ => []))

/-- The values a literal compares the value `a` with: the other side of a
comparison in which `a` stands alone, and each member of an exclusion or
membership over such an expression, which compares it with each member. -/
def familyValues (a : Atom) (ls : List Lit) : List Affine :=
  ls.flatMap (fun l =>
    let compared : List Affine := (match l with
      | .le e | .eq e | .ne e => [e]
      | .excl e s | .inSet e s => s.map (fun m => e - Affine.ofConst m)
      | _ => [])
    compared.filterMap (fun e =>
      let c := e.coeff a
      if c == 1 || c == -1 then some (Affine.scale (-c) (e - Affine.term a c)) else none))

/-- Every tuple taking one value of each list. -/
def tuples : List (List Affine) → List (List Affine)
  | [] => [[]]
  | vs :: rest => vs.foldl (fun acc v => acc ++ (tuples rest).map (v :: ·)) []

-- spec DER-1 4dc7d437503cfa63
/-- One round of step 1: each range fact instantiated once at each tuple not
yet formed whose every bound variable takes a value one of the reads
`reads` selects through one of the fact's own reads whose subscript is that
bare bound variable, a family at each value one of the literals `ls`
compares its value with. It gives the instances formed, each with the index
of its fact. -/
def instRound (schemas : List Schema) (st : St) (reads : List Read) (ls : List Lit) :
    St × List (Nat × Impl) :=
  ((List.range schemas.length).zip schemas).foldl (fun (acc : St × List (Nat × Impl)) ix =>
    let s := ix.2
    let values := s.vars.map (fun v => dedup (match s.family with
      | some a => familyValues a ls
      | none => triggerValues s v.atom reads ++ sideValues s v.atom reads))
    (tuples values).foldl (fun (acc : St × List (Nat × Impl)) ts =>
      if acc.1.formed.contains (ix.1, ts) then acc
      else
        let (new, st') := instantiate acc.1 s ts
        ({ st' with insts := st'.insts ++ new, formed := st'.formed ++ [(ix.1, ts)] },
          acc.2 ++ new.map (fun i => (ix.1, i))))
      acc) (st, [])

/-- The rest of the path of a read at or below the place `side`, a version
and a path, each step up to there written identically. -/
def restBelow (side : Nat × List Step) (r : Read) : Option (List Step) :=
  if r.ver == side.1 && r.path.take side.2.length == side.2 then some (r.path.drop side.2.length)
  else none

-- spec DER-1 4dc7d437503cfa63
/-- What `f`, a fact or an instance of one, with its fact's index, gives
below an unchanged atom it asserts: at each path below the atom's place that
one of the reads `reads` takes in either version, the equality of the two
versions' reads along that path, under `f`'s own premises, both reads
registered. At the empty path they are the whole reads, which the atom
itself equates. -/
def belowStep (reads : List Read) (acc : St × List (Nat × Impl)) (f : Nat × Impl) :
    St × List (Nat × Impl) :=
  match f.2.concl with
  | .same v p v' p' true =>
    (dedup (reads.filterMap (restBelow (v, p)) ++ reads.filterMap (restBelow (v', p')))).foldl
      (fun (acc : St × List (Nat × Impl)) q =>
        if acc.1.below.contains (f.1, f.2, q) then acc
        else
          let (a, st1) := acc.1.register v (p ++ q)
          let (b, st2) := st1.register v' (p' ++ q)
          let i : Impl := ⟨f.2.prem, .eq (Affine.var a - Affine.var b)⟩
          ({ st2 with insts := st2.insts ++ [i], below := st2.below ++ [(f.1, f.2, q)] },
            acc.2 ++ [(f.1, i)])) acc
  | _ => acc

/-- One round of the instances below the unchanged atoms that the facts and
instances `froms` assert, at the paths the reads `reads` take. -/
def belowRound (froms : List (Nat × Impl)) (st : St) (reads : List Read) : St × List (Nat × Impl) :=
  froms.foldl (belowStep reads) (st, [])

/-- The facts of the problem with no bound variable, each under its
condition, numbered from `n` on. -/
def statedImpls (p : Problem) (n : Nat) : List (Nat × Impl) :=
  ((List.range p.facts.length).zip p.facts).map (fun f => (n + f.1, ⟨f.2.1, f.2.2⟩))

/-- The obligation's use in a problem: negated for the outcome proved,
asserted for refuted, absent for a state's contradiction. -/
inductive Use where
  | negated
  | asserted
  | absent

-- spec DER-1 e3fdffabe5db6fec
/-- The literals the obligation adds, and the range facts: a relation's
negation; a range clause's negation by reading (c); the obligation itself,
a clause as a range fact. -/
def goalLits (st : St) (g : Goal) (u : Use) : List Lit × List Schema × St :=
  match u, g with
  | .absent, _ => ([], [], st)
  | .negated, .rel l => ([l.neg], [], st)
  | .asserted, .rel l => ([l], [], st)
  | .asserted, .clause s => ([], [s], st)
  | .negated, .clause s =>
    let fresh := (List.range s.vars.length).map (fun i => Affine.var (st.next + i))
    let st := { st with next := st.next + s.vars.length }
    let (σ, st) := bindSchema st s fresh
    let rng := rangeLits s σ fresh
    let disj := borAll (s.concls.map (fun c => bandAll (c.2.map (Lit.subst σ) ++ [(Lit.subst σ c.1).neg])))
    (rng ++ s.guards.map (Lit.subst σ) ++ [disj], [], st)

/-- What the obligation's use asks of a valuation: its goal false where the
problem holds its negation, true where it holds the goal, and nothing where
it holds neither. -/
def Use.Holds : Use → Goal → Interp → Prop
  | .negated, g, I => ¬ g.holds I
  | .asserted, g, I => g.holds I
  | .absent, _, _ => True

/-- `I` makes the problem that steps 1 and 2 completed true: its reads are
the contents of their versions, its literals, join bounds and type ranges
hold, each fact with a condition and each instance holds where its premises
do, and each definition and join choice has a case all of whose literals
hold. -/
def St.Holds (st : St) (I : Interp) : Prop :=
  ReadsCoherent I st.reads ∧
  (∀ l ∈ st.lits ++ st.bounds, l.holds I) ∧
  (∀ i ∈ st.facts ++ st.insts, (∀ q ∈ i.prem, q.holds I) → i.concl.holds I) ∧
  (∀ d ∈ st.defs, ∃ cs ∈ d.cases, ∀ l ∈ cs, l.holds I) ∧
  (∀ c ∈ st.choices, ∃ cs ∈ c.cases, ∀ l ∈ cs, l.holds I)

/-- The type ranges as literals. -/
def rangeBounds (rs : List (Atom × Int × Int)) : List Lit :=
  rs.foldl (fun acc r =>
    acc ++ [Lit.le (Affine.ofConst r.2.1 - Affine.var r.1), Lit.le (Affine.var r.1 - Affine.ofConst r.2.2)]) []

-- spec DER-1 e3fdffabe5db6fec
/-- The problem before steps 1 and 2: the facts with no condition, the
facts with one, the join bounds and type ranges, and the obligation as `u`
uses it. -/
def St.init (p : Problem) (u : Use) : St × List Schema :=
  let st : St := {
    reads := p.reads, next := p.next,
    lits := p.facts.filterMap (fun f => if f.1.isEmpty then some f.2 else none),
    bounds := p.bounds ++ rangeBounds p.ranges,
    facts := p.facts.filterMap (fun f => if f.1.isEmpty then none else some ⟨f.1, f.2⟩),
    insts := [], defs := [], choices := [], seen := [], formed := [] }
  let (gl, gs, st) := goalLits st p.goal u
  ({ st with lits := st.lits ++ gl }, p.schemas ++ gs)

/-- The problem completed, and the ceiling it exceeds, if any. -/
structure Elab where
  st : St
  atomCount : Nat
  mostInstances : Nat

-- spec DER-2 1764f4b4b716f848
-- spec DER-2 2fbcece2b9dd10c5
/-- The ceiling a problem of this size exceeds: the atoms' where both are. -/
def ceilingOf (atoms mostInstances : Nat) : Option Ceiling :=
  if atoms > 4096 then some .atoms
  else if mostInstances > 256 then some .instances
  else none

def Elab.ceiling (e : Elab) : Option Ceiling := ceilingOf e.atomCount e.mostInstances

/-- Every literal of facts and instances, each with every literal its ways
can add. -/
def implLits (ims : List Impl) : List Lit :=
  (ims.flatMap (fun i => i.prem ++ [i.concl])).flatMap Lit.clos

/-- Every literal of the problem as steps 1 and 2 have completed it so far:
the facts with no condition and the obligation's, the join bounds and type
ranges, the facts with a condition (their conditions and conclusions), the
instances, and the cases of the definitions and join choices opened, each
with every literal its ways can add. -/
def St.allLits (st : St) : List Lit :=
  (st.lits ++ st.bounds ++ st.defs.flatMap (fun d => d.cases.flatMap id) ++
    st.choices.flatMap (fun c => c.cases.flatMap id)).flatMap Lit.clos ++
    implLits st.facts ++ implLits st.insts

-- spec DER-1 4dc7d437503cfa63
-- spec DER-1 2930eb7459e76546
/-- Steps 1 and 2 by reading (a): definitions, the first round of instances,
definitions, the second round at the reads of the first round's instances,
and definitions. The second round forms the tuples every bound variable of
which a read of the first round's instances selects, not tuples that mix
those values with the first round's. A family is instantiated in the first
round at the values every literal of the problem compares its value with,
and in the second at those the first round's instances' literals compare it
with. Each round also forms the instances below the unchanged atoms that the
facts and the instances formed so far assert, at the paths its reads take,
and those of the first round are among the first round's instances. -/
def elaborate (p : Problem) (u : Use) : Elab :=
  let (st0, schemas) := St.init p u
  let st1 := openAll p st0
  let stated := statedImpls p schemas.length
  let (st2, inst1) := instRound schemas st1 st1.reads st1.allLits
  let (st2b, below1) := belowRound (stated ++ inst1) st2 st1.reads
  let first := (inst1 ++ below1).map (·.2)
  let st3 := openAll p st2b
  let named1 := implAtoms first
  let reads1 := st3.reads.filter (fun r => named1.contains r.atom)
  let lits2 := implLits first
  let (st4, inst2) := instRound schemas st3 reads1 lits2
  let (st4b, _) := belowRound (stated ++ inst1 ++ inst2) st4 reads1
  let st5 := openAll p st4b
  let most := (List.range (schemas.length + p.facts.length)).foldl (fun m i =>
    Nat.max m ((st5.formed.filter (fun f => f.1 == i)).length +
      (st5.below.filter (fun f => f.1 == i && !f.2.2.isEmpty)).length)) 0
  ⟨st5, st5.atomCount, most⟩

/-! ## Step 4: the decision -/

/-- An open item [DER-1 step 4]. -/
inductive Item where
  | comb (l : Lit)
  | excl (e : Affine) (s : List Int)
  | ne (e : Affine)
  | defn (a : Atom)
  | pair (r r' : Read)
  deriving DecidableEq

/-- The orders the derivation may take: the theory step's, which open item a
branch is split on (an index into the open items, modulo their number), and
which join choice a round of probing tries next (an index into the choices
it has not tried yet in that round). -/
structure Strategy where
  theory : TheoryChoice
  split : List Item → Nat
  probe : List Choice → Nat

/-- What a decision reads of the completed problem. -/
structure Ctx where
  strat : Strategy
  reads : List Read
  bounds : List Lit
  insts : List Impl
  defs : List Def
  /-- the reads and subscripts of the pairs of reads open at the problem's
  root (`Ctx.openPairAtoms`) -/
  rootPairs : List Atom

/-- A branch: its literals, the join choices not yet down to one case, and
the facts and instances whose premises are not yet entailed. -/
structure Branch where
  lits : List Lit
  choices : List Choice
  pending : List Impl

def Ctx.contra (c : Ctx) (ls : List Lit) : Bool := theory c.strat.theory c.reads (c.bounds ++ ls)

/-- A branch is contradictory when the theory step finds its literals so, or
a join choice has no case left. -/
def Ctx.closed (c : Ctx) (b : Branch) : Bool :=
  c.contra b.lits || b.choices.any (fun ch => ch.cases.isEmpty)

-- spec DER-1 a128a940e814d4b5
/-- A premise is entailed when the literals with each of its negations, each
way its negation holds, are contradictory. -/
def Ctx.entails (c : Ctx) (ls : List Lit) (l : Lit) : Bool :=
  (Lit.ways l.neg).all (fun w => c.contra (ls ++ w))

-- spec DER-1 a128a940e814d4b5
/-- Asserts the conclusion of each fact and instance whose premises the
literals entail. -/
def Ctx.assertPass (c : Ctx) (b : Branch) : Branch :=
  b.pending.foldl (fun b i =>
    if i.prem.all (c.entails b.lits) then { b with lits := b.lits ++ [i.concl] }
    else { b with pending := b.pending ++ [i] }) { b with pending := [] }

/-- Whether two expressions agree at every solution up to sign. -/
def sameUpToSign (sol : Sol) (e d : Affine) : Bool :=
  sol.apply e == sol.apply d || sol.apply e == sol.apply (0 - d)

/-- A position's subscripts, differing by `d`, are held apart when `d` is
constant over the solutions, or agrees up to sign with the difference of the
two sides of a disequality or of a strict comparison among the literals,
`e - 1` for a bound `e <= 0`. -/
def heldApart (sol : Sol) (ls : List Lit) (d : Affine) : Bool :=
  (sol.apply d).isConst || ls.any (fun l => match l with
    | .ne e => sameUpToSign sol e d
    | .le e => sameUpToSign sol (e - 1) d
    | _ => false)

/-- The subscript differences of a pair of reads that do not agree at every
solution. -/
def pairDiffs (sol : Sol) (r r' : Read) : List Affine :=
  (subDiffs r r').filter (fun d => !(sol.apply d == 0))

-- spec DER-1 a128a940e814d4b5
/-- Whether an item of the universe is open in a branch. -/
def Ctx.isOpen (c : Ctx) (b : Branch) (sol : Sol) : Item → Bool
  | .comb l => b.lits.contains l
  | .excl e s => b.lits.contains (.excl e s) && !(sol.apply e).isConst
  | .ne e => b.lits.contains (.ne e) && !(sol.apply e).isConst
  | .defn a => (match c.defs.find? (fun d => d.atom == a) with
    | some d => !(d.cases.any (fun cs => cs.all (fun l => b.lits.contains l)))
    | none => false)
  | .pair r r' =>
    let ds := pairDiffs sol r r'
    !ds.isEmpty && !(ds.any (heldApart sol b.lits))

-- spec DER-1 a128a940e814d4b5
/-- The reads, and the atoms of their subscripts, of each pair of reads open
in the branch `b`; none where the branch's equalities have no solution. -/
def Ctx.openPairAtoms (c : Ctx) (b : Branch) : List Atom :=
  match solve c.strat.theory c.reads (c.bounds ++ b.lits) with
  | none => []
  | some sol =>
    ((readPairs c.reads).filter (fun pr => c.isOpen b sol (.pair pr.1 pr.2))).flatMap
      (fun pr => pr.1.atom :: pr.2.atom :: (pathAtoms pr.1.path ++ pathAtoms pr.2.path))

-- spec DER-1 a128a940e814d4b5
/-- The atoms that make a join choice near: those named by a literal of the
branch, which is no join bound and no type range, a case probing added being
among them; by an instance; by a definition, open or not, its value and the
values its cases name; and the reads and subscripts of the pairs of reads
open at the problem's root. The branch's literals only grow and the rest is
the problem's, so the near atoms only grow along a branch. An atom is near
only as itself: one the solutions make one value with a near atom is not
near through it. -/
def Ctx.nearAtoms (c : Ctx) (b : Branch) : List Atom :=
  litAtoms b.lits ++ implAtoms c.insts ++ c.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++
    c.rootPairs

-- spec DER-1 a128a940e814d4b5
/-- Probes one join choice: when it is near, every case the theory step
finds contradictory with the literals is dropped, and a choice left with one
case adds it. A choice is near when the value it defines, or a value its
inputs' facts or conditions name, is a near atom; those are its `atom` and
its `names`, fixed when it was opened, so a choice that loses a case stays
near through what that case named. Its selector makes it near only through
those. -/
def Ctx.probeOne (c : Ctx) (near : Atom → Bool) (b : Branch) (ch : Choice) : Branch :=
  if (ch.atom :: ch.names).any near then
    let left := ch.cases.filter (fun cs => !c.contra (b.lits ++ cs))
    (match left with
    | [cs] => { b with lits := b.lits ++ cs }
    | _ => { b with choices := b.choices ++ [{ ch with cases := left }] })
  else { b with choices := b.choices ++ [ch] }

/-- Probes the choices not tried yet in this round, the next one each time
the one the strategy picks. -/
def Ctx.probeEach (c : Ctx) (near : Atom → Bool) (b : Branch) (todo : List Choice) : Branch :=
  match takeAt todo (c.strat.probe todo % todo.length) with
  | none => b
  | some (ch, ⟨rest, _h⟩) => c.probeEach near (c.probeOne near b ch) rest
termination_by todo.length

-- spec DER-1 a128a940e814d4b5
/-- One round of probing: every join choice of the branch, in the order the
strategy picks, against the atoms near at the round's start. -/
def Ctx.probePass (c : Ctx) (b : Branch) : Branch :=
  c.probeEach (fun a => (c.nearAtoms b).contains a) { b with choices := [] } b.choices

/-- What is left to settle: facts and instances not asserted, and the cases
and choices of the joins not decided. -/
def Branch.measure (b : Branch) : Nat :=
  b.pending.length + b.choices.length + b.choices.foldl (fun n ch => n + ch.cases.length) 0

/-- Probes and asserts until nothing changes. Neither adds to the measure,
and each change takes from it. -/
def Ctx.settle (c : Ctx) (b : Branch) : Branch :=
  let b' := c.assertPass (c.probePass b)
  match below Branch.measure b' b with
  | some ⟨b'', _⟩ => c.settle b''
  | none => b'
termination_by b.measure

-- spec DER-1 249899f757f52b98
/-- The nonempty integer gaps of an exclusion of the sorted set `s`: below
its least member, between two adjacent members that are not consecutive,
and above its greatest; the one unrestricted gap of an empty set. -/
def gaps (e : Affine) (s : List Int) : List (List Lit) :=
  match s with
  | [] => [[]]
  | s0 :: _ =>
    let sn := s.getLast?.getD s0
    [[Lit.le (e - Affine.ofConst s0 + 1)]] ++
      (s.zip (s.drop 1)).filterMap (fun ab =>
        if ab.2 - ab.1 ≥ 2 then
          some [Lit.le (Affine.ofConst ab.1 - e + 1), Lit.le (e - Affine.ofConst ab.2 + 1)]
        else none) ++
      [[Lit.le (Affine.ofConst sn - e + 1)]]

-- spec DER-1 a128a940e814d4b5
/-- The cases an open item is split into: a combination's ways to hold, an
exclusion's nonempty gaps, a disequality as `<` and as `>`, a definition's
cases, and two reads at equal subscripts or apart at one position where they
differ. -/
def Ctx.itemCases (c : Ctx) (sol : Sol) : Item → List (List Lit)
  | .comb l => Lit.ways l
  | .excl e s => gaps e s
  | .ne e => [[Lit.le (e + 1)], [Lit.le (1 - e)]]
  | .defn a => (match c.defs.find? (fun d => d.atom == a) with
    | some d => d.cases
    | none => [])
  | .pair r r' =>
    let ds := pairDiffs sol r r'
    ds.map Lit.eq :: ds.map (fun d => [Lit.ne d])

/-- The items of a literal: a combination, an exclusion or a disequality. -/
def itemOf (l : Lit) : Option Item :=
  if l.isComb then some (.comb l)
  else match l with
    | .excl e s => some (.excl e s)
    | .ne e => some (.ne e)
    | _ => none

/-- Every item a branch of the problem can hold, fixed before the decision:
the combinations, exclusions and disequalities among every literal a branch
can gain (the root literals, the facts' and instances' conclusions, the
cases of definitions and join choices, each with every literal its ways can
add), every definition, every pair of reads of one version and shape, and
the disequality of each position where such a pair's subscripts differ. A
branch gains literals only from this list, and a split takes its item out,
so the decision ends. -/
def itemUniverse (st : St) : List Item :=
  let src := st.lits ++ st.facts.map (·.concl) ++ st.insts.map (·.concl) ++
    st.defs.flatMap (fun d => d.cases.flatMap id) ++
    st.choices.flatMap (fun ch => ch.cases.flatMap id)
  let lits := dedup (src.flatMap Lit.clos)
  let pairs := readPairs st.reads
  dedup (lits.filterMap itemOf ++
    pairs.flatMap (fun pr => (subDiffs pr.1 pr.2).map Item.ne) ++
    st.defs.map (fun d => Item.defn d.atom) ++
    pairs.map (fun pr => Item.pair pr.1 pr.2))

-- spec DER-1 a128a940e814d4b5
/-- Decides a branch: settled, it is closed when contradictory, open when it
has no open item, and otherwise split on the open item the strategy picks,
each case a branch decided in turn; an item once split is not split again
in that branch, where its case is already a literal. True when every branch
is contradictory. -/
def Ctx.decideBranch (c : Ctx) (items : List Item) (b0 : Branch) : Bool :=
  let b := c.settle b0
  if c.closed b then true
  else
    match solve c.strat.theory c.reads (c.bounds ++ b.lits) with
    | none => true
    | some sol =>
      let opens := items.filter (c.isOpen b sol)
      if opens.isEmpty then false
      else
        match takeNthWhere (c.isOpen b sol) (c.strat.split opens % opens.length) items with
        | none => false
        | some (it, ⟨rest, _h⟩) =>
          (c.itemCases sol it).all (fun cs => c.decideBranch rest { b with lits := b.lits ++ cs })
termination_by items.length

def Elab.root (e : Elab) : Branch := ⟨e.st.lits, e.st.choices, e.st.facts ++ e.st.insts⟩

/-- What the decision reads of the completed problem under a strategy, with
the pairs of reads open at its root. Whether a pair is open does not read
`rootPairs`, so the pairs are found in the context with none. -/
def Elab.ctx (e : Elab) (s : Strategy) : Ctx :=
  ⟨s, e.st.reads, e.st.bounds, e.st.insts, e.st.defs,
    Ctx.openPairAtoms ⟨s, e.st.reads, e.st.bounds, e.st.insts, e.st.defs, []⟩ e.root⟩

/-- Whether every branch of the completed problem is contradictory. -/
def Elab.allClosed (e : Elab) (s : Strategy) : Bool := (e.ctx s).decideBranch (itemUniverse e.st) e.root

/-- Insertion of a number into a sorted list without repeats. -/
def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: rest => if n < m then n :: m :: rest else if n == m then m :: rest else m :: insertSorted n rest

/-- The joins whose choice is undecided once the root is probed, in
increasing order. -/
def Elab.undecided (e : Elab) (s : Strategy) : List Nat :=
  ((e.ctx s).settle e.root).choices.foldl (fun acc ch =>
    if ch.cases.length ≥ 2 then insertSorted ch.join acc else acc) []

-- spec DER-2 9c6eeaabad4794fd
/-- The outcome of a derivation. `over` is not proved: a required obligation
over a ceiling rejects under its own rule [DIAG-1], a separation certificate
over one fails [PAR-3], and a permission over one is not granted [PAR-1];
those rules are theirs. `undecided` is the outcome open, naming each join
whose choice is undecided once the problem's root is probed. -/
inductive Outcome where
  | proved
  | refuted
  | undecided (joins : List Nat)
  | over (c : Ceiling)
  deriving DecidableEq

-- spec DER-1 cc4d8a9848e0e6a5
-- spec DER-1 07a21ed249a71238
-- spec DER-2 2fbcece2b9dd10c5
/-- The one derivation of an obligation: over a ceiling when its problem,
the one with its negation, exceeds one; proved when every branch of the
problem is contradictory; refuted when every branch of the problem with the
obligation in place of its negation is, that problem exceeding no ceiling;
and otherwise open. A certificate's steps are derived by this
same function [PRF-1, part L10]. -/
def derive (s : Strategy) (p : Problem) : Outcome :=
  let e := elaborate p .negated
  match e.ceiling with
  | some w => .over w
  | none =>
    if e.allClosed s then .proved
    else
      let e' := elaborate p .asserted
      if e'.ceiling.isNone && e'.allClosed s then .refuted
      else .undecided (e.undecided s)

-- spec DER-1 07a21ed249a71238
/-- A state is contradictory to the derivation when its problem with no
obligation is contradictory in every branch. -/
def contradictoryState (s : Strategy) (p : Problem) : Bool :=
  let e := elaborate p .absent
  e.ceiling.isNone && e.allClosed s

/-- The first of each order. -/
def Strategy.canon : Strategy := ⟨TheoryChoice.first, fun _ => 0, fun _ => 0⟩

def deriveCanon (p : Problem) : Outcome := derive Strategy.canon p

/-! ## DER-3: the basis -/

/-- Whether one question of the basis finds `m` contradictory with the state:
`m` is the negation of a fact that holds with no condition, so that fact
states what is asked, or the theory step finds `m` contradictory with those
facts, the join bounds and the type ranges. -/
def refutes (ch : TheoryChoice) (reads : List Read) (bounds facts : List Lit) (m : Lit) : Bool :=
  facts.any (fun k => k.neg == m) || theory ch reads (bounds ++ facts ++ [m])

/-- Whether `m`, a relation's negation, is contradictory by `ask` or by its
members: a conjunction where one member is, the negation of a disjunction one
of whose members is decided; and a disjunction where each member is, the
negation of a conjunction each of whose members is decided. A membership is
the disjunction of its equalities, and an exclusive disjunction, which is
neither, is asked whole. No case is split: each member is asked on its own. -/
def refutesParts (ask : Lit → Bool) : Lit → Bool
  | .band a b => ask (.band a b) || (refutesParts ask a || refutesParts ask b)
  | .bor a b => ask (.bor a b) || (refutesParts ask a && refutesParts ask b)
  | .bnot a => ask (.bnot a) || refutesParts ask a.neg
  | .inSet e s => ask (.inSet e s) || s.all (fun c => ask (.eq (e - Affine.ofConst c)))
  | .bxor a b => ask (.bxor a b)
  | .excl e s => ask (.excl e s)
  | .le e => ask (.le e)
  | .eq e => ask (.eq e)
  | .ne e => ask (.ne e)
  | .dom p c b => ask (.dom p c b)
  | .same v p v' p' b => ask (.same v p v' p' b)
termination_by l => l.size
decreasing_by
  all_goals simp only [Lit.size]
  all_goals first
    | omega
    | (have := Lit.size_neg a; omega)

-- spec DER-3 b67f2bc7bf4337c4
-- spec DER-3 0021ce12063df7de
/-- The basis decides an obligation when the theory step finds its negation
contradictory with the facts of the state that hold with no condition, the
join bounds and the type ranges, when one of those facts states it, or when
its members decide it: no instance formed, no definition opened, no join
probed and no case split. -/
def basis (ch : TheoryChoice) (p : Problem) : Bool :=
  match p.goal with
  | .rel l =>
    refutesParts (refutes ch (St.init p .absent).1.reads (St.init p .absent).1.bounds
      (St.init p .absent).1.lits) l.neg
  | .clause _ =>
    theory ch (St.init p .negated).1.reads
      ((St.init p .negated).1.bounds ++ (St.init p .negated).1.lits)

-- spec DER-3 d9b4280d707d87fd
/-- A branch condition is decided [OP-5] and a certificate is redundant
[PRF-1] when the basis decides the relation they are asked for; a stronger
derivation decides no further condition and makes no further certificate
redundant. -/
def redundant (ch : TheoryChoice) (p : Problem) : Bool := basis ch p

/-- A shortcut of an implementation proves only what the derivation proves:
where it gives an outcome, the derivation gives the same one under every
strategy, a problem over a ceiling included. -/
def ShortcutSound (shortcut : Problem → Option Outcome) : Prop :=
  ∀ (s : Strategy) (p : Problem) (o : Outcome), shortcut p = some o → derive s p = o

end Kernel.Der
