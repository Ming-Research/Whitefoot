module

public import Whitefoot.Theory

/-!
# Steps 1 and 2 of the one derivation (DER-1, DER-2)

The problem of an obligation completed by its instances (step 1) and its
definitions (step 2), with the count DER-2's atoms' ceiling is on.
`Derivation.lean` names the combinations its relations nest and decides it.

What the model makes of three of DER-1's sentences (recorded in
`research/investigations/spec-redesign/LEAN-L9.md`):

- (a) Definitions are opened before the first round of instances and again
  after each round. The model opens definitions,
  forms the first round of instances, opens again, forms the second round,
  and opens again; DER-2's atoms are counted after the last opening.
- (b) A fact's condition is a list of selector
  equalities, one for each join it depends on and the case it took
  (`Join`). A fact with a condition is a literal, and an instance of a range
  fact with one takes part, once the literals entail that condition, as an
  instance's premises are entailed: the condition is neither added nor
  assumed, and no join's choice is tried for it. A selector is no value, and a well-formed problem names it
  only in conditions (`Problem.WellFormed`).
- (c) The negation of an owed range clause: fresh values for its bound
  variables, each within its range, the guards holding, and the disjunction,
  over the conclusions, of that conclusion's own reads defined and the
  conclusion false. Refuting it adds the clause as a range fact.
-/

@[expose] public section


namespace Kernel.Der

/-! ## Steps 1 and 2: the problem completed -/

/-- A literal that holds where its condition and its premises do. An
instance's conclusion has its ranges, its guards and the definedness of the
reads it depends on as premises, which are tried; its condition is what the
joins its range fact is under must have taken, which is only asked, as a
fact's is. A fact under a condition has no premise. -/
structure Impl where
  prem : List Lit
  concl : Lit
  cond : List Lit
  deriving DecidableEq

/-- The read of a written version, opened by its cases [STATE-3], or a
computed truth value, opened by its two: each case is the literals that
select it and give the value there. -/
structure Def where
  atom : Atom
  cases : List (List Lit)

/-- A join's choice as steps 1 and 2 open it, for one value it defines: one
case for each case of the join, its selector equality, conditions and value.
The decision reads those of one join as its one choice (`byJoin`). -/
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
  ims.flatMap (fun i => litAtoms (i.cond ++ i.prem) ++ i.concl.atoms)

def casesAtoms (cs : List (List Lit)) : List Atom := cs.flatMap litAtoms

/-- The atoms reached from `from_`, each edge leading from an atom to those it
names; each pass but the last adds one, so as many passes as edges are
enough. -/
def reachedBy (edges : List (Atom × List Atom)) : Nat → List Atom → List Atom
  | 0, from_ => from_
  | n + 1, from_ =>
    let more := (edges.filter (fun e => from_.contains e.1)).flatMap (·.2)
    let fresh := (dedup more).filter (fun a => !from_.contains a)
    if fresh.isEmpty then from_ else reachedBy edges n (from_ ++ fresh)

/-- What each read names: its subscripts, a row's result its operands. -/
def St.pathEdges (st : St) : List (Atom × List Atom) :=
  st.reads.map (fun r => (r.atom, pathAtoms r.path))

/-- What each opened definition or join choice names, by the value it is of. -/
def St.caseEdges (st : St) : List (Atom × List Atom) :=
  st.defs.map (fun d => (d.atom, casesAtoms d.cases)) ++
    st.choices.map (fun c => (c.atom, casesAtoms c.cases))

-- spec DER-1 2173bf3b155b8056
/-- The operands of the results of the rows `rows` among the atoms `as`. -/
def St.operandsOf (st : St) (rows : List Nat) (as : List Atom) : List Atom :=
  (st.reads.filter (fun r => rows.contains r.ver && as.contains r.atom)).flatMap (fun r => pathAtoms r.path)

/-- The atoms a value of the problem is reached through: named by its
literals, its facts and instances, or a definition or join choice already
opened, and the subscripts of the reads among them; and behind a row's result
its operands, as if each were named, with the operands and the subscripts of
those in turn. -/
def St.named (st : St) (rows : List Nat := []) : List Atom :=
  let direct := litAtoms st.lits ++ implAtoms st.facts ++ implAtoms st.insts ++
    st.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++
    st.choices.flatMap (fun c => c.atom :: casesAtoms c.cases)
  let all := direct ++ (st.reads.filter (fun r => direct.contains r.atom)).flatMap (fun r => pathAtoms r.path)
  if rows.isEmpty then all
  else all ++ reachedBy st.pathEdges (st.reads.length + 1) (st.operandsOf rows all)

-- spec DER-2 0064a22f8fb4f7f0
-- spec DER-2 4f141ed97f649734
/-- DER-2's count of a problem's atoms: its distinct atoms, and for each
exclusion its expression atom and one atom for each distinct member of its
set. -/
def St.atomCount (st : St) : Nat :=
  let all := litAtoms st.lits ++ litAtoms st.bounds ++ implAtoms st.facts ++ implAtoms st.insts ++
    st.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++
    st.choices.flatMap (fun c => c.sel :: c.atom :: c.names ++ casesAtoms c.cases) ++
    readAtoms st.reads
  let lits := st.lits ++ st.bounds ++ st.facts.flatMap (fun i => i.cond ++ i.prem ++ [i.concl]) ++
    st.insts.flatMap (fun i => i.cond ++ i.prem ++ [i.concl]) ++
    st.defs.flatMap (fun d => d.cases.flatMap id) ++
    st.choices.flatMap (fun c => c.cases.flatMap id)
  let excls := dedup ((lits.flatMap (Lit.clos true)).filterMap (fun l => match l with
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

-- spec DER-1 02fce0e6073e1eed
/-- What the value or read `a` adds to the choice of the join `jn`, by cases.
It names the values the join's inputs' facts name and the values all of its
cases name, the selector and `a` apart, a condition being a fact of its
input: a case probing later drops still counts toward its nearness. -/
def openChoice (jn : Join) (a : Atom) (cases : List (List Lit)) : Choice :=
  ⟨jn.id, jn.sel, a, jn.names ++ (casesAtoms cases).filter (fun x => x != jn.sel && x != a), cases⟩

/-- What the reads `ms`, along paths into one place of a version kept from
`old` with the value `w` put there, equal where the place holds what it held,
and where it holds the value. -/
def openMates (old : Nat) (w : PutValue) : List Read → St → (List Lit × List Lit) × St
  | [], st => (([], []), st)
  | m :: ms, st =>
    let o := st.register old m.path
    let b := o.2.register w.ver (w.path ++ m.path.drop w.depth)
    let rest := openMates old w ms b.2
    ((.eq (Affine.var m.atom - Affine.var o.1) :: rest.1.1,
      .eq (Affine.var m.atom - Affine.var b.1) :: rest.1.2), rest.2)

/-- The reads beside `r`, itself first, of the same version along paths that
share its first `depth` steps. -/
def St.mates (st : St) (r : Read) (depth : Nat) : List Read :=
  r :: st.reads.filter fun s => s.ver == r.ver && s.path.take depth == r.path.take depth && s.atom != r.atom

-- spec DER-1 83e95701dff776aa
/-- Opens one read the problem reaches by its version's definition: a
written version by STATE-3's cases over where the read's path meets the
written place, a joined version as a choice among the version each case of its
join passes, and a kept version, along a path no changed place covers, as the
version it is kept from. Where the places that cover the path bound its
subscripts, either the read is the kept version's or its subscripts lie in the
ranges of one of them; and where one value is put at each, the read and the
others into its place are all the kept version's or all that value's. -/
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
  | some (_, .kept old changed put) =>
    let reached := (changed.filter (·.covers (r.path.map Step.shape))).map (·.reach r.path)
    if put.isNone && reached.any (·.isEmpty) then st
    else
      match put with
      | none =>
        let (o, st) := st.register old r.path
        { st with defs := st.defs ++ [⟨r.atom, [Lit.eq (Affine.var r.atom - Affine.var o)] :: reached⟩] }
      | some w =>
        let m := openMates old w (st.mates r w.depth) st
        { m.2 with defs := m.2.defs ++ [⟨r.atom, m.1.1 :: reached.map (· ++ m.1.2)⟩] }

-- spec DER-1 83e95701dff776aa
/-- The choice a joined value opens: one case for each case of its join,
its selector equality, conditions and the value it passes. -/
def openValue (jn : Join) (a : Atom) (vs : List (Option Affine)) : Choice :=
  openChoice jn a ((List.range jn.cases.length).map (fun (i : Nat) =>
    (Lit.eq (Affine.var jn.sel - Affine.ofConst (i : Int)) :: jn.cases.getD i []) ++
      (match vs.getD i none with
      | some x => [.eq (Affine.var a - x)]
      | none => [])))

-- spec DER-1 83e95701dff776aa
/-- The definition a computed truth value opens: it holds `True` and the
relation it states holds, or it holds `False` and that relation's negation
does. Where the relation is about a truth value, naming makes the two cases
one equality (`Names.link`). -/
def TruthDef.opened (t : TruthDef) : Def :=
  ⟨t.tag, [[truthLit t.tag true, t.stated], [truthLit t.tag false, t.stated.neg]]⟩

/-- One pass of step 2: every read, computed truth value and joined value
reached and not yet opened is opened. -/
def openPass (p : Problem) (st : St) : St :=
  let named := st.named p.rows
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

-- spec DER-1 83e95701dff776aa
-- spec DER-2 0064a22f8fb4f7f0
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

-- spec DER-1 1ac792e7dda657f9
/-- An instance of a range fact at a tuple: each conclusion, with the
definedness of the reads it depends on, asserted where its ranges, its
guards and that definedness hold [REL-4], under the range fact's condition. -/
def instantiate (st : St) (s : Schema) (ts : List Affine) : List Impl × St :=
  let (σ, st) := bindSchema st s ts
  let pre := rangeLits s σ ts ++ s.guards.map (Lit.subst σ)
  (s.concls.map (fun c => ⟨pre ++ c.2.map (Lit.subst σ), Lit.subst σ c.1, s.cond⟩), st)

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

-- spec DER-1 2173bf3b155b8056
/-- The values the reads `reads` select for the bound variable `x` through
the fact's own reads whose subscript is `x` bare. A row's result is none of
`reads` (`Problem.storage`), so none of the fact's rows selects through an
operand that is `x`. -/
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

-- spec DER-1 1ac792e7dda657f9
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

-- spec DER-1 1ac792e7dda657f9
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

-- spec DER-1 1ac792e7dda657f9
/-- What `f`, a fact or an instance of one, with its fact's index, gives
below an unchanged atom it asserts: at each path below the atom's place that
one of the reads `reads` takes in either version, the equality of the two
versions' reads along that path, under `f`'s own condition and premises, both
reads registered. At the empty path they are the whole reads, which the atom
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
          let i : Impl := ⟨f.2.prem, .eq (Affine.var a - Affine.var b), f.2.cond⟩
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
  ((List.range p.facts.length).zip p.facts).map (fun f => (n + f.1, ⟨[], f.2.2, f.2.1⟩))

/-- The obligation's use in a problem: negated for the outcome proved,
asserted for refuted, absent for a state's contradiction. -/
inductive Use where
  | negated
  | asserted
  | absent

-- spec DER-1 507ca9ce0085d0d5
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
hold, each fact with a condition and each instance holds where its condition
and premises do, and each definition and join choice has a case all of whose literals
hold. -/
def St.Holds (st : St) (I : Interp) : Prop :=
  ReadsCoherent I st.reads ∧
  (∀ l ∈ st.lits ++ st.bounds, l.holds I) ∧
  (∀ i ∈ st.facts ++ st.insts, (∀ q ∈ i.cond ++ i.prem, q.holds I) → i.concl.holds I) ∧
  (∀ d ∈ st.defs, ∃ cs ∈ d.cases, ∀ l ∈ cs, l.holds I) ∧
  (∀ c ∈ st.choices, ∃ cs ∈ c.cases, ∀ l ∈ cs, l.holds I)

/-- The type ranges as literals. -/
def rangeBounds (rs : List (Atom × Int × Int)) : List Lit :=
  rs.foldl (fun acc r =>
    acc ++ [Lit.le (Affine.ofConst r.2.1 - Affine.var r.1), Lit.le (Affine.var r.1 - Affine.ofConst r.2.2)]) []

-- spec DER-1 507ca9ce0085d0d5
/-- The problem before steps 1 and 2: the facts with no condition, the
facts with one, the join bounds and type ranges, and the obligation as `u`
uses it. -/
def St.init (p : Problem) (u : Use) : St × List Schema :=
  let st : St := {
    reads := p.reads, next := p.next,
    lits := p.facts.filterMap (fun f => if f.1.isEmpty then some f.2 else none),
    bounds := p.bounds ++ rangeBounds p.ranges,
    facts := p.facts.filterMap (fun f => if f.1.isEmpty then none else some ⟨[], f.2, f.1⟩),
    insts := [], defs := [], choices := [], seen := [], formed := [] }
  let (gl, gs, st) := goalLits st p.goal u
  ({ st with lits := st.lits ++ gl }, p.schemas ++ gs)

/-- Every literal of facts and instances, each with every literal its ways
can add. -/
def implLits (ims : List Impl) : List Lit :=
  (ims.flatMap (fun i => i.cond ++ i.prem ++ [i.concl])).flatMap (Lit.clos true)

/-- Every literal of the problem as steps 1 and 2 have completed it so far:
the facts with no condition and the obligation's, the join bounds and type
ranges, the facts with a condition (their conditions and conclusions), the
instances with theirs, and the cases of the definitions and join choices opened, each
with every literal its ways can add. -/
def St.allLits (st : St) : List Lit :=
  (st.lits ++ st.bounds ++ st.defs.flatMap (fun d => d.cases.flatMap id) ++
    st.choices.flatMap (fun c => c.cases.flatMap id)).flatMap (Lit.clos true) ++
    implLits st.facts ++ implLits st.insts

-- spec DER-1 2173bf3b155b8056
/-- The reads of the second round: those the first round's instances name by
the atoms `named`, and those named if each operand of a row's result were a
value the problem reaches, where the row's result is one the instances name or
one that a definition opened from them does. What such an operand's own
definition names, and the subscripts of the reads so named, are reached too;
what any other definition names is not read by an instance. -/
def secondReads (p : Problem) (st : St) (named : List Atom) : List Read :=
  let behind := if p.rows.isEmpty then []
    else reachedBy (st.caseEdges ++ st.pathEdges) (st.defs.length + st.choices.length + st.reads.length + 1)
      (st.operandsOf p.rows (reachedBy st.caseEdges (st.defs.length + st.choices.length + 1) named))
  (p.storage st.reads).filter (fun r => named.contains r.atom || behind.contains r.atom)

-- spec DER-1 1ac792e7dda657f9
-- spec DER-1 83e95701dff776aa
/-- Steps 1 and 2 by reading (a): definitions, the first round of instances,
definitions, the second round at the reads of the first round's instances,
and definitions. The second round forms the tuples every bound variable of
which a read of the first round's instances selects, not tuples that mix
those values with the first round's. A family is instantiated in the first
round at the values every literal of the problem compares its value with,
and in the second at additional comparisons from the first round's
instances and their opened definitions. Each round also forms the instances below the unchanged atoms that the
facts and the instances formed so far assert, at the paths its reads take,
and those of the first round are among the first round's instances. Beside
the problem, the most instances formed of one fact. -/
def complete (p : Problem) (u : Use) : St × Nat :=
  let (st0, schemas) := St.init p u
  let st1 := openAll p st0
  let stated := statedImpls p schemas.length
  let (st2, inst1) := instRound schemas st1 (p.storage st1.reads) st1.allLits
  let (st2b, below1) := belowRound (stated ++ inst1) st2 st1.reads
  let first := (inst1 ++ below1).map (·.2)
  let st3 := openAll p st2b
  let named1 := implAtoms first
  let reads1 := secondReads p st3 named1
  let lits2 := st3.allLits
  let (st4, inst2) := instRound schemas st3 reads1 lits2
  let (st4b, _) := belowRound (stated ++ inst1 ++ inst2) st4 reads1
  let st5 := openAll p st4b
  let most := (List.range (schemas.length + p.facts.length)).foldl (fun m i =>
    Nat.max m ((st5.formed.filter (fun f => f.1 == i)).length +
      (st5.below.filter (fun f => f.1 == i && !f.2.2.isEmpty)).length)) 0
  (st5, most)

end Kernel.Der

