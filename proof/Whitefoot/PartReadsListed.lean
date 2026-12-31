module

public import Whitefoot.StateJudgments
public import Whitefoot.KnownReferents

/-!
# That the row or the contract names what chooses a slot or a payload

A state's version of a parameter's referent agrees with the store at what the
function's row and contract name alone (`formalAgreement`). Which slot a
subscript selects in a ring depends on where its elements begin, and which payload
a value has on its variant. So where neither the row nor the contract names the
part, the version can lead a path to one place and the store to another.
`PartReadsListed` says that one of them names it. It speaks of the program alone:
an execution and a store are no part of it.

It asks nothing of a subscript that selects the slot of its offset, whose bound
[OP-4] is enough, nor of a payload of an enum of one variant.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-! ## What a descriptor names -/

/-- A step of a part a row's entry or a contract's read names. A position is a term over
the parameters at the function's entry, or none where the read observes every offset below
the length [EFF-5]. -/
inductive NamedStep where
  | field (f : String)
  | payload (v f : String)
  | at (t : Option Term)

/-- A part a row's entry or a contract's read names: the steps to it, and whether the
whole value there is observed. -/
structure NamedPart where
  steps : List NamedStep
  whole : Bool

/-- The steps of an entry's path. -/
def SPath.named (path : SPath) : List NamedStep :=
  path.map fun
    | .field f => .field f
    | .payload v f => .payload v f
    | .index x => .at (some (.name x))

/-- The part an entry names. One that ends in a selection of many elements or in a
measure names the way to the value it selects in. -/
def RowRegion.namedPart (r : RowRegion) : NamedPart :=
  match r.selection with
  | .whole => ⟨SPath.named (r.path ++ r.suffix), true⟩
  | _ => ⟨r.path.named, false⟩

/-- The steps of a read below a parameter's referent, `kept` saying which positions are
observed at their value at the entry. -/
def Term.namedSteps (kept : Term → Bool) : Term → Option (List NamedStep)
  | .deref (.name _) => some []
  | .field t f => (t.namedSteps kept).map (· ++ [.field f])
  | .payload t v f => (t.namedSteps kept).map (· ++ [.payload v f])
  | .index t i => (t.namedSteps kept).map (· ++ [.at (if kept i then some i else none)])
  | _ => none

/-- The part a contract's read names. -/
def Term.namedPart (kept : Term → Bool) : Term → Option NamedPart
  | .measure t _ => (t.namedSteps kept).map fun steps => ⟨steps, false⟩
  | t => (t.namedSteps kept).map fun steps => ⟨steps, true⟩

/-- The parts the row and the contract name of the current version of a parameter's
referent. A read at the entry says nothing of that version. -/
def FormalReads.namedParts (σ : StateSetting) (d : FormalReads) : List NamedPart :=
  let clauses := fun (req : Bool) (uses : List ReadUse) =>
    uses.filterMap fun u => if u.selection == some false then u.term.namedPart (u.keepPosition σ d req) else none
  d.rows.map RowRegion.namedPart ++ clauses true d.requirements ++ clauses false d.postconditions

/-! ## Which place a part is -/

/-- A state in which the position `t` of a clause is read over the by-value parameters at
the function's entry, as `frozenIndex` reads it, and the term that reads it there.
Bind the value read from the entry version, even after the parameter was rebound.
A position that reads through a reference has none. -/
def Term.atEntry (d : FormalReads) : Term → State σ → Option (State σ × Term)
  | .lit b s z, view => some (view, .lit b s z)
  | .name x, view => do
    guard (d.byValue.contains x && d.params.contains x && (σ.constant x).isNone)
    let read ← view.nodes.find? fun n => view.positionMatches n.name (.name x) && (σ.range n.ty).isSome
    return view.bindOperand "the position" "the position's version" read.name
  | .add a b, view =>
    (a.atEntry d view).bind fun (view, a) => (b.atEntry d view).map fun (view, b) => (view, .add a b)
  | .sub a b, view =>
    (a.atEntry d view).bind fun (view, a) => (b.atEntry d view).map fun (view, b) => (view, .sub a b)
  | .mul a b, view =>
    (a.atEntry d view).bind fun (view, a) => (b.atEntry d view).map fun (view, b) => (view, .mul a b)
  | _, _ => none

/-- Whether the offset `y` is the value the position `t` has at the function's entry: it is
that parameter or literal (`State.positionMatches`), or the state derives that they are
equal. -/
def State.isPosition (st : State σ) (derives : State σ → Obligation → Bool) (d : FormalReads) (y : String) (t : Term) :
    Bool :=
  st.positionMatches y t ||
    match t.atEntry d st with
    | some (view, position) =>
      let (view, offset) := view.bindOperand "the offset" "the offset's version" y
      (askRel derives view (.cmp .eq offset position)).isEmpty
    | none => false

/-- Whether a step of a place is the step a part goes by, `same` comparing positions. -/
def NamedStep.meets (same : String → Term → Bool) : NamedStep → SStep → Bool
  | .field f, .field g => f == g
  | .payload v f, .payload w g => v == w && f == g
  | .at (some t), .index y => same y t
  | .at none, .index _ => true
  | _, _ => false

/-- Whether a part names what the step `s` below `front` selects: the way to it goes
through that step, or it is the whole of a value the step is in. -/
def NamedPart.names (same : String → Term → Bool) (n : NamedPart) (front : SPath) (s : SStep) : Bool :=
  if front.length < n.steps.length then (n.steps.zip (front ++ [s])).all fun (m, s) => m.meets same s
  else n.whole && (n.steps.zip front).all fun (m, s) => m.meets same s

/-- Frozen comparisons for one candidate. A structural mismatch removes
the whole candidate. An empty list means the path needs no equalities. -/
def NamedStep.positions : NamedStep × SStep → Option (String × Term)
  | (.at (some t), .index x) => some (x, t)
  | _ => none

def NamedPart.positions (n : NamedPart) (front : SPath) (s : SStep) : Option (List (String × Term)) :=
  if n.names (fun _ _ => true) front s then
    some ((n.steps.zip (if front.length < n.steps.length then front ++ [s] else front)).filterMap NamedStep.positions)
  else none

private theorem meets_positions (same : String → Term → Bool) (ps : List (NamedStep × SStep)) :
    (ps.all fun p => p.1.meets same p.2) =
      ((ps.all fun p => p.1.meets (fun _ _ => true) p.2) &&
        (ps.filterMap NamedStep.positions).all fun p => same p.1 p.2) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨m, s⟩ := p
    simp only [List.all_cons, ih]
    rw [Bool.eq_iff_iff]
    cases m with
    | «at» t =>
      cases t <;> cases s <;>
        simp [NamedStep.meets, NamedStep.positions, and_left_comm]
    | _ =>
      cases s <;>
        simp [NamedStep.meets, NamedStep.positions, and_assoc]

/-- The same observation must supply every frozen position, including
the ones above the final selection. -/
theorem NamedPart.names_positions (same : String → Term → Bool) (n : NamedPart) (front : SPath) (s : SStep) :
    n.names same front s = (n.positions front s).any (fun ps => ps.all fun p => same p.1 p.2) := by
  have guarded (b c : Bool) (ps : List (String × Term))
      (h : c = (ps.all fun p => same p.1 p.2)) :
      (b && c) = (if b then some ps else none).any (fun xs => xs.all fun p => same p.1 p.2) := by
    subst c
    cases b <;> rfl
  unfold NamedPart.positions NamedPart.names
  by_cases h : front.length < n.steps.length
  · simp only [h, ite_true]
    rw [meets_positions same]
    exact guarded _ _ _ rfl
  · simp only [h, ite_false]
    rw [meets_positions same, ← Bool.and_assoc]
    exact guarded _ _ _ rfl

/-- A choice is between whole paths. A conjunction never spans paths. -/
inductive PositionTest where
  | equal (offset : String) (entry : Term)
  | combine (both : Bool) (left right : PositionTest)

namespace PositionTest

def join (both : Bool) : List PositionTest → Option PositionTest
  | [] => none
  | x :: xs => some (match join both xs with
    | none => x
    | some y => .combine both x y)

def paths (parts : List NamedPart) (front : SPath) (s : SStep) : Option PositionTest :=
  join false (parts.filterMap fun n => (n.positions front s).bind fun ps =>
    join true (ps.map fun p => .equal p.1 p.2))

def holds (same : String → Term → Bool) : PositionTest → Bool
  | .equal x t => same x t
  | .combine both l r =>
    if both then l.holds same && r.holds same else l.holds same || r.holds same

/-- All leaves bind in a single growing view. Only reads already reached
at this step are eligible as offsets. -/
def relation (d : FormalReads) (offsets : List String) : PositionTest → State σ → Option (State σ × Rel)
  | .equal x t, st => do
    guard (offsets.contains x)
    let (V, p) ← t.atEntry d st
    let (U, q) := V.bindOperand "the offset" "the offset's version" x
    return (U, .cmp .eq q p)
  | .combine both l r, st => do
    let (V, p) ← l.relation d offsets st
    let (U, q) ← r.relation d offsets V
    return (U, .truth2 (if both then .band else .bor) p q)

def covered (st : State σ) (derives : State σ → Obligation → Bool) (d : FormalReads)
    (front : SPath) (s : SStep) : Bool :=
  match (paths (d.namedParts σ) front s).bind (fun test => test.relation d (front ++ [s]).subscripts st) with
  | some (view, goal) => (askRel derives view goal).isEmpty
  | none => false

private theorem join_holds (same : String → Term → Bool) (both : Bool) (xs : List PositionTest)
    {p : PositionTest} (made : join both xs = some p) :
    p.holds same = (if both then xs.all (holds same) else xs.any (holds same)) := by
  induction xs generalizing p with
  | nil => cases made
  | cons x xs ih =>
    rw [join] at made
    cases tail : join both xs with
    | none =>
      have empty : xs = [] := by
        cases xs with
        | nil => rfl
        | cons => cases tail
      simp only [tail, Option.some.injEq] at made
      subst xs
      subst p
      cases both <;> simp
    | some y =>
      simp only [tail, Option.some.injEq] at made
      subst p
      have rest := ih tail
      cases both <;> simp [holds, rest]

theorem path_witness (same : String → Term → Bool) {parts : List NamedPart} {front : SPath}
    {s : SStep} {p : PositionTest} (made : paths parts front s = some p) (ok : p.holds same = true) :
    ∃ n ∈ parts, n.names same front s = true := by
  unfold paths at made
  rw [join_holds same false _ made] at ok
  obtain ⟨q, mem, yes⟩ := List.any_eq_true.1 ok
  obtain ⟨n, inside, built⟩ := List.mem_filterMap.1 mem
  obtain ⟨ps, positions, joined⟩ := Option.bind_eq_some_iff.1 built
  refine ⟨n, inside, ?_⟩
  rw [NamedPart.names_positions, positions, Option.any_some]
  rw [join_holds same true _ joined] at yes
  simpa [List.all_map, Function.comp_def, holds] using yes

end PositionTest

/-! ## The premise -/

/-- Whether what the step `s` selects in a value of the type `ty` depends on more of the
value than a length its offset is below: a subscript whose slot is not its offset, and a
payload of an enum of more than one variant. -/
def SStep.reads (σ : StateSetting) (ty : σ.Ty) : SStep → Bool
  | .index _ => !(slotIsOffset σ ty && σ.selectsElement ty)
  | .payload .. => (σ.variants ty).any (·.length != 1)
  | .field _ => false

/-- Whether the row or the contract names what the step `s` selects below `front`, where the
root is a parameter's referent and the step reads what selects it. The first subscript below
a range parameter reads nothing: the elements are those its reference captured. -/
def State.partListed (st : State σ) (derives : State σ → Obligation → Bool) (root : String) (front : SPath) (s : SStep) :
    Bool :=
  match st.formal? root with
  | none => true
  | some d =>
    (front.isEmpty && (st.projectionOf root).isSome) ||
    !(((st.rootVer root).bind st.tyOf).bind fun ty => pathTy σ ty front).any (fun ty => s.reads σ ty) ||
      ((d.namedParts σ).any (fun n => n.names (st.isPosition derives d) front s) ||
        PositionTest.covered st derives d front s)

/-- A write keeps the reference even where the source has a known root
(`PlaceAt.writing`). Ask about that root only for a single unconditional
target of the whole root. An element of a captured run, for example, has
a different starting path. No choice of a target by an execution is used. -/
def State.writeRoot? (st : State σ) (ref : String) : Option String :=
  match st.targetsOf st.nodes.length ref with
  | [t] => if st.refersWhole ref t.root then some t.root else none
  | _ => none

/-- `State.partListed` at each step of the place an act goes to, after the acts `done` of
its edge, `st` being the state before them. Each step is asked where the offsets up to it
have their values, as its bound is (`judgeSubscripts`). -/
def Act.partsListed (derives : State σ → Obligation → Bool) (st : State σ) (done : List (Act σ)) (act : Act σ) : Bool :=
  match act.place? with
  | some p =>
    match p.base with
    | .root r => p.path.zipIdx.all fun (s, k) =>
        (st.applyAll (evaluating (p.namesTo (k + 1)) done)).partListed derives r (p.path.take k) s
    | .through ref =>
      match act with
      | .through .. =>
        match (st.applyAll done).writeRoot? ref with
        | some r => p.path.zipIdx.all fun (s, k) =>
            (st.applyAll (evaluating (p.namesTo (k + 1)) done)).partListed derives r (p.path.take k) s
        | none => true
      | _ => true
  | none => true

/-- In each place below a parameter's referent that an act of the symbolic code goes to, the
function's row or contract names what chooses the slot of a ring's subscript and what
chooses a payload.

#2170 gives it: chapter 9 has a row entry for each read of a ring's element, the formation
of a reference to one among them [REF-1, EFF-2], and for each `match`, and a payload taken
with no `match` has the variant by a requirement. -/
def PartReadsListed (derives : State σ → Obligation → Bool)
    (transfers : List (SPt × Option (State σ) × List (Act σ))) : Prop :=
  ∀ p st acts, (p, some st, acts) ∈ transfers → ∀ done act later, acts = done ++ act :: later →
    act.partsListed derives st done = true

end Kernel
