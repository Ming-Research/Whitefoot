module

public import Whitefoot.ReadProgram.MemberContracts

/-!
# What a constant owes the invariants of its type (INV-2, REL-3, REL-6)

A constant's value is a construction, so it owes what a construction in a body
owes. Its value is known in full. The state built here makes each struct or
variant of it from its parts, as a body's construction does, and asks each
declared invariant of each part at that part. An inner value is judged at its
own type, so an outer one owes only what its own type declares.
-/

@[expose] public section

namespace Kernel.ReadProgram

/-- The parts of a struct's or a variant's value, each with the step that
selects it and its type. Storage is no such value. -/
def constructedParts (I : ChapterInput) (ty : MT) : Owned → Option (Nat × List ((SStep × MT) × Owned))
  | .agg false tag ps => do
    guard ((I.element ty).isNone && (I.entry ty).isNone)
    let steps := (I.partSteps ty).filter fun (s, _) => match s with
      | .field _ => true
      | .payload vn _ => ((I.variants ty).bind (·[tag]?)) == some vn
      | _ => false
    let vs ← ps.toList.mapM id
    guard (steps.length == vs.length)
    return (tag, steps.zip vs)
  | _ => none

/-- The elements of an array's value, in order, or none where a slot is empty. -/
def arrayElements (I : ChapterInput) (ty : MT) (v : Owned) : Option (List (MT × Owned)) := do
  let el ← I.element ty
  let ps ← v.arraySlots
  return (← ps.toList.mapM id).map (el, ·)

/-- The values directly below a constant's value, each with its type. A value
of one node has none, and one that is neither split into its parts nor read as
a full array has no answer. -/
def valuesBelow (I : ChapterInput) (ty : MT) (v : Owned) : Option (List (MT × Owned)) :=
  match constructedParts I ty v with
  | some (_, ps) => some (ps.map fun ((_, t), w) => (t, w))
  | none => match v with
    | .agg .. | .keyed _ => arrayElements I ty v
    | _ => some []

/-- The acts that make a constant's value under a name, each part under one of
its own. A value of no parts is made as a construction too, which states its
variant as a literal does not. -/
def constantActs (I : ChapterInput) : Nat → String → MT → Owned → List (Act I.chapterSetting)
  | 0, name, ty, v => [.lit name v ty]
  | n + 1, name, ty, v =>
    match constructedParts I ty v with
    | none => [.lit name v ty]
    | some (tag, ps) =>
      (ps.zipIdx.flatMap fun (((_, t), w), i) => constantActs I n s!"{name} operand {i}" t w) ++
        [.construct name tag (ps.zipIdx.map fun (((s, _), _), i) => (s, s!"{name} operand {i}")) ty]

/-- Whether the state names every value an invariant of a type can read: the
value holds no array, and the invariant names no constant but an integer. -/
def constantRead (I : ChapterInput) : Nat → MT → Owned → Bool
  | 0, _, _ => false
  | n + 1, ty, v =>
    match constructedParts I ty v with
    | some (_, ps) => ps.all fun ((_, t), w) => constantRead I n t w
    | none => match v with
      | .agg .. => false
      | _ => true

/-- The invariants a constant's value does not meet, at the value and at each
part of it. One that reads a value the state does not name has no answer where
it is not derived, nor has a value whose parts are not read or whose type has
no carried set (`own`), and the program then has no verdict. -/
def constantFaults (I : ChapterInput) (own : MT → Option (List (String × Stated))) (derives : State I.chapterSetting → Obligation → Bool) (name : String) :
    Nat → MT → Owned → Option (List Failure)
  | 0, _, _ => none
  | n + 1, ty, v => do
    let declared ← own ty
    let st : State I.chapterSetting := State.applyAll {} (constantActs I (n + 1) "the constant" ty v)
    let (view, t) := st.bindOperand "the value" "the value's version" "the constant"
    let judge := fun (x : (String × Stated) × Nat) =>
      let ((binder, clause), i) := x
      (if (statedFailure I.chapterSetting.toRelSetting
          { consts := clause.names, binder := some (binder, ty) } .typeInvariant clause).isSome then
        some [declarationFailure .typeInvariant "REL-5" name]
      else if derives view (.holds .typeInvariant i (clause.substMany [(binder, t)]) none) then some []
      else if constantRead I (n + 1) ty v &&
          clause.names.all fun x => x == binder || (I.consts x).all (·.2.isSome) then
        some [declarationFailure .typeInvariant "REL-6" name]
      else none : Option (List Failure))
    let here ← declared.zipIdx.mapM judge
    let below ← (← valuesBelow I ty v).mapM fun (t, w) => constantFaults I own derives name n t w
    return here.flatten ++ below.flatten

/-- The invariants a type declares itself, of those it carries, or none for a
type over the limit INV-2 sets on them, which the setting gives no invariant. -/
def Parallel.declaredInvariants (r : Parallel) (ty : MT) : Option (List (String × Stated)) :=
  match (show List (Lifted MT) from r.input.carries ty) with
  | [] => if r.built.carrying.within ty then some [] else none
  | ks => some (ks.filterMap fun k => if k.path.isEmpty then some k.clause else none)

/-- What the program's constants fail, named as the source names them. Each
part has fewer nodes than the value it is in, so the number of a constant's
nodes bounds how deep its parts go. Its type gives no such bound from the
declarations: an array, or the argument of a generic struct, nests without
one. -/
def Parallel.constantFailures (r : Parallel) : Option (List Failure) :=
  (r.built.constants.mapM fun c =>
    constantFaults r.input r.declaredInvariants (localDerives r.built r.outer r.code.base.params r.input)
      (constantName c.id) (c.value.size + 1) (.owned c.type) c.value).map List.flatten

end Kernel.ReadProgram
