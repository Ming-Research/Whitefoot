module

public import Whitefoot.ConcurrencyProof.WordOrigins
public import Whitefoot.ContextParts

/-! # What the one-word cells of a member take of the source [PAR-1, SHARE-3]

The structures here hold local facts of rows, types and call boundaries.
`WordPrivacy.lean` proves from them that every word access and creation is
told. None of them states that, or that a cell is private. -/

@[expose] public section


namespace Kernel.WordOrigins

open RootChanges HandleTypes

section Types
variable {T Q : Type} {tc : TypeCells T} {J : Judges Q} {calls : List BNode} {node : T → Nat → Prop}

/-- Type `u` is that of a part of a value of type `t`, or of the state of an
object that such a part is a handle of, at any depth. -/
inductive Carries (tc : TypeCells T) : T → T → Prop
  | part {t u : T} : TypeReaches tc t u → Carries tc t u
  | state {t u w s : T} {k : ObjKind} : TypeReaches tc t u → tc.object u = some (k, s) → k ≠ .word →
      Carries tc s w → Carries tc t w

/-- A value of type `t` leads to a handle of a one-word cell. -/
def CarriesWord (tc : TypeCells T) (t : T) : Prop :=
  ∃ u s, Carries tc t u ∧ tc.object u = some (.word, s)

/-- What the boundary graph says of the types it numbers. -/
structure TypeNodes (tc : TypeCells T) (J : Judges Q) (node : T → Nat → Prop) : Prop where
  listed : ∀ x y, y ∈ J.next x → x ∈ J.nodes
  part : ∀ t i v, node t i → tc.handle t = false →
    v ∈ tc.fields t ++ (tc.variants t).flatten ++ (tc.elem t).toList →
    ∃ j, node v j ∧ BNode.type j ∈ J.next (.type i)
  state : ∀ t i k s, node t i → tc.object t = some (k, s) → k ≠ .word →
    ∃ j, node s j ∧ BNode.type j ∈ J.next (.type i)
  word : ∀ t i s, node t i → tc.object t = some (.word, s) → J.oneWord i = true

/-- A declared boundary of one of the calls leads to node `b`. -/
def Leads (J : Judges Q) (calls : List BNode) (b : BNode) : Prop :=
  ∃ a ∈ calls, a = b ∨ Relation.TransGen (fun x y => y ∈ J.next x) a b

end Types

/-- The object whose state root `r` holds. -/
def objectOf : Root → Option ObjId
  | .state t | .frozen t | .word t => some t
  | _ => none

section Members

variable {C P T Q : Type} {tc : TypeCells T} {rootTy : Machine P → Root → Option T}

/-- A place, a recorded result or the result of the execution holds `t`
outside strand `y`. -/
def Stored (m : Machine P) (y : StrandId) (t : ObjId) : Prop :=
  (∃ p, m.heldAt t (.place p) = true ∧ ¬ OwnRoot y p.root) ∨
  (∃ st ∈ m.strands, ¬ y <+: st.id ∧ ∃ v, st.result = some v ∧ t ∈ v.handleList) ∨
  (m.endedByHost = false ∧ ∃ hs, m.ended = some hs ∧ t ∈ hs.flatMap Held.handleList)

/-- An atomic statement of a strand outside `y` is on `t`. -/
def Stated (m : Machine P) (y : StrandId) (t : ObjId) : Prop :=
  ∃ s, m.heldAt t (.statement s) = true ∧ ¬ y <+: s

def Outside (m : Machine P) (y : StrandId) (t : ObjId) : Prop := Stored m y t ∨ Stated m y t

/-- `t` is a one-word cell, or its state leads to one. -/
def Marked (tc : TypeCells T) (m : Machine P) (H : CreationList T) (t : ObjId) : Prop :=
  KindIs m t .word ∨ ∃ k s, (t, k, s) ∈ H ∧ k ≠ .word ∧ CarriesWord tc s

/-- Every state that holds a handle has the type of its creation. -/
def StatesTyped (rootTy : Machine P → Root → Option T) (m : Machine P) (H : CreationList T) : Prop :=
  ∀ r u v, objectOf r = some u → m.store.root? r = some v → v.handleList ≠ [] →
    ∃ k s w, (u, k, s) ∈ H ∧ k ≠ .word ∧ rootTy m r = some s ∧ v = .owned w

/-- The creation history of an execution and the types it gives the roots
at each cut. -/
structure Registry (c : C) [Code C P] (env : Env) (last : Machine P) (tc : TypeCells T)
    (rootTy : Machine P → Root → Option T) (track : Machine P → CreationList T → Prop)
    (initial : CreationList T) : Prop where
  first : CreationTypesAt (Machine.start c : Machine P) initial
  history : CreationHistory c env last track initial
  roots : ∀ m, PassesThrough c env last m → ∀ H, track m H → CreationTypesAt m H →
    HandleOrigin.RootEvidence tc rootTy m H ∧ StatesTyped rootTy m H

/-- How a handle first leaves member `y`: through a type that a declared
boundary of its calls leads to. A statement on an object that nothing
outside the member holds is begun by the member. Neither clause speaks of
one-word cells. -/
structure Exports (c : C) [Code C P] (env : Env) (last : Machine P) (y : StrandId) (k : MemberKey)
    (tc : TypeCells T) (track : Machine P → CreationList T → Prop) (J : Judges Q)
    (calls : List BNode) (node : T → Nat → Prop) : Prop where
  leaves : ∀ m n src, StepOn c env last m n src → ∀ t : ObjId, y <+: t.1 → ¬ Outside m y t →
    Stored n y t → ∀ H, track n H → CreationTypesAt n H →
    ∃ b i u ks, node b i ∧ Leads J calls (.type i) ∧ TypeReaches tc b u ∧
      tc.object u = some ks ∧ (t, ks) ∈ H
  begins : ∀ m n src, StepOn c env last m n src → ∀ t : ObjId, y <+: t.1 → ¬ Outside m y t →
    (∃ e ∈ stepEvents m n, e.kind = .atomicBegin t) →
    y <+: m.originOf src.concerns ∧ (y, k) ∈ m.members

/-- Classify the operand sources for every enclosing member, including
an ordered member. The endpoint fixes the views on the entire path. -/
def Regions (c : C) [Code C P] (env : Env) (J : Judges Q) (V : Views Q) (last : Machine P)
    (tc : TypeCells T) (rootTy : Machine P → Root → Option T) : Prop :=
  ∀ y k, (y,k) ∈ last.members → J.reachesWord ((V k.origin k.site).member k.index).calls = false →
    ∃ inside, Region c env last y tc rootTy J ((V k.origin k.site).member k.index).calls inside

/-- What the calls of each recorded member that reaches no one-word cell let
out, and that a site of the reader has no waiting member. -/
def MembersExport (c : C) [Code C P] (env : Env) (last : Machine P) (tc : TypeCells T)
    (track : Machine P → CreationList T → Prop) (J : Judges Q) (V : Views Q)
    (node : T → Nat → Prop) : Prop :=
  ∀ y k, (y, k) ∈ last.members → J.reachesWord ((V k.origin k.site).member k.index).calls = false →
    y ≠ [] ∧ ((V k.origin k.site).member k.index).mayWait = false ∧
      Exports c env last y k tc track J ((V k.origin k.site).member k.index).calls node

end Members

/-- What the source and its readers supply for the one-word cells, on each
execution whose trace has no race before its last step. None of it says that
a word access is told or that a cell is private.

- `handles`: the rows' handle accounting (#1225).
- `nodes`: the boundary graph follows the parts and the object states of the
  types it numbers (#2448).
- `registry`: the creation history and the types of the occupied roots at each
  cut (#1976, #2017, and #2118 after a taken launch).
- `regions`: where the member's calls find their operands (#2448, and
  #2118 after a taken launch).
- `exports`: each first departure of a handle from a member goes through a
  declared boundary of its calls, and a permitted member does not wait
  (#2448, #762, and #2118 after a taken launch). -/
structure WordInputs {T Q : Type} (code : Started SiteCode) (env : Env) (J : Judges Q)
    (views : SourcePt → SiteView Q) (tc : TypeCells T) : Prop where
  handles : AfterRaceFree code env (ActualRowHandleFacts code env)
  local_ : ∃ (rootTy : Machine SourcePt → Root → Option T)
    (track : Machine SourcePt → CreationList T → Prop) (initial : CreationList T) (node : T → Nat → Prop),
    TypeNodes tc J node ∧ AfterRaceFree code env fun m =>
      Registry code env m tc rootTy track initial ∧
      Regions code env J (viewsAt code views m) m tc rootTy ∧
      MembersExport code env m tc track J (viewsAt code views m) node

end Kernel.WordOrigins
