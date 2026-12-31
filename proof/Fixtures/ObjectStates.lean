import Whitefoot.DescribeProof.CreationTypes
import Fixtures.SafetyControls
import Whitefoot.DescribeStatements

/-!
# Controls for a shared object's state (#2011)

The reader gives the byte no invariant here. The former requirement on an
unheld object (every value present meets the invariants) therefore holds
even if the store has the wrong width or no value at all.
-/

namespace Kernel.SafetyControls.ObjectStates

def live : Machine SourcePt :=
  { objects := [(([], 0), { kind := .shared, handles := 1 })] }

def stored (bits : Nat) : Machine SourcePt :=
  { live with store := { roots := [(.state ([], 0), .owned (.int bits false 4))] } }

def meets (m : Machine SourcePt) : Prop :=
  lendingReader.StateMeets lendingProgram m ([], 0) (MT.owned (.int 8 false))

theorem no_invariants (m : Machine SourcePt) (w : Owned) :
    InvariantsMet lendingSetting m.trace m.store (.state ([], 0)) w (MT.owned (.int 8 false)) := by
  intro c mem
  cases mem

/-- The former condition on the content of an unheld object. -/
def invariantsOnly (m : Machine SourcePt) : Prop :=
  (∀ y ∈ m.strands, ([], 0) ∉ y.holding) →
    ∀ w : Owned, m.store.get? ⟨.state ([], 0), []⟩ = some (.owned w) →
      InvariantsMet lendingSetting m.trace m.store (.state ([], 0)) w (MT.owned (.int 8 false))

example : meets (stored 8) := by
  refine fun _ => ⟨fun _ _ _ _ => ⟨.int 8 false 4, rfl⟩, fun w found => ?_⟩
  change some (Held.owned (.int 8 false 4)) = some (.owned w) at found
  cases found
  exact ⟨by decide +kernel, no_invariants (stored 8) (.int 8 false 4)⟩

/-- Presence alone accepts the wider integer. -/
example : invariantsOnly (stored 16) ∧
    (∃ w, (stored 16).store.get? ⟨.state ([], 0), []⟩ = some (.owned w)) ∧ ¬ meets (stored 16) := by
  refine ⟨fun _ w _ => no_invariants (stored 16) w, ⟨.int 16 false 4, rfl⟩, fun h => ?_⟩
  have typed := ((h (fun _ mem => by cases mem)).2 (.int 16 false 4) rfl).1
  exact absurd typed (by decide +kernel)

/-- With no value the implication about values holds vacuously. -/
example : invariantsOnly live ∧ ¬ meets live := by
  refine ⟨fun _ w _ => no_invariants live w, fun h => ?_⟩
  obtain ⟨_, found⟩ := (h (fun _ mem => by cases mem)).1 { kind := .shared, handles := 1 } rfl rfl rfl
  cases found

/-- A strand holding the object can be between writes. -/
example : meets { live with strands := [{ id := [], frames := [], holding := [([], 0)] }] } := by
  intro unheld
  exact (unheld _ List.mem_cons_self List.mem_cons_self).elim

/-! ## What the reader must give -/

/-- The entry has one shared byte. A typing satisfying the trusted base
exists in both cases (`shared_startFormed`). The witness must use one
under which the byte still meets its type. -/
def startAtType (t : String) : Prop :=
  StartedStatesMeet (σ := carryingSetting) (sharedType carriedType) #[] {} (sharedStart 4) (fun _ => some t)

example : startAtType "u8" := by
  refine ⟨fun _ => "u8", fun _ _ _ => rfl, ?_⟩
  intro i x get _ ty same
  match i, get with
  | 0, get =>
    obtain rfl := Option.some.inj get
    obtain rfl := sharedType_byte same
    exact ⟨by decide +kernel, fun c _ => decideStated_holds (by cases c; decide +kernel)⟩
  | i + 1, get => simp [sharedStart] at get

example : ¬ startAtType "Shared" := by
  intro ⟨objectTy, given, met⟩
  have wrong := (met 0 _ rfl rfl sharedByte ((sharedType_handle _).trans (given 0 _ rfl))).1
  exact absurd wrong (by decide +kernel)

/-- The waiting statement opens the byte, not its handle. -/
def opens : List (Act carryingSetting) :=
  [.atomic "state" "version" (MT.owned (.int 8 false)) "guard"]

example : Reader.OpenedAs (sharedType carriedType) opens "u8" (fun _ => True) := by
  intro root ver ty site mem _
  cases List.mem_singleton.mp mem
  rfl

example : ¬ Reader.OpenedAs (sharedType carriedType) opens "Shared" (fun _ => True) := by
  intro agree
  exact absurd (agree "state" "version" (MT.owned (.int 8 false)) "guard" List.mem_cons_self trivial) (by decide +kernel)

/-! A counterexample to quantifying over all opening acts for one
object. These are the state types of the primary and last bindings of
`StatesBesideTesting.inOrder`. This checks the local obligation, without
assuming that the fixture is a source execution satisfying EveryDescribed. -/

private def bindingType : MT → Option String
  | .owned (.int 64 false) => some "u64"
  | .owned (.int 8 false) => some "u8"
  | _ => none

private def pairOpens : List (Act carryingSetting) :=
  [.atomic (referentName "v") "work" (MT.owned (.int 64 false)) "main",
   .atomic (referentName "w") "other" (MT.owned (.int 8 false)) "beside"]

example : bindingType (MT.owned (.int 64 false)) = some "u64" ∧
    bindingType (MT.owned (.int 8 false)) = some "u8" ∧
    ¬ Reader.OpenedAs bindingType pairOpens "u64" (fun _ => True) := by
  refine ⟨rfl, rfl, fun agree => ?_⟩
  have wrong := agree (referentName "w") "other" (MT.owned (.int 8 false)) "beside"
    (List.mem_cons_of_mem _ List.mem_cons_self) trivial
  exact absurd wrong (by decide +kernel)

/-- Even when both states are well typed, applying the second opening's
type to the primary state, as the former GuardedStates required, fails. -/
example : typedHeld carryingSetting (.owned (.int 64 false 0)) (MT.owned (.int 64 false)) = true ∧
    typedHeld carryingSetting (.owned (.int 8 false 3)) (MT.owned (.int 8 false)) = true ∧
    typedHeld carryingSetting (.owned (.int 64 false 0)) (MT.owned (.int 8 false)) = false := by
  decide +kernel

private def pairStore (other : Nat) : Store :=
  { roots := [(.binding ([], 0) "v", .ref ⟨.state ([], 0), []⟩),
              (.binding ([], 0) "w", .ref ⟨.state ([], other), []⟩)] }

private def mapsAt (other i : Nat) (ty : String) : Prop :=
  Reader.OpenedAs bindingType pairOpens ty (Reader.BoundObject (pairStore other) ([], 0) ([], i))

-- The two names select different objects and therefore different types.
example : mapsAt 1 0 "u64" ∧ mapsAt 1 1 "u8" := by
  constructor
  · intro root ver ty site mem named
    rcases List.mem_cons.mp mem with eq | last
    · cases eq
      rfl
    · cases List.mem_singleton.mp last
      unfold Reader.BoundObject at named
      exact absurd named (by decide +kernel)
  · intro root ver ty site mem named
    rcases List.mem_cons.mp mem with eq | last
    · cases eq
      unfold Reader.BoundObject at named
      exact absurd named (by decide +kernel)
    · cases List.mem_singleton.mp last
      rfl

-- A wrong type on the second name fails, even when it aliases the first.
example : ¬ mapsAt 1 1 "u64" ∧ ¬ mapsAt 0 0 "u64" := by
  constructor <;> intro agree <;>
    exact absurd (agree _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl) (by decide +kernel)

-- [EXEC-2, SHARE-2] A whole-state reference in another activation
-- cannot stand in for the current binding, even at the same object.
private def shadowed (path : Path) : Store :=
  { roots := [(.binding ([], 0) "w", .ref ⟨.state ([], 1), []⟩),
              (.binding ([], 1) "w", .ref ⟨.state ([], 1), path⟩)] }

example : Reader.BoundObject (shadowed []) ([], 1) ([], 1) (referentName "w") ∧
    Reader.BoundObject (shadowed [0]) ([], 0) ([], 1) (referentName "w") ∧
    ¬ Reader.BoundObject (shadowed [0]) ([], 1) ([], 1) (referentName "w") := by
  unfold Reader.BoundObject
  decide +kernel

private def several : Atomic := { beside := [([], 1), ([], 0), ([], 1)] }

example : several.held ([], 0) = [([], 0), ([], 1)] := by decide +kernel

private def blocked : Machine SourcePt :=
  { strands := [{ id := [1], frames := [], holding := [([], 1)] }] }

-- The primary alone is available. The guard of the whole statement must wait.
example : TargetsAvailable blocked [] [([], 0)] ∧ ¬ TargetsAvailable blocked [] (several.held ([], 0)) := by
  constructor
  · intro y hy _ i hi
    obtain rfl := List.mem_singleton.mp hy
    obtain rfl := List.mem_singleton.mp hi
    decide +kernel
  · intro free
    exact free _ List.mem_cons_self (by decide +kernel) ([], 1) (by decide +kernel) List.mem_cons_self

/-- A result slot has no declared handle binding. The event must give
the type of the value in the symbolic state at creation. -/
def made : State carryingSetting :=
  { nodes := [⟨"v", .val (.lit (.int 8 false 4)), MT.owned (.int 8 false)⟩] }

def creates (t : String) : Node String :=
  { evs := [.share "#list1" (.leaf (.lit (.int 8 false 4))) t] }

example : CreationTypesAgree (sharedType carriedType) made "v" (creates "u8") := by
  intro ty y from_ own type event
  change some (MT.owned (.int 8 false)) = some ty at type
  change some (Ev.share "#list1" (.leaf (.lit (.int 8 false 4))) "u8") = some (.share y from_ own) at event
  cases type
  cases event
  rfl

example : ¬ CreationTypesAgree (sharedType carriedType) made "v" (creates "u16") := by
  intro agree
  exact absurd (agree (MT.owned (.int 8 false)) "#list1" (.leaf (.lit (.int 8 false 4))) "u16" rfl rfl)
    (by decide +kernel)

/-! The static check uses the source argument's type even when there
is no binding for the resulting handle. -/

private def first : SourcePt := { fn := "make", pos := [0] }
private def second : SourcePt := { first with phase := 22 }

private def shareAt (dest ty : String) : Node String :=
  { evs := [.share dest (.leaf (.lit (.int 8 false 4))) ty] }

private theorem agreesAt {resolve : SourcePt → Option (Node String)} {q : SPt} {dest ty : String}
    (h : ∀ p, SPt.of p = q → resolve p = some (shareAt dest ty)) :
    CreationArgumentsAgree resolve q (some ty) := by
  intro p node y from_ own point at_ last
  cases (h p point).symm.trans at_
  change some (Ev.share dest (.leaf (.lit (.int 8 false 4))) ty) = some (.share y from_ own) at last
  cases last
  rfl

/-- The ordinary point still resolves correctly when only its member differs. -/
private def direct (other : String) (p : SourcePt) : Option (Node String) :=
  some (shareAt "handle" (if p.caller.isSome then other else "u8"))

example : CreationArgumentsAgree (direct "u8") (SPt.of first) (bindingType (.owned Ty.u8)) := by
  apply agreesAt (dest := "handle") (ty := "u8")
  intro p _
  simp [direct]

example : ¬ CreationArgumentsAgree (direct "u64") (SPt.of first) (bindingType (.owned Ty.u8)) := by
  intro agree
  let member := { first with caller := some (.member default) }
  have ordinary : direct "u64" first = some (shareAt "handle" "u8") := rfl
  have changed : direct "u64" member = some (shareAt "handle" "u64") := rfl
  have good := agree first _ _ _ "u8" rfl ordinary rfl
  have bad := agree member _ _ _ "u64" rfl changed rfl
  exact absurd (good.symm.trans bad) (by decide)

/-- Two result expressions share a position but have distinct phases. -/
private def results (last : String) (p : SourcePt) : Option (Node String) :=
  if (SPt.of p).phase = 0 then some (shareAt "#list0" "u8") else some (shareAt "#list1" last)

private def listAgrees (last : String) : Prop :=
  CreationArgumentsAgree (results last) (SPt.of first) (bindingType (.owned Ty.u8)) ∧
  CreationArgumentsAgree (results last) (SPt.of second) (bindingType (.owned Ty.u64))

example : listAgrees "u64" := by
  constructor
  · apply agreesAt (dest := "#list0") (ty := "u8")
    intro p point
    rw [results, point]
    rfl
  · apply agreesAt (dest := "#list1") (ty := "u64")
    intro p point
    rw [results, point]
    rfl

example : ¬ listAgrees "u8" := by
  intro agree
  exact absurd (agree.2 second (shareAt "#list1" "u8") _ _ "u8" rfl rfl rfl) (by decide)

example : CreationArgumentsAgree (fun _ => some (creates "u8")) (SPt.of first)
    (bindingType (.owned Ty.u8)) :=
  agreesAt (dest := "#list1") (ty := "u8") (fun _ _ => rfl)

example : ¬ CreationArgumentsAgree (fun _ => some (creates "u16")) (SPt.of first)
    (bindingType (.owned Ty.u8)) := by
  intro agree
  exact absurd (agree first (creates "u16") _ _ "u16" rfl rfl rfl) (by decide)

/-- Only the spelling of the local changes. -/
def withLimit : StateSetting :=
  { lendingSetting with toRelSetting := { lendingSetting.toRelSetting with
      constant := fun x => if x == "limit" then some (MT.owned (.int 8 false), some 4) else none } }

def localName (x : String) : State withLimit := { names := [(x, "cell")] }

example : ConstantsVisible (localName "other") := by
  intro x known
  by_cases eq : x = "limit"
  · subst x
    rfl
  · simp [withLimit, eq] at known

example : ¬ ConstantsVisible (localName "limit") := by
  intro visible
  cases visible "limit" rfl

/-- The small integer setting used to probe the judgment alone permits
invariants on bytes. A reading of a source must exclude such a carrier. -/
example : ¬ StructCarriers carryingSetting := by
  intro shape
  obtain ⟨_, _, _, eq⟩ := (shape (MT.owned (.int 8 false)) (by decide +kernel)).2
    (.int 8 false 4) (by decide +kernel)
  cases eq

def aggregateSetting : StateSetting :=
  { carryingSetting with typed := fun w _ => match w with | .agg .. => true | _ => false }

example : StructCarriers aggregateSetting := by
  intro t carries
  obtain ⟨c, mem⟩ := List.exists_mem_of_ne_nil _ carries
  obtain rfl := carrying_byte (u := t) (c := c) mem
  refine ⟨rfl, ?_⟩
  intro w typed
  cases w <;> try cases typed
  exact ⟨_, _, _, rfl⟩

end Kernel.SafetyControls.ObjectStates
