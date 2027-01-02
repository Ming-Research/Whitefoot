import Whitefoot.Prelude.InstanceApplications
import Whitefoot.DescribeProof.TargetInstallation
import Whitefoot.WalkRealizes
import Whitefoot.ReadBodies.Body
import Fixtures.CalleeNames
import Fixtures.SuppliedCallConditions
import Fixtures.SuppliedWaiting
import Fixtures.EntryStartTesting
import Fixtures.SafetyControls
import Fixtures.ArgumentPaths
import Whitefoot.TypeProof.ActualCells
import Whitefoot.HandlePremises
import Whitefoot.OwnProofs.MemberFrames
import Whitefoot.OwnProofs.MemberTails
import Whitefoot.OwnProofs.SuppliedCreation
import Whitefoot.OwnProofs.WholeRuns
import Whitefoot.OwnProofs.CreationTrail
import Whitefoot.EntryHandleTypes
import Whitefoot.OwnProofs.Handles

/-! # Entry storage and the first supplied frame

Keep the chosen schedule with the evidence for each prefix. A linked point
projected to SourcePt is useful for reading the declaration, but its row
need not be the one SiteCode executes. -/

namespace TrustedStarts
open Kernel Kernel.Prelude CallForms SuppliedCallStates OwnFixture.EntryArguments
open OwnFixture.EntryStartTesting

local instance : DecidableEq Ty := Ty.decEq

private def byte : Ty := .int 8 false
private def handle : Ty := .prelude "Shared" [.u64]

def retainedWith (tc : TypeCells Ty) (hidden : Bool) : EntryStart :=
  let inner : StartObject := ⟨.shared, 1, .int 64 false 7, releaseWalk tc Ty.u64⟩
  let outer : StartObject := if hidden then ⟨.frozen, 1, .handle ([], 0), releaseWalk tc handle⟩
    else ⟨.frozen, 1, .int 64 false 7, releaseWalk tc Ty.u64⟩
  { caller := [("k", .handle ([], if hidden then 1 else 0))]
    objects := if hidden then [inner, outer] else [outer] }

def retained (hidden : Bool) := retainedWith actual hidden

/-- This observation depends only on what the machine holds. No change of
the types assigned to the caller or the objects changes it. -/
theorem hidden_at_entry {C P : Type} [Code C P] (c : C) :
    ¬ FrozenHoldsNoShared (startWith c (retained true) : Machine P) := by
  intro safe
  have bad := safe (.frozen ([], 1)) (.owned (.handle ([], 0))) rfl ⟨([], 1), Or.inl rfl⟩
  exact Bool.false_ne_true bad.symm

theorem scalarContents : HandleOrigin.FrozenContents (retained false) := by
  intro i x get _ o mem
  cases i with
  | zero => cases get; cases mem
  | succ => cases get

theorem hiddenContents : ¬ HandleOrigin.FrozenContents (retained true) := by
  intro safe
  exact safe 1 _ rfl rfl ([], 0) List.mem_cons_self 0 _ rfl rfl rfl

/-- The exclusion is independent of the declaration chosen for the
caller, the entry's signature and the host's execution history. -/
theorem hidden_not_trusted (R : Reader) (permits : HostPermits) (src : SourceProgram) (env : Env) :
    ¬ R.TrustedBase permits src env (retained true) :=
  fun base => hiddenContents base.frozen

private def contents (i : Nat) := if i = 0 then Ty.u64 else handle

/-- The body can be the actual nullary entry, regardless of its nodes.
Only the shared state contributes a StatesMeet obligation. -/
theorem hiddenStart (b : Body Ty) (params : b.params = [])
    (meets : (Nat → Ty) → Prop) (ok : meets contents) (constants : List (String × Ty × Owned) := []) :
    StartFormed actual (some b) (retained true) meets constants where
  formed := formed_of_check (by decide +kernel)
  kept := by
    intro b' eq x t h mem
    cases eq
    simp [params] at mem
  typed := by
    refine ⟨fun _ => Ty.prelude "Frozen" [handle], contents, ⟨?_, ?_, ?_, ?_⟩, ok⟩
    · intro i obj get
      match i with
      | 0 => cases get; exact ⟨by decide +kernel, rfl⟩
      | 1 => cases get; exact ⟨by decide +kernel, rfl⟩
      | _ + 2 => cases get
    · intro x v mem
      simp only [retained, retainedWith, List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · intro b' eq x t mem
      cases eq
      simp [params] at mem
    · intro b' eq x t mem
      cases eq
      simp [params] at mem

/-- At this root the path is empty, so only the table's agreement
on the type itself is needed. Any earlier rejection also persists. -/
theorem frozen_rejected {entry : Option (Body Ty)} {ct : String → Ty} {ot : Nat → Ty}
    {constants : List (String × Ty × Owned)} (typed : StartTyped actual entry constants (retained true) ct ot)
    (table : TypeTable) (number : Ty → Nat) (loc : String) (xs : List Nat)
    (member : number (ot 1) ∈ xs)
    (self : number (ot 1) ∈ table.parts (number (ot 1)))
    (access : actual.state (ot 1) = some (ot 0) →
      (table.facts (number (ot 1))).sharedAccess = true) :
    shareTypes table (.typeArg loc .frozen xs) ≠ none := by
  let obj : StartObject := ⟨.frozen, 1, .handle ([], 0), releaseWalk actual handle⟩
  have fit := (typed.objects 1 obj rfl).1
  let inner : StartObject := ⟨.shared, 1, .int 64 false 7, releaseWalk actual Ty.u64⟩
  have shared := access (startValue_shared (i := 0) (x := inner) fit rfl rfl)
  have tail (f : Option PermissionRejection → Nat → Option PermissionRejection)
      (sticky : ∀ r i, f (some r) i = some r) (ys : List Nat) (r : PermissionRejection) :
      ys.foldl f (some r) = some r := by
    induction ys with
    | nil => rfl
    | cons i more ih => rw [List.foldl_cons, sticky, ih]
  have single (f : Option PermissionRejection → Nat → Option PermissionRejection)
      (sticky : ∀ r i, f (some r) i = some r) (passed : xs.foldl f none = none) :
      f none (number (ot 1)) = none := by
    obtain ⟨pre, post, eq⟩ := List.append_of_mem member
    rw [eq, List.foldl_append, List.foldl_cons] at passed
    cases h : pre.foldl f none with
    | some r => rw [h, sticky, tail f sticky] at passed; contradiction
    | none =>
      rw [h] at passed
      cases g : f none (number (ot 1)) with
      | none => rfl
      | some r => rw [g, tail f sticky] at passed; contradiction
  intro passed
  unfold shareTypes at passed
  have check := single _ (fun _ _ => rfl) passed
  change shareTypes table (.typeArg loc .frozen [number (ot 1)]) = none at check
  simp only [shareTypes, List.foldl_cons, List.foldl_nil] at check
  split at check
  · contradiction
  split at check
  · contradiction
  · rename_i miss
    exact List.find?_eq_none.mp miss _ self shared

theorem no_creation_lists {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P)
    (formed : (retained true).Formed) :
    ¬ CreationsListHandles (⟨c, retained true, formed⟩ : Started C) env m := by
  intro history
  let obj : StartObject := ⟨.frozen, 1, .handle ([], 0), releaseWalk actual handle⟩
  have bad := (show (obj.walk obj.value).Perm obj.value.handles ∧
    (startWith c (retained true) : Machine P).holdsShared (.owned obj.value) = false from
      history.start 1 obj rfl).2
  exact Bool.false_ne_true bad.symm

example : (retained false).Formed := formed_of_check (by decide +kernel)

example : startValue actual (retained true).objects (fun i => if i = 0 then .u64 else handle)
    (.prelude "Frozen" [handle]) (.handle ([], 1)) = true := by decide +kernel
example : startValue actual (retained false).objects (fun _ => .u64)
    (.prelude "Frozen" [.u64]) (.handle ([], 0)) = true := by decide +kernel

-- The caller's only handle names the frozen scalar at the initial index.
example {C P : Type} [Code C P] (R : SeqRun C P Ty)
    (start : Code.entryStart (P := P) R.code = retained false)
    (declared : R.nodeOf.object 0 = some Ty.u64) :
    HandleTypes.startCreations R = [(([], 0), .frozen, Ty.u64)] := by
  simp [HandleTypes.startCreations, EntryStart.creations, start, retained, retainedWith, declared]

/-- The same declaration admits the caller's frozen handle and refuses
a shared handle or a different content type at this index. -/
theorem retained_kind :
    (retained false).Created (fun _ => some Ty.u64) ([], 0) (.frozen, Ty.u64) ∧
    ¬ (retained false).Created (fun _ => some Ty.u64) ([], 0) (.shared, Ty.u64) ∧
    ¬ (retained false).Created (fun _ => some Ty.u64) ([], 0) (.frozen, byte) := by
  have entries : (retained false).creations (fun _ => some Ty.u64) =
      [(([], 0), .frozen, Ty.u64)] := rfl
  simp only [← EntryStart.mem_creations, entries]
  simp [byte, Ty.u64]

/-- The general object evidence below cannot supply the extra stack
hypothesis of the old entry consumer. -/
theorem retained_not_shared :
    ¬ ∀ (i : Nat) (x : StartObject), (retained false).objects[i]? = some x → x.kind = .shared := by
  intro all
  have kind := all 0 ⟨.frozen, 1, .int 64 false 7, releaseWalk actual Ty.u64⟩ rfl
  cases kind

-- The same start passes an actual reference and owns a frozen handle.
-- Its object obligations hold even though the legacy stack bound fails.
private def referenceTypes : NodeMap OwnFixture.Pt OwnFixture.T where
  node := some
  caller x := if x == "k" then some "Shared" else none
  object i := if i == 0 then some "u64" else none

theorem keepsFrozen_objects :
    EntryObjects (P := OwnFixture.Pt)
      (⟨readsAfterRelease, keepsFrozen, keepsFrozen_startFormed.formed⟩ : Started OwnFixture.Lowered)
      OwnFixture.EntryStartTesting.frozenCells readsAfterRelease.prog referenceTypes := by
  have check : startCheck OwnFixture.EntryStartTesting.frozenCells (bodyOf readsAfterRelease) keepsFrozen
      (fun _ => "Shared") (fun _ => "u64") = true := by decide +kernel
  refine HandleOrigin.entry_objects (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64")
    (checked_start check (one_walk rfl)).2.2 (EntryCreationTypes.canonical ?_) ?_ ?_
  · intro i x get
    cases i with
    | zero => rfl
    | succ => cases get
  · intro x v mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    rfl
  · intro b found
    cases found
    rfl

theorem keepsFrozen_not_shared_at_reference :
    ¬ ∀ (x : String) (h : Held), (x, h) ∈ keepsFrozen.args → h.targets.isSome = true →
      ∀ (i : Nat) (obj : StartObject), keepsFrozen.objects[i]? = some obj → obj.kind = .shared := by
  intro all
  have kind := all "r" (.ref frozenValue) List.mem_cons_self rfl 0
    ⟨.frozen, 2, OwnFixture.u 5, releaseWalk OwnFixture.cells "u64"⟩ rfl
  cases kind

-- The entry copy has a generated name. It inherits the row use of r.
example : HandleKept keepsFrozen (startWrites (bodyOf readsAfterRelease) keepsFrozen) ([], 0) := by
  obtain ⟨y, t, param, _, _, kept⟩ := keepsFrozen_startFormed.frozen_source rfl (by decide +kernel)
    (x := entryName "r") (h := .ref frozenValue)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
      (p := frozenValue) (.inl List.mem_cons_self)
      (o := ([], 0)) rfl
  change (y, t, BindMode.ref) ∈ [("r", "u64", BindMode.ref), ("h", "Shared", BindMode.own)] at param
  rcases List.mem_cons.mp param with eq | rest
  · obtain rfl := (Prod.mk.inj eq).1
    exact kept
  · cases (Prod.mk.inj (List.mem_singleton.mp rest)).2

-- Only q is written. Initial formation of the copy requires no protection
-- against that write, which covers the caller's sole handle.
private def writeOnly := { bodyOf readsAfterStore with row := [OwnFixture.rowWrites "q"] }

example : HandleKept (lendsBoth []) [] ([], 0) ∧ lent "k" ∈ startWrites writeOnly (lendsBoth []) := by
  have formed : StartFormed OwnFixture.EntryStartTesting.frozenCells (some writeOnly) (lendsBoth []) :=
    startFormed_of_check (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64")
      (by decide +kernel) (one_walk rfl)
  obtain ⟨y, t, param, which, _, kept⟩ := formed.frozen_source rfl (by decide +kernel)
    (x := entryName "r") (h := .ref frozenValue)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
      (p := frozenValue) (.inl List.mem_cons_self)
      (o := ([], 0)) rfl
  refine ⟨?_, by decide +kernel⟩
  rcases List.mem_cons.mp param with eq | rest
  · obtain rfl := (Prod.mk.inj eq).1
    exact kept
  · obtain rfl := (Prod.mk.inj (List.mem_singleton.mp rest)).1
    exact absurd which (by decide +kernel)

namespace InitialObjects

private def frozen := Ty.prelude "Frozen" [.u64]
private def decision := Ty.prelude "DecisionState" []

/-- A word handle names a word object. A host handle has an opaque
representation. Neither is a handle to a shared object, although SHARE-1
excludes both types from frozen contents. -/
def retainedPart (word : Bool) : Ty :=
  if word then .prelude "DecisionCell" [] else hosted "std::process::MemoryMeter"

def partStart (tc : TypeCells Ty) (word : Bool) : EntryStart :=
  let cell : StartObject := ⟨.word, 1, .agg false 0 .nil, releaseWalk tc decision⟩
  let value := if word then Owned.handle ([], 1) else .agg false 0 .nil
  let outer : StartObject := ⟨.frozen, 1, value, releaseWalk tc (retainedPart word)⟩
  { caller := [("k", .handle ([], 0))]
    objects := if word then [outer, cell] else [outer] }

private def withPart := partStart actual

theorem retainedPartTyped (word : Bool) :
    let input := withPart word
    let ct := fun _ : String => Ty.prelude "Frozen" [retainedPart word]
    let ot := fun i : Nat => if i = 0 then retainedPart word else decision
    input.Formed ∧ FrozenKept ({} : Body Ty) input ∧ StartTyped actual (some {}) [] input ct ot := by
  apply checked_start
  · cases word <;> decide +kernel
  · intro i x get
    match i with
    | 0 | 1 => cases word <;> cases get <;> rfl
    | _ + 2 => cases word <;> cases get

theorem partContents (tc : TypeCells Ty) (word : Bool) : HandleOrigin.FrozenContents (partStart tc word) := by
  intro i x get kind o mem j y eq found
  match i with
  | 0 =>
    cases word with
    | false => cases get; cases mem
    | true =>
      cases get
      change o ∈ [(([], 1) : ObjId)] at mem
      have id : (1 : Nat) = j := (Prod.mk.inj ((List.mem_singleton.mp mem).symm.trans eq)).2
      cases id
      cases found
      intro shared
      cases shared
  | 1 => cases word <;> cases get <;> cases kind
  | _ + 2 => cases word <;> cases get

theorem retainedPartContents (word : Bool) : HandleOrigin.FrozenContents (withPart word) :=
  partContents actual word

private def nodes (P : Type) (ot : Nat → Ty) : NodeMap P Ty where
  node := fun _ => none
  caller := fun x => if x == "k" then some frozen else none
  object := fun i => some (ot i)

private theorem supplied {C P : Type} [Code C P] (c : C) (s : EntryStart) (b : Body Ty) (ot : Nat → Ty)
    (check : startCheck actual b s (fun _ => frozen) ot = true)
    (walks : ∀ i x, s.objects[i]? = some x → x.walk = releaseWalk actual (ot i))
    (caller : s.caller = [("k", .handle ([], 0))])
    (names : s.args.map Prod.fst = b.boundNames) :
    EntryObjects (P := P) (⟨c, s, (checked_start check walks).1⟩ : Started C) actual [b] (nodes P ot) := by
  refine HandleOrigin.entry_objects (callerTy := fun _ => frozen) (objectTy := ot)
    (checked_start check walks).2.2 (EntryCreationTypes.canonical (fun _ _ _ => rfl)) ?_ ?_
  · intro x v mem
    change (x, v) ∈ s.caller at mem
    rw [caller] at mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    rfl
  · intro b' found
    cases found
    exact names

private theorem scalarCheck :
    startCheck actual {} (retained false) (fun _ => frozen) (fun _ => .u64) = true := by decide +kernel

private theorem scalarWalk (i : Nat) (x : StartObject) (get : (retained false).objects[i]? = some x) :
    x.walk = releaseWalk actual Ty.u64 := by
  cases i with
  | zero => cases get; rfl
  | succ => cases get

/-- With no shared root, StatesMeet adds no constraint to the joint
typing. Use the actual body and constants, including unused constants. -/
private theorem unsharedStart {input : EntryStart} {ct : String → Ty} {ot : Nat → Ty}
    (formed : input.Formed) (typed : StartTyped actual (some {}) [] input ct ot)
    (kinds : ∀ (i : Nat) (x : StartObject), input.objects[i]? = some x → x.kind ≠ .shared)
    (b : Body Ty) (params : b.params = []) (constants : List (String × Ty × Owned))
    {σ : StateSetting} (ownType : σ.Ty → Option Ty) (history : σ.History) (store : Store) :
    StartFormed actual (some b) input (StatesMeet (σ := σ) ownType history store input) constants where
  formed := formed
  kept := by
    intro other eq x t h mem
    cases eq
    simp [params] at mem
  typed := by
    refine ⟨ct, ot, ⟨typed.objects, typed.caller, ?_, ?_⟩, ?_⟩
    · intro other eq x t mem
      cases eq
      simp [params] at mem
    · intro other eq x t mem
      cases eq
      simp [params] at mem
    · intro i x get shared
      exact absurd shared (kinds i x get)

/-- A retained scalar, a word handle and an opaque host handle all pass
the startup typing and shared-state obligations of a nullary entry. -/
theorem retainedStarts (b : Body Ty) (params : b.params = [])
    (constants : List (String × Ty × Owned)) {σ : StateSetting}
    (ownType : σ.Ty → Option Ty) (history : σ.History) (store : Store) :
    let accepts := fun input => StartFormed actual (some b) input
      (StatesMeet (σ := σ) ownType history store input) constants
    accepts (retained false) ∧ ∀ word, accepts (withPart word) := by
  constructor
  · obtain ⟨formed, _, typed⟩ := checked_start scalarCheck scalarWalk
    refine unsharedStart (σ := σ) formed typed ?_ b params constants ownType history store
    intro i x get
    cases i <;> cases get
    decide
  · intro word
    obtain ⟨formed, _, typed⟩ := retainedPartTyped word
    refine unsharedStart (σ := σ) formed typed ?_ b params constants ownType history store
    intro i x get
    match i with
    | 0 | 1 => cases word <;> cases get <;> decide
    | _ + 2 => cases word <;> cases get

#print axioms retainedStarts

theorem scalar {C P : Type} [Code C P] (c : C) :
    EntryObjects (P := P) (⟨c, retained false, (checked_start scalarCheck scalarWalk).1⟩ : Started C)
      actual [{}] (nodes P (fun _ => .u64)) :=
  supplied c _ _ _ scalarCheck scalarWalk rfl rfl

theorem scalar_realized {C P : Type} [Code C P] (c : C) :
    EntryRealized (P := P) (⟨c, retained false, (checked_start scalarCheck scalarWalk).1⟩ : Started C)
      actual [{}] (nodes P (fun _ => .u64)) where
  toEntryObjects := scalar c
  stack _ _ mem := by cases mem
  typed x t decl := by
    change (if x == "k" then some frozen else none) = some t at decl
    split at decl
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact ⟨_, List.mem_cons_self⟩
    · cases decl
  caller x v mem := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact ⟨frozen, rfl, by decide +kernel⟩
  named x v mem := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    decide +kernel
  args b found := by
    change some ({} : Body Ty) = some b at found
    cases found
    refine ⟨rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
    · intro _ _ mem; cases mem
    · intro _ _ mem; cases mem
    · intro _ _ mem; cases mem
    · intro _ _ mem; cases mem
    · intro _ _ mem; cases mem
    · rintro _ ⟨_, mem, _⟩; cases mem
    · intro _ mem; cases mem
    · intro _ mem; cases mem

example {C P : Type} [Code C P] (c : C) :
    (storeHandles (Machine.start (⟨c, retained false, (checked_start scalarCheck scalarWalk).1⟩ :
      Started C) : Machine P).store).count ([], 0) = 1 := by
  rw [Machine.start_handles]
  rfl

-- Both the caller and a shared state retain the frozen scalar. The entry
-- owns the shared handle and an independent decision cell.
private def types : Nat → Ty
  | 0 => .u64
  | 1 => frozen
  | _ => decision

private def mixed : EntryStart where
  caller := [("k", .handle ([], 0))]
  objects := [⟨.frozen, 2, .int 64 false 7, releaseWalk actual .u64⟩,
    ⟨.shared, 1, .handle ([], 0), releaseWalk actual frozen⟩,
    ⟨.word, 1, .agg false 0 .nil, releaseWalk actual decision⟩]
  args := [("s", .owned (.handle ([], 1))), ("d", .owned (.handle ([], 2)))]

private def body : Body Ty :=
  { params := [("s", .prelude "Shared" [frozen], .own), ("d", .prelude "DecisionCell" [], .own)] }

private theorem mixedCheck : startCheck actual body mixed (fun _ => frozen) types = true := by decide +kernel

private theorem walks (i : Nat) (x : StartObject) (get : mixed.objects[i]? = some x) :
    x.walk = releaseWalk actual (types i) := by
  match i with
  | 0 | 1 | 2 => cases get; rfl
  | _ + 3 => cases get

example {C P : Type} [Code C P] (c : C) :
    EntryObjects (P := P) (⟨c, mixed, (checked_start mixedCheck walks).1⟩ : Started C) actual [body] (nodes P types) :=
  supplied c _ _ _ mixedCheck walks rfl rfl

private theorem mixed_creations : mixed.creations (some ∘ types) =
    [(([], 0), .frozen, Ty.u64), (([], 1), .shared, frozen), (([], 2), .word, decision)] := by rfl

example : mixed.creations (fun i => if i == 1 then none else some (types i)) =
    [(([], 0), .frozen, Ty.u64), (([], 2), .word, decision)] := by rfl

example : ¬ mixed.Created (some ∘ types) ([], 2) (.shared, decision) := by
  rw [← EntryStart.mem_creations, mixed_creations]
  simp

example : ¬ mixed.Created (some ∘ types) ([], 0) (.frozen, Ty.u8) := by
  rw [← EntryStart.mem_creations, mixed_creations]
  simp [Ty.u8, Ty.u64]

example : ¬ mixed.Created (some ∘ types) ([], 3) (.word, decision) := by
  rw [← EntryStart.mem_creations, mixed_creations]
  simp

example : ¬ mixed.Created (some ∘ types) ([1], 0) (.frozen, Ty.u64) := by
  rw [← EntryStart.mem_creations, mixed_creations]
  simp

-- The caller still has a valid frozen handle to object zero, but the
-- handle in object one now claims the same object is shared.
#guard !startCheck actual
  { body with params := [("s", .prelude "Shared" [handle], .own), ("d", .prelude "DecisionCell" [], .own)] }
  mixed (fun _ => frozen) (fun i => if i == 1 then handle else types i)

end InitialObjects

/-- Apply the definitions field at the very first ready point of an
activation. No return, later step or execution-wide progress is needed. -/
theorem stuck_entry {R : Reader} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {input : EntryStart} {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (running : RunningFrom (R.code src) env (R.startOf src input) m s st f)
    (entry : (R.layout src).entry fn = some f.point)
    (mark : (R.layout src).supplied f.point = some fn)
    (decl : R.declaration src fn = some (sig, ty, written))
    (meets : EntryMeets (R.setting src) sig
      (arrivalRead (R.setting src) (R.history src) referentBinding none s f m))
    (stuck : stepStrand (R.code src) env m s = .stop (.stuck whyUnlinked)) :
    ¬ R.TrustedBase permits src env input := by
  intro base
  exact (base.definitions m m s s st st f f fn sig ty written running entry mark
    (.refl m) running (Invocation.refl running) mark decl meets).1 whyUnlinked stuck

private def walk {C P : Type} [Code C P] (c : C) (env : Env) (start : Machine P) :
    Nat → { m : Machine P // Reaches c env start m } → List { m : Machine P // Reaches c env start m }
  | 0, m => [m]
  | n + 1, m =>
    let next := m.val.strands.findSome? fun (st : Strand P) =>
      match step : stepAt c env m.val (.strand st.id) with
      | some u => some (⟨u, m.property.tail (s := .strand st.id) step⟩ :
          { m : Machine P // Reaches c env start m })
      | none => none
    m :: match next with
      | none => []
      | some u => walk c env start n u

private def traceFrom {C P : Type} [Code C P] (c : C) (env : Env) (input : EntryStart) :
    List (Machine P) :=
  let start := startWith c input
  (walk c env start 64 ⟨start, .refl _⟩).map Subtype.val

private def nullary : SuppliedCallStates.Prog :=
  { what := "leave the caller untouched", env := ends 0 0
    text := FirstCaseCorners.textOf (mainOf [exits "0_u8"]) }

private theorem hiddenFormed (b : Body Ty) (params : b.params = [])
    (constants : List (String × Ty × Owned)) (h : nullary.setting.History) (store : Store) :
    StartFormed actual (some b) (retained true)
      (StatesMeet (σ := nullary.setting) MT.ownedTy? h store (retained true)) constants := by
  apply hiddenStart b params (constants := constants)
  intro i x get kind ty eq
  match i with
  | 0 =>
    cases get
    change MT.ownedTy? ty = some Ty.u64 at eq
    cases ty with
    | owned t =>
      change some t = some Ty.u64 at eq
      cases eq
      refine ⟨by decide +kernel, ?_⟩
      intro c mem
      change c ∈ [] at mem
      cases mem
    | ref | unread => cases eq
  | 1 => cases get; cases kind
  | _ + 2 => cases get

/-- Fix the nullary program and its constants. Each case uses its own
initial store and trace. The same signature admits both storage typings,
but the frozen content test distinguishes them. -/
private theorem retainedPair (b : Body Ty) (params : b.params = [])
    (constants : List (String × Ty × Owned)) (history : Bool → nullary.setting.History)
    (store : Bool → Store) :
    (∀ hidden, StartFormed actual (some b) (retained hidden)
      (StatesMeet (σ := nullary.setting) MT.ownedTy? (history hidden) (store hidden) (retained hidden))
      constants) ∧
    (∀ hidden, HandleOrigin.FrozenContents (retained hidden) ↔ hidden = false) := by
  constructor
  · intro hidden
    cases hidden
    · exact (InitialObjects.retainedStarts b params constants (σ := nullary.setting)
        MT.ownedTy? (history false) (store false)).1
    · exact hiddenFormed b params constants (history true) (store true)
  · intro hidden
    cases hidden
    · exact ⟨fun _ => rfl, fun _ => scalarContents⟩
    · exact ⟨fun h => (hiddenContents h).elim, fun h => by cases h⟩

#print axioms retainedPair

private def sourceEntry (p : SuppliedCallStates.Prog) (l : Linked) (input : EntryStart)
    (m : Machine SourcePt) : Bool := Id.run do
  let some (ps, contract, _) := p.written l.src "main" | return false
  let sig : EntrySig p.setting := { fn := "main", params := ps, contract, ctx := {} }
  let some st := m.strand? [] | return false
  let some f := st.frames.head? | return false
  let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none [] f m
  return f.point == l.src.entryPt && SafetyControls.meetsChecked sig input.args a &&
    SafetyControls.writesChecked sig a

namespace SelectorSlot

-- Address typing follows the element type even at an empty slot.
-- Keep the reference target and the selector address fixed.
private def slot := (lent "keys").below [Layout.slots, 0]
private def arg := Held.ref (lent "x") [slot]
private def body : Body Ty := { params := [("a", .u64, .ref)] }
private def ct (x : String) : Ty :=
  if x == "keys" then .prelude "Slots" [.prelude "KeySet"] else .u64

private def input (occupied : Bool) : EntryStart :=
  let key := Prelude.KeySet.owned { capacity := 4, bytes := 8, keys := [[1], []] }
  let slots := if occupied then OwnFixture.storage 1 1 0 [some key]
    else OwnFixture.storage 0 1 0 [none]
  { args := [("a", arg), (entryName "a", arg)]
    caller := [("x", OwnFixture.u 7), ("keys", slots)] }

private def source : SuppliedCallStates.Prog :=
  { what := "keep the selector fixed while changing slot occupancy"
    text := FirstCaseCorners.textOf ["fn main(a: &u64) -> result: unit pure {", "  return unit;", "}"]
    tys := [("a", .ref (.one .u64))] }

-- A local reading of the contract and row for the reference function.
#guard source.linked.any fun l => [false, true].all fun occupied =>
  let s := input occupied
  sourceEntry source l s (startWith (siteCodeOf ⟨l.src, l.prm⟩) s)

theorem formed (occupied : Bool) : StartFormed actual (some body) (input occupied) := by
  refine startFormed_of_check (callerTy := ct) (objectTy := fun _ => .unit)
    (by cases occupied <;> decide +kernel) ?_
  intro i obj get
  cases i <;> cases get

/-- Even after installing constants, neither the address nor comparison
with the empty row distinguishes the two starts. The occupied slot does. -/
theorem arrival (R : Reader) (src : SourceProgram) (occupied : Bool) :
    let s := input occupied
    let store := (R.startOf src s).store
    entryKeysApart store body s.act ∧
    ∀ x h, (x, h) ∈ s.args → ∀ q ∈ h.selectors, selectorBacked (store.get? q) = occupied := by
  intro s store
  constructor
  · rintro q ⟨p, param, h, lookup, sel⟩
    obtain rfl := List.mem_singleton.mp param
    have eq : some arg = some h := lookup
    obtain rfl := Option.some.inj eq
    obtain rfl := List.mem_singleton.mp sel
    exact ⟨rfl, by intro e mem; cases mem⟩
  · intro x h mem q sel
    have same : h = arg := by
      rcases List.mem_cons.mp mem with eq | tail
      · exact (Prod.mk.inj eq).2
      · exact (Prod.mk.inj (List.mem_singleton.mp tail)).2
    subst h
    obtain rfl := List.mem_singleton.mp sel
    cases occupied <;> rfl

end SelectorSlot

-- A linked execution checks the return and the unchanged storage.
-- It does not by itself certify the creation of a retained object.
private def inspectRetained (input : EntryStart) (index : Nat) (value : Owned) : Bool := Id.run do
  let some l := nullary.linked | return false
  let ms := traceFrom (siteCodeOf ⟨l.src, l.prm⟩) nullary.env input
  let some m := ms.head? | return false
  let some last := ms.getLast? | return false
  return sourceEntry nullary l input m && last.ended == some [.owned (Fixture.statusV 0)] &&
    hostCalls last.trace.toList == [("std::process::exit_status", [codeV 0])] &&
    last.store.get? ⟨.frozen ([], index), []⟩ == some (.owned value)

#guard inspectRetained (retained true) 1 (.handle ([], 0))
#guard inspectRetained (retained false) 0 (OwnFixture.u 7)
#guard inspectRetained (InitialObjects.withPart true) 0 (.handle ([], 1))
#guard inspectRetained (InitialObjects.withPart false) 0 (.agg false 0 .nil)

-- Check the balance on the linked nullary execution. The initial creation
-- contributes one handle, still held by the caller after the return.
private def scalarBalance : Bool := Id.run do
  let some l := nullary.linked | return false
  let input := retained false
  let ms := traceFrom (siteCodeOf ⟨l.src, l.prm⟩) nullary.env input
  let some first := ms.head? | return false
  let some last := ms.getLast? | return false
  let o : ObjId := ([], 0)
  return handlesGiven first.trace o == 1 && handlesEnded first.trace o == 0 &&
    storeHandles first.store == [o] && last.ended == some [.owned (Fixture.statusV 0)] &&
    handlesGiven last.trace o == 1 && handlesEnded last.trace o == 0 &&
    (stateHandles last.store).isEmpty && input.callerHandles last.store == [o] &&
    OwnFixture.endedOrKept last.trace last.store (last.objects.map Prod.fst) input

#guard scalarBalance

private def handleInput : EntryStart :=
  { args := [("h", .owned (.handle ([], 0)))]
    objects := [⟨.shared, 1, codeV 5, releaseWalk actual byte⟩] }

example : handleInput.Formed := formed_of_check (by decide +kernel)

private def test (direct : Bool) : SuppliedCallStates.Prog :=
  { what := "close the only handle", env := ends 0 5
    text := if direct then
      (startedClose.replace "main()" "main(h: Shared<u8>)").replace
        "  let h = shared_new::<u8>(value: 5_u8);\n" ""
      else startedClose
    picks := if direct then closePicks.drop 1 else closePicks
    tys := [("h", .owned (shared byte)), ("r", .owned (optional byte)), ("n", .owned byte), ("v", .owned byte)] }

private def givenBody : Body Ty :=
  { params := [("h", shared byte, .own)], results := [.named (.host "std::process::ExitStatus") [] [] []] }

example (h : (test true).setting.History) (store : Store) :
    StartFormed actual (some givenBody) handleInput
      (StatesMeet (σ := (test true).setting) MT.ownedTy? h store handleInput) := by
  refine startFormed_meets_of_check (callerTy := fun _ => .unit) (objectTy := fun _ => byte)
    (by decide +kernel) ?_ ?_
  · intro i x get
    cases i with
    | zero => cases get; rfl
    | succ => cases get
  intro i x get _ ty eq
  cases i with
  | succ => cases get
  | zero =>
    cases get
    change MT.ownedTy? ty = some byte at eq
    cases ty with
    | owned t =>
      change some t = some byte at eq
      cases eq
      refine ⟨by decide +kernel, ?_⟩
      intro c mem
      change c ∈ [] at mem
      cases mem
    | ref | unread => cases eq

private def meetsAt (p : SuppliedCallStates.Prog) (l : Linked) (name : String)
    (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Bool :=
  ((p.declared l.src name).any fun d =>
    let sig : EntrySig p.setting := { fn := name, params := d.ctx.params.map fun (x,t) => (x,t,false)
                                      contract := d.contract, ctx := d.ctx }
    let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none s f m
    let args := d.ctx.params.filterMap fun (x, _) => (m.store.get? (.binding f.act x)).map (x, ·)
    SafetyControls.meetsChecked sig args a)

/-- Read the first point with the same type information and linked
instances as the execution. No later source nodes are assumed. -/
private def firstPoint (p : SuppliedCallStates.Prog) (l : Linked) (sig : Body Ty) :=
  (l.src.fn? "main").any fun f =>
    let types : ReadBodies.BodyTypes Ty :=
      { binding := fun _ x => (p.tys.lookup x).bind ReadBodies.held
        place := fun _ q n => (p.placeTy (.node q.prod (q.kids.take (n + 1)))).bind ReadBodies.held
        atom := fun _ a => (p.atomTy a).bind ReadBodies.held
        expr := fun _ e => (p.exprTy l.prm l.src f e).bind ReadBodies.held
        field := fun _ _ => none
        variant := fun _ _ => none
        measure := ReadBodies.measureOf p.input }
    let sigs := l.code.definitions.map fun d =>
      (d.fn.name, ({ params := d.fn.boundary.bodyParams, results := d.fn.boundary.results } : Body Ty))
    let inp : ReadBodies.Inputs Ty :=
      { prm := l.prm, src := l.src, tc := actual, types := fun _ => some types, sigs := ("main", sig) :: sigs }
    let pt := l.src.entryPt
    match ReadBodies.readPoint inp f types (pt.pos, pt.phase) {} with
    | .ok m => m.done.length == 1
    | .error _ => false

/-- Number source statement positions for the entry control only.
The linked realization itself decides which points have no site. -/
private def sourceSites (src : Source) : Realization Ty SourcePt where
  site q := do
    let f ← src.fn? q.fn
    let (_, i) ← (bodyPositions f.body).zipIdx.find? fun x => x.1 == q.pos
    return (q.fn, i)
  entry n := (src.fn? n).map entryOf
  states _ _ := { tc := actual, pr := fun _ => false, resolve := fun _ => none, opened := [] }
  val _ _ _ := 0
  variantOf _ _ := none
  okTag := 0
  errTag := 1

private abbrev LP := CallPoint SourcePt
private abbrev LC := Started (LinkedCode SourcePt)

-- These linked calls have no overlap sites. Each supplied frame reads its own activation.
local instance : PointReading LP := .own _

/-- The fixture numbers main first, followed by the linked instances.
The phase and the table index are checked independently of the name. -/
private def turnMap (l : Linked) : NodeMap LP Ty where
  node
    | .source q => ((sourceSites l.src).site q).map fun x => (0, x.2)
    | _ => none
  supplied
    | .source _ => none
    | .enter i => l.code.definitions[i]?.map fun d =>
      let creation := d.selected.bind fun sel => do
        guard (sel.fn.name == "shared_new")
        let [param] := sel.fn.boundary.params | none
        return (sel.fn.name, param.type)
      ⟨i+1, i, true, creation⟩
    | .resume i => l.code.definitions[i]?.bind fun d =>
      d.after.map fun _ => ⟨i+1, i, false, none⟩

private def turnMatches (l : Linked) (pt : LP) (a : SuppliedPoint Ty) : Bool := Id.run do
  let r := l.code.realization (sourceSites l.src) fun _ _ _ => 0
  let i := a.instanceIndex
  let some d := l.code.definitions[i]? | return false
  let some sel := d.selected | return false
  let expected : LP := if a.entry then .enter i else .resume i
  return pt == expected && a.fn == i+1 && d.entry == .enter i &&
    d.fn.name == s!"{sel.fn.name}#{i}" && !d.fn.host && d.fn.body.isNone &&
    r.site pt == none && r.supplied pt == some d.fn.name &&
    r.entry d.fn.name == some d.entry && (a.entry || d.after.isSome)

private def privateEnd : Control LP → Bool
  | .create .. | .close .. | .ret _ => true
  | _ => false

private theorem privateEnd_spec {ctl : Control LP} (ok : privateEnd ctl = true) :
    (ownedByNoKind ctl ∨ ∃ values, ctl = .ret values) ∧
    ∀ ms cells next, ctl ≠ .overlap ms cells next := by
  cases ctl with
  | create | close => exact ⟨.inl trivial, fun _ _ _ eq => by cases eq⟩
  | ret values => exact ⟨.inr ⟨values, rfl⟩, fun _ _ _ eq => by cases eq⟩
  | _ => cases ok

/-- Check the member simulation at this row, independently of the
declaration lookup. A fabricated source node must invalidate the witness. -/
private def readyTurn (R : Realized LC LP Ty) (m : Machine LP) (st : Strand LP) (f : Frame LP) :
    Option { pt : LP // pt = f.point ∧ InOrder.SuppliedTurn R m st f } := do
  guard (pointsStayB f (R.result m st f) && joinsTakeUnboundStarts m f (R.result m st f))
  if absent : R.nodeOf f.point = none then
    match marked : R.nodeOf.supplied f.point, ran : R.result m st f with
    | some a, .ok _ _ ctl =>
      if ok : privateEnd ctl = true then
        some ⟨f.point, rfl, absent, ⟨a, marked⟩, rfl, by
          intro store events control same
          rw [ran] at same
          cases same
          exact privateEnd_spec ok⟩
      else none
    | _, _ => none
  else none

/-- The declared row as the ownership proof reads it. That proof has no
window parts, so an entry for a part covers the whole parameter. A path this
does not read gives no declaration. -/
private def declaredRow (row : EffRow) : Option (List RowEntry) :=
  row.mapM fun e =>
    let cat : RowCat := if e.cat == .writes then .writes else .reads
    match e.steps with
    | [] | [.part _] => some ⟨cat, ⟨e.root, []⟩⟩
    | [.measure "len"] => some ⟨cat, ⟨e.root, [.measure Layout.len]⟩⟩
    | _ => none

/-- Main, then the declaration of each linked instance, numbered as `turnMap`
numbers them. No library row reads main's body. -/
private def declarations (l : Linked) : Option (OwnProgram Ty) := do
  let supplied ← l.code.definitions.mapM fun d => do
    let row ← declaredRow d.fn.boundary.row
    return ({ params := d.fn.boundary.bodyParams, results := d.fn.boundary.results, row } : Body Ty)
  return {} :: supplied

private def returnsFit (b : Body Ty) : Control LP → Bool
  | .ret values => values.length == b.results.length &&
      (values.zip b.results).all fun x => fitsTy actual x.2 x.1
  | _ => true

private def takesInput : Control LP → Bool
  | .input .. => true
  | _ => false

/-- A proof that this row of the execution is a library row of the ownership
proof, with its declaration. None of these executions reads an input. -/
private def suppliedRow? (R : SeqRun LC LP Ty) (cells : R.tc = actual) (m : Machine LP) (st : Strand LP)
    (f : Frame LP) : Option (PLift (R.SuppliedRow m st f)) :=
  match marked : R.nodeOf.supplied f.point, ran : R.result m st f with
  | some a, .ok store evs ctl =>
    match body : R.prog[a.fn]? with
    | some b =>
      if absent : R.nodeOf f.point = none then
        if row : suppliedRowOk f.act evs ctl = true then
          if input : takesInput ctl = false then
            if stays : (ctl.continuations.all fun n => (R.nodeOf n).isNone &&
                R.nodeOf.functionAt n == R.nodeOf.functionAt f.point) = true then
              if returns : returnsFit b ctl = true then
                if writes : (RowEvent.accesses evs).all
                    (suppliedWriteOk f.act m.store (writeEntryPlaces m.store b f.act)) = true then
                  have named : R.nodeOf.functionAt f.point = some a.fn := by
                    simp only [NodeMap.functionAt, absent, marked, Option.map_some]
                  some ⟨{
                    absent
                    marked := ⟨a, marked, by rw [body]; rfl⟩
                    row := by
                      intro s e c same
                      rw [ran] at same
                      cases same
                      exact row
                    input := by
                      intro s e d n same
                      rw [ran] at same
                      cases same
                      exact absurd input (by simp [takesInput])
                    stays := by
                      intro s e c same n mem
                      rw [ran] at same
                      cases same
                      have one := List.all_eq_true.mp stays n mem
                      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at one
                      exact one
                    returns := by
                      intro s e vs same fn b' at_ body'
                      rw [ran] at same
                      cases same
                      rw [named] at at_
                      cases at_
                      rw [body] at body'
                      cases body'
                      simp only [returnsFit, Bool.and_eq_true, beq_iff_eq] at returns
                      rw [cells]
                      exact ⟨returns.1, List.all_eq_true.mp returns.2⟩
                    writes := by
                      intro s e c same fn b' at_ body'
                      rw [ran] at same
                      cases same
                      rw [named] at at_
                      cases at_
                      rw [body] at body'
                      cases body'
                      exact writes }⟩
                else none
              else none
            else none
          else none
        else none
      else none
    | none => none
  | _, _ => none

private def reading (c : LC) (env : Env) (prog : OwnProgram Ty) (nodes : NodeMap LP Ty) :
    Realized LC LP Ty :=
  ⟨c, env, actual, fun _ _ _ => false, prog, nodes, fun _ _ _ => 0⟩

/-- The library row judged with these declarations and marks. The machine,
the references passed and the row itself do not depend on them. -/
private def acceptsRow (R : Realized LC LP Ty) (prog : OwnProgram Ty) (nodes : NodeMap LP Ty)
    (m : Machine LP) (st : Strand LP) (f : Frame LP) : Bool :=
  (suppliedRow? (reading R.code R.env prog nodes).run rfl m st f).isSome

/-- The write condition also refuses another activation's binding, and a
write that replaces a reference another root holds, even at a declared
place. -/
private def writesRefused (m : Machine LP) (f : Frame LP) : Bool :=
  let other : Place := .binding (f.act.1, f.act.2 + 1) "x"
  let write : Access := { kind := .write, place := other }
  let holding := m.store.setRoot other.root (some (.ref other))
  let empty := m.store.setRoot other.root none
  !suppliedWriteOk f.act empty [] write &&
    suppliedWriteOk f.act empty [other] write &&
    !suppliedWriteOk f.act holding [other] write

/-- The row is refused once its declaration only reads what it wrote. The
frame still holds the same references. -/
private def writesDeclared (R : Realized LC LP Ty) (m : Machine LP) (st : Strand LP) (f : Frame LP) : Bool :=
  acceptsRow R R.prog R.nodeOf m st f &&
    !acceptsRow R (R.prog.map fun b => { b with row := b.row.map fun e => { e with cat := .reads } })
      R.nodeOf m st f

/-- The row meets every condition of `SeqRun.SuppliedRow`. A mark that names
no declaration, a continuation marked with another function, and a return
with too few values or values of another type do not. Neither does a record
that installs a reference, a call, or a place of another activation. -/
private def privateRow (R : Realized LC LP Ty) (m : Machine LP) (st : Strand LP) (f : Frame LP) : Bool :=
  match R.result m st f with
  | .ok _ evs ctl =>
    let other : ActId := (f.act.1, f.act.2 + 1)
    let marks (change : SuppliedPoint Ty → SuppliedPoint Ty) : NodeMap LP Ty :=
      { R.nodeOf with supplied := fun p => (R.nodeOf.supplied p).map change }
    let results (change : List Ty → List Ty) : OwnProgram Ty :=
      R.prog.map fun b => { b with results := change b.results }
    let returned := match ctl with | .ret _ => true | _ => false
    acceptsRow R R.prog R.nodeOf m st f &&
      !acceptsRow R R.prog (marks fun a => { a with fn := R.prog.length }) m st f &&
      (ctl.continuations.isEmpty ||
        !acceptsRow R R.prog (marks fun a => if a.entry then a else { a with fn := a.fn + 1 }) m st f) &&
      (!returned || (!acceptsRow R (results fun ts => byte :: ts) R.nodeOf m st f &&
        !acceptsRow R (results fun ts => ts.map fun _ => byte) R.nodeOf m st f)) &&
      writesRefused m f &&
      !suppliedRowOk f.act (.refBind (.binding f.act "x") [] ⟨none, []⟩ :: evs) ctl &&
      !suppliedRowOk f.act evs (.call f.point [] [] f.point) &&
      ((ctl.pendingDest ++ ctl.closedPlaces).isEmpty || !suppliedRowOk other evs ctl)
  | _ => false

private def linkedTurns (p : SuppliedCallStates.Prog) (expected : List LP)
    (edges : Linked → List (Machine SourcePt) → Bool) (writers : List LP := []) : Bool := Id.run do
  let some l := p.linked | return false
  let c : LC := ⟨l.code, {}, formed_of_check (by decide +kernel)⟩
  let start : Machine LP := Machine.start c
  let ms := walk c p.env start 64 ⟨start, .refl _⟩
  let some prog := declarations l | return false
  let R := reading c p.env prog (turnMap l)
  let fake := { R with nodeOf := { R.nodeOf with node := fun _ => some (0, 0) } }
  let frames := ms.flatMap fun u => (readyOf u.val).filterMap fun (s,f) =>
    match f.point with
    | .source _ => none
    | _ => some (u.val, s, f)
  -- Include suspended frames, especially the close receiver during cleanup.
  let mapped := ms.all fun u => u.val.strands.all fun st => st.frames.all fun f =>
    linkedAt (pointOf f.point) == f.point &&
    match f.point with
    | .source _ => (R.nodeOf.supplied f.point).isNone
    | _ => (R.nodeOf.supplied f.point).any fun a =>
      turnMatches l f.point a &&
      R.nodeOf.entryFunction f.point == (if a.entry then some a.fn else none) &&
      (p.picks[a.instanceIndex]?).any fun (name, _, _) =>
        (l.code.definitions[a.instanceIndex]?).any fun d =>
          d.fn.name == s!"{name}#{a.instanceIndex}"
  let projected := ms.map fun u => machineOf u.val
  return mapped && edges l projected && !edges l projected.reverse &&
    expected.all (fun pt => frames.any fun (_,_,f) => f.point == pt) &&
    writers.all (fun pt => frames.any fun (m,s,f) =>
      f.point == pt && (m.strand? s).any fun st => writesDeclared R m st f) &&
    frames.all fun (m,s,f) =>
      (m.strand? s).any fun st => ((turnMap l).supplied f.point).any fun a =>
        turnMatches l f.point a &&
        !turnMatches l f.point { a with entry := !a.entry } &&
        !turnMatches l f.point { a with fn := 0 } &&
        !turnMatches l f.point { a with instanceIndex := a.instanceIndex + 1 } &&
        (readyTurn R m st f).isSome && (readyTurn fake m st f).isNone && privateRow R m st f

#guard linkedTurns (placing 1) [.enter 0, .enter 1]
  (_root_.SuppliedWaiting.windowEditAt (placing 1) none) (writers := [.enter 1])
#guard linkedTurns (test false) [.enter 0, .resume 0, .enter 1, .resume 1]
  (fun l ms => _root_.SuppliedWaiting.closeTraceAt (test false) l ms == some true)

#print axioms Kernel.RunsAgree.supplied_start

private def Conflict (c : LC) (env : Env) (r : Realization Ty LP) : Prop :=
  ∀ (vm : ViewMap) (nodes : NodeMap LP Ty) val pr bodies,
    RunsAgree vm nodes r val → ¬ RealizesRest c env actual pr bodies nodes val

/-- Keep a proof with every observed site-less running point. The frame
and the reachability proof both belong to the unprojected linked run. -/
private def conflictAt (c : LC) (env : Env) (r : Realization Ty LP)
    (m : { m : Machine LP // Reaches c env (Machine.start c) m }) (s : StrandId) :
    Option { pt : LP // r.site pt = none ∧ Conflict c env r } := do
  if ended : m.val.ended = none then
    match get : m.val.strand? s with
    | none => none
    | some st =>
      match pending : st.pending, mode : st.mode, frames : st.frames with
      | [], .run, f :: rest =>
        if missing : r.site f.point = none ∧ (m.val.members.all fun x => !x.2.taken) = true then
          have running : RunningFrame c env m.val s st f :=
            ⟨m.property, ended, get, pending, mode, rest, frames⟩
          some ⟨f.point, missing.1, by
            intro vm nodes val pr bodies agree real
            obtain ⟨_, _, _, _, steps, _⟩ := real
            have untaken : NoneTaken m.val := by
              intro x hx
              simpa using List.all_eq_true.mp missing.2 x hx
            rcases (steps m.val untaken s st f rest running frames).2 with
              ⟨i, j, node, _⟩ | ⟨_, _, _, ends⟩
            · have site := agree.site _ i j node
              rw [missing.1] at site
              cases site
            · exact (MemberControl.handover ends).2.2.1 rfl⟩
        else none
      | _, _, _ => none
  else none

private def frameChecks (l : Linked) (env : Env) (input : EntryStart) (formed : input.Formed)
    (direct : Bool) : Bool :=
  let c : LC := ⟨l.code, input, formed⟩
  let r := l.code.realization (sourceSites l.src) fun _ _ _ => 0
  let m : Machine LP := Machine.start c
  let ms := walk c env m 64 ⟨m, .refl _⟩
  let hits := ms.flatMap fun u => (readyOf u.val).filterMap fun (s, _) =>
    (conflictAt c env r u s).bind fun pt => r.supplied pt.val
  (readyOf m).any (fun (s,f) => s.isEmpty && f.point == Code.entry c &&
    r.site f.point == some ("main", 0) && (conflictAt c env r ⟨m, .refl _⟩ s).isNone) &&
    hits.head? == some (if direct then "shared_close#0" else "shared_new#0") &&
    hits.contains (if direct then "shared_close#0" else "shared_close#1")

/-- Witness the successful private creation before checking the ownership
reading. The creator is not the source frame that invoked shared_new. -/
private def sharedBirthAt (candidate : LP) (instanceName := "shared_new#0") (expected := byte) (argument := codeV 5)
    (missing := false) (op := "shared_new") : Option Bool := do
  let p := test false
  let l ← p.linked
  let c : LC := ⟨l.code, {}, formed_of_check (by decide +kernel)⟩
  let r := l.code.realization (sourceSites l.src) fun _ _ _ => 0
  let start : Machine LP := Machine.start c
  -- The linked marks, with the constructor under test in place of its name.
  let points := turnMap l
  let points := { points with supplied := fun pt => (points.supplied pt).map fun a =>
    { a with creation := a.creation.map fun x => (op, x.2) } }
  (walk c p.env start 64 ⟨start, .refl _⟩).findSome? fun u => do
    let m := u.val
    let st ← m.strand? []
    let f ← st.frames.head?
    guard (f.point == .enter 0 && r.site f.point == none &&
      r.supplied f.point == some instanceName)
    let arg := (Place.binding f.act "value").redirectBy st.reach.redirect
    guard (m.store.get? arg == some (.owned argument))
    let .ok _ _ (.create .shared release v dest resume) :=
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] | none
    guard (v == codeV 5 && (release v).isEmpty && dest == resultPlace f.act)
    let defn ← l.code.definitions[0]?
    let sel ← defn.selected
    let [param] := sel.fn.boundary.params | none
    let arg := (Place.binding f.act param.name).redirectBy st.reach.redirect
    let emptied := m.store.setRoot arg.root none
    guard (param.type == byte && m.store.get? arg == some (.owned v) &&
      holdsFitExcept actual m.store param.type arg [] && fitsTy actual param.type v &&
      !holdsFitExcept actual emptied param.type arg [] &&
      !holdsFitExcept actual m.store (shared byte) arg [])
    let next ← stepBy c p.env m []
    let o := (f.origin, (m.counts f.origin).creations)
    guard (m.obj? o).isNone
    let obj ← next.obj? o
    let .shared := obj.kind | none
    guard (next.store.root? (.state o) == some (.owned v))
    let resumed ← next.strand? []
    let top ← resumed.frames.head?
    guard (resume == .resume 0 && top.point == resume && top.act == f.act)
    let .ok _ _ (.ret [.handle returned]) :=
      execRow resumed.reach (Code.rowAt c top.point top.act) next.store [] | none
    guard (returned == o)
    -- Replay the same creation without its argument. Any successor fails
    -- this control, even if it contains the wrong object or handle.
    if missing then
      let input := { m with store := m.store.setRoot arg.root none }
      return (stepBy c p.env input []).isNone
    return strandCreation c [] points m st == some (o, expected) &&
      r.supplied candidate == some "shared_new#0" && candidate == resume && candidate != f.point &&
      points.creationResume 0 f.point candidate &&
      (InOrder.nodes points).creationResume 0 (.own f.point) (.own candidate)

private def sharedBirth := sharedBirthAt (.resume 0) (missing := false)

#guard sharedBirth.isSome
#guard sharedBirth == some true
#guard sharedBirthAt (.resume 1) == some false
#guard sharedBirthAt (.enter 0) == some false
#guard (sharedBirthAt (.resume 0) (instanceName := "shared_new#1")).isNone
#guard sharedBirthAt (.resume 0) (expected := Ty.u64) == some false
#guard (sharedBirthAt (.resume 0) (argument := codeV 6)).isNone
#guard sharedBirthAt (.resume 0) (missing := true) == some true
#guard sharedBirthAt (.resume 0) (op := "frozen_new") == some false
#guard sharedBirthAt (.resume 0) (op := "decision_cell_new") == some false

/-- Stop both children at the same linked constructor before either creates.
Appendix B gives each object its own argument in either order [EXEC-2]. -/
private def concurrentBirths : Option Bool := do
  let text := FirstCaseCorners.textOf ([
    "fn make(n: u8) -> r: unit pure waits {",
    "  let h = shared_new::<u8>(value: n);", "  return unit;", "}", ""] ++
    mainOf ["  spawn make(n: 5_u8);", "  spawn make(n: 6_u8);", exits "0_u8"] " waits")
  let env := ends 0 0
  let l ← link text [("shared_new", [byte], [])] [] env
  let c : LC := ⟨l.code, {}, formed_of_check (by decide +kernel)⟩
  let points : NodeMap LP Ty :=
    { node := fun _ => none
      supplied := fun | .enter 0 => some ⟨1, 0, true, some ("shared_new", byte)⟩ | _ => none }
  let advance := fun (m : Machine LP) (s : StrandId) (ready : Machine LP → Bool) =>
    (List.range 16).foldlM (fun u _ => if ready u then some u else stepBy c env u s) m
  let waiting := fun (s : StrandId) (m : Machine LP) =>
    (m.strand? s).any fun st => (st.frames.head?).any fun f => f.point == .enter 0
  let launched ← advance (Machine.start c) [] fun m => (m.strand? [1]).isSome
  let first ← advance launched [0] (waiting [0])
  let both ← advance first [1] (waiting [1])
  let create := fun (m : Machine LP) (s : StrandId) (v : Owned) => do
    let st ← m.strand? s
    let f ← st.frames.head?
    guard (waiting s m && strandCreation c [] points m st == some ((s, 0), byte))
    let arg := (Place.binding f.act "value").redirectBy st.reach.redirect
    guard (m.store.get? arg == some (.owned v) && (m.obj? (s, 0)).isNone)
    let after ← stepBy c env m s
    guard (after.store.get? (resultPlace f.act) == some (.owned (.handle (s, 0))))
    return after
  let forward ← create both [0] (codeV 5) >>= fun m => create m [1] (codeV 6)
  let backward ← create both [1] (codeV 6) >>= fun m => create m [0] (codeV 5)
  return [forward, backward].all fun m =>
    m.store.root? (.state ([0], 0)) == some (.owned (codeV 5)) &&
    m.store.root? (.state ([1], 0)) == some (.owned (codeV 6))

#guard concurrentBirths == some true

/-- Inspect each ready row of the definition on the linked code. Local
bindings cannot be PassedIn, and a close continues in the same instance. -/
private def definitionRows (l : Linked) (ms : List (Machine SourcePt)) (child : StrandId)
    (act : ActId) (fn : String) : Bool :=
  let layout := CalleeNames.layoutOf l
  ms.all fun m => (readyOf m).all fun (s,f) =>
    if s != child || f.act != act then true else
    layout.supplied f.point == some fn && layout.site f.point == none && !l.src.has f.point &&
    match rowOf l m s f with
    | some (.ok _ evs ctl) =>
      (RowEvent.accesses evs).all (fun a => match a.place.root with
        | .binding owner _ => owner == act
        | _ => false) &&
      match ctl with
      | .create .shared release v dest next => fn == "shared_new#0" && v == codeV 5 &&
        (release v).isEmpty && dest == resultPlace act && layout.supplied (LinkedPoints.pointOf next) == some fn
      | .close _ _ next => fn != "shared_new#0" && layout.supplied (LinkedPoints.pointOf next) == some fn
      | .ret rs => rs.length == 1
      | _ => false
    | _ => false

/-- Three consecutive machines on the creation schedule, before any
child starts. Inspect the linked points before projection to SourcePt. -/
private def creationReturn (l : Linked) (parent : StrandId) (act : ActId) (i : Nat)
    (window : List (Machine LP)) : Bool := Id.run do
  let [entry, resumed, returned] := window | return false
  let some d := l.code.definitions[i]? | return false
  let some initial := entry.strand? parent | return false
  let f :: caller :: _ := initial.frames | return false
  let some current := resumed.strand? parent | return false
  let g :: saved :: _ := current.frames | return false
  let some back := (returned.strand? parent).bind (·.frames.head?) | return false
  let .ok _ _ (.create .shared _ v dest next) :=
    execRow initial.reach (Code.rowAt l.code f.point f.act) entry.store [] | return false
  let .ok _ _ (.ret [result]) :=
    execRow current.reach (Code.rowAt l.code g.point g.act) resumed.store [] | return false
  let [target] := f.dests | return false
  return d.fn.name == "shared_new#0" && d.after.isSome &&
    f.point == .enter i && f.act == act && v == codeV 5 && dest == resultPlace act &&
    next == .resume i && g.point == next && g.act == act &&
    resumed.store.get? dest == some (.owned (.handle ([], 0))) && result == .handle ([], 0) &&
    saved.point == caller.point && saved.act == caller.act &&
    back.point == caller.point && back.act == caller.act && g.dests == [target] &&
    returned.store.get? target == some (.owned result)

/-- Check the first missing definition on the source machine, and the
same source linked with the actual supplied definitions. -/
private def inspectClose (direct : Bool) : Bool := Id.run do
  let p := test direct
  let some l := p.linked | return false
  let input := if direct then handleInput else {}
  have formed : input.Formed := by
    unfold input
    split <;> exact formed_of_check (by decide +kernel)
  let sig := if direct then givenBody else { givenBody with params := [] }
  unless firstPoint p l sig && frameChecks l p.env input formed direct do return false
  let c := siteCodeOf ⟨l.src, l.prm⟩
  let layout := CalleeNames.layoutOf l
  let bare := traceFrom c p.env input
  unless bare.head?.any (sourceEntry p l input) do return false
  let machines := traceFrom l.code p.env input
  let linked := machines.map machineOf
  if !direct then
    let [((start,parent,creator), (_,_,[result]))] := SuppliedCallConditions.definitionRuns l linked 0
      | return false
    let some d := p.declared l.src "shared_new#0" | return false
    let window := (machines.dropWhile fun m =>
      !((m.strand? parent).any fun st => st.frames.head?.any (·.point == .enter 0))).take 3
    let check := creationReturn l parent
    unless check creator.act 0 window && !check input.act 0 window &&
        !check creator.act 1 window && !check creator.act 0 (window.take 2) &&
        !check creator.act 0 (window.take 1 ++ window.drop 2 ++ (window.drop 1).take 1) do return false
    unless parent.isEmpty && layout.entry "shared_new#0" == some creator.point &&
        meetsAt p l "shared_new#0" start parent creator &&
        definitionRows l linked parent creator.act "shared_new#0" &&
        typedHeld p.setting (.owned result) d.resultTy && d.contract.ensures.isEmpty &&
        result == Owned.handle ([], 0) do return false
  let i := if direct then 0 else 1
  let fn := s!"shared_close#{i}"
  let expected := if direct then fn else "shared_new#0"
  let some (m,s,f,why) := bare.findSome? fun m => (readyOf m).findSome? fun (s,f) =>
      match stepStrand c p.env m s with
      | .stop (.stuck why) => some (m,s,f,why)
      | _ => none
    | return false
  let some st := m.strand? s | return false
  unless m.ended.isNone && st.pending.isEmpty && st.frames.head?.any (fun top =>
      top.act == f.act && top.point == f.point) do return false
  unless why == whyUnlinked && layout.supplied f.point == some expected &&
      layout.entry expected == some f.point && meetsAt p l expected m s f && (!s.isEmpty) == direct &&
      CalleeNames.instancesAt l "main" f.point == [expected] do return false
  let [((entry,child,frame), (_,_,[v]))] := SuppliedCallConditions.definitionRuns l linked i
    | return false
  let some d := p.declared l.src fn | return false
  let pending := linked.any fun m => (m.strand? child).any fun st =>
    !st.pending.isEmpty && m.store.get? (resultPlace frame.act) == some (.owned (.agg false 0 .nil))
  let delivered := linked.any fun m =>
    m.store.get? (.binding input.act (binderName "r" [i])) == some (.owned v)
  return !child.isEmpty && definitionRows l linked child frame.act fn && layout.entry fn == some frame.point && layout.supplied frame.point == some fn &&
    layout.site frame.point == none && !l.src.has frame.point && l.src.has l.src.entryPt &&
    meetsAt p l fn entry child frame && typedHeld p.setting (.owned v) d.resultTy &&
    d.contract.ensures.isEmpty && closedState? p.setting.toRelSetting d.resultTy v == some (codeV 5) &&
    pending && delivered && linked.getLast?.any fun last =>
      last.ended.isSome && hostCalls last.trace.toList == [("std::process::exit_status", [codeV 5])]

#guard inspectClose false
#guard inspectClose true

/-- A different type or length at the same index must not steal a
resolved call. The unrelated definitions still link on their own. -/
private def chosenArray : Bool := Id.run do
  let entry : Modules.Inst := { fn := .decl bundleModule "main" }
  let key := fun (ty : Ty) n =>
    ({ fn := .prel "array_filled", tys := [ty.toTyRef 0, [.const n]] } : Modules.Inst)
  let inv := Inventory.of []
  let wanted := key Ty.u64 1
  let some app := Prelude.Application.ofKey inv entry wanted | return false
  let some defs := sourceDefinitions inv {} [app] | return false
  let prm := linkedParams (CallForms.params []) (executionCells inv {}) [app] (defs.map (·.fn))
    [(("main", 7), .supplied 0)]
  let R := SafetyControls.reader ⟨{ aliases := [], fns := [] }, prm⟩
  let build := fun keys => R.executionOf SafetyControls.program inv entry keys {}
  let some a := build [wanted] | return false
  let some b := build [key Ty.u8 1] | return false
  let some c := build [key Ty.u64 2] | return false
  let some target := a.sites.base.params.target "main" 7 | return false
  let .supplied q := target.kind | return false
  let act : ActId := ([], 1)
  let x := Owned.int 64 false 7
  let store : Store := { roots := [(.binding act "value", .owned x)], acts := [act] }
  let .ok _ _ (.ret [v]) := execRow {} (Code.rowAt a q act) store [] | return false
  return q == suppliedPt 0 && target.name == ReadRecords.unitName entry wanted &&
    v == Owned.fullArray [x] && (a.sites.base.params.target "main" 8).isNone &&
    (b.sites.base.params.target "main" 7).isNone && (c.sites.base.params.target "main" 7).isNone &&
    (build [wanted, wanted]).isNone && (build []).isSome

#guard chosenArray

/-- The reader resolves clear at a nonzero index. An entry of the
right spelling at the wrong index cannot use its operands. -/
private def preparedClear : Bool := Id.run do
  let inv := Inventory.of []
  let entry : Modules.Inst := { fn := .decl bundleModule "main" }
  let other : Modules.Inst := { fn := .prel "key_set_new" }
  let some key := implicitKey? "clear" [slots1] | return false
  let keys := [other, key]
  let some apps := keys.mapM (Prelude.Application.ofKey inv entry) | return false
  let some defs := sourceDefinitions inv {} apps | return false
  let prm := linkedParams (CallForms.params []) (executionCells inv {}) apps (defs.map (·.fn))
    [(("main", 7), .supplied 1)]
  let R := SafetyControls.reader ⟨{ aliases := [], fns := [] }, prm⟩
  let build := fun ks => R.executionOf SafetyControls.program inv entry ks {}
  let some c := build keys | return false
  let some wrong := build [key, other] | return false
  let some target := c.sites.base.params.target "main" 7 | return false
  let .supplied q := target.kind | return false
  let a : ActId := ([], 1)
  let p := Place.binding ([], 0) "w"
  let second := Place.binding ([], 0) "other"
  let full := Held.owned (.fullArray [.int 8 false 7])
  let before : Store := { roots := [(p.root, full), (second.root, full)], acts := [([], 0)] }
  let args := TargetInstallation.bindings target [.ref p]
  unless args == [("window", .ref p), (entryName "window", .ref p)] do return false
  let st := bindArgs before a args
  let changed := st.setRoot (.binding a "window") (some (.ref second))
  let .ok bad _ (.scopeExit [] [] _) := execRow {} (Code.rowAt c q a) changed [] | return false
  unless bad.get? p == some full && bad.get? second != some full &&
    bad.get? (Place.binding a (entryName "window")) == some (.ref p) do return false
  let .ok out _ (.scopeExit [] [] next) := execRow {} (Code.rowAt c q a) st [] | return false
  let some (.owned w) := out.get? p | return false
  let some v := (WindowLayout.machine false).view w | return false
  let .ok _ [] (.ret [.unit]) := execRow {} (Code.rowAt c next a) out [] | return false
  return out.get? second == some full && q == suppliedPt 1 && next == resumePt 1 && v.len == 0 && v.cap == 1 &&
    target.name == ReadRecords.unitName entry key && (wrong.sites.base.params.target "main" 7).isNone

#guard preparedClear

/-- Execute the reader's own sites and resolved targets. Compare the
bare reader above and the independently linked CallPoint run. -/
private def preparedClose (direct : Bool) : Bool := Id.run do
  let p := test direct
  let some l := p.linked | return false
  let src := SafetyControls.program
  let R := { SafetyControls.reader ⟨l.src, l.prm⟩ with
    sites := fun _ => sitesOf l.prm l.src }
  let apps : List Prelude.Application := p.picks.zipIdx.map fun ((name, types, consts), i) =>
    { id := s!"{name}#{i}", name, types, consts }
  let inv := Inventory.of p.own
  let some c := R.executionCode src inv apps p.env.inputs | return false
  let layout := c.layout (R.layout src)
  let i := if direct then 0 else 1
  let name := s!"shared_close#{i}"
  let ms := traceFrom c p.env (if direct then handleInput else {})
  let hit := fun q => ms.any fun m => (readyOf m).any fun (s, f) =>
    !s.isEmpty && f.point == q && layout.supplied f.point == some name
  return layout.entry name == some (suppliedPt i) && hit (suppliedPt i) && hit (resumePt i) &&
    (ms.any fun m => m.strands.any fun st => !st.id.isEmpty && !st.pending.isEmpty) &&
    ms.getLast?.any fun last => last.ended.isSome &&
      hostCalls last.trace.toList == [("std::process::exit_status", [codeV 5])]

#guard preparedClose false
#guard preparedClose true

/-! A reference to the last occupied slot, the first spare slot and the
first slot past capacity. All three have the same admitted root. -/
private def element (i : Nat) : EntryStart :=
  { caller := [("k", OwnFixture.storage 3 4 0
      [some (OwnFixture.u 1), some (OwnFixture.u 2), some (OwnFixture.u 3), none])]
    args := passes "r" (slotOf i) }

private def readSlot : SuppliedCallStates.Prog :=
  { what := "read one entry reference"
    text := FirstCaseCorners.textOf ["fn main(r: &u64) -> result: u64 reads(r) {", "  return r^;", "}"]
    reads := [("main", [("r", { path := [] })])]
    tys := [("r", .ref (.one .u64))] }

private def slotBody : Body Ty :=
  { params := [("r", .u64, .ref)], results := [.u64], row := [⟨.reads, ⟨"r", []⟩⟩] }

private def slotEntry (i : Nat) := do
  let l ← readSlot.linked
  let input := element i
  let c := siteCodeOf ⟨l.src, l.prm⟩
  let m := startWith c input
  let (ps, contract, _) ← readSlot.written l.src "main"
  let sig : EntrySig readSlot.setting := { fn := "main", params := ps, contract, ctx := {} }
  let st ← m.strand? []
  let f ← st.frames.head?
  let a := arrivalRead readSlot.setting ValidityDigest.ofTrace referentBinding none [] f m
  let q ← a.place (referentName "r")
  let v ← m.store.get? (.binding f.act "r")
  let typed := startCheck actual slotBody input (fun _ => sized "Slots" 4) (fun _ => .unit)
  return (typed, q == OwnFixture.EntryStartTesting.slotOf i, captureTyped readSlot.setting (.owned .u64) none a.entry q v,
    SafetyControls.meetsChecked sig input.args a)

#guard slotEntry 2 == some (true, true, true, true)
#guard [3,4].all fun i => slotEntry i == some (true, true, false, false)

open ArgumentPathCases Probe Probe.Calls in
example : ¬ Entry.call.Made
    (bnd [refP "v", refP "w"] [ent .reads "v" [], ent .writes "w" [.part .last]])
    (usual.states "f" 0) (fun _ => 3) (Entry.storeOf 5) Entry.entered := by
  intro h
  have refused : (eff5Check (Entry.call.state.withRow (Boundary.outside : Boundary FTy Clause))
      (bnd [refP "v", refP "w"] [ent .reads "v" [], ent .writes "w" [.part .last]])
      callsDirect).isSome = true := by decide +kernel
  exact (Option.isSome_iff_exists.mp refused).elim fun _ eq => by
    rw [show callsDirect = Entry.call.site from rfl, h.judged] at eq
    cases eq


/-! ## Removing twice from a window passed beside its first slot -/

private def window := sized "Slots" 2
private def a := lent "a"
private def first := a.below [Layout.slots, 0]
private def two := OwnFixture.storage 2 2 0 [some (OwnFixture.u 7), some (OwnFixture.u 8)]

private def pair (separate : Bool) : EntryStart :=
  let v := Held.ref (if separate then lent "b" else first)
  let w := Held.ref a
  { caller := [("a", two)] ++ (if separate then [("b", OwnFixture.u 7)] else [])
    args := [("v", v), ("w", w), (entryName "v", v), (entryName "w", w)] }

private def pairBody : Body Ty :=
  { params := [("v", .u64, .ref), ("w", window, .ref)]
    results := [.u64]
    row := [⟨.reads, ⟨"v", []⟩⟩, ⟨.writes, ⟨"w", []⟩⟩, ⟨.writes, ⟨"w", [.measure Layout.len]⟩⟩] }

private def pairTy (x : String) := if x == "a" then window else Ty.u64

theorem pairStart (separate : Bool) (σ : StateSetting) (own : σ.Ty → Option Ty)
    (h : σ.History) (store : Store) :
    StartFormed actual (some pairBody) (pair separate)
      (StatesMeet (σ := σ) own h store (pair separate)) := by
  refine startFormed_meets_of_check (callerTy := pairTy) (objectTy := fun _ => .unit)
    (by cases separate <;> decide +kernel) ?_ ?_
  · intro i x get
    cases get
  · intro i x get
    cases get

private def before : Store := { roots := (pair false).roots, acts := (pair false).acts }

/-- The chapter 7 write covers the first slot precisely in the alias case.
Changing the read's root leaves the write and the row unchanged. -/
theorem pair_rows (separate : Bool) :
    let s := pair separate
    rowsApartHeld { roots := s.roots, acts := s.acts } pairBody s.act = separate := by
  cases separate <;> decide +kernel

/-- The contradiction uses the two resolved covers alone. In particular
it does not choose the caller's paths, answers, or valuation. -/
theorem no_call {K : Type} [TypeSys Ty] [ContractReads K] {b : Boundary Ty K}
    {o : OverlapAt Ty} (cells : o.tc = actual)
    (read : o.CoverAt b false "v" [])
    (write : o.CoverAt b true "w" [.part window .last])
    (val : Valuation) (e : EntryCall Ty) :
    ¬ e.Made b o val before (pair false).act := by
  intro made
  have lawful : LawfulCells o.tc := cells.symm ▸ actualCells_lawful (Inventory.of []) L3.segmentsLengths
  have apart := CallProof.entry_apart made lawful made.selects (fun _ _ => trivial)
  have outside := (apart.removed false true "v" "w" [] [] window .last read write
    (by decide) trivial trivial rfl rfl a ⟨rfl, rfl⟩).1 0 (.one first)
    (by simp [PlainSteps]) ⟨rfl, rfl⟩
  have same : first = a := outside.1 rfl
  exact (by decide : first ≠ a) same

/-- The entry node must actually be present. Its two covers suffice
regardless of which valuation the realization gives the arguments. -/
theorem no_entry_call {K : Type} [TypeSys Ty] [ContractReads K]
    (c : SiteCode) (formed : (pair false).Formed)
    {prog : Kernel.Prog Ty K} {r : Realization Ty SourcePt} {f : Fn Ty K} {body : BodyView Ty}
    (atMain : AtNode prog r (Code.entry c) "main" body.entry f body)
    (cells : (r.states "main" body.entry).tc = actual)
    (read : (r.states "main" body.entry).CoverAt f.boundary false "v" [])
    (write : (r.states "main" body.entry).CoverAt f.boundary true "w" [.part window .last]) :
    ¬ ∃ e, EntryCallMade (⟨c, pair false, formed⟩ : Started SiteCode) prog r e := by
  rintro ⟨e, made⟩
  exact no_call cells read write _ e (made "main" f body atMain)

open Probe.Calls in
private def shrink (reqs : List RelClause) : Boundary Ty RelClause :=
  ⟨[⟨"v", .ref, .u64⟩, ⟨"w", .ref, window⟩], [.u64],
    [ent .reads "v" [], ent .writes "w" [.part .last], ent .writes "w" [.measure "len"]],
    false, reqs, [], false, false⟩

private def resolved : OverlapAt Ty :=
  { tc := actual, opened := [], pr := fun _ => false
    resolve := fun p => match p.steps with
      | [] => some (.path ⟨p.root, []⟩)
      | [.part .last] => some (.path ⟨p.root, [.part window .last]⟩)
      | [.measure "len"] => some (.path ⟨p.root, [.measure Layout.len]⟩)
      | _ => none }

local instance : TypeSys Ty := L3.typeSys (Inventory.of []) fun _ _ _ => []

#guard resolved.sameRow (shrink []).row pairBody.row

theorem no_shrink_call (reqs : List RelClause) (val : Valuation) (e : EntryCall Ty) :
    ¬ e.Made (shrink reqs) resolved val before (pair false).act :=
  no_call (b := shrink reqs) (o := resolved) rfl
    ⟨⟨.refParam "v", []⟩, List.mem_append_left _ (by simp [Boundary.rowCovers, shrink, Probe.Calls.ent]), rfl, rfl⟩
    ⟨⟨.refParam "w", [.part .last]⟩, List.mem_append_left _ (by simp [Boundary.rowCovers, shrink, Probe.Calls.ent]), rfl, rfl⟩ val e

private def pops : SuppliedCallStates.Prog :=
  { what := "two removals before a read"
    text := FirstCaseCorners.textOf [
      "fn main(v: &u64, w: &Slots<u64, 2>) -> result: u64 reads(v), writes(w.last), writes(w.len) contract {",
      "  requires w^.len == 2_u64;", "} {", "  let x = take_back(window: w);",
      "  let y = take_back(window: w);", "  return v^;", "}"]
    tys := [("v", .ref (.one .u64)), ("w", .ref (.one window)), ("x", .owned .u64), ("y", .owned .u64)]
    picks := List.replicate 2 ("take_back", [window, .u64], [])
    reads := [("main", [("v", { path := [] })])]
    parts := [("main", [("w", { path := [], selection := .window "last" }),
                        ("w", { path := [], selection := .measure "len" })])] }

private def writtenBoundary (contract : Contract) : Boundary Ty RelClause :=
  shrink (contract.requires.map fun r => { requirement := true, stated := r })

/-- For the signature returned by the fixture reader the two covers
exclude every caller, even with the contract reads included. -/
theorem no_written_call (b : Boundary Ty RelClause)
    (read : (pops.linked.bind fun l => (pops.written l.src "main").map fun (_, c, _) =>
      writtenBoundary c) = some b) (val : Valuation) (e : EntryCall Ty) :
    ¬ e.Made b resolved val before (pair false).act := by
  obtain ⟨l, _, h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_, c, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact no_shrink_call _ val e

private def popTrace (separate : Bool) := do
  let l ← pops.linked
  let ms := traceFrom l.code pops.env (pair separate)
  let projectedRun := ms.map machineOf
  guard ([0,1].all fun i =>
    (SuppliedCallConditions.definitionRuns l projectedRun i).length == 1)
  let m ← ms.head?
  let last ← ms.getLast?
  let valid := fun (x : String) => refValid m.trace (.binding (pair separate).act x)
  let state := pops.input
  let (ps, contract, _) ← pops.written l.src "main"
  let sig : EntrySig state.chapterSetting := { fn := "main", contract, ctx := {}, params := ps }
  let boundary := writtenBoundary contract
  guard (firstPoint pops l pairBody && (sourceSites l.src).site l.src.entryPt == some ("main", 0))
  let expected : List (Bool × CodePath) := [(false, ⟨.refParam "v", []⟩),
    (true, ⟨.refParam "w", [.part .last]⟩), (true, ⟨.refParam "w", [.measure "len"]⟩),
    (false, ⟨.refParam "w", [.measure "len"]⟩)]
  guard (comparedCovers boundary == expected)
  guard (boundary.bodyParams == pairBody.params && resolved.sameRow boundary.row pairBody.row)
  let projected := machineOf m
  let st ← projected.strand? []
  let frame ← st.frames.head?
  let arrival := arrivalRead state.chapterSetting ValidityDigest.ofTrace referentBinding none [] frame projected
  let roots := (entryFrame state.chapterSetting sig arrival).roots
  let apart := comparedApart state.chapterSetting sig m.store roots
  let stop := match stepStrand l.code pops.env last [] with
    | .stop (.stuck why) => why
    | _ => "other"
  let req := contract.requires.map (decideStated state.chapterSetting.toRelSetting
    (entryFrame state.chapterSetting sig arrival))
  let validDigest := ["v", "w"].all fun x => state.chapterSetting.refValid arrival.history
    (.binding (pair separate).act x)
  let params := SafetyControls.meetsChecked { sig with contract := { contract with requires := [] } }
    (pair separate).args arrival
  let entryOK := valid "v" && valid "w" && apart && req == [true] && params && validDigest &&
    SafetyControls.writesChecked sig arrival && roots.length == 2
  return (entryOK, ms.length, last.ended == some [Held.owned (OwnFixture.u 7)], stop,
    last.store.get? first == none)

-- `pops` forwards `w` twice. Its own requirement gives the first removal's, and
-- the first removal's postcondition the second's.
#guard [nullary, test false, test true, pops].all fun p =>
  p.linked.any fun l => (p.refusals l (p.sym l)).isEmpty

-- The second removal needs what the first leaves: the length above one is
-- enough for both, and above zero for the first alone.
private def popsAbove (n : Nat) : Option (List String) :=
  let p := { pops with text := pops.text.replace "w^.len == 2_u64" s!"w^.len > {n}_u64" }
  p.linked.map fun l => p.refusals l (p.sym l)

#guard popsAbove 1 == some []
#guard popsAbove 0 == some ["a requirement at [1].0 call is not derived"]

#print axioms frozen_rejected
#print axioms no_creation_lists
#print axioms stuck_entry
#print axioms no_entry_call
#print axioms no_written_call
#guard popTrace false == some (true, 5, false,
  "a read of a place that does not exist, holds no value or does not admit it", true)
#guard popTrace true == some (true, 6, true, "other", true)

/-- Even an empty selection requires the declared base and a value
in the constant table of the very code used by the trusted start. -/
theorem emptyConstant {R : Reader} {src : SourceProgram} {env : Env}
    {permits : HostPermits} {start : EntryStart} (trusted : R.TrustedBase permits src env start)
    {b : Body R.BodyTy} (first : (R.bodies src)[0]? = some b)
    {x name : String} {t : R.BodyTy} {base : RunBase} {ks : List Place}
    (param : (x, t, BindMode.ref) ∈ b.params)
    (arg : (x, Held.range base [] ks) ∈ start.args) (root : base.root = .constant name) :
    let table := (R.bodies src).constants (Code.consts (R.code src))
    ∃ ct ot, StartTyped (R.cells src) (some b) table start ct ot ∧
      RowEdit.selectionTyped (R.cells src) (startStore table start)
        (startRootTy table ct ot) t (.elems base []) = true ∧
      ∃ u v, (name, u, v) ∈ table ∧ startRootTy table ct ot base.root = some u := by
  obtain ⟨ct, ot, typed, _⟩ := trusted.entry.2.typed
  rw [first] at typed
  exact ⟨ct, ot, typed, typed.declared_range param arg, typed.constant_range param arg root⟩

end TrustedStarts
