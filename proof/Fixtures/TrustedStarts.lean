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

def retained (hidden : Bool) : EntryStart :=
  let inner : StartObject := ⟨.shared, 1, .int 64 false 7, releaseWalk actual Ty.u64⟩
  let outer : StartObject := if hidden then ⟨.frozen, 1, .handle ([], 0), releaseWalk actual handle⟩
    else ⟨.frozen, 1, .int 64 false 7, releaseWalk actual Ty.u64⟩
  { caller := [("k", .handle ([], if hidden then 1 else 0))]
    objects := if hidden then [inner, outer] else [outer] }

/-- This observation depends only on what the machine holds. No change of
the types assigned to the caller or the objects changes it. -/
theorem hidden_at_entry {C P : Type} [Code C P] (c : C) :
    ¬ FrozenHoldsNoShared (startWith c (retained true) : Machine P) := by
  intro safe
  have bad := safe (.frozen ([], 1)) (.owned (.handle ([], 0))) rfl ⟨([], 1), Or.inl rfl⟩
  exact Bool.false_ne_true bad.symm

private def contents (i : Nat) := if i = 0 then Ty.u64 else handle

/-- The body can be the actual nullary entry, regardless of its nodes.
Only the shared state contributes a StatesMeet obligation. -/
theorem hiddenStart (b : Body Ty) (params : b.params = [])
    (meets : (Nat → Ty) → Prop) (ok : meets contents) :
    StartFormed actual (some b) (retained true) meets where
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
      simp only [retained, List.mem_singleton, Prod.mk.injEq] at mem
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
  simp [HandleTypes.startCreations, EntryStart.creations, start, retained, declared]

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

-- The start passes a reference into a frozen object and owns a handle of it.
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

namespace UnrelatedFrozen

-- The entry reads a number of its caller, which also keeps a handle of a
-- frozen object. A reference argument beside an object that is not shared
-- is an ordinary start.
private def body : Body OwnFixture.T :=
  { params := [("r", "u64", .ref)], locals := [("y", "u64", .own)], row := [OwnFixture.rowReads "r"],
    nodes := [OwnFixture.nd [.init "y" (.leaf (OwnFixture.bare (OwnFixture.via "r")))] [1],
      OwnFixture.nd [OwnFixture.retStatus 0] []] }

private def input : EntryStart :=
  { args := passes "r" (lent "k")
    caller := [("k", OwnFixture.u 4), ("f", .handle ([], 0))]
    objects := [{ object "u64" 1 (OwnFixture.u 5) with kind := .frozen }] }

private def callerTy (x : String) : OwnFixture.T := if x == "f" then "Shared" else "u64"

private def types : NodeMap OwnFixture.Pt OwnFixture.T where
  node := some
  caller x := if x == "k" then some "u64" else if x == "f" then some "Shared" else none
  object i := if i == 0 then some "u64" else none

private theorem check : startCheck OwnFixture.EntryStartTesting.frozenCells body input callerTy
    (fun _ => "u64") = true := by decide +kernel

private def program : Started OwnFixture.Lowered :=
  ⟨{ prog := [body] }, input, (checked_start check (one_walk rfl)).1⟩

#guard OwnFixture.exitOf (ran { prog := [body] } input) == some 0

private theorem bound {x : String} {v : Owned} (mem : (x, v) ∈ input.caller) :
    (x = "k" ∧ v = OwnFixture.u 4) ∨ (x = "f" ∧ v = .handle ([], 0)) := by
  change (x, v) ∈ [("k", OwnFixture.u 4), ("f", Owned.handle ([], 0))] at mem
  rcases List.mem_cons.mp mem with eq | rest
  · exact .inl (Prod.mk.inj eq)
  · exact .inr (Prod.mk.inj (List.mem_singleton.mp rest))

theorem realized : EntryRealized (P := OwnFixture.Pt) program
    OwnFixture.EntryStartTesting.frozenCells [body] types where
  toEntryObjects := by
    refine HandleOrigin.entry_objects (callerTy := callerTy) (objectTy := fun _ => "u64")
      (checked_start check (one_walk rfl)).2.2 (EntryCreationTypes.canonical ?_) ?_ ?_
    · intro i x get
      cases i with
      | zero => rfl
      | succ => cases get
    · intro x v mem
      rcases bound mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
    · intro b found
      cases found
      rfl
  typed x t decl := by
    change (if x == "k" then some "u64" else if x == "f" then some "Shared" else none) = some t at decl
    split at decl
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact ⟨_, List.mem_cons_self⟩
    · split at decl
      · rename_i eq
        obtain rfl := beq_iff_eq.mp eq
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · cases decl
  caller x v mem := by
    rcases bound mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨"u64", by decide +kernel, by decide +kernel⟩
    · exact ⟨"Shared", by decide +kernel, by decide +kernel⟩
  named x v mem := by
    rcases bound mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  frozen b found x t v z param arg sel inside := by
    change some body = some b at found
    obtain rfl := Option.some.inj found
    cases List.mem_singleton.mp param
    obtain rfl : v = .ref (lent "k") := by
      rcases List.mem_cons.mp arg with first | last
      · exact (Prod.mk.inj first).2
      · exact absurd (Prod.mk.inj (List.mem_singleton.mp last)).1 (by decide +kernel)
    obtain rfl : z = .one (lent "k") := (Option.some.inj sel).symm
    exact absurd inside (by decide +kernel)
  args b found := by
    change some body = some b at found
    obtain rfl := Option.some.inj found
    have only : ∀ x t, (x, t, BindMode.ref) ∈ body.params → x = "r" ∧ t = "u64" := by
      intro x t mem
      cases List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩
    have arg : ∀ v, ("r", v) ∈ input.args → v = .ref (lent "k") := by
      intro v mem
      rcases List.mem_cons.mp mem with first | last
      · exact (Prod.mk.inj first).2
      · exact absurd (Prod.mk.inj (List.mem_singleton.mp last)).1 (by decide +kernel)
    refine ⟨⟨by decide +kernel, by decide +kernel, ?_, ⟨?_, ?_, ?_, ?_⟩, by decide +kernel⟩, ?_, ?_, ?_⟩
    · intro x t mem v hv
      obtain ⟨rfl, rfl⟩ := only x t mem
      obtain rfl := arg v hv
      exact ⟨.one (lent "k"), rfl, by decide +kernel⟩
    · intro x t mem
      cases List.mem_singleton.mp mem
    · intro x t mem v hv
      obtain ⟨rfl, rfl⟩ := only x t mem
      obtain rfl := arg v hv
      exact ⟨.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩
    · intro x t mem v hv
      obtain ⟨rfl, rfl⟩ := only x t mem
      obtain rfl := arg v hv
      decide +kernel
    · intro x t mem write
      obtain ⟨rfl, rfl⟩ := only x t mem
      cases write
    · rintro q ⟨p, mem, e, saved, sel⟩
      obtain rfl := List.mem_singleton.mp mem
      change some (Held.ref (lent "k")) = some e at saved
      cases saved
      cases sel
    · intro q mem
      cases mem
    · intro q mem
      cases mem

end UnrelatedFrozen

namespace SoleLoan

-- The caller keeps the only handle. No argument owns one.
private def input : EntryStart :=
  { args := passes "r" frozenValue
    caller := [("keep", .handle ([], 0))]
    objects := [{ object "u64" 1 (OwnFixture.u 9) with kind := .frozen }] }

private def body : Body OwnFixture.T :=
  { params := [("r", "u64", .ref)], row := [OwnFixture.rowReads "r"] }

private theorem formed : StartFormed OwnFixture.EntryStartTesting.frozenCells (some body) input :=
  startFormed_of_check (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64")
    (by decide +kernel) (one_walk rfl)

example : HandleKept input (startWrites body input) ([], 0) := by
  obtain ⟨y, _, param, _, _, kept⟩ := formed.frozen_source rfl (by decide +kernel)
    (x := entryName "r") (h := .ref frozenValue) (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    (p := frozenValue) (.inl List.mem_cons_self) (o := ([], 0)) rfl
  obtain rfl := (Prod.mk.inj (List.mem_singleton.mp param)).1
  exact kept

end SoleLoan

-- Read the generated binding back from a realized machine.
example : ∃ y t, (y, t, BindMode.ref) ∈ (bodyOf mixed).params ∧
    (entryName "r" = y ∨ entryName "r" = entryName y) ∧ (y, Held.ref (lent "k")) ∈ mixedStart.args :=
  EntryRealized.saved_parameter mixed_realized (b := bodyOf mixed) rfl
    (x := "r") (h := .ref (lent "k")) rfl rfl

-- The entry copy has a generated name. It inherits the row use of r.
example : HandleKept keepsFrozen (startWrites (bodyOf readsAfterRelease) keepsFrozen) ([], 0) := by
  obtain ⟨_, _, y, t, param, _, _, kept⟩ := keepsFrozen_objects.frozen_argument
    (b := bodyOf readsAfterRelease) rfl keepsFrozen_startFormed rfl (by decide +kernel)
    (x := entryName "r") (h := .ref frozenValue)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
      (p := frozenValue) (.inl List.mem_cons_self)
      (o := ([], 0)) rfl
  change (y, t, BindMode.ref) ∈ [("r", "u64", BindMode.ref), ("h", "Shared", BindMode.own)] at param
  rcases List.mem_cons.mp param with eq | rest
  · obtain rfl := (Prod.mk.inj eq).1
    exact kept
  · cases (Prod.mk.inj (List.mem_singleton.mp rest)).2

-- A write to field zero may change the caller's value. The original
-- handle path in field one must still have the declared frozen type.
example {s t : Store}
    (held : s.get? (lent "j") = some (.owned (OwnFixture.strct
      [OwnFixture.boxed (OwnFixture.u 1), .handle ([], 0)])))
    (edit : RowKept.Edit s t ((lent "j").below [0])) :
    ∃ e, RowEdit.addressTy OwnFixture.EntryStartTesting.frozenCells t
        (startRootTy [] (fun _ => "BoxHandle") (fun _ => "u64")) ((lent "j").below [1]) = some e ∧
      OwnFixture.EntryStartTesting.frozenCells.object e = some (.frozen, "u64") := by
  have check : startCheck OwnFixture.EntryStartTesting.frozenCells
      (bodyOf (readsAfterField 0 (OwnFixture.boxed (OwnFixture.u 2)))) lendsPart
      (fun _ => "BoxHandle") (fun _ => "u64") = true := by decide +kernel
  have typed := (checked_start check (one_walk rfl)).2.2
  have safe : RowKept.Protected ((lent "j").below [0]) ((lent "j").below [1]) :=
    RowKept.protect (fun _ => Nat.le_refl 1)
  have same := edit.walk safe OwnFixture.EntryStartTesting.frozenCells [1] (lent "j") "BoxHandle" rfl
  exact HandleOrigin.caller_frozen_address typed (x := "j") (path := [1]) (i := 0)
    (s := t) (rt := startRootTy [] (fun _ => "BoxHandle") (fun _ => "u64"))
    (v := OwnFixture.strct [OwnFixture.boxed (OwnFixture.u 1), .handle ([], 0)])
    (obj := ⟨.frozen, 1, OwnFixture.u 5, releaseWalk OwnFixture.cells "u64"⟩)
    List.mem_cons_self rfl rfl rfl rfl (same.symm.trans (RowKept.walk_owned held _ _ _))

namespace CallerChain

-- Both k and j hold the same handle. Only j is spared by the actual
-- write list, which the machine reads using the saved copy of q.
private def input := lendsBoth [("j", .handle ([], 0))]
private def program : Started OwnFixture.Lowered :=
  ⟨readsAfterStore, input, (startFormed_of_check
    (tc := OwnFixture.EntryStartTesting.frozenCells) (b := bodyOf readsAfterStore) (s := input) (constants := [])
    (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64") (by decide +kernel) (one_walk rfl)).formed⟩
private def initial := (Machine.start program : Machine OwnFixture.Pt).store
private def writes := writeEntryPlaces initial (bodyOf readsAfterStore) input.act
private def types := startRootTy [] (fun _ => "Shared") (fun _ => "u64")

private theorem paired : writes = startWrites (bodyOf readsAfterStore) input :=
  entry_writes_eq_start (c := program) (prog := readsAfterStore.prog) (b := bodyOf readsAfterStore)
    (by decide +kernel) rfl rfl (by decide +kernel)

example : writes = [lent "k"] := paired.trans (by decide +kernel)

example {t : Store} {limits : StoreEdits.Limits}
    (chain : StoreEdits.Chain limits OwnFixture.EntryStartTesting.frozenCells types initial t)
    (kept : limits.kept (lent "j")) (listed : limits.under = writes) :
    t.get? (lent "j") = some (.owned (.handle ([], 0))) ∧
    RowEdit.addressTy OwnFixture.EntryStartTesting.frozenCells t types (lent "j") = some "Shared" := by
  refine HandleOrigin.caller_chain (b := bodyOf readsAfterStore) (start := input) chain kept ?_ ?_ rfl rfl
  · intro p mem
    rw [listed, paired] at mem
    exact ⟨p, mem, ov_covers_refl p⟩
  · intro w mem
    have eq : startWrites (bodyOf readsAfterStore) input = [lent "k"] := by decide +kernel
    rw [eq] at mem
    obtain rfl := List.mem_singleton.mp mem
    rfl

end CallerChain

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

namespace FrozenSupport

-- Both dependencies survive an empty element list. The two caller handles
-- point to different kinds of contents, a byte storage and a key set.
private def cells : TypeCells String :=
  { OwnFixture.cells with object := fun t =>
      if t == "Shared" then some (.frozen, "Slots<u8>")
      else if t == "Shared<u8>" then some (.frozen, "KeySet") else none }

private def keys : Place := ⟨.frozen ([], 1), []⟩
private def rangeArg (q : Place) : Held := .range frozenValue.run [] [q]
private def body : Body String := { params := [("r", "Range<u8>", .ref)], row := [OwnFixture.rowReads "r"] }
private def input (q : Place) : EntryStart :=
  { args := [("r", rangeArg q), (entryName "r", rangeArg q)]
    caller := [("a", .handle ([], 0)), ("b", .handle ([], 1))]
    objects := [⟨.frozen, 1, OwnFixture.storage 1 1 0 [some (.int 8 false 4)], releaseWalk cells "Slots<u8>"⟩,
      ⟨.frozen, 1, noKeys (OwnFixture.u 4), releaseWalk cells "KeySet"⟩] }

private def ct (x : String) := if x == "a" then "Shared" else "Shared<u8>"
private def ot (i : Nat) := if i == 0 then "Slots<u8>" else "KeySet"

#guard !startCheck cells body (input frozenValue) ct ot

private theorem formed : StartFormed cells (some body) (input keys) := by
  refine startFormed_of_check (callerTy := ct) (objectTy := ot) (by decide +kernel) ?_
  intro i x get
  match i with
  | 0 | 1 => cases get; rfl
  | _ + 2 => cases get

-- Changing only the row to writes leaves the empty base frozen. No
-- physical observation of that argument can mention a written element.
private def writing : Body String := { body with row := [OwnFixture.rowWrites "r"] }

private theorem writing_checked : (input keys).Formed ∧ FrozenKept writing (input keys) ∧
    StartTyped cells (some writing) [] (input keys) ct ot := by
  refine checked_start (by decide +kernel) ?_
  intro i x get
  match i with
  | 0 | 1 => cases get; rfl
  | _ + 2 => cases get

example : StartFormed cells (some writing) (input keys) ∧ writing.writesParam "r" = true ∧
    startWrites writing (input keys) = [] ∧
    (Sel.elems frozenValue.run []).storage.root = .frozen ([], 0) ∧
    ∀ part, physicalObservation (rangeArg keys) part = none := by
  obtain ⟨form, kept, typed⟩ := writing_checked
  refine ⟨⟨form, fun _ eq => by cases eq; exact kept, ct, ot, typed, trivial⟩, rfl, rfl, rfl, ?_⟩
  intro part
  cases path : part.path <;> simp [physicalObservation, rangeArg, path]

-- Neither fact follows from the empty list of physical observations.
example : RowEdit.selectionTyped cells { roots := (input keys).roots } (startRootTy [] ct ot)
    "Range<u8>" (.elems frozenValue.run []) = true ∧
    HandleKept (input keys) (startWrites writing (input keys)) ([], 0) := by
  obtain ⟨_, kept, typed⟩ := writing_checked
  exact typed.frozen_range kept (x := "r") (t := "Range<u8>") (base := frozenValue.run)
    (es := []) (ks := [keys]) (o := ([], 0)) List.mem_cons_self List.mem_cons_self rfl

-- An observation used for write coverage must survive the comparison.
example {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ}
    (empty : comparisonParts σ sig a.entry (entryFrame σ sig a).roots = some []) :
    ¬ EntryWriteObserved σ sig a frozenValue := by
  intro seen
  obtain ⟨_, mem, _⟩ := seen.compared empty
  cases mem

private theorem supported {p : Place} {o : ObjId} (part : p ∈ (rangeArg keys).support.places)
    (root : p.root = .frozen o) :
    HandleKept (input keys) (startWrites body (input keys)) o ∧
    ∃ obj, (Machine.start (⟨{ prog := [body] }, input keys, formed.formed⟩ : Started OwnFixture.Lowered) :
      Machine OwnFixture.Pt).obj? o = some obj ∧ obj.kind = .frozen := by
  have arg : (entryName "r", rangeArg keys) ∈ (input keys).args := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨y, t, param, _, _, kept⟩ := formed.frozen_source rfl (by decide +kernel) arg rfl (.inr part) root
  obtain rfl := (Prod.mk.inj (List.mem_singleton.mp param)).1
  have admits := formed.formed.refs _ arg p (.inr part)
  rw [root] at admits
  exact ⟨kept, StackOrder.frozen_at_start admits⟩

example : HandleKept (input keys) (startWrites body (input keys)) ([], 0) ∧
    HandleKept (input keys) (startWrites body (input keys)) ([], 1) :=
  ⟨(supported (p := frozenValue) List.mem_cons_self rfl).1,
    (supported (p := keys) (List.mem_cons_of_mem _ List.mem_cons_self) rfl).1⟩

end FrozenSupport

namespace SelectorSlot

-- Address typing follows the element type even at an empty slot.
-- Keep the reference target and the selector address fixed.
private def slot := (lent "keys").below [Layout.slots, 0]
private def arg := Held.ref (lent "x") [slot]
private def body : Body Ty := { params := [("r", .u64, .ref)] }
private def ct (x : String) : Ty :=
  if x == "keys" then .prelude "Slots" [.prelude "KeySet"] else .u64

private def input (occupied : Bool) : EntryStart :=
  let key := Prelude.KeySet.owned { capacity := 4, bytes := 8, keys := [[1], []] }
  let slots := if occupied then OwnFixture.storage 1 1 0 [some key]
    else OwnFixture.storage 0 1 0 [none]
  { args := [("r", arg), (entryName "r", arg)]
    caller := [("x", OwnFixture.u 7), ("keys", slots)] }

example (occupied : Bool) :
    StartFormed actual (some body) (input occupied) ∧
    selectorBacked ((startStore (Ty := Ty) [] (input occupied)).get? slot) = occupied := by
  constructor
  · refine startFormed_of_check (callerTy := ct) (objectTy := fun _ => .unit)
      (by cases occupied <;> decide +kernel) ?_
    intro i obj get
    cases i <;> cases get
  · cases occupied <;> decide +kernel

end SelectorSlot

-- An empty range still needs both the declaration and the installed value.
private def rangeConstant := storageConstant (bodyOf (readsAt 0))
#guard constantCheck rangeConstant (constantRange [])
#guard !constantCheck { prog := rangeConstant.prog } (constantRange [])
#guard !constantCheck { rangeConstant with prog := [(bodyOf (readsAt 0))] } (constantRange [])

namespace InitialObjects

private def frozen := Ty.prelude "Frozen" [.u64]
private def decision := Ty.prelude "DecisionState" []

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

theorem scalar {C P : Type} [Code C P] (c : C) :
    EntryObjects (P := P) (⟨c, retained false, (checked_start scalarCheck scalarWalk).1⟩ : Started C)
      actual [{}] (nodes P (fun _ => .u64)) :=
  supplied c _ _ _ scalarCheck scalarWalk rfl rfl

theorem scalar_realized {C P : Type} [Code C P] (c : C) :
    EntryRealized (P := P) (⟨c, retained false, (checked_start scalarCheck scalarWalk).1⟩ : Started C)
      actual [{}] (nodes P (fun _ => .u64)) where
  toEntryObjects := scalar c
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
  frozen b found _ _ _ _ param := by
    change some ({} : Body Ty) = some b at found
    cases found
    cases param
  args b found := by
    change some ({} : Body Ty) = some b at found
    cases found
    refine ⟨⟨rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩, ?_, ?_, ?_⟩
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
  { what := "leave the caller untouched"
    text := FirstCaseCorners.textOf ["fn main() -> result: u64 pure {", "  return 0_u64;", "}"] }

example (b : Body Ty) (params : b.params = []) (h : nullary.setting.History) (store : Store) :
    StartFormed actual (some b) (retained true)
      (StatesMeet (σ := nullary.setting) MT.ownedTy? h store (retained true)) := by
  apply hiddenStart b params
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

private def sourceEntry (p : SuppliedCallStates.Prog) (l : Linked) (input : EntryStart)
    (m : Machine SourcePt) : Bool := Id.run do
  let some (ps, contract, _) := p.written l.src "main" | return false
  let sig : EntrySig p.setting := { fn := "main", params := ps, contract, ctx := {} }
  let some st := m.strand? [] | return false
  let some f := st.frames.head? | return false
  let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none [] f m
  return f.point == l.src.entryPt && SafetyControls.meetsChecked sig input.args a &&
    SafetyControls.writesChecked sig a

private def inspectRetained (hidden : Bool) : Bool := Id.run do
  let some l := nullary.linked | return false
  let input := retained hidden
  let ms := traceFrom (siteCodeOf ⟨l.src, l.prm⟩) nullary.env input
  let some m := ms.head? | return false
  let some last := ms.getLast? | return false
  return sourceEntry nullary l input m && last.ended == some [.owned (OwnFixture.u 0)] &&
    last.store.get? ⟨.frozen ([], if hidden then 1 else 0), []⟩ ==
      some (.owned (if hidden then .handle ([], 0) else OwnFixture.u 7))

#guard inspectRetained true && inspectRetained false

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
    storeHandles first.store == [o] && last.ended == some [.owned (OwnFixture.u 0)] &&
    handlesGiven last.trace o == 1 && handlesEnded last.trace o == 0 &&
    (stateHandles last.store).isEmpty && input.callerHandles last.store == [o] &&
    OwnFixture.endedOrKept last.trace last.store (last.objects.map Prod.fst) input (returnedHandles last.ended)

#guard scalarBalance

namespace ReturnedFrozen

open OwnFixture

-- The caller keeps one handle and passes two more of the same object.
-- A status precedes both returned handles.
private def input : EntryStart :=
  { args := [("a", .owned (.handle ([], 0))), ("b", .owned (.handle ([], 0)))]
    caller := [("k", .handle ([], 0))]
    objects := [⟨.frozen, 3, u 7, releaseWalk OwnFixture.cells "u64"⟩] }

private def program : Lowered :=
  { prog := [{ params := [("a", "Shared", .own), ("b", "Shared", .own)]
               results := ["Status", "Shared", "Shared"]
               nodes := [nd [.ret [.leaf (lit (status 0)), .leaf (mv (B "a")), .leaf (mv (B "b"))] none] []] }] }

#guard startCheck EntryStartTesting.frozenCells (bodyOf program) input (fun _ => "Shared") (fun _ => "u64")
#guard
  let m := ran program input
  let o : ObjId := ([], 0)
  let h := Held.owned (.handle o)
  let balance := fun vs => endedOrKept m.trace m.store (m.objects.map Prod.fst) input (returnedHandles vs)
  m.ended == some [.owned (status 0), h, h] && returnedHandles m.ended == [o, o] &&
    input.callerHandles m.store == [o] && handlesGiven m.trace o == 3 && handlesEnded m.trace o == 0 &&
    balance m.ended && !balance (some [.owned (status 0), h]) && !balance (some [.owned (status 0), h, h, h])

#guard handlesOf program input == (true, [0, 0])

end ReturnedFrozen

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
  let linked := (traceFrom l.code p.env input).map machineOf
  if !direct then
    let [((start,parent,creator), (_,_,[result]))] := SuppliedCallConditions.definitionRuns l linked 0
      | return false
    let some d := p.declared l.src "shared_new#0" | return false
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
    (by decide) trivial trivial rfl rfl a rfl ⟨rfl, rfl⟩).1 0 (.one first)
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

namespace LastOnly

-- Isolate physical comparisons even though EFF-2 rejects this body.
-- Keep the signature, caller handle, capacity and machine row fixed.
private def program : SuppliedCallStates.Prog :=
  { what := "declare a last-slot write without executing it"
    text := FirstCaseCorners.textOf [
      "fn main(w: &Slots<u64, 2>) -> result: u64 writes(w.last) {",
      "  return 0_u64;", "}"]
    tys := [("w", .ref (.one window))]
    parts := [("main", [("w", { path := [], selection := .window "last" })])] }

private def body : Body Ty :=
  { params := [("w", window, .ref)], results := [.u64], row := [⟨.writes, ⟨"w", []⟩⟩] }

private def input (full : Bool) : EntryStart :=
  let slots := if full then two else OwnFixture.storage 0 2 0 [none, none]
  { args := passes "w" frozenValue
    caller := [("k", .handle ([], 0))]
    objects := [⟨.frozen, 1, slots, releaseWalk actual window⟩] }

private def lastWrite := Probe.Calls.ent .writes "w" [.part .last]

private def boundary : Boundary Ty RelClause :=
  ⟨[⟨"w", .ref, window⟩], [.u64], [lastWrite], false, [], [], false, false⟩

-- Returning the literal has no reference accesses at any node.
private def literalReturn : BodyView Ty :=
  { nodes := [.other], statements := [0], entry := 0, normalExit := 2,
    returnSink := 1, vertices := 3, succ := fun i => if i == 0 then [1] else [],
    contributes := fun _ => [] }

#guard resolved.sameRow boundary.row body.row
#guard eff1Check boundary.params boundary.row == some ⟨0, .lengthMissing 0⟩
#guard eff2Check [] boundary literalReturn == some (.unexhibited lastWrite)

example (full : Bool) (σ : StateSetting) (own : σ.Ty → Option Ty) (hist : σ.History) (s : Store) :
    StartFormed actual (some body) (input full) (StatesMeet (σ := σ) own hist s (input full)) := by
  refine startFormed_meets_of_check (callerTy := fun _ => Ty.prelude "Frozen" [window])
    (objectTy := fun _ => window) (by cases full <;> decide +kernel) ?_ ?_
  · intro i obj get
    match i with
    | 0 => cases get; rfl
    | _ + 1 => cases get
  · intro i obj get kind
    match i with
    | 0 => cases get; cases kind
    | _ + 1 => cases get

-- The saved argument still gives the static window root in both cases.
-- Thus the unfrozen field alone rules out this input, whatever types the
-- arguments are given.
example (full : Bool) (rt : Root → Option Ty) (support : String → Held → Prop) :
    ¬ EntryArguments actual { roots := (input full).roots } rt body (input full).act (input full).args
      support := by
  intro args
  exact args.unfrozen frozenValue List.mem_cons_self ([], 0) rfl

-- Support observations can still be present when there is no last slot.
-- No place on any root can then supply the partialWrites witness.
example {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} {ps : List ComparedPart}
    (result : comparisonParts σ sig a.entry (entryFrame σ sig a).roots = some ps)
    (empty : ps.filter (·.writes) = []) :
    WritesNoFrozen σ sig a ∧ ∀ q, ¬ EntryWriteObserved σ sig a q := by
  have no : ∀ p ∈ ps, p.writes = true → False := by
    intro p mem flag
    have hit : p ∈ ps.filter (·.writes) := List.mem_filter.mpr ⟨mem, flag⟩
    rw [empty] at hit
    cases hit
  constructor
  · intro parts eq p mem flag
    obtain rfl := Option.some.inj (eq.symm.trans result)
    exact (no p mem flag).elim
  · intro q seen
    obtain ⟨p, mem, flag, _⟩ := seen.compared result
    exact no p mem flag

private def compareLast (full : Bool) : Option (Bool × List Place) := do
  let l ← program.linked
  let m := startWith (siteCodeOf ⟨l.src, l.prm⟩) (input full)
  let st ← m.strand? []
  let f ← st.frames.head?
  let a := arrivalRead program.setting ValidityDigest.ofTrace referentBinding none [] f m
  let (params, contract, _) ← program.written l.src "main"
  let sig : EntrySig program.setting := { fn := "main", params, contract, ctx := {} }
  guard (sig.formed && SafetyControls.meetsChecked sig (input full).args a)
  guard (writeEntryPlaces m.store body f.act == [frozenValue])
  let ps ← comparisonParts program.setting sig a.entry (entryFrame program.setting sig a).roots
  return (SafetyControls.writesChecked sig a, (ps.filter (·.writes)).map (·.place))

#guard compareLast false == some (true, [])
#guard compareLast true == some (false, [frozenValue.below [Layout.slots, 1]])

end LastOnly

namespace IntervalWrite

-- The endpoints are arguments, so the static write names the whole
-- window for every interval. Only 0..1 selects its one element.
-- As in LastOnly the body exhibits no write, and EFF-2 rejects it.
private def one := sized "Slots" 1
private def element (q : Place) := q.below [Layout.slots, 0]

private def program : SuppliedCallStates.Prog :=
  { what := "declare a write of an interval without executing it"
    text := FirstCaseCorners.textOf [
      "fn main(w: &Slots<u64, 1>, lo: u64, hi: u64) -> result: u64 writes(w[lo..hi]) {",
      "  return 0_u64;", "}"]
    spelled := [("Slots<u64,1>", one)]
    tys := [("w", .ref (.one one)), ("lo", .owned .u64), ("hi", .owned .u64)]
    parts := [("main", [("w", { path := [], selection := .interval "lo" "hi" })])] }

private def body : Body Ty :=
  { params := [("w", one, .ref), ("lo", .u64, .own), ("hi", .u64, .own)]
    results := [.u64], row := [⟨.writes, ⟨"w", []⟩⟩] }

private def check (q : Place) (hi : Nat) : Option (Bool × List Place) := do
  let v := OwnFixture.storage 1 1 0 [some (OwnFixture.u 7)]
  let args := [("w", Held.ref q), ("lo", .owned (OwnFixture.u 0)), ("hi", .owned (OwnFixture.u hi)),
    (entryName "w", Held.ref q)]
  let start : EntryStart := if q == frozenValue then
      { args, caller := [("k", .handle ([], 0))],
        objects := [⟨.frozen, 1, v, releaseWalk actual one⟩] }
    else { args, caller := [("x", v)] }
  let ct := fun _ : String => if q == frozenValue then Ty.prelude "Frozen" [one] else one
  guard (startCheck actual body start ct (fun _ => one))
  let l ← program.linked
  let m := startWith (siteCodeOf ⟨l.src, l.prm⟩) start
  let st ← m.strand? []
  let f ← st.frames.head?
  let a := arrivalRead program.setting ValidityDigest.ofTrace referentBinding none [] f m
  let (params, contract, _) ← program.written l.src "main"
  let sig : EntrySig program.setting := { fn := "main", params, contract, ctx := {} }
  guard (sig.formed && SafetyControls.meetsChecked sig args a)
  guard (writeEntryPlaces m.store body f.act == [q])
  let ps ← comparisonParts program.setting sig a.entry (entryFrame program.setting sig a).roots
  return (SafetyControls.writesChecked sig a, (ps.filter (·.writes)).map (·.place))

#guard [frozenValue, lent "x"].all fun q => check q 0 == some (true, [])
#guard check frozenValue 1 == some (false, [element frozenValue])
#guard check (lent "x") 1 == some (true, [element (lent "x")])

end IntervalWrite

namespace FilledInterval

-- fill and write_interval of range2-pos-call-interval-keeps-outside-element.wf,
-- both bodies unchanged. The second is named main, where a run starts.
private def ty := sized "Slots" 4
private def window (n : Nat) : Owned :=
  OwnFixture.storage 1 4 0 [some (OwnFixture.u n), none, none, none]

private def program : SuppliedCallStates.Prog :=
  { what := "fill the interval a caller chooses"
    text := FirstCaseCorners.textOf [
      "fn fill(part: &[u64]) -> result: unit writes(part) {",
      "  for (k in 0_u64..part^.len) {",
      "    set part^[k] = 9_u64;",
      "  }",
      "  return unit;", "}", "",
      "fn main(rows: &Slots<u64, 4>, lo: u64, hi: u64) -> result: unit writes(rows[lo..hi]) contract {",
      "  requires lo <= hi;",
      "  requires hi <= rows^.len;",
      "} {",
      "  doc \"EFF-5 substitutes both by-value endpoints into the effect-row interval.\";",
      "  fill(part: &rows^[lo..hi]);",
      "  return unit;", "}"]
    tys := [("rows", .ref (.one ty)), ("lo", .owned .u64), ("hi", .owned .u64)]
    through := [("fill", ["part"])]
    parts := [("main", [("rows", { path := [], selection := .interval "lo" "hi" })])]
    -- The rows read one length, that of the run part names.
    typed := fun prm => { prm with
      measure := fun _ s => if s.tokens.any (·.text == "len") then some .elements else none } }

private def body : Body Ty :=
  { params := [("rows", ty, .ref), ("lo", .u64, .own), ("hi", .u64, .own)]
    results := [.unit], row := [⟨.writes, ⟨"rows", []⟩⟩] }

private def target (frozen : Bool) : Place := if frozen then frozenValue else lent "x"

/-- One element, behind a frozen handle the caller keeps or in a binding of
the caller. The interval is 0..1 where `selects`, and 0..0 otherwise. -/
private def input (frozen selects : Bool) : EntryStart :=
  { args := [("rows", .ref (target frozen)), ("lo", .owned (OwnFixture.u 0)),
      ("hi", .owned (OwnFixture.u (if selects then 1 else 0))), (entryName "rows", .ref (target frozen))]
    caller := if frozen then [("k", .handle ([], 0))] else [("x", window 7)]
    objects := if frozen then [⟨.frozen, 1, window 7, releaseWalk actual ty⟩] else [] }

-- Both intervals have the same static cover, so the unfrozen field refuses
-- the frozen window even where the interval is empty.
example (selects : Bool) (rt : Root → Option Ty) (support : String → Held → Prop) :
    ¬ EntryArguments actual { roots := (input true selects).roots } rt body (input true selects).act
      (input true selects).args support := by
  intro args
  exact args.unfrozen frozenValue (by cases selects <;> decide +kernel) ([], 0) rfl

/-- What the entry allows and the places its row writes. An allowed entry
runs to its end, where only a selected element has changed. -/
private def check (frozen selects : Bool) : Except String (Bool × List Place) := do
  let need : Bool → String → Except String Unit := fun ok what => unless ok do throw what
  let q := target frozen
  let start := input frozen selects
  let ct := fun _ : String => if frozen then Ty.prelude "Frozen" [ty] else ty
  need (startCheck actual body start ct (fun _ => ty)) "the start is not typed"
  let some l := program.linked | throw "the program does not link"
  let ms := traceFrom l.code program.env start
  let some m := ms.head?.map machineOf | throw "no first machine"
  let some f := (m.strand? []).bind (·.frames.head?) | throw "no entry frame"
  let a := arrivalRead program.setting ValidityDigest.ofTrace referentBinding none [] f m
  let some (params, contract, _) := program.written l.src "main" | throw "no declaration"
  let sig : EntrySig program.setting := { fn := "main", params, contract, ctx := {} }
  let frame := entryFrame program.setting sig a
  need sig.formed "the signature is not formed"
  need (SafetyControls.meetsChecked { sig with contract := { contract with requires := [] } } start.args a)
    "the arguments do not meet the parameters"
  need (contract.requires.map (decideStated program.setting.toRelSetting frame) == [true, true])
    "a requirement does not hold"
  need (writeEntryPlaces m.store body f.act == [q]) "another static cover"
  let some ps := comparisonParts program.setting sig a.entry frame.roots | throw "no compared parts"
  need (ps.any fun p => p.support && !p.writes && p.place == q) "the window is no support"
  let allowed := SafetyControls.writesChecked sig a
  if allowed then
    let some last := ms.getLast? | throw "no last machine"
    need (last.ended == some [.owned .unit]) s!"no end after {ms.length} machines"
    need (last.store.get? q == some (.owned (window (if selects then 9 else 7)))) "another window at the end"
  return (allowed, (ps.filter (·.writes)).map (·.place))

#eval show IO Unit from do
  for (frozen, selects) in [(true, false), (true, true), (false, false), (false, true)] do
    let want := (!(frozen && selects), if selects then [(target frozen).below [Layout.slots, 0]] else [])
    match check frozen selects with
    | .error why => throw (IO.userError s!"frozen {frozen}, selects {selects}: {why}")
    | .ok got => unless got == want do
        throw (IO.userError s!"frozen {frozen}, selects {selects}: allowed {got.1}, {got.2.length} places written")

end FilledInterval

namespace PayloadWrite

-- The access projection of change_content in
-- set1-neg-rhs-writes-the-payload-content.wf. Keep the match and both
-- arms in the view even when the entry tag selects the first arm.
private def ty := Ty.option .u64
private def region : RowRegion := { path := [.payload "Some" "value"] }

private def program : SuppliedCallStates.Prog :=
  { what := "write only the selected Some payload"
    text := FirstCaseCorners.textOf [
      "fn main(cell: &Option<u64>) -> result: u64 reads(cell), writes(cell.Some.value) {",
      "  match &cell^ {",
      "    None() => { return 0_u64; }",
      "    Some(value: inner) => { set inner^ = 41_u64; return 11_u64; }",
      "  }", "}"]
    spelled := [("Option<u64>", ty)]
    tys := [("cell", .ref (.one ty)), ("inner", .ref (.one .u64))]
    reads := [("main", [("cell", { path := [] })])]
    parts := [("main", [("cell", region)])] }

open Probe.Calls in
private def boundary : Boundary Ty RelClause :=
  ⟨[⟨"cell", .ref, ty⟩], [.u64],
    [ent .reads "cell" [], ent .writes "cell" [.payload "Some" "value"]],
    false, [], [], false, false⟩

private def view : BodyView Ty :=
  { nodes := [.other, .other, .other, .other], statements := [0, 1, 2, 3],
    entry := 0, normalExit := 5, returnSink := 4, vertices := 6,
    succ := fun i => match i with
      | 0 => [1, 2] | 1 | 3 => [4] | 2 => [3] | _ => []
    contributes := fun i => match i with
      | 0 => [⟨false, ⟨.refParam "cell", []⟩⟩]
      | 2 => [⟨true, ⟨.refParam "cell", [.payload "Some" "value"]⟩⟩]
      | _ => [] }

private def body : Body Ty :=
  { params := boundary.bodyParams, results := [.u64],
    row := [⟨.reads, ⟨"cell", []⟩⟩, ⟨.writes, ⟨"cell", [.payload 1 0]⟩⟩] }

private def paths : OverlapAt Ty :=
  { resolved with resolve := fun p => match p.steps with
      | [] => some (.path ⟨p.root, []⟩)
      | [.payload "Some" "value"] => some (.path ⟨p.root, [.payload 1 0]⟩)
      | _ => none }

#guard eff1Check boundary.params boundary.row == none
#guard eff2Check [] boundary view == none
#guard paths.sameRow boundary.row body.row

private def declaration (active : Bool) : ConstItem :=
  { name := "found", ty, value := if active then
      .construct ty (some "Some") ["value"] [.num 7 .u64]
    else .construct ty (some "None") [] [] }

-- A named source argument that writes found is refused by CONST-2.
-- The external entry is checked separately below.
#guard [false, true].all fun active =>
  let items := [declaration active]
  (judgeConst2 (Inventory.of []) { items }).accepts &&
    !(judgeConst2 (Inventory.of []) { items, writes := ["found"] }).accepts

private def named : Place := ⟨.constant "found", []⟩

-- Use the actual initial store and entry events. The constant is supplied
-- to startAt, outside the caller's bindings and the object registry.
private def check (q : Place) (active : Bool) : Option (Bool × List Place) := do
  let v : Owned := if active then .agg false 1 (.full (OwnFixture.u 7) .nil) else .agg false 0 .nil
  let args := passes "cell" q
  let start : EntryStart := if q == frozenValue then
      { args, caller := [("k", .handle ([], 0))],
        objects := [⟨.frozen, 1, v, releaseWalk actual ty⟩] }
    else if q == named then { args }
    else { args, caller := [("x", v)] }
  let ct := fun _ : String => if q == frozenValue then Ty.prelude "Frozen" [ty] else ty
  let items := if q == named then [declaration active] else []
  let constants := evalConsts (Inventory.of []) [] items
  guard (startCheck actual body start ct (fun _ => ty) constants)
  let consts := constants.map fun x => (x.1, x.2.2)
  let l ← program.linked
  let (params, contract, _) ← program.written l.src "main"
  let sig : EntrySig program.setting := { fn := "main", params, contract, ctx := {} }
  let initial := Machine.startAt (Code.entry l.code) consts start
  let m := machineOf initial
  let st ← m.strand? []
  let f ← st.frames.head?
  let a := arrivalRead program.setting ValidityDigest.ofTrace referentBinding none [] f m
  guard (sig.formed && SafetyControls.meetsChecked sig args a)
  guard (a.place (referentName "cell") == some q && a.entry.get? q == some (.owned v))
  guard (writeEntryPlaces m.store body f.act == [q.below [0]])
  -- A listed write under a constant excludes nothing. Its base still
  -- has the parameter's type in the store the entry starts with.
  guard (RowEdit.selectionTyped actual m.store (startRootTy constants ct (fun _ => ty)) ty (.one q))
  let observations := region.parts program.setting (fun _ => none) (.owned ty) (some v) false
  let tag ← observations.head?
  guard (tag.support && tag.path.isEmpty && tag.number == some (if active then 1 else 0))
  let ps ← comparisonParts program.setting sig a.entry (entryFrame program.setting sig a).roots
  let allowed := SafetyControls.writesChecked sig a
  if allowed then
    let last ← (walk l.code program.env initial 64 ⟨initial, .refl _⟩).getLast?
    guard (last.val.ended == some [.owned (OwnFixture.u (if active then 11 else 0))])
    if active then
      guard (last.val.store.get? (q.below [0]) == some (.owned (OwnFixture.u 41)))
    else
      guard (last.val.store.get? q == some (.owned v))
  return (allowed, (ps.filter (·.writes)).map (·.place))

#guard [frozenValue, named, lent "x"].all fun q => check q false == some (true, [])
#guard [frozenValue, named].all fun q => check q true == some (false, [q.below [0]])
#guard check (lent "x") true == some (true, [(lent "x").below [0]])

end PayloadWrite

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
  -- The static path of w.last stops at w. Its physical write is
  -- below that path. The length write also shares the root.
  let parts ← comparisonParts state.chapterSetting sig m.store roots
  guard ((startWrites pairBody (pair separate)).contains a)
  guard (parts.any fun p => p.writes && p.place == a.below [Layout.slots, 1])
  guard (parts.all fun p => !p.writes || (p.place.root == a.root && !p.place.covers a))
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

end TrustedStarts
