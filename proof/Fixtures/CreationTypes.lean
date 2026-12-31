import Fixtures.HandleOrigins
import Fixtures.MemberStores
import Whitefoot.CreationTypes
import Whitefoot.LiveRootTypes

/-! # Calling the entry with all three object kinds -/

namespace Probe.HandleOrigins

open Kernel OwnFixture.EntryArguments OwnFixture.EntryStartTesting

local instance : DecidableEq Ty := Ty.decEq

private def frozen : StartObject := ⟨.frozen, 1, .int 64 false 7, releaseWalk actual .u64⟩
private def decision := Ty.prelude "DecisionState" []
private def cell : StartObject := ⟨.word, 1, .agg false 0 .nil, releaseWalk actual decision⟩
private def mixed : EntryStart :=
  { caller := [("f", .handle ([], 0)), ("d", .handle ([], 1)), ("s", .handle ([], 2))]
    objects := [frozen, cell, inside] }

private def ct (x : String) : Ty :=
  if x == "f" then .prelude "Frozen" [.u64] else if x == "d" then .prelude "DecisionCell" [] else shared
private def ot (i : Nat) : Ty := if i == 1 then decision else .u64

private theorem typed : StartTyped actual (some {}) [] mixed ct ot where
  objects := by
    intro i x get
    match i with
    | 0 | 1 | 2 => cases get; exact ⟨by decide +kernel, rfl⟩
    | _ + 3 => cases get
  caller := by
    intro x v mem
    simp only [mixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  args := by intro b eq x t mem; cases eq; cases mem
  refs := by intro b eq x t mem; cases eq; cases mem

private theorem acceptedStart : StartFormed actual (some {}) mixed where
  formed := formed_of_check (by decide +kernel)
  kept := by intro b eq; cases eq; intro x t h mem; cases mem
  typed := ⟨ct, ot, typed, trivial⟩

private def program : Started Script :=
  ⟨⟨[[fun _ => .finish (.goto (0, 1)), fun _ => .finish (.ret [])]]⟩, mixed, acceptedStart.formed⟩

private def initial (k q : ObjKind) : CreationList Ty :=
  [(([], 0), k, .u64), (([], 1), q, decision), (([], 2), .shared, .u64)]
private def nodes : NodeMap Pt Ty := { node := fun _ => none, object := fun i => some (ot i) }

private theorem listed : EntryCreationTypes mixed nodes ot (initial .frozen .word) where
  read := by intros; rfl
  listed := by
    intro o k t
    constructor
    · intro h
      simp only [initial, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨0, frozen, rfl, rfl, rfl, rfl⟩
      · exact ⟨1, cell, rfl, rfl, rfl, rfl⟩
      · exact ⟨2, inside, rfl, rfl, rfl, rfl⟩
    · rintro ⟨i, x, get, rfl, rfl, rfl⟩
      match i with
      | 0 => cases get; exact .head _
      | 1 => cases get; exact .tail _ (.head _)
      | 2 => cases get; exact .tail _ (.tail _ (.head _))
      | _ + 3 => cases get

private theorem suppliedTypes : EntryHandleTypes actual mixed (initial .frozen .word) ct ot (some {}) where
  args := by intro x v mem; cases mem
  caller := by
    intro x v mem o has
    simp only [mixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      obtain rfl := List.mem_singleton.mp has
    · exact ⟨(.frozen, .u64), .head _, .head _⟩
    · exact ⟨(.word, decision), .head _, .tail _ (.head _)⟩
    · exact ⟨(.shared, .u64), .head _, .tail _ (.tail _ (.head _))⟩
  objects := by
    intro i x get o has
    match i with
    | 0 | 1 | 2 => cases get; cases has
    | _ + 3 => cases get

private theorem first : CreationTypesAt (Machine.start program : Machine Pt) (initial .frozen .word) :=
  CreationTypesAt.start (c := program) listed

example : ¬ EntryCreationTypes mixed nodes ot (initial .shared .word) := by
  intro h
  have mem := (h.listed ([], 0) .frozen .u64).mpr ⟨0, frozen, rfl, rfl, rfl, rfl⟩
  simp [initial] at mem

example : ¬ EntryCreationTypes mixed nodes ot (initial .frozen .shared) := by
  intro h
  have mem := (h.listed ([], 1) .word decision).mpr ⟨1, cell, rfl, rfl, rfl, rfl⟩
  simp [initial] at mem

/- The finite checker conservatively rejects every word at entry. Check
the actual universal walk obligation, including ill-typed bare values. -/
example (i : Nat) (x : StartObject) (get : mixed.objects[i]? = some x) :
    match x.kind with
    | .shared => True
    | .frozen => (x.walk x.value).Perm x.value.handles ∧
        (Machine.start program : Machine Pt).holdsShared (.owned x.value) = false
    | .word => x.value.handles = [] ∧ ∀ w : Owned, w.handles = [] → x.walk w = [] := by
  match i with
  | 0 => cases get; exact ⟨.refl _, rfl⟩
  | 1 => cases get; exact ⟨rfl, fun _ h => ReleaseWalks.releaseWalk_bare (tc := actual) (t := decision) h⟩
  | 2 => cases get; trivial
  | _ + 3 => cases get

private theorem sharedObject : HandleObjects actual shared := by
  intro u path _
  cases path with
  | refl => exact ⟨(.shared, .u64), rfl⟩
  | step plain _ _ => cases plain

example : (actual.state (ct "s")).isSome = true := by
  have good : HandleTypes.GoodHeld actual (initial .frozen .word) shared (.owned (.handle ([], 2))) := by
    intro o a mem
    change (o, a) ∈ [(([], 2), ObjKind.shared, Ty.u64)] at mem
    exact .tail _ (.tail _ mem)
  exact first.shared (u := shared) (l := []) (o := ([], 2)) sharedObject good rfl rfl rfl
    (first.kinds _ _ .u64 (.tail _ (.tail _ (.head _))))


#guard (stepAt program {} (Machine.start program) (.strand [])).isSome

example {m : Machine Pt} (step : stepAt program {} (Machine.start program) (.strand []) = some m) :
    CreationTypesAt m (initial .frozen .word) :=
  first.kept (.refl _) step

example : ∃ h k t, actual.object h = some (k, t) ∧ (([], 2), k, t) ∈ initial .frozen .word :=
  HandleOrigin.held_type suppliedTypes (by decide +kernel)

private def pair : TypeCells Ty :=
  { actual with fields := fun _ => [.u64, shared], variants := fun _ => [] }
private def pairTy := Ty.prelude "Option" [.u64]
private def remaining : Owned := .agg false 0 (.vacant (.full (.handle ([], 2)) .nil))

#guard fitsTyExcept pair pairTy remaining [[0]] && !fitsTy pair pairTy remaining
#guard !fitsTyExcept pair pairTy remaining [[1]]
#guard !(fitsTy actual (.prelude "Option" [shared]) (.agg false 0 (.full (.handle ([], 2)) .nil)))

example : ∃ u, typeAtPath pair pairTy remaining [1] = some u ∧ pair.handle u = true :=
  HandleOrigin.fit_path (n := remaining.size + 1) (ex := [[0]]) (o := ([], 2))
    (by decide +kernel) (by intro p h; obtain rfl := List.mem_singleton.mp h; decide) rfl

end Probe.HandleOrigins

namespace Probe.HandleOrigins

open Kernel

/-- The same declaration type is used for an unresolved access, for a
resolved one and for the typed handle positions in the store. -/
example {Q T : Type} {c : Started SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} {den : Machine SourcePt → Frame SourcePt → PlaceReading Q}
    {tc : TypeCells T} {typeOf : Q → Option T} {outside : T → Prop}
    {rootTy : Machine SourcePt → Root → Option T}
    {track : Machine SourcePt → CreationList T → Prop} {initial : CreationList T}
    (answers : AnswersFollowTypes J tc typeOf outside)
    (writes : MemberWritesTyped c env views den tc typeOf outside rootTy)
    (start : CreationTypesAt (Machine.start c : Machine SourcePt) initial)
    (history : AfterRaceFree c env fun m => CreationHistory c env m track initial)
    (roots : ∀ m H, track m H → HandleOrigin.RootEvidence tc rootTy m H)
    (permitted : PermittedLaunches c env J views (Machine.start c)) (formed : SitesFormed c.code)
    (read : ViewsHaveTheirMembers c.code J views) (cells : CellsStandForThemselves c env views den)
    (positions : LaunchWordsApart c env J views den) {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (free : ¬ Race m.trace) :
    ViewsTellHandles c env J (viewsAt c views m) (denotesAt c env den m) m ∧
      LaunchValuesCovered c env J (viewsAt c views m) (denotesAt c env den m) m :=
  siteCode_handleViews answers writes (HandleOrigin.handlesLie start history roots)
    permitted formed read cells positions reach free

end Probe.HandleOrigins

namespace ArgumentRuns.MemberStores

open Kernel
open Probe (Pt)

/-- A declaration that depends on a sibling's frame changes while the
owner and its value stay put. The fixed declaration also covers a binding
that does not hold a value yet. -/
private def compareDeclarations : Option Bool := do
  let m ← advance (Machine.start code) []
  let m ← advance m []
  let m ← advance m [0]
  let a ← advance m [1]
  let b ← advance a [1]
  let depends := fun (u : Machine Pt) => if u.store.acts == a.store.acts then "u64" else "unit"
  let live := fun (u : Machine Pt) => u.store.acts.contains ([], 0)
  return live a && live b && a.store.root? root.root == b.store.root? root.root &&
    a.store.root? (.binding ([], 0) "later") == none &&
    (stepEvents a b).isEmpty && depends a != depends b

#guard compareDeclarations == some true

private def emptyRoot := Root.binding ([], 0) "later"
private def externalAt (m : Machine Pt) (r : Root) : Prop :=
  m = Machine.start code ∧ r = emptyRoot

private def declared (_ : Machine Pt) (r : Root) : Option String :=
  if r == emptyRoot then some "u64" else none

private theorem declaration :
    LiveRootTypes code env declared (fun m r t => declared m r = some t) where
  reads := by intros; rfl
  survives := by intro m n s _ _ r _ _ t h; exact h
  silent := by intro m n s _ _ _ r _ _ t h; exact h
  alike := by intros; rfl

example {a b c d : Machine Pt} {i : Nat}
    (same : AccessComparison.Agreement code env a b c d i emptyRoot)
    (live : emptyRoot.inLifetime a) : emptyRoot.inLifetime c ∧ declared c emptyRoot = some "u64" :=
  declaration.transfer same live rfl

private def unresolved (outside : String → Prop) :=
  MemberDeclarationTypes OwnFixture.cells (fun (_ : String) => none) outside declared externalAt
    (fun _ _ _ => False)

example : unresolved (fun t => t = "u64") := by
  constructor
  · rintro m r ⟨rfl, rfl⟩
    exact ⟨by change ([], 0) ∈ (Machine.start code : Machine Pt).store.acts; decide +kernel,
      "u64", rfl, rfl⟩
  · intro m q p no; cases no

example : ¬ unresolved (fun t => t = "unit") := by
  intro law
  obtain ⟨_, t, read, rfl⟩ := law.roots (Machine.start code) emptyRoot ⟨rfl, rfl⟩
  exact (by decide : ("u64" : String) ≠ "unit") (Option.some.inj read)

end ArgumentRuns.MemberStores
