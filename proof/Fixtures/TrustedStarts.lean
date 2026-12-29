import Fixtures.CalleeNames
import Fixtures.SuppliedCallConditions
import Fixtures.EntryStartTesting
import Fixtures.SafetyControls
import Fixtures.ArgumentPaths
import Whitefoot.TypeProof.ActualCells
import Whitefoot.HandlePremises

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
    (typed : StartTyped actual entry (retained true) ct ot)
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
    (.refl m) running rfl mark decl meets).1 whyUnlinked stuck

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
  return sourceEntry nullary l input m && last.ended == some (.owned (OwnFixture.u 0)) &&
    last.store.get? ⟨.frozen ([], if hidden then 1 else 0), []⟩ ==
      some (.owned (if hidden then .handle ([], 0) else OwnFixture.u 7))

#guard inspectRetained true && inspectRetained false

private def given : EntryStart :=
  { args := [("h", .owned (.handle ([], 0)))]
    objects := [⟨.shared, 1, codeV 5, releaseWalk actual byte⟩] }

example : given.Formed := formed_of_check (by decide +kernel)

private def test (direct : Bool) : SuppliedCallStates.Prog :=
  { what := "close the only handle", env := ends 0 5
    text := if direct then
      (startedClose.replace "main()" "main(h: Shared<u8>)").replace
        "  let h = shared_new::<u8>(value: 5_u8);\n" ""
      else startedClose
    picks := if direct then closePicks.drop 1 else closePicks
    tys := [("h", .owned (shared byte)), ("r", .owned (optional byte)), ("n", .owned byte), ("v", .owned byte)] }

private def meetsAt (p : SuppliedCallStates.Prog) (l : Linked) (name : String)
    (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Bool :=
  ((p.declared l.src name).any fun d =>
    let sig : EntrySig p.setting := { fn := name, params := d.ctx.params.map fun (x,t) => (x,t,false)
                                      contract := d.contract, ctx := d.ctx }
    let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none s f m
    let args := d.ctx.params.filterMap fun (x, _) => (m.store.get? (.binding f.act x)).map (x, ·)
    SafetyControls.meetsChecked sig args a)

/-- Inspect each ready row of the child on the linked code. Local
bindings cannot be PassedIn, and a close continues in the same instance. -/
private def closeRows (l : Linked) (ms : List (Machine SourcePt)) (child : StrandId)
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
      | .close _ _ next => layout.supplied (LinkedPoints.pointOf next) == some fn
      | .ret rs => rs.length == 1
      | _ => false
    | _ => false

/-- Check the first missing definition on the source machine, and the
same source linked with the actual supplied definitions. -/
private def inspectClose (direct : Bool) : Bool := Id.run do
  let p := test direct
  let some l := p.linked | return false
  let input := if direct then given else {}
  let c := siteCodeOf ⟨l.src, l.prm⟩
  let layout := CalleeNames.layoutOf l
  let bare := traceFrom c p.env input
  unless bare.head?.any (sourceEntry p l input) do return false
  let linked := (traceFrom l.code p.env input).map machineOf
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
  return !child.isEmpty && closeRows l linked child frame.act fn && layout.entry fn == some frame.point && layout.supplied frame.point == some fn &&
    layout.site frame.point == none && !l.src.has frame.point && l.src.has l.src.entryPt &&
    meetsAt p l fn entry child frame && typedHeld p.setting (.owned v) d.resultTy &&
    d.contract.ensures.isEmpty && closedState? p.setting.toRelSetting d.resultTy v == some (codeV 5) &&
    pending && delivered && linked.getLast?.any fun last =>
      last.ended.isSome && hostCalls last.trace.toList == [("std::process::exit_status", [codeV 5])]

#guard inspectClose false
#guard inspectClose true

/-! A reference to the last occupied slot, the first spare slot and the
first slot past capacity. All three have the same admitted root. -/
private def element (i : Nat) : EntryStart :=
  { caller := [("k", OwnFixture.storage 3 4 0
      [some (OwnFixture.u 1), some (OwnFixture.u 2), some (OwnFixture.u 3), none])]
    args := passes "r" (slotOf i) }

private def selected (i : Nat) : Bool :=
  startSelects actual (element i) (fun _ => sized "Slots" 4) (fun _ => .unit)
    { params := [("r", .u64, .ref)] } "r" .u64 (.ref (slotOf i))

#guard [2,3,4].all fun i => formedCheck (element i)
#guard [2,3,4].all selected

private def captured (i : Nat) : Bool :=
  captureTyped (test false).setting (.owned .u64) none { roots := (element i).roots }
    (slotOf i) (.ref (slotOf i))

#guard [2,3,4].map captured == [true, false, false]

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

private def typedPair (separate : Bool) : Bool :=
  let input := pair separate
  let b : Body Ty := { params := [("v", .u64, .ref), ("w", window, .ref)],
                        row := [⟨.reads, ⟨"v", []⟩⟩, ⟨.writes, ⟨"w", []⟩⟩] }
  let caller := fun (x : String) => if x == "a" then window else Ty.u64
  formedCheck input && input.caller.all (fun (x,v) => startValue actual [] (fun _ => .unit) (caller x) v) &&
    b.params.all fun (x,t,_) => (input.args.lookup x).any fun h =>
      startSelects actual input caller (fun _ => .unit) b x t h

#guard typedPair false && typedPair true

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
private def shrink : Boundary Ty RelClause :=
  ⟨[⟨"v", .ref, .u64⟩, ⟨"w", .ref, window⟩], [.u64],
    [ent .reads "v" [], ent .writes "w" [.part .last], ent .writes "w" [.measure "len"]],
    false, [], [], false⟩

private def resolved : OverlapAt Ty :=
  { tc := actual, opened := [], pr := fun _ => false
    resolve := fun p => match p.steps with
      | [] => some (.path ⟨p.root, []⟩)
      | [.part .last] => some (.path ⟨p.root, [.part window .last]⟩)
      | [.measure "len"] => some (.path ⟨p.root, [.measure Layout.len]⟩)
      | _ => none }

local instance : TypeSys Ty := L3.typeSys (Inventory.of []) fun _ _ _ => []

example (val : Valuation) (e : EntryCall Ty) :
    ¬ e.Made shrink resolved val before (pair false).act :=
  no_call (b := shrink) (o := resolved) rfl ⟨⟨.refParam "v", []⟩, by decide +kernel, rfl, rfl⟩
    ⟨⟨.refParam "w", [.part .last]⟩, by decide +kernel, rfl, rfl⟩ val e

private def pops : SuppliedCallStates.Prog :=
  { what := "two removals before a read"
    text := FirstCaseCorners.textOf [
      "fn main(v: &u64, w: &Slots<u64, 2>) -> result: u64 reads(v), writes(w.last), writes(w.len) contract {",
      "  requires w^.len == 2_u64;", "} {", "  let x = take_back(window: w);",
      "  let y = take_back(window: w);", "  return v^;", "}"]
    picks := List.replicate 2 ("take_back", [window, .u64], [])
    parts := [("main", [("w", { path := [], selection := .window "last" }),
                        ("w", { path := [], selection := .measure "len" })])] }

private def popTrace (separate : Bool) := do
  let l ← pops.linked
  let ms := traceFrom l.code pops.env (pair separate)
  let projectedRun := ms.map machineOf
  guard ([0,1].all fun i =>
    (SuppliedCallConditions.definitionRuns l projectedRun i).length == 1)
  let m ← ms.head?
  let last ← ms.getLast?
  let valid := fun (x : String) => refValid m.trace (.binding (pair separate).act x)
  let state := { pops.input with rowPaths := fun fn x =>
    if fn == "main" && x == "v" then [{ path := [] }] else pops.input.rowPaths fn x }
  let decl ← l.src.decls.find? fun (d : Tree) => d.prod == "fn_decl" && (readFn d).name == "main"
  let raw ← writtenContract decl
  let contract := raw.measures state.chapterSetting.toRelSetting
    [("v", .ref (.one .u64)), ("w", .ref (.one window))] (some (.owned .u64))
  let sig : EntrySig state.chapterSetting :=
    { fn := "main", contract, ctx := {}
      params := [("v", .ref (.one .u64), true), ("w", .ref (.one window), true)] }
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
  return (entryOK, ms.length, last.ended == some (Held.owned (OwnFixture.u 7)), stop,
    last.store.get? first == none)

#guard [nullary, test false, test true].all fun p =>
  p.linked.any fun l => (p.refusals l (p.sym l)).isEmpty

#print axioms frozen_rejected
#print axioms no_creation_lists
#print axioms stuck_entry
#print axioms no_entry_call
#guard popTrace false == some (true, 5, false,
  "a read of a place that does not exist, holds no value or does not admit it", true)
#guard popTrace true == some (true, 6, true, "other", true)

end TrustedStarts
