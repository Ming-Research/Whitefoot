import Fixtures.KernelRfl
import Fixtures.PendingTerm
import Fixtures.StepwisePaths
import Whitefoot.CallProof.Points
import Whitefoot.SourceRowsRealize

/-! # Chapter 9's view of the pending case

The bodies, boundaries and layout of `put`, `work` and `main`. A member's points
are placed whatever activation launched it: the layout reads a point with its
saved activations, values and range left out (`key`), and keeps the region and
the names it binds. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites
open Probe.RowsRealized (retList returnsHeld_list eq_single bindings_apart rowEnds_mono)

/-- Chapter 9 reads no type of this program but by its name. -/
scoped instance : TypeSys String where
  intRange _ := none
  variants _ := none
  resultParts _ := none
  rangeReferent _ := false
  step _ _ := none
  invariantReads _ _ _ := []

scoped instance : ContractReads Unit := ⟨fun _ => []⟩

/-! ## The program -/

/-- The binder of the loop, and `main`'s two arrays. -/
def binder : String := "i@[0, 0]"
def arrayA : String := "a@[0]"
def arrayB : String := "b@[1]"

/-- The element of a parameter's array at the loop's index. -/
def at_ (x : String) : CodePath := ⟨.refParam x, [.index binder]⟩
def named (x : String) : CodePath := ⟨.binding x, []⟩

def putSite : CallSite :=
  { callee := "put", args := [.ref [at_ "a"], .byValue false (some (named binder)) [] binder] }
def workSite : CallSite := { callee := "work", args := [.ref [named arrayA], .ref [named arrayB]] }

/-- `put`: its assignment, its return, the return sink and the normal exit. -/
def putBody : BodyView String where
  nodes := [.other, .ret [(.owned, "unit")], .other]
  statements := [0, 1]
  entry := 0
  normalExit := 3
  returnSink := 2
  vertices := 4
  succ i := ([[1], [2]] : List (List Nat)).getD i []
  contributes i := if i == 0 then [⟨true, ⟨.refParam "s", []⟩⟩, ⟨false, named "v"⟩] else []

/-- `work`: 0 to 4 are the loop's preheader, header, launch, end and exit; 5
reads what the nested group's members are given and 6 launches them; 7 is the
call, 8 the assignment beside it and 9 the release of the call's result; 10 is
the return, 11 the return sink and 12 the normal exit. -/
def workBody : BodyView String where
  nodes := [.other, .other, .other, .other, .other, .other, .other, .call putSite 1, .other, .other, .ret [(.owned, "unit")],
    .other]
  statements := [0, 7, 8, 10]
  entry := 0
  normalExit := 12
  returnSink := 11
  vertices := 13
  succ i := ([[1], [2, 4], [5, 3], [1], [10], [6], [7, 8], [9], [3], [3], [11]] : List (List Nat)).getD i []
  contributes i := if i == 8 then [⟨true, at_ "b"⟩, ⟨false, named binder⟩] else []

/-- `main`: 0 launches the two declarations, 1 and 2; 3 is the call of `work`
and 4 the release of its result; 5 is the return, 6 the return sink and 7 the
normal exit. -/
def mainBody : BodyView String where
  nodes := [.other, .other, .other, .call workSite 1, .other, .ret [(.owned, "u64")], .other]
  statements := [1, 2, 3, 5]
  entry := 0
  normalExit := 7
  returnSink := 6
  vertices := 8
  succ i := ([[1, 2, 3], [3], [3], [4], [5], [6]] : List (List Nat)).getD i []
  contributes i := if i == 1 then [⟨true, named arrayA⟩] else if i == 2 then [⟨true, named arrayB⟩] else []

def writes (x : String) : Entry := { cat := .writes, root := x, steps := [] }

def putF : Fn String Unit where
  name := "put"
  boundary := ⟨[⟨"s", .ref, "u64"⟩, ⟨"v", .owned, "u64"⟩], ["unit"], [writes "s"], false, [], [], false, false⟩
  body := some putBody
def workF : Fn String Unit where
  name := "work"
  boundary := ⟨[⟨"a", .ref, "Array<u64, 2>"⟩, ⟨"b", .ref, "Array<u64, 2>"⟩], ["unit"], [writes "a", writes "b"],
    false, [], [], false, false⟩
  body := some workBody
def mainF : Fn String Unit where
  name := "main"
  boundary := ⟨[], ["u64"], [], false, [], [], false, false⟩
  body := some mainBody

def prog : Prog String Unit := [putF, workF, mainF]

/-! ## The layout -/

/-- A member with what launched it left out. -/
def wipe (w : MemberAt) : MemberAt := { w with base := ([], 0), outer := [], given := [], seen := [] }

/-- A point with its saved activations, values and range left out. -/
def key (pt : SourcePt) : SourcePt :=
  { pt with caller := match pt.caller with
      | none => none
      | some (.call _) => some (.call ([], 0))
      | some (.member w) => some (.member (wipe w))
      | some (.launch range refs inner) =>
        some (.launch (range.map fun _ => (0, 0)) (refs.map fun e => (e.1, .owned .unit)) (inner.map wipe)) }

def member (fn : String) (region : SPos) : MemberAt := ⟨fn, region, ([], 0), [], [], [], []⟩

/-- The iteration, the call beside the assignment, and the assignment. -/
def iteration : MemberAt := member "work" [0, 0]
def calling : MemberAt := member "work" [0, 0, 0]
def assigning : MemberAt := member "work" [0, 0, 1]

def bothRead : List (String × Held) := [("a", .owned .unit), ("b", .owned .unit)]

def layout : List (SourcePt × String × Nat) :=
  [(⟨"put", [0], 0, none⟩, "put", 0), (⟨"put", [1], 0, none⟩, "put", 1), (⟨"put", [1], 4, none⟩, "put", 2),
   (⟨"work", [0], 0, none⟩, "work", 0), (⟨"work", [0], 2, none⟩, "work", 1),
   (⟨"work", [0], loopLaunchPhase, some (.launch (some (0, 0)) bothRead none)⟩, "work", 2),
   (⟨"work", [0], loopLaunchPhase, none⟩, "work", 3), (⟨"work", [0], leavePhase 1, none⟩, "work", 4),
   (⟨"work", [0, 0, 0], 0, some (.member iteration)⟩, "work", 5),
   (⟨"work", [0, 0, 0], 0, some (.launch none bothRead (some iteration))⟩, "work", 6),
   (⟨"work", [0, 0, 0], 0, some (.member calling)⟩, "work", 7),
   (⟨"work", [0, 0, 1], 0, some (.member assigning)⟩, "work", 8),
   (⟨"work", [0, 0, 0], discardPhase, some (.member calling)⟩, "work", 9), (⟨"work", [1], 0, none⟩, "work", 10),
   (⟨"main", [0], 0, none⟩, "main", 0), (⟨"main", [0], 0, some (.member (member "main" [0]))⟩, "main", 1),
   (⟨"main", [1], 0, some (.member (member "main" [1]))⟩, "main", 2), (⟨"main", [2], 0, none⟩, "main", 3),
   (⟨"main", [2], discardPhase, none⟩, "main", 4), (⟨"main", [3], 0, none⟩, "main", 5),
   (⟨"main", [3], 4, none⟩, "main", 6)]

/-- The end of each member. -/
def ends : List (SourcePt × String) :=
  [iteration, calling, assigning, member "main" [0], member "main" [1]].map fun w =>
    (⟨w.fn, w.region, memberReturnPhase, some (.member w)⟩, w.fn)

/-- The points at which members run. -/
def inside : List (SourcePt × String) :=
  (layout.filter fun e => (e.1.inside.isSome)).map fun e => (e.1, e.2.1)

def lookup {α : Type} (l : List (SourcePt × α)) (pt : SourcePt) : Option α :=
  (l.find? fun e => e.1 == key pt).map (·.2)

/-! ## The reading -/

/-- The cells a site's judges read, and which types have copy, which a return
reads. -/
def cellsOf : TypeCells String := { siteCells with copy := fun t => t == "u64" || t == "unit" }

def placed : RStep → StepR String
  | .field _ => .field 0
  | .payload _ _ => .payload 0 0
  | .measure _ => .measure 0
  | .part p => .part arrayCell p
  | .page _ => .page arrayCell (.at 0)
  | .index _ => .index arrayCell (.at 0)
  | .range _ _ => .range arrayCell (.at 0) (.at 1)
  | .below _ _ => .deref

/-- The loop's index in the names of a frame. -/
def indexAt (m : Machine SourcePt) (fr : Frame SourcePt) : Nat :=
  match m.store.get? (Place.binding (homeIn fr.point.inside fr.act binder) binder) with
  | some (.owned (.int _ _ n)) => n.toNat
  | _ => 0

def entryOf? (n : String) : Option SourcePt :=
  if n = "put" then some ⟨"put", [0], 0, none⟩ else if n = "work" then some ⟨"work", [0], 0, none⟩
  else if n = "main" then some ⟨"main", [0], 0, none⟩ else none

def real : Realization String SourcePt where
  site := lookup layout
  entry := entryOf?
  inMember := lookup inside
  memberEnd := lookup ends
  states _ _ := { tc := cellsOf, pr := fun _ => false, resolve := StepwisePaths.exactly placed, opened := [] }
  val m fr _ := indexAt m fr
  variantOf _ _ := none
  okTag := 0
  errTag := 1

theorem accepted : Accepted prog real.states := by
  have all : (prog.all fun f => (fnCheck prog (real.states f.name) f).isNone) = true := by decide +kernel
  exact fun f mem => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all f mem)

theorem consts : ConstArgsUnwritten prog :=
  show constArgsUnwritten prog = true by decide +kernel

theorem placedSteps : StepwisePaths.Steps placed where
  below s h := by cases s <;> first | rfl | (simp [placed] at h)
  index _ _ := rfl
  page _ _ := rfl
  range _ _ _ _ := rfl

theorem resolved : PathsResolveByStep prog real :=
  StepwisePaths.resolves placedSteps (tc := cellsOf) (fun _ _ => rfl) (fun _ _ _ => rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem no_summary : ∀ f ∈ prog, f.boundary.NamesNoSummary := by
  intro f mem
  unfold prog at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## Where a row goes on -/

def bodyOf (fn : String) : BodyView String :=
  if fn = "put" then putBody else if fn = "work" then workBody else mainBody

/-- Whether a node neither returns nor transfers, and calls only a function of
one result. -/
def isPlain : NodeView String → Bool
  | .call site _ => ((prog.fn? site.callee).any fun g => !g.host && g.boundary.results.length == 1) && !site.starts
  | .other => true
  | _ => false

/-- How a node that calls, and one that neither calls nor returns, ends. -/
def isKind (node : NodeView String) : Control SourcePt → Bool
  | .call e _ dests _ => match node with
    | .call site _ => entryOf? site.callee == some e && dests.length == 1
    | _ => false
  | .start .. | .host .. | .endExecution .. | .ret .. | .tail .. | .atomicBegin .. => false
  | _ => match node with
    | .other => true
    | _ => false

/-- Whether a member of `fn` may begin at a point. -/
def begins (fn : String) (n : SourcePt) : Bool :=
  (real.inMember n == some fn || real.memberEnd n == some fn) &&
    (((real.site n).any fun x => x.1 == fn && (reachableVertices (bodyOf fn)).contains x.2) || real.memberEnd n == some fn)

/-- Whether a row at point `pt`, at node `i`, may go on at a point. -/
def onward (fn : String) (i : Nat) (pt n : SourcePt) : Bool :=
  (((real.site n).any fun x => x.1 == fn && ((bodyOf fn).succ i).contains x.2) || real.memberEnd n == some fn) &&
    match real.inMember pt with
    | some _ => real.inMember n == some fn || real.memberEnd n == some fn
    | none => (real.inMember n).isNone && (real.memberEnd n).isNone

/-- What the layout asks of a control at point `pt`, at node `i` of `fn`. -/
structure Fit (fn : String) (i : Nat) (pt : SourcePt) (ctl : Control SourcePt) : Prop where
  kind : isKind ((bodyOf fn).node i) ctl = true
  next : ∀ n ∈ ctl.continuations, onward fn i pt n = true
  entries : ∀ n ∈ ctl.memberEntries, begins fn n = true
  stays : ctl.leaves = false

def fits (fn : String) (i : Nat) (pt : SourcePt) (ctl : Control SourcePt) : Bool :=
  isKind ((bodyOf fn).node i) ctl && ctl.continuations.all (onward fn i pt) && ctl.memberEntries.all (begins fn) &&
    !ctl.leaves

theorem Fit.of {fn : String} {i : Nat} {pt : SourcePt} {ctl : Control SourcePt} (h : fits fn i pt ctl = true) :
    Fit fn i pt ctl := by
  unfold fits at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨kind, next⟩, entries⟩, stays⟩ := h
  exact ⟨kind, List.all_eq_true.mp next, List.all_eq_true.mp entries, stays⟩

/-- Every way the row at a point ends is one its node allows. -/
abbrev Ends (fn : String) (i : Nat) (pt : SourcePt) : Prop :=
  ∀ act, RowEnds (Fit fn i pt) (fun why => ¬ L6Stuck why) (Code.rowAt termCode pt act)

/-- Take each step of the row and let the kernel read where each way ends. -/
macro "pending_row" : tactic =>
  `(tactic| (intro act
             (repeat' row_step) <;> first
              | exact Fit.of (by kernel_rfl)
              | row_close))

theorem put_0 : Ends "put" 0 ⟨"put", [0], 0, none⟩ := by pending_row
theorem work_0 : Ends "work" 0 ⟨"work", [0], 0, none⟩ := by pending_row
theorem work_end : Ends "work" 3 ⟨"work", [0], loopLaunchPhase, none⟩ := by pending_row
theorem work_exit : Ends "work" 4 ⟨"work", [0], leavePhase 1, none⟩ := by pending_row
theorem main_0 : Ends "main" 0 ⟨"main", [0], 0, none⟩ := by pending_row
theorem main_call : Ends "main" 3 ⟨"main", [2], 0, none⟩ := by pending_row
theorem main_discard : Ends "main" 4 ⟨"main", [2], discardPhase, none⟩ := by pending_row

section
variable (base : ActId) (outer seen : List (String × ActId)) (gave : List String)

theorem work_reads : Ends "work" 5 ⟨"work", [0, 0, 0], 0, some (.member ⟨"work", [0, 0], base, outer, gave, seen, []⟩)⟩ := by
  pending_row
theorem work_launch (h k : Held) : Ends "work" 6 ⟨"work", [0, 0, 0], 0, some (.launch none [("a", h), ("b", k)]
    (some ⟨"work", [0, 0], base, outer, gave, seen, []⟩))⟩ := by
  pending_row

end

/-! ### The loop -/

def workFn : SourceFn := (src.fn? "work").getD default

theorem header_row (act : ActId) : Code.rowAt termCode (⟨"work", [0], 2, none⟩ : SourcePt) act =
    loopHeaderRow workFn ⟨"work", [0], 2, none⟩ act := by kernel_rfl

theorem names_read : usedRefs workFn [[0]] = ["a", "b"] := by kernel_rfl

theorem work_header : Ends "work" 1 ⟨"work", [0], 2, none⟩ := by
  intro act
  rw [header_row]
  unfold loopHeaderRow
  split
  · rename_i no
    have some_ : (posInfo workFn [0]).isSome = true := by kernel_rfl
    rw [show posInfo workFn [0] = none from no] at some_
    cases some_
  · refine .read _ _ fun _ => .read _ _ fun _ => ?_
    split
    · split
      · show RowEnds _ _ (readRefs _ (usedRefs workFn [[0]]) [] _)
        rw [names_read]
        exact .read _ _ fun _ => .read _ _ fun _ => .finish _ (Fit.of (by kernel_rfl))
      · exact .finish _ (Fit.of (by kernel_rfl))
    · exact .outside _ (by unfold L6Stuck; decide)

/-- The layout reads a point by its key. -/
theorem begins_key {fn : String} {n n' : SourcePt} (e : key n = key n') : begins fn n = begins fn n' := by
  have same : ∀ {α : Type} (l : List (SourcePt × α)), lookup l n = lookup l n' := fun l => by
    unfold lookup
    rw [e]
  show ((lookup inside n == some fn || lookup ends n == some fn) &&
    (((lookup layout n).any fun x => x.1 == fn && (reachableVertices (bodyOf fn)).contains x.2) ||
      lookup ends n == some fn)) = _
  rw [same inside, same ends, same layout]
  rfl

def loopSite : SourceSite := sites.headD { fn := "", first := [] }

abbrev loopPt (lower upper : Int) (h k : Held) : SourcePt :=
  ⟨"work", [0], loopLaunchPhase, some (.launch (some (lower, upper)) [("a", h), ("b", k)] none)⟩

/-- The iterations the loop launches differ in the value of the binder alone. -/
theorem loop_row (lower upper : Int) (h k : Held) (act : ActId) :
    ∃ (w : MemberAt) (gave : Nat → List (String × Held)) (cells : List Cell), wipe w = iteration ∧
      Code.rowAt termCode (loopPt lower upper h k) act =
        .finish (.overlap ((List.range (upper - lower).toNat).map fun i =>
          (w.next ⟨"work", [0, 0, 0], 0, none⟩, gave i)) cells ⟨"work", [0], loopLaunchPhase, none⟩) := by
  cases info : posInfo workFn [0] with
  | none =>
    have some_ : (posInfo workFn [0]).isSome = true := by kernel_rfl
    rw [info] at some_
    cases some_
  | some pi =>
    refine ⟨loopMember "work" workFn none act [0] pi ((loopPt lower upper h k).refs.map (·.1)), fun i =>
      (loopBinder pi.stmt [0], .owned (.int 64 false (lower + i))) ::
        ((loopMember "work" workFn none act [0] pi ((loopPt lower upper h k).refs.map (·.1))).inputs ++
          (loopPt lower upper h k).refs),
      loopSite.launchCells base.params src (loopPt lower upper h k) act, ?_, ?_⟩
    · have eq : pi = (posInfo workFn [0]).getD pi := by rw [info]; rfl
      rw [eq]
      show wipe _ = iteration
      kernel_rfl
    · have row : Code.rowAt termCode (loopPt lower upper h k) act =
          siteRow base.params src loopSite (loopPt lower upper h k) act := by kernel_rfl
      have form : loopSite.form = .loop := by kernel_rfl
      have first : loopSite.first = [0] := by kernel_rfl
      have name : loopSite.fn = "work" := by kernel_rfl
      have found : src.fn? "work" = some workFn := by kernel_rfl
      have enter : (enterWith workFn.body [0] 0).map (·.1) = some ([0, 0, 0], 0) := by kernel_rfl
      obtain ⟨⟨at_, passed⟩, enter, here⟩ := Option.map_eq_some_iff.mp enter
      obtain rfl : at_ = ([0, 0, 0], 0) := here
      rw [row]
      unfold siteRow
      simp only [name, found, form, first, info, enter]
      rfl

theorem iteration_next {w : MemberAt} (e : wipe w = iteration) :
    key (w.next ⟨"work", [0, 0, 0], 0, none⟩) = key (iteration.next ⟨"work", [0, 0, 0], 0, none⟩) := by
  obtain ⟨fn, region, base, outer, gave, seen, bound⟩ := w
  have e : (⟨fn, region, ([], 0), [], [], [], bound⟩ : MemberAt) = ⟨"work", [0, 0], ([], 0), [], [], [], []⟩ := e
  cases e
  show key _ = key _
  kernel_rfl

theorem work_loop (lower upper : Int) (h k : Held) : Ends "work" 2 (loopPt lower upper h k) := by
  intro act
  obtain ⟨w, gave, cells, same, row⟩ := loop_row lower upper h k act
  rw [row]
  refine .finish _ ⟨by kernel_rfl, fun n mem => ?_, fun n mem => ?_, rfl⟩
  · obtain rfl := List.mem_singleton.mp mem
    kernel_rfl
  · obtain ⟨x, there, rfl⟩ := List.mem_map.mp (show n ∈ (List.map _ _).map _ from mem)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp there
    show begins "work" (w.next ⟨"work", [0, 0, 0], 0, none⟩) = true
    rw [begins_key (iteration_next same)]
    kernel_rfl

/-! ### The members

A member runs the row its statement has outside it, with each name moved to its
activation. -/

/-- A control that neither returns nor launches, and goes on where `P` holds. -/
structure GoesOn (node : NodeView String) (P : SourcePt → Bool) (ctl : Control SourcePt) : Prop where
  kind : isKind node ctl = true
  next : ∀ q ∈ ctl.continuations, P q = true
  entries : ctl.memberEntries = []
  stays : ctl.leaves = false

theorem GoesOn.member {node : NodeView String} {P : SourcePt → Bool} {ctl : Control SourcePt} (h : GoesOn node P ctl)
    {fn : String} {i : Nat} {pt : SourcePt} {w : MemberAt} (act : ActId) (same : (bodyOf fn).node i = node)
    (on : ∀ q, P q = true → onward fn i pt (w.next q) = true) : Fit fn i pt (w.control act ctl) := by
  obtain ⟨kind, next, entries, stays⟩ := h
  subst same
  have moved : (w.control act ctl).continuations = ctl.continuations.map w.next := by cases ctl <;> rfl
  have began : (w.control act ctl).memberEntries = ctl.memberEntries.map w.next := by
    cases ctl <;> first
      | rfl
      | (simp [MemberAt.control, Control.memberEntries])
  refine ⟨?_, fun n mem => ?_, fun n mem => ?_, ?_⟩
  · cases ctl <;> first
      | exact kind
      | (simpa [isKind, MemberAt.control] using kind)
  · rw [moved] at mem
    obtain ⟨q, at_, rfl⟩ := List.mem_map.mp mem
    exact on q (next q at_)
  · rw [began, entries] at mem
    cases mem
  · cases ctl <;> exact stays

theorem member_row {pt : SourcePt} {w : MemberAt} {act : ActId} (site : termCode.code.siteAt pt = none)
    (at_ : pt.caller = some (.member w)) (held : termCode.code.hasMember w = true)
    (phase : (pt.phase == memberReturnPhase) = false) :
    Code.rowAt termCode pt act = w.row act (termCode.code.marking.plainRow { pt with caller := none } act) := by
  show SiteCode.rowAt termCode.code pt act = _
  unfold SiteCode.rowAt
  rw [site]
  simp only [at_, held, phase, ↓reduceIte, Bool.false_eq_true]

/-- What the row of a member's statement leaves to its member. -/
abbrev Leaves (node : NodeView String) (P : SourcePt → Bool) (pt : SourcePt) : Prop :=
  ∀ act, RowEnds (GoesOn node P) (fun why => ¬ L6Stuck why) (termCode.code.marking.plainRow pt act)

theorem GoesOn.of {node : NodeView String} {P : SourcePt → Bool} {ctl : Control SourcePt}
    (h : (isKind node ctl && ctl.continuations.all P && ctl.memberEntries.isEmpty && !ctl.leaves) = true) :
    GoesOn node P ctl := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨kind, next⟩, entries⟩, stays⟩ := h
  exact ⟨kind, List.all_eq_true.mp next, List.isEmpty_iff.mp entries, stays⟩

macro "leaving_row" : tactic =>
  `(tactic| (intro act
             (repeat' row_step) <;> first
              | exact GoesOn.of (by kernel_rfl)
              | row_close))

/-- Whether a point is outside a region. -/
def outside (region : SPos) (q : SourcePt) : Bool := !region.isPrefixOf q.pos

def released : SourcePt := ⟨"work", [0, 0, 0], discardPhase, none⟩

/-- The parameters and the source a member's row is read with. -/
abbrev prm : RowParams := termCode.code.marking.base.params
abbrev text : Source := termCode.code.marking.base.source

def scopeIn (p : SPos) : List (String × String) := ((posInfo workFn p).map PosInfo.scope).getD []
def fuelIn (p : SPos) : Nat := ((posInfo workFn p).map PosInfo.fuel).getD 0

/-- The arguments of the call of `put`, each with its parameter's name. -/
def putArgs : List (String × Tree) :=
  (((posInfo workFn [0, 0, 0]).bind fun pi => pi.stmt.kids.head?).bind fun c =>
    (callOf prm text (.node "expr" [c])).map (·.2)).getD []

theorem call_row (act : ActId) : termCode.code.marking.plainRow ⟨"work", [0, 0, 0], 0, none⟩ act =
    withArgs prm text act (scopeIn [0, 0, 0]) (fuelIn [0, 0, 0]) putArgs fun args =>
      .finish (.call ⟨"put", [0], 0, none⟩ (boundArgs ["s"] args) [Place.binding act "#result0@[0, 0, 0]"] released) := by
  kernel_rfl

theorem call_leaves : Leaves (.call putSite 1) (· == released) ⟨"work", [0, 0, 0], 0, none⟩ := by
  intro act
  rw [call_row act]
  exact withAtoms_ends fun hs => .finish _ (GoesOn.of (by kernel_rfl))
theorem discard_leaves : Leaves .other (outside [0, 0, 0]) ⟨"work", [0, 0, 0], discardPhase, none⟩ := by leaving_row

/-- The element the assignment writes. -/
def target : Tree :=
  ((posInfo workFn [0, 0, 1]).bind fun pi => pi.stmt.kids.find? (·.prod == "place")).getD default

/-- The edge that leaves the assignment, which releases the value it displaced. -/
def leavesAt (act : ActId) : Row SourcePt :=
  edge (fun q _ => q) prm posInfo workFn act [0, 0, 1] 0 [] ((posInfo workFn [0, 0, 1]).bind PosInfo.next)
    [(Place.binding act displacedName, secondCaseWalk)]

theorem assign_row (act : ActId) : termCode.code.marking.plainRow ⟨"work", [0, 0, 1], 0, none⟩ act =
    withPlace prm text act (scopeIn [0, 0, 1]) (fuelIn [0, 0, 1]) target fun q =>
      .read q.place fun old => .write (Place.binding act displacedName) old
        (.write q.place (.owned (.int 64 false 7)) (leavesAt act)) := by
  kernel_rfl

/-- The control of a row that only ends. -/
def ending : Row SourcePt → Control SourcePt
  | .finish ctl => ctl
  | _ => .ret []

theorem leavesAt_ends (act : ActId) : leavesAt act = .finish (ending (leavesAt act)) := by kernel_rfl

theorem assign_leaves : Leaves .other (outside [0, 0, 1]) ⟨"work", [0, 0, 1], 0, none⟩ := by
  intro act
  rw [assign_row act]
  refine withPlace_ends fun q => .read _ _ fun old => .write _ _ _ (.write _ _ _ ?_)
  rw [leavesAt_ends act]
  exact .finish _ (GoesOn.of (by kernel_rfl))
theorem a_leaves : Leaves .other (outside [0]) ⟨"main", [0], 0, none⟩ := by leaving_row
theorem b_leaves : Leaves .other (outside [1]) ⟨"main", [1], 0, none⟩ := by leaving_row

theorem next_outside {w : MemberAt} {q : SourcePt} (h : outside w.region q = true) :
    w.next q = ⟨w.fn, w.region, memberReturnPhase, some (.member w)⟩ := by
  have no : w.region.isPrefixOf q.pos = false := by simpa [outside] using h
  unfold MemberAt.next
  rw [no]
  rfl

theorem no_tail : ¬ L6Stuck MemberAt.whyTail := by unfold L6Stuck; decide

section
variable (base : ActId) (outer seen : List (String × ActId)) (gave : List String)

theorem work_call : Ends "work" 7 ⟨"work", [0, 0, 0], 0, some (.member ⟨"work", [0, 0, 0], base, outer, gave, seen, []⟩)⟩ := by
  intro act
  rw [member_row (by kernel_rfl) rfl (by kernel_rfl) rfl]
  refine MemberAt.row_ends _ _ (fun ctl h => h.member act (by kernel_rfl) fun q at_ => ?_) no_tail (call_leaves act)
  obtain rfl := eq_of_beq at_
  kernel_rfl
theorem work_discard :
    Ends "work" 9 ⟨"work", [0, 0, 0], discardPhase, some (.member ⟨"work", [0, 0, 0], base, outer, gave, seen, []⟩)⟩ := by
  intro act
  rw [member_row (by kernel_rfl) rfl (by kernel_rfl) rfl]
  refine MemberAt.row_ends _ _ (fun ctl h => h.member act (by kernel_rfl) fun q at_ => ?_) no_tail (discard_leaves act)
  rw [next_outside at_]
  kernel_rfl
theorem work_assign : Ends "work" 8 ⟨"work", [0, 0, 1], 0, some (.member ⟨"work", [0, 0, 1], base, outer, gave, seen, []⟩)⟩ := by
  intro act
  rw [member_row (by kernel_rfl) rfl (by kernel_rfl) rfl]
  refine MemberAt.row_ends _ _ (fun ctl h => h.member act (by kernel_rfl) fun q at_ => ?_) no_tail (assign_leaves act)
  rw [next_outside at_]
  kernel_rfl
theorem main_a : Ends "main" 1 ⟨"main", [0], 0, some (.member ⟨"main", [0], base, outer, gave, seen, []⟩)⟩ := by
  intro act
  rw [member_row (by kernel_rfl) rfl (by kernel_rfl) rfl]
  refine MemberAt.row_ends _ _ (fun ctl h => h.member act (by kernel_rfl) fun q at_ => ?_) no_tail (a_leaves act)
  rw [next_outside at_]
  kernel_rfl
theorem main_b : Ends "main" 2 ⟨"main", [1], 0, some (.member ⟨"main", [1], base, outer, gave, seen, []⟩)⟩ := by
  intro act
  rw [member_row (by kernel_rfl) rfl (by kernel_rfl) rfl]
  refine MemberAt.row_ends _ _ (fun ctl h => h.member act (by kernel_rfl) fun q at_ => ?_) no_tail (b_leaves act)
  rw [next_outside at_]
  kernel_rfl

end

/-! ### The returns -/

/-- A return that keeps its value in a slot while the scope it leaves is
released. -/
def keepRow (act : ActId) (kept : String) (left freed : List String) (sink : SourcePt) (h : Held) : Row SourcePt :=
  .write (Place.binding act kept) h
    (.finish (.scopeExit left (freed.map fun x => (Place.binding act x, secondCaseWalk)) sink))

def backRow (act : ActId) (kept : String) : Row SourcePt := .read (Place.binding act kept) retList

def putSink : SourcePt := ⟨"put", [1], 4, none⟩
def mainSink : SourcePt := ⟨"main", [3], 4, none⟩

theorem put_return (act : ActId) : Code.rowAt termCode (⟨"put", [1], 0, none⟩ : SourcePt) act =
    keepRow act "#ret0@[1]" ["v", "s"] ["v"] putSink (.owned .unit) := by kernel_rfl
theorem put_back (act : ActId) : Code.rowAt termCode putSink act = backRow act "#ret0@[1]" := by kernel_rfl
theorem work_return (act : ActId) : Code.rowAt termCode (⟨"work", [1], 0, none⟩ : SourcePt) act =
    .finish (.ret [.unit]) := by kernel_rfl
theorem main_return (act : ActId) : Code.rowAt termCode (⟨"main", [3], 0, none⟩ : SourcePt) act =
    keepRow act "#ret0@[3]" ["b@[1]", "a@[0]"] ["b@[1]", "a@[0]"] mainSink (.owned (.int 64 false 0)) := by kernel_rfl
theorem main_back (act : ActId) : Code.rowAt termCode mainSink act = backRow act "#ret0@[3]" := by kernel_rfl

/-! ## Every point of the layout -/

def isRet : NodeView String → Bool
  | .ret _ => true
  | _ => false

/-- How the row at a point of the layout ends. -/
inductive Spec (fn : String) (i : Nat) (pt : SourcePt) : Prop
  | goes (plain : (isPlain ((bodyOf fn).node i) && i != (bodyOf fn).normalExit && i != (bodyOf fn).returnSink) = true)
      (row : Ends fn i pt)
  | keeps (kept : String) (left freed : List String) (sink : SourcePt) (v : Held)
      (ret : (isRet ((bodyOf fn).node i) && i != (bodyOf fn).normalExit && i != (bodyOf fn).returnSink &&
        (real.inMember pt).isNone && (real.inMember sink).isNone && (real.memberEnd sink).isNone &&
        real.site sink == some (fn, (bodyOf fn).returnSink) && ((bodyOf fn).succ i).contains (bodyOf fn).returnSink &&
        freed.all (· != kept) && left.all (· != kept)) = true)
      (row : ∀ act, Code.rowAt termCode pt act = keepRow act kept left freed sink v)
      (back : ∀ act, Code.rowAt termCode sink act = backRow act kept)
  | returns (v : Owned)
      (ret : (isRet ((bodyOf fn).node i) && i != (bodyOf fn).normalExit && i != (bodyOf fn).returnSink &&
        (real.inMember pt).isNone) = true)
      (row : ∀ act, Code.rowAt termCode pt act = .finish (.ret [v]))
  | sink (kept : String)
      (at_ : (i == (bodyOf fn).returnSink && i != (bodyOf fn).normalExit && (real.inMember pt).isNone) = true)
      (row : ∀ act, Code.rowAt termCode pt act = backRow act kept)

theorem of_lookup {α : Type} {l : List (SourcePt × α)} {pt : SourcePt} {v : α} (h : lookup l pt = some v) :
    ∃ e ∈ l, e.1 = key pt ∧ e.2 = v := by
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, List.mem_of_find?_eq_some found, eq_of_beq (List.find?_some (p := fun e : SourcePt × α => e.1 == key pt) found), rfl⟩

section
variable {pt : SourcePt} {f : String} {p : SPos} {n : Nat}

theorem key_none (e : (⟨f, p, n, none⟩ : SourcePt) = key pt) : pt = ⟨f, p, n, none⟩ := by
  obtain ⟨f', p', n', c⟩ := pt
  rcases c with _ | r
  · exact e.symm
  · have no := congrArg (fun q : SourcePt => q.caller.isSome) e
    cases r <;> cases (show false = true from no)

theorem key_member {v : MemberAt} (e : (⟨f, p, n, some (.member v)⟩ : SourcePt) = key pt) :
    ∃ base outer gave seen, pt = ⟨f, p, n, some (.member ⟨v.fn, v.region, base, outer, gave, seen, v.bound⟩)⟩ := by
  obtain ⟨f', p', n', c⟩ := pt
  rcases c with _ | r
  · cases (SourcePt.mk.inj e).2.2.2
  · cases r with
    | call a => cases (SourcePt.mk.inj e).2.2.2
    | launch a b c => cases (SourcePt.mk.inj e).2.2.2
    | member w =>
      obtain ⟨rfl, rfl, rfl, same⟩ := SourcePt.mk.inj e
      obtain rfl := SiteCaller.member.inj (Option.some.inj same)
      exact ⟨w.base, w.outer, w.given, w.seen, rfl⟩

theorem key_launch {range : Option (Int × Int)} {refs : List (String × Held)} {inner : Option MemberAt}
    (e : (⟨f, p, n, some (.launch range refs inner)⟩ : SourcePt) = key pt) :
    ∃ range' refs' inner', pt = ⟨f, p, n, some (.launch range' refs' inner')⟩ ∧ range = range'.map (fun _ => (0, 0)) ∧
      refs = refs'.map (fun e => (e.1, .owned .unit)) ∧ inner = inner'.map wipe := by
  obtain ⟨f', p', n', c⟩ := pt
  rcases c with _ | r
  · cases (SourcePt.mk.inj e).2.2.2
  · cases r with
    | call a => cases (SourcePt.mk.inj e).2.2.2
    | member a => cases (SourcePt.mk.inj e).2.2.2
    | launch a b c =>
      obtain ⟨rfl, rfl, rfl, same⟩ := SourcePt.mk.inj e
      obtain ⟨one, two, three⟩ := SiteCaller.launch.inj (Option.some.inj same)
      exact ⟨a, b, c, rfl, one, two, three⟩

end

theorem two_refs {refs : List (String × Held)} (e : bothRead = refs.map fun e => (e.1, .owned .unit)) :
    ∃ h k, refs = [("a", h), ("b", k)] := by
  match refs, e with
  | [(x, h), (y, k)], e =>
    have e : [("a", Held.owned .unit), ("b", .owned .unit)] = [(x, .owned .unit), (y, .owned .unit)] := e
    cases e
    exact ⟨h, k, rfl⟩
  | [], e => cases (show [("a", Held.owned .unit), ("b", .owned .unit)] = [] from e)
  | [_], e => cases (List.cons.inj (show [("a", Held.owned .unit), ("b", .owned .unit)] = [_] from e)).2
  | _ :: _ :: _ :: _, e =>
    cases (List.cons.inj (List.cons.inj (show [("a", Held.owned .unit), ("b", .owned .unit)] = _ :: _ :: _ :: _ from e)).2).2

theorem each : ∀ e ∈ layout, ∀ pt, e.1 = key pt → Spec e.2.1 e.2.2 pt := by
  unfold layout
  repeat' first
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    | exact fun _ no => (List.not_mem_nil no).elim
  · intro pt e; obtain rfl := key_none e; exact .goes (by kernel_rfl) put_0
  · intro pt e; obtain rfl := key_none e
    exact .keeps "#ret0@[1]" ["v", "s"] ["v"] putSink (.owned .unit) (by kernel_rfl) put_return put_back
  · intro pt e; obtain rfl := key_none e; exact .sink "#ret0@[1]" (by kernel_rfl) put_back
  · intro pt e; obtain rfl := key_none e; exact .goes (by kernel_rfl) work_0
  · intro pt e; obtain rfl := key_none e; exact .goes (by kernel_rfl) work_header
  · intro pt e
    obtain ⟨range, refs, inner, rfl, one, two, three⟩ := key_launch e
    obtain ⟨h, k, rfl⟩ := two_refs two
    cases range with
    | none => cases one
    | some range =>
      cases inner with
      | some w => cases three
      | none => exact .goes (by kernel_rfl) (work_loop range.1 range.2 h k)
  · intro pt e; obtain rfl := key_none e; exact .goes (by kernel_rfl) work_end
  · intro pt e; obtain rfl := key_none e; exact .goes (by kernel_rfl) work_exit
  · intro pt e; obtain ⟨b, o, g, s, rfl⟩ := key_member e; exact .goes (by kernel_rfl) (work_reads b o s g)
  · intro pt e
    obtain ⟨range, refs, inner, rfl, one, two, three⟩ := key_launch e
    obtain ⟨h, k, rfl⟩ := two_refs two
    cases range with
    | some range => cases one
    | none =>
      cases inner with
      | none => cases three
      | some w =>
        obtain ⟨fn, region, b, o, g, s, bound⟩ := w
        have same : (⟨"work", [0, 0], ([], 0), [], [], [], []⟩ : MemberAt) = ⟨fn, region, ([], 0), [], [], [], bound⟩ :=
          Option.some.inj three
        cases same
        exact .goes (by kernel_rfl) (work_launch b o s g h k)
  · intro pt e; obtain ⟨b, o, g, s, rfl⟩ := key_member e; exact .goes (by kernel_rfl) (work_call b o s g)
  · intro pt e; obtain ⟨b, o, g, s, rfl⟩ := key_member e; exact .goes (by kernel_rfl) (work_assign b o s g)
  · intro pt e; obtain ⟨b, o, g, s, rfl⟩ := key_member e; exact .goes (by kernel_rfl) (work_discard b o s g)
  · intro pt e; obtain rfl := key_none e; exact .returns .unit (by kernel_rfl) work_return
  · intro pt e; obtain rfl := key_none e; exact .goes (by kernel_rfl) main_0
  · intro pt e; obtain ⟨b, o, g, s, rfl⟩ := key_member e; exact .goes (by kernel_rfl) (main_a b o s g)
  · intro pt e; obtain ⟨b, o, g, s, rfl⟩ := key_member e; exact .goes (by kernel_rfl) (main_b b o s g)
  · intro pt e; obtain rfl := key_none e; exact .goes (by kernel_rfl) main_call
  · intro pt e; obtain rfl := key_none e; exact .goes (by kernel_rfl) main_discard
  · intro pt e; obtain rfl := key_none e
    exact .keeps "#ret0@[3]" ["b@[1]", "a@[0]"] ["b@[1]", "a@[0]"] mainSink (.owned (.int 64 false 0)) (by kernel_rfl)
      main_return main_back
  · intro pt e; obtain rfl := key_none e; exact .sink "#ret0@[3]" (by kernel_rfl) main_back

theorem spec {pt : SourcePt} {fn : String} {i : Nat} (h : real.site pt = some (fn, i)) : Spec fn i pt := by
  obtain ⟨e, mem, at_, eq⟩ := of_lookup h
  have s := each e mem pt at_
  rw [eq] at s
  exact s

/-! ## The realization -/

/-- What the program says of a function that has a body. -/
structure Known (fn : String) (f : Fn String Unit) (b : BodyView String) : Prop where
  name : f.name = fn
  body : b = bodyOf fn
  results : ∃ t, f.boundary.results = [t] ∧ cellsOf.copy t = true
  one : fn = "put" ∨ fn = "work" ∨ fn = "main"

theorem known {fn : String} {f : Fn String Unit} {b : BodyView String} (hf : prog.fn? fn = some f)
    (hb : f.body = some b) : Known fn f b := by
  have mem := List.mem_of_find?_eq_some hf
  have name : f.name = fn := eq_of_beq (List.find?_some (p := fun g : Fn String Unit => g.name == fn) hf)
  subst name
  unfold prog at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · cases (show some putBody = some b from hb)
    exact ⟨rfl, rfl, ⟨_, rfl, by decide +kernel⟩, .inl rfl⟩
  · cases (show some workBody = some b from hb)
    exact ⟨rfl, rfl, ⟨_, rfl, by decide +kernel⟩, .inr (.inl rfl)⟩
  · cases (show some mainBody = some b from hb)
    exact ⟨rfl, rfl, ⟨_, rfl, by decide +kernel⟩, .inr (.inr rfl)⟩

theorem nodes : CallNodesRealized termCode prog real := by
  intro pt act fn i f b site hf hb
  obtain ⟨name, rfl, ⟨t, results, copies⟩, _⟩ := known hf hb
  unfold NodeRealized
  cases spec site with
  | goes plain row =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at plain
    obtain ⟨⟨plain, hi⟩, hs⟩ := plain
    simp only [ite_eq_right hi, ite_eq_right hs]
    cases hn : (bodyOf fn).node i with
    | other =>
      refine rowEnds_mono (fun ctl fit => ?_) (fun _ h => h) (row act)
      have kind := fit.kind
      rw [hn] at kind
      cases ctl <;> first
        | exact (Bool.false_ne_true kind).elim
        | exact True.intro
    | call site d =>
      rw [hn] at plain
      have plain : (((prog.fn? site.callee).any fun g => !g.host && g.boundary.results.length == 1) && !site.starts) = true :=
        plain
      rw [Bool.and_eq_true, Bool.not_eq_true'] at plain
      obtain ⟨called, starts⟩ := plain
      cases found : prog.fn? site.callee with
      | none =>
        rw [found] at called
        cases called
      | some g =>
        rw [found] at called
        have called : (!g.host && g.boundary.results.length == 1) = true := called
        rw [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at called
        have ends : RowEnds (sourceCallEnds real g site) (fun why => ¬ L6Stuck why) (Code.rowAt termCode pt act) := by
          refine rowEnds_mono (fun ctl fit => ?_) (fun _ h => h) (row act)
          have kind := fit.kind
          rw [hn] at kind
          cases ctl <;> first
            | exact (Bool.false_ne_true kind).elim
            | skip
          rename_i e args dests next
          have kind : (entryOf? site.callee == some e && dests.length == 1) = true := kind
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at kind
          exact ⟨e, args, kind.1, .inl ⟨starts, dests, next, rfl, kind.2.trans called.2.symm⟩⟩
        dsimp only
        rw [found]
        dsimp only
        rw [ite_eq_right (by rw [called.1]; exact Bool.false_ne_true)]
        exact ends
    | _ =>
      rw [hn] at plain
      cases plain
  | keeps kept left freed sink v ret row back =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ret
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨isRet_, hi⟩, hs⟩, _⟩, _⟩, _⟩, sinkAt⟩, _⟩, freedApart⟩, leftApart⟩ := ret
    simp only [ite_eq_right hi, ite_eq_right hs]
    cases hn : (bodyOf fn).node i with
    | ret w =>
      refine ⟨fun k => k [v], fun rs => keepRow act kept left freed sink (rs.headD (.owned .unit)), row act,
        fun _ => .here _ (by rw [results]; rfl), fun rs len => ?_⟩
      obtain ⟨h, rfl⟩ := eq_single _ (len.trans (congrArg List.length results))
      refine .inr ⟨[Place.binding act kept], left, freed.map fun x => (Place.binding act x, secondCaseWalk), sink,
        ⟨_, rfl, rfl⟩, ?_, ?_, by rw [name]; exact sinkAt, ?_⟩
      · intro y hy q hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        obtain rfl := List.mem_singleton.mp hq
        exact bindings_apart (by simpa using List.all_eq_true.mp freedApart x hx)
      · intro q hq there
        obtain rfl := List.mem_singleton.mp hq
        obtain ⟨x, hx, e⟩ := List.mem_map.mp there
        have no := List.all_eq_true.mp leftApart x hx
        rw [(Root.binding.inj e).2] at no
        simp at no
      · rw [results]
        exact ⟨retList, .inr ⟨copies, back act⟩, fun h => returnsHeld_list h⟩
    | _ =>
      rw [hn] at isRet_
      cases isRet_
  | returns v ret row =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ret
    obtain ⟨⟨⟨isRet_, hi⟩, hs⟩, _⟩ := ret
    simp only [ite_eq_right hi, ite_eq_right hs]
    cases hn : (bodyOf fn).node i with
    | ret w =>
      refine ⟨fun k => k [.owned v], fun rs => retList (rs.headD (.owned .unit)), row act,
        fun _ => .here _ (by rw [results]; rfl), fun rs len => .inl ?_⟩
      obtain ⟨h, rfl⟩ := eq_single _ (len.trans (congrArg List.length results))
      exact returnsHeld_list h
    | _ =>
      rw [hn] at isRet_
      cases isRet_
  | sink kept at_ row =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at at_
    obtain ⟨⟨hs, hi⟩, _⟩ := at_
    simp only [ite_eq_right hi, ite_eq_left hs]
    rw [results]
    exact ⟨[Place.binding act kept], rfl, retList, .inr ⟨copies, row act⟩, fun h => returnsHeld_list h⟩

/-- A successor of a node, or the end of its member, as a Boolean says it. -/
theorem placed_of {n : SourcePt} {fn : String} {l : List Nat}
    (h : (((real.site n).any fun x => x.1 == fn && l.contains x.2) || real.memberEnd n == some fn) = true) :
    (∃ j, real.site n = some (fn, j) ∧ j ∈ l) ∨ real.memberEnd n = some fn := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · refine .inl ?_
    cases site : real.site n with
    | none =>
      rw [site] at h
      cases h
    | some x =>
      rw [site] at h
      have h : (x.1 == fn && l.contains x.2) = true := h
      rw [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨x.2, by rw [← h.1], List.contains_iff_mem.mp h.2⟩
  · exact .inr (eq_of_beq h)

/-- Every point of the layout is at a node of its body. -/
theorem site_within {pt : SourcePt} {fn : String} {i : Nat} (h : real.site pt = some (fn, i)) :
    i < (bodyOf fn).nodes.length := by
  obtain ⟨e, mem, _, eq⟩ := of_lookup h
  have all : (layout.all fun e => decide (e.2.2 < (bodyOf e.2.1).nodes.length)) = true := by decide +kernel
  have one : e.2.2 < (bodyOf e.2.1).nodes.length := of_decide_eq_true (List.all_eq_true.mp all e mem)
  rw [eq] at one
  exact one

theorem at_entry {e : SourcePt} {fn : String} (site : real.site e = some (fn, (bodyOf fn).entry)) :
    ∃ j, real.site e = some (fn, j) ∧ EntryPath (bodyOf fn) (bodyOf fn).entry j :=
  ⟨_, site, .here (site_within site)⟩

theorem reached_of {n : SourcePt} {fn : String} {i : Nat}
    (h : (∃ j, real.site n = some (fn, j) ∧ j ∈ (bodyOf fn).succ i) ∨ real.memberEnd n = some fn) :
    (∃ j, real.site n = some (fn, j) ∧ ∃ k ∈ (bodyOf fn).succ i, EntryPath (bodyOf fn) k j) ∨
      real.memberEnd n = some fn :=
  h.imp (fun ⟨j, site, edge⟩ => ⟨j, site, j, edge, .here (site_within site)⟩) id

theorem structural : ControlCellsStructural termCode prog real := by
  refine ⟨⟨"main", mainF, mainBody, by kernel_rfl, rfl, by kernel_rfl, 0, by kernel_rfl, .here (by decide +kernel)⟩,
    ?_, ?_, ?_⟩
  · intro fn f b e hf hb entry
    obtain ⟨_, rfl, _, one⟩ := known hf hb
    rcases one with rfl | rfl | rfl
    · cases (show some _ = some e from entry)
      exact at_entry (by kernel_rfl)
    · cases (show some _ = some e from entry)
      exact at_entry (by kernel_rfl)
    · cases (show some _ = some e from entry)
      exact at_entry (by kernel_rfl)
  · intro pt act fn i f b site hf hb
    obtain ⟨_, rfl, _, _⟩ := known hf hb
    cases spec site with
    | goes _ row =>
      exact rowEnds_mono (fun ctl fit => ⟨fun n mem => reached_of (placed_of (Bool.and_eq_true_iff.mp (fit.next n mem)).1),
        fun n mem => placed_of (Bool.and_eq_true_iff.mp (fit.entries n mem)).2⟩) (fun _ _ => trivial) (row act)
    | keeps kept left freed sink v ret row _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ret
      obtain ⟨⟨⟨⟨_, sinkAt⟩, next⟩, _⟩, _⟩ := ret
      rw [row act]
      refine .write _ _ _ (.finish _ ⟨fun n mem => ?_, fun n mem => by cases mem⟩)
      obtain rfl := List.mem_singleton.mp mem
      exact reached_of (.inl ⟨_, sinkAt, List.contains_iff_mem.mp next⟩)
    | returns v _ row =>
      rw [row act]
      exact .finish _ ⟨fun n mem => (by cases mem), fun n mem => by cases mem⟩
    | sink kept _ row =>
      rw [row act]
      refine .read _ _ fun h => ?_
      cases h with
      | owned v => exact .finish _ ⟨fun n mem => (by cases mem), fun n mem => by cases mem⟩
      | ref p ks => exact .outside _ trivial
      | range b es ks => exact .outside _ trivial
  · intro fn f b hf hb
    obtain ⟨_, rfl, _, one⟩ := known hf hb
    rcases one with rfl | rfl | rfl <;> decide +kernel

theorem at_end {pt : SourcePt} {fn : String} (h : real.memberEnd pt = some fn) :
    real.site pt = none ∧ real.inMember pt = none ∧ ∀ act : ActId, Code.rowAt termCode pt act = .finish (.ret []) := by
  obtain ⟨e, mem, at_, rfl⟩ := of_lookup h
  have all : ∀ e ∈ ends, e.1 = key pt →
      real.site pt = none ∧ real.inMember pt = none ∧ ∀ act : ActId, Code.rowAt termCode pt act = .finish (.ret []) := by
    unfold ends
    simp only [List.map_cons, List.map_nil]
    repeat' first
      | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
      | exact fun _ no => (List.not_mem_nil no).elim
    all_goals
      intro e
      obtain ⟨b, o, g, s, rfl⟩ := key_member e
      exact ⟨by kernel_rfl, by kernel_rfl, fun _ => by kernel_rfl⟩
  exact all e mem at_

theorem members : MembersRealized termCode prog real := by
  refine ⟨fun pt fn h => ?_, fun pt fn h => ?_, fun fn e h => ?_, fun pt act fn i f b site hf hb => ?_⟩
  · obtain ⟨site, inner, row⟩ := at_end h
    exact ⟨site, rfl, inner, fun act => .empty (row act)⟩
  · obtain ⟨e, mem, at_, eq⟩ := of_lookup h
    obtain ⟨x, there, rfl⟩ := List.mem_map.mp mem
    have placed : ((lookup layout pt).map (·.1)) = some fn := by
      have all : ∀ x ∈ layout, (x.1.inside.isSome = true) →
          ((layout.find? fun y => y.1 == x.1).map fun y => y.2.1) = some x.2.1 := by decide +kernel
      obtain ⟨mem, member⟩ := List.mem_filter.mp there
      have one := all x mem member
      have at_ : x.1 = key pt := at_
      have eq : x.2.1 = fn := eq
      rw [at_, eq] at one
      unfold lookup
      rw [Option.map_map]
      exact one
    obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp placed
    exact ⟨x.2, found⟩
  · have h : entryOf? fn = some e := h
    unfold entryOf? at h
    split at h
    · cases h; exact ⟨by kernel_rfl, by kernel_rfl⟩
    · split at h
      · cases h; exact ⟨by kernel_rfl, by kernel_rfl⟩
      · split at h
        · cases h; exact ⟨by kernel_rfl, by kernel_rfl⟩
        · cases h
  · obtain ⟨_, rfl, _, _⟩ := known hf hb
    have none_ : ∀ {o : Option String}, o.isNone = true → o = none := Option.isNone_iff_eq_none.mp
    cases spec site with
    | goes _ row =>
      refine rowEnds_mono (fun ctl fit => ⟨fun n mem => ?_, fun inside => ⟨fit.stays, fun n mem => ?_⟩, fun out n mem => ?_⟩)
        (fun _ _ => trivial) (row act)
      · have one := (Bool.and_eq_true_iff.mp (fit.entries n mem)).1
        rcases Bool.or_eq_true_iff.mp one with h | h
        · exact .inl (eq_of_beq h)
        · exact .inr (eq_of_beq h)
      · have two := (Bool.and_eq_true_iff.mp (fit.next n mem)).2
        rw [inside] at two
        rcases Bool.or_eq_true_iff.mp two with h | h
        · exact .inl (eq_of_beq h)
        · exact .inr (eq_of_beq h)
      · have two := (Bool.and_eq_true_iff.mp (fit.next n mem)).2
        rw [out] at two
        have two := Bool.and_eq_true_iff.mp two
        exact ⟨none_ two.1, none_ two.2⟩
    | keeps kept left freed sink v ret row _ =>
      simp only [Bool.and_eq_true] at ret
      obtain ⟨⟨⟨⟨⟨⟨⟨_, out⟩, sinkOut⟩, sinkEnd⟩, _⟩, _⟩, _⟩, _⟩ := ret
      rw [row act]
      refine .write _ _ _ (.finish _ ⟨fun n mem => (by cases mem), fun inside => ?_, fun _ n mem => ?_⟩)
      · rw [inside] at out
        cases out
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨none_ sinkOut, none_ sinkEnd⟩
    | returns v ret row =>
      simp only [Bool.and_eq_true] at ret
      rw [row act]
      refine .finish _ ⟨fun n mem => (by cases mem), fun inside => ?_, fun _ n mem => by cases mem⟩
      have out := ret.2
      rw [inside] at out
      cases out
    | sink kept at_ row =>
      simp only [Bool.and_eq_true] at at_
      rw [row act]
      refine .read _ _ fun h => ?_
      cases h with
      | owned v =>
        refine .finish _ ⟨fun n mem => (by cases mem), fun inside => ?_, fun _ n mem => by cases mem⟩
        have out := at_.2
        rw [inside] at out
        cases out
      | ref p ks => exact .outside _ trivial
      | range b es ks => exact .outside _ trivial

theorem supplied : SuppliedCodeConfined termCode prog real := by
  refine ⟨fun _ h => (h rfl).elim, fun fn f hf no _ => ?_⟩
  have mem := List.mem_of_find?_eq_some hf
  unfold prog at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> cases no

theorem laid : CallProof.Laid prog termCode real := ⟨accepted, nodes, structural, members, supplied⟩

end MemberProbe.CopyCases.Pending
