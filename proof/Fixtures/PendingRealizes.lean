import Fixtures.KernelRfl
import Fixtures.PendingTerm
import Fixtures.StepwisePaths

/-! # Chapter 9's view of the pending case

The bodies, boundaries and layout of `put`, `work` and `main`. A member's points
are placed whatever activation launched it: the layout reads a point with its
saved activations, values and range left out (`key`), and keeps the region, the
references it was given and the names it binds. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites
open Probe.Dedup (siteIn siteIn_mem node_source node_ret node_other numbered_of)
open Probe.RowsRealized (retList returnsHeld_list eq_single bindings_apart rowEnds_mono)

/-- Chapter 9 reads no type of this program but by its name. -/
scoped instance : TypeSys String where
  intRange _ := none
  variants _ := none
  resultParts _ := none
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
  nodes := [.other, .ret [(.owned, "unit")]]
  statements := [0, 1]
  entry := 0
  normalExit := 3
  returnSink := 2
  vertices := 4
  succ i := ([[1], [2]] : List (List Nat)).getD i []
  contributes i := if i == 0 then [⟨true, ⟨.refParam "s", []⟩⟩, ⟨false, named "v"⟩] else []

/-- `work`: 0 to 4 are the loop's preheader, header, launch, end and exit; 5
reads what the nested group's members are given and 6 launches them; 7 is the
call and 8 the assignment beside it; 9 is the return, 10 the return sink and 11
the normal exit. -/
def workBody : BodyView String where
  nodes := [.other, .other, .other, .other, .other, .other, .other, .call putSite 1, .other, .ret [(.owned, "unit")]]
  statements := [0, 7, 8, 9]
  entry := 0
  normalExit := 11
  returnSink := 10
  vertices := 12
  succ i := ([[1], [2, 4], [5, 3], [1], [9], [6], [7, 8], [3], [3], [10]] : List (List Nat)).getD i []
  contributes i := if i == 8 then [⟨true, at_ "b"⟩, ⟨false, named binder⟩] else []

/-- `main`: 0 launches the two declarations, 1 and 2; 3 is the call of `work`,
4 the return, 5 the return sink and 6 the normal exit. -/
def mainBody : BodyView String where
  nodes := [.other, .other, .other, .call workSite 1, .ret [(.owned, "u64")]]
  statements := [1, 2, 3, 4]
  entry := 0
  normalExit := 6
  returnSink := 5
  vertices := 7
  succ i := ([[1, 2, 3], [3], [3], [4], [5]] : List (List Nat)).getD i []
  contributes i := if i == 1 then [⟨true, named arrayA⟩] else if i == 2 then [⟨true, named arrayB⟩] else []

def writes (x : String) : Entry := { cat := .writes, root := x, steps := [] }

def putF : Fn String Unit where
  name := "put"
  boundary := ⟨[⟨"s", .ref, "u64"⟩, ⟨"v", .owned, "u64"⟩], ["unit"], [writes "s"], false, [], [], false⟩
  body := some putBody
def workF : Fn String Unit where
  name := "work"
  boundary := ⟨[⟨"a", .ref, "Array<u64, 2>"⟩, ⟨"b", .ref, "Array<u64, 2>"⟩], ["unit"], [writes "a", writes "b"],
    false, [], [], false⟩
  body := some workBody
def mainF : Fn String Unit where
  name := "main"
  boundary := ⟨[], ["u64"], [], false, [], [], false⟩
  body := some mainBody

def prog : Prog String Unit := [putF, workF, mainF]

/-! ## The layout -/

/-- A member with what launched it left out. -/
def wipe (w : MemberAt) : MemberAt := { w with base := ([], 0), outer := [], seen := [] }

/-- A point with its saved activations, values and range left out. -/
def key (pt : SourcePt) : SourcePt :=
  { pt with caller := match pt.caller with
      | none => none
      | some (.call _) => some (.call ([], 0))
      | some (.member w) => some (.member (wipe w))
      | some (.launch range refs inner) =>
        some (.launch (range.map fun _ => (0, 0)) (refs.map fun e => (e.1, .owned .unit)) (inner.map wipe)) }

def inMain (region : SPos) : MemberAt := ⟨"main", region, ([], 0), [], [], [], []⟩
def inWork (region : SPos) (given : List String) : MemberAt := ⟨"work", region, ([], 0), [], given, [], []⟩

/-- The iteration, the call beside the assignment, and the assignment. -/
def iteration : MemberAt := inWork [0, 0] ["a", "b"]
def calling : MemberAt := inWork [0, 0, 0] ["a"]
def assigning : MemberAt := inWork [0, 0, 1] ["b"]

def bothGiven : List (String × Held) := [("a", .owned .unit), ("b", .owned .unit)]

def layout : List (SourcePt × String × Nat) :=
  [(⟨"put", [0], 0, none⟩, "put", 0), (⟨"put", [1], 0, none⟩, "put", 1), (⟨"put", [1], 4, none⟩, "put", 2),
   (⟨"work", [0], 0, none⟩, "work", 0), (⟨"work", [0], 2, none⟩, "work", 1),
   (⟨"work", [0], loopLaunchPhase, some (.launch (some (0, 0)) bothGiven none)⟩, "work", 2),
   (⟨"work", [0], loopLaunchPhase, none⟩, "work", 3), (⟨"work", [0], leavePhase 1, none⟩, "work", 4),
   (⟨"work", [0, 0, 0], 0, some (.member iteration)⟩, "work", 5),
   (⟨"work", [0, 0, 0], 0, some (.launch none bothGiven (some iteration))⟩, "work", 6),
   (⟨"work", [0, 0, 0], 0, some (.member calling)⟩, "work", 7),
   (⟨"work", [0, 0, 1], 0, some (.member assigning)⟩, "work", 8), (⟨"work", [1], 0, none⟩, "work", 9),
   (⟨"main", [0], 0, none⟩, "main", 0), (⟨"main", [0], 0, some (.member (inMain [0]))⟩, "main", 1),
   (⟨"main", [1], 0, some (.member (inMain [1]))⟩, "main", 2), (⟨"main", [2], 0, none⟩, "main", 3),
   (⟨"main", [3], 0, none⟩, "main", 4), (⟨"main", [3], 4, none⟩, "main", 5)]

/-- The end of each member. -/
def ends : List (SourcePt × String) :=
  [(⟨"work", [0, 0], memberReturnPhase, some (.member iteration)⟩, "work"),
   (⟨"work", [0, 0, 0], memberReturnPhase, some (.member calling)⟩, "work"),
   (⟨"work", [0, 0, 1], memberReturnPhase, some (.member assigning)⟩, "work"),
   (⟨"main", [0], memberReturnPhase, some (.member (inMain [0]))⟩, "main"),
   (⟨"main", [1], memberReturnPhase, some (.member (inMain [1]))⟩, "main")]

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

/-- Whether a point is one at which a member of `fn` is. -/
def atMember (fn : String) (pt : SourcePt) : Bool := real.inMember pt == some fn || real.memberEnd pt == some fn

/-- What `MembersRealized` asks of a control at point `pt` of function `fn`. -/
def goesOn (fn : String) (pt : SourcePt) (ctl : Control SourcePt) : Bool :=
  ctl.memberEntries.all (atMember fn) &&
    match real.inMember pt with
    | some _ => !ctl.leaves && ctl.continuations.all (atMember fn)
    | none => ctl.continuations.all fun n => (real.inMember n).isNone && (real.memberEnd n).isNone

/-- What `ControlCellsStructural` asks of it at node `i`. -/
def follows (fn : String) (i : Nat) (ctl : Control SourcePt) : Bool :=
  let b := bodyOf fn
  (ctl.continuations.all fun n => ((real.site n).any fun x => x.1 == fn && (b.succ i).contains x.2) ||
    real.memberEnd n == some fn) &&
  ctl.memberEntries.all fun n => ((real.site n).any fun x => x.1 == fn && (reachableVertices b).contains x.2) ||
    real.memberEnd n == some fn

/-- How a node that calls, and one that neither calls nor returns, ends. -/
def isKind (node : NodeView String) : Control SourcePt → Bool
  | .call e _ dests _ => match node with
    | .call site _ => entryOf? site.callee == some e && dests.length == 1 && !site.starts
    | _ => false
  | .start .. | .host .. | .endExecution .. | .ret .. | .tail .. | .atomicBegin .. => false
  | _ => match node with
    | .other => true
    | _ => false

def fits (fn : String) (i : Nat) (pt : SourcePt) (ctl : Control SourcePt) : Bool :=
  goesOn fn pt ctl && follows fn i ctl && isKind ((bodyOf fn).node i) ctl

/-- Every way the row at a point ends is one its node allows. -/
abbrev Ends (fn : String) (i : Nat) (pt : SourcePt) : Prop :=
  ∀ act, RowEnds (fun ctl => fits fn i pt ctl = true) (fun why => ¬ L6Stuck why) (Code.rowAt termCode pt act)

/-- Take each step of the row and let the kernel read where each way ends. -/
macro "pending_row" : tactic =>
  `(tactic| (intro act
             (repeat' row_step) <;> first
              | (show fits _ _ _ _ = true; kernel_rfl)
              | row_close))

theorem put_0 : Ends "put" 0 ⟨"put", [0], 0, none⟩ := by pending_row
theorem work_0 : Ends "work" 0 ⟨"work", [0], 0, none⟩ := by pending_row
theorem work_header : Ends "work" 1 ⟨"work", [0], 2, none⟩ := by pending_row
theorem work_end : Ends "work" 3 ⟨"work", [0], loopLaunchPhase, none⟩ := by pending_row
theorem work_exit : Ends "work" 4 ⟨"work", [0], leavePhase 1, none⟩ := by pending_row
theorem work_reads (base : ActId) (outer seen : List (String × ActId)) :
    Ends "work" 5 ⟨"work", [0, 0, 0], 0, some (.member ⟨"work", [0, 0], base, outer, ["a", "b"], seen, []⟩)⟩ := by
  pending_row
theorem work_launch (base : ActId) (outer seen : List (String × ActId)) (h k : Held) :
    Ends "work" 6 ⟨"work", [0, 0, 0], 0, some (.launch none [("a", h), ("b", k)]
      (some ⟨"work", [0, 0], base, outer, ["a", "b"], seen, []⟩))⟩ := by
  pending_row
theorem work_call (base : ActId) (outer seen : List (String × ActId)) :
    Ends "work" 7 ⟨"work", [0, 0, 0], 0, some (.member ⟨"work", [0, 0, 0], base, outer, ["a"], seen, []⟩)⟩ := by
  pending_row
theorem work_assign (base : ActId) (outer seen : List (String × ActId)) :
    Ends "work" 8 ⟨"work", [0, 0, 1], 0, some (.member ⟨"work", [0, 0, 1], base, outer, ["b"], seen, []⟩)⟩ := by
  pending_row
theorem main_0 : Ends "main" 0 ⟨"main", [0], 0, none⟩ := by pending_row
theorem main_a (base : ActId) (outer seen : List (String × ActId)) :
    Ends "main" 1 ⟨"main", [0], 0, some (.member ⟨"main", [0], base, outer, [], seen, []⟩)⟩ := by pending_row
theorem main_b (base : ActId) (outer seen : List (String × ActId)) :
    Ends "main" 2 ⟨"main", [1], 0, some (.member ⟨"main", [1], base, outer, [], seen, []⟩)⟩ := by pending_row
theorem main_call : Ends "main" 3 ⟨"main", [2], 0, none⟩ := by pending_row

end MemberProbe.CopyCases.Pending
