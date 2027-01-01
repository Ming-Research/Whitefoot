import Fixtures.Calls
import Fixtures.Concurrency
import Fixtures.SuffixCounterexamples
import Whitefoot.LaunchPlacesProof
import Whitefoot.SafetyProof.LaunchOrder

/-!
# The conditions on what the judges separate, on instances

`launchesSeparate` takes `SeparatesAsOwn7`, `LaunchFactsHold` and
`WidenedApartHolds`. An append to a window and a read of one of its elements,
which overlap by permission, meet the three and stand for disjoint slots
(`pairSeparate`, `pairStandsFor`). Judges that separate the last element from
an element the state does not tell apart from it do not meet the first, and
what they separate is one slot (`wrongJudges_refused`, `wrongJudges_unsound`).
Of two reference parameters that the row alone tells apart, `a.next` and
`b[i]`, the third holds in a store where `i` is below the length of the one
window both name (`rowApart_widened`), and not in one where `b` holds slots at
or after it (`beyondLength_refused`). A place that names selected entries of a
map stands for their length too (`entriesHeld`).
-/

namespace Probe.LaunchConditions

open Kernel
open Probe.Concurrency (takeAll)

/-- A view's place, here a resolved place. -/
abbrev Q := RPlace Nat

/-- Judges that read only the given answer of whether two places are
separated. -/
def judges (separate : Q → Q → Derived) : Judges Q where
  separate := separate
  obligations := fun _ => .proved
  separateWith := fun _ => separate
  steps := fun _ => noSteps
  basis := fun _ _ => false
  identity := fun _ _ => false
  body := fun _ _ => []
  callees := []
  next := fun _ => []
  oneWord := fun _ => true
  nodes := []
  holdsHandle := fun _ => false

/-- The answer OWN-7's judgment gives at a state. -/
def byOwn7 (o : OverlapAt Nat) (p q : Q) : Derived :=
  if judge o.tc o.pr p q == .disjoint then .proved else .unproved

/-- The view of a member that writes the places `writes` beside one that reads
`read`. -/
def twoMembers (writes : List Q) (read : Q) : SiteView Q :=
  .run [{ accesses := writes.map fun p => { use := .write, place := some p } },
    { accesses := [{ use := .read, place := some read }] }]

theorem lists_two {writes : List Q} {read q : Q} {k : Nat} (h : (twoMembers writes read).Lists k q) :
    (k = 0 ∧ q ∈ writes) ∨ (k = 1 ∧ q = read) := by
  obtain ⟨u, hu, e⟩ := h
  match k, hu with
  | 0, hu =>
    have hu : u ∈ writes.map (fun p => ({ use := .write, place := some p } : FootAccess Q)) := hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    cases e
    exact .inl ⟨rfl, hp⟩
  | 1, hu =>
    have hu : u ∈ [({ use := .read, place := some read } : FootAccess Q)] := hu
    cases List.mem_singleton.mp hu
    cases e
    exact .inr ⟨rfl, rfl⟩
  | _ + 2, hu =>
    have hu : u ∈ ([] : List (FootAccess Q)) := hu
    cases hu

section
variable {P : Type} (r : LaunchReading P Q Nat) (m₀ : Machine P) (f : Frame P) (v : Valuation)

/-- Judges that answer as OWN-7's judgment does at a point meet
`SeparatesAt` there, where each place names itself. -/
theorem separatesAt_own7 {views : P → SiteView Q} {states : P → OverlapAt Nat}
    {val : Machine P → Frame P → Valuation} {targets : Machine P → Frame P → Nat × String → Option Sel} (pt : P) :
    SeparatesAt (judges (byOwn7 (states pt)))
      (LaunchReading.ofLaunch views states (fun _ q => some (.path q)) val targets) pt := by
  rintro k k' p q ask l l' ⟨_, _, _, asked, el, el'⟩
  cases el
  cases el'
  have says : byOwn7 (states pt) p q = .proved := by
    cases ask with
    | none => exact asked
    | some rels =>
      obtain ⟨_, _, _, _, _, says⟩ := asked
      exact says
  refine .inr ?_
  show judgeLoc (states pt).tc (states pt).pr ((Loc.path p).mapSyms id) ((Loc.path q).mapSyms id) = .disjoint
  rw [Loc.mapSyms_id, Loc.mapSyms_id]
  unfold byOwn7 at says
  split at says
  · rename_i apart
    exact beq_iff_eq.mp apart
  · cases says

/-- `LaunchReading.Stands`, decided. -/
def standsB (l : Loc Nat) : Bool :=
  l.heldAt (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) &&
    l.targetHeld (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f)

/-- The machine places a location stands for at a launch. -/
def placesB (l : Loc Nat) : List Place :=
  ((l.select (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f)).map Sel.reach).getD []

variable {r m₀ f v}

theorem denotes_of {k : Nat} {q : Q} {l : Loc Nat} {x : Place} (lists : (r.views f.point).Lists k q)
    (loc : r.loc f.point q = some l) (value : r.value m₀ f k q v) (stands : standsB r m₀ f v l.duringCall = true)
    (selects : (placesB r m₀ f v l.duringCall).contains x = true) :
    launchDenotes r m₀ f k q (r.place f.point f.act x) := by
  obtain ⟨held, target⟩ := Bool.and_eq_true_iff.mp stands
  obtain ⟨sel, selected, mem⟩ := ViewsProof.mem_places (List.contains_iff_mem.mp selects)
  exact ⟨lists, l, v, loc, value, ⟨held, target⟩, sel, selected, x, mem, rfl⟩

end

/-! ## A permitted pair -/

/-- A window of three slots with its first ones filled. -/
def window (len : Nat) : Owned :=
  OwnFixture.storage len 3 0 ((List.range 3).map fun i => if i < len then some (OwnFixture.u i) else none)

/-- Slot `i` of the window at a place. -/
def slot (p : Place) (i : Nat) : Place := p.below [Layout.slots, i]

def wPlace : Place := Place.binding ([], 0) "w"

def w : Q := ⟨.binding "w", []⟩
def wNext : Q := ⟨.binding "w", [.part 0 .next]⟩
def wLast : Q := ⟨.binding "w", [.part 0 .last]⟩
def wLen : Q := ⟨.binding "w", [.measure Layout.len]⟩

/-- `w[i]`, its subscript the value symbol 0 captured. -/
def wAt : Q := ⟨.binding "w", [.index 0 0]⟩

/-- A function that fills two slots of `w` and overlaps two calls: one that
appends, and one that reads `w[1]`. -/
def pairCode : Script := ⟨[
  [ fun _ => .write wPlace (.owned (window 2)) (.finish (.goto (0, 1))),
    fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun _ => .write (slot wPlace 2) (.owned (OwnFixture.u 9))
      (.write (wPlace.below [Layout.len]) (.owned (OwnFixture.u 3)) (.finish (.ret []))) ],
  [ fun _ => .read (slot wPlace 1) fun _ => .finish (.ret []) ]
]⟩

/-- The state at the launch proves only that the subscript is below the
window's length. -/
def pairState : OverlapAt Nat where
  tc := SuffixCounter.tcA
  pr := fun q => q == .ltLen 0 w
  resolve := fun _ => none
  opened := []

def pairViews : Pt → SiteView Q
  | (0, 1) => twoMembers [wNext, wLen] wAt
  | _ => .run []

/-- The value of the subscript at the launch. -/
def pairVal : Valuation := fun s => if s == 0 then 1 else s.own

def pairReading : LaunchReading Pt Q Nat :=
  .ofLaunch pairViews (fun _ => pairState) (fun _ q => some (.path q)) (fun _ _ => pairVal) fun _ _ _ => none

def pairJudges : Judges Q := judges (byOwn7 pairState)

-- The judgment permits the two members to overlap.
#guard (pairReading.views (0, 1)).permits pairJudges

/-- What a launching machine shows: the point of the launch, well-formed
references, the state's answer true, the slots the two calls reach, and a
trace with no race. -/
def launchOk (m : Machine Pt) (f : Frame Pt) : Bool :=
  f.point == (0, 1) && heldWellFormed m.store f.act &&
    (Query.ltLen 0 w).holds SuffixCounter.tcA pairVal m.store f.act &&
    (standsB pairReading m f pairVal (Loc.path wNext).duringCall &&
      (placesB pairReading m f pairVal (Loc.path wNext).duringCall).contains (slot wPlace 2)) &&
    (standsB pairReading m f pairVal (Loc.path wAt).duringCall &&
      (placesB pairReading m f pairVal (Loc.path wAt).duringCall).contains (slot wPlace 1)) &&
    !racesE m.trace.toList

/-- The test of a strand that runs a row which ends in a launch. A strand
that waits for its members has the same frame, and is not tested. -/
def pairNode (m : Machine Pt) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.frames with
    | .run, f :: _ =>
      match execRow st.reach (Code.rowAt pairCode f.point f.act) m.store [] with
      | .ok _ _ (.overlap _ _ _) => launchOk m f
      | _ => true
    | _, _ => true

theorem pairWalk :
    walk pairCode takeAll.unordered pairNode (fun _ _ => ()) (fun _ _ => true) 12 () (Machine.start pairCode) =
      true := by
  decide +kernel

theorem pair_launch {m₀ : Machine Pt} {st : Strand Pt} {f : Frame Pt} {members : List (Pt × List (String × Held))}
    {cells : List Cell} {next : Pt} (reached : Reaches pairCode takeAll (Machine.start pairCode) m₀)
    (site : AtSite pairCode m₀ st f members cells next) : launchOk m₀ f = true := by
  have node : pairNode m₀ = true := walk_reaches pairWalk (reaches_unordered reached)
  obtain ⟨there, _, mode, ⟨_, frames⟩, _, _, row⟩ := site
  unfold pairNode at node
  have here := List.all_eq_true.mp node st (List.mem_of_find?_eq_some there)
  simp only [mode, frames, row] at here
  exact here

theorem pairFacts : LaunchFactsHold pairCode takeAll pairJudges pairReading := by
  intro m₀ f ⟨reached, _, _, _, _, _, site⟩
  have ok := pair_launch reached site
  simp only [launchOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, held⟩, below⟩, _⟩, _⟩, _⟩ := ok
  refine ⟨SuffixCounter.lawfulA, ?_, ?_, fun _ _ _ _ _ _ _ _ => rfl, ?_, held⟩
  · rintro _ _ _ _ _ _ _ ⟨_, _, _, rfl, rfl⟩
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨_, _, _, rfl, rfl⟩ q _ says
    have e : q = .ltLen 0 w := beq_iff_eq.mp (show (q == Query.ltLen 0 w) = true from says)
    subst e
    exact below
  · intro _ _ _ _ _ _ _ _ _ _ answered _ _
    have e := beq_iff_eq.mp (show (Query.apart _ _ == Query.ltLen 0 w) = true from answered.answer)
    cases e

theorem pairWidened : WidenedApartHolds pairCode takeAll pairJudges pairReading := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ answered
  have e := beq_iff_eq.mp (show (Query.apart _ _ == Query.ltLen 0 w) = true from answered.answer)
  cases e

/-- The pair meets the conditions, so what its judges separate is apart. -/
theorem pairSeparate :
    LaunchesSeparate pairCode takeAll pairJudges pairReading.views (launchDenotes pairReading) := by
  exact launchesSeparate_of (fun _ f _ => separatesAt_own7 (states := fun _ => pairState) f.point) pairFacts
    pairWidened

/-- The conclusion is not empty: an execution launches the pair, where the
append stands for the free slot and the read for the slot it reads. -/
theorem pairStandsFor : ∃ m₀ f, LaunchingAt pairCode takeAll m₀ f ∧
    launchDenotes pairReading m₀ f 0 wNext (slot wPlace 2) ∧
    launchDenotes pairReading m₀ f 1 wAt (slot wPlace 1) := by
  have shown : ((stepAt pairCode takeAll (Machine.start pairCode) (.strand [])).bind
      fun m => m.sitePoint? pairCode [] 0) = some (0, 1) := by decide +kernel
  obtain ⟨m, first, point⟩ := Option.bind_eq_some_iff.mp shown
  obtain ⟨m₀, st, f, members, cells, next, start, _, site, _⟩ :=
    LaunchViews.sitePoint_site (.step _ _ _ _ first (.refl _)) point
  have ok := pair_launch start site
  simp only [launchOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨point, _⟩, _⟩, append⟩, read⟩, free⟩ := ok
  have raceFree : ¬Race m₀.trace := by
    intro race
    rw [racesE_of_races race] at free
    cases free
  have launching : LaunchingAt pairCode takeAll m₀ f := ⟨start, raceFree, st, members, cells, next, site⟩
  have view : pairReading.views f.point = twoMembers [wNext, wLen] wAt := by
    rw [beq_iff_eq.mp point]
    rfl
  refine ⟨m₀, f, launching, denotes_of ?_ rfl rfl append.1 append.2, denotes_of ?_ rfl rfl read.1 read.2⟩
  · rw [view]
    exact ⟨_, List.mem_cons_self, rfl⟩
  · rw [view]
    exact ⟨_, List.mem_cons_self, rfl⟩

/-! ## Judges that separate too much -/

/-- Judges that separate every pair. -/
def wrongJudges : Judges Q := judges fun _ _ => .proved

/-- A call that removes the last element beside the read of `w[1]`. -/
def removalReading : LaunchReading Pt Q Nat := { pairReading with views := fun _ => twoMembers [wLast] wAt }

def launchFrame : Frame Pt := { point := (0, 1), act := ([], 0), origin := [] }

def removalMachine : Machine Pt :=
  { store := { roots := [(.binding ([], 0) "w", .owned (window 2))], acts := [([], 0)] } }

/-- They do not meet the condition, for OWN-7's judgment overlaps the two. -/
theorem wrongJudges_refused : ¬SeparatesAt wrongJudges removalReading (0, 1) := by
  intro h
  have apart := h 0 1 wLast wAt none (.path wLast) (.path wAt)
    ⟨by decide, ⟨_, List.mem_cons_self, rfl⟩, ⟨_, List.mem_cons_self, rfl⟩, rfl, rfl, rfl⟩
  revert apart
  decide +kernel

/-- And what they separate is one slot. -/
theorem wrongJudges_unsound : ¬SeparationSound wrongJudges (fun _ _ => removalReading.views (0, 1))
    (fun _ _ => launchDenotes removalReading removalMachine launchFrame) := by
  intro h
  have apart := h [] 0 0 1 wLast wAt (slot wPlace 1) (slot wPlace 1) (by decide)
    (denotes_of (v := pairVal) ⟨_, List.mem_cons_self, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel))
    (denotes_of (v := pairVal) ⟨_, List.mem_cons_self, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel)) (.inl rfl)
  revert apart
  decide +kernel

/-! ## Two reference parameters -/

def aNext : Q := ⟨.refParam "a", [.part 0 .next]⟩
def b : Q := ⟨.refParam "b", []⟩
def bAt : Q := ⟨.refParam "b", [.index 0 0]⟩

/-- What the row's answer reads of the parameters' types: they carry no
invariant [EFF-5]. -/
local instance : TypeSys Nat where
  rangeReferent _ := false
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads _ _ _ := []

/-- `f(a, b, i)` with the row `writes(a.next), reads(b[i])`. -/
def twoParams : Boundary Nat Calls.Clause where
  params := [{ name := "a", mode := .ref, type := 0 }, { name := "b", mode := .ref, type := 0 },
    { name := "i", mode := .owned, type := 1 }]
  results := []
  row := [{ cat := .writes, root := "a", steps := [.part .next] },
    { cat := .reads, root := "b", steps := [.index "i"] }]
  waits := false
  requires := []
  ensures := []
  supplied := false

/-- The state in `f`, which knows that `i` is below the length of what `b`
names, with the row's answer that two places are apart. -/
def paramState : OverlapAt Nat :=
  OverlapAt.withRow twoParams
    { tc := SuffixCounter.tcA
      pr := fun q => q == .ltLen 0 b
      resolve := fun c => match c.root, c.steps with
        | .refParam "a", [.part .next] => some (.path aNext)
        | .refParam "b", [.index "i"] => some (.path bAt)
        | _, _ => none
      opened := [] }

/-- `f` overlaps an append through `a` with a read of `b[i]`, `i` being
`index`. -/
def paramVal (index : Nat) : Valuation := fun s => if s == 0 then index else s.own

def paramReading (index : Nat) : LaunchReading Unit Q Nat :=
  .ofLaunch (fun _ => twoMembers [aNext] bAt) (fun _ => paramState) (fun _ q => some (.path q))
    (fun _ _ => paramVal index) fun _ _ _ => none

def paramJudges : Judges Q := judges (byOwn7 paramState)

def paramFrame : Frame Unit := { point := (), act := ([], 1), origin := [] }

/-! A local launch reading need not be a reachable machine. The window
holds a handle back to itself. Reading through it selects the whole object,
including the head word used to find the slot. No member writes anything. -/
namespace FrozenCycle

def path : Q := ⟨.binding "h", [.content, .part 0 .filled, .index 0 0, .content]⟩
def headPath : Q := ⟨.binding "h", [.content, .measure Layout.head]⟩
def object : Place := ⟨.frozen ([], 0), []⟩
def word : Place := object.below [Layout.head]

def machine (child : ObjId) : Machine Unit :=
  { store :=
      { roots := [(.binding paramFrame.act "h", .owned (.handle ([], 0))),
          (.frozen ([], 0), .owned (OwnFixture.storage 1 1 0 [some (.handle child)]))],
        acts := [paramFrame.act] } }

def loopStore := machine ([], 0)

def reading : LaunchReading Unit Q Nat :=
  .ofLaunch (fun _ => twoMembers [] path) (fun _ => paramState) (fun _ q => some (.path q))
    (fun _ _ => paramVal 0) fun _ _ _ => none

private theorem onlyReader {k : Nat} {p : Q} (listed : (twoMembers [] path).Lists k p) : k = 1 := by
  rcases lists_two listed with ⟨_, h⟩ | ⟨eq, _⟩
  · cases h
  · exact eq

theorem grounds : LaunchGroundsAt paramJudges reading loopStore paramFrame := by
  refine ⟨SuffixCounter.lawfulA, by decide +kernel, ?_⟩
  rintro p q ask l l' v v' ⟨k, k', ⟨ne, lp, lq, _, _, _⟩, _, _⟩
  exact False.elim (ne ((onlyReader lp).trans (onlyReader lq).symm))

theorem noWriter {k : Nat} {p : Q} (listed : (twoMembers [] path).Lists k p)
    (u : FootAccess Q) (mem : u ∈ ((twoMembers [] path).member k).accesses) : u.use.writes = false := by
  rw [onlyReader listed] at mem
  have eq : u = { use := .read, place := some path } := List.mem_singleton.mp mem
  rw [eq]
  rfl

theorem found : (launchDenotes reading loopStore paramFrame).found 1 path object word := by
  refine ⟨⟨{ use := .read, place := some path }, List.mem_singleton.mpr rfl, rfl⟩,
    .path path, paramVal 0, rfl, rfl, ⟨?_, rfl⟩,
    ⟨.one object, rfl, object, List.mem_singleton.mpr rfl, rfl⟩,
    ⟨.one object, rfl⟩, .path headPath, ?_, .one word, rfl, word, List.mem_singleton.mpr rfl, rfl⟩ <;>
    decide +kernel

theorem strict_fails : ¬(∀ k p x w, (launchDenotes reading loopStore paramFrame).found k p x w →
    x.overlaps w = false) := by
  intro h
  exact Bool.eq_false_iff.mp (h 1 path object word found) (by decide +kernel)

theorem positions : PositionReadsApart paramJudges (fun _ _ => twoMembers [] path)
    (fun _ _ => launchDenotes reading loopStore paramFrame) := by
  apply grounds.positions
  rintro _ _ _ _ _ _ _ stands ⟨u, mem, _, _, writes⟩
  exact False.elim (Bool.eq_false_iff.mp (noWriter stands.1 u mem) writes)

example : object.clashes word = false := positions.2 [] 0 1 path object word found

#guard object.overlaps word
#guard !object.clashes word
#guard (placesB reading (machine ([], 2)) paramFrame (paramVal 0) (.path path)).all
  (fun x => !x.overlaps word)
#guard (placesB reading (machine ([], 2)) paramFrame (paramVal 0) (.path path)).length == 1

end FrozenCycle

/-- `f` running with `a` and `b` holding the given references, `a` to the
caller's window `x`. -/
def paramMachine (len : Nat) (held : Held) : Machine Unit :=
  { store :=
      { roots := [(.binding ([], 0) "x", .owned (window len)),
          (.binding ([], 1) (entryName "a"), .ref (Place.binding ([], 0) "x")),
          (.binding ([], 1) (entryName "b"), held)],
        acts := [([], 0), ([], 1)] } }

/-- Both parameters name the window, which holds two elements. -/
def sameWindow : Machine Unit := paramMachine 2 (.ref (Place.binding ([], 0) "x"))

/-- `b` holds all three slots of the window, of which one is filled. -/
def beyondLength : Machine Unit :=
  let x := Place.binding ([], 0) "x"
  paramMachine 1 (.range x.run [slot x 0, slot x 1, slot x 2])

-- Only the row's answer separates the two, and the judges answer so.
#guard paramState.pr (.apart aNext bAt)
#guard paramJudges.separate aNext bAt == .proved
#guard heldWellFormed sameWindow.store ([], 1) && heldWellFormed beyondLength.store ([], 1)

/-- Check every cut from the base to the final slot. Longer cuts
give the same selection as the full path. -/
private def spareCuts (tc : TypeCells Nat) (v : Valuation) (s : Store) (act : ActId)
    (p : Q) (y : Sel) : Bool :=
  (List.range (p.steps.length + 1)).all fun k =>
    (concretize tc v s act (p.take k)).all fun z => z.storage.root.isFrozen || !y.holds z.storage

private theorem cuts_sound {tc : TypeCells Nat} {v : Valuation} {s : Store} {act : ActId}
    {p : Q} {y : Sel} (h : spareCuts tc v s act p y = true) :
    ∀ k z, concretize tc v s act (p.take k) = some z → y.clears z := by
  intro k z hit ordinary
  have eq : p.take (min k p.steps.length) = p.take k := by
    by_cases le : k ≤ p.steps.length
    · rw [Nat.min_eq_left le]
    · have ge := Nat.le_of_lt (Nat.lt_of_not_le le)
      simp [Nat.min_eq_right ge, RPlace.take, List.take_of_length_le ge]
  have ok := List.all_eq_true.mp h (min k p.steps.length)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _)))
  simpa only [eq, hit, Option.all_some, ordinary, Bool.false_or, Bool.not_eq_true'] using ok

private theorem check_pair {tc : TypeCells Nat} {v : Valuation} {s : Store} {act : ActId}
    {ps : Q × Q} (apart : (Query.apart ps.1 ps.2).holds tc v s act = true)
    (cuts : ((concretize tc v s act ps.1).all fun x =>
      (concretize tc v s act ps.2).all fun y =>
        spareCuts tc v s act ps.1 y && spareCuts tc v s act ps.2 x) = true) :
    LaunchApart tc v s act ps := by
  refine ⟨apart, fun x y left right => ?_⟩
  simp only [left, right, Option.all_some, Bool.and_eq_true] at cuts
  exact ⟨cuts_sound cuts.1, cuts_sound cuts.2⟩

/-! A member follows the handle in slot zero. The other member
writes the next slot, which is slot one in this store. -/
namespace FrozenSlots

-- The filled part reads head and cap. The index acts on that captured range.
def path : Q := ⟨.binding "w", [.part 0 .filled, .index 0 0, .content]⟩
def headPath : Q := ⟨.binding "w", [.measure Layout.head]⟩
def headWord := wPlace.below [Layout.head]
def value : Place := ⟨.frozen ([], 0), []⟩

def machine : Machine Pt :=
  { store :=
      { roots := [(.binding ([], 0) "w", .owned (OwnFixture.storage 1 2 0 [some (.handle ([], 0)), none])),
          (.frozen ([], 0), .owned (OwnFixture.u 7))],
        acts := [([], 0)] } }

def reading : LaunchReading Pt Q Nat :=
  .ofLaunch (fun _ => twoMembers [wNext] path) (fun _ => pairState) (fun _ q => some (.path q))
    (fun _ _ => paramVal 0) fun _ _ _ => none

theorem grounds : LaunchGroundsAt pairJudges reading machine launchFrame := by
  have facts : LaunchFactsHoldAt pairJudges reading machine launchFrame := by
    refine ⟨SuffixCounter.lawfulA, ?_, ?_, fun _ _ _ _ _ _ _ _ => rfl, ?_, by decide +kernel⟩
    · rintro _ _ _ _ _ _ _ ⟨_, _, _, rfl, rfl⟩
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro _ _ _ _ _ _ _ ⟨_, _, _, rfl, rfl⟩ q _ says
      have e : q = .ltLen 0 w := beq_iff_eq.mp (show (q == Query.ltLen 0 w) = true from says)
      subst q
      change (Query.ltLen 0 w).holds SuffixCounter.tcA (paramVal 0) machine.store launchFrame.act = true
      decide +kernel
    · intro _ _ _ _ _ _ _ _ _ _ answered
      have e := beq_iff_eq.mp (show (Query.apart _ _ == Query.ltLen 0 w) = true from answered.answer)
      cases e
  refine facts.grounds ?_ (separatesAt_own7 (states := fun _ => pairState) launchFrame.point)
  intro _ _ _ _ _ _ _ _ _ _ answered
  have e := beq_iff_eq.mp (show (Query.apart _ _ == Query.ltLen 0 w) = true from answered.answer)
  cases e

private def places := placesB reading machine launchFrame (paramVal 0)

private theorem selected {l : Loc Nat} {x : Place}
    (h : reading.Selects machine launchFrame (paramVal 0) l x) : x ∈ places l := by
  obtain ⟨sel, hit, y, mem, rfl⟩ := h
  unfold places placesB
  rw [hit]
  exact mem

theorem spares : WritesSpareWordsAt reading machine launchFrame := by
  rintro k j p q a y ⟨listed, l, v, el, rfl, _, _, wl, hw, ha⟩
    ⟨other, l', v', el', rfl, _, hy⟩ ⟨u, hu, _, _, wr⟩
  cases el
  cases el'
  have mem : a ∈ (((Loc.path p).duringCall.positionReads SuffixCounter.tcA).flatMap places) :=
    List.mem_flatMap.mpr ⟨wl, hw, selected ha⟩
  rcases lists_two (show (twoMembers [wNext] path).Lists j q from other) with ⟨rfl, hq⟩ | ⟨rfl, rfl⟩
  · cases List.mem_singleton.mp hq
    have ok : [wNext, path].all (fun t =>
        (((Loc.path t).duringCall.positionReads SuffixCounter.tcA).flatMap places).all fun x =>
          (places (Loc.path wNext).duringCall).all fun z => !x.covers z) = true := by decide +kernel
    have hp : p ∈ [wNext, path] := by
      rcases lists_two (show (twoMembers [wNext] path).Lists k p from listed) with ⟨_, hp⟩ | ⟨_, rfl⟩
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hp))
      · exact List.mem_cons.mpr (.inr List.mem_cons_self)
    simpa using List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok p hp) a mem) y (selected hy)
  · have eq : u = { use := .read, place := some path } := List.mem_singleton.mp hu
    rw [eq] at wr
    cases wr

theorem found : (launchDenotes reading machine launchFrame).found 1 path value headWord := by
  refine ⟨⟨{ use := .read, place := some path }, List.mem_singleton.mpr rfl, rfl⟩,
    .path path, paramVal 0, rfl, rfl, ⟨?_, rfl⟩,
    ⟨.one value, rfl, value, List.mem_singleton.mpr rfl, rfl⟩,
    ⟨.one value, rfl⟩, .path headPath, ?_, .one headWord, rfl, headWord, List.mem_singleton.mpr rfl, rfl⟩ <;>
    decide +kernel

theorem strict : headWord.overlaps (slot wPlace 1) = false := by
  have other : launchDenotes reading machine launchFrame 0 wNext (slot wPlace 1) :=
    denotes_of (r := reading) (m₀ := machine) (f := launchFrame) (l := .path wNext)
      (v := paramVal 0) (x := slot wPlace 1) ⟨_, List.mem_cons_self, rfl⟩ rfl rfl
      (by decide +kernel) (by decide +kernel)
  obtain ⟨listed, l, v, loc, val, stands, _, words⟩ := found
  exact ov_unfrozen_right rfl ((grounds.positions spares).1 [] 0 1 0 path wNext headWord (slot wPlace 1)
    (by decide) ⟨listed, l, v, loc, val, stands, words⟩ other
    ⟨{ use := .write, place := some wNext }, List.mem_cons_self, rfl, rfl, rfl⟩ (.inl (by decide +kernel)))

-- The final value is outside the window, but replacing the window
-- destroys the prefix used to find it. Writing the word itself also fails.
#guard !wPlace.overlaps value
#guard !spareCuts SuffixCounter.tcA (paramVal 0) machine.store launchFrame.act path (.one wPlace)
#guard pairJudges.separate path w != .proved

def headWriter : LaunchReading Pt Q Nat :=
  { reading with views := fun _ => twoMembers [headPath] path }

theorem head_refused : ¬ WritesSpareWordsAt headWriter machine launchFrame := by
  intro safe
  obtain ⟨_, l, v, loc, val, stands, _, words⟩ := found
  have bad := safe 1 0 path headPath headWord headWord
    ⟨⟨{ use := .read, place := some path }, List.mem_singleton.mpr rfl, rfl⟩,
      l, v, loc, val, ⟨stands.held, stands.target⟩, words⟩
    (denotes_of (r := headWriter) (l := .path headPath) (x := headWord) (v := paramVal 0)
      ⟨_, List.mem_cons_self, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel))
    ⟨{ use := .write, place := some headPath }, List.mem_cons_self, rfl, rfl, rfl⟩
  exact Bool.eq_false_iff.mp bad (ov_covers_refl _)

end FrozenSlots

/-- With `i = 1` below the length, `a.free` is apart from `b[i]` as `a.next`
is. -/
theorem rowApart_widened : WidenedApartHoldsAt paramJudges (paramReading 1) sameWindow paramFrame := by
  rintro p q ask l l' v v' ⟨k, k', ⟨ne, lp, lq, _, el, el'⟩, rfl, rfl⟩ _ _ _ _ _ _
  cases el
  cases el'
  have lp : (twoMembers [aNext] bAt).Lists k p := lp
  have lq : (twoMembers [aNext] bAt).Lists k' q := lq
  rcases lists_two lp with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ <;> rcases lists_two lq with ⟨rfl, hq⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl ne
  · cases List.mem_singleton.mp hp
    apply check_pair <;> decide +kernel
  · cases List.mem_singleton.mp hq
    apply check_pair <;> decide +kernel
  · exact absurd rfl ne

-- In the second store `a.next` is apart from `b[2]`,
#guard (Query.apart aNext bAt).holds SuffixCounter.tcA (paramVal 2)
  beyondLength.store ([], 1)

/-- but `a.free` is not: the append's later slots are elements `b` holds past
the window's length. -/
theorem beyondLength_refused : ¬WidenedApartHoldsAt paramJudges (paramReading 2) beyondLength paramFrame := by
  intro h
  have apart := h aNext bAt none (.path aNext) (.path bAt) (paramVal 2) (paramVal 2)
    ⟨0, 1, ⟨by decide, ⟨_, List.mem_cons_self, rfl⟩, ⟨_, List.mem_cons_self, rfl⟩,
      show paramJudges.separate aNext bAt = .proved by decide +kernel, rfl, rfl⟩, rfl, rfl⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, rfl⟩
    ⟨by decide +kernel, rfl⟩
  have final := apart.1
  revert final
  decide +kernel

/-! ## The length of selected entries -/

/-- `b` holds one selected entry of what `x` names. -/
def entriesHeld : Machine Unit :=
  let x := Place.binding ([], 0) "x"
  paramMachine 2 (.range x.keyedBase [slot x 0])

/-- Where a map keeps the number 1, the length of one selected entry. -/
def lengthOne : Place := (Place.binding ([], 0) "x").below [Layout.lengths, 1]

-- Even an empty keyed selection reaches the table. Testing only whether
-- it holds the table misses equality, but it holds the child at index 1.
private def emptyEntries : Sel := .elems (Place.binding ([], 0) "x").keyedBase []
private def lengthsTable := (Place.binding ([], 0) "x").below [Layout.lengths]

#guard emptyEntries.reach.contains lengthsTable
#guard !emptyEntries.holds lengthsTable
#guard emptyEntries.holds lengthOne
#guard !lengthsTable.covers (Place.binding ([], 0) "x")

-- The place `b` of a member's view covers a read of `b.len` where `b` holds
-- selected entries, though no entry covers it; an ordinary range has no such place.
#guard standsB (paramReading 0) entriesHeld paramFrame (paramVal 0) (.path b)
#guard (placesB (paramReading 0) entriesHeld paramFrame (paramVal 0) (.path b)).any (·.covers lengthOne)
#guard !(slot (Place.binding ([], 0) "x") 0).covers lengthOne
#guard !(placesB (paramReading 0) beyondLength paramFrame (paramVal 0) (.path b)).any (·.covers lengthOne)

/-! ## A loop-header summary, and a step below a part -/

/-- `w.next` and `w[1]` below the current target of a reference variable that
is the window. -/
def below (s : StepR Nat) : Loc Nat := .cover w (0, "r") [s] {}

def target : Nat × String → Option Sel := fun _ => some (.one wPlace)

def selected (l : Loc Nat) : Option (List Place) :=
  (l.duringCall.select SuffixCounter.tcA pairVal removalMachine.store ([], 0)
    target).map Sel.places

#guard judgeLoc SuffixCounter.tcA (fun q => q == .ltLen 0 w) (below (.part 0 .next)) (below (.index 0 0)) == .disjoint
#guard selected (below (.part 0 .next)) == some [slot wPlace 2]
#guard selected (below (.part 0 .last)) == some [slot wPlace 0, slot wPlace 1]
#guard selected (below (.index 0 0)) == some [slot wPlace 1]

-- A path below a part selects nothing, so an access it names is not covered
-- (#2018).
#guard selected (.path wLast) == some [slot wPlace 0, slot wPlace 1]
#guard selected (.path ⟨.binding "w", [.part 0 .last, .field 0]⟩) == none

end Probe.LaunchConditions

open Kernel in
-- The two comparisons need only launches that led to this destination.
example {C P Q T : Type} [Code C P] [DecidableEq T] {c : C} {env : Env}
    {J : Judges Q} {r : LaunchReading P Q T} {m : Machine P}
    (own : ∀ u f, LaunchingAt c env u f → SeparatesAt J r f.point)
    (past : ∀ {o n u f}, Launched c env m o n u f →
      LaunchFactsHoldAt J r u f ∧ WidenedApartHoldsAt J r u f ∧ WritesSpareWordsAt r u f) :
    SeparationSound J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) ∧
    PositionReadsApart J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) :=
  have grounds {o n u f} (h : Launched c env m o n u f) : LaunchGroundsAt J r u f :=
    have ⟨st, members, cells, next, _, site, _⟩ := h.passed
    (past h).1.grounds (past h).2.1 (own u f ⟨h.reached, h.raceFree, st, members, cells, next, site⟩)
  ⟨launchesSeparateAt grounds, launchWordsApartAt grounds fun h => (past h).2.2⟩

open Kernel Kernel.PrefixInduction in
-- Coverage of later member accesses, supplied over the execution, fits the
-- step of the concrete reading at its own edge.
example {c : Started SiteCode} {env : Env} {u m : Machine SourcePt} {s : StepSource}
    (h : SiteInputs c env c.code.judges (siteReading c env))
    (covered : MemberAccessesCovered c env (siteReading c env).views (launchDenotes (siteReading c env)))
    (layered : RoutesLayered c env (siteReading c env).views (launchDenotes (siteReading c env)))
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u s = some m) (previous : Ordered u)
    (past : Before c env (AtLaunch c env c.code.judges (siteReading c env)) m)
    (counts : Before c env HandlesCountedIn m) (now : HandlesCountedIn m) : Ordered m :=
  h.step (layered u m s reach previous.1 edge _ (denotesAt_reads c env _ m)) reach edge previous past (covered u m s reach previous.1 edge) counts now

open Kernel Kernel.PrefixInduction in
-- Where launches run in order, a reader needs the readings of `m` and of the
-- machines before it, and the launch answers of those before it. Nothing is
-- known here of a later machine, nor of a launch at `m` itself.
example {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {D B : Type} [Code D B] {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (h : SiteInputs (R.started src start received) env (R.judges src) (w.launchReading src))
    (run : Execution (R.started src start received) env (m :: xs)) (none : NoneTaken m)
    (past : Before (R.started src start received) env
      (SequentialArrivals.Supplied D B (w.realized src env start received)) m)
    (here : SequentialArrivals.Supplied D B (w.realized src env start received) m)
    (launch : Before (R.started src start received) env
      (AtLaunch (R.started src start received) env (R.judges src) (w.launchReading src)) m) : Ordered m :=
  (readerInOrder h (fun z passed _ => past.inclusive here z passed)
    (fun z v s reach step rest _ _ => launch z v s reach step rest) run none).2.2
