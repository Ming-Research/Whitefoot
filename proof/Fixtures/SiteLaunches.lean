import Fixtures.DerivedSites
import Fixtures.RowsRealized
import Whitefoot.Literal
import Whitefoot.RaceByEvents
import Whitefoot.SiteLaunches
import Whitefoot.SoloOffsets

/-! # The place a view names for an offset its iteration computes

In `for (i in 0..2) { let k = i + 1; set a[k] = i; }` the view of an iteration
writes `a[k]`, and `k` has no value at the launch. The second iteration's place
stands for the element that iteration writes when it runs (`second_element`),
and for no other of the array: the value of `k` is the one its own run reads
(`SiteValue`), and `a` is selected in the launch's store. -/

namespace SiteLaunches

open Kernel

/-- The program, read from its lines. -/
def program : Source :=
  DerivedSites.mainOf (DerivedSites.array "a" 3 ::
    DerivedSites.times 2 ["    let k = i + 1_u64;", "    set a[k] = i;"])

open Lean Elab Term in
/-- The program as a term, so that the kernel does not parse the lines again. -/
elab "program_source%" : term => return Probe.RowsRealized.sourceExpr program

/-- The loop's code, with its derived site. -/
def sites : SiteCode :=
  ⟨{ source := program_source%, params := secondCaseParams }, [{ fn := "main", first := [1], form := .loop }]⟩

#guard sitesOf secondCaseParams sites.base.source == sites.sites

/-- An execution of it, whose entry receives nothing. -/
def code : Started SiteCode := ⟨sites, {}, EntryStart.formed_empty⟩

def env : Env := { overlap := fun _ _ => true }

/-- The machine after `n` steps of the root's strand. -/
def ahead : Nat → Machine SourcePt → Machine SourcePt
  | 0, m => m
  | n + 1, m => ((stepBy code env m []).map (ahead n)).getD m

theorem ahead_reaches : ∀ (n : Nat) (m : Machine SourcePt), Reaches code env m (ahead n m)
  | 0, m => .refl m
  | n + 1, m => by
    unfold ahead
    cases h : stepBy code env m [] with
    | none => exact .refl m
    | some m' => exact .step _ m' _ (.strand []) h (ahead_reaches n m')

/-- Whether the root's strand stands at the launch of a site. -/
def launches (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      match execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
      | .ok _ _ (.overlap ..) => true
      | _ => false
    | _, _, _ => false
  | none => false

/-- The frame the root's strand runs. -/
def frameOf (m : Machine SourcePt) : Frame SourcePt :=
  ((m.strand? []).bind (·.frames.head?)).getD { point := { fn := "", pos := [] }, act := ([], 0), origin := [] }

theorem atSite_of_launches {m : Machine SourcePt} (h : launches m = true) :
    ∃ st members cells next, m.strand? [] = some st ∧ st.id = [] ∧ st.frames.head? = some (frameOf m) ∧
      AtSite code m st (frameOf m) members cells next := by
  unfold launches at h
  cases there : m.strand? [] with
  | none => simp [there] at h
  | some st =>
    have id : st.id = [] := by simpa using List.find?_some there
    simp only [there] at h
    split at h
    · rename_i f callers pending mode frames
      have frame : frameOf m = f := by simp [frameOf, there, frames]
      split at h
      · rename_i store evs members cells next row
        refine ⟨st, members, cells, next, rfl, id, by rw [frame, frames]; rfl, ?_⟩
        rw [frame]
        exact ⟨by rw [id]; exact there, pending, mode, ⟨callers, frames⟩, store, evs, row⟩
      · cases h
    · cases h

/-- How many steps the root's strand takes to the launch, and the second
iteration's to its write. -/
def toLaunch : Nat := lit% ((List.range 20).find? fun n => launches (ahead n (Machine.start code))).getD 0

def atLaunch : Machine SourcePt := ahead toLaunch (Machine.start code)

def started : Machine SourcePt := (stepBy code env atLaunch []).getD atLaunch

/-- The strand of the second iteration. -/
def second : StrandId := lit% ((started.members.find? (·.2.index == 1)).map (·.1)).getD []

/-- The place the view of an iteration names. -/
def element : SitePlace :=
  { place := ⟨.binding (binderName "a" [0]), [.index arrayCell (.at 0)]⟩
    offsets := [.value (binderName "k" [1, 0, 0]) [1, 0, 1]], fn := "main", path := [.iteration [1]], here := [1, 0, 1] }

/-- A strand's run alone, with what it read last of the offset. -/
def alone : Nat → Machine SourcePt → List (Option Nat) → Machine SourcePt × List (Option Nat)
  | 0, m, seen => (m, seen)
  | n + 1, m, seen =>
    match stepBy code env.solo m second with
    | some m' => alone n m' (seenAt second element.fn element.offsets m' seen)
    | none => (m, seen)

theorem alone_seen {initial : Ledger} : ∀ (n : Nat) (m : Machine SourcePt) (seen : List (Option Nat)) (L : Ledger),
    OffsetsSeen code env second element.fn element.offsets started initial m seen L →
    ∃ L', OffsetsSeen code env second element.fn element.offsets started initial (alone n m seen).1 (alone n m seen).2 L'
  | 0, _, _, _, h => ⟨_, h⟩
  | n + 1, m, seen, _, h => by
    unfold alone
    cases step : stepBy code env.solo m second with
    | none => exact ⟨_, h⟩
    | some m' => exact alone_seen n m' _ _ (.step h step)

def firstSeen : List (Option Nat) := seenAt second element.fn element.offsets started []

def toWrite : Nat := lit%
  ((List.range 20).find? fun n => standsAt second element.fn element.here (alone n started firstSeen).1).getD 0

def writing : Machine SourcePt × List (Option Nat) := alone toWrite started firstSeen

/-- The element of the array at an index. -/
def slot (i : Nat) : Place := (Place.binding ([], 0) (binderName "a" [0])).below (Layout.slotPath i)

noncomputable def reading : LaunchReading SourcePt SitePlace String := siteReading code env

/-- The value the second iteration computes. -/
def two : Valuation := fun s => if s == .at 0 then 2 else 0

/-- The writes of the array that the second iteration's next step makes. -/
def written : List Place :=
  ((stepBy code env.solo writing.1 second).map fun m => (stepEvents writing.1 m).filterMap fun e =>
    match e.kind with
    | .access a => if a.writes && a.place.root == (slot 0).root then some a.place else none
    | _ => none).getD []

theorem any_some {A : Type} {o : Option A} {p : A → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem launching : LaunchingAt code env atLaunch (frameOf atLaunch) := by
  obtain ⟨st, members, cells, next, _, _, _, site⟩ :=
    atSite_of_launches (show launches atLaunch = true by decide +kernel)
  refine ⟨ahead_reaches _ _, fun race => ?_, st, members, cells, next, site⟩
  have clean : racesE atLaunch.trace.toList = false := by decide +kernel
  rw [racesE_of_races race] at clean
  cases clean

theorem starts : MemberStarts code env atLaunch (frameOf atLaunch) 1 second started := by
  obtain ⟨st, _, _, _, there, id, frame, _⟩ :=
    atSite_of_launches (show launches atLaunch = true by decide +kernel)
  constructor
  · refine ⟨st, by rw [id]; exact there, frame, ?_⟩
    have some_ : (stepBy code env atLaunch []).isSome = true := by decide +kernel
    rw [id]
    obtain ⟨m, step⟩ := Option.isSome_iff_exists.mp some_
    simp only [started, step, Option.getD_some]
  · have found : (started.members.any fun x =>
        x.1 == second && !atLaunch.members.contains x && x.2.taken && x.2.index == 1) = true := by decide +kernel
    obtain ⟨⟨y, key⟩, mem, ok⟩ := List.any_eq_true.mp found
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ok
    obtain ⟨⟨⟨rfl, new⟩, taken⟩, index⟩ := ok
    exact ⟨key, mem, new, taken, index⟩

example : ¬ NoneTaken started := by
  obtain ⟨_, _, _, taken⟩ := starts.entryAt launching.1
  exact taken

private theorem second_value : SiteValue code env atLaunch (frameOf atLaunch) 1 element two := by
  obtain ⟨L, trace⟩ := alone_seen (initial := (ledgerAt code env atLaunch).step code.code.base.params
    code.code.base.source atLaunch (.strand (frameOf atLaunch).act.1) started) toWrite _ _ _ .start
  refine ⟨?_, second, started, writing.1, writing.2, starts, L, trace, ?_, ?_⟩
  · intro i o at_ given
    have read : element.offsets.all element.localOffset = true := by decide +kernel
    have own := List.all_eq_true.mp read o (List.mem_of_getElem? at_)
    rw [given] at own
    cases own
  · decide +kernel
  · intro i o at_ _
    have within : i < element.offsets.length := (List.getElem?_eq_some_iff.mp at_).1
    have only : i = 0 := Nat.lt_one_iff.mp within
    subst only
    have read : element.offsets.all SiteOffset.isRead = true := by decide +kernel
    rw [memberOffset, ite_eq_left (List.all_eq_true.mp read o (List.mem_of_getElem? at_))]
    decide +kernel

example : ∃ y u, offsetAt y element.fn u (.value (binderName "k" [1, 0, 0]) [1, 0, 1]) = some 2 := by
  obtain ⟨a, values⟩ := SoloOffset.actual second_value
  have hit : element.offsets[0]? = some (.value (binderName "k" [1, 0, 0]) [1, 0, 1]) := rfl
  obtain ⟨u, _, _, _, read, _⟩ := a.origin hit rfl (values 0 _ hit)
  exact ⟨a.strand, u, read⟩

/-- The view's `a[k]` stands, for the second iteration, for the element that
iteration writes when it reaches the statement: the array's last. -/
theorem second_element : launchDenotes reading atLaunch (frameOf atLaunch) 1 element (slot 2) ∧
    written = [slot 2] := by
  refine ⟨⟨?_, element.loc, two, rfl, second_value,
    ⟨by decide +kernel, by decide +kernel⟩, ?_⟩, by decide +kernel⟩
  · have listed : (((reading.views (frameOf atLaunch).point).member 1).accesses.any (·.place == some element)) = true := by
      decide +kernel
    obtain ⟨u, mem, same⟩ := List.any_eq_true.mp listed
    exact ⟨u, mem, beq_iff_eq.mp same⟩
  · have selected : ((element.loc.duringCall.select (reading.cells (frameOf atLaunch).point) two
        (reading.store atLaunch (frameOf atLaunch)) (frameOf atLaunch).act
        (reading.targets atLaunch (frameOf atLaunch))).any fun sel =>
          sel.reach.any fun x => reading.place (frameOf atLaunch).point (frameOf atLaunch).act x == slot 2) = true := by
      decide +kernel
    obtain ⟨sel, here, inside⟩ := any_some selected
    obtain ⟨x, mem, same⟩ := List.any_eq_true.mp inside
    exact ⟨sel, here, x, mem, (beq_iff_eq.mp same).symm⟩

/-- The value 2 comes from a read along the second member's own trace.
No launch input or sibling can supply it. -/
example : ∃ u, offsetAt second element.fn u (.value (binderName "k" [1, 0, 0]) [1, 0, 1]) = some 2 := by
  obtain ⟨L, trace⟩ := alone_seen (initial := (ledgerAt code env atLaunch).step code.code.base.params
    code.code.base.source atLaunch (.strand (frameOf atLaunch).act.1) started) toWrite _ _ _ .start
  obtain ⟨u, _, _, _, read, _⟩ := trace.lastRead
    (i := 0) (o := .value (binderName "k" [1, 0, 0]) [1, 0, 1]) (v := 2) rfl (by decide +kernel)
  exact ⟨u, read⟩

end SiteLaunches
