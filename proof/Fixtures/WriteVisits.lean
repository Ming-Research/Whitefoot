import Fixtures.MemberProbe.Programs
import Whitefoot.CallProof.WriteApplication
import Whitefoot.CallProof.WriteVisits

/-! # A child write and the enclosing iteration's own visit [PAR-1] -/

namespace WriteVisits
open Kernel Kernel.CallProof DerivedSites MemberProbe

private def code : Started SiteCode :=
  let lines := ["fn spin() -> result: unit pure {", "  return unit;", "}", ""] ++ putFn ++
    ["", "fn main() -> status: std::process::ExitStatus pure {", array "a" 2] ++
    times 2 ["    spin();", "    put(s: &a[i], v: i);"] ++ ["  return std::process::exit_status(code: 0_u8);", "}"]
  ⟨siteCodeOf (codeOf (programOf lines)), {}, EntryStart.formed_empty⟩

private def launch (s : StrandId) (pos : SPos) :
    Nat → Machine SourcePt → Option (Machine SourcePt × Frame SourcePt × Machine SourcePt × StrandId × MemberKey)
  | 0, _ => none
  | n + 1, m => do
    let u ← stepBy code taking.unordered m s
    let some (y, k) := u.members.find? (fun e => !m.members.contains e && e.2.index == 1)
      | return ← launch s pos n u
    let f ← rowFrame? m (.strand s)
    guard (k.taken && k.origin == s && f.point.pos == pos && (code.code.launchView f.point).permits code.code.judges)
    let (frame, birth) ← checkedBirth code taking.unordered m s y k
    return (m, frame, birth, y, k)

private def childWrites (y z : StrandId) : Nat → Machine SourcePt → Bool
  | 0, _ => false
  | n + 1, m => Id.run do
    let some post := stepBy code taking.unordered m z | return false
    let arr := Place.binding ([], 0) (binderName "a" [0])
    if (stepAccesses m post).any (fun (s, a) =>
        s == z && a.kind == .write && a.place == arr.below (Layout.slotPath 1)) then
      let some st := m.strand? y | return false
      let .joining ids _ _ := st.mode | return false
      return ids.contains z && !standsAt y "main" [1, 0, 1] m
    return childWrites y z n post

private def returning : Option Bool := do
  let (parent, f, birth, y, key) ← launch [] [1] 32 (Machine.start code)
  let (_, _, children, z, _) ← launch y [1, 0, 0] 1 birth
  guard (y != z && childWrites y z 16 children)
  let entries := ((code.code.launchView f.point).member key.index).accesses
  let u ← entries.find? fun a => !a.own && a.use.writes
  let q ← u.place
  guard (q.fn == "main" && q.here == [1, 0, 1] && !q.offsets.isEmpty)
  let first := seenAt y q.fn q.offsets birth []
  let (last, values) ← visitUntil code taking.unordered y q 32 birth first
  guard (standsAt y q.fn q.here last && values == [some 1] && values != [some 0])
  guard (readVisit code taking.unordered y q 32 birth 1)
  guard (!readVisit code taking.unordered y q 32 birth 0)
  let arr := Place.binding ([], 0) (binderName "a" [0])
  guard (readPath code parent f q 1 (arr.below (Layout.slotPath 1)))
  guard (!readPath code parent f q 1 (arr.below (Layout.slotPath 0)))
  return (visitUntil code taking.unordered y { q with offsets := [] } 0 birth []).isNone &&
    (visitUntil code taking.unordered y q 0 children first).isNone

example {m birth : Machine SourcePt} {s y : StrandId} {k : MemberKey}
    {f : Frame SourcePt} {q : SitePlace}
    (start : checkedBirth code taking.unordered m s y k = some (f, birth))
    (replay : readVisit code taking.unordered y q 32 birth 1 = true) :
    SiteValue code taking.unordered m f k.index q (fun _ => 1) :=
  readVisit_value (checkedBirth_sound start) replay

example {m birth : Machine SourcePt} {s y : StrandId} {k : MemberKey}
    {f : Frame SourcePt} {q : SitePlace} {u : FootAccess SitePlace} {h : Nat} {dest : Place}
    (start : checkedBirth code taking.unordered m s y k = some (f, birth))
    (replay : readVisit code taking.unordered y q 32 birth 1 = true)
    (atIndex : ((code.code.launchView f.point).member k.index).accesses[h]? = some u)
    (key : u.place = some q) (selected : readPath code m f q 1 dest = true) :
    launchDenotes (siteReading code taking.unordered) m f k.index q dest :=
  readPath_selection atIndex key (readVisit_value (checkedBirth_sound start) replay) selected

#guard returning == some true

-- The whole member must be checked. Missing one statement alone
-- leaves other candidates, and an unresolved entry needs no valuation.
example
    {c : Started SiteCode} {env : Env} {start now : Machine SourcePt}
    {g : Frame SourcePt} {k : MemberKey} {a : Access} {typeOf : SitePlace → Option String}
    {ty : String}
    (skip : ∀ u ∈ ((c.code.launchView g.point).member k.index).accesses,
      u.own = false → u.use.writes = true →
      ∃ q, u.place = some q ∧ ∀ v, ¬ SiteValue c env start g k.index q v) :
    ¬ WriteAtLaunch c.code.launchView
      (physical c c.code.launchView (launchDenotes (siteReading c env))) siteCells typeOf
      start now g k a ty :=
  skipped_member_excludes_write skip

end WriteVisits
