import Whitefoot.SafetyProof.MemberTransitions
import Fixtures.SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites MemberProbe
open SiteCertificates (fill guarded)

#eval show IO Unit from do
  for (what, steps, body, first) in allowed ++ byResults.map (fun (what, body) => (what, [], body, [])) do
    let v := verdictOf (fill steps body helpers (first := first))
    unless v == some .holds do throw <| IO.userError s!"{what} gave {reprStr v}"
  for (what, body, first) in single do
    let v := verdictOf (fill [] body helpers (first := first) (clause := ["  requires count <= 1_u64;"]))
    unless v == some .holds do throw <| IO.userError s!"{what} gave {reprStr v}"

end SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites

open SiteSteps SiteEdges

structure QuotientRead where
  src : Source
  pair : SitePair
  place : SitePlace
  view : SiteState src
  goal : Obligation
  label : String
  dividend : String
  result : String

/-- Locate the real subscript of the pre-loop quotient. The same
comparison can follow from other bounds, so inspect the selected
facts of the subscript question itself. -/
def quotientRead : Option QuotientRead := do
  let (_, steps, body, first) ← allowed.find? fun x =>
    x.2.2.2 == ["  let h = words / 2_u64;"]
  let src := SiteCertificates.fill steps body helpers (first := first)
  let [cert] := certifiedOf src | none
  let view ← cert.view params src
  let read ← view.iteration.accesses.find? fun a =>
    !a.own && !a.use.writes && a.place.any fun p => p.offsets.any fun o =>
      match o with
      | .value r _ => r == binderName "h" [0]
      | _ => false
  let p ← read.place
  let pair ← sitePairOf src p p
  let (entry, _) ← pair.launch params src
  let states := pair.states params src false
  let here ← states.lookup p.point
  let family ← entry.facts.find? fun f => (rowFamily f).isSome
  let (clause, x, q) ← rowFamily family
  let name ← (here.rootVer (binderName "h" [0])).bind here.valueOf
  guard (q == .name name && family.plain && here.facts.any (Fact.same family))
  let code := withheldCode params src pair.f p.path p.withheld
  let (_, _, acts) ← (siteEdges code states).find? fun (pt, _, acts) =>
    pt == p.point && acts.any fun a => a.place?.any fun path => !path.path.subscripts.isEmpty
  let wanted := quotientInstance family clause x 63
  let root ← here.names.lookup "words"
  let dividend ← (here.rootVer root).bind here.valueOf
  let unrelated := { family with id := family.id ++ " unrelated" }
  let ask := fun (old : Fact) (s : SiteState src) (o : Obligation) =>
    SiteSteps.inheritedDivision entry here s o old.id dividend name 2 63
  let check := fun old => acts.zipIdx.flatMap fun (act, i) =>
    act.place?.toList.flatMap (judgeSubscriptsWith (ask old) siteActs here (acts.take i))
  guard (check family).isEmpty
  guard (!(check unrelated).isEmpty)
  guard (!here.facts.any (Fact.same wanted))
  -- Retain the actual OP-4 view and question for the proof below.
  let (act, i) ← acts.zipIdx.find? fun (act, _) =>
    act.place?.any fun path => !path.path.subscripts.isEmpty
  let path ← act.place?
  let [.index offset] := path.path | none
  let atOffset := siteActs here (evaluating (path.namesTo 1) (acts.take i))
  let (atLength, len) ← atOffset.lengthAt { path with path := [] }
  let (question, term) := atLength.bindOperand "the offset" "the offset's version" offset
  return ⟨src, pair, p, question, .entails [] (.rel (rLt term len)), family.id, dividend, name⟩

def QuotientRead.test (r : QuotientRead) : Bool :=
  decide (r.place.withheld = {}) &&
    (r.pair.launch params r.src).any fun entry =>
      ((SoloKey.of params r.src r.place.key r.pair.f).states.get.lookup r.place.point).any fun here =>
        inheritedDivision entry.1 here r.view r.goal r.label r.dividend r.result 2 63

def inheritedQuotient := quotientRead.filter QuotientRead.test

/-- Use the same visit and interpretation as the other direct reads.
No assumption about publication, selection, or the truth of the family
is needed from the client. -/
theorem inherited_at_visit {r : QuotientRead} (checked : inheritedQuotient = some r)
    {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {g : Frame SourcePt}
    {k : Nat} {history : Ledger} (a : SoloOffset.Visit c env m g k r.place history)
    {root : Entered r.src} {B : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
    {bound : List (String × Owned)}
    (steps : Transitions c env a.strand r.place params r.pair.f
      (fun pt => B pt ∨ root.region pt) row alive a.first ⟨(a.strand,0), root.region, EnteredCut root⟩)
    (G : RunGround params r.src r.pair.f r.place.path (siteJudge params r.src r.pair.f r.place.path)
      (fun pt => B pt ∨ root.region pt) row alive (some root) bound) :
    ∃ entry here picked v, ∃ x : ActiveCut r.src,
      r.pair.launch params r.src = some entry ∧
      literalDivision r.label r.dividend r.result 2 ∈ entry.1.facts ∧
      rowProblem r.view r.goal = some picked ∧ literalInstance r.label r.dividend r.result 2 63 ∈ picked.facts ∧
      ActiveAccess params r.pair.f a root B row alive bound here v ∧
      x.cut.point = r.place.point ∧ CurrentFrame a.strand r.place.fn a.last x ∧
      SitePoint row alive here x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some root) here v ∧
      Holds (siteStateSetting r.src).toRelSetting (valueFrame here x.cut.arrival v)
        (literalInstance r.label r.dividend r.result 2 63).stated := by
  have test := (Option.filter_eq_some_iff.mp checked).2
  unfold QuotientRead.test at test
  obtain ⟨full, test⟩ := Bool.and_eq_true_iff.mp test
  cases launch : r.pair.launch params r.src with
  | none => rw [launch] at test; cases test
  | some entry =>
    rw [launch] at test
    simp only [Option.any_some] at test
    cases look : (SoloKey.of params r.src r.place.key r.pair.f).states.get.lookup r.place.point with
    | none => rw [look] at test; cases test
    | some here =>
      rw [look] at test
      obtain ⟨v, access⟩ := Transitions.access (a := a) (B := B) steps G (of_decide_eq_true full) look
      obtain ⟨old, ⟨picked, selected, mem⟩, x, pos, current, _, point, kept, truth⟩ :=
        access.inherited (entry := entry.1) (view := r.view) (o := r.goal)
          (label := r.label) (dividend := r.dividend) (result := r.result) (d := 2) (j := 63) test
      exact ⟨entry, here, picked, v, x, rfl, old, selected, mem, access, pos, current, point, kept, truth⟩

#print axioms inherited_at_visit

#eval show IO Unit from do
  let some r := inheritedQuotient | throw <| IO.userError "missing pre-loop quotient at the guarded read"
  IO.println s!"inherited quotient at a^[h]: {r.label} at 63"

end SiteCornersTesting
