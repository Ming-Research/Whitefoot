import Whitefoot.SafetyProof.SourceBirth
import Whitefoot.SafetyProof.MemberOccurrence

namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- A binding read uses the value at this cut, whether installed by
the launch or replaced by an earlier instruction. -/
theorem bindingRead {s : Store} {place : Place} {next : Held → Row SourcePt}
    (x : String) (whereAt : child.reached place = Place.binding (y, 0) x)
    (active : (y, 0) ∈ s.acts) {v : Held}
    (got : s.get? (Place.binding (y, 0) x) = some v) :
    ReadyAt child.reach s (.read place next) ∧ s.get? (child.reached place) = some v := by
  have live := FirstAccess.binding_there active x
  have read : s.get? (child.reached place) = some v := by
    rw [whereAt]
    exact got
  have full : s.holds (child.reached place) = true := by rw [Store.holds, read]; rfl
  have there : s.placeExists (child.reached place) = true := whereAt.symm ▸ live
  refine ⟨⟨there, fun _ => full, ?_, fun no => (no rfl).elim, fun _ eq => (nomatch eq), trivial⟩, read⟩
  intro _
  change ({ kind := .read, place := child.reached place } : Access).admitted _ = true
  rw [whereAt]
  rfl

/-- This is the last installed value, even if two arguments share a name. -/
theorem installedRead (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    {place : Place} {s : Store} {events : List RowEvent} {next : Held → Row SourcePt}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read place next) s events)
    (x : String) (whereAt : child.reached place = Place.binding (y, 0) x)
    (same : s.root? (.binding (y, 0) x) =
      (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root? (.binding (y, 0) x))
    {v : Held} (got : (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root?
      (.binding (y, 0) x) = some v) :
    ReadyAt child.reach s (.read place next) ∧ s.get? (child.reached place) = some v := by
  have active : (y, 0) ∈ (ms (j+1)).store.acts := by
    rw [L.id]
    exact (batch.batch.installed.entry k.index _ (List.getElem?_eq_getElem L.index)).2.2.1
  have now := path.keeps (Q := fun u => (y, 0) ∈ u.acts) active fun move h => by
    rw [RowFormedStep.advance_acts move]
    exact h
  exact bindingRead x whereAt now (same.trans got)

/-- The local judgments still needed at the indexed frame. The control
condition is asked only at the actual finish cut. -/
def FrameInputs (code : Started SiteCode) (env : Env) (b : Machine SourcePt)
    (child : Strand SourcePt) (f : Frame SourcePt) : Prop :=
  RowReady child.reach (Code.rowAt code f.point f.act) b.store ∧
    ∀ t evs ctl, RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.finish ctl) t evs →
      ControlReady env (b.afterRow child.id t evs) (tick child) f ctl

variable {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
  {m u b : Machine SourcePt} {s : StrandId}

/-- Keep the specified cut even for a launch at the endpoint. The
accesses of the committed step use exactly the child selected here. -/
theorem Edge.firstAt (edge : Edge code env J views m u b s y k)
    (run : RunTo code env ms p) (last : ms p = m) (lt : j < p)
    (cut : ms j = u) (post : ms (j+1) = b)
    (proved : J.obligations (((viewsAt code views m) k.origin k.site).member k.index) = .proved)
    (inputs : ∀ (t : Strand SourcePt) g es cs q, t.id = s →
      MemberLaunch code env ms p j t g es cs q y k → SourceBatch code u b t g es cs q →
      Layers code env J views ms p j y →
      J.obligations (((viewsAt code views m) k.origin k.site).member k.index) = .proved →
      ∀ child f, b.strand? y = some child → child.frames = [f] →
        FrameInputs code env b child f) :
    Layers code env J views ms p j y ∧
    ∃ t : Strand SourcePt, ∃ g es cs q child f n, t.id = s ∧
      MemberLaunch code env ms p j t g es cs q y k ∧ SourceBatch code u b t g es cs q ∧
      b.strand? y = some child ∧ child.frames = [f] ∧ f.act = (y, 0) ∧
      es[k.index]?.map Prod.fst = some f.point ∧ FirstRun code env b n y child f := by
  obtain ⟨layers, t, g, entries, cells, next, id, L, batch⟩ := edge.indexed ms p j run last lt cut post
  have chosen := List.getElem?_eq_getElem L.index
  have lookup := (batch.batch.children k.index _ chosen).2
  have key := L.id
  rw [cut] at key
  let d := (u.counts g.origin).started + k.index
  let a := entries[k.index]'L.index
  let z := Launch.childStrand t.id g.origin cells t.reach d a
  let frame := Launch.childFrame g.origin d a
  have here : b.strand? y = some z := by rw [key]; exact lookup
  have facts := inputs t g entries cells next id L batch layers proved z frame here rfl
  have ready : Prepared code env b y z frame :=
    ⟨HolderOrder.recording (edge.reached.tail (s := .strand s) edge.step), batch.batch.running,
      here, key.symm, key.symm, rfl, rfl, rfl, rfl, rfl, facts.1, facts.2⟩
  obtain ⟨n, done⟩ := firstRun ready
  exact ⟨layers, t, g, entries, cells, next, z, frame, n, id, L, batch, here, rfl,
    congrArg (fun o => (o, 0)) key.symm, by rw [chosen]; rfl, done⟩

end Kernel.MemberEntry
