import Whitefoot.ContextParts
import Whitefoot.SourceRowsProof
import Whitefoot.ConcurrencyProof.GuardPoints
import Whitefoot.ConcurrencyProof.OwnStep

/-! # What supplies the places of a row (#1921)

The frozen read witness is separate because a caller can retain the handle
and lend the value. Object lifetime still has to be established at the read.
The equivalences here keep the original chapter 12 premise in both directions.
-/

namespace Kernel.RowPlaces

variable {P : Type} (m : Machine P) (st : Strand P) (f : Frame P)

/-- Check each access against just its predecessors, then the header words
against all the accesses that selected them. -/
def Uses (accesses : List Access) (words : List Place) (check : List Access → Place → Prop) : Prop :=
  (∀ prior a rest, accesses = prior ++ a :: rest → check prior a.place) ∧
  ∀ p ∈ words, check accesses p

def Live (_ : List Access) (p : Place) : Prop :=
  match p.root with
  | .frozen o | .word o => m.liveRoot o p.root = true
  | _ => True

def WordRead (prior : List Access) (p : Place) : Prop :=
  ∀ o, p.root = .word o → SelectsHandle m.store st f (ReadIn prior) o

def FrozenRead (prior : List Access) (p : Place) : Prop :=
  ∀ o, p.root = .frozen o → SelectsHandle m.store st f (ReadIn prior) o

theorem source_iff (prior : List Access) (p : Place) :
    HandleSource m st f prior p ↔ Live m prior p ∧ WordRead m st f prior p ∧ FrozenRead m st f prior p := by
  cases h : p.root <;> simp [HandleSource, Live, WordRead, FrozenRead, h, and_comm]

theorem uses_iff (as : List Access) (ws : List Place) :
    HandleSources m st f as ws ↔ Uses as ws (Live m) ∧ Uses as ws (WordRead m st f) ∧
      Uses as ws (FrozenRead m st f) := by
  simp only [HandleSources, Uses, source_iff, forall_and]
  exact ⟨fun ⟨⟨a, b, c⟩, d, e, g⟩ => ⟨⟨a, d⟩, ⟨b, e⟩, c, g⟩,
    fun ⟨⟨a, d⟩, ⟨b, e⟩, c, g⟩ => ⟨⟨a, b, c⟩, d, e, g⟩⟩

/-- All row obligations apart from selection by earlier reads for frozen
accesses. The control itself still has to select any object it shares or opens. -/
structure RowFacts (env : Env) (es : List RowEvent) (ctl : Control P) : Prop where
  supplied : ctl.receivesValue env m f.origin = true
  origins : ∀ e ∈ es, e.validOrigin m.store f.act = true
  live : Uses (RowEvent.accesses es) ctl.guardWords (Live m)
  words : Uses (RowEvent.accesses es) ctl.guardWords (WordRead m st f)
  selected : ctl.handleSelected m (SelectsHandle m.store st f (ReadIn (RowEvent.accesses es)))
  events : ∀ p ∈ RowEvent.places es, LocalTo [m.store] f.act st.reach.redirect p
  control : ∀ p ∈ ctl.places, LocalTo [m.store] f.act st.reach.redirect p
  arguments : ∀ v ∈ ctl.passes, ∀ p ∈ v.sources m.store (ctl.argumentReads m f es),
    LocalTo [m.store] f.act st.reach.redirect p

theorem row_iff (env : Env) (es : List RowEvent) (ctl : Control P) :
    RowSources env m st f es ctl ↔ RowFacts m st f env es ctl ∧
      Uses (RowEvent.accesses es) ctl.guardWords (FrozenRead m st f) := by
  rw [RowSources, uses_iff, List.all_eq_true]
  constructor
  · rintro ⟨sup, orig, ⟨live, words, frozen⟩, sel, loc⟩
    refine ⟨⟨sup, orig, live, words, sel, ?_, ?_, ?_⟩, frozen⟩
    · exact fun p hp => loc p (List.mem_append_left _ (List.mem_append_left _ hp))
    · exact fun p hp => loc p (List.mem_append_left _ (List.mem_append_right _ hp))
    · exact fun v hv p hp => loc p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, hp⟩))
  · rintro ⟨r, frozen⟩
    refine ⟨r.supplied, r.origins, ⟨r.live, r.words, frozen⟩, r.selected, ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact (List.mem_append.mp h).elim (r.events p) (r.control p)
    · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
      exact r.arguments v hv p h

variable (c : Started SiteCode) (env : Env)

/-- Facts about all paths to the endpoint, including a final guard
evaluation whether or not the strand takes another step. -/
structure AtEndpoint (endpt : Machine SourcePt) : Prop where
  rows : ∀ (u : Machine SourcePt) (s : Strand SourcePt) (g : Frame SourcePt) callers store es ctl,
    StepTaken c env endpt u s.id → s ∈ u.strands → s.mode = .run → s.pending = [] →
    s.frames = g :: callers →
    execRow s.reach (Code.rowAt c g.point g.act) u.store [] = .ok store es ctl →
    RowFacts u s g env es ctl ∧ Uses (RowEvent.accesses es) ctl.guardWords (FrozenRead u s g)
  production : ∀ (u v : Machine SourcePt) (s : Strand SourcePt) k dest writes next,
    Reaches c env (Machine.start c) u → stepAt c env u (.host s.id) = some v →
    Reaches c env v endpt → u.strand? s.id = some s → s.mode = .host k dest writes next none →
    env.inputs.hostValues s.origin k writes = true
  tests : ∀ (u : Machine SourcePt) (s : Strand SourcePt) (g : Frame SourcePt) callers o
      (h : Atomic) (seen : List (Held × Nat)) next b reads,
    PassesThrough c env endpt u → s ∈ u.strands → s.mode = .atomic o h seen next →
    s.frames = g :: callers → seen.length = h.words.length →
    evalTest (h.held o) (h.test (seen.map (·.1))) u.store [] = .ok (b, reads) →
    (StepTaken c env endpt u s.id →
      Uses reads [] (Live u) ∧ Uses reads [] (WordRead u { s with holding := h.held o } g) ∧
        Uses reads [] (FrozenRead u { s with holding := h.held o } g)) ∧
    ∀ r ∈ reads, LocalTo [u.store] g.act s.reach.redirect r.place

theorem endpoint_iff (endpt : Machine SourcePt) :
    RowsStayLocalIn c env endpt ↔ AtEndpoint c env endpt := by
  constructor
  · rintro ⟨rows, host, _, tests⟩
    refine ⟨?_, host, ?_⟩
    · simpa only [row_iff] using rows
    · simpa only [uses_iff] using tests
  · intro parts
    refine ⟨?_, parts.production, ?_, ?_⟩
    · simpa only [row_iff] using parts.rows
    · intro u s g callers o h seen next p taken mem mode _ _ word
      have look := strand?_of_nodup (strandIds_nodup taken.1) mem
      have empty := (GuardPoints.noWords (c := c) (siteCode_guardsNameNoWord c.code) taken.1 look mode).1
      simp [empty] at word
    · simpa only [uses_iff] using parts.tests

theorem places_iff :
    RowsNameTheirPlaces (P := SourcePt) c env ↔ AfterRaceFree c env (AtEndpoint c env) := by
  simp only [RowsNameTheirPlaces, AfterRaceFree, endpoint_iff]

end Kernel.RowPlaces
