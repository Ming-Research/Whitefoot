module

public import Whitefoot.ContextParts
public import Whitefoot.SourceRowsProof
public import Whitefoot.ConcurrencyProof.GuardPoints
public import Whitefoot.ConcurrencyProof.OwnStep

/-! # What supplies the places of a row (#1921)

What reaches a frozen value is separate, because a caller can retain the handle
and lend the value: there a route of live handles takes the place of a read.
Object lifetime still has to be established at the read. The equivalences here
keep the chapter 12 premise in both directions.
-/

@[expose] public section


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
  ∀ o, p.root = .word o → SelectsHandle (FrozenBorrow.Order.Keeps m st.id) m.store st f (ReadIn prior) o

/-- The frozen value is reached by reads of its handle, or the strand uses it
by a borrow and a route of live handles keeps it. -/
def FrozenRead (prior : List Access) (p : Place) : Prop :=
  ∀ o, p.root = .frozen o →
    SelectsHandle (FrozenBorrow.Order.Keeps m st.id) m.store st f (ReadIn prior) o ∨
      FrozenBorrow.Order.Keeps m st.id o

theorem source_iff (prior : List Access) (p : Place) :
    HandleSource (FrozenBorrow.Order.Keeps m st.id) m st f prior p ↔ Live m prior p ∧ WordRead m st f prior p ∧ FrozenRead m st f prior p := by
  cases h : p.root <;> simp [HandleSource, Live, WordRead, FrozenRead, h, and_comm]

theorem uses_iff (as : List Access) (ws : List Place) :
    HandleSources (FrozenBorrow.Order.Keeps m st.id) m st f as ws ↔ Uses as ws (Live m) ∧ Uses as ws (WordRead m st f) ∧
      Uses as ws (FrozenRead m st f) := by
  simp only [HandleSources, Uses, source_iff, forall_and]
  exact ⟨fun ⟨⟨a, b, c⟩, d, e, g⟩ => ⟨⟨a, d⟩, ⟨b, e⟩, c, g⟩,
    fun ⟨⟨a, d⟩, ⟨b, e⟩, c, g⟩ => ⟨⟨a, b, c⟩, d, e, g⟩⟩

/-- All row obligations apart from what reaches the frozen values of its
accesses. The control itself still has to select any object it shares or opens. -/
structure RowFacts (env : Env) (es : List RowEvent) (ctl : Control P) : Prop where
  supplied : ctl.receivesValue env m f.origin = true
  origins : ∀ e ∈ es, e.validOrigin m.store f.act = true
  live : Uses (RowEvent.accesses es) ctl.guardWords (Live m)
  words : Uses (RowEvent.accesses es) ctl.guardWords (WordRead m st f)
  selected : ctl.handleSelected m
    (SelectsHandle (FrozenBorrow.Order.Keeps m st.id) m.store st f (ReadIn (RowEvent.accesses es)))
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

/-- Each successful row on any execution to the endpoint. -/
def OnRows (endpt : Machine SourcePt)
    (check : Machine SourcePt → Strand SourcePt → Frame SourcePt → List RowEvent → Control SourcePt → Prop) : Prop :=
  ∀ (u : Machine SourcePt) (s : Strand SourcePt) (g : Frame SourcePt) callers store es ctl,
    StepTaken c env endpt u s.id → s ∈ u.strands → s.mode = .run → s.pending = [] →
    s.frames = g :: callers →
    execRow s.reach (Code.rowAt c g.point g.act) u.store [] = .ok store es ctl →
    check u s g es ctl

/-- The test sees the objects the statement would hold. The test may
evaluate even if the strand takes no step from this machine. -/
def OnTests (endpt : Machine SourcePt)
    (check : Machine SourcePt → Strand SourcePt → Frame SourcePt → List ObjId → List Access → Prop → Prop) : Prop :=
  ∀ (u : Machine SourcePt) (s : Strand SourcePt) (g : Frame SourcePt) callers o
      (h : Atomic) (seen : List (Held × Nat)) next b reads,
    PassesThrough c env endpt u → s ∈ u.strands → s.mode = .atomic o h seen next →
    s.frames = g :: callers → seen.length = h.words.length →
    evalTest (h.held o) (h.test (seen.map (·.1))) u.store [] = .ok (b, reads) →
    check u s g (h.held o) reads (StepTaken c env endpt u s.id)

/-- Independent facts, apart from what reaches the frozen values read. -/
structure AtEndpoint (endpt : Machine SourcePt) : Prop where
  rows : OnRows c env endpt fun u s g es ctl => RowFacts u s g env es ctl
  production : ∀ (u v : Machine SourcePt) (s : Strand SourcePt) k dest writes next,
    Reaches c env (Machine.start c) u → stepAt c env u (.host s.id) = some v →
    Reaches c env v endpt → u.strand? s.id = some s → s.mode = .host k dest writes next none →
    env.inputs.hostValues s.origin k writes = true
  tests : OnTests c env endpt fun u s g held reads taken =>
    (taken → Uses reads [] (Live u) ∧ Uses reads [] (WordRead u { s with holding := held } g)) ∧
    ∀ r ∈ reads, LocalTo [u.store] g.act s.reach.redirect r.place

/-- What reaches each frozen value read: reads of its handle, or a route. -/
structure Remaining (endpt : Machine SourcePt) : Prop where
  rows : OnRows c env endpt fun u s g es ctl =>
    Uses (RowEvent.accesses es) ctl.guardWords (FrozenRead u s g)
  tests : OnTests c env endpt fun u s g held reads taken => taken → Uses reads [] (FrozenRead u { s with holding := held } g)

theorem endpoint_facts (endpt : Machine SourcePt) (h : RowsStayLocalIn c env endpt) :
    AtEndpoint c env endpt := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro u s g callers store es ctl t mem run pending frames eq
    exact ((row_iff ..).mp (h.1 u s g callers store es ctl t mem run pending frames eq)).1
  · intro u s g callers o hd seen next b reads path mem mode frames len eq
    have test := h.2.2.2 u s g callers o hd seen next b reads path mem mode frames len eq
    refine ⟨fun t => ?_, test.2⟩
    have parts := (uses_iff u { s with holding := hd.held o } g reads []).mp (test.1 t)
    exact ⟨parts.1, parts.2.1⟩

theorem endpoint_iff (endpt : Machine SourcePt) (parts : AtEndpoint c env endpt) :
    RowsStayLocalIn c env endpt ↔ Remaining c env endpt := by
  constructor
  · intro h
    constructor
    · intro u s g callers store es ctl t mem run pending frames eq
      exact ((row_iff ..).mp (h.1 u s g callers store es ctl t mem run pending frames eq)).2
    · intro u s g callers o hd seen next b reads path mem mode frames len eq t
      have test := h.2.2.2 u s g callers o hd seen next b reads path mem mode frames len eq
      exact ((uses_iff u { s with holding := hd.held o } g reads []).mp (test.1 t)).2.2
  · intro rest
    refine ⟨?_, parts.production, ?_, ?_⟩
    · intro u s g callers store es ctl t mem run pending frames eq
      exact (row_iff ..).mpr ⟨parts.rows u s g callers store es ctl t mem run pending frames eq,
        rest.rows u s g callers store es ctl t mem run pending frames eq⟩
    · intro u s g callers o h seen next p taken mem mode _ _ word
      have look := strand?_of_nodup (strandIds_nodup taken.1) mem
      have empty := (GuardPoints.noWords (c := c) (siteCode_guardsNameNoWord c.code) taken.1 look mode).1
      simp [empty] at word
    · intro u s g callers o hd seen next b reads path mem mode frames len eq
      have test := parts.tests u s g callers o hd seen next b reads path mem mode frames len eq
      exact ⟨fun t => (uses_iff u { s with holding := hd.held o } g reads []).mpr ⟨(test.1 t).1, (test.1 t).2,
        rest.tests u s g callers o hd seen next b reads path mem mode frames len eq t⟩, test.2⟩

theorem places_facts (h : RowsNameTheirPlaces (P := SourcePt) c env) :
    AfterRaceFree c env (AtEndpoint c env) :=
  fun u v src reach free step => endpoint_facts c env v (h u v src reach free step)

theorem places_iff (facts : AfterRaceFree c env (AtEndpoint c env)) :
    RowsNameTheirPlaces (P := SourcePt) c env ↔ AfterRaceFree c env (Remaining c env) := by
  constructor
  · exact fun h u v src r f e => (endpoint_iff c env v (facts u v src r f e)).mp (h u v src r f e)
  · exact fun h u v src r f e => (endpoint_iff c env v (facts u v src r f e)).mpr (h u v src r f e)

end Kernel.RowPlaces
