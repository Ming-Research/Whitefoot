import Fixtures.EntryReturnInstances
import Fixtures.SharedOffsets
import Whitefoot.SiteLaunch

/-! # A run up to a launch, of a real program

`SiteSteps.run_covered`, `statement_entries` and `iteration_entries` take a
`SiteRun`, whose premises speak of every valuation that reaches a step. Here
the machine runs a program from its start to the launch of a counted loop, and
`run_sound` makes the `SiteRun` of that execution: the entry of `main`, the
binding of `a`, and the header of the `loop` around the launch.

The values of such a state are literals and versions of them, whose contents
no valuation chooses (`closed_eval`). So an act taken under one valuation is
taken under each. The checks decline any other act or header.

The control runs the same program with another literal: its store at the launch
is not the one the first program's run leaves. -/

namespace LaunchRun

open Kernel Kernel.SiteSteps Kernel.StateProof DescribeProof

/-! ## States whose contents no valuation chooses -/

section Closed

variable {σ : StateSetting}

def closedNode (n : SNode σ) : Bool :=
  match n.kind with
  | .val (.lit _) => true
  | .ver (.value _) => true
  | _ => false

def closed (st : State σ) : Bool := st.nodes.all closedNode

theorem closedNode_eval {n : SNode σ} (h : closedNode n = true) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (v w : SValuation) : evalNode σ v memo tyOf n = evalNode σ w memo tyOf n := by
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | val x => cases x <;> first | (cases h; done) | rfl
  | ver x => cases x <;> first | (cases h; done) | rfl

theorem closed_eval {st : State σ} (h : closed st = true) (v w : SValuation) :
    evalAll σ v st = evalAll σ w st := by
  have each : ∀ n ∈ st.nodes, closedNode n = true := List.all_eq_true.1 h
  unfold evalAll
  generalize st.tyOf = tyOf
  generalize st.nodes = ns at each ⊢
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx => each x (List.mem_cons_of_mem _ hx), closedNode_eval (each n List.mem_cons_self) _ _ v w]

def plainAct : Act σ → Bool
  | .lit .. => true
  | .declare .. => true
  | _ => false

theorem taken_any {st : State σ} {act : Act σ} (plain : plainAct act = true) (here : closed st = true)
    (after : closed (st.perform act) = true) {a b : ArrivalAt σ} {v w : SValuation} (h : ActTaken σ st w a b act) :
    ActTaken σ st v a b act := by
  cases act with
  | lit name x ty =>
    have h : b = a ∧ NewNodesTaken σ st w (.lit name x ty) := h
    have moved : NewNodesTaken σ st v (.lit name x ty) := by
      intro n hn new
      rw [closed_eval after v w]
      exact h.2 n hn new
    exact ⟨h.1, moved⟩
  | declare y root x ver =>
    simp only [ActTaken, closed_eval here v w] at h ⊢
    exact h
  | _ => cases plain

end Closed

variable {src : Source}

instance : DecidableEq (siteStateSetting src).Ty := inferInstanceAs (DecidableEq MT)

theorem noConstants (x : String) : (siteStateSetting src).constant x = none := rfl

/-! ## An edge -/

theorem taken_plain {st : SiteState src} {act : Act (siteStateSetting src)} (plain : plainAct act = true) :
    taken st act = act := by
  cases act with
  | lit => rfl
  | declare => rfl
  | _ => cases plain

def blank : SValuation := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- The arrival after the acts of an edge. `hist` is the history the machine
has where the run ends. -/
def edgeB (hist : (siteStateSetting src).History) : SiteState src → List (Act (siteStateSetting src)) →
    ArrivalAt (siteStateSetting src) → Option (ArrivalAt (siteStateSetting src))
  | _, [], a => some a
  | st, act :: acts, a =>
    if (plainAct act && closed st && closed (st.perform act) && act.formedIn st && !st.has "%quotient bound" &&
        st.known.isEmpty) = true then
      (StatementInstances.takeAct (fun _ _ _ _ => hist) blank st (StatementInstances.placed blank a) a act).bind
        fun b => edgeB hist (siteAct st act) acts b
    else none

theorem edge_performs {hist : (siteStateSetting src).History} :
    ∀ {acts : List (Act (siteStateSetting src))} {st : SiteState src} {a b : ArrivalAt (siteStateSetting src)},
      edgeB hist st acts a = some b → ∀ prior, ∃ out, Performs st acts a b prior out
  | [], st, a, b, h, prior => by
    cases h
    exact ⟨prior, .nil st a prior⟩
  | act :: acts, st, a, b, h, prior => by
    simp only [edgeB] at h
    split at h
    · rename_i c
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
      obtain ⟨⟨⟨⟨⟨plain, here⟩, after⟩, formed⟩, free⟩, _⟩ := c
      obtain ⟨m, one, rest⟩ := Option.bind_eq_some_iff.1 h
      have same : taken st act = act := taken_plain plain
      obtain ⟨out, run⟩ := edge_performs rest (FromAct st (taken st act) a m prior)
      refine ⟨out, .cons st act acts a m b prior out ?_ free ?_ ?_ run⟩
      · rw [same]
        exact formed
      · intro v _ _
        refine ⟨[], fun _ _ => rfl, ?_⟩
        rw [same]
        exact taken_any plain here after (StatementInstances.takeAct_sound noConstants one)
      · intro v w _ _ _ _ name r args ty occ row rt eq
        subst eq
        cases plain
    · cases h

theorem edge_each {hist : (siteStateSetting src).History} :
    ∀ {acts : List (Act (siteStateSetting src))} {st : SiteState src} {a b : ArrivalAt (siteStateSetting src)},
      edgeB hist st acts a = some b → ∀ pre act post, acts = pre ++ act :: post →
        plainAct act = true ∧ (siteActs st pre).known = []
  | [], _, _, _, _, pre, _, _, eq => by cases pre <;> cases eq
  | x :: acts, st, a, b, h, pre, act, post, eq => by
    simp only [edgeB] at h
    split at h
    · rename_i c
      simp only [Bool.and_eq_true, List.isEmpty_iff] at c
      obtain ⟨m, _, rest⟩ := Option.bind_eq_some_iff.1 h
      cases pre with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj eq
        exact ⟨c.1.1.1.1.1, c.2⟩
      | cons y pre =>
        obtain ⟨rfl, tail⟩ := List.cons.inj eq
        exact edge_each (hist := hist) rest pre act post tail
    · cases h

/-- A passing edge meets the premises of a run's edge, under any constraint on
the valuations before it. `main` has no parameter and an empty effect row. -/
theorem edge_sound {hist : (siteStateSetting src).History} {acts : List (Act (siteStateSetting src))}
    {st : SiteState src} {a b : ArrivalAt (siteStateSetting src)} (h : edgeB hist st acts a = some b) (id : ActId)
    (prior : SValuation → Prop) : ∃ out, SiteEdge [] id st acts a b prior out := by
  obtain ⟨out, run⟩ := edge_performs h prior
  refine ⟨out, run, fun act mem => ?_, fun pre act post eq d mid _ => ?_⟩
  · obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
    have plain := (edge_each h pre act post eq).1
    cases act with
    | lit => rfl
    | declare => rfl
    | _ => cases plain
  · obtain ⟨plain, known⟩ := edge_each h pre act post eq
    have off : ∀ r, FormalsApart.Off (siteActs st pre) d r := by
      intro r p _ x _ formal
      rw [known] at formal
      cases formal
    refine ⟨⟨fun r _ _ => off r, fun r _ => off r, fun x e look => ?_⟩, Unit, {}, d.store, rfl, ?_, ?_⟩
    · rw [known] at look
      cases look
    · intro e mem
      have mem : e ∈ ([] : List RowEntry) := mem
      cases mem
    · intro before x after same writes
      have mem : x ∈ [taken (siteActs st pre) act] := by
        rw [same]
        exact List.mem_append_right _ List.mem_cons_self
      rw [List.mem_singleton.1 mem, taken_plain plain] at writes
      cases act with
      | lit => cases writes
      | declare => cases writes
      | _ => cases plain

/-! ## A header that states nothing -/

def headerB (derive : SiteState src → Obligation → Bool) (enter : SiteState src) (info : HeaderInfo)
    (nexts : List (SiteState src)) : Bool :=
  info.counted.isNone && info.summaries.isEmpty && info.invariants.isEmpty && info.overlayRoots.isEmpty &&
    info.formedIn enter nexts && info.keptByNexts enter nexts && nexts.all (·.WellFormed) &&
    (headerValues _ derive enter info).bindingsApart (info.stated.flatMap Stated.names).eraseDups &&
    (headerRejection derive info enter nexts).isNone

theorem header_sound {derive : SiteState src → Obligation → Bool} {enter : SiteState src} {info : HeaderInfo}
    {nexts : List (SiteState src)} (h : headerB derive enter info nexts = true) (alive : String → Prop)
    (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop) :
    HeaderFormed derive enter info nexts ∧ BinderHolds _ info enter a false ∧
      ReadsHeld _ enter a (enter.valueReads info.endpoints) ∧
      VisitReads [] alive derive enter enter (baseBatchState enter info) info nexts a prior
        ((baseBatchState enter info).readsFor info.stated) := by
  simp only [headerB, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨counted, summaries⟩, invariants⟩, overlay⟩, formed⟩, kept⟩, every⟩, apart⟩, accepted⟩ := h
  obtain ⟨name, writes, sums, count, invs⟩ := info
  dsimp only at counted summaries invariants
  subst counted summaries invariants
  have gone : ∀ r, r ∈ HeaderInfo.overlayRoots ⟨name, writes, [], none, []⟩ → False := by
    intro r mem
    rw [overlay] at mem
    cases mem
  refine ⟨⟨formed, kept, List.all_eq_true.1 every, apart, accepted⟩, fun b mem => ?_, fun v _ => rfl, ?_⟩
  · cases mem
  · refine ⟨fun v _ _ => ⟨fun _ => none, rfl⟩, ⟨fun s mem => ?_, ?_⟩, fun v _ => rfl, ?_, fun v _ _ => ⟨?_, ?_, ?_⟩, ?_⟩
    · have mem : s ∈ ([] : List Stated) := mem
      cases mem
    · intro v _ _ u mem
      have mem : u ∈ ([] : List ReadUse) := mem
      cases mem
    · intro v _ _ u mem
      have mem : u ∈ ([] : List ReadUse) := mem
      cases mem
    · intro r d _ mem
      exact (gone r mem).elim
    · intro r d _ mem
      exact (gone r mem).elim
    · intro r d _ mem
      exact (gone r mem).elim
    · intro u mem
      have mem : u ∈ ([] : List ReadUse) := mem
      cases mem

/-! ## A run -/

/-- The arrival at the last of the points `qs`, which lead on from `p`. -/
def runB (hist : (siteStateSetting src).History) (c : SrcCode (siteStateSetting src))
    (derive : SiteState src → Obligation → Bool) : SPt → ArrivalAt (siteStateSetting src) → List SPt →
    Option (ArrivalAt (siteStateSetting src))
  | _, a, [] => some a
  | p, a, q :: qs =>
    if q ∈ c.order then
      match (SymCode.into c q : Into (siteStateSetting src) SPt), siteAt c derive p with
      | .step r acts, some st =>
        if r = p then (edgeB hist st acts a).bind fun b => runB hist c derive q b qs else none
      | .header r acts info, some st =>
        if r = p ∧ headerB derive (siteActs st acts) info (nextStates c derive q) = true then
          (edgeB hist st acts a).bind fun b => runB hist c derive q b qs
        else none
      | _, _ => none
    else none

def final : SPt → List SPt → SPt
  | p, [] => p
  | _, q :: qs => final q qs

/-- The headers among the points, the last first. -/
def entered (c : SrcCode (siteStateSetting src)) : List SPt → List SPt
  | [] => []
  | q :: qs =>
    match (SymCode.into c q : Into (siteStateSetting src) SPt) with
    | .header .. => entered c qs ++ [q]
    | _ => entered c qs

theorem run_sound {hist : (siteStateSetting src).History} {c : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} {alive : String → Prop} {id : ActId} :
    ∀ {qs : List SPt} {p : SPt} {a b : ArrivalAt (siteStateSetting src)}, runB hist c derive p a qs = some b →
      ∀ {prior loops}, SiteRun c derive [] alive id p a prior loops →
        ∃ out more, SiteRun c derive [] alive id (final p qs) b out more ∧
          more.map (·.point) = entered c qs ++ loops.map (·.point)
  | [], p, a, b, h, prior, loops, run => by
    cases h
    exact ⟨prior, loops, run, rfl⟩
  | q :: qs, p, a, b, h, prior, loops, run => by
    simp only [runB] at h
    split at h
    · rename_i listed
      split at h
      · rename_i r acts st into look
        split at h
        · rename_i same
          subst same
          obtain ⟨m, edge, rest⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨mid, one⟩ := edge_sound edge id prior
          obtain ⟨out, more, last, points⟩ := run_sound rest (.step _ q acts st a m prior mid loops listed into look run one)
          refine ⟨out, more, last, points.trans ?_⟩
          simp only [entered, into]
        · cases h
      · rename_i r acts info st into look
        split at h
        · rename_i both
          obtain ⟨same, header⟩ := both
          subst same
          obtain ⟨m, edge, rest⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨mid, one⟩ := edge_sound edge id prior
          obtain ⟨formed, binder, ends, visit⟩ := header_sound header alive m mid
          obtain ⟨out, more, last, points⟩ :=
            run_sound rest (.enter _ q acts info st a m prior mid loops listed into look run one formed binder ends visit)
          refine ⟨out, more, last, points.trans ?_⟩
          simp only [entered, into, List.map_cons, List.append_assoc, List.singleton_append]
        · cases h
      · cases h
    · cases h

/-! ## The execution -/

/-- A counted loop inside a `loop`, after a binding. -/
def program (n : String) : Source :=
  DerivedSites.mainOf ([s!"  let a = {n};", "  loop {"] ++ DerivedSites.times 2 ["    let y = i;"] ++ ["    break;", "  }"])

def source : Source := program "2_u64"

def siteIn (s : Source) : Option SourceSite :=
  (sitesOf secondCaseParams s).find? fun x => x.fn == "main" && x.form == .loop

def codeOf (s : Source) (site : SourceSite) : SiteCode := ⟨{ source := s, params := secondCaseParams }, [site]⟩

/-- The machines from `m` to the first that launches a site. -/
def toLaunch (code : SiteCode) : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, _ => []
  | n + 1, m =>
    if (SharedOffsets.launchFrom code 1 m).isSome then [m]
    else
      match stepBy code SharedOffsets.env m [] with
      | some next => m :: toLaunch code n next
      | none => []

/-- The code the first iteration of the site is judged on. -/
def soloOf (f : SourceFn) (site : SourceSite) : SrcCode (siteStateSetting source) :=
  soloCode secondCaseParams source f [.iteration site.first]

/-- The root strand's frame at each machine, with its arrival. -/
def arrivals (c : SrcCode (siteStateSetting source)) (ms : List (Machine SourcePt)) :
    List (Frame SourcePt × ArrivalAt (siteStateSetting source)) :=
  (ms.zip (arrivalRecords c.joinOf c.preds c.opens ms)).filterMap fun (m, w) =>
    ((readyOf m).lookup []).map fun f =>
      (f, arrivalRead (siteStateSetting source) ValidityDigest.ofTrace referentBinding (some w) [] f m)

/-- The entry that leads to a point by steps and headers, with the points
after it. -/
def back (c : SrcCode (siteStateSetting source)) : Nat → SPt → List SPt → Option (SPt × List SPt)
  | 0, _, _ => none
  | n + 1, q, after =>
    match (SymCode.into c q : Into (siteStateSetting source) SPt) with
    | .entry _ => some (q, after)
    | .step p _ => back c n p (q :: after)
    | .header p _ _ => back c n p (q :: after)
    | _ => none

/-- The two ends of an execution up to its launch, and the points between. -/
structure Found where
  f : SourceFn
  site : SourceSite
  start : SPt
  points : List SPt
  first : ArrivalAt (siteStateSetting source)
  frame : Frame SourcePt
  last : ArrivalAt (siteStateSetting source)

/-- The execution of `s`, read against the code of `source`. -/
def foundIn (s : Source) : Option Found := do
  let f ← source.fn? "main"
  let site ← siteIn source
  let code := codeOf s site
  let c := soloOf f site
  let runs := arrivals c (toLaunch code 100 (Machine.start code))
  let (_, first) ← runs.head?
  let (frame, last) ← runs.getLast?
  let (start, points) ← back c 100 (SPt.of frame.point) []
  return { f, site, start, points, first, frame, last }

/-- The run from the first arrival has the machine's store and places at the
launch. -/
def ok (x : Found) : Bool :=
  let c := soloOf x.f x.site
  let derive := siteDerivationFor source c
  decide (x.start ∈ c.order) && decide (final x.start x.points = SPt.of x.frame.point) &&
    (match (SymCode.into c x.start : Into (siteStateSetting source) SPt) with
      | .entry sig => EntryReturnInstances.entryB sig x.first
      | _ => false) &&
    (runB x.last.history c derive x.start x.first x.points).any fun b =>
      EntryReturnInstances.sameStore b.store x.last.store && EntryReturnInstances.sameStore b.entry x.last.entry &&
        (siteAt c derive (SPt.of x.frame.point)).any fun st =>
          !st.roots.isEmpty && st.roots.all fun r => decide (b.place r.1 = x.last.place r.1)

/-- A passing execution has a `SiteRun` to its launch, whose arrival has the
machine's stores there, in the loops whose headers it passed. -/
theorem site_run {x : Found} (h : ok x = true) (alive : String → Prop) (id : ActId) :
    ∃ b out loops, SiteRun (soloOf x.f x.site) (siteDerivationFor source (soloOf x.f x.site)) [] alive id
        (SPt.of x.frame.point) b out loops ∧ b.store = x.last.store ∧ b.entry = x.last.entry ∧
      loops.map (·.point) = entered (soloOf x.f x.site) x.points := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨listed, ends⟩, entry⟩, walk⟩ := h
  split at entry
  · rename_i sig into
    obtain ⟨b, run, same⟩ := StatementInstances.any_some walk
    simp only [Bool.and_eq_true] at same
    have begin_ : SiteRun (soloOf x.f x.site) (siteDerivationFor source (soloOf x.f x.site)) [] alive id x.start
        x.first (fun _ => True) [] :=
      .entry _ sig _ listed into (EntryReturnInstances.entryB_sound noConstants entry)
    obtain ⟨out, loops, last, points⟩ := run_sound run begin_
    rw [ends] at last
    refine ⟨b, out, loops, last, EntryReturnInstances.sameStore_eq same.1.1, EntryReturnInstances.sameStore_eq same.1.2,
      points.trans ?_⟩
    rw [List.map_nil, List.append_nil]
  · cases entry

/-- So the state at the launch covers the arrival there. -/
example {x : Found} (h : ok x = true) (rules : SiteRules source) (ordered : SymCode.Ordered (soloOf x.f x.site))
    (sound : DerivesSound _ (siteDerivationFor source (soloOf x.f x.site))) :
    ∃ s b v, siteAt (soloOf x.f x.site) (siteDerivationFor source (soloOf x.f x.site)) (SPt.of x.frame.point) = some s ∧
      b.store = x.last.store ∧ CoversUnder _ s b v := by
  obtain ⟨b, _, _, run, store, _⟩ := site_run h (fun _ => True) ([], 0)
  obtain ⟨s, v, look, point, _⟩ := run_covered rules ordered sound run
  exact ⟨s, b, v, look, store, point.measured.covered⟩

def declares {σ : StateSetting} : Act σ → Bool
  | .declare .. => true
  | _ => false

def actNamed {σ : StateSetting} : Act σ → String
  | .lit name .. => s!"lit {name}"
  | .declare y root .. => s!"declare {y} {root}"
  | .row name .. => s!"row {name}"
  | .own name .. => s!"own {name}"
  | .write root .. => s!"write {root}"
  | _ => "other"

def intoNamed : Into (siteStateSetting source) SPt → String
  | .entry _ => "entry"
  | .step p acts => s!"step {repr p} {acts.map actNamed}"
  | .header p acts h =>
    s!"header {repr p} {acts.map actNamed} writes {h.writes.map (·.1)} summaries {h.summaries.map (·.1)}"
  | .join .. => "join"
  | _ => "other"

def report (s : Source) : List String := Id.run do
  let some f := source.fn? "main" | return ["no main"]
  let sites := sitesOf secondCaseParams s
  let some site := siteIn source | return [s!"no site among {repr sites}"]
  let c := soloOf f site
  let code := codeOf s site
  let ms := toLaunch code 100 (Machine.start code)
  let runs := arrivals c ms
  let mut out := [s!"sites {repr sites}", s!"machines {ms.length}, arrivals {runs.length}",
    s!"points {repr (runs.map fun x => SPt.of x.1.point)}"]
  for (p, i) in c.table do
    out := out ++ [s!"{repr p}: {intoNamed i}"]
  let some x := foundIn s | return out ++ ["not found"]
  let derive := siteDerivationFor source c
  out := out ++ [s!"start {repr x.start} points {repr x.points}"]
  let mut p := x.start
  let mut a := x.first
  for q in x.points do
    let some st := siteAt c derive p | return out ++ [s!"no state at {repr p}"]
    let acts := (((SymCode.into c q : Into (siteStateSetting source) SPt).edges.head?).map (·.2)).getD []
    let mut st := st
    for act in acts do
      out := out ++ [s!"{actNamed act}: plain {plainAct act} closed {closed st} {closed (st.perform act)} formed {act.formedIn st} known {st.known.length} place {repr (st.roots.map fun r => (r.1, (a.place r.1).isSome))}"]
      match edgeB x.last.history st [act] a with
      | some b => a := b
      | none => out := out ++ ["  not taken"]
      st := siteAct st act
    if let .header _ _ info := (SymCode.into c q : Into (siteStateSetting source) SPt) then
      let ns := nextStates c derive q
      out := out ++ [s!"header {headerB derive st info ns} overlay {info.overlayRoots} formed {info.formedIn st ns} kept {info.keptByNexts st ns} wf {ns.all (·.WellFormed)} accepted {(headerRejection derive info st ns).isNone}"]
    p := q
  return out ++ [s!"store {EntryReturnInstances.sameStore a.store x.last.store} entry {EntryReturnInstances.sameStore a.entry x.last.entry}",
    s!"ok {ok x}"]

#eval (report source).forM IO.println

#guard (foundIn source).any ok
-- The run binds `a` and enters the header of the `loop`.
#guard (foundIn source).any fun x =>
  x.points.any fun q => match (SymCode.into (soloOf x.f x.site) q : Into (siteStateSetting source) SPt) with
    | .step _ acts => acts.any declares
    | .header _ acts _ => acts.any declares
    | _ => false
#guard (foundIn source).any fun x => (entered (soloOf x.f x.site) x.points).map (·.pos) == [[1]]
-- The machine of another program leaves another store.
#guard (foundIn (program "3_u64")).any fun x => !ok x

#print axioms site_run

end LaunchRun
