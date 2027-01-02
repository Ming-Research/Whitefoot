import Whitefoot.ReadProgram.Aggregates
import Whitefoot.ReadProgram.Parallel
import Whitefoot.SafetyProof.MemberLayers
import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.SafetyProof.MemberGuard
import Fixtures.EntryReturnInstances
import Fixtures.SharedOffsets
import Whitefoot.SiteLaunch
import Whitefoot.SiteSeparation
import Whitefoot.SafetyProof.MemberPoints

/-! # A run up to a launch, of a real program

`SiteSteps.run_covered`, `statement_entries` and `iteration_entries` take a
`SiteRun`, whose premises speak of every valuation that reaches a step. Here
the machine runs a program from its start to the launch of a counted loop, and
`run_sound` makes the `SiteRun` of that execution: the entry of `main`, the
binding of `a`, and the header of the `loop` around the launch. `launched`
adds the edge into the counted loop and its range, which are the premises
`iteration_entries` has of the execution before a launch.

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
  · refine ⟨fun v _ _ => ⟨fun _ => none, rfl⟩, ⟨fun s mem => ?_, ?_⟩, fun v _ => rfl, ?_,
      fun _ _ _ => { stored := ?_, cuts := ?_ }, ?_⟩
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
    · intro v _ _ u mem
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
  DerivedSites.mainOf ([s!"  let a = {n};", "  loop {"] ++ DerivedSites.times 2 ["    let y = a;"] ++ ["    break;", "  }"])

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

/-! ## The launch of a counted loop -/

/-- What `CountedRange` says of a loop's binder and endpoints. -/
def rangeB (derive : SiteState src → Obligation → Bool) (enter : SiteState src)
    (a : ArrivalAt (siteStateSetting src)) (info : HeaderInfo) (lower upper : Int) : Bool :=
  (alone info).formedIn enter [] && info.counted.any fun b =>
    !enter.has (entryVerName b.root) &&
    ((header _ derive enter (alone info)).nodes.all fun n => decide (b.root ∉ n.placeRoots)) &&
    (enter.names.lookup b.lower).any fun rl => (enter.names.lookup b.upper).any fun ru =>
      decide (enter.versionType rl [] = some ((siteStateSetting src).int 64 false)) &&
      (a.place rl).any fun pl => (a.place ru).any fun pu =>
        sameHeld (a.store.get? pl) (some (.owned (.int 64 false lower))) &&
          sameHeld (a.store.get? pu) (some (.owned (.int 64 false upper)))

theorem rangeB_sound {derive : SiteState src → Obligation → Bool} {enter : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {info : HeaderInfo} {lower upper : Int}
    (h : rangeB derive enter a info lower upper = true) : ∃ b, CountedRange derive enter a info b lower upper := by
  simp only [rangeB, Bool.and_eq_true] at h
  obtain ⟨formed, h⟩ := h
  obtain ⟨b, counter, h⟩ := StatementInstances.any_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨noEntry, free⟩, h⟩ := h
  obtain ⟨rl, low, h⟩ := StatementInstances.any_some h
  obtain ⟨ru, high, h⟩ := StatementInstances.any_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ty, h⟩ := h
  obtain ⟨pl, lowAt, h⟩ := StatementInstances.any_some h
  obtain ⟨pu, highAt, h⟩ := StatementInstances.any_some h
  simp only [Bool.and_eq_true] at h
  exact ⟨b, formed, counter, ⟨rl, ru, pl, pu, low, high, ty, lowAt, highAt, sameHeld_eq h.1, sameHeld_eq h.2⟩, noEntry,
    fun n mem => of_decide_eq_true (List.all_eq_true.1 free n mem)⟩

/-- An execution up to a launch: its first arrival, the points from there to
the one before the counted loop's header, that header, and the arrival at the
launch. -/
structure Found where
  f : SourceFn
  site : SourceSite
  start : SPt
  points : List SPt
  loop : SPt
  first : ArrivalAt (siteStateSetting source)
  last : ArrivalAt (siteStateSetting source)

def Found.code (x : Found) : SrcCode (siteStateSetting source) := soloOf x.f x.site

def Found.derive (x : Found) : SiteState source → Obligation → Bool := siteDerivationFor source x.code

/-- The execution of `s`, read against the code of `source`. The machine
launches at the point after the counted loop's header. -/
def foundIn (s : Source) : Option Found := do
  let f ← source.fn? "main"
  let site ← siteIn source
  let code := codeOf s site
  let c := soloOf f site
  let runs := arrivals c (toLaunch code 100 (Machine.start code))
  let (_, first) ← runs.head?
  let (frame, last) ← runs.getLast?
  let .step loop [] := (SymCode.into c (SPt.of frame.point) : Into (siteStateSetting source) SPt) | none
  let .header enter _ _ := (SymCode.into c loop : Into (siteStateSetting source) SPt) | none
  let (start, points) ← back c 100 enter []
  return { f, site, start, points, loop, first, last }

def entryOk (x : Found) : Bool :=
  decide (x.start ∈ x.code.order) &&
    match (SymCode.into x.code x.start : Into (siteStateSetting source) SPt) with
    | .entry sig => EntryReturnInstances.entryB sig x.first
    | _ => false

/-- The run from the first arrival, with the edge into the counted loop, has
the machine's store and places at the launch, and the store holds the range. -/
def launchOk (x : Found) (lower upper : Int) : Bool :=
  decide (x.loop ∈ x.code.order) &&
    match (SymCode.into x.code x.loop : Into (siteStateSetting source) SPt),
        siteAt x.code x.derive (final x.start x.points) with
    | .header e acts info, some st =>
      decide (e = final x.start x.points) && (info.writes.isEmpty && info.summaries.isEmpty && info.invariants.isEmpty) &&
        (runB x.last.history x.code x.derive x.start x.first x.points).any fun a =>
          (edgeB x.last.history st acts a).any fun b =>
            EntryReturnInstances.sameStore b.store x.last.store && EntryReturnInstances.sameStore b.entry x.last.entry &&
              ((siteActs st acts).roots.all fun r => decide (b.place r.1 = x.last.place r.1)) &&
              rangeB x.derive (siteActs st acts) b info lower upper
    | _, _ => false

def ok (x : Found) (lower upper : Int) : Bool := entryOk x && launchOk x lower upper

/-- What `iteration_entries` takes of the execution before a launch, of one
whose store there is the machine's. -/
structure Launched (x : Found) (alive : String → Prop) (id : ActId) (lower upper : Int) (e : SPt)
    (acts : List (Act (siteStateSetting source))) (info : HeaderInfo) (st : SiteState source)
    (a b : ArrivalAt (siteStateSetting source)) (prior out : SValuation → Prop) (loops : List (OpenLoop source))
    (n : Counted) : Prop where
  listed : x.loop ∈ x.code.order
  into : SymCode.into x.code x.loop = .header e acts (alone info)
  look : siteAt x.code x.derive e = some st
  run : SiteRun x.code x.derive [] alive id e a prior loops
  edge : SiteEdge [] id st acts a b prior out
  range : CountedRange x.derive (siteActs st acts) b info n lower upper
  store : b.store = x.last.store
  entry : b.entry = x.last.entry
  places : ∀ r ∈ (siteActs st acts).roots, b.place r.1 = x.last.place r.1
  passed : loops.map (·.point) = entered x.code x.points

theorem launched {x : Found} {lower upper : Int} (h : ok x lower upper = true) (alive : String → Prop) (id : ActId) :
    ∃ e acts info st a b prior out loops n, Launched x alive id lower upper e acts info st a b prior out loops n := by
  simp only [ok, entryOk, launchOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨begun, entry⟩, listed, h⟩ := h
  split at entry
  · rename_i sig first
    split at h
    · rename_i e acts info st into look
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨same, ⟨writes, summaries⟩, invariants⟩, h⟩ := h
      obtain ⟨a, walk, h⟩ := StatementInstances.any_some h
      obtain ⟨b, taken, h⟩ := StatementInstances.any_some h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨store, entered_⟩, places⟩, range⟩ := h
      obtain ⟨n, range⟩ := rangeB_sound range
      have begin_ : SiteRun x.code x.derive [] alive id x.start x.first (fun _ => True) [] :=
        .entry _ sig _ begun first (EntryReturnInstances.entryB_sound noConstants entry)
      obtain ⟨prior, loops, run, points⟩ := run_sound walk begin_
      obtain ⟨out, edge⟩ := edge_sound taken id prior
      subst same
      have only : alone info = info := by
        obtain ⟨name, w, s, c, i⟩ := info
        dsimp only at writes summaries invariants
        subst writes summaries invariants
        rfl
      refine ⟨_, acts, info, st, a, b, prior, out, loops, n, listed, ?_, look, run, edge, range,
        EntryReturnInstances.sameStore_eq store, EntryReturnInstances.sameStore_eq entered_,
        fun r mem => of_decide_eq_true (List.all_eq_true.1 places r mem), ?_⟩
      · rw [only]
        exact into
      · rw [points, List.map_nil, List.append_nil]
    · cases h
  · cases entry

/-- So each index of the range enters its iteration from the machine's store
at the launch, under a valuation that covers it there. -/
theorem entries {x : Found} {lower upper : Int} (h : ok x lower upper = true)
    (laws : StateLaws (siteStateSetting source))
    (ordered : SymCode.Ordered x.code) (sound : DerivesSound _ x.derive) :
    ∃ start enter b n, siteAt x.code x.derive x.loop = some start ∧ b.store = x.last.store ∧
      ∀ (y : StrandId) (z : Int), FreshPlacement enter b (.binding (y, 0) n) →
        lower ≤ z → z < upper → 0 ≤ z → z < 2 ^ 64 →
        ∃ w, CoversUnder (siteStateSetting source) start (launchedAt b y n z) w := by
  obtain ⟨e, acts, info, st, a, b, prior, out, loops, n, l⟩ := launched h (fun _ => True) ([], 0)
  obtain ⟨_, start, look, _, _, each⟩ := iteration_entries (SiteRules.ofLaws laws) ordered sound l.listed l.into l.look l.run l.edge l.range
  refine ⟨start, siteActs st acts, b, n.root, look, l.store, fun y z fresh low high zero bound => ?_⟩
  obtain ⟨w, cover, _⟩ := each y z fresh low high zero bound
  exact ⟨w, cover⟩

/-- Two iterations of that launch go on along their own paths. At any two
arrivals, one on each path, both states are covered and give one content to
each value computed before the loop. -/
theorem shares {x : Found} {lower upper : Int} (h : ok x lower upper = true)
    (laws : StateLaws (siteStateSetting source))
    (ordered : SymCode.Ordered x.code) (sound : DerivesSound _ x.derive) :
    ∃ (enter : SiteState source) (b : ArrivalAt (siteStateSetting source)) (n : String), b.store = x.last.store ∧
      ∀ (y₁ y₂ : StrandId) (z₁ z₂ : Int), FreshPlacement enter b (.binding (y₁, 0) n) →
        FreshPlacement enter b (.binding (y₂, 0) n) → lower ≤ z₁ → z₁ < upper → 0 ≤ z₁ → z₁ < 2 ^ 64 →
        lower ≤ z₂ → z₂ < upper → 0 ≤ z₂ → z₂ < 2 ^ 64 →
        ∃ m₁ m₂ : Entered source, m₁.point = x.loop ∧ m₂.point = x.loop ∧
          m₁.at_ = launchedAt b y₁ n z₁ ∧ m₂.at_ = launchedAt b y₂ n z₂ ∧
          ∀ {p₁ p₂ a₁ a₂ prior₁ prior₂ loops₁ loops₂},
            RunFrom x.code x.derive [] (fun _ => True) (y₁, 0) (some m₁) p₁ a₁ prior₁ loops₁ →
            RunFrom x.code x.derive [] (fun _ => True) (y₂, 0) (some m₂) p₂ a₂ prior₂ loops₂ →
            ∃ s₁ s₂ v₁ v₂, siteAt x.code x.derive p₁ = some s₁ ∧ siteAt x.code x.derive p₂ = some s₂ ∧
              CoversUnder (siteStateSetting source) s₁ a₁ v₁ ∧ CoversUnder (siteStateSetting source) s₂ a₂ v₂ ∧
              ∀ n ∈ enter.nodes, contentIn (evalAll _ v₁ s₁) n.name = contentIn (evalAll _ v₂ s₂) n.name := by
  obtain ⟨e, acts, info, st, a, b, prior, out, loops, n, l⟩ := launched h (fun _ => True) ([], 0)
  exact ⟨siteActs st acts, b, n.root, l.store,
    iterations_share (SiteRules.ofLaws laws) ordered sound l.listed l.into l.look l.run l.edge l.range⟩

def declares {σ : StateSetting} : Act σ → Bool
  | .declare .. => true
  | _ => false

#guard (siteIn source).any (·.outer.isEmpty)
#guard (foundIn source).any (ok · 0 2)
-- The run binds `a` on its way and enters the header of the `loop`.
#guard (foundIn source).any fun x => x.points.any fun q =>
  ((SymCode.into x.code q : Into (siteStateSetting source) SPt).edges.flatMap (·.2)).any declares
#guard (foundIn source).any fun x => (entered x.code x.points).map (·.pos) == [[1]]
-- The store holds this range and no other.
#guard (foundIn source).any (!ok · 0 3)
-- The machine of another program leaves another store.
#guard (foundIn (program "3_u64")).any (!ok · 0 2)

#print axioms launched
#print axioms entries
#print axioms shares

end LaunchRun

namespace LaunchRun
open Kernel Kernel.SiteSteps

/-- Different members can keep different invariants later. When the common
prefix contains no scaled step, agreement at launch needs no product table. -/
example {src : Source} {prm : RowParams} {f : SourceFn} {outer : List SoloMember}
    {first x y : SPos} {pre post : List SPt} :
    let a := soloCode prm src f (outer ++ [.statement first x])
    let b := soloCode prm src f (outer ++ [.statement first y])
    let p : SPt := { fn := f.name, pos := first }
    SymCode.Ordered a → SymCode.Ordered b → a.order = pre ++ p :: post →
    (∀ q ∈ pre ++ [p], q ∈ b.order ∧ SymCode.into a q = SymCode.into b q) →
    (∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into a q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = false) →
    SiteSteps.siteAt a (siteDerivationFor src a) p = SiteSteps.siteAt b (siteDerivationFor src b) p := by
  intro a b p oa ob cut common plain
  exact MemberEntry.sharedEntry oa ob cut common plain

/-- Product tables may differ after the launch. The two successful checks
must each use their own table at the same incoming state and action cut. -/
example {src : Source} {a b : SrcCode (siteStateSetting src)}
    {pre post : List SPt} {p : SPt} (oa : SymCode.Ordered a) (ob : SymCode.Ordered b)
    (cut : a.order = pre ++ p :: post)
    (common : ∀ q ∈ pre ++ [p], q ∈ b.order ∧ SymCode.into a q = SymCode.into b q)
    (checked : ∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into a q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true →
      ∀ st, SiteSteps.siteAt a (siteDerivationFor src a) prev = some st →
        (owedAtInvariant inv).all (siteDerivationFor src a (siteActs st acts)) = true ∧
        (owedAtInvariant inv).all (siteDerivationFor src b (siteActs st acts)) = true) :
    SiteSteps.siteAt a (siteDerivationFor src a) p = SiteSteps.siteAt b (siteDerivationFor src b) p :=
  MemberEntry.checkedEntry oa ob cut common checked

end LaunchRun

namespace LaunchRun
open Kernel

/-- The whole path before withholding, including enclosing members. -/
example (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (ordered : SymCode.Ordered (siteSym prm src f))
    (entrances : ∀ m ∈ path, SoloTable.Entrance f.name (siteSym prm src f).order m) :
    SymCode.Ordered (soloCode prm src f path) :=
  SoloTable.solo_ordered prm src f path ordered entrances

/-- The first statement's own entry may be in its region. Only a header
there could lose invariants. A later statement redirects its own entry. -/
example {src : Source} (prm : RowParams) (f : SourceFn) (outer : List SoloMember)
    (first here : SPos) (q : SPt) :
    let c := soloCode prm src f outer
    let m := SoloMember.statement first here
    let d := soloCode prm src f (outer ++ [m])
    (first ≠ here → q ≠ { fn := f.name, pos := here }) →
    (∀ e acts h, SymCode.into c q = .header e acts h → m.holds f.name q = false) →
    d.order = c.order ∧ SymCode.into d q = SymCode.into c q := by
  intro c m d before outside
  unfold d
  simp only [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact SiteWithdrawal.statement_before src f.name c first here q before outside

end LaunchRun

namespace LaunchRun
open Kernel

/-- Two statements after the same enclosing layers. The source order
places each redirect after the launch. No equality of edges is assumed. -/
example {src : Source} (prm : RowParams) (f : SourceFn) (outer : List SoloMember)
    (first x y : SPos) (pre post : List SPt) :
    let c := soloCode prm src f outer
    let p : SPt := { fn := f.name, pos := first }
    let a := soloCode prm src f (outer ++ [.statement first x])
    let b := soloCode prm src f (outer ++ [.statement first y])
    SymCode.Ordered c → c.order = pre ++ p :: post →
    (∀ z ∈ [x, y], SoloTable.Entrance f.name c.order (.statement first z)) →
    (∀ q ∈ pre ++ [p], ∀ e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [x, y], (SoloMember.statement first z).holds f.name q = false) →
    (∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = false) →
    SiteSteps.siteAt a (siteDerivationFor src a) p = SiteSteps.siteAt b (siteDerivationFor src b) p := by
  intro c p a b ordered cut entrances outside plain
  unfold a b
  simp only [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact MemberEntry.statementAgreement c f.name first x y ordered cut entrances outside plain

end LaunchRun

namespace LaunchRun
open Kernel Kernel.SiteSteps

/-- The first member's covered arrival supplies the later sibling at the
same valuation. No earlier sibling has to execute. -/
example {src : Source} (rules : SiteRules src) (prm : RowParams) (f : SourceFn)
    (outer : List SoloMember) (first here : SPos) (pre post : List SPt)
    {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation} :
    let c := soloCode prm src f outer
    let p : SPt := { fn := f.name, pos := first }
    let base := soloCode prm src f (outer ++ [.statement first first])
    let d := soloCode prm src f (outer ++ [.statement first here])
    SymCode.Ordered c → c.order = pre ++ p :: post →
    SoloTable.Entrance f.name c.order (.statement first here) →
    (∀ q ∈ pre ++ [p], ∀ e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [first, here], (SoloMember.statement first z).holds f.name q = false) →
    (∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = false) →
    SiteSteps.siteAt base (siteDerivationFor src base) p = some s → SitePoint row alive s a prior v →
    ∃ start, SiteSteps.siteAt d (siteDerivationFor src d) { fn := f.name, pos := here } = some start ∧
      CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  intro c p base d ordered cut entrance outside plain look point
  exact MemberEntry.siblingPoint rules prm f outer first here ordered cut entrance outside plain look point

/-- A scaled check uses each sibling's products, even though both members
enter with a single valuation. -/
example {src : Source} (rules : SiteRules src) (prm : RowParams) (f : SourceFn)
    (outer : List SoloMember) (first here : SPos) (pre post : List SPt)
    {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation} :
    let c := soloCode prm src f outer
    let p : SPt := { fn := f.name, pos := first }
    let base := soloCode prm src f (outer ++ [.statement first first])
    let d := soloCode prm src f (outer ++ [.statement first here])
    SymCode.Ordered c → c.order = pre ++ p :: post →
    SoloTable.Entrance f.name c.order (.statement first here) →
    (∀ q ∈ pre ++ [p], ∀ e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [first, here], (SoloMember.statement first z).holds f.name q = false) →
    (∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true →
      ∀ st, SiteSteps.siteAt base (siteDerivationFor src base) prev = some st →
        (owedAtInvariant inv).all (siteDerivationFor src base (siteActs st acts)) = true ∧
        (owedAtInvariant inv).all (siteDerivationFor src d (siteActs st acts)) = true) →
    SiteSteps.siteAt base (siteDerivationFor src base) p = some s → SitePoint row alive s a prior v →
    ∃ start, SiteSteps.siteAt d (siteDerivationFor src d) { fn := f.name, pos := here } = some start ∧
      CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  intro c p base d ordered cut entrance outside checked look point
  exact MemberEntry.checkedSibling rules prm f outer first here ordered cut entrance outside checked look point

/-- Use incoming paths to locate the sibling and its internal headers. -/
example {src : Source} (rules : SiteRules src) (prm : RowParams) (f : SourceFn)
    (outer : List SoloMember) (first here : SPos)
    {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation} :
    let c := soloCode prm src f outer
    let p : SPt := { fn := f.name, pos := first }
    let base := soloCode prm src f (outer ++ [.statement first first])
    let d := soloCode prm src f (outer ++ [.statement first here])
    let later := Relation.TransGen (fun a b : SPt => a ∈ (SymCode.into c b).incoming) p
    SymCode.Ordered c →
    (first ≠ here → later { fn := f.name, pos := here }) →
    (∀ q e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [first, here], (SoloMember.statement first z).holds f.name q = true → later q) →
    (∀ pre post, c.order = pre ++ p :: post →
      ∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true →
      ∀ st, SiteSteps.siteAt base (siteDerivationFor src base) prev = some st →
        (owedAtInvariant inv).all (siteDerivationFor src base (siteActs st acts)) = true ∧
        (owedAtInvariant inv).all (siteDerivationFor src d (siteActs st acts)) = true) →
    SiteSteps.siteAt base (siteDerivationFor src base) p = some s → SitePoint row alive s a prior v →
    ∃ start, SiteSteps.siteAt d (siteDerivationFor src d) { fn := f.name, pos := here } = some start ∧
      CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  intro c p base d later ordered path headers checked look point
  exact MemberEntry.routedSibling rules prm f outer first here ordered path headers checked look point

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof Kernel.SiteSteps Kernel.StateProof

/-- The same member index selects both the real binding and the valuation
of the private header. There is no caller-supplied index bound or fresh home. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : MemberEntry.BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {prior : SValuation → Prop} {v : SValuation}
    {n : Counted} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    SiteRules source → ∀ (enter : SiteState source) (a : ArrivalAt (siteStateSetting source)),
    SitePoint row alive enter a prior v → CountedRange derive enter a h n lower upper →
    (∀ r ∈ enter.roots, ∀ d, a.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ w, SitePoint row alive (header _ derive enter (alone h)).readMeasures (launchedAt a y n.root z)
      (FromLaunch enter a prior) w ∧ KeepsInputs enter v w ∧
      ∀ node ∈ enter.nodes, node ∈ (header _ derive enter (alone h)).readMeasures.nodes :=
  MemberEntry.indexedPoint values atSite loop found lookup caller

/-- The table lookup and empty next inputs are conclusions. The acts
leading to the private header run on the same arrival used for the range. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : MemberEntry.BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    CountedRange derive (siteActs s acts) b h n lower upper →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes :=
  MemberEntry.indexedHeader values atSite loop found lookup caller

end LaunchRun

namespace LaunchRun
open Kernel Kernel.SiteSteps

/-- The lower endpoint's version type follows from the covered ordinary
binding and the actual word. The caller need not choose either root. -/
example {src : Source} (rules : SiteRules src) {row : List RowEntry} {alive : String → Prop}
    {s : SiteState src} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    (point : SitePoint row alive s a prior v) (derive : SiteState src → Obligation → Bool)
    {h : HeaderInfo} {n : Counted} (formed : (alone h).formedIn s [] = true)
    (counter : h.counted = some n) {lo hi : Int}
    (lower : ((s.names.lookup n.lower).bind a.place).bind a.store.get? = some (.owned (.int 64 false lo)))
    (upper : ((s.names.lookup n.upper).bind a.place).bind a.store.get? = some (.owned (.int 64 false hi)))
    (noEntry : s.has (entryVerName n.root) = false)
    (free : ∀ node ∈ (header _ derive s (alone h)).nodes, n.root ∉ node.placeRoots) :
    CountedRange derive s a h n lo hi :=
  MemberEntry.rangeFromReads rules point derive formed counter lower upper noEntry free

end LaunchRun

namespace LaunchRun
open Kernel Kernel.SiteSteps

/-- The declaration has installed a version by the time the range is read.
The fresh object needed here is the entry version, not the current one. -/
example {src : Source} {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)}
    {prior out : SValuation → Prop} {pre : List (Act (siteStateSetting src))}
    {x root value ver : String} {gone : List String} (kept : root ∉ gone)
    (run : Performs s (pre ++ .declare x root value ver :: gone.map Act.leave) a b prior out) :
    let enter := siteActs s (pre ++ .declare x root value ver :: gone.map Act.leave)
    enter.rootVer root = some ver ∧ enter.has (entryVerName root) = false ∧
      ∀ node ∈ enter.nodes, root ∉ node.placeRoots :=
  MemberEntry.declaredCounter kept run

end LaunchRun

namespace LaunchRun
open Kernel Kernel.SiteSteps

/-- Neither reading the endpoints nor installing the private counter
adds a node that consults a root's placement. -/
example {src : Source} (rules : SiteRules src) {s : SiteState src} (wf : StateProof.Extend.WF s)
    (derive : SiteState src → Obligation → Bool) (h : HeaderInfo) :
    (header _ derive s (alone h)).nodeRoots = s.nodeRoots :=
  MemberEntry.privateRoots rules wf derive h

/-- The entering edge has already declared the counter when it captures
the endpoints. No absence or freshness premise is supplied at the header. -/
example {src : Source} (rules : SiteRules src) {row : List RowEntry} {alive : String → Prop}
    {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop}
    {v : SValuation} (derive : SiteState src → Obligation → Bool) {h : HeaderInfo} {n : Counted}
    {pre : List (Act (siteStateSetting src))} {value ver : String} {gone : List String}
    (counter : h.counted = some n) (kept : n.root ∉ gone) {lo hi : Int} :
    let acts := pre ++ .declare n.name n.root value ver :: gone.map Act.leave
    let enter := siteActs s acts
    Performs s acts a b prior out → SitePoint row alive enter b out v →
    (alone h).formedIn enter [] = true →
    ((enter.names.lookup n.lower).bind b.place).bind b.store.get? = some (.owned (.int 64 false lo)) →
    ((enter.names.lookup n.upper).bind b.place).bind b.store.get? = some (.owned (.int 64 false hi)) →
    CountedRange derive enter b h n lo hi := by
  intro acts enter run point formed lower upper
  exact MemberEntry.declaredRange rules derive counter kept run point formed lower upper

end LaunchRun

namespace LaunchRun
open Kernel Kernel.SiteSteps

/-- Get the declaration from the site table, without assuming a particular
action suffix or a missing version at the header. -/
example {src : Source} {prm : RowParams} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : SiteReads src prm bound) (member : fn ∈ src.fns)
    {y e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h))
    (counter : h.counted = some n) :
    ∃ edge : SymEdge (siteStateSetting src), e = SPt.of edge.src ∧ acts = edge.acts ∧
      DescribeProof.RootTypes.Binds n.name n.root y.pos edge :=
  MemberEntry.siteBinds reads member lookup counter

example {src : Source} {prm : RowParams} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : SiteReads src prm bound) (member : fn ∈ src.fns)
    {y e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h))
    (counter : h.counted = some n) (rules : SiteRules src)
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop}
    {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)} {v : SValuation} {lo hi : Int}
    (derive : SiteState src → Obligation → Bool)
    (point : SitePoint row alive s a prior v) (edge : SiteSteps.SiteEdge row id s acts a b prior out) :
    let enter := siteActs s acts
    (alone h).formedIn enter [] = true →
    ((enter.names.lookup n.lower).bind b.place).bind b.store.get? = some (.owned (.int 64 false lo)) →
    ((enter.names.lookup n.upper).bind b.place).bind b.store.get? = some (.owned (.int 64 false hi)) →
    CountedRange derive enter b h n lo hi :=
  MemberEntry.siteRange reads member lookup counter rules derive point edge

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof Kernel.SiteSteps Kernel.StateProof

/-- Neither formation with empty next inputs nor the counted range is an input. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : MemberEntry.BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    (((siteActs s acts).names.lookup n.lower).bind b.place).bind b.store.get? =
      some (.owned (.int 64 false lower)) →
    (((siteActs s acts).names.lookup n.upper).bind b.place).bind b.store.get? =
      some (.owned (.int 64 false upper)) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes :=
  MemberEntry.readHeader values atSite loop found lookup caller counter

end LaunchRun

namespace LaunchRun
open Kernel Kernel.SiteSteps

/-- The machine reads the binder, while the private header reads the
saved lower endpoint. The two locations need not coincide. -/
example {src : Source} {prm : RowParams} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : SiteReads src prm bound) (member : fn ∈ src.fns)
    {y e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h))
    (counter : h.counted = some n) {s : SiteState src}
    (edge : EdgeFormed s acts) (named : StateProof.SourceEdges.Batch acts)
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation} {prior : SValuation → Prop}
    {row : List RowEntry} {alive : String → Prop}
    (point : SitePoint row alive (siteActs s acts) a prior v) :
    ((siteActs s acts).names.lookup n.lower).bind (fun r => (a.place r).bind a.store.get?) =
      (a.place n.root).bind a.store.get? ∧
    (siteActs s acts).names.lookup "#upper" = some (hiddenName "upper" y.pos) :=
  MemberEntry.binderRead reads member lookup counter edge named point

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof Kernel.SiteSteps Kernel.StateProof

example {src : Source} {prm : RowParams} {fn : SourceFn} {y e : SPt}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h))
    (counter : h.counted = some n) : n.upper = "#upper" :=
  MemberEntry.siteUpper lookup counter

/-- Use the actual loop binder and hidden upper capture. The client supplies
no read of the hidden lower capture or either symbolic name lookup. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : MemberEntry.BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    (b.place n.root).bind b.store.get? =
      some (.owned (.int 64 false lower)) →
    (b.place (hiddenName "upper" site.first)).bind b.store.get? =
      some (.owned (.int 64 false upper)) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes :=
  MemberEntry.machineHeader values atSite loop found lookup caller counter

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof

/-- The same predecessor and inherited redirect supply the bound words
and all the saved references. No hypothesis about the header reads. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside)) :
    ∃ i : Fin j, ∃ parent : Strand SourcePt,
      (ms i.val).strand? st.id = some parent ∧
      stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
      (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) ∧
      let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
      read n.root = some (.owned (.int 64 false lo)) ∧
      read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
      lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
      ∀ x v, (x,v) ∈ refs → read x = some v :=
  MemberEntry.guardReads inputs run L atSite loop found lookup counter caller

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof Kernel.SiteSteps Kernel.StateProof

/-- An intervening turn of another strand does not change the selected guard. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) :
    stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
    let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
    read n.root = some (.owned (.int 64 false lo)) ∧
    read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
    lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
    ∀ x v, (x,v) ∈ refs → read x = some v :=
  MemberEntry.guardReadsAt inputs run L atSite loop found lookup counter caller here changed stable

/-- Match the guard arrival by its store and two placements. There are
no value assumptions about either word or the saved references. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : MemberEntry.BirthValues witness src start received run L)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    ∀ (i : Fin j) (parent : Strand SourcePt),
    (ms i.val).strand? st.id = some parent → parent ≠ st →
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) →
    b.store = (ms i.val).store →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x =
      some (parent.reached (Place.binding (homeIn inside g.act x) x))) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    (∀ x v, (x,v) ∈ refs → b.store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes :=
  MemberEntry.guardHeader values inputs atSite loop found lookup caller counter

/-- A consumed local still has a home. A redirected one uses the copy's activation. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) :
    ∀ x, (ms i.val).store.rootExists
      (parent.reached (Place.binding (homeIn inside g.act x) x)).root = true :=
  MemberEntry.guardLiveAt inputs run L atSite loop found lookup counter caller here changed stable

/-- Other binding roots may be witnessed by an earlier word in the same activation. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) :
    ∀ d : Place, (∀ act name, d.root = .binding act name →
      (∃ x, d.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root) ∨
      ∃ l ≤ i.val, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    ∃ l ≤ j, (ms l).store.rootExists d.root = true :=
  MemberEntry.guardPast inputs run L atSite loop found lookup counter caller here changed stable

/-- An empty range has no element whose read can witness its root. -/
example {σ : StateSetting} {s : State σ} {d : FormalReads} {memo : List (String × Option Held)}
    {entry now : Store} {root ver : String} {p : Place}
    (agrees : formalAgreement s d memo entry now root ver p = true) :
    (entry.root? p.root).isSome = true ∨
    ∃ base keys, contentIn memo d.capture = some (.range base [] keys) ∧ p = base.toPlace :=
  MemberEntry.formalEntryRoot agrees

/-- Check only the remaining binding placements at the guard. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st)
    {src : Source} {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {b : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    (point : SitePoint row alive s b prior v) (store : b.store = (ms i.val).store)
    {t : Nat} (earlier : t ≤ i.val) (entry : b.entry = (ms t).store)
    (ordinary : ∀ r ∈ s.roots, s.formal? r.1 = none → ∀ p, b.place r.1 = some p →
      ∀ act name, p.root = .binding act name → b.store.root? p.root = none →
      ∃ x, p.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root)
    (empty : ∀ r ∈ s.roots, ∀ d, s.formal? r.1 = some d → ∀ base keys,
      contentIn (evalAll _ v s) d.capture = some (.range base [] keys) →
      ∀ act name, base.root = .binding act name →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) :
    ∀ r ∈ s.roots, ∀ p, b.place r.1 = some p →
      ∃ l ≤ j, (ms l).store.rootExists p.root = true :=
  MemberEntry.guardPlacements inputs run L atSite loop found lookup counter caller here changed stable
    point store earlier entry ordinary empty

/-- Empty ranges must come from the actual parameter at entry. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st)
    {row : List RowEntry} {alive : String → Prop} {s : SiteState code.code.base.source}
    {b : ArrivalAt (siteStateSetting code.code.base.source)} {prior : SValuation → Prop} {v : SValuation}
    {a : ArrivalAt (siteStateSetting code.code.base.source)} {id : ActId} {out : SValuation → Prop}
    (rules : SiteRules code.code.base.source) (point : SitePoint row alive s a prior v)
    (edge : SiteSteps.SiteEdge row id s acts a b prior out)
    (formed : (alone h).formedIn (siteActs s acts) [] = true)
    (store : b.store = (ms i.val).store)
    {t : Nat} (earlier : t ≤ i.val) (entry : b.entry = (ms t).store)
    (ordinary : ∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ p, b.place r.1 = some p →
      ∀ act name, p.root = .binding act name → b.store.root? p.root = none →
      ∃ x, p.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root)
    (empty : ∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) →
      ∀ act name, base.root = .binding act name →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) :
    ∀ r ∈ (siteActs s acts).roots, ∀ p, b.place r.1 = some p →
      ∃ l ≤ j, (ms l).store.rootExists p.root = true :=
  MemberEntry.enteredPlacements inputs run L atSite loop found lookup counter caller here changed stable
    rules point edge formed store earlier entry ordinary empty

/-- The outer order and physical placements suffice at the actual guard. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : MemberEntry.BirthValues witness src start received run L)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    ∀ (i : Fin j) (parent : Strand SourcePt),
    (ms i.val).strand? st.id = some parent → parent ≠ st →
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) →
    b.store = (ms i.val).store →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x =
      some (parent.reached (Place.binding (homeIn inside g.act x) x))) →
    ∀ t ≤ i.val, b.entry = (ms t).store →
    (∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ p, b.place r.1 = some p →
      ∀ act name, p.root = .binding act name → b.store.root? p.root = none →
      ∃ x, p.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) →
      ∀ act name, base.root = .binding act name →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    let z := lower + k.index
    (∀ x v, (x,v) ∈ refs → b.store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes :=
  MemberEntry.placedHeader values inputs atSite loop found lookup caller counter

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof Kernel.SiteSteps Kernel.StateProof Kernel.MemberEntry

example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {prior : SValuation → Prop} {v : SValuation}
    {n : Counted} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    SiteRules source → ∀ (enter : SiteState source) (a : ArrivalAt (siteStateSetting source)),
    SitePoint row alive enter a prior v → CountedRange derive enter a h n lower upper →
    (∀ r ∈ enter.roots, ∀ d, a.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    let w := ({ v with place := (launchedAt a y n.root z).place } : SValuation).supply
          [(n.value, some (.owned (.int 64 false z)))]
    SitePoint row alive (header _ derive enter (alone h)).readMeasures (launchedAt a y n.root z)
      (FromLaunch enter a prior) w ∧ KeepsInputs enter v w ∧
      ∀ node ∈ enter.nodes, node ∈ (header _ derive enter (alone h)).readMeasures.nodes :=
  MemberEntry.indexedPointValue values atSite loop found lookup caller

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof Kernel.SiteSteps Kernel.StateProof Kernel.MemberEntry

example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    CountedRange derive (siteActs s acts) b h n lower upper →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := ({ u with place := (launchedAt b child n.root z).place } : SValuation).supply
          [(n.value, some (.owned (.int 64 false z)))]
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes :=
  MemberEntry.batchHeader (witness := witness) (run := run) L atSite loop found lookup caller

/-- A single guard cut supplies the range and fresh placements used at every index. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    ∀ (i : Fin j) (parent : Strand SourcePt),
    (ms i.val).strand? st.id = some parent → parent ≠ st →
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) →
    b.store = (ms i.val).store →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x =
      some (parent.reached (Place.binding (homeIn inside g.act x) x))) →
    ∀ t ≤ i.val, b.entry = (ms t).store →
    (∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ p, b.place r.1 = some p →
      ∀ act name, p.root = .binding act name → b.store.root? p.root = none →
      ∃ x, p.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) →
      ∀ act name, base.root = .binding act name →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    (∀ x v, (x,v) ∈ refs → b.store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.into c pt = .header e acts (alone h) ∧
    (∀ pi, posInfo fn site.first = some pi → n.root = loopBinder pi.stmt site.first) ∧
    (∀ lo hi saved owner, g.point.caller = some (.launch (some (lo,hi)) saved owner) →
      CountedRange derive (siteActs s acts) b h n lo hi) ∧
    (∀ child key, MemberLaunch (R.started src start received) env ms p j st g es cs q child key →
      FreshPlacement (siteActs s acts) b (.binding (child,0) n.root)) ∧
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := launchedValue u b child n z
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes :=
  MemberEntry.placedBatch (witness := witness) (run := run) L inputs atSite loop found lookup caller counter

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof

/-- The frame reads ordinary bindings through its actual owner, including
inside an atomic body. Keep all the names in a captured reference. -/
example {code : Started SiteCode} {env : Env} {m : Machine SourcePt} {g : Frame SourcePt}
    (history : Machine SourcePt → Ledger) (x : String)
    (plain : openingKey g.act (.binding g.act x) = false) :
    (siteLaunchStore code env m g history).root? (.binding g.act x) =
      (m.store.root? (.binding (homeIn g.point.inside g.act x) x)).map
        (Held.renamed (swapOwner g.act (homeIn g.point.inside g.act))) :=
  MemberEntry.siteBinding history x plain

/-- The physical activation remains live at launch for a present word,
for the starter frame and for its enclosing homes even after consumption. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) (history : Machine SourcePt → Ledger)
    (r : Root)
    (origin : ∀ act name, r = .binding act name →
      act = g.act ∨ act = homeIn g.point.inside g.act name ∨
      ((siteLaunchStore code env (ms j) g history).root? r).isSome = true) :
    (ms j).store.rootExists r = true :=
  MemberEntry.siteRootLive inputs run L history r origin

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof Kernel.SiteSteps Kernel.StateProof

/-- Transfer a guard word when the physical home still holds its read.
No other binding or strand has to be unchanged. -/
example {code : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {parent : Strand SourcePt} {before : Store} {x : String} {z : Int}
    (history : Machine SourcePt → Ledger) (plain : openingKey g.act (.binding g.act x) = false)
    (read : before.get? (parent.reached (Place.binding (homeIn g.point.inside g.act x) x)) =
      some (.owned (.int 64 false z)))
    (kept : m.store.root? (.binding (homeIn g.point.inside g.act x) x) =
      before.get? (parent.reached (Place.binding (homeIn g.point.inside g.act x) x))) :
    (siteLaunchStore code env m g history).get? (Place.binding g.act x) = some (.owned (.int 64 false z)) :=
  MemberEntry.launchWord history plain read kept

/-- Freshness at the launch store, whose binding names may differ from
the physical guard store. Only missing foreign bindings need a source. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) (history : Machine SourcePt → Ledger)
    {src : Source} {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {b : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    {h : HeaderInfo} (rules : SiteRules src) (point : SitePoint row alive s b prior v)
    (formed : h.formedIn s [] = true)
    (store : b.store = siteLaunchStore code env (ms j) g history)
    {t : Nat} (earlier : t ≤ j) (entry : b.entry = (ms t).store)
    (ordinary : ∀ r ∈ s.roots, s.formal? r.1 = none → ∀ d, b.place r.1 = some d →
      ∀ act name, d.root = .binding act name → b.store.root? d.root = none →
      act = g.act ∨ act = homeIn g.point.inside g.act name)
    (empty : ∀ r ∈ s.roots, ∀ d, s.formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) → ∀ act name, base.root = .binding act name →
      act ≠ g.act → act ≠ homeIn g.point.inside g.act name → b.store.root? base.root = none →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) :
    ∀ name, FreshPlacement s b (.binding (y,0) name) :=
  MemberEntry.launchFresh inputs run L history rules point formed store earlier entry ordinary empty

end LaunchRun

namespace LaunchRun
open Kernel Kernel.CallProof Kernel.SiteSteps Kernel.StateProof Kernel.MemberEntry

/-- Only the two guard words are compared across the interval to the launch. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    ∀ (i : Fin j) (parent : Strand SourcePt),
    (ms i.val).strand? st.id = some parent → parent ≠ st →
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) →
    ∀ history : Machine SourcePt → Ledger,
    b.store = siteLaunchStore (R.started src start received) env (ms j) g history →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x = some (Place.binding g.act x)) →
    (∀ x ∈ [n.root, hiddenName "upper" site.first],
      let place := Place.binding (homeIn inside g.act x) x
      (ms i.val).store.get? (parent.reached place) = (ms j).store.get? place) →
    ∀ t ≤ j, b.entry = (ms t).store →
    (∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ d, b.place r.1 = some d →
      ∀ act name, d.root = .binding act name → b.store.root? d.root = none →
      act = g.act ∨ act = homeIn g.point.inside g.act name) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) → ∀ act name, base.root = .binding act name →
      act ≠ g.act → act ≠ homeIn g.point.inside g.act name → b.store.root? base.root = none →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    (∀ x v, (x,v) ∈ refs → (ms i.val).store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.into c pt = .header e acts (alone h) ∧
    (∀ pi, posInfo fn site.first = some pi → n.root = loopBinder pi.stmt site.first) ∧
    (∀ lo hi saved owner, g.point.caller = some (.launch (some (lo,hi)) saved owner) →
      CountedRange derive (siteActs s acts) b h n lo hi) ∧
    (∀ child key, MemberLaunch (R.started src start received) env ms p j st g es cs q child key →
      FreshPlacement (siteActs s acts) b (.binding (child,0) n.root)) ∧
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := launchedValue u b child n z
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes :=
  MemberEntry.siteBatch (witness := witness) (run := run) L inputs atSite loop found lookup caller counter

/-- The parallel reading supplies the source of the inventory and window rows.
Only declaration shape and name uniqueness remain to be checked here. -/
example {R : Reader} {src : SourceProgram} {g : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel g src = .ok r) (same : R.code src = r.code)
    (plain : (siteInput (R.code src).base.source).StructsPlain)
    (names : ReadProgram.Laws.DistinctNames (siteInput (R.code src).base.source)) :
    SiteRules (R.code src).base.source :=
  SiteRules.ofParallel read same plain names

/-- Check the original table and every enclosing entrance separately. -/
example {prm : RowParams} {source : Source} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : SiteReads source prm bound) (listed : fn ∈ source.fns) (path : List SoloMember) :
    let c := siteSym prm source fn
    let atPoint := SiteSteps.siteAt c (siteDerivationFor source c)
    (∀ q p acts inv label, (q, Into.invariant p acts inv label) ∈ c.table →
      ∃ s, atPoint p = some s) →
    (∀ m, (m = entryOf fn ∨ ∃ a ∈ c.arrivals, a.1.2 = m) → ∃ s, atPoint (SPt.of m) = some s) →
    (∀ member ∈ path, SoloTable.Entrance fn.name c.order member) →
    SymCode.Ordered (soloCode prm source fn path) := by
  intro c atPoint invariants machine entrances
  exact SoloTable.solo_ordered prm source fn path
    (SiteSteps.siteOrdered reads listed invariants machine) entrances

/-- Only dependency positions are compared with the accepted program.
No equality of states or derivations is needed. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let c := siteSym (R.params src) (R.source src) fn
    (∀ x ∈ c.table, ∀ d ∈ x.2.deps, d ∈ c.table.map (·.1) ∧
      ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) →
    SymCode.Ordered c :=
  SiteSteps.acceptedOrder accepts read sites listed

/-- Each redirected statement follows the first in the original function.
Iterations need no extra entrance condition, even with withheld facts. -/
example {src : Source} (prm : RowParams) (f : SourceFn) (path : List SoloMember) (w : Withheld) :
    let c := siteSym prm src f
    SymCode.Ordered c →
    (∀ first here, SoloMember.statement first here ∈ path → first ≠ here →
      let p : SPt := { fn := f.name, pos := first }
      (∃ s, SiteSteps.siteAt c (siteDerivationFor src c) p = some s) ∧
      Relation.TransGen (fun a b : SPt => a ∈ (SymCode.into c b).incoming) p
        { fn := f.name, pos := here }) →
    SymCode.Ordered (withheldCode prm src f path w) :=
  MemberEntry.routedOrder prm src f path w

open Kernel.DescribeProof.Formed

/-- Different actions and measured clauses still give the same predecessor list. -/
example {σ τ : StateSetting} (f : SourceFn) (left right : SPos → Option LocalInvariant)
    (base : SPt) (label : String) (ps : List Passed)
    (same : ∀ p, Passed.invariant p ∈ ps → (left p).isSome = (right p).isSome)
    (p : SPt) (xs : List (Act σ)) (ys : List (Act τ)) :
    let a := passChain f left base label (p, xs) ps 0 []
    let b := passChain f right base label (p, ys) ps 0 []
    a.1.map (fun x => (x.1, x.2.deps)) = b.1.map (fun x => (x.1, x.2.deps)) ∧
      a.2.1.1 = b.2.1.1 ∧ a.2.2 = b.2.2 :=
  SiteSteps.passDependencies f left right base label ps same p xs ys

example {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let a := entryChain (σ := siteStateSetting (R.source src))
      ((siteStateParams (R.source src) (R.params src)).localInvariant fn) fn
    let b := entryChain (σ := R.setting src) ((R.stateParams src).localInvariant fn) fn
    a.1.map (fun x => (x.1, x.2.deps)) = b.1.map (fun x => (x.1, x.2.deps)) ∧
      a.2.1.1 = b.2.1.1 ∧ a.2.2 = b.2.2 :=
  SiteSteps.entryDependencies read sites listed (SiteSteps.entryPosition fn)

/-- The actual function entry walk supplies all local statement positions. -/
example (fn : SourceFn) (p : SPos) (mem : Passed.invariant p ∈ (entryWith fn).2) :
    ∃ t, (p, t) ∈ statementsOf fn :=
  SiteSteps.entryPosition fn p mem

/-- The continuation point precedes the same passed invariant points
even when the two readings use different call information. -/
example {σ τ : StateSetting} (f : SourceFn) (left right : SPos → Option LocalInvariant)
    (a : SymEdge σ) (b : SymEdge τ) (source : a.src = b.src) (ordinal : a.k = b.k)
    (passed : a.passed = b.passed) (call : a.call.isSome = b.call.isSome)
    (same : ∀ p, Passed.invariant p ∈ a.passed → (left p).isSome = (right p).isSome) :
    let x := chainOf f left a
    let y := chainOf f right b
    x.2.1.map (fun t => (t.1, t.2.deps)) = y.2.1.map (fun t => (t.1, t.2.deps)) ∧
      x.2.2.1.1 = y.2.2.1.1 ∧ x.2.2.2 = y.2.2.2 :=
  SiteSteps.chainDependencies f left right a b source ordinal passed call same

/-- Discharge the dependency test for every passed entry invariant and
the step into the first machine point in the actual two tables. -/
example {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let c := siteSym (R.params src) (R.source src) fn
    let a := entryChain (σ := siteStateSetting (R.source src))
      ((siteStateParams (R.source src) (R.params src)).localInvariant fn) fn
    ∀ x ∈ a.1 ++ [(SPt.of (entryOf fn), Into.step a.2.1.1 a.2.1.2)],
      x ∈ c.table ∧ ∀ d ∈ x.2.deps, d ∈ c.table.map (·.1) ∧
        ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps :=
  SiteSteps.entryTable read sites listed

/-- Exit points are ordered locally, including a return through a call.
The program comparison only concerns the preceding rows. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {σ : StateSetting} (c : SrcCode σ) (core : List (SPt × Into σ SPt)) (exits : List (SymEdge σ))
    (table : c.table = core ++ (exits.filterMap SymEdge.exitPoints).flatMap (·.1))
    (keys : (c.table.map (·.1)).Nodup) (order : c.order = topo c.table)
    (sources : ∀ e ∈ exits, SPt.of e.src ∈ core.map (·.1))
    (deps : ∀ x ∈ core, ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
      ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) :
    SymCode.Ordered c :=
  SiteSteps.orderWithExits accepts read c core exits table keys order sources deps

/-- Only the live edge, loop and join rows remain to compare. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    let c := siteSym prm source fn
    (∀ settled (core : List (SPt × Into (siteStateSetting source) SPt)),
      c.table = (buildFn prm sp source fn settled).table →
      c.table = core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      (∀ e ∈ liveEdges prm sp source fn, SPt.of e.dst ∈ core.map (·.1)) ∧
      ∀ x ∈ fnPointsOnEdges prm sp source fn ++
        ((fnLoops prm sp source fn).filterMap (fnHeaderPart prm sp source fn settled)).flatMap (·.1) ++
        (fnJoined prm sp source fn).map (·.1),
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) →
    SymCode.Ordered c :=
  SiteSteps.bodyOrder accepts read sites listed

/-- A live destination without a header survives predecessor deduplication. -/
example {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn) (later : e.dst ≠ entryOf fn)
    (plain : ∀ other ∈ liveEdges prm sp src fn, other.dst = e.dst → DescribeProof.Formed.headerOf other.passed = none) :
    SPt.of e.dst ∈ (fnJoined prm sp src fn).map (·.1.1) :=
  SiteSteps.liveJoin prm sp src fn live later plain

/-- Only loop arrivals need a header record. The destination determines
the header for all edges reaching it. -/
example {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    (settled : List (SPt × HeaderInfo)) {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn)
    (opened : ∀ q, entryLoop fn.body e.dst.pos e.dst.phase = some q →
      ∃ part, fnHeaderPart prm sp src fn settled q = some part) :
    e.dst = entryOf fn ∨ SPt.of e.dst ∈
      (((fnLoops prm sp src fn).filterMap (fnHeaderPart prm sp src fn settled)).flatMap (·.1) ++
        (fnJoined prm sp src fn).map (·.1)).map (·.1) :=
  SiteSteps.liveDestination prm sp src fn settled live opened

/-- Only loop records and internal dependencies are supplied. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    let c := siteSym prm source fn
    (∀ settled (core : List (SPt × Into (siteStateSetting source) SPt)),
      c.table = (buildFn prm sp source fn settled).table →
      c.table = core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      (∀ e ∈ liveEdges prm sp source fn, ∀ q, entryLoop fn.body e.dst.pos e.dst.phase = some q →
        ∃ part, fnHeaderPart prm sp source fn settled q = some part) ∧
      ∀ x ∈ fnPointsOnEdges prm sp source fn ++
        ((fnLoops prm sp source fn).filterMap (fnHeaderPart prm sp source fn settled)).flatMap (·.1) ++
        (fnJoined prm sp source fn).map (·.1),
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) →
    SymCode.Ordered c :=
  SiteSteps.liveOrder accepts read sites listed

/-- Even a back edge witnesses a reachable initial entrance. -/
example {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn) {q : SPos}
    (loop : entryLoop fn.body e.dst.pos e.dst.phase = some q) :
    ∃ first ∈ liveEdges prm sp src fn, entersOwn first q = true ∧
      DescribeProof.Formed.headerOf first.passed = some q :=
  SiteSteps.liveOwn prm sp src fn live loop

/-- Each reachable loop has a header record for every settlement. -/
example {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn) {q : SPos}
    (loop : entryLoop fn.body e.dst.pos e.dst.phase = some q) (settled : List (SPt × HeaderInfo)) :
    ∃ part, fnHeaderPart prm sp src fn settled q = some part :=
  SiteSteps.liveHeader prm sp src fn live loop settled

/-- Only internal dependencies are supplied. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    let c := siteSym prm source fn
    (∀ settled (core : List (SPt × Into (siteStateSetting source) SPt)),
      c.table = (buildFn prm sp source fn settled).table →
      c.table = core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      ∀ x ∈ fnPointsOnEdges prm sp source fn ++
        ((fnLoops prm sp source fn).filterMap (fnHeaderPart prm sp source fn settled)).flatMap (·.1) ++
        (fnJoined prm sp source fn).map (·.1),
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) →
    SymCode.Ordered c :=
  SiteSteps.internalOrder accepts read sites listed

/-- Reachable machine points occur before the exit rows, even for a back edge. -/
example {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {sig : EntrySig σ} (entry : sp.entry fn = some sig) (settled : List (SPt × HeaderInfo))
    (core : List (SPt × Into σ SPt))
    (table : (buildFn prm sp src fn settled).table =
      core ++ ((exitEdges prm sp src fn).filterMap SymEdge.exitPoints).flatMap (·.1))
    {pt : SourcePt} (seen : pt ∈ reachable (entryOf fn) (fnEdges prm sp src fn).2) :
    SPt.of pt ∈ core.map (·.1) :=
  SiteSteps.reachableKey prm sp src fn entry settled core table seen

/-- Call continuation dependencies are local even before comparing the two readings. -/
example {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {sig : EntrySig σ} (entry : sp.entry fn = some sig) (settled : List (SPt × HeaderInfo))
    (core : List (SPt × Into σ SPt))
    (table : (buildFn prm sp src fn settled).table =
      core ++ ((exitEdges prm sp src fn).filterMap SymEdge.exitPoints).flatMap (·.1))
    {x : SPt × Into σ SPt} (mem : x ∈ fnPointsOnEdges prm sp src fn)
    {p before info after} (call : x.2 = .continuation p before info after) :
    ∀ d ∈ x.2.deps, d ∈ core.map (·.1) :=
  SiteSteps.continuationKeys prm sp src fn entry settled core table mem call

/-- A matching live call suffices even if the invariant reads after the call differ. -/
example {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    ∀ (settled : List (SPt × HeaderInfo)) (core : List (SPt × Into (siteStateSetting source) SPt)),
      (buildFn prm sp source fn settled).table =
        core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      ∀ x ∈ fnPointsOnEdges prm sp source fn, ∀ p before info after,
        x.2 = .continuation p before info after →
        (∀ e ∈ liveEdges prm sp source fn, e.call.isSome = true → e.callPoint = x.1 →
          ∃ b ∈ liveEdges prm (R.stateParams src) source fn,
            b.src = e.src ∧ b.k = e.k ∧ b.call.isSome = true) →
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps :=
  SiteSteps.continuationTable read sites listed

/-- Transfer reachability using only non-exit edges at the listed source points. -/
example {σ τ : StateSetting} (prm : RowParams) (left : SourceStateParams σ) (right : SourceStateParams τ)
    (src : Source) (fn : SourceFn)
    (rows : ∀ pt ∈ fnPoints fn, ∀ a ∈ symEdgesOf prm left src fn pt, a.exit.isSome = false →
      ∃ b ∈ symEdgesOf prm right src fn pt, b.exit.isSome = false ∧
        b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome)
    {e : SymEdge σ} (live : e ∈ liveEdges prm left src fn) :
    ∃ b ∈ liveEdges prm right src fn,
      b.src = e.src ∧ b.dst = e.dst ∧ b.k = e.k ∧ b.call.isSome = e.call.isSome :=
  SiteSteps.liveTransfer prm left right src fn rows live

/-- Compare continuation dependencies from source rows before reachability filtering. -/
example {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    (∀ pt ∈ fnPoints fn, ∀ a ∈ symEdgesOf prm sp source fn pt, a.exit.isSome = false →
      ∃ b ∈ symEdgesOf prm (R.stateParams src) source fn pt, b.exit.isSome = false ∧
        b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome) →
    ∀ (settled : List (SPt × HeaderInfo)) (core : List (SPt × Into (siteStateSetting source) SPt)),
      (buildFn prm sp source fn settled).table =
        core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      ∀ x ∈ fnPointsOnEdges prm sp source fn, ∀ p before info after,
        x.2 = .continuation p before info after →
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps :=
  SiteSteps.continuationFromRows read sites listed

/-- Both guard alternatives and the counted update keep their actual destinations and passes. -/
example {σ τ : StateSetting} (prm : RowParams) (left : SourceStateParams σ) (right : SourceStateParams τ)
    (src : Source) (fn : SourceFn) {bound : List (String × Owned)}
    (reads : StateReading src prm right bound) (pt : SourcePt) {s : Tree}
    (atRow : stmtAt fn.body pt.pos = some s) (kind : s.stmt.prod = "for_stmt")
    (phase : pt.phase = 2 ∨ pt.phase = 3)
    {a : SymEdge σ} (mem : a ∈ symEdgesOf prm left src fn pt) :
    ∃ b ∈ symEdgesOf prm right src fn pt, b.exit.isSome = false ∧
      b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed :=
  SiteSteps.counterRows prm left right src fn reads pt atRow kind phase mem

/-- Loop entry, empty-body return, jumps and invariant rows use only source control. -/
example {σ τ : StateSetting} (prm : RowParams) (left : SourceStateParams σ) (right : SourceStateParams τ)
    (src : Source) (fn : SourceFn) (pt : SourcePt) {s : Tree}
    (atRow : stmtAt fn.body pt.pos = some s)
    (control : (s.stmt.prod = "loop_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∨
      ((s.stmt.prod = "break_stmt" ∨ s.stmt.prod = "continue_stmt") ∧ (pt.phase = 0 ∨ pt.phase = 13)) ∨
      (s.stmt.prod = "invariant_stmt" ∧ pt.phase = 0))
    {a : SymEdge σ} (mem : a ∈ symEdgesOf prm left src fn pt) :
    ∃ b ∈ symEdgesOf prm right src fn pt, b.exit.isSome = false ∧
      b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed :=
  SiteSteps.controlRows prm left right src fn pt atRow control mem

/-- At a point reached in the accepted reading there is an ordinary row edge. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {fn : SourceFn} (listed : fn ∈ (R.source src).fns) {pt : SourcePt}
    (named : pt.fn = fn.name) (caller : pt.caller = none)
    (seen : pt ∈ reachable (entryOf fn) (fnEdges (R.params src) (R.stateParams src) (R.source src) fn).2) :
    ∃ b, b ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn pt :=
  SiteSteps.acceptedRows accepts reads listed named caller seen

/-- Counted entry has the same destination even with different endpoint actions. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {fn : SourceFn} (listed : fn ∈ (R.source src).fns) {pt : SourcePt}
    (named : pt.fn = fn.name) (caller : pt.caller = none)
    (seen : pt ∈ reachable (entryOf fn) (fnEdges (R.params src) (R.stateParams src) (R.source src) fn).2)
    {s : Tree} (atRow : stmtAt fn.body pt.pos = some s) (kind : s.stmt.prod = "for_stmt")
    (phase : pt.phase = 0) {σ : StateSetting} (left : SourceStateParams σ)
    {a : SymEdge σ} (mem : a ∈ symEdgesOf (R.params src) left (R.source src) fn pt) :
    ∃ b ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn pt, b.exit.isSome = false ∧
      b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed :=
  SiteSteps.counterEntry accepts reads listed named caller seen atRow kind phase left mem

/-- The induction supplies an ordinary edge at every remaining row and handles loop control. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {fn : SourceFn} (listed : fn ∈ (R.source src).fns) {σ : StateSetting} (left : SourceStateParams σ) :
    let prm := R.params src
    let source := R.source src
    let right := R.stateParams src
    (∀ pt ∈ fnPoints fn, ∀ s, stmtAt fn.body pt.pos = some s →
      ¬ (s.stmt.prod = "for_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 2 ∨ pt.phase = 3)) →
      ¬ ((s.stmt.prod = "loop_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∨
        ((s.stmt.prod = "break_stmt" ∨ s.stmt.prod = "continue_stmt") ∧ (pt.phase = 0 ∨ pt.phase = 13)) ∨
        (s.stmt.prod = "invariant_stmt" ∧ pt.phase = 0)) →
      ∀ ordinary ∈ symEdgesOf prm right source fn pt,
      ∀ a ∈ symEdgesOf prm left source fn pt, a.exit.isSome = false →
        ∃ b ∈ symEdgesOf prm right source fn pt, b.exit.isSome = false ∧
          b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed) →
    ∀ e ∈ liveEdges prm left source fn, ∃ b ∈ liveEdges prm right source fn,
      b.src = e.src ∧ b.dst = e.dst ∧ b.k = e.k ∧ b.call.isSome = e.call.isSome ∧ b.passed = e.passed :=
  SiteSteps.acceptedTransfer accepts reads listed left

/-- Compare continuation dependencies from source rows outside loop control. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    let right := R.stateParams src
    (∀ pt ∈ fnPoints fn, ∀ s, stmtAt fn.body pt.pos = some s →
      ¬ (s.stmt.prod = "for_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 2 ∨ pt.phase = 3)) →
      ¬ ((s.stmt.prod = "loop_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∨
        ((s.stmt.prod = "break_stmt" ∨ s.stmt.prod = "continue_stmt") ∧ (pt.phase = 0 ∨ pt.phase = 13)) ∨
        (s.stmt.prod = "invariant_stmt" ∧ pt.phase = 0)) →
      ∀ ordinary ∈ symEdgesOf prm right source fn pt,
      ∀ a ∈ symEdgesOf prm sp source fn pt, a.exit.isSome = false →
        ∃ b ∈ symEdgesOf prm right source fn pt, b.exit.isSome = false ∧
          b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed) →
    ∀ (settled : List (SPt × HeaderInfo)) (core : List (SPt × Into (siteStateSetting source) SPt)),
      (buildFn prm sp source fn settled).table =
        core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      ∀ x ∈ fnPointsOnEdges prm sp source fn, ∀ p before info after,
        x.2 = .continuation p before info after →
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps :=
  SiteSteps.acceptedContinuation accepts read sites listed

/-- Compare the invariant walk after a reached header at the actual destination phase. -/
example {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns)
    {σ : StateSetting} (sp : SourceStateParams σ) {e : SymEdge σ}
    (live : e ∈ liveEdges (R.params src) sp (R.source src) fn) {q : SPos}
    (head : DescribeProof.Formed.headerOf e.passed = some q) :
    let source := R.source src
    let H : SPt := { fn := fn.name, pos := q, tag := "header" }
    let a := passChain (σ := siteStateSetting source) fn
      ((siteStateParams source (R.params src)).localInvariant fn) H "header" (H, []) (headerTail e.passed) 0 []
    let b := passChain (σ := R.setting src) fn
      ((R.stateParams src).localInvariant fn) H "header" (H, []) (bodyStart fn.body q e.dst.phase) 0 []
    a.1.map (fun t => (t.1, t.2.deps)) = b.1.map (fun t => (t.1, t.2.deps)) ∧
      a.2.1.1 = b.2.1.1 ∧ a.2.2 = b.2.2 :=
  SiteSteps.headerDependencies read sites listed sp live head

/-- Recover the guard turn and the whole batch from the strict predecessors. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    PrefixInduction.Before (R.started src start received) env (fun m => ¬ Race m.trace) (ms p) →
    ∀ history : Machine SourcePt → Ledger,
    b.store = siteLaunchStore (R.started src start received) env (ms j) g history →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x = some (Place.binding g.act x)) →
    ∀ t ≤ j, b.entry = (ms t).store →
    (∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ d, b.place r.1 = some d →
      ∀ act name, d.root = .binding act name → b.store.root? d.root = none →
      act = g.act ∨ act = homeIn g.point.inside g.act name) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) → ∀ act name, base.root = .binding act name →
      act ≠ g.act → act ≠ homeIn g.point.inside g.act name → b.store.root? base.root = none →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    ∃ i : Fin j, ∃ parent : Strand SourcePt,
    (ms i.val).strand? st.id = some parent ∧ parent ≠ st ∧
    stepBy (R.started src start received) env (ms i.val) st.id = some (ms (i.val+1)) ∧
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) ∧
    (∀ x v, (x,v) ∈ refs → (ms i.val).store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.into c pt = .header e acts (alone h) ∧
    (∀ pi, posInfo fn site.first = some pi → n.root = loopBinder pi.stmt site.first) ∧
    (∀ lo hi saved owner, g.point.caller = some (.launch (some (lo,hi)) saved owner) →
      CountedRange derive (siteActs s acts) b h n lo hi) ∧
    (∀ child key, MemberLaunch (R.started src start received) env ms p j st g es cs q child key →
      FreshPlacement (siteActs s acts) b (.binding (child,0) n.root)) ∧
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := launchedValue u b child n z
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes :=
  MemberEntry.siteBatchFromPast (witness := witness) (run := run) L inputs atSite loop found lookup caller counter

section
variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st)

include inputs run L atSite loop found lookup counter caller here changed stable

example : (ms (i.val + 1)).store = (ms i.val).store :=
  MemberEntry.guardStoreAt inputs run L atSite loop found lookup counter caller here changed stable

example (x : String) :
    let d := Place.binding (homeIn inside g.act x) x
    parent.reached d = d →
    (∀ l, i.val < l → l < j → ∀ ev ∈ stepEvents (ms l) (ms (l+1)), ev.writesOver d = false) →
    (ms i.val).store.get? (parent.reached d) = (ms j).store.get? d :=
  MemberEntry.guardUnchanged inputs run L atSite loop found lookup counter caller here changed stable x

example {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound) :
    let x := hiddenName "upper" site.first
    let d := Place.binding (homeIn inside g.act x) x
    (∀ l, i.val < l → l < j → ∀ ev ∈ stepEvents (ms l) (ms (l+1)), ev.writesOver d = false) →
    (ms j).store.get? d = some (.owned (.int 64 false hi)) :=
  MemberEntry.guardUpper inputs run L atSite loop found lookup counter caller here changed stable reads

example (own : st.id <+: (homeIn inside g.act n.root).1) :
    let d := Place.binding (homeIn inside g.act n.root) n.root
    (∀ l, i.val < l → l < j → ∀ ev ∈ stepEvents (ms l) (ms (l+1)), ev.writesOver d = false) →
    (ms j).store.get? d = some (.owned (.int 64 false lo)) :=
  MemberEntry.guardLower inputs run L atSite loop found lookup counter caller here changed stable own

example {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound)
    (quiet : ∀ x ∈ [n.root, hiddenName "upper" site.first], ∀ l, i.val < l → l < j →
      ∀ ev ∈ stepEvents (ms l) (ms (l+1)), ev.writesOver (Place.binding (homeIn inside g.act x) x) = false) :
    ∀ x ∈ [n.root, hiddenName "upper" site.first],
      let d := Place.binding (homeIn inside g.act x) x
      (ms i.val).store.get? (parent.reached d) = (ms j).store.get? d :=
  MemberEntry.guardEndpoints inputs run L atSite loop found lookup counter caller here changed stable reads quiet

example {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound) :
    ∀ x ∈ [n.root, hiddenName "upper" site.first],
      ∃ ev ∈ stepEvents (ms i.val) (ms (i.val+1)), ev.strand = st.id ∧
        ev.kind = .access {kind := .read, place := Place.binding (homeIn inside g.act x) x} :=
  MemberEntry.guardLogged inputs run L atSite loop found lookup counter caller here changed stable reads

example {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound)
    (free : ¬ Race (ms j).trace)
    (apart : ∀ a ∈ stepEvents (ms i.val) (ms (i.val+1)),
      ∀ b ∈ stepEvents (ms (i.val+1)) (ms j), directE a b = false) :
    ∀ x ∈ [n.root, hiddenName "upper" site.first],
      let d := Place.binding (homeIn inside g.act x) x
      (ms i.val).store.get? (parent.reached d) = (ms j).store.get? d :=
  MemberEntry.guardTraceEndpoints inputs run L atSite loop found lookup counter caller here changed stable
    reads free apart

example : ∀ ev ∈ stepEvents (ms (i.val+1)) (ms j), ev.kind ≠ .join st.id :=
  MemberEntry.guardNoJoin run L stable

example : ∀ ev ∈ stepEvents (ms (i.val+1)) (ms j), ev.strand ≠ st.id :=
  MemberEntry.guardOther run L stable

example : ∀ a ∈ stepEvents (ms i.val) (ms (i.val+1)),
    ∀ b ∈ stepEvents (ms (i.val+1)) (ms j), directE a b = false :=
  MemberEntry.guardApart inputs run L atSite loop found lookup counter caller here changed stable

example {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound)
    (free : ¬ Race (ms j).trace) :
    ∀ x ∈ [n.root, hiddenName "upper" site.first],
      let d := Place.binding (homeIn inside g.act x) x
      (ms i.val).store.get? (parent.reached d) = (ms j).store.get? d :=
  MemberEntry.stableEndpoints inputs run L atSite loop found lookup counter caller here changed stable
    reads free

end

example
    {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p i : Nat} {s : StrandId} {z : Strand SourcePt}
    (run : RunTo code env ms p) (le : i ≤ p) (look : (ms i).strand? s = some z)
    (act : ActId) (x : String)
    (moved : z.reached (Place.binding act x) ≠ Place.binding act x) :
    ∃ l < i, ∃ (parent : Strand SourcePt) (g : Frame SourcePt),
      ∃ entries cells next, ∃ (site : SourceSite) (fn : SourceFn),
      stepBy code env (ms l) parent.id = some (ms (l+1)) ∧
      AtSite code.code (ms l) parent g entries cells next ∧
      code.code.siteAt g.point = some site ∧ code.code.base.source.fn? site.fn = some fn ∧
      act = homeIn g.point.inside g.act x ∧
      (∃ cl ∈ cells, cl.cell = Place.binding act x) ∧
      (∃ u, (siteBindings code.code.base.source fn code.code.base.params).lookup x = some (.owned u)) ∧
      ∃ m ∈ site.solo, x ∉ declaredInside m fn ∧
        ∃ pos node name, (pos,node) ∈ m.statementNodes fn ∧
          name ∈ (MemberCtx.of code.code.base.params code.code.base.source fn site.outer m).mayCell node ∧
          (scopeAt fn pos).lookup name = some x :=
  MemberEntry.redirectCandidate run le look act x moved

example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p i : Nat} {s : StrandId} {z : Strand SourcePt} {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound)
    (run : RunTo code env ms p) (le : i ≤ p) (look : (ms i).strand? s = some z)
    (act : ActId) (label : String) (pos : SPos) :
    z.reached (Place.binding act (hiddenName label pos)) = Place.binding act (hiddenName label pos) :=
  MemberEntry.hiddenDirect reads run le look act label pos

example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p i : Nat} {s : StrandId} {z : Strand SourcePt} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (le : i ≤ p) (look : (ms i).strand? s = some z)
    (act : ActId) (x : String) (own : s <+: act.1) :
    z.reached (Place.binding act x) = Place.binding act x :=
  MemberEntry.localDirect inputs run le look act x own

end LaunchRun
