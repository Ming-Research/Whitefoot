module

public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Others.Parameters
public import Whitefoot.DescribeProof.Others.Roots

/-!
# Where the roots of a strand's state are placed (part L8, #2021)

At each machine of an execution, each root of the state at the point of a strand's
top frame is placed at the binding of its name in the activation the frame is read
in, at the state of an object the strand holds, or where a reference that the
activation was given points (`placed_at`). An atomic statement's root is in a state
only where the statement is open (`root_open`), so the strand holds its object there
(`open_held`); a reference parameter's referent is where the parameter pointed as the
activation began (`given`).

So the strand can read each root (`PlacedAt.readable`), no root lies in the state of an
object it does not hold, nor does what a parameter's referent was captured at
(`RootsSit.apart`), and a root placed at a binding of the activation, or where the store
holds a reference, is at the binding of its own name (`RootsSit.named`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code and the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.RootPlaces

open CallProof Home Others Parameters StrandLocal
open Arrivals (reading_record)
open AtomicPoints (root_open open_held act_own ending_strands)

/-! ## The roots a record has opened -/

/-- Each root an edge opens is an atomic statement's. -/
theorem edge_opens {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {fn : SourceFn}
    {p : SourcePt} {e : SymEdge σ} (edge : e ∈ symEdgesOf prm sp source fn p) :
    ∀ x ∈ e.opens, ∃ c y, x = Opening.openedAt c y := by
  by_cases first : Formed.prodAt fn.body p.pos = some "atomic_stmt" ∧ p.phase = 0
  · obtain ⟨kind, phase⟩ := first
    unfold Formed.prodAt at kind
    obtain ⟨s0, stands, kind⟩ := Option.map_eq_some_iff.1 kind
    obtain ⟨opens, _⟩ := Opening.atomic_opens stands phase kind e edge
    rw [opens]
    intro z hz
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hz
    exact ⟨_, t.1, rfl⟩
  · have none_ : e.opens = [] :=
      Opening.opens_closed (Opening.symEdges_shut _ _ _ (fun kind phase => first ⟨kind, phase⟩) e edge)
    rw [none_]
    intro z hz
    cases hz

/-- Each root listed is an atomic statement's. -/
def Named (opened : List (String × Place)) : Prop := ∀ e ∈ opened, ∃ c y, e.1 = (Opening.openedAt c y).1

theorem opened_named {t : Store} {act : ActId} : ∀ (pairs : List (String × String)) (opened : List (String × Place)),
    (∀ e ∈ pairs, ∃ c y, e = Opening.openedAt c y) → Named opened → Named (openedAfter t act pairs opened)
  | [], _, _, h => h
  | (r, x) :: rest, opened, all, h => by
    refine opened_named rest ((referredPlace t act x).toList.map (r, ·) ++ opened.filter (·.1 != r))
      (fun e he => all e (List.mem_cons_of_mem _ he)) fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · obtain ⟨q, _, rfl⟩ := List.mem_map.1 he
      obtain ⟨c, y, eq⟩ := all (r, x) List.mem_cons_self
      exact ⟨c, y, congrArg Prod.fst eq⟩
    · exact h e (List.mem_filter.1 he).1

section Records

variable {P : Type} [BEq P] [PointReading P] {joinOf : JoinMap P} {preds : P → List P}
  {opens : P → List (String × String)}

/-- Every record of a list has opened atomic statements' roots alone. -/
def AllNamed (w : ArrivalState P) : Prop := ∀ s act r, w.get (s, act) = some r → Named r.opened

theorem step_named (named : ∀ p, ∀ e ∈ opens p, ∃ c y, e = Opening.openedAt c y) {w : ArrivalState P} {m : Machine P}
    (h : AllNamed w) (a : StepArrival P) : AllNamed (arrivalStep joinOf preds opens w a m) := by
  intro s act r hr
  by_cases same : (s, act) = (a.strand, a.frame.readAct)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [step_get_self] at hr
    cases found : w.get (a.strand, a.frame.readAct) with
    | none =>
      rw [found] at hr
      obtain rfl := Option.some.inj hr
      exact fun e (h : e ∈ ([] : List (String × Place))) => by cases h
    | some r0 =>
      rw [found] at hr
      obtain rfl := Option.some.inj hr
      exact opened_named _ _ (named _) (h _ _ _ found)
  · rw [step_get_other w a m same] at hr
    exact h s act r hr

theorem into_named (named : ∀ p, ∀ e ∈ opens p, ∃ c y, e = Opening.openedAt c y) {m : Machine P} :
    ∀ (as : List (StepArrival P)) (w : ArrivalState P), AllNamed w → AllNamed (arrivalsInto joinOf preds opens w as m)
  | [], _, h => h
  | a :: as, w, h => into_named named as (arrivalStep joinOf preds opens w a m) (step_named named h a)

theorem all_named (named : ∀ p, ∀ e ∈ opens p, ∃ c y, e = Opening.openedAt c y) :
    ∀ (prior : List (Machine P)) (m : Machine P), ∀ w, recordsAt joinOf preds opens (m :: prior) = some w → AllNamed w
  | [], m, w, h => by
    rw [recordsAt_one] at h
    cases h
    exact into_named named _ _ fun _ _ _ h => by simp [ArrivalState.get] at h
  | m0 :: before, m, w, h => by
    obtain ⟨u, hu⟩ := recordsAt_some (joinOf := joinOf) (preds := preds) (opens := opens) before m0
    rw [recordsAt_cons hu] at h
    cases h
    exact into_named named _ _ (all_named named before m0 u hu)

end Records

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

theorem opens_named (reads : R.Reads src) (p : SourcePt) :
    ∀ e ∈ (R.symbolic src).opens p, ∃ c y, e = Opening.openedAt c y := by
  unfold SrcCode.opens
  cases found : (R.symbolic src).opened.lookup p with
  | none =>
    intro e he
    cases he
  | some ps =>
    have mem := Opening.mem_of_lookup found
    rw [Opening.symbolic_opened] at mem
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 mem
    rw [(Opening.part_opened R src reads hg).1] at h
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 h
    split at eq
    · cases eq
    · have eq := Option.some.inj eq
      have opens : e.opens = ps := congrArg Prod.snd eq
      obtain ⟨edge, _⟩ := Formed.live_at _ _ _ _ he
      rw [Option.getD_some, ← opens]
      exact edge_opens edge

theorem record_named (reads : R.Reads src) {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {act : ActId} {r : ArrivalRecord SourcePt} (record : recordOf R src (m :: prior) s act = some r) :
    Named r.opened := by
  obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
    (opens := (R.symbolic src).opens) prior m
  have there : R.recordsOf src (m :: prior) = some w := hw
  unfold recordOf at record
  rw [there, Option.bind_some] at record
  exact all_named (opens_named reads) prior m w hw s act r record

/-! ## A strand's state -/

theorem rooted {β : Type} : ∀ {l : List (String × β)} {x : String × β}, x ∈ l → ∃ v, l.lookup x.1 = some v
  | (k, v) :: l, x, mem => by
    rw [List.lookup_cons]
    split
    · exact ⟨v, rfl⟩
    · rename_i no
      rcases List.mem_cons.1 mem with rfl | mem
      · simp at no
      · exact rooted mem

variable {w : Witness R} {permits : HostPermits}

/-- `given` at any machine: the step that ends an execution keeps the strands. -/
theorem given_here {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src entryStart received) env (m :: prior))
    {y : Strand SourcePt} (mem : y ∈ m.strands) {g : Frame SourcePt} {rest : List (Frame SourcePt)}
    (sub : (g :: rest) <:+ y.frames) : Parameters.Offered R src m prior (w.realized src env entryStart received) y g rest := by
  by_cases live : m.ended = none
  · exact given prior m h ex live y mem g rest sub
  cases prior with
  | nil =>
    have start : m = Machine.start (R.started src entryStart received) := ex
    rw [start] at live
    exact absurd rfl live
  | cons m0 before =>
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    have old := mem
    rw [ending_strands step live0 live] at old
    rcases given before m0 (h.earlier ex (List.suffix_refl _)).toLandsAt earlier live0 y old g rest sub with
      ⟨r, record, facts, objects⟩ | wait
    · obtain ⟨r', record', entry⟩ := Parameters.record_kept m m0 before record
      exact .inl ⟨r', record', by rw [entry]; exact facts, by rw [entry]; exact objects⟩
    · exact Awaiting.next h ex mem old sub rfl wait (fun empty => (wait.due empty).elim)

/-- Where the reader places the roots of the top frame. Before its
first arrival the reader uses the current store and no openings. -/
structure PlacedAt (R : Reader) (src : SourceProgram) {C Ty : Type} [Code C SourcePt] [DecidableEq Ty]
    (Q : Realized C SourcePt Ty) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (holding : List ObjId) (f : Frame SourcePt) (rest : List (Frame SourcePt)) (t : Store) : Prop where
  own : f.readAct = f.act
  origin : f.readAct.1 = s
  entry : (R.reading src m prior s f).entry = t
  places : ∃ opened, (R.reading src m prior s f).place = placesAt t opened f.readAct referentBinding
  given : ∀ z p, PointsTo t f.readAct z p → Pointed Q holding f.readAct rest p
  roots : ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
    (R.reading src m prior s f).place x.1 = some p →
      p = rootPlace f.readAct x.1 ∨ (∃ o, o ∈ holding ∧ p = ⟨.state o, []⟩) ∨ ∃ z, PointsTo t f.readAct z p

theorem placed_at {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m) (covered : RunsCovered) {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env entryStart received m prior) {s : StrandId} {y : Strand SourcePt} (look : m.strand? s = some y)
    {f : Frame SourcePt} {rest : List (Frame SourcePt)} (frames : y.frames = f :: rest) :
    ∃ q, PlacedAt R src (w.realized src env entryStart received) m prior s y.holding f rest q := by
  have mem := List.mem_of_find?_eq_some look
  have top : f ∈ y.frames := by rw [frames]; exact List.mem_cons_self
  obtain ⟨own, point⟩ := at_home h look top
  have origin : f.act.1 = s := (act_own h so mem f top).trans (ExitOthers.strand_id look)
  rcases given_here h so.execution mem (g := f) (rest := rest)
      (by rw [frames]; exact List.suffix_refl _) with ⟨q, record, facts, _⟩ | wait
  rotate_left
  · have absent := wait.absent
    rw [origin] at absent
    rw [← own] at absent origin
    have read : (R.reading src m prior s f).entry = m.store ∧
        (R.reading src m prior s f).place = placesAt m.store [] f.readAct referentBinding := by
      unfold recordOf at absent
      unfold Reader.reading arrivalRead recordKey
      simp only [absent, Option.map_none, Option.getD_none, and_self]
    refine ⟨m.store, own, origin, read.1, ⟨[], read.2⟩, ?_, fun _ _ x _ p at_ => ?_⟩
    · rw [own]
      exact wait.points
    rw [read.2] at at_
    cases ref : referentBinding x.1 with
    | none =>
      simp only [placesAt, ref] at at_
      exact .inl (by rw [rootPlace_binding _ (constantOfRoot_own ref)]; exact (Option.some.inj at_).symm)
    | some z =>
      cases constant : constantOfRoot x.1 with
      | some _ =>
        simp only [placesAt, ref, constant] at at_
        exact .inl (Option.some.inj at_).symm
      | none =>
        simp only [placesAt, ref, constant, List.lookup_nil] at at_
        split at at_
        · exact .inl (by rw [rootPlace_binding _ constant]; exact (Option.some.inj at_).symm)
        · exact .inr (.inr ⟨z, referred_points at_⟩)
  rw [origin] at record
  rw [← own] at record facts origin
  obtain ⟨entry, place, _⟩ := reading_record record
  refine ⟨q.entry, own, origin, entry, ⟨_, place⟩, fun z p pts => (facts z p pts).1,
    fun state at' x xmem p at_ => ?_⟩
  rw [place] at at_
  unfold placesAt at at_
  cases ref : referentBinding x.1 with
  | none =>
    rw [ref] at at_
    exact .inl (by rw [rootPlace_binding _ (constantOfRoot_own ref)]; exact (Option.some.inj at_).symm)
  | some z =>
    rw [ref] at at_
    dsimp only at at_
    cases constant : constantOfRoot x.1 with
    | some _ =>
      rw [constant] at at_
      exact .inl (Option.some.inj at_).symm
    | none =>
    rw [constant] at at_
    dsimp only at at_
    rw [point] at at'
    have plain : ({ f.point with phase := f.point.sourcePhase, caller := none } : SourcePt).caller = none := rfl
    obtain ⟨fn, hf, named, s0, stands, _⟩ := Formed.point_edge h.accepts h.reads plain at'
    change f.point.fn = fn.name at named
    have found : (R.source src).fn? f.point.fn = some fn := by
      rw [named]
      exact Formed.found_fn h.reads hf
    obtain ⟨ver, has⟩ := rooted xmem
    rcases root_open R src h.accepts h.reads h.laws hf (pt := { f.point with phase := f.point.sourcePhase, caller := none })
        named plain at' has constant (by rw [ref]; exact fun no => by cases no) with
      ⟨a, param, eq⟩ | ⟨b, ⟨t, a, target, stands', _, targets, eq⟩, o⟩
    · obtain rfl : z = a := by
        rw [eq, referentBinding_referentName] at ref
        exact (Option.some.inj ref).symm
      cases opened : q.opened.lookup x.1 with
      | some _ =>
        exfalso
        obtain ⟨c, u, key⟩ := record_named h.reads record _ (Opening.mem_of_lookup opened)
        have key : x.1 = referentName (binderName u (c ++ [0])) := key
        rw [key, referentBinding_referentName] at ref
        exact RootTypes.param_binder h.reads hf param _ _ (Option.some.inj ref).symm
      | none =>
        have undeclared : declaredInBody z = false := by
          have := RootTypes.param_char h.reads hf param (c := '@') (by decide)
          simpa [declaredInBody] using this
        rw [opened, undeclared] at at_
        exact .inr (.inr ⟨z, referred_points at_⟩)
    · -- No launch here is a counted loop's, so the point is at its phase of the source's rows.
      have phase : f.point.sourcePhase = f.point.phase := by
        rcases (so.calls m List.mem_cons_self y mem f top).1 with plain | ⟨_, call⟩ | ⟨_, launch⟩
        · simp only [SourcePt.sourcePhase, plain]
        · simp only [SourcePt.sourcePhase, call]
        · simp only [SourcePt.sourcePhase, launch]
      have o : AtomicPoints.Open fn.body b f.point.pos f.point.sourcePhase := o
      rw [phase] at o
      obtain ⟨obj, q', holding, record', opened⟩ := open_held h covered so look frames found stands o stands' targets
      obtain rfl := Option.some.inj (record.symm.trans record')
      rw [show x.1 = (Opening.openedAt b a).1 from eq, opened] at at_
      exact .inr (.inl ⟨obj, holding, (Option.some.inj at_).symm⟩)

/-- Where the roots of the state at a strand's point are, of a frame that reads
in the activation `f.readAct`, its own or, of a member of an overlap site, its
caller's: at the binding of its own name there or, of a constant's root, at the
constant (`rootPlace`), or outside that activation; and
neither they nor what a parameter captured lie in the state of an object that
`holding` does not have. -/
structure RootsSit (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (holding : List ObjId) : Prop where
  roots : ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
    (R.reading src m prior s f).place x.1 = some p → p = rootPlace f.readAct x.1 ∨
      (∀ y, p.root ≠ .binding f.readAct y) ∧ ∀ o, p.root = .state o → o ∈ holding
  captures : ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots,
    ∀ d, state.formal? x.1 = some d → ∀ v, (R.reading src m prior s f).capture d = some v →
      ∀ p ∈ v.targets.getD [] ++ (v.base.map RunBase.toPlace).toList, ∀ o, p.root = .state o → o ∈ holding

/-- No root lies in the state of an object the strand does not hold. -/
theorem RootsSit.apart {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {holding : List ObjId} (sit : RootsSit R src m prior s f holding)
    {state : State (R.setting src)} (state_ : R.stateAt src (SPt.of f.point) = some state) {o : ObjId}
    (none_ : o ∉ holding) : storeRootApart state (R.reading src m prior s f) (.state o) = true := by
  unfold storeRootApart
  refine List.all_eq_true.2 fun ⟨x, ver⟩ mem => Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
  · refine Formed.option_all.2 fun p place => bne_iff_ne.2 fun root => none_ ?_
    rcases sit.roots state state_ (x, ver) mem p place with rfl | ⟨_, states⟩
    · unfold rootPlace at root
      split at root <;> cases root
    · exact states o root
  · exact Formed.option_all.2 fun d formal => Formed.option_all.2 fun v capture => List.all_eq_true.2 fun p mem' =>
      bne_iff_ne.2 fun root => none_ (sit.captures state state_ (x, ver) mem d formal v capture p mem' o root)

/-- A root placed at a binding of the activation read, or where the store holds
a reference, is at the binding of its own name, where the places outside that
activation hold no reference. -/
theorem RootsSit.named {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {holding : List ObjId} (sit : RootsSit R src m prior s f holding)
    {state : State (R.setting src)} (state_ : R.stateAt src (SPt.of f.point) = some state)
    (bare : ∀ x ∈ state.roots, ∀ p, (R.reading src m prior s f).place x.1 = some p →
      (∀ y, p.root ≠ .binding f.readAct y) → ∀ v, m.store.get? p = some v → v.targets.isNone = true) :
    ∀ x ∈ state.roots, ∀ p, (R.reading src m prior s f).place x.1 = some p →
      (∃ y, p.root = .binding f.readAct y) ∨ (∃ v, m.store.get? p = some v ∧ v.targets.isNone = false) →
      p = Place.binding f.readAct x.1 := by
  intro x mem p place either
  rcases sit.roots state state_ x mem p place with own | ⟨away, _⟩
  · cases constant : constantOfRoot x.1 with
    | none => rw [own, rootPlace_binding _ constant]
    | some c =>
      have at_ : p = ⟨.constant c, []⟩ := own.trans (rootPlace_of _ constant)
      have away : ∀ y, p.root ≠ .binding f.readAct y := fun y root => by
        rw [at_] at root
        cases root
      exfalso
      rcases either with ⟨y, root⟩ | ⟨v, get, refers⟩
      · exact away y root
      · rw [bare x mem p place away v get] at refers
        cases refers
  · exfalso
    rcases either with ⟨y, root⟩ | ⟨v, get, refers⟩
    · exact away y root
    · rw [bare x mem p place away v get] at refers
      cases refers

section Facts

variable {C Ty : Type} [Code C SourcePt] [DecidableEq Ty] {Q : Realized C SourcePt Ty} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {holding : List ObjId} {f : Frame SourcePt}
  {rest : List (Frame SourcePt)} {t : Store} {state : State (R.setting src)}

/-- The strand can read each root of its state. -/
theorem PlacedAt.readable (at_ : PlacedAt R src Q m prior s holding f rest t)
    (state_ : R.stateAt src (SPt.of f.point) = some state) :
    ∀ x ∈ state.roots, ∀ p, (R.reading src m prior s f).place x.1 = some p → Readable id s holding p.root := by
  intro x mem p place
  rcases at_.roots state state_ x mem p place with rfl | ⟨o, held, rfl⟩ | ⟨z, points⟩
  · unfold rootPlace
    split
    · exact True.intro
    · exact at_.origin
  · exact held
  · have pointed := (at_.given z p points)
    refine readable_of_accessible (ord := ActOrder.machine) at_.origin p.root pointed.reaches ?_
    cases root : p.root with
    | state o => exact (pointed.states o root).1
    | _ => exact True.intro

/-- The roots of a strand's state, and what its reference parameters' referents
were captured at, sit where `RootsSit` says. -/
theorem PlacedAt.sits (at_ : PlacedAt R src Q m prior s holding f rest t)
    (known : ∀ state, R.stateAt src (SPt.of f.point) = some state → FormsProof.FormalsNamed state)
    (plain : ∀ state, R.stateAt src (SPt.of f.point) = some state →
      ∀ x ∈ state.roots, constantOfRoot x.1 = none → ∀ y, referentBinding x.1 = some y →
        referentBinding y = none) :
    RootsSit R src m prior s f holding where
  roots := by
    intro state state_ x mem p place
    rcases at_.roots state state_ x mem p place with own | ⟨o, held, rfl⟩ | ⟨z, points⟩
    · exact .inl own
    · refine .inr ⟨fun _ no => (by cases no), fun o' root => ?_⟩
      cases root
      exact held
    · have pointed := (at_.given z p points)
      exact .inr ⟨pointed.away, fun o root => (pointed.states o root).1⟩
  captures := by
    intro state state_ x mem d formal v capture p mem' o root
    have own : referentBinding d.parameter = none := by
      have name := (known state state_).named formal
      refine plain state state_ x mem ?_ d.parameter ?_
      · rw [name]
        exact constantOfRoot_referentName _
      · rw [name, referentBinding_referentName]
    have entry := at_.entry
    obtain ⟨_, place⟩ := at_.places
    have bound : t.root? (.binding f.readAct d.parameter) = some v := by
      unfold ArrivalAt.capture at capture
      rw [entry, place] at capture
      simp only [placesAt, own, Option.bind_some] at capture
      exact capture
    have points : ∃ ts, v.targets = some ts ∧ (p ∈ ts ∨ v.basePlace = some p) := by
      cases v with
      | owned _ => simp [Held.targets, Held.base] at mem'
      | ref a _ => exact ⟨_, rfl, .inl (by simpa [Held.targets, Held.base] using mem')⟩
      | range b es _ =>
        refine ⟨_, rfl, ?_⟩
        rcases List.mem_append.1 mem' with mem' | mem'
        · exact .inl mem'
        · exact .inr (Option.mem_toList.1 mem')
    obtain ⟨ts, targets, at'⟩ := points
    exact ((at_.given d.parameter p ⟨v, ts, bound, targets, at'⟩).states o root).1

/-- Where the store holds something at the place of a root outside the
activation's own bindings, that is no reference. -/
theorem PlacedAt.bare {Q : Realized C SourcePt Ty} {st : Strand SourcePt} (at_ : PlacedAt R src Q m prior s holding f rest t)
    {now : Prop} {K : Machine SourcePt → Prop} (reach : Q.run.ReachedOver now K m)
    (run : RunningFrame Q.code Q.env m s st f) (frames : st.frames = f :: rest)
    (state_ : R.stateAt src (SPt.of f.point) = some state) :
    ∀ x ∈ state.roots, ∀ p, (R.reading src m prior s f).place x.1 = some p → (∀ y, p.root ≠ .binding f.readAct y) →
      ∀ v, m.store.get? p = some v → v.targets.isNone = true := by
  intro x mem p place away v get
  rcases at_.roots state state_ x mem p place with rfl | ⟨o, _, rfl⟩ | ⟨z, points⟩
  · cases constant : constantOfRoot x.1 with
    | none => exact absurd (by rw [rootPlace_binding _ constant] <;> rfl) (away x.1)
    | some c =>
      rw [rootPlace_of _ constant] at get
      rw [constant_owned (Realized.run_at.mp reach.2.2.1) get]
      rfl
  · rw [StackOrder.object_owned reach (k := .shared) (o := o) get]
    rfl
  · rw [pointed_owned reach (Realized.run_running.mpr run) frames (at_.given z p points) get]
    rfl

end Facts

/-- A root's binding is a source name or a binder's key, so no root but a constant's is
its referent's referent. -/
theorem binding_plain (h : StaticPremises w permits src env entryStart received) {pt : SourcePt} (plain : pt.caller = none)
    {state : State (R.setting src)} (state_ : R.stateAt src (SPt.of pt) = some state) :
    ∀ x ∈ state.roots, constantOfRoot x.1 = none → ∀ y, referentBinding x.1 = some y →
      referentBinding y = none := by
  intro x mem off y ref
  obtain ⟨fn, hf, named, _⟩ := Formed.point_edge h.accepts h.reads plain state_
  obtain ⟨ver, has⟩ := rooted mem
  rcases root_open R src h.accepts h.reads h.laws hf named plain state_ has off (by rw [ref]; exact fun no => by cases no) with
    ⟨a, param, eq⟩ | ⟨b, ⟨t, a, _, _, _, _, eq⟩, _⟩
  · obtain rfl : y = a := by
      rw [eq, referentBinding_referentName] at ref
      exact (Option.some.inj ref).symm
    cases bound : referentBinding y with
    | none => rfl
    | some z =>
      exfalso
      rcases AtomicPoints.referent_name bound with named | named
      · refine RootTypes.param_char h.reads hf param (c := '^') (by decide) ?_
        rw [named, referentName, String.toList_append]
        exact List.mem_append_right _ (by decide)
      · refine RootTypes.param_char h.reads hf param (c := '!') (by decide) ?_
        rw [named, constRootName_chars]
        simp
  · have key : x.1 = referentName (binderName a (b ++ [0])) := eq
    rw [key, referentBinding_referentName] at ref
    rw [← Option.some.inj ref]
    exact FormsProof.binder_own _ _

end DescribeProof.RootPlaces

end Kernel
