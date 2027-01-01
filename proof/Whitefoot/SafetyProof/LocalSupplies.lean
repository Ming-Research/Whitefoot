module

public import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
public import Whitefoot.ConcurrencyProof.ReplayKeep
public import Whitefoot.OwnProofs.Consequences
public import Whitefoot.OwnProofs.CountedRuns
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.SafetyProof.LaunchOrder
public import Whitefoot.SafetyProof.LocalRows
public import Whitefoot.SafetyProof.RowDeliveries

/-!
# What a realized execution supplies to the locality of its rows [PAR-1, SHARE-1]

`LocalRows.local_before` shows that each step to an endpoint names only places
its frame may name, from `LocalRows.Supplies`. Here these supplies come from
the strict predecessors of the endpoint: none has taken a permission and each
realizes the program, which gives the handles counted, the kinds of the objects
and the records of the references (`Kept`, `kept_of_realizes`). The routes of
frozen objects come from the entry's routes and the body's loans.

Four facts stay hypotheses, each about what a program does and not about what
a conclusion needs: which parameters an entry reads frozen objects through
(`EntryNamed`), where a member that runs in order binds a reference
(`MembersBind`), where the handle was from which a field step reads in a frozen
object (`FrozenFields`), and what a reference read in another activation's variable is
(`LocalRows.OuterReads`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel.LocalSupplies

open FrozenBorrow RowPlaces ReadyArrivalsProof PrefixInduction
open _root_.Kernel.InOrder.Numbering

/-! ## Places read -/

theorem get_root {s : Store} {p : Place} {h : Held} (get : s.get? p = some h) :
    ∃ v, s.root? p.root = some v := by
  cases found : s.root? p.root with
  | some v => exact ⟨v, rfl⟩
  | none =>
    unfold Store.get? at get
    rw [found] at get
    cases path : p.path <;> rw [path] at get <;> cases get

/-- A frozen value is never written. -/
private theorem written_frozen {b : Access} {s : Store} {hs : List ObjId} {o : ObjId} (ok : b.defined s hs = true)
    (kind : b.kind ≠ .read) (root : b.place.root = .frozen o) : False := by
  have admitted := (Bool.and_eq_true_iff.mp ok).2
  unfold Access.admitted at admitted
  rw [root] at admitted
  exact kind (beq_iff_eq.mp admitted)

/-- The frozen values a row reads were in the store before the row. -/
theorem frozen_read {P : Type} {r : StrandReach} {row : Row P} {s t : Store} {evs : List RowEvent} {ctl : Control P}
    (ran : execRow r row s [] = .ok t evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, ∀ o, a.place.root = .frozen o → ∃ v, s.root? (.frozen o) = some v := by
  intro a ha o root
  refine (execRow_induction r row s t evs ctl ran
    (fun u acc => u.root? (.frozen o) = s.root? (.frozen o) ∧
      ∀ a ∈ RowEvent.accesses acc, a.place.root = .frozen o → ∃ v, s.root? (.frozen o) = some v)
    ⟨rfl, fun _ no => by cases no⟩ ?_).2 a ha root
  intro row u acc b added next w _ move _ old
  obtain ⟨same, old⟩ := old
  have parts : ∀ x ∈ RowEvent.accesses (acc ++ added), x ∈ RowEvent.accesses acc ∨ x = b := by
    intro x hx
    rw [RowEvent.accesses_append, move.one_access] at hx
    exact (List.mem_append.mp hx).imp id List.mem_singleton.mp
  have apart : b.defined u r.writeHolding = true → b.kind ≠ .read →
      (w.root? (.frozen o) = u.root? (.frozen o) ∨ ∃ h, u.put b.place h = some w) →
      w.root? (.frozen o) = s.root? (.frozen o) ∧
        ∀ a ∈ RowEvent.accesses (acc ++ added), a.place.root = .frozen o → ∃ v, s.root? (.frozen o) = some v := by
    intro ok kind change
    have ne : Root.frozen o ≠ b.place.root := fun eq => written_frozen ok kind eq.symm
    refine ⟨?_, fun x hx is => ?_⟩
    · rcases change with eq | ⟨h, put⟩
      · exact eq.trans same
      · exact (ReplayKeep.put_root_other put ne).trans same
    · rcases parts x hx with before | eq
      · exact old x before is
      · rw [eq] at is
        exact absurd is.symm ne
  cases move with
  | read _ _ get =>
    refine ⟨same, fun x hx is => ?_⟩
    rcases parts x hx with before | eq
    · exact old x before is
    · rw [eq] at is
      obtain ⟨v, found⟩ := get_root get
      rw [is] at found
      exact ⟨v, same.symm.trans found⟩
  | consume is ok _ put => exact apart ok (by rw [is]; simp) (.inr ⟨_, put⟩)
  | write is ok put => exact apart ok (by rw [is]; simp) (.inr ⟨_, put⟩)
  | claim is ok _ _ put =>
    refine apart ok (by rw [is]; simp) ?_
    split at put
    · cases put
      exact .inl rfl
    · exact .inr ⟨_, put⟩

/-- Each place a guard's test reads is one of a root of the store. -/
theorem test_read {hs : List ObjId} {test : Test} {s : Store} {acc reads : List Access} {yes : Bool}
    (ran : evalTest hs test s acc = .ok (yes, reads)) (old : ∀ a ∈ acc, ∃ v, s.root? a.place.root = some v) :
    ∀ a ∈ reads, ∃ v, s.root? a.place.root = some v := by
  induction test generalizing acc with
  | read p k ih =>
    cases get : s.get? p with
    | none =>
      simp only [evalTest, get] at ran
      split at ran <;> first | contradiction | cases ran
    | some h =>
      simp only [evalTest, get] at ran
      split at ran
      · cases ran
      · refine ih _ ran fun a ha => ?_
        rcases List.mem_append.mp ha with ha | ha
        · exact old a ha
        · obtain rfl := List.mem_singleton.mp ha
          exact get_root get
      · cases ran
  | result b =>
    simp only [evalTest] at ran
    cases ran
    exact old
  | outside why =>
    simp only [evalTest] at ran
    cases ran

/-! ## What holds at a machine of a realized execution -/

/-- The objects a frame of a run begins a statement on. -/
private theorem captured {C P Ty : Type} [Code C P] {S : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {store : Store} {evs : List RowEvent} {o : ObjId} {h : Atomic} {next : P} (run : S.Running m s st f)
    (res : S.result m st f = .ok store evs (.atomicBegin o h next)) :
    beginCapture S.code m st = some (f, store, h.held o) := by
  obtain ⟨_, _, _, owed, mode, _, frames⟩ := run
  have ran : execRow st.reach (Code.rowAt S.code f.point f.act) m.store [] =
      .ok store evs (.atomicBegin o h next) := res
  unfold beginCapture
  rw [owed, mode, frames]
  simp only [ran]

section Kept

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {u z : Machine P}

/-- What a machine gives whose execution realizes the program and has taken no
permission: the run that reads it, the record of each reference, the kinds of
the objects, the handles counted, that an atomic statement begins on shared
objects, and that a frame whose row is read in its own activation binds
references there. -/
structure Kept (R : Realized C P Ty) (u : Machine P) : Prop where
  run : ∃ sizes, (InOrder.inOrder R sizes u).Reached (InOrder.project (ofExtra sizes) R.nodeOf u)
  logged : ExitHistory.Logged u.store u.trace
  registry : HandleMoves.Registry u
  resources : Resources u
  begun : ∀ (st : Strand P) (f : Frame P) callers store evs o h next, st ∈ u.strands → st.mode = .run →
    st.pending = [] → st.frames = f :: callers →
    execRow st.reach (Code.rowAt R.code f.point f.act) u.store [] = .ok store evs (.atomicBegin o h next) →
    ∀ i ∈ h.held o, HandleMoves.Shared u i
  binds : ∀ (st : Strand P) (f : Frame P) callers store evs ctl, st ∈ u.strands → st.mode = .run →
    st.pending = [] → st.frames = f :: callers →
    execRow st.reach (Code.rowAt R.code f.point f.act) u.store [] = .ok store evs ctl →
    f.readAct = f.act → ∀ r ts b, RowEvent.refBind r ts b ∈ evs → ∃ n, r = .binding f.act n

open InOrder in
/-- A machine whose execution took no permission and realizes the program has
these facts, from the premises of chapter 7 alone. -/
theorem kept_of_realizes (reach : Reaches R.code R.env (Machine.start R.code) u) (limit : NoneTaken u)
    (live : u.ended = none)
    (real : RealizesOn (UpTo R.code R.env u) (Crossed R.code R.env u) R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ∀ w, UpTo R.code R.env u w → NoneTaken w → ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf R.val w)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog)
    (types : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) : Kept R u := by
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach
  have h : InOrder.Ordered R sizes u := ordered_of_read path limit (relation_parts real).1 (relation_parts real).2.1
  have real' := h.realizes real (h.captures (relation_parts real).2.2)
  have holds' := h.answers holds
  have states : (inOrder R sizes u).StateContentsFit := fun w at_ =>
    (CountedRuns.states (R := inOrder R sizes u) real' holds' constants (h.keepsHandles keeps) (h.quietHosts bare)
      (h.exits exits) (h.starts starts) waiting (h.keepsHandleTypes types) plain w at_).1
  have all := fun w at_ => SeqRun.reached_of_realizes (R := inOrder R sizes u) real' holds' constants
    (h.keepsHandles keeps) (h.quietHosts bare) (h.exits exits) (h.starts starts) waiting states
    (h.keepsHandleTypes types) plain w at_
  obtain ⟨reached, _, _, counted⟩ := all _ h.here
  obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches h.here
  have past : CountSteps.EvidenceBefore (inOrder R sizes u) (InOrder.project (ofExtra sizes) R.nodeOf u) :=
    fun w _ _ start _ _ => ⟨(all w start).1, (all w start).2.2.1, h.keepsHandles keeps w, h.exits exits w,
      h.quietHosts bare w, h.starts starts w⟩
  have count := CountSteps.trailed plain trail (SeqRun.ReachedOver.arrived reached.bare) past
    (fun w _ _ _ _ _ => h.keepsHandleTypes types w) live
  have rows := ((relation_parts real).2.1 u (.inr ⟨trivial, rfl⟩)).1 limit
  have logged := ExitHistory.recordedAt reached
  refine ⟨⟨sizes, reached⟩, logged,
    ⟨fun k o v root => count.registry.state k o v root, fun o w mem => count.registry.registered o w mem,
      fun r v root => count.registry.plain r v root, fun o w mem => count.registry.bare o w mem⟩,
    ⟨fun e mem o has => ?_, fun o ob look alive => (counted o ob look alive).trans (held_view u o)⟩, ?_, ?_⟩
  · have pos : 0 < (storeHandles u.store).count o := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, mem, has⟩)
    have balance := count.balance o
    change u.outstanding o = (storeHandles u.store).count o + _ + _ + _ at balance
    have some_ : u.outstanding o ≠ 0 := by omega
    unfold Machine.outstanding at some_
    cases look : u.obj? o with
    | none => simp [look] at some_
    | some ob =>
      refine ⟨ob, rfl, ?_⟩
      cases alive : ob.live with
      | true => rfl
      | false =>
        have zero : ob.handles = 0 := h.here.owes.dead o ob look alive
        simp [look, zero] at some_
  · intro st f callers store evs o hd next mem mode idle frames ran i hi
    have running : RunningFrame R.code R.env u st.id st f :=
      ⟨reach, live, strand?_of_nodup (strandIds_nodup reach) mem, idle, mode, callers, frames⟩
    have atNode : R.nodeOf f.point ≠ none := by
      rcases (rows st.id st f callers running frames).2 with ⟨fn, j, point, _⟩ | ⟨_, _, _, ends⟩
      · rw [point]
        exact fun no => by cases no
      · rw [(MemberControl.handover ends).1] at ran
        cases ran
    obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames
      (h.speaks_at h.passed_last running frames atNode)
    have cap := captured runs (k.runs (last := u) ran)
    have there : strand Point.own (stack R.nodeOf) (boundary sizes) st ∈
        (InOrder.project (ofExtra sizes) R.nodeOf u).strands := List.mem_map.mpr ⟨st, mem, rfl⟩
    obtain ⟨t, listed, _⟩ := HandleTypes.begin_typed (h.keepsHandleTypes types _) reached.bare count.registry
      (fun _ _ _ a b => trail.once reached.1 _ _ _ a b) (count.typed _ rfl) there live (Ordered.calm_view u) cap hi
    exact HandleTypes.listed_kind trail i _ listed
  · intro st f callers store evs ctl mem mode idle frames ran own r ts b bound
    have running : RunningFrame R.code R.env u st.id st f :=
      ⟨reach, live, strand?_of_nodup (strandIds_nodup reach) mem, idle, mode, callers, frames⟩
    rcases (rows st.id st f callers running frames).2 with ⟨fn, j, point, _⟩ | ⟨_, _, _, ends⟩
    · obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames
        (h.speaks_at h.passed_last running frames (by rw [point]; exact fun no => by cases no))
      obtain ⟨n, is⟩ := SeqRun.refBinds_own reached.1 runs (k.node.trans point) (k.runs (last := u) ran) bound
      exact ⟨n, by rw [is, k.act, own]⟩
    · rw [(MemberControl.handover ends).1] at ran
      simp only [execRow, RowResult.ok.injEq] at ran
      rw [← ran.2.1] at bound
      cases bound

/-- So do all strict predecessors of an endpoint, which itself may have taken
the first permission. -/
theorem kept_before
    (past : Before R.code R.env (fun u => NoneTaken u ∧
      RealizesOn (UpTo R.code R.env u) (Crossed R.code R.env u) R.code R.env R.tc R.pr R.prog R.nodeOf R.val) z)
    (holds : Before R.code R.env (ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf R.val) z)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog)
    (types : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    Before R.code R.env (Kept R) z := by
  intro u v src reach step rest
  obtain ⟨none_, real⟩ := past u v src reach step rest
  refine kept_of_realizes reach none_ (running_of_stepAt step) real (fun w way _ => ?_) constants keeps bare
    exits starts waiting types plain
  rcases way with ⟨first, v', src', step', rest'⟩ | ⟨_, rfl⟩
  · exact holds w v' src' first step' (rest'.trans (.step _ _ _ src step rest))
  · exact holds w v src reach step rest

end Kept

/-! ## Routes -/

section Routes

variable {P : Type} {u : Machine P} {st : Strand P} {f : Frame P} {y : StrandId} {took : Place → Prop}
  {accesses : List Access}

/-- The reference in `r`, which a step takes, leads to a frozen object under
which the step reads. -/
def ReadsFrozen (u : Machine P) (r : Root) (took : Place → Prop) (accesses : List Access) : Prop :=
  ∃ h q a o, took ⟨r, []⟩ ∧ u.store.root? r = some h ∧ q ∈ h.places ∧ a ∈ accesses ∧ q.covers a.place = true ∧
    a.place.root = .frozen o

private theorem root_mem {s : Store} {r : Root} {v : Held} (h : s.root? r = some v) : (r, v) ∈ s.roots := by
  unfold Store.root? at h
  obtain ⟨e, found, val⟩ := Option.map_eq_some_iff.mp h
  have key : e.1 = r := by simpa using List.find?_some found
  rw [← key, ← val]
  exact List.mem_of_find?_eq_some found

/-- A binding local to a frame is one of an activation in the context of the
frame's strand. -/
theorem same_of_near (state : Ordinary.State u u) (mem : st ∈ u.strands) (top : f ∈ st.frames) {p : Place} {a : ActId}
    {n : String} (near : LocalTo [u.store] f.act [] p) (root : p.root = .binding a n) : Ordinary.Same u st.id a.1 := by
  have ok := (state.strands st mem).frames f top
  have own : Ordinary.Same u st.id f.act.1 := by
    rw [ok.act]
    exact ok.same
  rcases near a n root with eq | ⟨_, no, _⟩ | ⟨s, hs, name, h, found, t, ht, cov⟩
  · rw [eq]
    exact own
  · cases no
  · obtain rfl := List.mem_singleton.mp hs
    obtain ⟨act, name', is, near'⟩ := state.refs _ _ (root_mem found) t ht
    obtain ⟨rfl, _⟩ := Root.binding.inj is
    exact own.trans (near' a n ((ov_covers_iff.mp cov).1.symm.trans root))

/-- A route for each frozen object read through a reference, and the record of
that reference, give `RoutesKept`. -/
theorem routes_kept (resources : Resources u) (registry : HandleMoves.Registry u)
    (logged : ExitHistory.Logged u.store u.trace)
    (there : ∀ a ∈ accesses, ∀ o, a.place.root = .frozen o → ∃ v, u.store.root? (.frozen o) = some v)
    (keep : ∀ r h q a o i ts, took ⟨r, []⟩ → u.store.root? r = some h → q ∈ h.places → a ∈ accesses →
      q.covers a.place = true → a.place.root = .frozen o → lastBind u.trace r = some (i, ts, h.support) →
      (q ∈ ts ∨ q ∈ h.support.places) → Order.Keeps u y o) : RoutesKept u y took accesses := by
  intro r h q a o taken found hq ha cov root
  have refers : ∃ ts, h.targets = some ts := by
    cases h with
    | owned v =>
      simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors] at hq
    | ref p _ => exact ⟨_, rfl⟩
    | range _ es _ => exact ⟨_, rfl⟩
  obtain ⟨ts, targets⟩ := refers
  obtain ⟨i, _, last, _⟩ := logged r h ts found targets
  have at_ : q ∈ ts ∨ q ∈ h.support.places := by
    have parts := List.mem_append.mp hq
    rw [targets] at parts
    exact parts
  have kept := keep r h q a o i ts taken found hq ha cov root last at_
  obtain ⟨v, held⟩ := there a ha o root
  obtain ⟨ls, route⟩ := id kept
  obtain ⟨l, mem, is⟩ := route.path.chain.last
  have handle := (route.path.links l mem).1
  unfold Link.atStore at handle
  rw [is] at handle
  refine ⟨kept, resources.liveRoot (k := .frozen) handle fun ob look => ?_⟩
  obtain ⟨ob', look', kind⟩ := registry.state .frozen o v held
  rw [Option.some.inj (look.symm.trans look')]
  exact kind

end Routes

/-! ## The supplies -/

variable {Ty : Type} [DecidableEq Ty] {R : Realized (Started SiteCode) SourcePt Ty} {z : Machine SourcePt} {b : Body Ty}
  {σ : StateSetting} {sp : SourceStateParams σ} {bound : List (String × Owned)} {ty : SourceTyping}
  {table : TypeTable} {number : Ty → Nat} {valid : Ty → Prop} {decision : Ty}

/-- **The premise on the parameters an entry reads through.** Where a step reads
in a frozen object through a reference the entry received, the entry's row names
that reference parameter. `EntryRoutes` keeps the object's handle from the writes
of the entry only for a parameter the row names. -/
def EntryNamed (c : Started SiteCode) (env : Env) (z : Machine SourcePt) (b : Body Ty) : Prop :=
  ∀ (u : Machine SourcePt) (st : Strand SourcePt) (f : Frame SourcePt) (x : String) (h : Held),
    (x, h) ∈ (Code.entryStart (P := SourcePt) c).args →
    ((∃ evs ctl, RowTaken c env z u st f evs ctl ∧
        ReadsFrozen u (.binding (Code.entryStart (P := SourcePt) c).act x) (RowReaches.Took evs)
          (RowEvent.accesses evs)) ∨
      ∃ reads, TestTaken c env z u st f reads ∧
        ReadsFrozen u (.binding (Code.entryStart (P := SourcePt) c).act x) (ReadIn reads) reads) →
    (∃ t, (x, t, BindMode.ref) ∈ b.params) ∧ b.row.any (·.path.param == x) = true

/-- **The premise on where a member that runs in order binds a reference.** The
places of such a member are read in the activation that launches it, so what its
row realizes does not say where the member's own row binds. It binds in its own
activation or, in another one, a reference to places of that activation. -/
def MembersBind (c : Started SiteCode) (env : Env) (z : Machine SourcePt) : Prop :=
  ∀ u st f evs ctl, RowTaken c env z u st f evs ctl → f.readAct ≠ f.act → ∀ r ts b, RowEvent.refBind r ts b ∈ evs →
    ∃ a n, r = .binding a n ∧ (a = f.act ∨ ∀ q ∈ ts ++ b.places, localB [u.store] a [] q = true)

/-- **The premise on the handles field steps go on from.** A row or a guard's
test that reads in a frozen object from its handle read the handle before, from a
place that had it when the row started, or a route keeps the object. -/
structure FrozenFields (c : Started SiteCode) (env : Env) (z : Machine SourcePt) : Prop where
  row : ∀ u st f evs ctl, RowTaken c env z u st f evs ctl →
    FrozenSourced u st f (RowReaches.Took evs) (RowEvent.accesses evs)
  test : ∀ u st f reads, TestTaken c env z u st f reads → ∀ o h seen next, st.mode = .atomic o h seen next →
    FrozenSourced u { st with holding := h.held o } f (ReadIn reads) reads

/-- **What the strict predecessors of an endpoint supply to the locality of each
step to it.** -/
theorem supplies (agree : HandleTypeAgreement R.tc table number valid decision)
    (past : Before R.code R.env (fun u => NoneTaken u ∧
      RealizesOn (UpTo R.code R.env u) (Crossed R.code R.env u) R.code R.env R.tc R.pr R.prog R.nodeOf R.val) z)
    (kept : Before R.code R.env (Kept R) z) (body : R.prog[0]? = some b)
    (paths : EntryRoutes b (Code.entryStart (P := SourcePt) R.code)) (named : EntryNamed R.code R.env z b)
    (loans : BodyLoans R.code R.env z) (members : MembersBind R.code R.env z)
    (fields : FrozenFields R.code R.env z)
    (outer : LocalRows.OuterReads R.code R.env z) : LocalRows.Supplies R.code R.env z := by
  have entry : ∀ {u v : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt} {r : Root},
      Reaches R.code R.env (Machine.start R.code) u → stepAt R.code R.env u (.strand st.id) = some v → Kept R u →
      RowsStayLocalIn R.code R.env u → st ∈ u.strands → f ∈ st.frames → LocalTo [u.store] f.act [] ⟨r, []⟩ →
      (∀ x h, (x, h) ∈ (Code.entryStart (P := SourcePt) R.code).args →
        r = .binding (Code.entryStart (P := SourcePt) R.code).act x →
        (∃ t, (x, t, BindMode.ref) ∈ b.params) ∧ b.row.any (·.path.param == x) = true) →
      EntryKeeps R.code u st.id r := by
    intro u v st f r reach step k rows mem top near names x h arg is p at_ o root
    have state : Ordinary.State u u := Ordinary.stateAlong
      (Ordinary.advancesLocal (c := R.code) (siteCode_startArgsAreValues R.code.code) rows (running_of_stepAt step))
      ⟨reach, .refl _⟩
    obtain ⟨sizes, run⟩ := k.run
    exact paths.entryKeeps reach run body k.resources.stored (same_of_near state mem top near is) names x h arg is p
      at_ o root
  refine ⟨serialDeliveries agree past, ?_, ?_, ?_, ?_, ?_, fields.row, fields.test, outer⟩
  · intro u st f evs ctl row r ts b' bind
    by_cases own : f.readAct = f.act
    · obtain ⟨reach, v, step, rest⟩ := id row.taken
      obtain ⟨callers, frames⟩ := row.frames
      obtain ⟨store, ran⟩ := row.ran
      obtain ⟨n, is⟩ := (kept u v (.strand st.id) reach step rest).binds st f callers store evs ctl row.mem row.running
        row.idle frames ran own r ts b' bind
      exact ⟨f.act, n, is, .inl rfl⟩
    · exact members u st f evs ctl row own r ts b' bind
  · intro u st f evs ctl row n p o root get
    obtain ⟨reach, v, step, rest⟩ := id row.taken
    have k := kept u v (.strand st.id) reach step rest
    obtain ⟨w, found, path⟩ := rel_get?_owned (r := p.root) (path := p.path) get
    have has : o ∈ w.handles := path_handles path (List.mem_cons_self : o ∈ (Owned.handle o).handles)
    rcases k.registry.plain _ _ found with ⟨_, _, eq⟩ | ⟨k, _, eq⟩ | empty
    · rw [root] at eq
      cases eq
    · rw [root] at eq
      cases k <;> cases eq
    · have none_ : w.handles = [] := empty
      rw [none_] at has
      cases has
  · intro u st f evs o h next row i hi there
    obtain ⟨reach, v, step, rest⟩ := id row.taken
    have k := kept u v (.strand st.id) reach step rest
    obtain ⟨callers, frames⟩ := row.frames
    obtain ⟨store, ran⟩ := row.ran
    obtain ⟨p, get⟩ := there
    obtain ⟨ob, look, kind⟩ := k.begun st f callers store evs o h next row.mem row.running row.idle frames ran i hi
    exact k.resources.liveRoot (k := .shared) get fun ob' look' => by
      rw [Option.some.inj (look'.symm.trans look)]
      exact kind
  · intro u st f evs ctl row rows near
    obtain ⟨reach, v, step, rest⟩ := id row.taken
    have k := kept u v (.strand st.id) reach step rest
    obtain ⟨callers, frames⟩ := row.frames
    obtain ⟨store, ran⟩ := row.ran
    have top : f ∈ st.frames := by
      rw [frames]
      exact List.mem_cons_self
    refine routes_kept k.resources k.registry k.logged (frozen_read ran) ?_
    intro r h q a o i ts taken found hq ha cov root last at_
    have here : LocalTo [u.store] f.act [] ⟨r, []⟩ := by
      obtain ⟨e, he, is, _⟩ := id taken
      rw [← is]
      exact near e he
    refine loans.keeps (entry (st := st) reach step k rows row.mem top here fun x h' arg is => ?_) reach
      (.step _ _ _ (.strand st.id) step rest) last at_ ((ov_covers_iff.mp cov).1.symm.trans root)
      fun _ ⟨_, _, uses⟩ => (uses st f).1 evs ctl row taken ⟨a, ha, cov⟩
    subst is
    exact named u st f x h' arg (.inl ⟨evs, ctl, row, h, q, a, o, taken, found, hq, ha, cov, root⟩)
  · intro u st f reads test rows near
    obtain ⟨reach, v, step, rest⟩ := id test.taken
    have k := kept u v (.strand st.id) reach step rest
    obtain ⟨callers, frames⟩ := test.frames
    have top : f ∈ st.frames := by
      rw [frames]
      exact List.mem_cons_self
    refine routes_kept k.resources k.registry k.logged (fun a ha o root => ?_) ?_
    · obtain ⟨_, _, _, _, _, _, _, ran⟩ := test.evaluates
      obtain ⟨w, found⟩ := test_read ran (fun _ no => by cases no) a ha
      rw [root] at found
      exact ⟨w, found⟩
    intro r h q a o i ts taken found hq ha cov root last at_
    have here : LocalTo [u.store] f.act [] ⟨r, []⟩ := near _ taken
    refine loans.keeps (entry (st := st) reach step k rows test.mem top here fun x h' arg is => ?_) reach
      (.step _ _ _ (.strand st.id) step rest) last at_ ((ov_covers_iff.mp cov).1.symm.trans root)
      fun _ ⟨_, _, uses⟩ => (uses st f).2 reads test taken ⟨a, ha, cov⟩
    subst is
    exact named u st f x h' arg (.inr ⟨reads, test, h, q, a, o, taken, found, hq, ha, cov, root⟩)

/-- **Each step to an endpoint stays local, from its strict predecessors**:
none has taken a permission, and each realizes the program. The endpoint may be
the first machine with a taken permission. -/
theorem rows_before (program : LocalRows.Program R.code ty sp bound)
    (agree : HandleTypeAgreement R.tc table number valid decision)
    (past : Before R.code R.env (fun u => NoneTaken u ∧
      RealizesOn (UpTo R.code R.env u) (Crossed R.code R.env u) R.code R.env R.tc R.pr R.prog R.nodeOf R.val) z)
    (kept : Before R.code R.env (Kept R) z) (body : R.prog[0]? = some b)
    (paths : EntryRoutes b (Code.entryStart (P := SourcePt) R.code)) (named : EntryNamed R.code R.env z b)
    (loans : BodyLoans R.code R.env z) (members : MembersBind R.code R.env z)
    (fields : FrozenFields R.code R.env z)
    (outer : LocalRows.OuterReads R.code R.env z) (reach : Reaches R.code R.env (Machine.start R.code) z) :
    RowsStayLocalIn R.code R.env z :=
  LocalRows.local_before program (supplies agree past kept body paths named loans members fields outer)
    (fun u v src a b d => (past u v src a b d).1) reach

/-- **The race inputs at the first edge that may take a permission**, with the
locality of the rows shown from the machines before it. -/
theorem raceInputs {Q T : Type} [DecidableEq T] {J : Judges Q} {r : LaunchReading SourcePt Q T} {u : Machine SourcePt}
    {src : StepSource} (program : LocalRows.Program R.code ty sp bound)
    (choice : PermittedLaunches R.code R.env J r.views (Machine.start R.code))
    (views : ViewsHaveTheirMembers R.code.code J r.views)
    (names : ReaderNames R.code.code.base.params R.code.code.base.source) (plain : R.code.start.CallerPlain)
    (reach : Reaches R.code R.env (Machine.start R.code) u) (edge : stepAt R.code R.env u src = some z)
    (prior : Before R.code R.env (Prior R.code R.env J r) z)
    (cells : CellsStandIn R.code R.env r.views (launchDenotes r) z)
    (waits : WaitsInViewIn R.code J (viewsAt R.code r.views z) R.env z)
    (agree : HandleTypeAgreement R.tc table number valid decision)
    (real : Before R.code R.env (fun u =>
      RealizesOn (UpTo R.code R.env u) (Crossed R.code R.env u) R.code R.env R.tc R.pr R.prog R.nodeOf R.val) z)
    (kept : Before R.code R.env (Kept R) z) (body : R.prog[0]? = some b)
    (paths : EntryRoutes b (Code.entryStart (P := SourcePt) R.code)) (named : EntryNamed R.code R.env z b)
    (loans : BodyLoans R.code R.env z) (members : MembersBind R.code R.env z)
    (fields : FrozenFields R.code R.env z)
    (outer : LocalRows.OuterReads R.code R.env z) :
    JointInduction.RaceInputs R.code R.env J (viewsAt R.code r.views z)
      (denotesAt R.code R.env (launchDenotes r) z) z :=
  raceInputsAtEdge choice program.inputs.formed views names plain reach edge prior cells waits
    (rows_before program agree (fun u v s a b d => ⟨(prior u v s a b d).none, real u v s a b d⟩) kept body paths named
      loans members fields outer (reach.tail edge))

#print axioms kept_before
#print axioms rows_before
#print axioms raceInputs

end Kernel.LocalSupplies
