module

public import Whitefoot.OwnProofs.CallerShaped
public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.EntryAnchors
public import Whitefoot.OwnProofs.FrozenSteps
public import Whitefoot.OwnProofs.Narrowing
public import Whitefoot.OwnProofs.UpdateReturn

/-!
# The handles the entry's caller keeps [PROG-3, SHARE-1]

A reference the entry's caller lends into a frozen value may record no handle,
since the one it was formed through is in a binding the caller did not pass.
Where the entry's row writes no place at or above that handle, the run leaves
it where the start put it: a write to a binding of the entry's caller comes
from a row, from the return of a call or from the host, and each is under a
place the entry's row writes (`CallerWrites`). So the handle keeps the values
it leads to, and each of those keeps the ones it leads to in turn
(`LentKept`). `lentKept` has it at every machine of an agreed run and
`RowContext.lentKept` at every boundary of a row there.
-/

@[expose] public section


namespace Kernel
namespace EntryKeys

open ExitFacts Strands ControlSame Hold OpenStates
open CallScope (EntriesFrom)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)}

/-! ## A write in the storage of the entry's caller -/

/-- Writes at places a strand reads leave every frozen value. -/
theorem written_values {ps : List Place} {s t : Store} (wrote : HostPlaces.Written ps s t)
    (nf : ∀ p ∈ ps, p.root.isFrozen = false) : Anchors.ValuesKept s t :=
  .of_all fun x => wrote.same fun p hp _ root => by
    have := nf p hp
    rw [root] at this
    cases this

omit [Code C P] [DecidableEq Ty] in
theorem source_clear {start : EntryStart} {ws ps : List Place} {q : Place} {k : ObjId}
    (source : EntryAnchors.Source start ws q k)
    (under : ∀ p ∈ ps, ∃ w ∈ ws, w.covers p = true) :
    ∀ p ∈ ps, p.covers q = false := by
  intro p hp
  obtain ⟨w, hw, cover⟩ := under p hp
  exact Bool.eq_false_iff.mpr fun hit => by
    have free := source.free w hw
    rw [ov_covers_trans cover hit] at free
    cases free

/-- A callee can write its own bindings. Only the parts of its row
that reach caller storage need attribution to the original entry. -/
def CallerWrites (b : Body Ty) (start : EntryStart) (p : Place) : Prop :=
  ∀ y v, (y, v) ∈ start.caller → p.root = .binding ([], 0) y → ∃ w ∈ startWrites b start, w.covers p = true

omit [Code C P] [DecidableEq Ty] in
theorem CallerWrites.clear {b : Body Ty} {start : EntryStart} {p q : Place} {k : ObjId} (h : CallerWrites b start p)
    (src : EntryAnchors.Source start (startWrites b start) q k) : p.covers q = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  obtain ⟨y, v, member, root, _⟩ := src.caller
  obtain ⟨w, written, over⟩ := h y v member ((ov_covers_iff.mp hit).1.symm.trans root)
  exact Bool.false_ne_true ((src.free w written).symm.trans (ov_covers_trans over hit))

/-- Follow a write in caller storage through the actual waiting frames.
A frame's own bindings cannot include the reserved caller activation. -/
theorem caller_write {b : Body Ty} {frames : List (Frame P)}
    (entry : R.prog[0]? = some b) (reach : R.Reached m) (mem : st ∈ m.strands) :
    ∀ (rest : List (Frame P)) (top : Frame P) (holes : List Place) (n : Nat),
      (∀ g ∈ rest, g ∈ st.frames) → R.SuspendedAgree m frames holes top rest →
      StackBelow R m.store n (top :: rest) → ∀ (fa ja : Nat) (ba : Body Ty), R.nodeOf top.point = some (fa, ja) →
      R.prog[fa]? = some ba → ∀ q ∈ writeEntryPlaces m.store ba top.act,
      CallerWrites b (Code.entryStart R.code) q := by
  intro rest
  induction rest with
  | nil =>
    intro top _ n _ _ stack _ _ _ point body q selected _ _ _ _
    exact stack.first_write point body entry selected
  | cons g rest ih =>
    intro top holes n sub agrees stack fa ja ba point code q selected y v caller root
    obtain ⟨_, wait, _, tail⟩ := agrees
    obtain ⟨fn, j, body, _, step⟩ := WaitingWrites.waits_of reach wait
    have cover := (step.allows q ⟨fa, ba, by simp only [NodeMap.functionAt, point], code, selected⟩).1
    have other : ([], 0) ≠ g.act := by
      intro eq
      exact StackOrder.callerAct_apart reach mem (sub g List.mem_cons_self)
        ⟨eq.symm, fun empty => by rw [empty] at caller; cases caller⟩
    simp only [coverHeld, root, beq_eq_false_iff_ne.mpr other, Bool.false_or] at cover
    obtain ⟨p, part, over⟩ := List.any_eq_true.mp cover
    rw [StackBelow] at stack
    obtain ⟨w, hw, before⟩ := ih g (holes ++ top.dests) (R.order.rank top.act)
      (fun k hk => sub k (List.mem_cons_of_mem _ hk)) tail stack.2.2.2
      fn j body step.point step.body p part y v caller ((ov_covers_iff.mp over).1.symm.trans root)
    exact ⟨w, hw, ov_covers_trans before over⟩

/-- A place of the caller's storage the running frame may write is under one
the entry writes. -/
theorem stack_writes (d : RowContext C P Ty) {b : Body Ty} (entry : d.R.prog[0]? = some b) :
    ∀ q ∈ writeEntryPlaces d.m.store d.b d.f.act, CallerWrites b (Code.entryStart d.R.code) q := by
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  have stack := d.reached.stack d.running.2.1 d.running.2.2.1
  have agree := d.history.agree.2 d.running.2.1 d.strand d.st d.running.2.2.1
  rw [frames] at stack agree
  obtain ⟨_, waits⟩ := agree
  exact caller_write entry d.reached (List.mem_of_find?_eq_some d.running.2.2.1) rest d.f _ _
    (fun k hk => by rw [frames]; exact List.mem_cons_of_mem _ hk) waits stack
    d.fn d.j d.b d.point d.body

theorem stack_scope (d : RowContext C P Ty) {b : Body Ty} (entry : d.R.prog[0]? = some b) :
    CallScope.Within (CallerWrites b (Code.entryStart d.R.code)) d.b d.f.act d.m.store :=
  fun e mem write h saved q part => ⟨q, stack_writes d entry q (writeEntry_iff.mpr ⟨e, mem, write, h, saved, part⟩),
    ov_covers_refl q⟩

theorem row_source_clear (d : RowInput C P Ty) {b : Body Ty}
    (scope : CallScope.Within (CallerWrites b (Code.entryStart d.R.code)) d.b d.f.act d.m.store)
    (x : RowAccess d.toRowRun) (writes : x.access.writes = true)
    {a : Place} {i : ObjId} (src : EntryAnchors.Source (Code.entryStart d.R.code)
      (startWrites b (Code.entryStart d.R.code)) a i) : x.access.place.covers a = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  obtain ⟨y, v, caller, root, _⟩ := src.caller
  have atCaller := (ov_covers_iff.mp hit).1.symm.trans root
  have outside : ([], 0) ≠ d.f.act := by
    intro eq
    obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
    have top : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
    exact StackOrder.callerAct_apart d.runs (List.mem_of_find?_eq_some d.running.2.2.1) top
      ⟨eq.symm, fun empty => by rw [empty] at caller; cases caller⟩
  obtain ⟨e, mem, cat, q, sel, covers⟩ := d.toRowRun.write_cover (RowKept.access_mem x) writes
    ⟨_, y, atCaller, outside⟩
  obtain ⟨p, chosen, over⟩ := scope.entry mem cat sel
  have above := ov_covers_trans over covers
  obtain ⟨w, written, wp⟩ := chosen y v caller ((ov_covers_iff.mp above).1.symm.trans atCaller)
  have free := src.free w written
  rw [ov_covers_trans wp (ov_covers_trans above hit)] at free
  cases free

end EntryKeys

/-! ## The places of a call's results -/

namespace ReturnStep

open RowKept WaitingWrites WaitingKept UpdateReturn

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty} {g : Frame P} {fs : List (Frame P)}

/-- Each place the running frame saved has a source in its caller. -/
theorem dest_source (stack : d.st.frames = d.f :: g :: fs) {fi next : Nat} {b : Body Ty} {a : AState Ty}
    (point : d.R.nodeOf g.point = some (fi, next)) (body : d.R.prog[fi]? = some b)
    (state : d.R.stateAt fi next = some a)
    (entries : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true →
      ∃ v ts, d.m.store.root? (.binding g.act (entryName x)) = some v ∧ v.targets = some ts) {q : Place}
    (hq : q ∈ d.f.dests) : UpdateReturn.Source b g.act a.live (StateHeld.Opened d.R g) d.m.store q := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
  obtain ⟨_, _, fi', k, next', bg, nodeg, prev, sid, caller, site, post, events, entry, args, saved, pointg, edge, bodyg,
    atNodeg, called, runs, pointSite, act, res, kept, kind⟩ :=
    (d.reached.savedResults d.running.2.1 d.running.2.2.1 stack d.point d.body).2 i q hi
  rw [point] at pointg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pointg)
  rw [body] at bodyg
  obtain rfl := Option.some.inj bodyg
  rcases kind with ⟨as, ws, names, name, last, mem, _, rfl⟩ | ⟨p, as, ws, last, rfl, _⟩
  · exact .inr (.inl ⟨name, rfl, fun _ => d.reached.result_live body atNodeg edge last mem state⟩)
  · exact site_source called runs pointSite body atNodeg edge act res kept last state entries

/-- A result going to the entry caller's storage goes through an actual
write of the waiting frame. A result local to that frame cannot be in the
reserved caller activation. -/
theorem destination_write (stack : d.st.frames = d.f :: g :: fs)
    {b : Body Ty} (entry : d.R.prog[0]? = some b) {q : Place} (dest : q ∈ d.f.dests) :
    EntryKeys.CallerWrites b (Code.entryStart d.R.code) q := by
  have mem := List.mem_of_find?_eq_some d.running.2.2.1
  have below := d.reached.stack d.running.2.1 d.running.2.2.1
  rw [stack, StackBelow] at below
  have waits := (SharesKept.agrees_top d.history.agree d.running stack d.point d.body d.state).2
  simp only [SeqRun.SuspendedAgree, List.nil_append] at waits
  obtain ⟨⟨fn, j, caller, a, point, body, state, agree⟩, _, _, older⟩ := waits
  have src := dest_source stack point body state (fun _ _ param row => entry_reference agree param row) dest
  intro y v arg root
  rcases src with ⟨e, he, writes, z, hz, cover⟩ | ⟨x, localRoot, _⟩ | ⟨o, sharedRoot, _⟩
  · have attributed := EntryKeys.caller_write entry d.reached mem fs g _ _
      (fun k hk => by rw [stack]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
      older below.2.2.2 fn j caller point body z (WriteSource.entry_place he writes hz)
    obtain ⟨w, written, over⟩ := attributed y v arg ((ov_covers_iff.mp cover).1.symm.trans root)
    exact ⟨w, written, ov_covers_trans over cover⟩
  · have hg : g ∈ d.st.frames := by rw [stack]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact (StackOrder.callerAct_apart d.reached mem hg
      ⟨(Root.binding.inj (localRoot.symm.trans root)).1, fun empty => by rw [empty] at arg; cases arg⟩).elim
  · rw [root] at sharedRoot
    cases sharedRoot

end ReturnStep

/-! ## What the caller keeps -/

open Strands ControlSame Hold OpenStates
open EntryKeys (CallerWrites)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

omit [DecidableEq Ty] in
theorem SeqRun.lent_iff {o : ObjId} : R.lent o = true ↔
    ∃ b, R.prog[0]? = some b ∧
      HandleKept (Code.entryStart (P := P) R.code) (startWrites b (Code.entryStart (P := P) R.code)) o := by
  unfold SeqRun.lent Realized.lent lentObjects
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Each handle of the entry's caller that the entry's row spares is where the
start put it, and the value of each object such handles keep is the start's. -/
structure LentKept (R : SeqRun C P Ty) (s : Store) : Prop where
  handles : ∀ b, R.prog[0]? = some b → ∀ q k, EntryAnchors.Source (Code.entryStart (P := P) R.code)
    (startWrites b (Code.entryStart (P := P) R.code)) q k → s.get? q = some (.owned (.handle k))
  values : ∀ o, R.lent o = true → s.root? (.frozen o) = (Machine.start R.code : Machine P).store.root? (.frozen o)

/-- Store `t` keeps each such handle of store `s`. -/
def SparesLent (R : SeqRun C P Ty) (s t : Store) : Prop :=
  ∀ b, R.prog[0]? = some b → ∀ q k, EntryAnchors.Source (Code.entryStart (P := P) R.code)
    (startWrites b (Code.entryStart (P := P) R.code)) q k →
      s.get? q = some (.owned (.handle k)) → t.get? q = some (.owned (.handle k))

section Stores

variable {s t u : Store}

omit [DecidableEq Ty] in
/-- So the caller keeps a handle of each such object, and a handle in the value
of one names another. -/
theorem LentKept.lentIn (h : LentKept R s) : Anchors.LentIn R.lent s where
  alive o is := by
    obtain ⟨b, entry, kept⟩ := SeqRun.lent_iff.mp is
    clear is
    induction kept with
    | @caller x v path o mem at_ free =>
      exact ⟨_, Anchors.handle_in (h.handles b entry ⟨.binding ([], 0) x, path⟩ o ⟨⟨x, v, mem, rfl, at_⟩, free⟩)⟩
    | @frozen i z o prior obj kind mem _ =>
      have held := Machine.start_root?_of_holds (c := R.code) (P := P) (record := true) (.object obj)
      rw [kind] at held
      have here : s.root? (.frozen ([], i)) = some (.owned z.value) :=
        (h.values _ (SeqRun.lent_iff.mpr ⟨b, entry, prior⟩)).trans held
      exact ⟨⟨.frozen ([], i), []⟩, z.value, here, mem⟩
  closed := by
    rintro o is ⟨r, path⟩ x rfl ⟨v, get, mem⟩
    obtain ⟨b, entry, kept⟩ := SeqRun.lent_iff.mp is
    obtain ⟨w, root, at_⟩ := rel_get?_owned get
    have first := (h.values o is).symm.trans root
    rcases Machine.start_root?_some first with holds | ⟨_, _, _, no, _⟩
    · obtain ⟨i, z, rfl, obj, kind, eq⟩ := holds.objectRoot (k := .frozen) (o := o) rfl
      have same : w = z.value := Held.owned.inj eq
      exact SeqRun.lent_iff.mpr ⟨b, entry, .frozen kept obj kind (by rw [← same]; exact path_handles at_ mem)⟩
    · cases no

omit [DecidableEq Ty] in
theorem LentKept.start : LentKept R (Machine.start R.code : Machine P).store where
  handles b _ q k src := by
    obtain ⟨⟨x, v, mem, root, at_⟩, _⟩ := src
    obtain ⟨r, path⟩ := q
    obtain rfl : r = _ := root
    have at_ : v.at? path = some (.handle k) := at_
    have held := Machine.start_root?_of_holds (c := R.code) (P := P) (record := true) (.caller mem)
    cases path with
    | nil =>
      change some v = some (.handle k) at at_
      rw [Option.some.inj at_] at held
      exact held
    | cons i rest => simp only [Store.get?, held, at_, Option.map_some]
  values _ _ := rfl

omit [DecidableEq Ty] in
theorem LentKept.moved (h : LentKept R s) (kept : HandlesKept s t) (spares : SparesLent R s t) : LentKept R t where
  handles b entry q k src := spares b entry q k src (h.handles b entry q k src)
  values o is :=
    have ⟨p, held⟩ := h.lentIn.alive o is
    (kept p o held).trans (h.values o is)

omit [DecidableEq Ty] in
theorem SparesLent.trans (first : SparesLent R s t) (next : SparesLent R t u) : SparesLent R s u :=
  fun b entry q k src get => next b entry q k src (first b entry q k src get)

omit [DecidableEq Ty] in
theorem SparesLent.of_caller (same : ∀ x, CallerAct R ([], 0) → RootKept.Same (callerRoot x) s t) :
    SparesLent R s t := by
  intro b _ q k src get
  obtain ⟨x, v, mem, root, _⟩ := src.caller
  have kept : RootKept.Same q.root s t := by
    rw [root]
    exact same x ⟨rfl, fun empty => by rw [empty] at mem; cases mem⟩
  exact (StateProof.get?_of_same_root q kept).trans get

omit [DecidableEq Ty] in
theorem SparesLent.of_eq (same : t = s) : SparesLent R s t := by
  subst same
  exact fun _ _ _ _ _ get => get

omit [DecidableEq Ty] in
theorem SparesLent.written {ps : List Place} (wrote : HostPlaces.Written ps s t)
    (under : ∀ b, R.prog[0]? = some b → ∀ p ∈ ps, CallerWrites b (Code.entryStart (P := P) R.code) p) :
    SparesLent R s t := by
  intro b entry q k src get
  exact wrote.heads (fun p hp _ => (under b entry p hp).clear src) (Q := fun x => x = some (.owned (.handle k)))
    (fun same held => same.handle held) get

end Stores

/-! ## The steps -/

/-- A row leaves each such handle, at every boundary. -/
theorem RowContext.sparesLent (d : RowContext C P Ty) {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent}
    (cut : d.boundary pre u prior) : SparesLent d.R d.m.store u := by
  intro b entry q k src get
  refine d.toRowRun.boundary_invariant (Q := fun v => v.get? q = some (.owned (.handle k))) get (fun x before => ?_) cut
  rcases RowKept.edit_of_advance x.advance with same | ⟨writes, edit, _⟩
  · rw [← same]
    exact before
  · have clear := EntryKeys.row_source_clear d.toInput (EntryKeys.stack_scope d entry) x writes src
    exact (edit.head (by rw [clear]; exact Bool.false_ne_true)).handle before

/-- A place the running frame may write is none the caller keeps a handle at
or under. -/
theorem source_under (d : RowDone C P Ty) {live : List String} {p : Place}
    (src : UpdateReturn.Source d.b d.f.act live (StateHeld.Opened d.R d.f) d.m.store p) {b : Body Ty}
    (entry : d.R.prog[0]? = some b) : CallerWrites b (Code.entryStart d.R.code) p := by
  intro y v arg root
  rcases src with ⟨e, he, writes, z, hz, cover⟩ | ⟨x, own, _⟩ | ⟨o, state, _⟩
  · obtain ⟨w, written, over⟩ := EntryKeys.stack_writes d.toRowContext entry z (WriteSource.entry_place he writes hz) y v
      arg ((ov_covers_iff.mp cover).1.symm.trans root)
    exact ⟨w, written, ov_covers_trans over cover⟩
  · obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
    exact (StackOrder.callerAct_apart d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
      (by rw [stack]; exact List.mem_cons_self)
      ⟨(Root.binding.inj (own.symm.trans root)).1, fun empty => by rw [empty] at arg; cases arg⟩).elim
  · rw [root] at state
    cases state

/-- Nor is one a strand that waits for the host names. -/
theorem waiting_under (reach : R.Reached m) (run : R.AgreedRun m) {x : Strand P} (hx : x ∈ m.strands) {k : Nat}
    {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : x.mode = .host k dest writes next produced) {b : Body Ty} (entry : R.prog[0]? = some b) :
    ∀ p ∈ dest :: writes, CallerWrites b (Code.entryStart (P := P) R.code) p := by
  refine OtherRoots.waiting
    (Q := fun _ x => ∀ k dest writes next produced, x.mode = .host k dest writes next produced →
      ∀ p ∈ dest :: writes, CallerWrites b (Code.entryStart (P := P) R.code) p) ?_ ?_ ?_ reach run x hx
    ⟨_, _, _, _, _, mode⟩ k dest writes next produced mode
  · intro m m₁ s st f callers store evs name args dest writes next here now _ _ made _ k' dest' writes' next' p' eq
    have same : (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) =
        .host k' dest' writes' next' p' := eq
    cases same
    exact HostPlaces.with_call
      (Q := fun R _ _ _ _ => R.prog[0]? = some b →
        ∀ p ∈ dest :: writes, CallerWrites b (Code.entryStart (P := P) R.code) p)
      (fun d _ h entry _ hp => source_under d (h.source hp) entry) here now made.running made.frames made.row entry
  · intro _ _ _ _ _ _ _ _ _ old
    exact old
  · intro m m' x k d ws n _ _ _ _ mode old k' d' ws' n' p mode'
    cases (show (Mode.host k d ws n (some (R.env.inputs.hostOutcome x.origin k)) : Mode P) = .host k' d' ws' n' p
      from mode')
    exact old k d ws n none mode

section Rows

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {env : Env} {accs : List Access} {eff e : List Effect}

/-- A property of each completed row of the run holds of the running one's. -/
private theorem of_row {Q : SeqRun C P Ty → Machine P → Frame P → Strand P → Store → Control P → Prop}
    (use : ∀ d : RowDone C P Ty, d.st.frames = d.f :: callers → Q d.R d.m d.f d.st d.store d.ctl)
    (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u evs ctl) : Q R m f st u ctl := by
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := running_agrees run running stack
  obtain ⟨node, _, o, atNode, _, out⟩ := ExitOthers.row_node reach running res point body
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o, store := u, events := evs
      ctl, reached := reach, running, point, body, atNode, state
      out, result := res, agrees, shared := SeqRun.shares_of_running run.share running point body state
      history := run }
  exact use d stack

/-- So the caller keeps what it kept in the store a row leaves. -/
private theorem row_spares (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl) : SparesLent R m.store u :=
  of_row (Q := fun R m _ _ u _ => SparesLent R m.store u)
    (fun d _ => d.toRowContext.sparesLent d.finalBoundary) reach run running stack res

/-- A return writes in the caller's storage only what its frames' callers may. -/
private theorem return_spares {results : List Owned} {g : Frame P} {rest : List (Frame P)} (reach : R.Reached m)
    (run : R.AgreedRun m) (running : R.Running m s st f) (stack : st.frames = f :: g :: rest)
    (res : R.result m st f = .ok u evs (.ret results)) (S : Hold.RowRan R m st f (g :: rest) u (.ret results) M1)
    (hss : applyControl env M1 { st with frames := f :: g :: rest, steps := st.steps + 1 } f (g :: rest)
      (.ret results) accs eff = .next m₂ e) : SparesLent R u m₂.store := by
  have under : ∀ b, R.prog[0]? = some b → ∀ p ∈ f.dests, CallerWrites b (Code.entryStart (P := P) R.code) p :=
    of_row (Q := fun R _ f _ _ _ => ∀ b, R.prog[0]? = some b →
        ∀ p ∈ f.dests, CallerWrites b (Code.entryStart (P := P) R.code) p)
      (fun d stack b entry p hp => ReturnStep.destination_write (d := d) stack entry hp) reach run running stack res
  obtain ⟨n, wrote, rfl, _⟩ := applyControl_ret_cons hss
  have ended : SparesLent R u ((M1.emit st.id (activationEnd M1 f.act)).dropActivation f.act).store := by
    refine .of_caller fun x lent => ?_
    rw [Machine.dropActivation_store, Machine.emit_store, S.hM1]
    exact RootKept.dropActivation_same _ _ (ReturnPlaces.outer_binding reach S.hmem
      (by rw [S.hfr]; exact List.mem_cons_self) (.inr ⟨_, x, rfl, lent⟩))
  have written : HostPlaces.Written f.dests ((M1.emit st.id (activationEnd M1 f.act)).dropActivation f.act).store
      n.store := by
    refine HostPlaces.pairs_written _ wrote fun pv hpv => ?_
    split at hpv
    · obtain ⟨d, hd, eq⟩ := List.mem_map.mp (List.of_mem_zip hpv).1
      have here : ({ st with frames := f :: g :: rest, steps := st.steps + 1 } : Strand P).reached d = d :=
        Strand.reached_nil S.hred d
      rw [← eq, here]
      exact hd
    · simp at hpv
  rw [setStrand_store]
  exact ended.trans (.written written under)

/-- A row and its control leave each such handle. -/
private theorem control_spares (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl)
    (S : Hold.RowRan R m st f callers u ctl M1)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) : SparesLent R m.store m₂.store := by
  refine (row_spares reach run running stack res).trans ?_
  by_cases calls : ∃ name args waits d ws n, ctl = .host name args waits d ws n
  · obtain ⟨name, args, waits, d, ws, n, rfl⟩ := calls
    have wrote : HostPlaces.Written (d :: ws) u m₂.store := by
      rw [← S.hM1]
      exact HostPlaces.call_written hss S.hred
    exact .written wrote fun b entry => HostPlaces.with_call
      (Q := fun R _ _ _ _ => R.prog[0]? = some b →
        ∀ p ∈ d :: ws, CallerWrites b (Code.entryStart (P := P) R.code) p)
      (fun row _ h entry _ hp => source_under row (h.source hp) entry) reach run running stack res entry
  have noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n :=
    fun name args waits d ws n eq => calls ⟨name, args, waits, d, ws, n, eq⟩
  have own := dest_own (ctl := ctl) reach running res
  have quiet : (∀ r, ctl = .ret r → f.dests = []) → SparesLent R u m₂.store := fun none_ =>
    .of_caller fun x lent => ReturnPlaces.control_caller reach S hss own noHost lent
      fun r eq d hd => by rw [none_ r eq] at hd; cases hd
  by_cases returns : ∃ r, ctl = .ret r
  · obtain ⟨r, rfl⟩ := returns
    cases callers with
    | nil =>
      have bottom := (ReturnPlaces.callerFit reach run st S.hmem).bottom f (by rw [stack]; rfl)
      exact quiet fun _ _ => bottom
    | cons g rest => exact return_spares reach run running stack res S hss
  · exact quiet fun r eq => (returns ⟨r, eq⟩).elim

end Rows

/-- A step of a strand leaves each such handle. -/
theorem step_spares {m' : Machine P} {s : StrandId} (reach : R.Reached m) (run : R.AgreedRun m)
    (step : stepBy R.code R.env m s = some m') : SparesLent R m.store m'.store := by
  obtain ⟨m₂, e, hss, rfl⟩ := ConsumeKeeps.stepBy_commit step
  show SparesLent R m.store m₂.store
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have shape := shapes.2.2 st mem
  have framed : ∀ y ∈ m.strands, y.id = [] → y.frames ≠ [] :=
    fun y hy => (ReturnPlaces.callerFit reach run y hy).framed
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    refine .of_caller fun x lent => ReturnPlaces.pending_caller reach hend hs hp hss lent ?_
    by_cases root : s = []
    · exact .inl (framed st mem ((ExitOthers.strand_id hs).trans root))
    · exact .inr root
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, _, _⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          replace hss := reach.plain running hfr hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          exact control_spares reach run running hfr res
            (row_ran reach (hold_inv reach) running res hfr hM1s hM1t hM1c) hss
    · -- the waiting activation takes the results, and no strand that ends is the root context
      obtain ⟨_, _, _, _, _, _, _, _, results, joined⟩ := hjoin
      have waited := joining_done hend hs hcomp hexh hp hmode hss
      refine .of_caller fun x lent => joining_same hend hs hcomp hexh hp hmode shape.redirect ?_ ?_ hss
      · intro i hi y hy hyi d hd
        refine .other fun root => ?_
        have hsa : strandAt m.strands i = some y := by
          rw [← hyi]
          exact strand?_of_nodup shapes.1 hy
        rcases results with ⟨_, none_⟩ | ⟨name, i0, z, _, hids, hz, hres⟩
        · have hn := none_ i hi
          rw [hsa] at hn
          simp [hd] at hn
        · obtain rfl : i = i0 := by
            rw [hids] at hi
            exact List.mem_singleton.mp hi
          obtain rfl := Option.some.inj (hsa.symm.trans hz)
          rw [hres] at hd
          rw [← Option.some.inj hd] at root
          exact ReturnPlaces.outer_binding reach mem (by rw [hfr]; exact List.mem_cons_self)
            (.inr ⟨_, x, rfl, lent⟩) name root.symm
      · intro i hi n root
        have none_ : i = [] := (congrArg Prod.fst (Root.binding.inj root).1).symm
        obtain ⟨y, there, _⟩ := joined i hi
        obtain ⟨hy, named⟩ := strandAt_some there
        have all : ids.find? (fun i => match m.strand? i with | some x => !x.completed | none => false) = none := waited
        have one := List.find?_eq_none.mp all i hi
        have found : m.strand? i = some y := there
        simp only [found] at one
        exact framed y hy (named.trans none_) ((shapes.2.2 y hy).done (by simpa using one))
    · exact .of_eq (StackOrder.atomic_store hend hs hcomp hexh hp hmode hss)
    · exact .written (HostPlaces.resume_written hend hs hcomp hexh hp hmode shape.redirect hss)
        fun _ entry => waiting_under reach run mem hmode entry

/-- At every machine of an agreed run whose earlier machines have the source
facts the caller keeps what it kept. -/
theorem lentOnArrival (reach : R.ReachedWith (fun _ => True) m) (past : ∀ u, R.StrictlyBefore m u → R.Reached u)
    (run : R.AgreedRun m) : LentKept R m.store := by
  induction run with
  | start _ _ => exact .start
  | @step m m' src run step _ _ _ old =>
    have here : R.Reached m := past m ⟨reaches_of_agreed run, m', src, step, .refl _⟩
    have before : LentKept R m.store := old here.bare (by
      rintro u ⟨hu, v, src', next, rest⟩
      exact here.passed hu next rest)
    cases here.2.2.1.steps step with
    | shift sh =>
      exact before.moved (.of_all fun _ => sh.root fun _ _ _ e => nomatch e)
        (.of_caller fun x _ => ReturnPlaces.shift_caller here.2.2.1 sh x)
    | honest step => ?_
    cases src with
    | strand s => exact before.moved (FrozenSteps.handles_by here run step) (step_spares here run step)
    | host s =>
      obtain ⟨st, k, dest, writes, next, _, hs, mem, _, _, mode, _⟩ := HostCalls.produced_strands step
      have red := ((reached_inv1 here.1 here.2.2.1).1.2.2 st mem).redirect
      exact before.moved (FrozenSteps.handles_production here run step)
        (.written (HostPlaces.production_written step hs mode red) fun _ entry => waiting_under here run mem mode entry)
    | terminate =>
      obtain ⟨_, _, _, _, _, _, same, _⟩ := stepAt_terminate step
      rw [same]
      exact before

/-- The caller keeps what it kept at every machine of an agreed run. -/
theorem lentKept (reach : R.Reached m) (run : R.AgreedRun m) : LentKept R m.store := by
  refine lentOnArrival reach.bare ?_ run
  rintro u ⟨hu, v, src, step, rest⟩
  exact reach.passed hu step rest

/-- And in the store a row there leaves. -/
theorem row_lentKept {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
    {evs : List RowEvent} {ctl : Control P} (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl) : LentKept R u :=
  (lentKept reach run).moved (.of_all (RowEdit.frozen_root (SharesKept.row_frozen reach run running stack res)))
    (row_spares reach run running stack res)

/-- And at every boundary of a row there. -/
theorem RowContext.lentKept (d : RowContext C P Ty) {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent}
    (cut : d.boundary pre u prior) : LentKept d.R u := by
  refine (Kernel.lentKept d.reached d.history).moved (.of_all (RowEdit.frozen_root ?_)) (d.sparesLent cut)
  exact d.toRowRun.boundary_invariant (Q := fun v => v.frozenRoots = d.m.store.frozenRoots) rfl
    (fun x before => (RowEdit.advance_frozen x.advance).trans before) cut

end Kernel
