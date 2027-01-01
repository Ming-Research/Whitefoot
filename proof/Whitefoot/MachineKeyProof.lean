module

public import Whitefoot.MachineKey
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.OwnProofs.WalkOrder
public import Whitefoot.SourceRowsProof

/-!
# Reachable machines already have the functions their rows give

The running frame identifies an atomic statement until it takes effect.
A walk comes from object creation, a scope exit, a self-tail transfer or a
whole-statement start. When the last handle
ends, the machine uses the walk saved at creation for the pending release.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- What a row at this point and activation may install: the header `hdr` gives
its atomic statement, but for the objects beside its target, which the row reads,
and walks of which `V` holds. -/
def GivenControl (hdr : P → ActId → Atomic) (V : (Owned → List ObjId) → Prop) (pt : P) (act : ActId) :
    Control P → Prop
  | .atomicBegin _ h _ => h = { hdr pt act with beside := h.beside }
  | .create _ w _ _ _ => V w
  | .start _ _ _ _ walk => ∀ w, walk = some w → V w
  | .scopeExit _ rel _ | .tail _ _ rel => ∀ e ∈ rel, V e.2
  | _ => True

def RowsGive [Code C P] (c : C) (hdr : P → ActId → Atomic) (V : (Owned → List ObjId) → Prop) : Prop :=
  ∀ pt act, RowFinishes (GivenControl hdr V pt act) (Code.rowAt c pt act)

/-- The same where every walk is the one `W`. -/
def FixedControl (hdr : P → ActId → Atomic) (W : Owned → List ObjId) : P → ActId → Control P → Prop :=
  GivenControl hdr (· = W)

def RowsFixed [Code C P] (c : C) (hdr : P → ActId → Atomic) (W : Owned → List ObjId) : Prop :=
  RowsGive c hdr (· = W)

/-- The common-walk premise applies to each source of release functions in a
program, the release of a handle no binding takes among them. Other programs
may use different type walks. -/
structure RowParams.Walks (prm : RowParams) (src : Source) (W : Owned → List ObjId) : Prop where
  create : ∀ path k w, prm.callee src path = .object (.create k w) → w = W
  release : ∀ pt act gone, ∀ e ∈ prm.release pt act gone, e.2 = W
  remaining : ∀ pt act ended rel, prm.remaining pt act ended = some rel → ∀ e ∈ rel, e.2 = W
  resultRelease : ∀ pt f w, prm.resultRelease pt f = some w → w = W
  target : ∀ caller at_ t, prm.target caller at_ = some t → t.release = W
  displaced : ∀ pt act w, prm.displaced src pt act = some (.held w) → w = W
  discarded : ∀ pt g ws, prm.discarded pt g = some ws → ∀ w ∈ ws, w = W
  handleWalk : prm.handleWalk = W

theorem sourceRowOf_fixed {prm : RowParams} {src : Source} {W : Owned → List ObjId}
    (hw : prm.Walks src W) (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes (FixedControl (atomicHeaderBy info prm src) W pt act)
      (sourceRowOf prm src info pt act) := by
  apply (sourceRowWith_fromSource (fun q _ => q) prm src info pt act).mono
  intro ctl h
  cases ctl <;> try exact True.intro
  case atomicBegin => exact h.1
  case tail =>
    obtain ⟨_, _, _, q, gone, rfl⟩ := h
    exact hw.release q act gone
  case create =>
    obtain ⟨path, eq⟩ := h
    exact hw.create path _ _ eq
  case start =>
    obtain ⟨_, ⟨q, f, _, eq⟩ | ⟨caller, at_, t, _, given, _, eq⟩⟩ := h
    · intro w someWalk
      rw [eq] at someWalk
      split at someWalk
      · exact hw.resultRelease q f w someWalk
      · cases someWalk
    · intro w someWalk
      rw [eq] at someWalk
      split at someWalk
      · cases someWalk
        exact hw.target caller at_ t given
      · cases someWalk
  case scopeExit =>
    intro e he
    rcases h e he with ⟨q, gone, mem⟩ | ⟨q, eq⟩ | ⟨q, g, ws, eq, mem⟩ | ⟨q, ended, rest, eq, mem⟩ |
      ⟨caller, at_, t, given, eq⟩ | eq
    · exact hw.release q act gone e mem
    · exact hw.displaced q act _ eq
    · exact hw.discarded q g ws eq _ mem
    · exact hw.remaining q act ended rest eq e mem
    · exact eq.trans (hw.target caller at_ t given)
    · exact eq.trans hw.handleWalk

theorem sourceRowsFixed (c : SourceCodeK) {W : Owned → List ObjId}
    (hw : c.params.Walks c.source W) : RowsFixed c (atomicHeaderAt c.params c.source) W :=
  sourceRowOf_fixed hw posInfo

theorem memoRowsFixed (c : SourceCode) {W : Owned → List ObjId}
    (hw : c.params.Walks c.source W) : RowsFixed c (atomicHeaderBy c.memo.info c.params c.source) W :=
  sourceRowOf_fixed hw c.memo.info

/-- The header of the atomic statement at a point of a code with sites: the
source's, with the names of the member the point is of. -/
def SiteCode.headerAt (c : SiteCode) (pt : SourcePt) (act : ActId) : Atomic :=
  match pt.caller with
  | some (.member w) =>
    w.atomic act (atomicHeaderAt c.marking.base.params c.marking.base.source { pt with caller := none } act)
  | _ => atomicHeaderAt c.base.params c.base.source pt act

/-- Outside a member it is the source's own. -/
theorem SiteCode.headerAt_source (c : SiteCode) {pt : SourcePt} (none : ∀ w, pt.caller ≠ some (.member w))
    (act : ActId) : c.headerAt pt act = atomicHeaderAt c.base.params c.base.source pt act := by
  unfold SiteCode.headerAt
  split
  · rename_i w role
    exact absurd role (none w)
  · rfl

/-- The launch of a site, a member's call and its return carry no function: a
code with sites takes each from its source's rows, a member from those of
`SiteCode.marking`. -/
theorem SiteCode.rowsGive_of (c : SiteCode) {V : (Owned → List ObjId) → Prop}
    (source : ∀ q act, RowFinishes (GivenControl (atomicHeaderAt c.base.params c.base.source) V q act)
      (sourceRowOf c.base.params c.base.source posInfo q act))
    (marking : ∀ q act, RowFinishes (GivenControl (atomicHeaderAt c.marking.base.params c.marking.base.source) V q act)
      (sourceRowOf c.marking.base.params c.marking.base.source posInfo q act))
    (release : ∀ p act gone, ∀ e ∈ c.base.params.release p act gone, V e.2) : RowsGive c c.headerAt V := by
  intro pt act
  have plain : ∀ q, RowFinishes (GivenControl (atomicHeaderAt c.base.params c.base.source) V q act)
      (c.plainRow q act) := fun q =>
    c.plainRow_finishes q act (source q act) (fun _ => True.intro)
      fun _ _ _ owed e he => by
        obtain ⟨p, gone, mem⟩ := owed e he
        exact release p act gone e mem
  have marked : ∀ q, RowFinishes (GivenControl (atomicHeaderAt c.marking.base.params c.marking.base.source) V q act)
      (c.marking.plainRow q act) := fun q =>
    c.marking.plainRow_finishes q act (marking q act) (fun _ => True.intro)
      fun _ _ _ owed e he => by
        obtain ⟨p, gone, mem⟩ := owed e he
        exact release p act gone e mem
  have outside : (∀ w, pt.caller ≠ some (.member w)) → ∀ ctl : Control SourcePt,
      GivenControl (atomicHeaderAt c.base.params c.base.source) V pt act ctl →
        GivenControl c.headerAt V pt act ctl := by
    intro none ctl h
    cases ctl with
    | atomicBegin _ header _ =>
      show header = { c.headerAt pt act with beside := header.beside }
      rw [c.headerAt_source none]
      exact h
    | _ => exact h
  by_cases member : ∃ w, pt.caller = some (.member w)
  · obtain ⟨w, role⟩ := member
    refine c.rowAt_cases pt act (fun s _ => ?_) ?_ (fun none => ?_) (.finish _ True.intro)
      (fun w => w.handBack_finishes act True.intro)
      (fun _ call _ _ => ?_) fun w' role' _ => ?_
    · unfold siteRow
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ True.intro
        | exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
        | split
    · unfold sourceRowOf sourceRowWith
      rw [role]
      exact .outside _
    · rw [role] at none
      cases none
    · rw [role] at call
      cases call
    · rw [role] at role'
      cases role'
      refine w.row_finishes act (fun ctl h => ?_) (marked _)
      cases ctl with
      | atomicBegin _ header _ =>
        have h : header = { atomicHeaderAt c.marking.base.params c.marking.base.source { pt with caller := .none } act
                            with beside := header.beside } := h
        show w.atomic act header = { c.headerAt pt act with beside := header.beside }
        unfold SiteCode.headerAt
        rw [role]
        exact congrArg (w.atomic act) h
      | scopeExit _ rel _ =>
        intro e he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact h x (List.mem_filter.mp hx).1
      | tail _ _ rel =>
        intro e he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact h x hx
      | _ => exact h
  · have none : ∀ w, pt.caller ≠ some (.member w) := fun w role => member ⟨w, role⟩
    refine c.rowAt_cases pt act (fun s _ => ?_) ((source pt act).mono (outside none))
      (fun _ => (plain pt).mono (outside none)) (.finish _ True.intro)
      (fun w => w.handBack_finishes act True.intro)
      (fun _ _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => True.intro)
      fun w role _ => absurd role (none w)
    unfold siteRow
    dsimp only
    repeat' first
      | exact .outside _
      | exact .finish _ True.intro
      | exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
      | split

theorem siteRowsFixed (c : SiteCode) {W : Owned → List ObjId} (hw : c.base.params.Walks c.base.source W) :
    RowsFixed c c.headerAt W := by
  have walks : c.marking.base.params.Walks c.marking.base.source W := by
    refine ⟨hw.create, hw.release, hw.remaining, hw.resultRelease, hw.target, fun pt act w eq => ?_, hw.discarded,
      hw.handleWalk⟩
    have eq : (if c.marks pt.fn pt.pos then some TargetValue.vacant else c.base.params.displaced c.base.source pt act) =
        some (.held w) := eq
    split at eq
    · cases eq
    · exact hw.displaced pt act w eq
  exact c.rowsGive_of (sourceRowOf_fixed hw posInfo) (sourceRowOf_fixed walks posInfo) hw.release

namespace MachineKey

open WalkOrder

variable {hdr : P → ActId → Atomic} {W : Owned → List ObjId} {V : (Owned → List ObjId) → Prop}
  {a m n : Machine P} {s : StrandId} {ps : List Pending}

def Header (hdr : P → ActId → Atomic) (fs : List (Frame P)) : Mode P → Prop
  | .atomic _ h _ _ => ∃ f rest, fs = f :: rest ∧ h = { hdr f.point f.act with beside := h.beside }
  | _ => True

def Queue (V : (Owned → List ObjId) → Prop) (ps : List Pending) : Prop :=
  ∀ p w, Pending.release p w ∈ ps → V w

def ResultWalk (V : (Owned → List ObjId) → Prop) (walk : Option (Owned → List ObjId)) : Prop :=
  ∀ w, walk = some w → V w

/-- Each header of a waiting strand is the one `hdr` gives its frame, but for
the objects beside its target, and `V` holds of each release walk the machine keeps. -/
structure Fixed (hdr : P → ActId → Atomic) (V : (Owned → List ObjId) → Prop)
    (m : Machine P) : Prop where
  walks : ∀ e ∈ m.walks, V e.2
  headers : ∀ x ∈ m.strands, Header hdr x.frames x.mode
  queues : ∀ x ∈ m.strands, Queue V x.pending
  resultWalks : ∀ x ∈ m.strands, ResultWalk V x.resultRelease

private theorem map_fixed {α : Type} {xs : List α} {f : α → α}
    (h : ∀ a ∈ xs, f a = a) : xs.map f = xs :=
  (List.map_congr_left (g := id) h).trans (List.map_id _)

/-- During a call guard the active frame can be arbitrarily far
from the statement. Its saved stack still determines the header. -/
def Saved (hdr : P → ActId → Atomic) (m : Machine P) : Prop :=
  ∀ x ∈ m.strands, ∀ g, x.attempt = some g →
    Header hdr g.frames (.atomic g.target g.header [] g.entry)

theorem Fixed.equal (h : Fixed hdr (· = W) m) (saved : Saved hdr m) : m.fixUp hdr W = m := by
  have hs : m.strands.map (strand hdr W) = m.strands := by
    apply map_fixed
    intro x hx
    have hm : mode hdr x.frames x.mode = x.mode := by
      have good := h.headers x hx
      cases e : x.mode <;> rw [e] at good
      case atomic =>
        obtain ⟨f, rest, hf, hh⟩ := good
        rw [hf]
        exact congrArg (fun h => Mode.atomic _ h _ _) hh.symm
      all_goals cases x.frames <;> rfl
    have hp : x.pending.map (pending W) = x.pending := by
      apply map_fixed
      intro p hp
      cases p with
      | endOfLife | drop => rfl
      | release q w => rw [show w = W from h.queues x hx q w hp]; rfl
    have hw : x.resultRelease.map (fun _ => W) = x.resultRelease := by
      cases he : x.resultRelease with
      | none => rfl
      | some w => rw [show w = W from h.resultWalks x hx w he]; rfl
    have ha : x.attempt.map (attempt hdr) = x.attempt := by
      cases e : x.attempt with
      | none => rfl
      | some g =>
        obtain ⟨f, rest, frames, eq⟩ := saved x hx g e
        simp only [Option.map_some, attempt, frames]
        exact congrArg (fun h => some { g with header := h }) eq.symm
    simp only [strand, hm, hp, hw, ha]
  have hw : (m.walks.map fun e => (e.1, W)) = m.walks := by
    apply map_fixed
    intro e he
    rw [← show e.2 = W from h.walks e he]
  simp only [Machine.fixUp, hs, hw]

theorem Fixed.keep (h : Fixed hdr V m) (hs : n.strands = m.strands)
    (hw : n.walks = m.walks) : Fixed hdr V n :=
  ⟨hw.symm ▸ h.walks, hs.symm ▸ h.headers, hs.symm ▸ h.queues, hs.symm ▸ h.resultWalks⟩

theorem Fixed.emit (h : Fixed hdr V m) (s : StrandId) (ks : List EvKind) :
    Fixed hdr V (m.emit s ks) :=
  h.keep (Machine.emit_strands _ _ _) (emit_walks _ _ _)

theorem Fixed.install (h : Fixed hdr V m) {x : Strand P}
    (hm : Header hdr x.frames x.mode) (hp : Queue V x.pending) (hw : ResultWalk V x.resultRelease) :
    Fixed hdr V (m.setStrand x) := by
  refine ⟨h.walks, ?_, ?_, ?_⟩
  all_goals
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    split
  · exact hm
  · exact h.headers z hz
  · exact hp
  · exact h.queues z hz
  · exact hw
  · exact h.resultWalks z hz

theorem Fixed.append (h : Fixed hdr V m) {x : Strand P}
    (hs : n.strands = m.strands ++ [x]) (hw : n.walks = m.walks)
    (run : x.mode = .run) (nil : x.pending = []) (walk : ResultWalk V x.resultRelease) : Fixed hdr V n := by
  refine ⟨hw.symm ▸ h.walks, ?_, ?_, ?_⟩
  all_goals
    intro y hy
    rw [hs] at hy
    rcases List.mem_append.mp hy with hy | hy
    · first | exact h.headers y hy | exact h.queues y hy | exact h.resultWalks y hy
    obtain rfl := List.mem_singleton.mp hy
  · rw [run]; trivial
  · simp [Queue, nil]
  · exact walk

theorem Fixed.launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (entries : List (P × List (String × Held))) (i : Nat) (h : Fixed hdr V m) :
    Fixed hdr V (startMembers m s o site cells r i entries).1 := by
  induction entries generalizing m i with
  | nil => exact h
  | cons entry rest ih =>
    obtain ⟨pt, args⟩ := entry
    rw [startMembers_cons]
    apply ih
    unfold startNext
    apply Fixed.emit
    exact h.append rfl rfl rfl rfl (by simp [ResultWalk])

theorem Fixed.inOrder (o : StrandId) (site : Nat)
    (entries : List (P × List (String × Held))) (i : Nat) (h : Fixed hdr V m) :
    Fixed hdr V (inOrderMembers m o site i entries).1 := by
  induction entries generalizing m i with
  | nil => exact h
  | cons entry rest ih =>
    obtain ⟨pt, args⟩ := entry
    rw [inOrderMembers_cons]
    exact ih _ (h.keep rfl rfl)

theorem Queue.append {qs : List Pending} (hp : Queue V ps) (hq : Queue V qs) :
    Queue V (ps ++ qs) :=
  fun p w mem => (List.mem_append.mp mem).elim (hp p w) (hq p w)

/-! Ending handles schedules only ends of life. Only the end of life
without a receiver puts an object's saved walk in the queue. -/

private theorem ended {o : ObjId} {r : Option Place}
    (ok : endHandle m s o r = .ok (n, ps)) : Queue V ps := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals cases ok <;> simp [Queue]

private theorem endedAll {os : List ObjId}
    (ok : endHandles m s os = .ok (n, ps)) : Queue V ps := by
  induction os generalizing m n ps with
  | nil => cases ok; simp [Queue]
  | cons o os ih =>
    simp only [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m' p hp
      split at ok
      · cases ok
      · rename_i n' q hq
        cases ok
        exact (ended hp).append (ih hq)

private theorem completed {os : List ObjId}
    (ok : completeStatement m s os = .ok (n, ps)) : Queue V ps := by
  induction os generalizing m n ps with
  | nil => cases ok; simp [Queue]
  | cons o os ih =>
    simp only [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m' p hp
      split at ok
      · cases ok
      · rename_i n' q hq
        cases ok
        exact (ended hp).append (ih hq)

private theorem released {w : Owned → List ObjId} {p : Place}
    (ok : release w m s p = .ok (n, ps)) : Queue V ps := by
  simp only [release] at ok
  repeat' split at ok
  all_goals first
    | (cases ok <;> simp [Queue])
    | exact endedAll ok

theorem Fixed.lookup (h : Fixed hdr V m) {o : ObjId} {w : Owned → List ObjId}
    (found : m.walk? o = some w) : V w := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp found
  exact h.walks e (List.mem_of_find?_eq_some he)

theorem Fixed.life (h : Fixed hdr V m) {o : ObjId} {r : Option Place}
    (ok : endOfLife m s o r = .ok (n, ps)) : Queue V ps := by
  simp only [endOfLife] at ok
  repeat' split at ok
  all_goals first
    | (cases ok <;> simp [Queue]; done)
    | (rename_i walk lookup
       cases ok
       have eq := h.lookup (o := o) (w := walk) (by
         simpa only [Machine.walk?, emit_walks, Machine.setObj] using lookup)
       simpa [Queue] using eq)


theorem Fixed.owed (h : Fixed hdr V m) {x st : Strand P} {p : Pending} {es : List Effect}
    (hs : m.strand? s = some x) (ok : pendingStep m st p = .next n es)
    (hp : x.pending = p :: st.pending) (hf : st.frames = x.frames) (hm : st.mode = x.mode)
    (hw : st.resultRelease = x.resultRelease) :
    Fixed hdr V n := by
  have hx : x ∈ m.strands := List.mem_of_find?_eq_some hs
  have header : Header hdr st.frames st.mode := by rw [hf, hm]; exact h.headers x hx
  have walk : ResultWalk V st.resultRelease := hw.symm ▸ h.resultWalks x hx
  have tail : Queue V st.pending := by
    have q := h.queues x hx
    rw [hp] at q
    exact fun a w ha => q a w (List.mem_cons_of_mem _ ha)
  cases p <;> simp only [pendingStep] at ok
  · split at ok
    · rename_i m' more hr
      cases ok
      exact (h.keep (release_strands hr) (release_walks hr)).install header ((released hr).append tail) walk
    · cases ok
  · split at ok
    · rename_i m' more hl
      cases ok
      exact (h.keep (endOfLife_strands hl) (life_walks hl)).install header ((h.life hl).append tail) walk
    · cases ok
  · split at ok
    · cases ok
    · cases ok
      refine Fixed.install ?_ header tail walk
      exact h.keep (Machine.emit_strands _ _ _) (emit_walks _ _ _)

variable [Code C P] {c : C}

theorem Fixed.set (rows : RowsGive c hdr V) (before : Fixed hdr V a) (h : Fixed hdr V m)
    {x st : Strand P} (hs : a.strand? s = some x) (src : FunctionsFrom c x st) :
    Fixed hdr V (m.setStrand st) := by
  apply h.install
  · cases hm : st.mode <;> try trivial
    case atomic o hd seen next =>
      obtain ⟨hf, old | fresh⟩ := src.header _ _ _ _ hm
      · obtain ⟨_, he⟩ := old
        have hx := before.headers x (List.mem_of_find?_eq_some hs)
        rw [he] at hx
        rw [hf]
        exact hx
      · obtain ⟨f, rest, eq, ctl⟩ := fresh
        exact ⟨f, rest, hf.trans eq, ctl _ (rows _ _)⟩
  · intro p w mem
    rcases src.release p w mem with ⟨f, _, rel, q, _, origin, hq⟩ | old
    · have hrel : ∀ e ∈ rel, V e.2 := by
        cases origin with
        | scope ctl | tail ctl => exact ctl _ (rows _ _)
      exact hrel (q, w) hq
    · exact before.resultWalks x (List.mem_of_find?_eq_some hs) w old
  · exact fun w eq => before.resultWalks x (List.mem_of_find?_eq_some hs) w (src.resultRelease w eq)

private theorem Fixed.retire (h : Fixed hdr V m) (g : GuardAttempt P) :
    Fixed hdr V (g.retire m) :=
  ⟨h.walks, fun x hx => h.headers x (List.mem_filter.mp hx).1,
    fun x hx => h.queues x (List.mem_filter.mp hx).1,
    fun x hx => h.resultWalks x (List.mem_filter.mp hx).1⟩

private theorem Fixed.returned {st : Strand P} {g : GuardAttempt P}
    {order : List StrandId} {eff es : List Effect} (h : Fixed hdr V m)
    (saved : Header hdr g.frames (.atomic g.target g.header [] g.entry))
    (empty : st.pending = []) (run : st.mode = .run) (walk : ResultWalk V st.resultRelease)
    (ok : finishGuard order eff m st g = .next n es) : Fixed hdr V n := by
  have queue : Queue V st.pending := by simp [Queue, empty]
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads result
    let cleared := { m with store := m.store.setRoot g.result none }
    have cut := (h.keep (n := cleared) rfl rfl).emit st.id (g.resultEvents reads)
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      have mode : Header hdr st.frames st.mode := by rw [run]; trivial
      exact (cut.emit st.id (g.header.effects g.target)).install mode queue walk
    · split at ok
      · cases ok
        exact (cut.retire g).install saved queue walk
      · cases ok

/-- Carry the original machine's invariant through the intermediate
machines. The old strand supplies the guard across a retry. -/
private theorem walk (rows : RowsGive c hdr V) (env : Env) (s : StrandId) :
    StepWalk c env s (fun a m => Fixed hdr V a → Fixed hdr V m)
      (fun a m => Fixed hdr V a → Saved hdr a → Fixed hdr V m) where
  finish := fun k h _ => k h
  guardReturn := fun k hs _ active _ _ empty _ run hw _ _ _ _ ok h saved =>
    (k h).returned (saved _ (List.mem_of_find?_eq_some hs) _ active) empty run
      (hw.symm ▸ h.resultWalks _ (List.mem_of_find?_eq_some hs)) ok
  pending := fun _ hs ok _ hp hf _ hm hw h _ => h.owed hs ok hp hf hm hw.resultRelease
  row := fun _ _ _ h => h.keep
    (by rw [Machine.noteClaims_strands, Machine.emit_strands])
    (by rw [claims_walks, emit_walks])
  set := fun k hs _ _ _ _ _ src _ h _ => Fixed.set rows h (k h) hs src
  emit := fun k _ _ h => (k h).emit _ _
  ended := fun k h => (k h).keep rfl rfl
  drop := fun k _ _ h => (k h).keep rfl rfl
  write := fun k ok _ h => (k h).keep (lifecycleWrite_strands ok) (write_walks ok)
  counts := fun k _ _ _ _ h => (k h).keep rfl rfl
  call := by
    intro a m y o args k _ _ h
    exact (k h).keep (by rw [OwnStep.setCounts_strands, Machine.emit_strands] <;> rfl)
      (by simp only [Machine.setCounts, emit_walks])
  start := by
    intro a m y o entry args dest walk k _ _ source h
    apply Fixed.emit
    obtain ⟨f, _, row⟩ := source
    exact (k h).append rfl rfl rfl rfl (row _ (rows f.point f.act))
  launch := fun k _ _ h => Fixed.launch _ _ _ _ _ _ _ (k h)
  inOrder := fun k _ _ h => Fixed.inOrder _ _ _ _ (k h)
  create := by
    intro a m n y hs o kind w v p k _ ok src _ _ h
    obtain ⟨_, f, _, _, _, _, _, ctl⟩ := src
    have hw : V w := ctl _ (rows _ _)
    have hm := k h
    refine Fixed.keep (m := n) ?_ rfl rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [create_walks ok]
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hm.walks e he
      · obtain rfl := List.mem_singleton.mp he
        exact hw
    · rw [create_strands ok]; exact hm.headers
    · rw [create_strands ok]; exact hm.queues
    · rw [create_strands ok]; exact hm.resultWalks
  share := fun k ok _ _ h => (k h).keep (OwnStep.share_strands ok) (share_walks ok)
  close := by
    intro a m n y hs hd d ps x st k ok hsx _ hp _ _ run hw _ _ _ h _
    simp only [close] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (have keep := (k h).keep (by rw [endHandle_strands ok, Machine.emit_strands] <;> rfl)
           (by rw [end_walks ok, emit_walks] <;> rfl) (n := n)
         exact keep.install (by rw [run]; trivial) (by rw [hp]; exact ended ok)
           (hw.symm ▸ h.resultWalks x (List.mem_of_find?_eq_some hsx)))
  begin := fun k ok _ h => (k h).keep (OwnStep.begin_strands ok) (begin_walks ok)
  complete := by
    intro a m n y os ps x st k ok hsx _ hp _ _ run hw _ h _
    exact ((k h).keep (OwnStep.complete_strands _ ok) (complete_walks _ ok)).install
      (by rw [run]; trivial) (by rw [hp]; exact completed ok)
      (hw.symm ▸ h.resultWalks x (List.mem_of_find?_eq_some hsx))
  reduce := fun k ok _ h => (k h).keep (OwnStep.reduceCells_strands _ ok) (cells_walks _ _ _ _ ok)
  results := fun k ok _ h => (k h).keep (OwnStep.joinResults_strands _ ok) (results_walks _ _ _ ok)
  commit := fun k h saved => (k h saved).keep rfl rfl
  note := fun k h => (k h).keep rfl rfl

/-- Production changes the host mode and keeps the strand's queue.
The host may also end the execution at any point. -/
private theorem host (s : StrandId) :
    HostWalk s (fun a m => Fixed hdr V a → Fixed hdr V m) where
  mark := fun k h => (k h).keep rfl rfl
  produced := by
    intro a m x md _ k hs _ mode h
    obtain ⟨_, _, _, _, _, rfl⟩ := mode
    exact (k h).install True.intro (h.queues x (List.mem_of_find?_eq_some hs))
      (h.resultWalks x (List.mem_of_find?_eq_some hs))
  hostEnded := fun k h => (k h).keep rfl rfl

private theorem reaches (rows : RowsGive c hdr V) {env : Env}
    (path : Reaches c env (Machine.start c) n) (initial : Fixed hdr V (Machine.start c)) :
    Fixed hdr V n ∧ Saved hdr n := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m => Fixed hdr V m ∧ Saved hdr m) ⟨initial, ?_⟩ ?_ path
  · intro x hx g active
    obtain rfl := List.mem_singleton.mp hx
    cases active
  intro a b src before pair step
  refine ⟨(walk rows env src.concerns).source (host _) id step pair.1 pair.2, ?_⟩
  have prior : OwnStep.AttemptsFrom a b := by
    cases src with
    | strand s =>
      exact ((OwnStep.keptWalk c env s).step
        (.initial s (FrameStep.inv_reaches before (FrameStep.inv_start c)) (strandIds_nodup before)) step).attempts
    | host _ | terminate => exact (OwnStep.host_records (fun _ e => by cases e) step).2
  intro t mem g active
  obtain ⟨x, old, _, fromStep⟩ := prior t mem g active
  rcases fromStep g active with inherited | ⟨frames, ⟨seen, mode⟩, _⟩
  · exact pair.2 x old g inherited
  · have good := pair.1.headers x old
    rw [mode, frames] at good
    exact good

end MachineKey

theorem codeFixed_of_rows [Code C P] {c : C} {hdr : P → ActId → Atomic} {W : Owned → List ObjId}
    (rows : RowsFixed c hdr W) (start : ∀ x ∈ (Code.entryStart c).objects, x.walk = W) :
    CodeFixed c hdr W := by
  intro env m path
  suffices pair : MachineKey.Fixed hdr (· = W) m ∧ MachineKey.Saved hdr m from pair.1.equal pair.2
  apply MachineKey.reaches (V := (· = W)) rows path
  refine ⟨fun e he => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, x, _, get, eq⟩ := Machine.start_walk_mem (w := e.2) he
    exact eq.trans (start x (List.mem_of_getElem? get))
  all_goals simp [Machine.start, Machine.startAt, MachineKey.Header, MachineKey.Queue, MachineKey.ResultWalk]

/-- A strand of a reachable machine that waits at an atomic statement has the
header the rows give the statement at the point of its running frame, with the
objects its row read beside the target. -/
theorem waitingHeader_of_rows [Code C P] {c : C} {hdr : P → ActId → Atomic} {env : Env} {m : Machine P}
    (rows : RowsGive c hdr fun _ => True) (path : Reaches c env (Machine.start c) m) {x : Strand P}
    (mem : x ∈ m.strands) {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (waits : x.mode = .atomic o h seen next) :
    ∃ f rest, x.frames = f :: rest ∧ h = { hdr f.point f.act with beside := h.beside } := by
  have all := MachineKey.reaches rows path (by
    refine ⟨fun _ _ => True.intro, ?_, ?_, ?_⟩ <;>
      simp [Machine.start, Machine.startAt, MachineKey.Header, MachineKey.Queue, MachineKey.ResultWalk])
  have header := all.1.headers x mem
  rw [waits] at header
  exact header

/-- The rows of a source with sites give each atomic statement its header, with
the names of the member it is a statement of. -/
theorem SiteCode.givesHeaders (c : SiteCode) :
    RowsGive c c.headerAt fun _ => True := by
  have give : ∀ (prm : RowParams) (src : Source) (q : SourcePt) (act : ActId),
      RowFinishes (GivenControl (atomicHeaderAt prm src) (fun _ => True) q act) (sourceRowOf prm src posInfo q act) := by
    intro prm src q act
    apply (sourceRowWith_fromSource (fun q _ => q) prm src posInfo q act).mono
    intro ctl h
    cases ctl
    case atomicBegin => exact h.1
    all_goals first | exact True.intro | exact fun _ _ => True.intro
  exact c.rowsGive_of (give _ _) (give _ _) fun _ _ _ _ _ => True.intro

end Kernel
