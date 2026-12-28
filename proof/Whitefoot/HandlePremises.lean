import Whitefoot.OwnStatements

/-!
# Part L12's premises on handles, by the row and the view that give them

`HandlesFaithful` (`Concurrency.lean`) asks three facts of every execution
that a taken execution is compared with: no frozen object or word holds a
handle of a shared object (`FrozenHoldsNoShared`), the cleanup of a frozen
object or a word ends exactly the handles its value holds (`CleanupOwned`),
and a member ends no handle of a shared object it was not given a further one
of (`MembersEndNoOutsideShared`). This file states what those three follow
from, each a fact of one step the execution took, over any code:

* `HandlesNotMade`: no row, input or host value makes a handle [EXEC-2,
  EXEC-7, HOST-3];
* `CreationsListHandles`: a frozen object's or a word's creation gives the
  walk that lists its value's handles [STOR-3], and a frozen value holds no
  handle of a shared object [SHARE-1, TYPE-12]; so do the objects the entry
  receives;
* `ViewsTellHandles` and `LaunchValuesCovered`: a member's view says of the
  places its accesses reach, and of the values it is given, whether they hold
  a handle of a shared object [PAR-1]. `HandleViewsFaithful` asks them of the
  views and places `MemberFacts` has at the machine reached.
  `SourceHandles.lean` gives both of a source's code.

`ConcurrencyProof/HandlesFaithful.lean` proves `HandlesFaithful` from them.
`research/investigations/spec-redesign/S5-PREMISES.md` names what gives each.
-/

namespace Kernel

/-- The handles the values a control carries out of its row are or hold,
counted as `handlesHeld` counts the store: what it passes on
(`Control.passes`), the arguments of a tail transfer and of a site's members
among them, and the value a creation moves into its object. -/
def Control.handles {P : Type} (ctl : Control P) : List ObjId :=
  ctl.passes.flatMap Held.handleList ++
    match ctl with
    | .create _ _ v _ _ => v.handles
    | _ => []

/-- The cells a control's site accumulates. -/
def Control.cells {P : Type} : Control P → List Cell
  | .overlap _ cells _ => cells
  | _ => []

/-- An input, or the delivery of a host call that does not wait, holds no
handle of an object [EXEC-7, HOST-3]. -/
def Control.deliversNoHandle {P : Type} (env : Env) (m : Machine P) (o : StrandId) : Control P → Prop
  | .input _ _ => (env.inputs.inputValue o (m.counts o).inputs).handleList = []
  | .host _ _ false _ writes _ =>
    (env.inputs.hostOutcome o (m.counts o).hostCalls).handleList = [] ∧
      ∀ w ∈ writes.zip (env.inputs.hostWrites o (m.counts o).hostCalls), w.2.handleList = []
  | _ => True

/-- An accumulation makes no handle: an operation's identity holds none and
its result only handles of its operands, and a mark holds none [PAR-4]. -/
def Family.MakesNoHandle : Family → Prop
  | .op identity combine =>
    identity.handles = [] ∧ ∀ v w, ∀ o ∈ (combine v w).handles, o ∈ v.handles ∨ o ∈ w.handles
  | .mark constant => constant.handles = []

section
variable {C P Q : Type} [Code C P]

/-- Only a creation, a share and the beginning of an atomic statement give a
handle [EXEC-2]. What the machine's own steps move, a return's results and a
join's among them, holds no handle that was not held before; this is what is
left to the code and the inputs. For each object, a completed row leaves no
more handles in the store and in the values its control carries than the store
held, so a row copies none; an input, a host call's outcome and what the host
writes hold none; and no accumulation makes one. -/
structure HandlesNotMade (c : C) (env : Env) (m : Machine P) : Prop where
  rows : ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (evs : List RowEvent) (ctl : Control P),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' evs ctl →
    (∀ o, (storeHandles s' ++ ctl.handles).count o ≤ (storeHandles m₀.store).count o) ∧
      ctl.deliversNoHandle env m₀ f.origin ∧ ∀ cl ∈ ctl.cells, cl.family.MakesNoHandle
  produced : ∀ (m₀ m₁ : Machine P) (st : Strand P) k dest writes next,
    Reaches c env (Machine.start c) m₀ → stepAt c env m₀ (.host st.id) = some m₁ →
    Reaches c env m₁ m → m₀.strand? st.id = some st → st.mode = .host k dest writes next none →
    (env.inputs.hostOutcome st.origin k).handleList = [] ∧
      ∀ w ∈ writes.zip (env.inputs.hostWrites st.origin k), w.2.handleList = []
  joined : ∀ (m₀ : Machine P) (st : Strand P) ids cells next,
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .joining ids cells next →
    ∀ cl ∈ cells, cl.family.MakesNoHandle

/-- What a creation of a frozen object or a word gives, where its row ends a
step [EXEC-2]. A frozen object's walk lists the handles of its value
[STOR-3], none of them of a shared object: the value's type has no owned part
that is a shared handle [SHARE-1, TYPE-12]. A word's value holds no handle,
at its creation (`Control.receivesValue`) and at each claim
(`RowEvent.validOrigin`), so its walk lists none of a value that holds
none. The objects that exist before the entry runs were created so by its
caller [PROG-3], and no row of this execution says it of them. -/
structure CreationsListHandles (c : C) (env : Env) (m : Machine P) : Prop where
  rows : ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (evs : List RowEvent) (kind : ObjKind) (walk : Owned → List ObjId) (v : Owned) (dest : Place) (next : P),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' evs (.create kind walk v dest next) →
    match kind with
    | .shared => True
    | .frozen => (walk v).Perm v.handles ∧ m₀.holdsShared (.owned v) = false
    | .word => ∀ w : Owned, w.handles = [] → walk w = []
  start : ∀ (i : Nat) (x : StartObject), (Code.entryStart (P := P) c).objects[i]? = some x →
    match x.kind with
    | .shared => True
    | .frozen =>
      (x.walk x.value).Perm x.value.handles ∧ (Machine.start c : Machine P).holdsShared (.owned x.value) = false
    | .word => x.value.handles = [] ∧ ∀ w : Owned, w.handles = [] → x.walk w = []

/-- Whether access `u` of member `k`'s view covers a write or consumption `a`
of the machine: the view has it as a write outside the member's own storage,
at a place that is not resolved or that covers `a`'s, as `AccessCovered` asks
of a write (`AccessCovered.ofWrite`). -/
def CoversWrite (den : Denotes Q) (k : MemberKey) (u : FootAccess Q) (a : Access) : Prop :=
  u.own = false ∧ u.use.writes = true ∧
    (u.place = none ∨ ∃ q x, u.place = some q ∧ den k.origin k.site k.index q x ∧ x.covers a.place = true)

/-- `holdsHandle` speaks of the handles the store holds [PAR-1, TYPE-12].
Where a member writes or consumes a place outside its own storage and an
access of its view that covers this write holds no shared handle, or defines
the place it writes, no place that overlaps the written one is a handle of a
shared object as the step begins. The access need not be resolved: one with
no place covers every place outside the member, so `holdsHandle none` may be
false only where none of them holds such a handle. The write may be the
join's of a nested site as well as a row's; an object's release after its end
of life is no access of the program (`objectReleaseAt`). -/
def ViewsTellHandles (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P) : Prop :=
  ∀ (m₀ m₁ : Machine P) (s : StepSource) (y : StrandId) (k : MemberKey) (i : Nat) (e : Event) (a : Access),
    Reaches c env (Machine.start c) m₀ → stepAt c env m₀ s = some m₁ → Reaches c env m₁ m →
    (y, k) ∈ m₀.members → k.taken = true → y <+: e.origin →
    m₀.trace.size ≤ i → m₁.trace[i]? = some e → e.kind = .access a → a.writes = true →
    m₁.objectReleaseAt i = false → ¬ OwnRoot y a.place.root →
    ∀ u ∈ ((V k.origin k.site).member k.index).accesses, CoversWrite den k u a →
      u.defines = true ∨ J.holdsHandle u.place = false →
      ∀ (q : Place) (o : ObjId), a.place.overlaps q = true → m₀.store.get? q = some (.owned (.handle o)) →
        m₀.holdsShared (.owned (.handle o)) = false

/-- A member is given no handle of a shared object its view does not name:
where the row that launches a taken site hands one to a member, the row
consumed it at a place that a write of the member's view covers, outside the
member's own storage and not one the member defines, and `holdsHandle` is
true there. It speaks of codes whose launching row hands over values. A
source's hands over references alone, and the member's own row consumes its
call's arguments [PAR-1], so the premise holds of every source's code
(`siteCode_launchValuesCovered`, `SourceHandles.lean`). -/
def LaunchValuesCovered (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (evs : List RowEvent) (members : List (P × List (String × Held))) (cells : List Cell) (next : P)
      (i : Nat) (entry : P × List (String × Held)) (arg : String × Held),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' evs (.overlap members cells next) →
    env.overlap f.origin (m₀.counts f.origin).sites = true →
    members[i]? = some entry → arg ∈ entry.2 → m₀.holdsShared arg.2 = true →
    ∃ a ∈ RowEvent.accesses evs, a.kind = .consume ∧ (m₀.store.get? a.place).any m₀.holdsShared = true ∧
      ∃ u ∈ ((V f.origin (m₀.counts f.origin).sites).member i).accesses,
        CoversWrite den { origin := f.origin, site := (m₀.counts f.origin).sites, index := i, taken := true } u a ∧
          u.defines = false ∧ J.holdsHandle u.place = true

/-- The members' premises (`ChoiceFaithful`) with views that tell the handles
of shared objects, one pair of views and places for both, at every machine of
every execution that takes no more sites than `env` does. `HandlesFaithful`
speaks of the store alone, and the views reach it only through this pair. It
stands where `ChoiceFaithful` does, so it says too that no strand is stuck,
which the facts on handles do not use. -/
def HandleViewsFaithful (c : C) (env : Env) (J : Judges Q) (T : Place → Owned → Prop) : Prop :=
  ∀ (env' : Env) (m : Machine P), env'.Within env → Reaches c env' (Machine.start c) m →
    (∃ (V : Views Q) (den : Denotes Q), MemberFacts c env' J V den T m ∧
      ViewsTellHandles c env' J V den m ∧ LaunchValuesCovered c env' J V den m) ∧
      ∀ s why, stepStrand c env' m s ≠ .stop (.stuck why)

theorem HandleViewsFaithful.choice {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop}
    (h : HandleViewsFaithful (P := P) c env J T) : ChoiceFaithful (P := P) c env J T := by
  intro env' m within reach
  obtain ⟨⟨V, den, facts, _, _⟩, runs⟩ := h env' m within reach
  exact ⟨⟨V, den, facts⟩, runs⟩

end

/-! ## What the premises give -/

/-- No frozen object and no word of a reached machine holds a handle of a
shared object, where no step made a handle and each creation gave its value's
list [SHARE-1, TYPE-12]. -/
def FrozenHandlesFollow : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P), Reaches c env (Machine.start c) m →
    HandlesNotMade c env m → CreationsListHandles c env m → RowsStayLocalIn c env m → FrozenHoldsNoShared m

/-- Each cleanup a strand owes, at its queue's head or after it, ends the
handles its object's value holds, where also each machine passed counts its
handles [EXEC-2, STOR-3]. -/
def CleanupHandlesFollow : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P), Reaches c env (Machine.start c) m →
    HandlesNotMade c env m → CreationsListHandles c env m → RowsStayLocalIn c env m →
    (∀ w, PassesThrough c env m w → HandlesCountedIn w) → CleanupOwned m

/-- No member of a taken site ends a handle of a shared object it was not
given a further one of, where its view tells which of the places it reaches
hold such handles [PAR-1]. -/
def MemberHandlesFollow : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : Place → Owned → Prop) (m : Machine P), MemberFacts c env J V den T m →
    ViewsTellHandles c env J V den m → LaunchValuesCovered c env J V den m →
    HandlesNotMade c env m → CreationsListHandles c env m → MembersEndNoOutsideShared c env m

/-- `HandlesFaithful` from the views, the handles and the creations of every
execution that takes no more sites. -/
def HandlesFaithfulFollows : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : Place → Owned → Prop),
    HandleViewsFaithful (P := P) c env J T →
    (∀ (env' : Env) (m : Machine P), env'.Within env → Reaches c env' (Machine.start c) m →
      HandlesNotMade c env' m) →
    (∀ (env' : Env) (m : Machine P), env'.Within env → Reaches c env' (Machine.start c) m →
      CreationsListHandles c env' m) →
    HandlesFaithful (P := P) c env

/-! ## What part L4's premises give of these -/

/-- Whether `Control.carriedHandles` lists the handles a control carries out
of its row. It lists none of a site's members' arguments, though the site
carries them. -/
def Control.countsCarried {P : Type} : Control P → Bool
  | .overlap _ _ _ => false
  | _ => true

/-- `RowsKeepHandles` gives the first part of `HandlesNotMade.rows` at every
control whose handles it counts, up to the first launch that takes a site's
permission. #2118 owes it afterwards. -/
def KeptRowsMakeNoHandle : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m m₀ : Machine P) (st : Strand P)
    (f : Frame P) (callers : List (Frame P)) (fn j : Nat) (s' : Store) (evs : List RowEvent) (ctl : Control P),
    RowsKeepHandles R → NoneTaken m₀ → StepTaken R.code R.env m m₀ st.id → st ∈ m₀.strands → st.mode = .run →
    st.pending = [] → st.frames = f :: callers → R.nodeOf f.point = some (fn, j) →
    R.result m₀ st f = .ok s' evs ctl → ctl.countsCarried = true →
    ∀ o, (storeHandles s' ++ ctl.handles).count o ≤ (storeHandles m₀.store).count o

/-- The derived release's walk lists what `CreationsListHandles` asks of a
walk: the handles of a value that fits the walk's type, for a frozen object,
and none of a value that holds none, for a word [STOR-3]. -/
def DerivedWalksListHandles : Prop :=
  ∀ (Ty : Type) (tc : TypeCells Ty) (t : Ty),
    (LawfulCells tc → ∀ v : Owned, fitsTy tc t v = true → (releaseWalk tc t v).Perm v.handles) ∧
    ∀ v : Owned, v.handles = [] → releaseWalk tc t v = []

end Kernel
