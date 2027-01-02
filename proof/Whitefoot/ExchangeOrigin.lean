module

public import Whitefoot.ActionPlaces
public import Whitefoot.RowPrefix

/-!
# Runs of acts, and the second write of an exchange [OP-11]

An exchange reads both places before it writes either, so its second write
uses an address and a validity that the reads established, even where the first
write ends the reference that gave the address. `Pending` records how the two
reads and the first write of one occurrence led to the cut between the writes.
It speaks of the cut's state, arrival and whole constraint, and not of one
valuation, so a narrower constraint does not have it. `Permit` is checked where
a run takes an act, outside the quantifier over valuations: an act needs its
ordinary conditions, or this record and the act right after the first write. An
empty run changes nothing of the cut, and a run is split and joined at the same
cut, so the record is there on both sides.
-/

@[expose] public section

namespace Kernel

namespace ExchangeOrigin

variable {σ : StateSetting}

/-- The position of the two reads in the translated exchange and the
machine row. A reference may have a direct read but an indirect write. -/
structure Site (σ : StateSetting) where
  rd : ActReads σ
  fuel : Nat
  name : String
  first : Tree
  second : Tree
  leftActs : List (Act σ)
  rightActs : List (Act σ)
  left : PlaceAt
  right : PlaceAt
  i : Act σ
  j : Act σ
  put : Act σ
  ref : String
  unitTy : σ.Ty
  leftWalk : placeActs rd (name ++ " operand 0") fuel first = some (leftActs, left)
  rightWalk : placeActs rd (name ++ " operand 1") fuel second = some (rightActs, right)
  indirect : right.through = some ref
  readLeft : left.reading (name ++ " operand 0") = some i
  readRight : right.reading (name ++ " operand 1") = some j
  writeLeft : left.writing (name ++ " operand 1") (name ++ " first written") = some put
  firstSingle : rd.descriptorFor first = none
  secondSingle : rd.descriptorFor second = none
  unit : rd.litTy .unit = some unitTy
  reach : StrandReach
  row : Row SourcePt
  initial : Store
  next : Row SourcePt
  records : List RowEvent
  p : Place
  q : Place
  x : Owned
  y : Owned
  ty : σ.Ty
  start : State σ
  atReads : ArrivalAt σ
  machine : Store
  stands : RowPrefix reach row initial (.exchange p q next) machine records
  agrees : KeepsComplete machine atReads.store
  plain : reach.redirect = []
  oldLeft : atReads.store.get? p = some (.owned x)
  oldRight : atReads.store.get? q = some (.owned y)

def Site.last (s : Site σ) : Act σ :=
  .through s.ref s.right.path (.value (s.name ++ " operand 0")) (s.name ++ " second written")

theorem Site.translated (s : Site σ) :
    exchangeActs s.rd s.fuel s.name s.first s.second = some (s.leftActs ++ s.rightActs ++
      [s.i, s.j, s.put, s.last, .lit s.name .unit s.unitTy], s.name) := by
  unfold exchangeActs
  rw [s.firstSingle, s.secondSingle]
  refine Option.bind_eq_some_iff.2 ⟨PUnit.unit, rfl, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.leftWalk, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.rightWalk, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.unit, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.readLeft, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.readRight, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.writeLeft, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨s.last, ?_, rfl⟩
  unfold PlaceAt.writing
  rw [s.indirect]
  rfl

def Site.read (s : Site σ) := (s.start.perform s.i).perform s.j

/-- The state between the two writes. -/
abbrev Site.written (s : Site σ) := s.read.perform s.put

/-- Evidence common to the ordinary and known-output constructors.
Retain the exact output predicate, including a known value if supplied. -/
inductive Link (st : State σ) (act : Act σ) (a b : ArrivalAt σ)
    (prior : SValuation → Prop) : (SValuation → Prop) → Prop where
  | step (take : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act) :
      Link st act a b prior (FromAct st act a b prior)
  | known (x : String) (h : Held) (value : (st.perform act).isVal x = true)
      (take : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act ∧
        contentIn (evalAll σ (v.supply batch) (st.perform act)) x = some h) :
      Link st act a b prior (FromKnown st act a b prior x h)

theorem Link.previous {st : State σ} {act : Act σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (link : Link st act a b prior out) {z : SValuation} (hz : out z) :
    FromAct st act a b prior z := by
  cases link with
  | step => exact hz
  | known => exact hz.1

/-- Both values and the right address belong to the same covered
valuation, after the right read and before either store edit. -/
structure Captured (s : Site σ) (v : SValuation) : Prop where
  leftPlace : s.left.Is s.read s.atReads v s.p
  rightPlace : s.right.Is s.read s.atReads v s.q
  leftType : s.read.tyOf (s.read.canon (s.name ++ " operand 0")) = some s.ty
  rightType : s.read.tyOf (s.read.canon (s.name ++ " operand 1")) = some s.ty
  left : contentIn (evalAll σ v s.read) (s.read.canon (s.name ++ " operand 0")) = some (.owned s.x)
  right : contentIn (evalAll σ v s.read) (s.read.canon (s.name ++ " operand 1")) = some (.owned s.y)

theorem Captured.valid {s : Site σ} {v : SValuation} (h : Captured s v) :
    referenceValid s.read s.atReads v s.ref = true :=
  (h.rightPlace.2 s.ref s.indirect).2.1

/-- The exact chain, indexed by the valuation constraint at the cut. -/
structure Pending (s : Site σ) (mid : ArrivalAt σ) (out : SValuation → Prop) where
  prior : SValuation → Prop
  afterLeft : SValuation → Prop
  afterRight : SValuation → Prop
  firstRead : Link s.start s.i s.atReads s.atReads prior afterLeft
  secondRead : Link (s.start.perform s.i) s.j s.atReads s.atReads afterLeft afterRight
  captured : ∀ v, afterRight v → CoversUnder σ s.read s.atReads v → Captured s v
  firstWrite : Link s.read s.put s.atReads mid afterRight out
  put : s.atReads.store.put s.p (some (.owned s.y)) = some mid.store
  placed : mid.place = s.atReads.place

theorem Pending.before {s : Site σ} {mid : ArrivalAt σ} {out : SValuation → Prop}
    (pending : Pending s mid out) {z : SValuation} (hz : out z) :
    ∃ v, ∃ batch : List (String × Option Held), pending.afterRight v ∧ CoversUnder σ s.read s.atReads v ∧ Captured s v ∧
      (∀ n ∈ s.read.nodes, batch.lookup n.name = none) ∧
      ActTaken σ s.read (v.supply batch) s.atReads mid s.put ∧ ActOutput s.read s.put (v.supply batch) z := by
  obtain ⟨v, batch, input, cover, fresh, step, output⟩ := pending.firstWrite.previous hz
  exact ⟨v, batch, input, cover, pending.captured v input cover, fresh, step, output⟩

/-- What the second write needs at the cut between the writes. The address
still resolves in the store there, and the reference is valid there or the
arrival saved its target (`SavedTarget`), though the reference has ended. The
arrival after it saves nothing. -/
structure SecondWrite (s : Site σ) (st : State σ) (v : SValuation) (mid b : ArrivalAt σ) : Prop where
  address : ∃ t, (st.targetsOf st.nodes.length s.ref).filter
    (RefTarget.selected v (evalAll σ v st)) = [t] ∧
    throughPlace σ st v mid.store s.ref t s.right.path = some s.q ∧
    attributedWrite st mid t.root s.q true = true ∧ PlaceApart st mid t.root s.q ∧
    (referenceValid st mid v s.ref = true ∨ SavedTarget st mid v s.ref)
  resolves : WriteResolves σ st v mid s.ref
  saved : WriteGives st (evalAll σ v st) (some (.owned s.x)) (.value (s.name ++ " operand 0"))
  typed : ((st.tyOf (st.canon s.ref)).bind σ.referent).bind (pathTy σ · s.right.path) = some s.ty
  value : typedHeld σ (.owned s.x) s.ty = true
  put : mid.store.put s.q (some (.owned s.x)) = some b.store
  kept : mid.sameBut b
  store : StoreTyped σ (st.perform s.last) b
  history : historyAfter st mid b s.q (some (.owned s.x)) (.write s.q) = true
  unmarked : b.saved = none

/-- What an act outside an exchange's second write needs beside `ActTaken`:
a write through a reference goes through a valid one [REF-2], taken from a root or
from valid ones where no binding holds it. -/
def Ordinary (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : Act σ → Prop
  | .through ref _ _ _ => ∀ v, prior v → CoversUnder σ st a v → referenceValid st a v ref = true ∧ TemporaryResolves σ st v a ref
  | _ => True

/-- Whether a run may take an act at this cut. The second write is that of one
occurrence `s`: its state, its act, its record at this cut, and its address and
value under every valuation admitted here. -/
inductive Permit (st : State σ) (act : Act σ) (a b : ArrivalAt σ) (prior : SValuation → Prop) : Prop
  | ordinary (valid : Ordinary st a prior act)
  | finish (s : Site σ) (cut : st = s.written) (last : act = s.last) (pending : Pending s a prior)
      (write : ∀ v, prior v → CoversUnder σ st a v → SecondWrite s st v a b)

end ExchangeOrigin

/-- Every compatible incoming witness can be prepared with fresh
inputs for this act. Its successor must respect that act's evidence.
The empty list passes on exactly the incoming constraint. Each act needs its
permit at the cut it is taken from, whatever the constraint admits there.

A run may know the content of a value its act makes (`known`), as a run past a
call knows the result the call returned (`FromCall`). An object's creation and
its share name the handle by a value of its own (`Act.own`), whose content the
act leaves open: without this constructor the acts after it would have to hold of
each handle, and the declaration of the root that holds the one the row made
holds of that one alone. -/
inductive ActsTaken (σ : StateSetting) : State σ → List (Act σ) → ArrivalAt σ → ArrivalAt σ →
    (SValuation → Prop) → (SValuation → Prop) → Prop
  | nil (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) :
      ActsTaken σ st [] a a prior prior
  | cons (st : State σ) (act : Act σ) (acts : List (Act σ)) (a a' a'' : ArrivalAt σ)
      (prior out : SValuation → Prop) {permit : ExchangeOrigin.Permit st act a a' prior} :
      (∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a a' act) →
      ActsTaken σ (st.perform act) acts a' a'' (FromAct st act a a' prior) out →
      ActsTaken σ st (act :: acts) a a'' prior out
  | known (st : State σ) (act : Act σ) (acts : List (Act σ)) (a a' a'' : ArrivalAt σ)
      (prior : SValuation → Prop) (x : String) (h : Held) (out : SValuation → Prop)
      {permit : ExchangeOrigin.Permit st act a a' prior} :
      (st.perform act).isVal x = true →
      (∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a a' act ∧
          contentIn (evalAll σ (v.supply batch) (st.perform act)) x = some h) →
      ActsTaken σ (st.perform act) acts a' a'' (FromKnown st act a a' prior x h) out →
      ActsTaken σ st (act :: acts) a a'' prior out

namespace ExchangeOrigin

variable {σ : StateSetting}

/-- A run of one act has its permit, and its output is one the act gives. -/
theorem permit_of_one {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (run : ActsTaken σ st [act] a b prior out) : Permit st act a b prior := by
  cases run with
  | @cons _ _ _ _ _ _ _ _ permit _ tail => cases tail; exact permit
  | @known _ _ _ _ _ _ _ _ _ _ permit _ _ tail => cases tail; exact permit

/-- Record the constructor used, with the known value where there is one. -/
theorem Link.of_one {st : State σ} {act : Act σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (run : ActsTaken σ st [act] a b prior out) :
    Link st act a b prior out := by
  cases run with
  | cons _ _ _ _ _ _ _ _ take tail => cases tail; exact .step take
  | known _ _ _ _ _ _ _ x h _ value take tail => cases tail; exact .known x h value take

theorem Link.prepend {st : State σ} {act : Act σ} {acts : List (Act σ)} {a b c : ArrivalAt σ}
    {prior mid out : SValuation → Prop} (link : Link st act a b prior mid) (permit : Permit st act a b prior)
    (later : ActsTaken σ (st.perform act) acts b c mid out) :
    ActsTaken σ st (act :: acts) a c prior out := by
  cases link with
  | step take => exact .cons _ _ _ _ _ _ _ _ (permit := permit) take later
  | known x h value take => exact .known _ _ _ _ _ _ _ x h _ (permit := permit) value take later

theorem reading_ordinary {at_ : PlaceAt} {name : String} {act : Act σ} (made : at_.reading name = some act)
    (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : Ordinary st a prior act := by
  unfold PlaceAt.reading at made
  split at made
  · cases made
    trivial
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    trivial

theorem Site.ordinary_left (s : Site σ) (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) :
    Ordinary st a prior s.i := reading_ordinary s.readLeft st a prior

theorem Site.ordinary_right (s : Site σ) (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) :
    Ordinary st a prior s.j := reading_ordinary s.readRight st a prior

/-- The first write is an ordinary one: nothing of the exchange is written
before it, and the left place is valid at the reads. -/
theorem Site.ordinary_put (s : Site σ) {prior : SValuation → Prop}
    (captured : ∀ v, prior v → CoversUnder σ s.read s.atReads v → Captured s v) :
    Ordinary s.read s.atReads prior s.put := by
  have made := s.writeLeft
  unfold PlaceAt.writing at made
  split at made
  · rename_i name via
    rw [← Option.some.inj made]
    exact fun v hv cover => ((captured v hv cover).leftPlace.2 name via).2
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 made
    rw [← eq]
    trivial

/-- The two reads and the first write that a record names, as a run. -/
theorem Pending.prefix_run {s : Site σ} {mid : ArrivalAt σ} {out : SValuation → Prop} (p : Pending s mid out) :
    ActsTaken σ s.start [s.i, s.j, s.put] s.atReads mid p.prior out :=
  p.firstRead.prepend (.ordinary (s.ordinary_left _ _ _))
    (p.secondRead.prepend (.ordinary (s.ordinary_right _ _ _))
      (p.firstWrite.prepend (.ordinary (s.ordinary_put p.captured)) (.nil _ _ _)))

/-- The record from the two reads and the first write as they ran, also where
no valuation covers the cut. -/
theorem pending_of_steps {s : Site σ} {mid : ArrivalAt σ}
    {prior left right out : SValuation → Prop}
    (i : ActsTaken σ s.start [s.i] s.atReads s.atReads prior left)
    (j : ActsTaken σ (s.start.perform s.i) [s.j] s.atReads s.atReads left right)
    (captured : ∀ v, right v → CoversUnder σ s.read s.atReads v → Captured s v)
    (first : ActsTaken σ s.read [s.put] s.atReads mid right out)
    (put : s.atReads.store.put s.p (some (.owned s.y)) = some mid.store)
    (placed : mid.place = s.atReads.place) :
    ∃ p : Pending s mid out, p.prior = prior ∧ p.afterLeft = left ∧ p.afterRight = right :=
  ⟨⟨prior, left, right, .of_one i, .of_one j, captured, .of_one first, put, placed⟩, rfl, rfl, rfl⟩

/-- The address and saved value satisfy the same write judgment used
by ordinary indirect writes. Current validity is a separate condition. -/
theorem SecondWrite.written {s : Site σ} {st : State σ} {v : SValuation} {mid last : ArrivalAt σ}
    (write : SecondWrite s st v mid last) :
    WrittenAt st v mid s.q (some (.owned s.x)) s.last := by
  obtain ⟨t, only, address, _⟩ := write.address
  exact ⟨⟨t, only, address⟩, write.saved⟩

/-- The second write has the effect of the act. Whether a run may take it is
its permit's to say. -/
theorem SecondWrite.taken {s : Site σ} {st : State σ} {v : SValuation} {mid last : ArrivalAt σ}
    (write : SecondWrite s st v mid last) : ActTaken σ st v mid last s.last := by
  obtain ⟨t, only, address, attributed, apart, standing⟩ := write.address
  have among : t ∈ (st.targetsOf st.nodes.length s.ref).filter
      (RefTarget.selected v (evalAll σ v st)) := by rw [only]; exact List.mem_singleton.2 rfl
  obtain ⟨listed, selected⟩ := List.mem_filter.1 among
  refine ⟨t, s.q, some (.owned s.x), listed, selected, only, standing, address, write.saved, write.put,
    write.kept, attributed, apart, write.store, write.history, write.resolves, ?_,
    markKept_none write.unmarked, nofun⟩
  intro g same
  cases same
  exact ⟨s.ty, write.typed, write.value⟩

/-- The actual value written is typed by the saved left expression
and the type of the destination in the intermediate state. -/
theorem SecondWrite.of_written {s : Site σ} {st : State σ} {v : SValuation} {mid last : ArrivalAt σ}
    (written : WrittenAt st v mid s.q (some (.owned s.x)) s.last)
    (known : s.last.WritesTyped st)
    (typed : ((st.tyOf (st.canon s.ref)).bind σ.referent).bind (pathTy σ · s.right.path) = some s.ty)
    (value : ValueTyped st v (s.name ++ " operand 0"))
    (resolves : WriteResolves σ st v mid s.ref)
    (paths : ∀ t, (st.targetsOf st.nodes.length s.ref).filter
      (RefTarget.selected v (evalAll σ v st)) = [t] →
      attributedWrite st mid t.root s.q true = true ∧ PlaceApart st mid t.root s.q ∧
        (referenceValid st mid v s.ref = true ∨ SavedTarget st mid v s.ref))
    (put : mid.store.put s.q (some (.owned s.x)) = some last.store)
    (kept : mid.sameBut last) (store : StoreTyped σ (st.perform s.last) last)
    (history : historyAfter st mid last s.q (some (.owned s.x)) (.write s.q) = true)
    (unmarked : last.saved = none) :
    SecondWrite s st v mid last := by
  obtain ⟨⟨t, only, address⟩, saved⟩ := written
  exact ⟨⟨t, only, address, paths t only⟩, resolves, saved, typed,
    value _ _ saved.1.symm (known s.ty typed), put, kept, store, history, unmarked⟩

/-- The second write as a run from the cut its record is of. -/
theorem Pending.finish {s : Site σ} {mid : ArrivalAt σ} {out : SValuation → Prop} (p : Pending s mid out)
    {last : ArrivalAt σ}
    (write : ∀ v, out v → CoversUnder σ s.written mid v → SecondWrite s s.written v mid last) :
    ActsTaken σ s.written [s.last] mid last out (FromAct s.written s.last mid last out) :=
  .cons _ _ _ _ _ _ _ _ (permit := .finish s rfl rfl p write)
    (fun v hv cover => ⟨[], fun _ _ => rfl, (write v hv cover).taken⟩) (.nil _ _ _)

/-- The four acts of the two reads and the two writes, as one run. -/
theorem Pending.pair_run {s : Site σ} {mid last : ArrivalAt σ} {out res : SValuation → Prop}
    (p : Pending s mid out) (finish : ActsTaken σ s.written [s.last] mid last out res) :
    ActsTaken σ s.start [s.i, s.j, s.put, s.last] s.atReads last p.prior res :=
  p.firstRead.prepend (.ordinary (s.ordinary_left _ _ _))
    (p.secondRead.prepend (.ordinary (s.ordinary_right _ _ _))
      (p.firstWrite.prepend (.ordinary (s.ordinary_put p.captured)) finish))

/-- Both writes behind an output: the covered valuation at the reads that led to
the cut between them, and what each write did. -/
theorem Pending.transitions {s : Site σ} {mid last : ArrivalAt σ} {out res : SValuation → Prop}
    (p : Pending s mid out) (run : ActsTaken σ s.written [s.last] mid last out res) {w : SValuation}
    (hw : res w) :
    ∃ v z : SValuation, ∃ first second : List (String × Option Held),
      p.afterRight v ∧ CoversUnder σ s.read s.atReads v ∧ Captured s v ∧
      (∀ n ∈ s.read.nodes, first.lookup n.name = none) ∧
      ActTaken σ s.read (v.supply first) s.atReads mid s.put ∧
      ActOutput s.read s.put (v.supply first) z ∧ out z ∧ CoversUnder σ s.written mid z ∧
      (∀ n ∈ s.written.nodes, second.lookup n.name = none) ∧
      ActTaken σ s.written (z.supply second) mid last s.last ∧
      ActOutput s.written s.last (z.supply second) w := by
  obtain ⟨z, second, hz, cover, fresh, step, output⟩ := (Link.of_one run).previous hw
  obtain ⟨v, first, input, before, saved, clean, put, after⟩ := p.before hz
  exact ⟨v, z, first, second, input, before, saved, clean, put, after, hz, cover, fresh, step, output⟩

/-- Where no valuation is admitted there is nothing to go through. -/
theorem Permit.vacuous {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}
    (empty : ∀ v, prior v → ¬ CoversUnder σ st a v) : Permit st act a b prior := by
  refine .ordinary ?_
  cases act with
  | through => exact fun v hv cover => (empty v hv cover).elim
  | _ => trivial

/-- An act that goes through no valid reference is the second write of an
exchange whose record is of this very cut. -/
theorem Permit.pending {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}
    (permit : Permit st act a b prior) :
    Ordinary st a prior act ∨ ∃ s : Site σ, st = s.written ∧ act = s.last ∧ Nonempty (Pending s a prior) ∧
      ∀ v, prior v → CoversUnder σ st a v → SecondWrite s st v a b := by
  cases permit with
  | ordinary valid => exact .inl valid
  | finish s cut last pending write => exact .inr ⟨s, cut, last, ⟨pending⟩, write⟩

/-- A holder invalidated by the first edit stays invalid when the
second edit writes elsewhere. This uses the intermediate history, even
when the two locations carry identical values. -/
theorem SecondWrite.ended {s : Site σ} {st : State σ} {v : SValuation} {mid last : ArrivalAt σ}
    (write : SecondWrite s st v mid last) {r : String × String} (mem : r ∈ st.roots)
    {q : Place} (place : mid.place r.1 = some q) (away : q ≠ s.q)
    {h : Held} (held : mid.store.get? q = some h) (refers : h.targets.isNone = false)
    (ended : σ.refValid mid.history q.root = false) : σ.refValid last.history q.root = false := by
  have valid := (Bool.and_eq_true_iff.mp write.history).1
  simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq] at valid
  rcases valid r mem q place with eq | here
  · exact (away eq).elim
  rcases here h held with none_ | same
  · rw [refers] at none_
    cases none_
  · simpa only [ended, Bool.false_and] using same

end ExchangeOrigin

end Kernel
