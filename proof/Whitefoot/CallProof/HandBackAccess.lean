import Whitefoot.HandBack
import Whitefoot.CallProof.RowSources

/-!
# A binding handed back at member exit

Keep the access index separate from the event index. The read and the
following write use the same store. Only the write can add a binding
record. The receiver is the owner of the name, even if the strand
actually writes a redirected place.
-/

namespace Kernel.CallProof

variable {C P T : Type} [Code C P]

def handBackRead (reach : StrandReach) (x : ActId) (key : String) : Access :=
  { kind := .read, place := (Place.binding x key).redirectBy reach.redirect }

def handBackWrite (reach : StrandReach) (d : ActId) (key : String) : Access :=
  { kind := .write, place := (Place.binding d key).redirectBy reach.redirect }

/-- One occurrence in the successful row. A skipped write contributes
only the read. The suffix starts after this name's complete records. -/
def HandBackVisit (reach : StrandReach) (x d : ActId) (key : String)
    (evs : List RowEvent) (n : Nat) (a : Access) (now : Store) : Prop :=
  let rd := handBackRead reach x key
  let wr := handBackWrite reach d key
  ∃ (pre tail : List RowEvent) (v : Held),
    rd.defined now reach.holding = true ∧ now.get? rd.place = some v ∧
    ((HandBack.departing x v = true ∧ evs = pre ++ [.access rd none] ++ tail ∧
      n = (RowEvent.accesses pre).length ∧ a = rd) ∨
     (HandBack.departing x v = false ∧ wr.defined now reach.writeHolding = true ∧
      (∃ after, now.put wr.place (some v) = some after) ∧
      evs = pre ++ [.access rd none] ++ RowEvent.ofWrite wr wr.place v ++ tail ∧
      ((n = (RowEvent.accesses pre).length ∧ a = rd) ∨
       (n = (RowEvent.accesses pre).length + 1 ∧ a = wr))))

/-- Every edge between the receiving activation and the departing
member must come from a site, including sites run in order. -/
inductive HandBackPath (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat)
    (d : ActId) : ActId → Prop
  | self : HandBackPath c env ms t d d
  | launch {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {child : ActId}
      {members : List (P × List (String × Held))} {cells : List Cell} {next : P} :
      HandBackPath c env ms t d g.act →
      BeginsAt c env (ms j) s st g (ms (j + 1)) child →
      AtSite c (ms j) st g members cells next → j < t →
      HandBackPath c env ms t d child

/-- The inputs already available in the row case of base_cause. -/
structure HandBackAt (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (t n : Nat) (s : StrandId) (st : Strand P) (fr : Frame P) (name : String)
    (owner : String → ActId) (names : List String) (store : Store) (evs : List RowEvent)
    (a : Access) (now : Store) : Prop where
  running : RunningFrame c env (ms t) s st fr
  marked : r.memberEnd fr.point = some name
  shape : Code.rowAt c fr.point fr.act = Row.handBackEach fr.act owner names
  trace : execRow st.reach (Row.handBackEach (P := P) fr.act owner names) (ms t).store [] =
    .ok store evs (.ret [])
  index : (RowEvent.accesses evs)[n]? = some a
  before : rowStoreBefore c (ms t) st fr n = some now

/-- Local producer obligation. Identify the actual name and establish
its owner from the member bindings on this history. No PassedTo test
discards private reads or redirected occurrences here. -/
def HandBackSources (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (t : Nat) : Prop :=
  ∀ s st fr name owner names store evs n a now,
    HandBackAt c r env ms t n s st fr name owner names store evs a now →
    ∃ key ∈ names, HandBackVisit st.reach fr.act (owner key) key evs n a now ∧
      HandBackPath c env ms t (owner key) fr.act

/-- Alternative to a contributing node at the original occurrence.
Use the same witness for every enclosing layer. -/
def PassedHandBack (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (t n : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
  ∃ st fr name owner names store evs now,
    HandBackAt c r env ms t n s st fr name owner names store evs a now ∧ fr.act = x ∧
    ∃ key ∈ names, HandBackVisit st.reach x (owner key) key evs n a now ∧
      HandBackPath c env ms t (owner key) x ∧
      a = handBackWrite st.reach (owner key) key ∧ a.place = Place.binding (owner key) key

variable {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P}
  {p t n : Nat} {s : StrandId} {a : Access} {x d A : ActId}

theorem HandBackPath.begun (path : HandBackPath c env ms t d x) (lt : t < p) :
    BegunFrom c env ms p d x := by
  induction path with
  | self => exact .self
  | launch _ begins _ earlier ih => exact .step ih begins (Nat.lt_trans earlier lt)

/-- A passed occurrence cannot be a private read, even when it is
the read immediately preceding a write to another activation. -/
theorem HandBackSources.passed (src : HandBackSources c r env ms t)
    {st fr name owner names store evs now}
    (h : HandBackAt c r env ms t n s st fr name owner names store evs a now)
    (passed : PassedTo c env r ms p fr.act t a.place) :
    PassedHandBack c r env ms t n s fr.act a := by
  obtain ⟨key, mem, visit, path⟩ := src s st fr name owner names store evs n a now h
  have actual : ∀ q, a.place = st.reached q → a.place = q := by
    intro q eq
    rcases reached_or_copy h.running.1 (running_mem h.running).1 q with same | copy
    · exact eq.trans same
    · exact (passed.1 (eq.symm ▸ copy)).elim
  have noRead : a ≠ handBackRead st.reach fr.act key := by
    intro eq
    have place := actual (Place.binding fr.act key) (congrArg Access.place eq)
    exact passed.not_own (d := fr.act) (x := key) (congrArg Place.root place) .self
  refine ⟨st, fr, name, owner, names, store, evs, now, h, rfl, key, mem, visit, path, ?_⟩
  obtain ⟨_, _, _, _, _, skip | put⟩ := visit
  · exact (noRead skip.2.2.2).elim
  rcases put.2.2.2.2 with read | write
  · exact (noRead read.2).elim
  exact ⟨write.2, actual (Place.binding (owner key) key) (congrArg Access.place write.2)⟩

/-- At a layer where the same write still counts as passed, the
receiver is strictly above that layer. At the receiver itself or
above it, PassedTo.not_own applies instead. -/
theorem HandBackPath.receiver (path : HandBackPath c env ms t d x)
    (run : RunTo c env ms p) (lt : t < p) (below : BegunFrom c env ms p A x)
    (passed : PassedTo c env r ms p A t a.place) {key : String}
    (place : a.place = Place.binding d key) :
    BegunFrom c env ms p d A ∧ ¬ BegunFrom c env ms p A d := by
  have outside : ¬ BegunFrom c env ms p A d :=
    passed.not_own (d := d) (x := key) (congrArg Place.root place)
  exact ⟨(begun_linear run (path.begun lt) below).resolve_left outside, outside⟩

/-- Recover the actual launch at any intervening layer. In particular
the alternative cannot replace a node at an ordinary call. -/
theorem HandBackPath.layer (path : HandBackPath c env ms t d x)
    (run : RunTo c env ms p) (lt : t < p) (below : BegunFrom c env ms p A x)
    (outside : ¬ BegunFrom c env ms p A d) :
    ∃ j s st g members cells next, j < t ∧
      BeginsAt c env (ms j) s st g (ms (j + 1)) A ∧ AtSite c (ms j) st g members cells next ∧
      HandBackPath c env ms t d g.act := by
  induction path with
  | self => exact (outside below).elim
  | launch prior begins site earlier ih =>
    rcases begun_pred run below begins (Nat.lt_trans earlier lt) with rfl | above
    · exact ⟨_, _, _, _, _, _, _, earlier, begins, site, prior⟩
    · exact ih above

end Kernel.CallProof
