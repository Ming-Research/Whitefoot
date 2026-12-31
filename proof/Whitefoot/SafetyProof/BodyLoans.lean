module

public import Whitefoot.DescribeProof.Forms.Unreferred
public import Whitefoot.SafetyProof.EntryRetained

/-! # References into frozen objects that a body forms [REF-1, SHARE-1, EXEC-4]

An entry's reference rests on a handle its caller keeps (`EntryPaths`). A
reference bound later, by a borrow, a call or a launch, rests on a handle the
strand that binds it can name, and that handle keeps the object for as long as
the reference is used. `BodyLoans` states this for one execution: where the
reference is bound some route keeps each frozen object it rests on, and the
same route keeps it at each later step that uses that binding of the
reference. It says nothing of a reference no step uses again, whose handle may
be gone.

It is a hypothesis here: the ownership program has to supply it. Together with
the entry's routes it gives every read of a frozen value through a reference
its source (`BodyLoans.row`, `BodyLoans.guard`).
-/

@[expose] public section


namespace Kernel.FrozenBorrow

open HandleOrder

variable {C P Ty : Type} [Code C P] {c : C} {env : Env} {z u : Machine P} {st : Strand P} {f : Frame P}
  {evs : List RowEvent} {ctl : Control P} {r : Root} {i : Nat} {ts : List Place} {b : RefSupport} {p : Place}
  {o : ObjId}

/-- Strand `st` runs a row of frame `f` at `u`, a step of an execution to
`z`. -/
structure RowTaken (c : C) (env : Env) (z u : Machine P) (st : Strand P) (f : Frame P) (evs : List RowEvent)
    (ctl : Control P) : Prop where
  taken : StepTaken c env z u st.id
  mem : st ∈ u.strands
  running : st.mode = .run
  idle : st.pending = []
  frames : ∃ callers, st.frames = f :: callers
  ran : ∃ store, execRow st.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl

/-- Strand `st` evaluates a guard's test at `u`, a step of an execution to `z`,
and the test reads `reads`. The row that began the statement read the
reference in `r` at an earlier machine. -/
structure TestTaken (c : C) (env : Env) (z u : Machine P) (st : Strand P) (f : Frame P) (r : Root)
    (reads : List Access) : Prop where
  taken : StepTaken c env z u st.id
  mem : st ∈ u.strands
  idle : st.pending = []
  frames : ∃ callers, st.frames = f :: callers
  evaluates : ∃ (x : ObjId) (h : Atomic) (seen : List (Held × Nat)) (next : P) (yes : Bool),
    st.mode = .atomic x h seen next ∧ seen.length = h.words.length ∧
    evalTest (h.held x) (h.test (seen.map (·.1))) u.store [] = .ok (yes, reads) ∧
    ∃ (v : Machine P) (y : Strand P) (evs : List RowEvent), y.id = st.id ∧
      RowTaken c env u v y f evs (.atomicBegin x h next) ∧ ReadIn (RowEvent.accesses evs) ⟨r, []⟩

/-- Each reference a step of an execution to `z` binds rests on frozen objects
that a route keeps for the strand which binds it. The same route keeps them at
each later step that reads a place under them through the reference, while the
root still holds what that step bound. -/
def BodyLoans (c : C) (env : Env) (z : Machine P) : Prop :=
  ∀ (m n : Machine P) (src : StepSource) (i : Nat) (e : Event) (r : Root) (ts : List Place) (b : RefSupport),
    StepOn c env z m n src → m.trace.size ≤ i → n.trace[i]? = some e → e.kind = .refBind r ts b →
    ∀ p, p ∈ ts ∨ p ∈ b.places → ∀ o, p.root = .frozen o →
    ∃ ls, Order.Retaining m src.concerns ls o ∧
      ∀ (u : Machine P) (st : Strand P) (f : Frame P), Reaches c env n u → lastBind u.trace r = some (i, ts, b) →
        (∀ evs ctl, RowTaken c env z u st f evs ctl → ReadIn (RowEvent.accesses evs) ⟨r, []⟩ →
          (∃ a ∈ RowEvent.accesses evs, p.covers a.place = true) → Order.Retaining u st.id ls o) ∧
        ∀ reads, TestTaken c env z u st f r reads →
          (∃ a ∈ reads, p.covers a.place = true) → Order.Retaining u st.id ls o

/-- The reference in `r` is one the entry received, and each frozen object it
rests on has a route that keeps it for strand `y` at `u`. -/
def EntryKeeps (c : C) (u : Machine P) (y : StrandId) (r : Root) : Prop :=
  ∀ x h, (x, h) ∈ (Code.entryStart (P := P) c).args → r = .binding (Code.entryStart (P := P) c).act x →
    ∀ p, p ∈ h.targets.getD [] ∨ p ∈ h.support.places → ∀ o, p.root = .frozen o → Order.Keeps u y o

/-- A reference the trace put into a root was bound at the start or by a step.
Whichever it was, a use of it finds a route. -/
theorem BodyLoans.keeps {y : StrandId} (loans : BodyLoans c env z) (entry : EntryKeeps c u y r)
    (reach : Reaches c env (Machine.start c) u) (on : Reaches c env u z)
    (last : lastBind u.trace r = some (i, ts, b)) (at_ : p ∈ ts ∨ p ∈ b.places) (root : p.root = .frozen o)
    (use : ∀ ls, (∃ n : Machine P, Reaches c env n u ∧
        ∀ (st : Strand P) (f : Frame P),
          (∀ evs ctl, RowTaken c env z u st f evs ctl → ReadIn (RowEvent.accesses evs) ⟨r, []⟩ →
            (∃ a ∈ RowEvent.accesses evs, p.covers a.place = true) → Order.Retaining u st.id ls o) ∧
          ∀ reads, TestTaken c env z u st f r reads →
            (∃ a ∈ reads, p.covers a.place = true) → Order.Retaining u st.id ls o) →
      Order.Retaining u y ls o) : Order.Keeps u y o := by
  obtain ⟨e, seen, kind⟩ := FormsProof.last_event last
  by_cases first : i < (Machine.start c : Machine P).trace.size
  · have there := HandlePlaces.at_start reach first seen
    have mem : e ∈ (Machine.start c : Machine P).trace.toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? there)
    rcases (Machine.start_event mem).2.2.2 with ⟨_, _, _, made | made⟩ | ⟨x, v, us, arg, targets, made⟩
    · rw [kind] at made
      cases made
    · rw [kind] at made
      cases made
    · rw [kind] at made
      obtain ⟨rfl, rfl, rfl⟩ := EvKind.refBind.inj made
      exact entry x v arg rfl p (by rw [targets]; exact at_) o root
  · obtain ⟨m, n, src, step, low, there⟩ := HandlePlaces.locate reach i e (Nat.le_of_not_lt first) seen
    obtain ⟨ls, _, later⟩ := loans m n src i e r ts b ⟨step.before, step.step, step.after.trans on⟩ low there kind
      p at_ o root
    exact ⟨ls, use ls ⟨n, step.after, fun st f => later u st f step.after last⟩⟩

/-- The borrowed case of `HandleSource` for a row: a read under a place that a
reference read in the row rests on. -/
theorem BodyLoans.row {prior rest : List Access} {a : Access} (loans : BodyLoans c env z)
    (entry : EntryKeeps c u st.id r) (row : RowTaken c env z u st f evs ctl)
    (last : lastBind u.trace r = some (i, ts, b)) (reads : ReadIn (RowEvent.accesses evs) ⟨r, []⟩)
    (split : RowEvent.accesses evs = prior ++ a :: rest) (at_ : p ∈ ts ∨ p ∈ b.places)
    (under : p.covers a.place = true) (root : a.place.root = .frozen o) (live : u.liveRoot o a.place.root = true) :
    HandleSource (Order.Keeps u st.id) u st f prior a.place := by
  obtain ⟨reach, v, step, on⟩ := row.taken
  have kept : Order.Keeps u st.id o :=
    loans.keeps entry reach (.step _ _ _ (.strand st.id) step on) last at_ ((ov_covers_iff.mp under).1.symm.trans root)
      fun _ ⟨_, _, uses⟩ => (uses st f).1 evs ctl row reads ⟨a, by rw [split]; simp, under⟩
  simp only [HandleSource, root] at live ⊢
  exact ⟨.inr kept, live⟩

/-- The borrowed case for the reads of a guard's test, whose strand already
counts as holding the statement's objects. -/
theorem BodyLoans.guard {reads prior : List Access} {a : Access} {held : List ObjId}
    (loans : BodyLoans c env z) (entry : EntryKeeps c u st.id r) (test : TestTaken c env z u st f r reads)
    (last : lastBind u.trace r = some (i, ts, b)) (mem : a ∈ reads) (at_ : p ∈ ts ∨ p ∈ b.places)
    (under : p.covers a.place = true) (root : a.place.root = .frozen o) (live : u.liveRoot o a.place.root = true) :
    HandleSource (Order.Keeps u st.id) u { st with holding := held } f prior a.place := by
  obtain ⟨reach, v, step, on⟩ := test.taken
  have kept : Order.Keeps u st.id o :=
    loans.keeps entry reach (.step _ _ _ (.strand st.id) step on) last at_ ((ov_covers_iff.mp under).1.symm.trans root)
      fun _ ⟨_, _, uses⟩ => (uses st f).2 reads test ⟨a, mem, under⟩
  simp only [HandleSource, root] at live ⊢
  exact ⟨.inr kept, live⟩

open _root_.Kernel.InOrder _root_.Kernel.InOrder.Numbering in
/-- What the entry receives keeps its objects at each machine an execution
without a taken permission reaches: `EntryPaths` and the write bound supply the
first half of the lemmas above. The parameter is one the entry's row names. -/
theorem EntryPaths.entryKeeps [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra} {m : Machine P}
    {body : Body Ty} {y : StrandId} (paths : EntryPaths body (Code.entryStart (P := P) R.code))
    (path : Reaches R.code env (Machine.start R.code) m)
    (reach : (inOrder R sizes m).Reached (InOrder.project (ofExtra sizes) R.nodeOf m))
    (at_ : R.prog[0]? = some body) (stored : StoredHandlesLive m) (same : Ordinary.Same m y [])
    (names : ∀ x, r = .binding (Code.entryStart (P := P) R.code).act x →
      (∃ t, (x, t, BindMode.ref) ∈ body.params) ∧ body.row.any (·.path.param == x) = true) :
    EntryKeeps R.code m y r := by
  intro x h arg is p mem o root
  obtain ⟨⟨t, param⟩, named⟩ := names x is
  exact paths.retaining path reach at_ stored same param arg named mem root

#print axioms BodyLoans.row
#print axioms BodyLoans.guard

end Kernel.FrozenBorrow
