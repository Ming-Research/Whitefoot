module

public import Whitefoot.DescribeProof.Expressions.Evaluated
public import Whitefoot.DescribeProof.Forms.Stores
public import Whitefoot.MachineKeyProof
public import Whitefoot.OwnProofs.GuardReads
public import Whitefoot.OwnProofs.WaitingValid

/-!
# The test of a guard walks its expression (part L8, #2153)

The guard of an atomic statement is walked by its test, at the machine that
tests it and beside an arrival whose store holds the same (`FormsProof.Alike`),
though not as one list. `guardWalking` is the test as `Walking` has it. A read
of the test is one of the statement's (`GuardReads.attempts_checked`), so it is
defined, and a binding it reads that holds a reference is valid in the trace.
What takes a place, or writes, the test refuses itself.

The header of the statement the strand waits at is the one its source gives it
(`waitingHeader_of_rows`), but for the objects beside its target, which the row
read, and its whole test is checked (`guard_checked`). The
link to the typed guard tree uses `GuardPositions` in `Guards.lean` (#2225).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open Others

/-- The continuation in `atomicHeader` after the guard's expression. -/
def guardResult : Held → Row Bool
  | .owned (.agg false 1 .nil) => .finish (.goto true)
  | .owned (.agg false 0 .nil) => .finish (.goto false)
  | _ => .outside "a guard that is no Bool"

/-! ## How a test's walk ends -/

section Ends

variable {α β : Type} {holding : List ObjId} {s s' : Store}

/-- The value of a test's walk is one, whatever the row does after it. -/
theorem TestWalks.unique {W : (α → Row Bool) → Row Bool} {e e' : WalkEnd α} (h : TestWalks holding s W e)
    (h' : TestWalks holding s W e') :
    match e, e' with
    | .gives t _ x, .gives t' _ x' => t = t' ∧ x = x'
    | .stops why, .stops why' => why = why'
    | _, _ => False := by
  cases e with
  | gives t es x =>
    cases e' with
    | gives t' es' x' =>
      refine ⟨h.1.trans h'.1.symm, ?_⟩
      refine Classical.byContradiction fun ne => ?_
      obtain ⟨_, one⟩ := h.2 (fun y => .outside (@ite _ (y = x) (Classical.propDecidable _) "a" "b")) []
      obtain ⟨_, two⟩ := h'.2 (fun y => .outside (@ite _ (y = x) (Classical.propDecidable _) "a" "b")) []
      have told := one.symm.trans two
      have ne : ¬ x' = x := fun e => ne e.symm
      simp [rowTest, evalTest, ne] at told
    | stops why =>
      obtain ⟨_, one⟩ := h.2 (fun _ => .finish (.goto true)) []
      have told := one.symm.trans (h' (fun _ => .finish (.goto true)) [])
      simp [rowTest, evalTest] at told
  | stops why =>
    cases e' with
    | gives t' es' x' =>
      obtain ⟨_, one⟩ := h'.2 (fun _ => .finish (.goto true)) []
      have told := one.symm.trans (h (fun _ => .finish (.goto true)) [])
      simp [rowTest, evalTest] at told
    | stops why' =>
      have told := (h (fun _ => .finish (.goto true)) []).symm.trans (h' (fun _ => .finish (.goto true)) [])
      exact Except.error.inj told

theorem TestWalks.bind {evs : List RowEvent} {W : (α → Row Bool) → Row Bool} {V : α → (β → Row Bool) → Row Bool}
    {x : α} {e : WalkEnd β} (first : TestWalks holding s W (.gives s' evs x)) (second : TestWalks holding s' (V x) e) :
    TestWalks holding s (fun k => W fun y => V y k) (e.after evs) := by
  obtain ⟨rfl, first⟩ := first
  cases e with
  | gives t es y =>
    refine ⟨second.1, fun k acc => ?_⟩
    obtain ⟨mid, one⟩ := first (fun y => V y k) acc
    obtain ⟨last, two⟩ := second.2 k mid
    exact ⟨last, one.trans two⟩
  | stops why =>
    intro k acc
    obtain ⟨mid, one⟩ := first (fun y => V y k) acc
    exact one.trans (second k mid)

/-- A read that is defined, of no one-word cell, gives what the place holds. -/
theorem testWalks_read {p : Place} {x : Held} (cell : ∀ w, p.root ≠ .word w)
    (defined : ({ kind := .read, place := p } : Access).defined s holding = true) (there : s.get? p = some x) :
    TestWalks holding s (fun k => .read p k) (.gives s [] x) := by
  refine ⟨rfl, fun k acc => ⟨acc ++ [{ kind := .read, place := p }], ?_⟩⟩
  cases root : p.root with
  | word w => exact absurd root (cell w)
  | _ => simp only [rowTest, evalTest, root, defined, there]

end Ends

/-! ## The walk of a guard -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {prior : List (Machine SourcePt)} {o : ObjId} {objects : List ObjId} {E : Prop}

/-- What a check of a test's reads gives of each: it is defined, and of no
one-word cell, and where it is of a whole binding of the activation that holds
a reference, the reference is valid. -/
def ReadsGood (m : Machine SourcePt) (f : Frame SourcePt) (objects : List ObjId) (check : Test → List Access → Bool) : Prop :=
  ∀ q k acc, check (.read q k) acc = true → (∀ w, q.root ≠ .word w) ∧
    ({ kind := .read, place := q } : Access).defined m.store objects = true ∧
    ∀ y held, q = Place.binding f.readAct y → m.store.get? q = some held → held.targets = none ∨
      Kernel.refValid m.trace (.binding f.readAct y) = true

/-- The test of a guard stands before `row`, beside an arrival whose store
holds the same and that has the references valid in the trace. -/
structure GuardAt (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (objects : List ObjId) (check : Test → List Access → Bool) (row : Row Bool) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) : Prop where
  checked : ∃ acc, (rowTest row).attemptsAll objects check m.store acc = true
  same : FormsProof.Alike m.store a.store
  valid : ValidWith m s f.readAct [] st a

/-- The next read of a checked test. -/
theorem checked_read {check : Test → List Access → Bool} (good : ReadsGood m f objects check) {p : Place}
    {k : Held → Row Bool} {acc : List Access}
    (all : (rowTest (.read p k)).attemptsAll objects check m.store acc = true) :
    (∀ w, p.root ≠ .word w) ∧ ({ kind := .read, place := p } : Access).defined m.store objects = true ∧
      (∀ y held, p = Place.binding f.readAct y → m.store.get? p = some held → held.targets = none ∨
        Kernel.refValid m.trace (.binding f.readAct y) = true) ∧
      ∃ x, m.store.get? p = some x ∧
        (rowTest (k x)).attemptsAll objects check m.store (acc ++ [{ kind := .read, place := p }]) = true := by
  have first : check (.read p fun h => rowTest (k h)) acc = true := by
    simp only [rowTest, Test.attemptsAll, Bool.and_eq_true] at all
    exact all.1
  obtain ⟨cell, defined, valid⟩ := good _ _ _ first
  refine ⟨cell, defined, valid, ?_⟩
  have holds : m.store.holds p = true := by
    have parts := defined
    unfold Access.defined at parts
    simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts).1).2
  obtain ⟨x, get⟩ := Option.isSome_iff_exists.mp holds
  refine ⟨x, get, ?_⟩
  cases root : p.root with
  | word w => exact absurd root (cell w)
  | _ =>
    simp only [rowTest, Test.attemptsAll, root, defined, get, Bool.and_eq_true] at all
    exact all.2

/-- A read is defined alike in two stores that hold the same. -/
theorem alike_defined {t : Store} (same : FormsProof.Alike m.store t) (p : Place) :
    ({ kind := .read, place := p } : Access).defined t objects =
      ({ kind := .read, place := p } : Access).defined m.store objects := by
  have exists_ : t.placeExists p = m.store.placeExists p := same.placeExists p.path trivial
  have holds : t.holds p = m.store.holds p := same.holds p.path trivial
  unfold Access.defined
  dsimp only
  rw [exists_, holds]

/-- The references valid in the trace that a state's roots hold are valid at
the arrival. -/
theorem valid_of_trace {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    (valid : ValidWith m s f.readAct [] st a) {root : String} (inside : ∃ ver, (root, ver) ∈ st.roots)
    (now : Kernel.refValid m.trace (.binding f.readAct root) = true) :
    (R.setting src).refValid a.history (.binding f.readAct root) = true := by
  obtain ⟨ver, mem⟩ := inside
  have trace : (m.emit s (([] : List RowEvent).map RowEvent.toEvKind)).trace = m.trace := by
    unfold Machine.emit
    split
    · simp
    · rfl
  have kept := List.all_eq_true.mp valid (root, ver) mem
  rw [trace, now] at kept
  simpa using kept

/-- A guard's test walks the guard's expression. -/
def guardWalking (check : Test → List Access → Bool) (good : ReadsGood m f objects check) :
    Walking (R.setting src) Bool f.readAct E where
  Ends := fun t W e => TestWalks objects t W e
  Stands := fun row _ st a => GuardAt R src m s f objects check row st a
  Left := fun _ _ _ a _ a1 => a1 = a
  Edge := EdgeOf R src m prior s f
  where_ := fun p => p
  here := fun _ _ => ⟨rfl, fun _ acc => ⟨acc, rfl⟩⟩
  outside := fun _ _ _ _ => rfl
  bind := TestWalks.bind
  bind_stops := fun walk _ acc => walk _ acc
  stands_kept := fun row roots => ⟨row.checked, row.same, validWith_kept row.valid roots⟩
  left_kept := fun _ _ => rfl
  left_after := fun first second => second.trans first
  edge_after := fun rootless _ => EdgeOf.after rootless
  edge_first := EdgeOf.first
  stays := fun _ => rfl
  read := by
    intro p k acc st a row
    obtain ⟨reads, all⟩ := row.checked
    obtain ⟨cell, defined, valid, x, get, next⟩ := checked_read good all
    have there : a.store.get? p = some x := (row.same.get? p.path trivial).trans get
    have exists_ : a.store.placeExists p = true := by
      have parts := defined
      unfold Access.defined at parts
      exact (row.same.placeExists p.path trivial).trans
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts).1).1
    refine .inr ⟨[], x, x, there, exists_, testWalks_read cell (by rw [alike_defined row.same]; exact defined) there, .refl x,
      ⟨⟨_, next⟩, row.same, row.valid⟩, fun _ _ => rfl, fun root below at_ inside place => ?_⟩
    have at_ : p = ⟨.binding f.readAct root, below⟩ := at_
    subst at_
    unfold holderValid
    rw [place, Option.all_some]
    cases now : a.store.get? (Place.binding f.readAct root) with
    | none => rfl
    | some held =>
      rw [Option.all_some, Bool.or_eq_true]
      cases below with
      | nil =>
        have now : m.store.get? (Place.binding f.readAct root) = some held :=
          (row.same.get? [] trivial).symm.trans now
        rcases valid root held rfl now with none_ | valid
        · exact .inl (by rw [none_]; rfl)
        · exact .inr (valid_of_trace row.valid inside valid)
      | cons i rest =>
        have now : a.store.root? (.binding f.readAct root) = some held := now
        cases held with
        | owned v => exact .inl rfl
        | _ => simp [Store.get?, now] at there
  consume := fun _ =>
    .inl ⟨"a guard that writes, consumes or claims", by decide +kernel, fun _ _ => rfl⟩

/-- The end a guard's test has is what `WalkTaken` asks of the one a statement
names. -/
theorem Evaluated.testTaken {α : Type} {check : Test → List Access → Bool} {good : ReadsGood m f objects check}
    {W : (α → Row Bool) → Row Bool} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {acc : List RowEvent}
    {k : α → Row Bool} {acts : List (Act (R.setting src))} {says : Says (R.setting src) α} {like : α → α → Prop}
    {target : List ActPath}
    (walked : Evaluated (guardWalking (R := R) (src := src) (s := s) (prior := prior) (E := E) check good) W k acts says
      like target acc st a held)
    {fin : WalkEnd α} (walk : TestWalks objects a.store W fin) :
    WalkTaken st acts a held (fun _ a1 => a1 = a) (says (st.applyAll acts)) target fin := by
  obtain ⟨fin', here, taken⟩ := walked.taken
  have one := TestWalks.unique here walk
  cases fin' with
  | gives t es x =>
    cases fin with
    | gives t' es' x' =>
      obtain ⟨rfl, rfl⟩ := one
      obtain ⟨b, out, acts, store, left, value⟩ := taken
      exact ⟨b, out, acts, store, left, value⟩
    | stops why => exact False.elim one
  | stops why =>
    cases fin with
    | gives t' es' x' => exact False.elim one
    | stops why' =>
      have one : why = why' := one
      subst one
      exact taken

/-! ## Where the test begins -/

/-- The test of the statement a strand waits at is checked at every read, where
no other strand holds an object of the statement: the header is the source's,
but for the objects beside the target, which the row reads, and names no
one-word cell. -/
theorem guard_checked (h : RunsAt w permits src env start received m) (tries : AttemptsMatch w src env start received)
    (live : m.ended = none)
    (found : m.strand? s = some strand) (idle : strand.pending = []) {header : Atomic} {seen : List (Held × Nat)}
    {next : SourcePt} {callers : List (Frame SourcePt)} (mode : strand.mode = .atomic o header seen next)
    (frames : strand.frames = f :: callers)
    (alone : (header.held o).any (fun i => m.strands.any fun y => y.id != strand.id && y.holding.contains i) = false) :
    header = { atomicHeaderAt (R.params src) (R.source src) f.point f.readAct with beside := header.beside } ∧
      ∃ check, ReadsGood m f (header.held o) check ∧
        ((atomicHeaderAt (R.params src) (R.source src) f.point f.readAct).test (seen.map (·.1))).attemptsAll
          (header.held o) check m.store [] = true := by
  have mem : strand ∈ m.strands := List.mem_of_find?_eq_some found
  have own : f.readAct = f.act := read_own h.toLandsAt found (by rw [frames]; exact List.mem_cons_self)
  have same : header =
      { atomicHeaderAt (R.params src) (R.source src) f.point f.readAct with beside := header.beside } := by
    obtain ⟨g, rest, stack, same⟩ := waitingHeader_of_rows (c := R.started src start received)
      (SiteCode.givesHeaders (R.code src)) h.reaches mem mode
    rw [frames] at stack
    cases stack
    rw [own]
    rw [(R.code src).headerAt_source
      (never_member h.toLandsAt found (by rw [frames]; exact List.mem_cons_self))] at same
    exact same
  obtain ⟨good, run⟩ := h.owned
  have words : header.words[seen.length]? = none := by
    rw [same]
    show (atomicHeaderAt (R.params src) (R.source src) f.point f.readAct).words[seen.length]? = none
    rw [atomicHeaderBy_words]
    rfl
  obtain ⟨check, all, each⟩ := GuardReads.attempts_checked good tries.headers h.ownership.named live Realized.run_calm found
    idle mode words alone frames
  have test : header.test = (atomicHeaderAt (R.params src) (R.source src) f.point f.readAct).test := by
    have tests := congrArg Atomic.test same
    exact tests
  refine ⟨same, check, fun q k acc ok => ?_, by rw [← test]; exact all⟩
  obtain ⟨cell, defined, valid⟩ := each q k acc ok
  refine ⟨cell, defined, fun y held at_ get => ?_⟩
  rw [own] at at_ ⊢
  rcases valid y held at_ get with none_ | valid | begins
  · exact .inl none_
  · exact .inr valid
  · exact .inr (atomicBindingValid good run mem mode frames begins)

end DescribeProof
end Kernel
