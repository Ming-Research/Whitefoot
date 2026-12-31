module

public import Whitefoot.DescribeProof.Forms.Counted
public import Whitefoot.DescribeProof.Forms.Holes
public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.Forms.Writing

/-!
# A row that takes a result out of its slot (part L8, #2122)

A statement whose value a call returned, or that made an object, goes on at its
phase 1, where its row first takes the value out of the hidden binding that
holds it: by a read or, of a type without copy, by a consumption [OWN-16]. No
act of its edge names that binding, so from there on the row's store is the
arrival's but for the slot (`Past`). No root of the state is a slot and no
reference selects a place of one, so the acts are taken as though the value had
stayed.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StrandLocal DescribeProof.Formed

section Take

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {acc : List RowEvent}
  {x : String} {s0 : Store}

variable (R src m f) in
/-- The name `x` is one the construct table keeps for itself, and no reference
the trace holds or the row makes selects a place of that binding. -/
structure SlotFree (strand : Strand SourcePt) (x : String) : Prop where
  reserved : ¬ OpenName x
  trace : Unreferred m.trace (.binding f.readAct x)
  records : ∀ next t acc, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next t acc →
    RefsApart (.binding f.readAct x) acc

/-- The record of the taking of a value out of the slot of the binding `x`. -/
abbrev takenRecord (act : ActId) (x : String) : RowEvent :=
  .access { kind := .consume, place := Place.binding act x } none

/-- The record of the slot's taking changes which references are valid nowhere. -/
theorem taken_valid {strand : Strand SourcePt} {row : Row SourcePt} (free : SlotFree R src m f strand x)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row s0 acc) (q : Root) :
    Kernel.refValid (m.emit s ((acc ++ [takenRecord f.readAct x]).map RowEvent.toEvKind)).trace q =
      Kernel.refValid (m.emit s (acc.map RowEvent.toEvKind)).trace q := by
  refine valid_records_apart (x := .binding f.readAct x) (r := q) [takenRecord f.readAct x] (fun ev mem => ?_)
    (unreferred_emit free.trace (free.records _ _ _ path)) fun q ts b mem => ?_
  · rw [List.mem_singleton.1 mem]
    exact .inr rfl
  · cases List.mem_singleton.1 mem

/-- A return needs only the comparison outside the slot. An operand
evaluated later can also use Emptied when the slot held an owner. -/
structure TakenSlot (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (st0 : State (R.setting src)) (strand : Strand SourcePt) (x : String)
    (row : Row SourcePt) (acc : List RowEvent) (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src))
    (t : Store) : Prop where
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row t acc
  valid : ValidAs m s f.readAct acc (st0.applyAll done) a
  entries : EntriesValidAs m s f.readAct acc (st0.applyAll done) a
  store : t = a.store ∨ t = a.store.setRoot (.binding f.readAct x) none

theorem TakenSlot.aside {row : Row SourcePt} (past : TakenSlot R src m s f st0 strand x row acc done a s0) :
    Beside f.readAct [x] a.store s0 := by
  rcases past.store with same | empty
  · rw [same]
    exact .refl _
  · rw [empty]
    exact ⟨fun r off => Store.root?_setRoot_other _ _ (off x List.mem_cons_self), fun _ _ _ => Iff.rfl⟩

/-- The strand's row past the taking of a value out of its slot. -/
theorem Stood.taken_slot {strand : Strand SourcePt} {k : Held → Row SourcePt} (free : SlotFree R src m f strand x)
    (stood : Stood R src m s f st0 strand (.consume (Place.binding f.readAct x) k) acc done a) {h : Held} {t : Store}
    (move : RowAdvance strand.reach (.consume (Place.binding f.readAct x) k) a.store
      { kind := .consume, place := Place.binding f.readAct x } [takenRecord f.readAct x] (k h) t)
    (is : t = a.store.setRoot (.binding f.readAct x) none) :
    TakenSlot R src m s f st0 strand x (k h) (acc ++ [takenRecord f.readAct x]) done a t where
  path := .step stood.path move
  valid := fun r mem => (stood.valid r mem).trans (taken_valid free stood.path (.binding f.readAct r.1)).symm
  entries := fun r mem =>
    (stood.entries r mem).trans (taken_valid free stood.path (.binding f.readAct (entryName r.1))).symm
  store := .inr is

/-- The taking of a value out of its slot. -/
theorem does_take_slot (plain : strand.reach.redirect = []) {copy : Option Bool} {k : Held → Row SourcePt} {Site : Prop}
    {Post : Store → List RowEvent → Control SourcePt → Prop} (free : SlotFree R src m f strand x)
    (stood : Stood R src m s f st0 strand (takeOne (Place.binding f.readAct x) copy k) acc done a)
    (rest : ∀ h s0 acc, a.store.get? (Place.binding f.readAct x) = some h →
      TakenSlot R src m s f st0 strand x (k h) acc done a s0 → Does strand.reach Post Site (k h) s0 acc) :
    Does strand.reach Post Site (takeOne (Place.binding f.readAct x) copy k) a.store acc := by
  cases copy with
  | none => exact does_outside fun owner => absurd owner (by decide +kernel)
  | some copy =>
    cases copy with
    | true =>
      exact does_read plain stood fun h acc got stood => rest h a.store acc got ⟨stood.path, stood.valid, stood.entries, .inl rfl⟩
    | false =>
      have same : (Place.binding f.readAct x).redirectBy strand.reach.redirect = Place.binding f.readAct x := by
        rw [plain]
        rfl
      have stood : Stood R src m s f st0 strand (.consume (Place.binding f.readAct x) k) acc done a := stood
      show Does strand.reach Post Site (.consume (Place.binding f.readAct x) k) a.store acc
      have untaken : ∀ why, "a consumption of a place that does not exist, holds no value or does not admit it" = why →
          stuckOwner why = some .operations → Site := fun why eq owner => absurd (eq ▸ owner) consume_reason
      cases hd : ({ kind := .consume, place := Place.binding f.readAct x } : Access).defined a.store
          strand.reach.writeHolding with
      | false =>
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
        · cases eq
        · exact untaken why (RowResult.stuck.inj eq)
      | true =>
        cases hg : a.store.get? (Place.binding f.readAct x) with
        | none =>
          refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg] at eq
          · cases eq
          · exact untaken why (RowResult.stuck.inj eq)
        | some h =>
          obtain ⟨t, hp, is⟩ : ∃ t, a.store.put (Place.binding f.readAct x) none = some t ∧
              t = a.store.setRoot (.binding f.readAct x) none := ⟨_, rfl, rfl⟩
          have move : RowAdvance strand.reach (.consume (Place.binding f.readAct x) k) a.store
              { kind := .consume, place := Place.binding f.readAct x }
              [.access { kind := .consume, place := Place.binding f.readAct x } none] (k h) t :=
            .consume (mark := false) (by rw [same]) hd hg hp
          have rest := rest h t _ hg (stood.taken_slot free move is)
          refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;>
            simp only [execRow, same, hd, hg, hp, Bool.false_eq_true, ↓reduceIte] at eq
          · exact rest.1 t' events c eq
          · exact rest.2 why eq

/-- The taking of a value out of its slot. -/
theorem does_take (plain : strand.reach.redirect = []) {copy : Option Bool} {k : Held → Row SourcePt} {Site : Prop}
    {Post : Store → List RowEvent → Control SourcePt → Prop} (free : SlotFree R src m f strand x)
    (owned : ∀ h, a.store.get? (Place.binding f.readAct x) = some h → h.targets = none)
    (stood : Stood R src m s f st0 strand (takeOne (Place.binding f.readAct x) copy k) acc done a)
    (rest : ∀ h s0 acc, a.store.get? (Place.binding f.readAct x) = some h →
      Past R src m s f st0 strand x (k h) acc done a s0 → Does strand.reach Post Site (k h) s0 acc) :
    Does strand.reach Post Site (takeOne (Place.binding f.readAct x) copy k) a.store acc := by
  refine does_take_slot plain free stood fun h t events got past =>
    rest h t events got ⟨past.path, past.valid, past.entries, ?_⟩
  rcases past.store with same | empty
  · rw [same]
    exact .refl _ _
  · rw [empty]
    exact ⟨⟨fun r ne => Store.root?_setRoot_other _ _ ne, fun _ _ _ => Iff.rfl⟩,
      .inl ⟨Store.root?_setRoot_self _ _ _, owned⟩, rfl⟩

/-- No root leaves scope where a test's row goes on, the bindings `established`
of its own among them or not. -/
theorem target_quiet_with {fn : SourceFn} {pos : SPos} {stmt : Tree} {phase i : Nat} {established : List String}
    {target : Option Arrival} {q : Arrival} (quiet : leavingRootsBy posInfo fn pos phase pos (leavePhase i) [] = [])
    (h : testTarget posInfo fn pos phase established stmt i target = some q) :
    leavingRootsBy posInfo fn pos phase q.1.1 q.1.2 [] = [] := by
  unfold testTarget at h
  obtain ⟨t, _, eq⟩ := Option.map_eq_some_iff.1 h
  dsimp only at eq
  split at eq
  · rename_i goes
    rw [← eq]
    have empty := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 goes).1
    rw [← List.append_nil established, leaving_append] at empty
    exact (List.append_eq_nil_iff.1 empty).2
  · rw [← eq]
    exact quiet

/-- The end of a test's row past its slot. -/
theorem past_goOn {r : StrandReach} {Site : Prop} {fn : SourceFn} {P : SourcePt} {stmt : Tree} {k i : Nat}
    {established : List String} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {row : Row SourcePt}
    (past : Past R src m s f st0 strand x row acc done a s0) (reserved : ¬ OpenName x)
    (unnamed : ∀ r ∈ (st0.applyAll done).roots, r.1 ≠ x)
    (stays : leavesAtomic fn.body P.pos P.pos (leavePhase i) = false)
    (quiet : leavingRootsBy posInfo fn P.pos P.phase P.pos (leavePhase i) [] = [])
    (within : Within done) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : Along R src m prior s f st0 inputs done a held)
    (made : ∀ e ∈ mkEdge fn P [] k (testTarget posInfo fn P.pos P.phase established stmt i target) done none owns,
      e ∈ es) :
    Does r (Went R src m prior s f st0 inputs r es) Site
      (goOn P (testTarget posInfo fn P.pos P.phase established stmt i target)) s0 acc := by
  cases h : testTarget posInfo fn P.pos P.phase established stmt i target with
  | none => exact does_outside fun owner => absurd owner normalExit_apart
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    have fixed := target_through stays h
    have empty := target_quiet_with quiet h
    rw [h] at made
    let e : SymEdge (R.setting src) :=
      { src := P, k, dst := { fn := P.fn, pos, phase }, passed,
        acts := done ++ (leavingRootsBy posInfo fn P.pos P.phase pos phase []).map Act.leave, owns }
    have acts : e.acts = done ++ ([] ++ []).map Act.leave := by
      show done ++ (leavingRootsBy posInfo fn P.pos P.phase pos phase []).map Act.leave = _
      simp only [empty, List.append_nil]
    refine does_finish ⟨e, made e ?_, rfl, rfl, within.opens acts, done, [], [], [], [x], a, held, {
      along, places
      acts := ⟨_, acts, .refl _⟩
      early := fun _ mem => (within.leaves mem).elim
      leaves := fun _ root _ eq => (within.leaves (root := root) (by rw [eq]; simp)).elim
      bound := fun _ h => by simp at h
      extras := fun _ h => by cases h
      leads := .inl ⟨.inl rfl, rfl⟩
      hidden := fun _ h => by cases h
      left := past.leaves reserved unnamed }⟩
    unfold mkEdge
    rw [Option.map_some, fixed]
    exact List.mem_singleton.2 rfl

end Take

/-! ## A test of a value a call returned -/

/-- The point a statement is resumed at has the bindings of its first. -/
theorem resumed_same {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (k : Nat) :
    leavingRootsBy posInfo fn pos 1 pos (leavePhase k) [] = leavingRootsBy posInfo fn pos 0 pos (leavePhase k) [] := by
  have info : ∃ pi, posInfo fn pos = some pi := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl⟩
  obtain ⟨pi, info⟩ := info
  have scope : pointScopeBy posInfo fn pos 1 = pointScopeBy posInfo fn pos 0 := by
    unfold pointScopeBy
    simp [leavePhase, info]
  have far : (leavePhase k == 1) = false := by
    unfold leavePhase
    exact beq_eq_false_iff_ne.2 (by omega)
  unfold leavingRootsBy
  rw [scope]
  simp [far, show ¬ leavePhase 0 ≤ 1 by decide, show ¬ leavePhase 0 ≤ 0 by decide]

/-- A resumed test goes to a phase of its own with every binding in scope. -/
theorem resumed_quiet {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (test : s0.stmt.prod = "if_stmt" ∨ (valueForm? s0.stmt).isSome = true) (k : Nat) :
    leavingRootsBy posInfo fn pos 1 pos (leavePhase k) [] = [] :=
  (resumed_same stands k).trans (test_quiet stands test k)

section Test

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {acc : List RowEvent}

/-- A row that takes its condition's value out of a slot and branches on it. -/
theorem taken_test {P : SourcePt} (row : AtRow R src env entryStart m prior s f st0 strand fn P pi rd fuel written)
    {x v yes no : String} {copy : Option Bool} {established : List String} {first other : Option Arrival}
    (stays : ∀ k, leavesAtomic fn.body P.pos P.pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn P.pos P.phase P.pos (leavePhase k) [] = [])
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn P pi.stmt rd fuel =
      mkEdge fn P [] 0 (testTarget posInfo fn P.pos P.phase established pi.stmt 0 first) [.branch v true yes] none [] ++
        mkEdge fn P [] 1 (testTarget posInfo fn P.pos P.phase established pi.stmt 1 other) [.branch v false no] none [])
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo P f.readAct fn pi =
      takeOne (Place.binding f.readAct x) copy
        (branchRow P (testTarget posInfo fn P.pos P.phase established pi.stmt 0 first)
          (testTarget posInfo fn P.pos P.phase established pi.stmt 1 other)))
    (typed : st0.tyOf (st0.canon v) = some (R.setting src).truth) (free : SlotFree R src m f strand x)
    (owned : ∀ h, a.store.get? (Place.binding f.readAct x) = some h → h.targets = none)
    (unnamed : ∀ r ∈ st0.roots, r.1 ≠ x)
    (slot : ∀ h, a.store.get? (Place.binding f.readAct x) = some h → ∀ w, held w →
      CoversUnder (R.setting src) st0 a w → contentIn (evalAll (R.setting src) w st0) (st0.canon v) = some h)
    (begun : Begun R src m prior s f st0 inputs strand fn P pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn P pi rd fuel a.store acc := by
  unfold Takes
  have stood := begun.stood
  rw [steps] at stood
  rw [edges, steps]
  refine does_take row.plain free owned stood fun h s0 acc got past => ?_
  have value := slot h got
  have places : ∀ r, a.place r = (R.reading src m prior s f).place r := fun r => by rw [begun.along.begins]
  have on : ∀ (es : List (SymEdge (R.setting src))) k truth site target, h = .owned (Owned.bool truth) →
      (∀ e ∈ mkEdge fn P [] k (testTarget posInfo fn P.pos P.phase established pi.stmt k target)
        [.branch v truth site] none [], e ∈ es) →
      Does strand.reach (Went R src m prior s f st0 inputs strand.reach es) (R.SiteReached src)
        (goOn P (testTarget posInfo fn P.pos P.phase established pi.stmt k target)) s0 acc := by
    intro es k truth site target is made
    have roots : (st0.applyAll [.branch v truth site]).roots = st0.roots := by
      show (st0.branch v truth site).roots = _
      unfold State.branch State.addFact
      dsimp only
      split <;> rfl
    have along : Along R src m prior s f st0 inputs [.branch v truth site] a _ :=
      begun.along.step (taken_branch (truth := truth) (site := site) typed fun w holds covers => by
        rw [← is]
        exact value w holds covers) fun _ => rfl
    refine past_goOn (row := branchRow P (testTarget posInfo fn P.pos P.phase established pi.stmt 0 first)
      (testTarget posInfo fn P.pos P.phase established pi.stmt 1 other) h) (done := [.branch v truth site])
      ⟨past.path, fun r mem => past.valid r ?_, fun r mem => past.entries r ?_, past.emptied⟩ free.reserved ?_
      (stays k) (quiet k) (within_one rfl) places along made
    · rw [roots] at mem
      exact mem
    · rw [roots] at mem
      exact mem
    · rw [roots]
      exact unnamed
  unfold branchRow
  split
  · exact on _ 0 true yes first rfl fun e mem => List.mem_append_left _ mem
  · exact on _ 1 false no other rfl fun e mem => List.mem_append_right _ mem
  · exact does_outside fun owner => absurd owner (by decide +kernel)

/-- A conditional whose condition a call returned. The conditional a chain of
`else if` nests under a value form is a statement of its own. -/
theorem if_after_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "if_stmt" ∨ pi.stmt.prod = "value_if") {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (is : s0.stmt.prod = "if_stmt" ∨ s0.stmt.prod = "value_if")
    (typed : st0.tyOf (st0.canon s!"{pos}.0 {"result"}") = some (R.setting src).truth)
    (free : SlotFree R src m f strand (hiddenName "result" pos))
    (owned : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → h.targets = none)
    (unnamed : ∀ r ∈ st0.roots, r.1 ≠ hiddenName "result" pos)
    (slot : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → ∀ w, held w →
      CoversUnder (R.setting src) st0 a w →
        contentIn (evalAll (R.setting src) w st0) (st0.canon s!"{pos}.0 {"result"}") = some h)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have form : valueForm? pi.stmt = none := by
    rcases kind with kind | kind <;> simp [valueForm?, kind]
  have test : testKind? pi.stmt = some "if_stmt" := by
    rcases kind with kind | kind <;> simp [testKind?, form, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  have named : fn.name = name := row.named.symm
  obtain ⟨copy, steps⟩ : ∃ copy, stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 1, caller⟩
      f.readAct fn pi = takeOne (Place.binding f.readAct (hiddenName "result" pos)) copy
        (branchRow ⟨name, pos, 1, caller⟩
          (testTarget posInfo fn pos 1 (takenNames (R.params src) (R.source src) name pi.stmt pos) pi.stmt 0
            (testEdge fn.body pos pi.stmt (followingWith fn.body pos) 0))
          (testTarget posInfo fn pos 1 (takenNames (R.params src) (R.source src) name pi.stmt pos) pi.stmt 1
            (testEdge fn.body pos pi.stmt (followingWith fn.body pos) 1))) := by
    rcases kind with kind | kind
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      · simp only [stmtRow, early1, kind, next, Nat.reduceBEq, BEq.rfl, Bool.false_eq_true, List.nil_append, ↓reduceIte]
        rfl
  have quiet : ∀ k, leavingRootsBy posInfo fn pos 1 pos (leavePhase k) [] = [] := fun k =>
    (resumed_same stands k).trans (choice_quiet stands (by rcases is with e | e <;> rw [e] <;> decide)
      (by rcases is with e | e <;> rw [e] <;> decide) k)
  refine taken_test (P := ⟨name, pos, 1, caller⟩) row (fun k => own_stays stands (leavePhase k)) quiet (yes := s!"{pos}.{1} {"true"}")
    (no := s!"{pos}.{1} {"false"}") ?_ steps typed free owned unnamed slot begun
  simp only [stmtEdges, early1, test, named, Option.getD_some, BEq.rfl, List.nil_append, ↓reduceIte]

/-- A binding whose initializer is such a conditional. -/
theorem value_if_after_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") (bound : formOf pi.stmt = none) {w : Tree}
    (form : valueForm? pi.stmt = some w) (cond : w.prod = "value_if") {s0 : Tree}
    (stands : stmtAt fn.body pos = some s0) (is : (valueForm? s0.stmt).isSome = true)
    (typed : st0.tyOf (st0.canon s!"{pos}.0 {"result"}") = some (R.setting src).truth)
    (free : SlotFree R src m f strand (hiddenName "result" pos))
    (owned : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → h.targets = none)
    (unnamed : ∀ r ∈ st0.roots, r.1 ≠ hiddenName "result" pos)
    (slot : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → ∀ w, held w →
      CoversUnder (R.setting src) st0 a w →
        contentIn (evalAll (R.setting src) w st0) (st0.canon s!"{pos}.0 {"result"}") = some h)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, form, cond]
  have next : pi.next = followingWith fn.body pos := row.next
  have named : fn.name = name := row.named.symm
  obtain ⟨copy, steps⟩ : ∃ copy, stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 1, caller⟩
      f.readAct fn pi = takeOne (Place.binding f.readAct (hiddenName "result" pos)) copy
        (branchRow ⟨name, pos, 1, caller⟩
          (testTarget posInfo fn pos 1 (takenNames (R.params src) (R.source src) name pi.stmt pos) pi.stmt 0
            (testEdge fn.body pos pi.stmt (followingWith fn.body pos) 0))
          (testTarget posInfo fn pos 1 (takenNames (R.params src) (R.source src) name pi.stmt pos) pi.stmt 1
            (testEdge fn.body pos pi.stmt (followingWith fn.body pos) 1))) := by
    refine ⟨?_, ?_⟩
    rotate_left
    · simp only [stmtRow, early1, kind, bound, form, cond, next, Nat.reduceBEq, BEq.rfl, Bool.false_eq_true,
        List.nil_append, ↓reduceIte]
      rfl
  refine taken_test (P := ⟨name, pos, 1, caller⟩) row (fun k => own_stays stands (leavePhase k))
    (resumed_quiet stands (.inr is)) (yes := s!"{pos}.{1} {"true"}")
    (no := s!"{pos}.{1} {"false"}") ?_ steps typed free owned unnamed slot begun
  simp only [stmtEdges, early1, test, named, Option.getD_some, BEq.rfl, List.nil_append, ↓reduceIte]

end Test

end FormsProof

end Kernel
