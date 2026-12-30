import Whitefoot.OwnProofs.MemberControls
import Whitefoot.CallProof.Beginnings
import Whitefoot.ConcurrencyProof.ObjectEvents
import Whitefoot.ConcurrencyProof.StrandTrace
import Whitefoot.CallProof.ReturnBindings
import Whitefoot.OwnProofs.ReferenceTracking

/-!
# The last binding read at an ordered return

The declaration and range classification belong to one variable of one
body. The last binding belongs to its actual holder. Replacing that
binding starts a new record even if the variable had no value on entry.
The record concerns the kind read, independently of validity for use.
-/

namespace Kernel.DescribeProof.Loop

variable {T : Type} {b : Body T} {runs : String → Option Bool} {x : String}
  {v : Held} {own : ActId} {tr : Kernel.History} {t u : Store} {e : Event}

/-- Keep the selection of the last write, including the base of an
empty range. Do not require a node at the member's return. -/
def ReturnRecord (b : Body T) (runs : String → Option Bool) (own : ActId) (x : String) (tr : Kernel.History) : Prop :=
  (∃ ty, b.decl? x = some (ty, .ref)) ∧
    ∃ i ts support z, lastBind tr (.binding own x) = some (i, ts, support) ∧
      recordSel ts support.base = some z ∧ z.run? = runs x

theorem ReturnRecord.keep {later : Kernel.History} (old : ReturnRecord b runs own x tr)
    (same : lastBind later (.binding own x) = lastBind tr (.binding own x)) :
    ReturnRecord b runs own x later := by
  obtain ⟨decl, i, ts, support, z, last, sel, kind⟩ := old
  exact ⟨decl, i, ts, support, z, same.trans last, sel, kind⟩

/-- An installed copy, a declaration, a reassignment and a write from
an inner member all record the selection of the value they write. -/
theorem ReturnValue.bind {ts : List Place} (value : ReturnValue b runs x v)
    (targets : v.targets = some ts) (event : e.kind = .refBind (.binding own x) ts v.support)
    (before : Kernel.History) : ReturnRecord b runs own x (before.push e) := by
  obtain ⟨decl, z, sel, kind⟩ := value
  refine ⟨decl, before.size, ts, v.support, z, ?_, (WritableStates.record_sel targets).trans sel, kind⟩
  simp [Creation.last_push, event]

/-- Logging identifies the actual selection even when the target will
leave with the activation and the write must be skipped. -/
theorem ReturnRecord.value (record : ReturnRecord b runs own x tr) (log : ExitHistory.Logged t tr)
    (get : t.root? (.binding own x) = some v) (ref : v.targets.isSome = true) : ReturnValue b runs x v := by
  obtain ⟨decl, i, ts, support, z, last, sel, kind⟩ := record
  obtain ⟨places, targets⟩ := Option.isSome_iff_exists.mp ref
  obtain ⟨_, _, logged, _⟩ := log _ v places get targets
  have eq := last.symm.trans logged
  simp only [Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨_, rfl, rfl⟩ := eq
  exact ⟨decl, z, (WritableStates.record_sel targets).symm.trans sel, kind⟩

variable {prog : OwnProgram T} {table : Nat → String → Option Bool}
  {start : List (String × Held)} {fn j : Nat} {node : Node T}

/-- A declaration or assignment. The place is resolved at this event,
not by reading the destination before its first assignment. -/
theorem ReturnValue.formRef {p : RPlace T} {z : Sel}
    (formed : referencesFormed prog table start = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (event : Ev.formRef x p ∈ node.evs) (decl : ∃ ty, b.decl? x = some (ty, .ref))
    (sel : v.sel? = some z) (resolved : z.run? = placeRun (table fn) p) :
    ReturnValue b (table fn) x v := by
  have check : (placeRun (table fn) p == table fn x) = true :=
    ReferenceKinds.events_formed formed body atNode _ event
  exact ⟨decl, z, sel, resolved.trans (beq_iff_eq.mp check)⟩

/-- Slices and key selections carry their own base even if the list of
elements is empty. The event, not the number of elements, fixes the mode. -/
theorem ReturnValue.range {base : RunBase} {es keys : List Place}
    (formed : referencesFormed prog table start = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (event : (base.keyed = false ∧ ∃ p lo hi, Ev.formRange x p lo hi ∈ node.evs) ∨
      (base.keyed = true ∧ ∃ p q i, Ev.formEntries x p q i ∈ node.evs))
    (decl : ∃ ty, b.decl? x = some (ty, .ref)) :
    ReturnValue b (table fn) x (.range base es keys) := by
  refine ⟨decl, .elems base es, rfl, ?_⟩
  change some base.keyed = table fn x
  rcases event with ⟨mode, p, lo, hi, mem⟩ | ⟨mode, p, q, i, mem⟩
  · have check : (table fn x == some false) = true :=
      ReferenceKinds.events_formed formed body atNode _ mem
    rw [mode, beq_iff_eq.mp check]
  · have check : (table fn x == some true) = true :=
      ReferenceKinds.events_formed formed body atNode _ mem
    rw [mode, beq_iff_eq.mp check]

/-- An inner member changes the classification evidence of the outer
binding only when it actually writes. An outer value is not required
before the first write. -/
theorem Handed.ownerValue {w : MemberAt} {ns : List String} (h : Handed w own ns t u)
    (mem : x ∈ ns)
    (inner : ∀ a, t.root? (.binding own x) = some a → ReturnValue b runs x a)
    (old : ∀ a, t.root? (.binding (w.owner own x) x) = some a → ReturnValue b runs x a)
    (get : u.root? (.binding (w.owner own x) x) = some v) : ReturnValue b runs x v := by
  obtain ⟨a, read, final⟩ := h.result x mem
  rw [final] at get
  split at get
  · exact old v get
  · cases get
    exact inner _ read

/-- When the destination changed, the handback cannot have skipped
that name. This also covers the first write into an empty owner slot. -/
theorem Handed.changedOwner {w : MemberAt} {ns : List String} (h : Handed w own ns t u)
    (mem : x ∈ ns)
    (changed : t.root? (.binding (w.owner own x) x) ≠ some v)
    (get : u.root? (.binding (w.owner own x) x) = some v) :
    t.root? (.binding own x) = some v ∧ departing own v = false := by
  obtain ⟨a, read, final⟩ := h.result x mem
  rw [final] at get
  split at get
  · exact (changed get).elim
  · rename_i stays
    cases get
    exact ⟨read, Bool.eq_false_iff.mpr stays⟩

/-- Evidence at the step that produced a private binding. A copy uses
the saved source. A write from an inner member uses its actual row
before the activation is dropped. Formation uses the store at the event. -/
inductive ReturnOrigin (b : Body T) (runs : String → Option Bool) (own : ActId)
    (x : String) (before : Machine SourcePt) : Held → Prop where
  | copy {source : ActId} {z : Sel} {ks : List Place}
      (read : before.store.root? (.binding source x) = some (z.capture ks))
      (log : ExitHistory.Logged before.store before.trace) (record : ReturnRecord b runs source x before.trace) :
      ReturnOrigin b runs own x before (z.capture ks)
  | writeBack {w : MemberAt} {inner : ActId} {ns : List String} {after : Store}
      {z : Sel} {ks : List Place}
      (steps : Handed w inner ns before.store after) (mem : x ∈ ns) (dest : w.owner inner x = own)
      (written : after.root? (.binding own x) = some (z.capture ks))
      (log : ExitHistory.Logged before.store before.trace) (record : ReturnRecord b runs inner x before.trace) :
      ReturnOrigin b runs own x before (z.capture ks)
  | form {j : Nat} {node : Node T} {p : RPlace T} {ctx : Ctx T} {val : Valuation}
      {s : Store} {a : ActId} {z : Sel} {ks : List Place}
      (atNode : b.nodes[j]? = some node) (event : Ev.formRef x p ∈ node.evs)
      (decl : ∃ ty, b.decl? x = some (ty, .ref)) (body : ctx.body = b)
      (hit : resolveFormation ctx val s a [] p = some z)
      (direct : .deref ∉ (writtenSteps ctx p).2)
      (root : (∃ r, p.root = .binding r) ∨ ∃ r, p.root = .constant r)
      (holder : ∀ r, holderOf ctx p = some r → ∃ tr, ExitHistory.Logged s tr ∧ ReturnRecord b runs a r tr) :
      ReturnOrigin b runs own x before (z.capture ks)
  | range {j : Nat} {node : Node T} {base : RunBase} {es keys : List Place}
      (atNode : b.nodes[j]? = some node) (decl : ∃ ty, b.decl? x = some (ty, .ref))
      (event : (base.keyed = false ∧ ∃ p lo hi, Ev.formRange x p lo hi ∈ node.evs) ∨
        (base.keyed = true ∧ ∃ p q i, Ev.formEntries x p q i ∈ node.evs)) :
      ReturnOrigin b runs own x before (.range base es keys)

private theorem capturedRef (z : Sel) (ks : List Place) : (z.capture ks).targets.isSome = true := by
  cases z <;> rfl

theorem ReturnOrigin.value {before : Machine SourcePt} (formed : referencesFormed prog table start = true)
    (body : prog[fn]? = some b) (changed : before.store.root? (.binding own x) ≠ some v)
    (origin : ReturnOrigin b (table fn) own x before v) : ReturnValue b (table fn) x v := by
  cases origin with
  | copy read log record => exact record.value log read (capturedRef _ _)
  | writeBack steps mem dest written log record =>
    subst own
    exact record.value log (steps.changedOwner mem changed written).1 (capturedRef _ _)
  | range atNode decl event => exact ReturnValue.range formed body atNode event decl
  | @form j node p ctx val s a z ks atNode event decl _same hit direct root holder =>
    refine ReturnValue.formRef formed body atNode event decl (z := z) (by cases z <;> rfl) ?_
    unfold resolveFormation at hit
    rw [RowOperands.resolve_split] at hit
    cases first : RowOperands.startSel ctx s a [] p with
    | none =>
      rw [first, RowOperands.foldl_none] at hit
      cases hit
    | some initial =>
      rw [first] at hit
      refine ReferenceKinds.place_run (f := formationStep ctx.tc val s)
        (fun _ _ _ h => RowOperands.formation_sel h) hit direct ?_ ?_
      · intro r through
        obtain ⟨tr, log, record⟩ := holder r through
        simp only [RowOperands.startSel, through, List.lookup] at first
        obtain ⟨held, get, selected⟩ := Option.bind_eq_some_iff.mp first
        have ref := Option.isSome_iff_exists.mpr ⟨_, (RowFormedStep.held_parts selected).1⟩
        obtain ⟨_, u, sel, kind⟩ := record.value log get ref
        exact (Option.some.inj (selected.symm.trans sel)).symm ▸ kind
      · intro through
        simp only [RowOperands.startSel, through] at first
        rcases root with ⟨r, eq⟩ | ⟨r, eq⟩
        · rw [eq] at first
          obtain rfl := Option.some.inj first
          rfl
        · rw [eq] at first
          obtain rfl := Option.some.inj first
          rfl

section Prefix

variable {C : Type} [Code C SourcePt] {c : C} {env : Env}
  {ms : Nat → Machine SourcePt} {n i : Nat}

/-- Find a producer without assuming the value is a reference. A write
of the same value preserves its type, but may change its last binding
event. The event is located separately by lastReturnBinding. -/
theorem lastValueChange (run : RunTo c env ms n) (member : own.1 ≠ [])
    (get : (ms n).store.root? (.binding own x) = some v) :
    ∃ j < n, ∃ src, stepAt c env (ms j) src = some (ms (j + 1)) ∧
      (ms j).store.root? (.binding own x) ≠ some v ∧
      ∀ k, j < k → k ≤ n → (ms k).store.root? (.binding own x) = some v := by
  induction n with
  | zero =>
    rw [run.1] at get
    rcases Machine.start_root?_some get with held | ⟨_, _, _, eq, _⟩
    · rcases held.binding rfl with ⟨eq, _⟩ | ⟨eq, _⟩
      · exact (member (congrArg Prod.fst eq)).elim
      · exact (member (congrArg Prod.fst eq)).elim
    · cases eq
  | succ n ih =>
    by_cases old : (ms n).store.root? (.binding own x) = some v
    · obtain ⟨j, lt, src, step, changed, kept⟩ := ih (run.before (Nat.le_succ n)) old
      refine ⟨j, Nat.lt_succ_of_lt lt, src, step, changed, ?_⟩
      intro k after le
      rcases Nat.eq_or_lt_of_le le with rfl | earlier
      · exact get
      · exact kept k after (Nat.le_of_lt_succ earlier)
    · obtain ⟨src, step⟩ := run.2 n (Nat.lt_succ_self n)
      refine ⟨n, Nat.lt_succ_self n, src, step, old, ?_⟩
      intro k after le
      have eq : k = n + 1 := Nat.le_antisymm le after
      exact eq.symm ▸ get

/-- Locate an event on this prefix, even if the final machine has
no step and several steps since the event added no records. -/
theorem eventAtTurn (run : RunTo c env ms n) (event : (ms n).trace[i]? = some e) :
    (ms 0).trace[i]? = some e ∨
      ∃ j < n, ∃ src, stepAt c env (ms j) src = some (ms (j + 1)) ∧
        (ms j).trace.size ≤ i ∧ (ms (j + 1)).trace[i]? = some e ∧
        e ∈ stepEvents (ms j) (ms (j + 1)) := by
  induction n with
  | zero => exact .inl event
  | succ n ih =>
    by_cases old : i < (ms n).trace.size
    · have le := Nat.le_succ n
      have pre := ObjectPlaces.tracePrefix (run.started le) (run.reaches le (Nat.le_refl _))
      have earlier := (getElem?_of_prefix pre old).symm.trans event
      rcases ih (run.before le) earlier with entry | ⟨j, lt, rest⟩
      · exact .inl entry
      · exact .inr ⟨j, Nat.lt_succ_of_lt lt, rest⟩
    · obtain ⟨src, step⟩ := run.2 n (Nat.lt_succ_self _)
      have lower := Nat.le_of_not_lt old
      exact .inr ⟨n, Nat.lt_succ_self _, src, step, lower, event, StrandTrace.mem_events lower event⟩

/-- The actual held value fixes the targets and support in the record.
In particular a member declaration needs no incoming reference to look up. -/
theorem lastReturnBinding (run : RunTo c env ms n) (member : own.1 ≠ [])
    (log : ExitHistory.Logged (ms n).store (ms n).trace)
    (get : (ms n).store.root? (.binding own x) = some v)
    {ts : List Place} (targets : v.targets = some ts) :
    ∃ (k : Nat) (ev : Event), lastBind (ms n).trace (.binding own x) = some (k, ts, v.support) ∧
      ev.kind = .refBind (.binding own x) ts v.support ∧
      ∃ j < n, ∃ src, stepAt c env (ms j) src = some (ms (j + 1)) ∧
          (ms j).trace.size ≤ k ∧ (ms (j + 1)).trace[k]? = some ev ∧
          ev ∈ stepEvents (ms j) (ms (j + 1)) := by
  obtain ⟨k, _, last, ev, atEv, kind⟩ := log _ v ts get targets
  refine ⟨k, ev, last, kind, ?_⟩
  rcases eventAtTurn run atEv with entry | step
  · rw [run.1] at entry
    have mem := List.mem_of_getElem? (Array.getElem?_toList.trans entry)
    obtain ⟨_, _, _, ⟨_, _, _, create | share⟩ | ⟨_, _, _, _, _, bind⟩⟩ := Machine.start_event mem
    · rw [kind] at create
      cases create
    · rw [kind] at share
      cases share
    · rw [kind] at bind
      have eq := (Root.binding.inj (EvKind.refBind.inj bind).1).1
      exact (member (congrArg Prod.fst eq)).elim
  · exact step

/-- Classify the value at its producing step. Recover the last event
from the final log only after ruling out an owned value. -/
theorem returnRecordAlong (run : RunTo c env ms n) (member : own.1 ≠ [])
    (log : ExitHistory.Logged (ms n).store (ms n).trace)
    (get : (ms n).store.root? (.binding own x) = some v)
    (classify : ∀ j < n, ∀ src, stepAt c env (ms j) src = some (ms (j + 1)) →
      (ms j).store.root? (.binding own x) ≠ some v →
      (∀ k, j < k → k ≤ n → (ms k).store.root? (.binding own x) = some v) →
      ReturnValue b runs x v) :
    ReturnRecord b runs own x (ms n).trace ∧ v.targets.isSome = true := by
  obtain ⟨j, lt, src, step, changed, kept⟩ := lastValueChange run member get
  obtain ⟨decl, z, sel, kind⟩ := classify j lt src step changed kept
  have targets := (RowFormedStep.held_parts sel).1
  obtain ⟨i, _, last, _, _⟩ := lastReturnBinding run member log get targets
  refine ⟨⟨decl, i, _, v.support, z, last, (WritableStates.record_sel targets).trans sel, kind⟩, ?_⟩
  exact Option.isSome_iff_exists.mpr ⟨_, targets⟩

end Prefix

/-- At a member end the body belongs to the node about to be
exposed. Use the last records for this very frame and the actual tape
of its witness. The row and its steps come from the return boundary. -/
theorem Handed.returnAnswers {R : Reader} {wit : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {ms : Nat → Machine SourcePt} {n : Nat}
    {s : StrandId} {st : Strand SourcePt} {f below : Frame SourcePt} {w : MemberAt}
    {ns : List String} {fn j : Nat} {body : Body R.BodyTy}
    (handed : Handed w f.act ns m.store u)
    (chapters : ChapterPremises wit src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (frame : OrderedFrame (R.started src start received) env m s st f)
    (resume : MemberControl.resumes wit.nodeOf f below = true)
    (node : wit.nodeOf below.point = some (fn, j)) (found : (R.bodies src)[fn]? = some body)
    (row : Code.rowAt (R.started src start received) f.point f.act = w.handBackEach f.act ns)
    (plain : st.reach.redirect = []) (log : ExitHistory.Logged m.store m.trace)
    (run : RunTo (R.started src start received) env ms n) (last : ms n = m)
    (member : f.act.1 ≠ [])
    (origins : ∀ x ∈ ns, ∀ j < n, ∀ source,
      stepAt (R.started src start received) env (ms j) source = some (ms (j + 1)) →
      ∀ v, (ms j).store.root? (.binding f.act x) ≠ some v →
      (∀ k, j < k → k ≤ n → (ms k).store.root? (.binding f.act x) = some v) →
      ReturnOrigin body (wit.types.runs fn) f.act x (ms j) v) :
    ∃ a k b, wit.nodeOf.memberEnd f.point = some (a, k) ∧ (R.bodies src)[a]? = some b ∧
      (∀ x ∈ ns, ∃ ty, b.decl? x = some (ty, .ref)) ∧
      RowAnswers (R.cells src) st.reach (Code.rowAt (R.started src start received) f.point f.act)
        (ns.map (bindingKind b (wit.types.runs a))) m.store := by
  refine ⟨fn, j, body, (InOrder.resume_node resume).1.trans node, found, ?_⟩
  rw [row]
  subst m
  apply handed.readsAt (m := ms n) (fn := fn) (body := body) plain chapters free frame.1.1
  intro x hx v get
  obtain ⟨record, ref⟩ := returnRecordAlong (b := body) (runs := wit.types.runs fn)
    run member log get (fun j lt source step changed kept =>
      ReturnOrigin.value (before := ms j) chapters.rows.references found changed
        (origins x hx j lt source step v changed kept))
  exact record.value log get ref

#print axioms ReturnOrigin.value
#print axioms Handed.returnAnswers
#print axioms lastValueChange
#print axioms returnRecordAlong
#print axioms lastReturnBinding
#print axioms ReturnRecord.value
#print axioms ReturnValue.formRef
#print axioms Handed.ownerValue
#print axioms Handed.changedOwner

end Kernel.DescribeProof.Loop
