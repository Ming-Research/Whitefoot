module

public import Whitefoot.OwnProofs.RowBinding
public import Whitefoot.OwnProofs.RowPrefixReferences
public import Whitefoot.OwnProofs.RowPrefixWindows

/-!
# The accesses of the last event at a call (L4, block F, part 3)

Split the node's list by the actual access count, including the reads
needed to resolve a place. In an update only the initial take can clear
a proper part. Every other consumption comes from a written move.
-/

@[expose] public section


namespace Kernel.CallAccess

variable {kw : ReadWidths}

variable {C P Ty : Type}

/-- These arguments are evaluated by `callStep`. An update also
passes its old value. Its marked take does not kill its owner. -/
def callActuals : Ev Ty → List (Arg Ty)
  | .call _ xs .. | .update _ _ xs _ => xs
  | _ => []

/-- A snapshot index counts the actual reads and moves of the preceding
arguments, including the reads needed to resolve a reference. -/
def earlierAccesses (kw : ReadWidths) (c : Ctx Ty) (s : AState Ty) (xs : List (Arg Ty)) (i : Nat) :=
  (xs.take i).flatMap fun
    | .own l => leafAccesses kw c s l
    | .ref q => resolveAccesses kw c s q

def argumentStart (kw : ReadWidths) (c : Ctx Ty) (s : CaptureState Ty) : Ev Ty → Nat
  | .update p .. => s.accesses + (resolveAccesses kw c s.input p).length + 1
  | _ => s.accesses

def operands (kw : ReadWidths) (c : Ctx Ty) (s : AState Ty) (args : List (Arg Ty)) :=
  args.flatMap fun
    | .own l => leafAccesses kw c s l
    | .ref p => resolveAccesses kw c s p

def targetAccess (c : Ctx Ty) (s : AState Ty) (p : RPlace Ty) : SAccess Ty :=
  let take := targetConsumed c p
  ⟨if take then .consume else .read, resolve s p, take, some p, none⟩

def leading (kw : ReadWidths) (c : Ctx Ty) (s : AState Ty) : Ev Ty → List (SAccess Ty)
  | .update p .. => resolveAccesses kw c s p ++ [targetAccess c s p]
  | _ => []

private theorem start_eq (c : Ctx Ty) (s : CaptureState Ty) (e : Ev Ty) :
    argumentStart kw c s e = s.accesses + (leading kw c s.input e).length := by
  cases e <;> simp [argumentStart, leading, Nat.add_assoc]

private theorem operand_kind (c : Ctx Ty) (s : AState Ty) {args : List (Arg Ty)} {a : SAccess Ty}
    (member : a ∈ operands kw c s args) :
    a.kind = .read ∨ ∃ p, Arg.own (.use p .move) ∈ args ∧
      a = ⟨.consume, resolve s p, false, some p, none⟩ := by
  obtain ⟨arg, ha, atArg⟩ := List.mem_flatMap.mp member
  cases arg with
  | ref p => exact .inl (RowBinding.resolution_reads c s p atArg)
  | own l =>
    change a ∈ leafAccesses kw c s l at atArg
    cases l with
    | lit => cases atArg
    | use p mode =>
      cases mode <;> simp only [leafAccesses, List.mem_append, List.mem_singleton] at atArg
      · rcases atArg with rd | rd
        · exact .inl (RowBinding.resolution_reads c s p rd)
        · exact .inl (valueRead_read rd)
      · rcases atArg with rd | eq
        · exact .inl (RowBinding.resolution_reads c s p rd)
        · exact .inr ⟨p, ha, eq⟩

private theorem leading_kind (c : Ctx Ty) (s : AState Ty) {e : Ev Ty} {a : SAccess Ty} {j : Nat}
    (atLead : (leading kw c s e)[j]? = some a) :
    a.kind = .read ∨ ∃ p f args ws, e = .update p f args ws ∧
      j = (resolveAccesses kw c s p).length ∧ a = targetAccess c s p ∧ targetConsumed c p = true := by
  cases e with
  | update p f args ws =>
    rw [leading] at atLead
    by_cases h : j < (resolveAccesses kw c s p).length
    · rw [List.getElem?_append_left h] at atLead
      exact .inl (RowBinding.resolution_reads c s p (List.mem_of_getElem? atLead))
    have ht := (List.getElem?_eq_some_iff.mp atLead).1
    rw [List.length_append, List.length_singleton] at ht
    have eq : j = (resolveAccesses kw c s p).length := by omega
    rw [List.getElem?_append_right (Nat.le_of_not_gt h), eq, Nat.sub_self, List.getElem?_cons_zero] at atLead
    have sa := (Option.some.inj atLead).symm
    cases take : targetConsumed c p with
    | true => exact .inr ⟨p, f, args, ws, rfl, eq, sa, take⟩
    | false => exact .inl (by simp [sa, targetAccess, take])
  | _ => simp [leading] at atLead

variable [Code C P] [DecidableEq Ty] {r : RowRun C P Ty} {pre : List (Ev Ty)} {e : Ev Ty}
  {fn : Nat} {ws : List (RPlace Ty)}

private theorem accesses (last : r.node.evs = pre ++ [e]) (callee : e.callee = some (fn, ws)) :
    let s := r.captures pre
    nodeAccesses r.widths r.context r.input r.node.evs = nodeAccesses r.widths r.context r.input pre ++
      (leading r.widths r.context s.input e ++ operands r.widths r.context s.input (callActuals e)) := by
  dsimp only
  rw [last, (r.capturePositions pre).2.2.2, nodeAccessesFrom, nodeAccessesFrom, List.append_nil]
  cases e with
  | update => rfl
  | call _ _ _ _ tail =>
    cases tail
    · simp [evAccesses, leading, operands, callActuals]
      rfl
    · cases callee
  | _ => cases callee

/-- The source checks of each reference argument run between these
two cuts. This includes zero-access arguments at the very end. -/
theorem bounds (last : r.node.evs = pre ++ [e]) (callee : e.callee = some (fn, ws)) (i : Nat) :
    let s := r.captures pre
    let start := argumentStart r.widths r.context s e
    s.accesses ≤ start ∧
      start + (earlierAccesses r.widths r.context s.input (callActuals e) i).length ≤
        (RowEvent.accesses r.events).length := by
  let s := r.captures pre
  let args := callActuals e
  have splitArgs : operands r.widths r.context s.input args =
      earlierAccesses r.widths r.context s.input args i ++ operands r.widths r.context s.input (args.drop i) := by
    unfold operands
    conv => lhs; rw [← List.take_append_drop i args, List.flatMap_append]
    rfl
  have count := r.access_count
  have eq := accesses last callee
  dsimp only at eq
  rw [eq, List.length_append, List.length_append, ← (r.capturePositions pre).2.1,
    splitArgs, List.length_append] at count
  dsimp only
  rw [start_eq]
  dsimp only [s, args] at count
  omega

private theorem consume_step {reach : StrandReach} {row next : Row P}
    {s u : Store} {a : Access} {added : List RowEvent} (step : RowAdvance reach row s a added next u)
    (kind : a.kind = .consume) :
    s.put a.place none = some u ∧ ∃ v, s.get? a.place = some v ∧
      added = [.access a (if a.updateTarget then some v else none)] := by
  cases step with
  | read h => rw [h] at kind; cases kind
  | consume h _ get put => exact ⟨put, _, get, by simp [h]⟩
  | write h => rw [h] at kind; cases kind
  | claim h => rw [h] at kind; cases kind

/-- A consumption has a written operand and a physical type. Retain
the actual access record for identifying the saved value at a take. -/
structure Taken (x : RowAccess r) (p : RPlace Ty) : Prop where
  nonread : x.access.kind ≠ .read
  put : x.before.put x.access.place none = some x.after
  record : ∃ v, x.before.get? x.access.place = some v ∧
    x.added = [.access x.access (if x.access.updateTarget then some v else none)]
  typed : ∃ t, r.b.placeTy r.R.tc p = some t ∧
    RowEdit.addressTy r.R.tc x.before (r.R.rootTy r.st.frames x.before) x.access.place = some t
  selected : ∃ sel,
    RowEdit.fresh r.context (r.R.val r.m r.f) r.m.store x.before (r.typesAfter x.before x.prior p)
      r.f.act (boundSoFar r.f.act x.prior) p = some sel ∧ x.access.place ∈ sel.places

/-- The operand of a consumption gives what the consumption took. -/
theorem taken {x : RowAccess r} {sa : SAccess Ty} {p : RPlace Ty}
    (operand : x.operandAt sa) (hp : sa.place = some p) (kind : x.access.kind = .consume) :
    Taken x p := by
  obtain ⟨sel, _, mem, fresh, typed⟩ := operand p hp
  obtain ⟨put, record⟩ := consume_step x.advance kind
  refine ⟨(by rw [kind]; intro h; cases h), put, record, ?_, sel, fresh, mem⟩
  have notRead : (x.access.kind == .read) = false := by rw [kind]; rfl
  simp only [RowEdit.editTyped, notRead, Bool.false_eq_true, ite_false] at typed
  split at typed
  · simp [kind] at typed
  · obtain ⟨t, ty, addr⟩ := any_witness typed
    exact ⟨t, ty, (x.edit_address ((by rw [kind]; intro h; cases h)) p).symm.trans (beq_iff_eq.mp addr)⟩

theorem Taken.binding {x : RowAccess r} {name : String} (h : Taken x (wholeOf name)) :
    x.access.place = Place.binding r.f.act name := by
  obtain ⟨sel, form, mem⟩ := h.selected
  change some (Sel.one (Place.binding r.f.act name)) = some sel at form
  have eq := Option.some.inj form
  rw [← eq] at mem
  exact List.mem_singleton.mp mem

theorem Taken.source {x : RowAccess r} {p : RPlace Ty} (h : Taken x p)
    {now : Store} (roots : r.R.rootTy r.st.frames x.before = r.R.rootTy r.st.frames now) :
    x.access.place.path = [] ∨ ∃ w t, x.before.get? x.access.place = some (.owned w) ∧
      RowEdit.addressTy r.R.tc x.before (r.R.rootTy r.st.frames now) x.access.place = some t := by
  by_cases empty : x.access.place.path = []
  · exact .inl empty
  obtain ⟨v, get, _⟩ := h.record
  obtain ⟨t, _, addr⟩ := h.typed
  rw [roots] at addr
  suffices ∃ w, v = .owned w by
    obtain ⟨w, rfl⟩ := this
    exact .inr ⟨w, t, get, addr⟩
  unfold Store.get? at get
  split at get
  · contradiction
  · obtain ⟨w, _, eq⟩ := Option.map_eq_some_iff.mp get
    exact ⟨w, eq.symm⟩
  · contradiction

/-- Every access starting at the boundary before the call is a read,
the one marked take before the written arguments, or the consumption
of a specific written operand. The latter can be tied to the argument
comparison even when several operands have the same type. -/
theorem classify (last : r.node.evs = pre ++ [e]) (callee : e.callee = some (fn, ws))
    (x : RowAccess r) (lo : (r.captures pre).accesses ≤ (RowEvent.accesses x.prior).length) :
    let s := r.captures pre
    x.before = x.after ∨
      ((RowEvent.accesses x.prior).length + 1 = argumentStart r.widths r.context s e ∧
        x.access.updateTarget = true ∧ r.ctl.pendingDest = [x.access.place] ∧
        ∃ p f args writes, e = .update p f args writes ∧ targetConsumed r.context p = true ∧ Taken x p) ∨
      (∃ p, Arg.own (.use p .move) ∈ callActuals e ∧ x.access.updateTarget = false ∧ Taken x p) := by
  let s := r.captures pre
  let n := (RowEvent.accesses x.prior).length
  obtain ⟨u, v, sa, here⟩ := x.positions.1
  have atIndex := RowAccess.static_at here
  obtain ⟨_, matched, _, operand⟩ := x.positions.2 u v sa here
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
  have kind := matched.1.1.1
  have mark := matched.1.1.2
  have global := accesses last callee
  have len := (r.capturePositions pre).2.1
  have skip : (nodeAccesses r.widths r.context r.input pre).length ≤ (RowEvent.accesses x.prior).length := by
    rw [← len]
    exact lo
  rw [global, List.getElem?_append_right skip, ← len] at atIndex
  change (leading r.widths r.context s.input e ++ operands r.widths r.context s.input (callActuals e))[n - s.accesses]? =
    some sa at atIndex
  by_cases first : n - s.accesses < (leading r.widths r.context s.input e).length
  · rw [List.getElem?_append_left first] at atIndex
    rcases leading_kind _ _ atIndex with read | ⟨p, f, args, writes, rfl, index, rfl, take⟩
    · exact .inl (x.advance.read_store (kind.trans read)).symm
    have marked : x.access.updateTarget = true := mark.trans take
    have dest : r.ctl.pendingDest = [x.access.place] := by simpa [marked] using matched.1.2
    have consume : x.access.kind = .consume := by simpa [targetAccess, take] using kind
    refine .inr (.inl ⟨?_, marked, dest, p, f, args, writes, rfl, take, taken operand rfl consume⟩)
    change n + 1 = s.accesses + (resolveAccesses r.widths r.context s.input p).length + 1
    change s.accesses ≤ n at lo
    omega
  · rw [List.getElem?_append_right (Nat.le_of_not_gt first)] at atIndex
    rcases operand_kind _ _ (List.mem_of_getElem? atIndex) with read | ⟨p, member, rfl⟩
    · exact .inl (x.advance.read_store (kind.trans read)).symm
    exact .inr (.inr ⟨p, member, mark, taken operand rfl kind⟩)

/-- The address reads of an update leave both the store and the
lookup used by the target access unchanged. Count them even when
there are no written arguments. -/
theorem targetAt {p : RPlace Ty} {args : List (Arg Ty)} {s : Store} {prior : List RowEvent}
    (last : r.node.evs = pre ++ [.update p fn args ws]) (cut : r.boundary pre s prior) :
    let a := r.captures pre
    let i := a.accesses + (resolveAccesses r.widths r.context a.input p).length
    ∃ x : RowAccess r, (RowEvent.accesses x.prior).length = i ∧
      (RowEvent.accesses r.events)[i]? = some x.access ∧
      x.before = s ∧ boundSoFar r.f.act x.prior = boundSoFar r.f.act prior ∧
      (∀ q, r.typesAfter s x.prior q = r.typesAfter s prior q) ∧ x.positionFacts (targetAccess r.context a.input p) := by
  let a := r.captures pre
  let reads := resolveAccesses r.widths r.context a.input p
  let sa := targetAccess r.context a.input p
  have len : (nodeAccesses r.widths r.context r.input pre).length = a.accesses :=
    (r.capturePositions pre).2.1.symm
  have seq : nodeAccesses r.widths r.context r.input r.node.evs =
      nodeAccesses r.widths r.context r.input pre ++ (reads ++ sa :: operands r.widths r.context a.input args) := by
    have eq := accesses (r := r) last (fn := fn) (ws := ws) rfl
    simpa only [leading, callActuals, List.append_assoc, List.singleton_append] using eq
  obtain ⟨_, count, _, path, _⟩ := cut
  have addr : ∀ i < reads.length, ∃ op,
      (nodeAccesses r.widths r.context r.input r.node.evs)[(RowEvent.accesses prior).length + i]? = some op ∧
      op.kind = .read := by
    intro i hi
    refine ⟨reads[i], ?_, RowBinding.resolution_reads _ _ _ (List.getElem_mem hi)⟩
    rw [seq, count, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have atTarget : (nodeAccesses r.widths r.context r.input r.node.evs)[a.accesses + reads.length]? = some sa := by
    rw [seq, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  obtain ⟨x, index, event, facts⟩ := access_at_static r atTarget
  obtain ⟨_, records, prefixPath, length, refs, supports⟩ := read_prefix r path _ addr _ (Nat.le_refl _)
  have eq : (RowEvent.accesses x.prior).length = (RowEvent.accesses records).length := by omega
  obtain ⟨same, earlier⟩ := x.path.same_cut r.f.point prefixPath eq
  exact ⟨x, index, event, same, by rw [earlier]; exact refs,
    fun q => by rw [earlier]; exact r.typesAfter_same q refs supports, facts⟩

/-- A marked access supplies parameter zero even if a preceding event
changed the target in the very same node. -/
private theorem marked_value {rows : List RowEvent} {a : Access} {v : Option Held} {old : Owned}
    (matchArg : updateArgMatches rows old = true)
    (seen : RowEvent.access a v ∈ rows) (marked : a.updateTarget = true) :
    v = some (.owned old) := by
  let taken := rows.filterMap fun
    | .access a w => if a.updateTarget then some w else none
    | .refBind .. => none
  have mem : v ∈ taken := List.mem_filterMap.mpr ⟨_, seen, by simp [marked]⟩
  suffices aux : ∀ xs : List (Option Held), v ∈ xs →
      (match xs with
       | [some (.owned x)] => decide (old = x)
       | _ => false) = true → v = some (.owned old) from aux taken mem matchArg
  intro xs hv ok
  cases xs with
  | nil => cases hv
  | cons h rest =>
    cases h with
    | none => cases rest <;> cases ok
    | some x =>
      cases x with
      | owned v' =>
        cases rest with
        | nil =>
          have eq : old = v' := of_decide_eq_true ok
          rw [eq]
          exact List.mem_singleton.mp hv
        | cons => cases ok
      | _ => cases rest <;> cases ok

/-- Relate the exact access at the end of the resolution reads to
the caller's saved destination. For a copy use the checked read index,
for a take use its mark and extract the value from that very record. -/
theorem target {p : RPlace Ty} {args : List (Arg Ty)} {s : Store} {prior : List RowEvent}
    {dest : Place} {old : Owned}
    (last : r.node.evs = r.node.evs.dropLast ++ [.update p fn args ws])
    (cut : r.boundary r.node.evs.dropLast s prior)
    (pending : r.ctl.pendingDest = [dest])
    (selected : resolvePlace r.R.tc r.b (r.R.val r.m r.f) r.store r.f.act p = some (.one dest))
    (matched : updateMatches r.context (r.R.val r.m r.f) r.store r.f.act r.input
      (stateBeforeLast r.context r.input r.node.evs) r.node.evs r.events p [dest] old = true) :
    let a := r.captures r.node.evs.dropLast
    ∃ sel t, RowEdit.fresh r.context (r.R.val r.m r.f) r.m.store s (r.typesAfter s prior p)
        r.f.act (boundSoFar r.f.act prior) p = some sel ∧ dest ∈ sel.places ∧
      r.snapshot (argumentStart r.widths r.context a (.update p fn args ws)) = some t ∧
      ((targetConsumed r.context p = true ∧ s.get? dest = some (.owned old) ∧ s.put dest none = some t ∧
        ∃ ty, r.b.placeTy r.R.tc p = some ty ∧
          RowEdit.addressTy r.R.tc s (r.R.rootTy r.st.frames s) dest = some ty) ∨
       (targetConsumed r.context p = false ∧ t = s ∧ r.store.get? dest = some (.owned old))) := by
  let a := r.captures r.node.evs.dropLast
  obtain ⟨x, index, event, before, refs, types, _, check, _, operand⟩ := targetAt (r := r) last cut
  obtain ⟨sel, _, mem, source, _⟩ := operand p rfl
  rw [before, refs, types] at source
  have after : r.snapshot (argumentStart r.widths r.context a (.update p fn args ws)) = some x.after := by
    have hx := (RowPrefix.step x.path x.advance).storeBefore (point := r.f.point)
    have one := x.advance.one_access
    unfold RowEvent.accesses at one hx
    rw [List.filterMap_append, one, List.length_append, List.length_singleton] at hx
    rw [argumentStart, ← index]
    exact hx
  have chosen : resolvePlace r.context.tc r.context.body (r.R.val r.m r.f) r.store r.f.act p =
      some (.one dest) := selected
  simp only [updateMatches, chosen, beq_self_eq_true, Bool.true_and] at matched
  simp only [accessMatches, targetAccess, Bool.and_eq_true, beq_iff_eq] at check
  refine ⟨sel, x.after, source, ?_⟩
  cases take : targetConsumed r.context p with
  | true =>
    have mark := check.1.1.2.trans take
    have kind : x.access.kind = .consume := by simpa [take] using check.1.1.1
    have atDest : x.access.place = dest := by
      have eq : [dest] = [x.access.place] := by simpa only [mark, Bool.not_true, Bool.false_or,
        pending, beq_iff_eq] using check.1.2
      exact (List.cons.inj eq).1.symm
    have takenOld : updateArgMatches r.events old = true := by simpa [take] using matched
    obtain ⟨put, v, get, added⟩ := consume_step x.advance kind
    simp only [mark, ↓reduceIte] at added
    obtain ⟨tail, all⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
    have seen : RowEvent.access x.access (some v) ∈ r.events := by simp [all, added]
    have oldEq := Option.some.inj (marked_value takenOld seen mark)
    rw [atDest] at mem
    rw [before, atDest, oldEq] at get
    rw [before, atDest] at put
    have physical := (taken (x := x) operand (p := p) rfl kind).typed
    rw [before, atDest] at physical
    exact ⟨mem, after, .inl ⟨rfl, get, put, physical⟩⟩
  | false =>
    have kind : x.access.kind = .read := by simpa [take] using check.1.1.1
    have same := (x.advance.read_store kind).trans before
    have initial : stateBeforeLast r.context r.input r.node.evs = (r.captures r.node.evs.dropLast).input :=
      (r.capturePositions r.node.evs.dropLast).2.2.1.symm
    have count := (r.capturePositions r.node.evs.dropLast).2.1
    simp only [take, Bool.false_eq_true, ↓reduceIte, initial, ← count] at matched
    split at matched
    · rename_i access value found get
      have eq := Option.some.inj (found.symm.trans event)
      subst access
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at matched
      rw [matched.1.2] at mem
      refine ⟨mem, after, .inr ⟨rfl, same, ?_⟩⟩
      rw [matched.2]
      exact get
    · contradiction

/-- An update whose target's type has copy reads the target, and the value
stays there until the call. The read is at a place of the target's type, or
the target names a stored measure. -/
theorem copiedRead {p : RPlace Ty} {args : List (Arg Ty)} {s : Store} {prior : List RowEvent}
    {dest : Place} {old : Owned}
    (last : r.node.evs = r.node.evs.dropLast ++ [.update p fn args ws])
    (cut : r.boundary r.node.evs.dropLast s prior)
    (nf : dest.root.isFrozen = false)
    (selected : resolvePlace r.R.tc r.b (r.R.val r.m r.f) r.store r.f.act p = some (.one dest))
    (matched : updateMatches r.context (r.R.val r.m r.f) r.store r.f.act r.input
      (stateBeforeLast r.context r.input r.node.evs) r.node.evs r.events p [dest] old = true)
    (read : targetConsumed r.context p = false) :
    r.store.get? dest = some (.owned old) ∧
      ((∃ i, p.steps.getLast? = some (.measure i)) ∨
        ∃ ty, r.b.placeTy r.R.tc p = some ty ∧
          RowEdit.selectionPlaced r.R.tc s (r.R.rootTy r.st.frames s) ty (.one dest) = true) := by
  obtain ⟨x, _, event, before, _, _, _, check, _, operand⟩ := targetAt (r := r) last cut
  obtain ⟨_, _, _, _, typed⟩ := operand p rfl
  have chosen : resolvePlace r.context.tc r.context.body (r.R.val r.m r.f) r.store r.f.act p =
      some (.one dest) := selected
  simp only [updateMatches, chosen, beq_self_eq_true, Bool.true_and] at matched
  simp only [accessMatches, targetAccess, Bool.and_eq_true, beq_iff_eq] at check
  have kind : x.access.kind = .read := by simpa [read] using check.1.1.1
  have initial : stateBeforeLast r.context r.input r.node.evs = (r.captures r.node.evs.dropLast).input :=
    (r.capturePositions r.node.evs.dropLast).2.2.1.symm
  have count := (r.capturePositions r.node.evs.dropLast).2.1
  simp only [read, Bool.false_eq_true, ↓reduceIte, initial, ← count] at matched
  split at matched
  · rename_i access value found get
    have eq := Option.some.inj (found.symm.trans event)
    subst access
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at matched
    refine ⟨by rw [matched.2]; exact get, ?_⟩
    have isRead : (x.access.kind == .read) = true := by rw [kind]; rfl
    simp only [RowEdit.editTyped, isRead, ↓reduceIte, matched.1.2, before] at typed
    split at typed
    · rename_i i measure
      exact .inl ⟨i, measure⟩
    · obtain ⟨ty, type, placed⟩ := any_witness typed
      exact .inr ⟨ty, type, (RowEdit.selectionPlaced_root (z := .one dest) (r.typesAfter_of nf)).symm.trans placed⟩
  · contradiction

/-- Compare the operand that was actually read or taken. The control
has already checked its exact single destination. Membership in the
checked selection at the earlier cut suffices for both comparisons. -/
theorem selectedTarget {d : RowContext C P Ty} {G : TargetMap} {p : RPlace Ty}
    {args : List (Arg Ty)} {s : Store} {prior : List RowEvent} {dest : Place} {old : Owned}
    (last : d.node.evs = d.node.evs.dropLast ++ [.update p fn args ws])
    (cut : d.boundary d.node.evs.dropLast s prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (stateBeforeLast d.context d.input d.node.evs) = true)
    (ready : FirstEvent.Ready d.context (stateBeforeLast d.context d.input d.node.evs) p)
    (pending : d.ctl.pendingDest = [dest]) (nf : dest.root.isFrozen = false)
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true) :
    ∃ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p, ∃ sel : Sel, dest ∈ sel.places ∧
      RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l sel := by
  obtain ⟨sel, _, fresh, mem, _⟩ := target (r := d.toRowRun) last cut pending selected matched
  obtain ⟨x, _, _, same, _⟩ := targetAt (r := d.toRowRun) last cut
  have roots := ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 x).1
  rw [same] at roots
  obtain ⟨l, hl, chosen⟩ := RowBinding.boundary_place (d := d.toInput) cut good shared ready roots fresh mem nf
  exact ⟨l, hl, sel, mem, chosen⟩

/-- A marked clear seen during argument evaluation is precisely the
target access after the resolution reads. Its preceding records and
store therefore give the same fresh selection at the boundary. -/
theorem selectedTake {d : RowContext C P Ty} {G : TargetMap} {p : RPlace Ty}
    {args : List (Arg Ty)} {s : Store} {prior : List RowEvent} {x : RowAccess d.toRowRun}
    (last : d.node.evs = d.node.evs.dropLast ++ [.update p fn args ws])
    (cut : d.boundary d.node.evs.dropLast s prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (stateBeforeLast d.context d.input d.node.evs) = true)
    (ready : FirstEvent.Ready d.context (stateBeforeLast d.context d.input d.node.evs) p)
    (index : (RowEvent.accesses x.prior).length + 1 =
      argumentStart d.widths d.context (d.captures d.node.evs.dropLast) (.update p fn args ws))
    (taken : Taken x p) :
    ∃ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p, ∃ sel : Sel,
      x.access.place ∈ sel.places ∧ RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l sel := by
  obtain ⟨y, count, _, before, refs, types, _⟩ := targetAt (r := d.toRowRun) last cut
  rw [argumentStart] at index
  obtain ⟨same, records⟩ := x.path.same_cut d.f.point y.path ((Nat.succ.inj index).trans count.symm)
  obtain ⟨sel, fresh, mem⟩ := taken.selected
  have roots := ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 x).1
  have nf := x.unfrozen taken.nonread
  rw [same, before, records] at fresh
  rw [refs, types] at fresh
  rw [same, before] at roots
  obtain ⟨l, hl, chosen⟩ := RowBinding.boundary_place (d := d.toInput) cut good shared ready roots fresh mem nf
  exact ⟨l, hl, sel, mem, chosen⟩

end Kernel.CallAccess
