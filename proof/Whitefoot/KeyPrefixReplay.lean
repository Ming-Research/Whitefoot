module

public import Whitefoot.ByteProgress

/-! # Replaying a key after a successful place prefix -/

@[expose] public section

namespace Kernel.RowProgress

private def Continues (k : Held → Row Held) (first full : Row Held) : Prop :=
  ∀ xs v, KeySite.replay first xs = some v →
    ∀ ys, KeySite.replay full (xs ++ ys) = KeySite.replay (k v) ys

private theorem continues (k : Held → Row Held) : OperandRelation (Continues k) where
  outside := by intro _ xs _ h; cases xs <;> cases h
  read := by
    intro p a b ih xs v h ys
    cases xs with
    | nil => cases h
    | cons x xs => exact ih x xs v h ys
  consume := by
    intro p a b mark ih xs v h ys
    cases xs with
    | nil => cases h
    | cons x xs => exact ih x xs v h ys

/-- The answers through a successful index are consumed before any
answers for the atom, even if that atom consumes no answers. -/
theorem replay_after {prm : RowParams} {src : Source} {sc : List (String × String)}
    {base : Walk.KeyBase} {remaining : Nat} {act : ActId} {xs : List Held} {v : Held}
    (before : KeySite.replay (Walk.KeyBase.beforeOperand prm src sc base remaining act Operand.back) xs = some v)
    (k : Held → Row Held) (ys : List Held) :
    KeySite.replay (Walk.KeyBase.beforeOperand prm src sc base remaining act k) (xs ++ ys) =
      KeySite.replay (k v) ys := by
  have finish : ∀ q : KeyedPlace, Continues k (Operand.back q.borrowed) (k q.borrowed) := by
    intro q xs v h
    cases xs <;> cases h
    intro ys
    rfl
  exact ((continues k).operands prm src act sc base.fuel).2.2.1
    { place := Place.binding act base.binding } (base.steps.take (base.steps.length - remaining))
    _ _ finish xs v before ys

theorem Replay.width_base {prm : RowParams} {src : Source} {sc : List (String × String)}
    {base : Walk.KeyBase} {remaining fuel : Nat} {operand : Tree} {act : ActId} {xs b ps ds}
    (found : KeySite.replay (Walk.KeyBase.operandRow prm src sc base remaining fuel operand act) xs =
      some (.range b ps ds)) (actor : ActId) :
    ∃ q qs via, KeySite.replay (Walk.KeyBase.operandRow prm src sc base remaining fuel operand actor) xs =
      some (.range q qs via) ∧ ps.length = qs.length := by
  have both : Replay.Pair (Walk.KeyBase.operandRow prm src sc base remaining fuel operand act)
      (Walk.KeyBase.operandRow prm src sc base remaining fuel operand actor) := by
    unfold Walk.KeyBase.operandRow Walk.KeyBase.beforeOperand
    apply (Replay.pair prm src act actor sc base.fuel).2.2.1
    intro _ _
    exact (Replay.pair prm src act actor sc fuel).1 operand Operand.back Operand.back (fun _ _ h => .back h)
  obtain ⟨_, eq, like⟩ := both.replay found
  cases like
  exact ⟨_, _, _, eq, by assumption⟩

/-- Cursor.block for the journal entry emitted by Walk.steps. The input
slice splits at the start of the atom. Only the prefix and the atom
are replayed separately by the caller. -/
theorem Cursor.block_after {T : Type} [Journal T] {tc : TypeCells T} {input : Input T}
    {s : WalkState T} {xs : List Held} {prior : Prior} {tail : Tape T}
    {prm : RowParams} {src : Source} {sc : List (String × String)} {base : Walk.KeyBase}
    {remaining fuel : Nat} {operand : Tree} {act : ActId} {pre values v b ps ds}
    (cur : Cursor tc input s xs prior) (rest : s.rest = some .keyByte :: tail)
    (listed : Listed (addSite s tail ⟨operand, base.start, s.offset,
      Walk.KeyBase.operandRow prm src sc base remaining fuel operand⟩))
    (cut : (input.values.take (KeySite.offset prior s.offset)).drop (KeySite.offset prior base.start) =
      pre ++ values)
    (before : KeySite.replay (Walk.KeyBase.beforeOperand prm src sc base remaining act Operand.back) pre = some v)
    (atom : KeySite.replay (withAtom prm src act sc fuel operand Operand.back) values = some (.range b ps ds)) :
    ∃ flat, Accepts tc (List.replicate ps.length (some .keyByte) ++ flat) xs ∧
      ∀ used left, xs = used ++ left → used.length = ps.length → Accepts tc flat left →
      ∃ more, Cursor tc input (addSite s tail ⟨operand, base.start, s.offset,
        Walk.KeyBase.operandRow prm src sc base remaining fuel operand⟩) left more ∧
        Later s.offset prior (s.offset + 1) more := by
  have ran : KeySite.replay (Walk.KeyBase.operandRow prm src sc base remaining fuel operand act)
      (pre ++ values) = some (.range b ps ds) :=
    (replay_after before (fun _ => withAtom prm src act sc fuel operand Operand.back) values).trans atom
  obtain ⟨q, qs, via, found, width⟩ := Replay.width_base ran input.actor
  obtain ⟨used, all, count⟩ := cur.position
  rw [width]
  refine cur.block rest listed rfl ?_ (b := q) (qs := qs) (ds := via) ?_
  · change KeySite.offset prior s.offset ≤ input.values.length
    rw [← count, all, List.length_append]
    omega
  · rw [← cut] at found
    exact found

end Kernel.RowProgress

namespace Kernel.RowProgress
variable {T I P : Type} {K L : List Held → (I → Row P) → Prop}
  {xs : List Held} {ev : I → Row P}

variable [Journal T] {tc : TypeCells T} {input : Input T} {s : WalkState T} {prior : Prior}

/-- The step for a byte key entered after executing the preceding
place steps. The earlier cursor and its answers witness where replay
starts. The current cursor determines where the atom starts. -/
theorem keyStep_after {base : Walk.KeyBase} {remaining : Nat}
    {start : WalkState T} {initial : Prior} {pre : List Held} {v : Held}
    {prm : RowParams} {src act scope fuel operand}
    {J : WalkState T → List Place → Prop} (k : Prelude.MapKey → List Place → I → Row P)
    (cur : Cursor tc input s xs prior)
    (earlier : Cursor tc input start (pre ++ xs) initial)
    (beginning : start.offset = base.start)
    (past : Later start.offset initial s.offset prior)
    (before : KeySite.replay (Walk.KeyBase.beforeOperand prm src scope base remaining act Operand.back) pre = some v)
    (run : Follows (Back (Returned tc input s.offset prior
      (fun t v => ∃ b ps ds, v = .range b ps ds ∧ J t ps))) xs
        (fun _ : Unit => withAtom prm src act scope fuel operand Operand.back))
    (next : ∀ t ps, J t ps → ∃ tail, t.rest = some .keyByte :: tail ∧
      let u := addSite t tail ⟨operand,base.start,t.offset,Walk.KeyBase.operandRow prm src scope base remaining fuel operand⟩
      Listed u ∧ ∀ key : Prelude.MapKey, key.length = ps.length → ∀ left after,
        Cursor tc input u left after → Later s.offset prior u.offset after → Follows K left (k key ps)) :
    Follows K xs (fun i => withAtom prm src act scope fuel operand fun v =>
      match v with
      | .range _ ps _ => Row.readKeyBytes ps fun key => k key ps i
      | _ => .outside "a map subscript needs a map and a byte range") := by
  let cont : Held → I → Row P := fun v i => match v with
    | .range _ ps _ => Row.readKeyBytes ps fun key => k key ps i
    | _ => .outside "a map subscript needs a map and a byte range"
  change Follows K xs (fun i => withAtom prm src act scope fuel operand (fun v => cont v i))
  conv => arg 3; ext i; rw [Operand.withAtom_graft]
  apply graft run cont
  rintro taken rest v eq replay ⟨t,qs,c,later,b,ps,ds,rfl,j⟩
  subst xs
  rw [← List.append_assoc] at earlier
  obtain ⟨_, slice⟩ := earlier.slice c (past.trans later)
  rw [beginning] at slice
  obtain ⟨tail,e,listed,more⟩ := next t ps j
  obtain ⟨flat,ok,advance⟩ := c.block_after e listed slice before replay
  apply bytes ps (fun key => k key ps) ok
  intro used left split length accept key keyLen
  obtain ⟨after,cc,d⟩ := advance used left split length accept
  exact more key keyLen left after cc (later.trans d)

end Kernel.RowProgress
