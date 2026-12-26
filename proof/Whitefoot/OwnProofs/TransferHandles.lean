import Whitefoot.OwnProofs.AttemptsRealized
import Whitefoot.OwnProofs.RowFound

/-!
# A self transfer keeps the types of the handles it moves

The node of a self transfer moves each argument's temporary into its parameter.
What it writes into an owned parameter is what the consumption just before
found in the temporary (`transfer_entry`), and both have the parameter's type
(`Named`). What it writes into a reference parameter and the binding of its
entry target has no owned type.
-/

namespace Kernel
namespace HandleTypes

open AttemptsRealized

section
variable {Ty : Type} {c : Ctx Ty} {before : Nat → Option Store} {accs : List Access}

/-- What a write of a transfer leaves: into an owned parameter, what the access
just before it found in its argument's temporary. The other writes are of
reference parameters and of the bindings of their entry targets. -/
theorem transfer_entry : ∀ (is : List Nat) (n m : Nat) {sa : SAccess Ty} {w : Written Ty},
    (is.flatMap (passAccesses c))[m]? = some sa → sa.kind = .write →
    writeEntryAt m (is.flatMap (passAccesses c)) (transferWrites c before accs n is) = some w →
    sa.locs = [] ∨
    (∃ (i : Nat) (x : String) (t : Ty) (y : String), c.body.params[i]? = some (x, t, BindMode.ref) ∧
      (y = x ∨ y = entryName x) ∧ sa.locs = [bindingLoc y]) ∨
    ∃ (i : Nat) (x : String) (t : Ty) (k : Nat), c.body.params[i]? = some (x, t, BindMode.own) ∧ m = k + 1 ∧
      sa.locs = [bindingLoc x] ∧
      (is.flatMap (passAccesses c))[k]? = some ⟨.consume, [bindingLoc (tempName "arg" i)], false, none, none⟩ ∧
      w = .value (foundAt before accs (n + k))
  | [], _, _, _, _, at_, _, _ => by simp at at_
  | i :: is, n, m, sa, w, at_, wr, h => by
    simp only [List.flatMap_cons, passAccesses] at at_ h ⊢
    simp only [transferWrites] at h
    rcases hp : c.body.params[i]? with _ | ⟨x, t, mode⟩
    · simp only [hp, List.cons_append, List.nil_append] at at_ h ⊢
      match m, at_, h with
      | 0, at_, _ =>
        obtain rfl := Option.some.inj at_
        cases wr
      | 1, at_, _ =>
        obtain rfl := Option.some.inj at_
        exact .inl rfl
      | m + 2, at_, h =>
        rcases transfer_entry is (n + 2) m (by simpa only [List.getElem?_cons_succ] using at_) wr h with
          none_ | ref | ⟨i', x, t, k, par, eq, locs, here, val⟩
        · exact .inl none_
        · exact .inr (.inl ref)
        · exact .inr (.inr ⟨i', x, t, k + 2, par, by omega, locs,
            by simpa only [List.getElem?_cons_succ] using here,
            by rw [val, show n + 2 + k = n + (k + 2) by omega]⟩)
    · cases mode with
      | own =>
        simp only [hp, List.cons_append, List.nil_append] at at_ h ⊢
        match m, at_, h with
        | 0, at_, _ =>
          obtain rfl := Option.some.inj at_
          cases wr
        | 1, at_, h =>
          obtain rfl := Option.some.inj at_
          exact .inr (.inr ⟨i, x, t, 0, hp, rfl, rfl, rfl, (Option.some.inj h).symm⟩)
        | m + 2, at_, h =>
          rcases transfer_entry is (n + 2) m (by simpa only [List.getElem?_cons_succ] using at_) wr h with
            none_ | ref | ⟨i', x, t, k, par, eq, locs, here, val⟩
          · exact .inl none_
          · exact .inr (.inl ref)
          · exact .inr (.inr ⟨i', x, t, k + 2, par, by omega, locs,
              by simpa only [List.getElem?_cons_succ] using here,
              by rw [val, show n + 2 + k = n + (k + 2) by omega]⟩)
      | ref =>
        simp only [hp, List.cons_append, List.nil_append] at at_ h ⊢
        match m, at_, h with
        | 0, at_, _ =>
          obtain rfl := Option.some.inj at_
          cases wr
        | 1, at_, _ =>
          obtain rfl := Option.some.inj at_
          exact .inr (.inl ⟨i, x, t, x, hp, .inl rfl, rfl⟩)
        | 2, at_, _ =>
          obtain rfl := Option.some.inj at_
          exact .inr (.inl ⟨i, x, t, entryName x, hp, .inr rfl, rfl⟩)
        | m + 3, at_, h =>
          rcases transfer_entry is (n + 3) m (by simpa only [List.getElem?_cons_succ] using at_) wr h with
            none_ | ref | ⟨i', x, t, k, par, eq, locs, here, val⟩
          · exact .inl none_
          · exact .inr (.inl ref)
          · exact .inr (.inr ⟨i', x, t, k + 3, par, by omega, locs,
              by simpa only [List.getElem?_cons_succ] using here,
              by rw [val, show n + 3 + k = n + (k + 3) by omega]⟩)

end

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P} {H : List (ObjId × ObjKind × Ty)}

/-- The binding of a parameter's entry target has no type. -/
theorem entry_unnamed {K : Machine P → Prop} (reach : R.ReachedWith K m) {fn : Nat} {x : String} {T : Ty} :
    ¬ Named R fn (entryName x) T := by
  rintro (⟨b, body, decl⟩ | ⟨i, eq, _⟩)
  · obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
    have user := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp names b (List.mem_of_getElem? body))).2
    obtain ⟨p, mem, _⟩ := Option.map_eq_some_iff.mp decl
    have mem : entryName x ∈ (b.params ++ b.locals).map Prod.fst :=
      List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some mem, by simpa using List.find?_some mem⟩
    have user := List.all_eq_true.mp user _ (List.mem_append_left _ (List.mem_append_left _ mem))
    rw [Creation.entry_machine] at user
    cases user
  · exact entry_ne_argument x i eq

/-- The store a self transfer's row leaves holds only handles of the list, at
their types. -/
theorem transfer_typed (reach : R.Reached m) (typed : Typed R H m) (running : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store evs ctl) {fn j : Nat} {b : Body Ty} {node : Node Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (moves : node.transfers = true) : ∀ r t, TypedRoot R H m.strands r t → Good R.tc H store r t := by
  have real := reach.1
  obtain ⟨fn', j', point', hz⟩ := realizes_at real running
  rw [point] at point'
  cases point'
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node', at_, acts, leaves⟩ := stepRealizes_ok hz
  obtain ⟨b', body', _, atNode', context⟩ := nodeAt?_some at_
  obtain rfl := Option.some.inj (body.symm.trans body')
  obtain rfl := Option.some.inj (atNode.symm.trans atNode')
  have single := SelfTransfer.singleton real.2.2.2.1 body atNode (nodeFormed_of_programFormed real.2.1 at_) moves
  have cb : c.body = b := by rw [context]
  have ct : c.tc = R.tc := by rw [context]
  have written := (stepLeaves_parts leaves).writesMatchSources
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨⟨⟨_, _⟩, matched⟩, _⟩ := acts
  unfold writesMatchSources at written
  rw [single] at matched written
  have writes := (RowWrites.matches_cons written).2.1
  have list : nodeAccesses (keyWidths (R.val m f)) c a [.transfer fn b.params.length] =
      (List.range b.params.length).flatMap (passAccesses c) := by
    simp only [nodeAccesses, nodeAccessesFrom, List.append_nil]
    rfl
  rw [list] at matched
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have inStack : f ∈ st.frames := by
    obtain ⟨_, stack⟩ := running.2.2.2.2.2
    rw [stack]
    exact List.mem_cons_self
  -- the running activation's bindings have the types its function gives them
  have named : ∀ {y T}, TypedRoot R H m.strands (.binding f.act y) T → Named R fn y T := by
    rintro y T ⟨z, hz, g, hg, act, fn', k, point', named⟩
    obtain ⟨_, rfl⟩ := ExitActs.frames_unique reach hz mem hg inStack act
    rw [point] at point'
    cases point'
    exact named
  have nodup := StateRuns.names_nodup reach body
  refine (execRow_induction st.reach (Code.rowAt R.code f.point f.act) m.store store evs ctl exec
    (fun u acc => (∀ r t, TypedRoot R H m.strands r t → Good R.tc H u r t) ∧
      ∀ n, n < (RowEvent.accesses acc).length → ∀ v, rowStoreBefore R.code m st f n = some v →
        ∀ r t, TypedRoot R H m.strands r t → Good R.tc H v r t)
    ⟨typed.roots, fun n less => absurd less (Nat.not_lt_zero n)⟩ ?_).1
  intro row u acc x added next t path move rest ⟨good, earlier⟩
  have now : rowStoreBefore R.code m st f (RowEvent.accesses acc).length = some u := path.storeBefore
  have after : rowStoreBefore R.code m st f (RowEvent.accesses (acc ++ added)).length = some t :=
    (RowPrefix.step path move).storeBefore
  have count := count_step acc move
  refine ⟨?_, fun n less v at' => ?_⟩
  rotate_left
  · rcases Nat.lt_or_ge n (RowEvent.accesses acc).length with lt | ge
    · exact earlier n lt v at'
    · obtain rfl : n = (RowEvent.accesses acc).length := by omega
      rw [now] at at'
      obtain rfl := Option.some.inj at'
      exact good
  obtain ⟨tail, split⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have here := access_here acc move split
  obtain ⟨sa, _, static, fits⟩ := placed_at _ _ _ _ matched here
  have kind := (matched_kind fits).1
  cases hk : x.kind with
  | read =>
    rw [RowShape.advance_read move hk]
    exact good
  | consume =>
    obtain ⟨put, _⟩ := RowShape.advance_consume move hk
    intro r ty root
    by_cases same : r = x.place.root
    · subst same
      exact (good _ _ root).put put fun _ eq => nomatch eq
    · exact (good _ _ root).apart put same
  | write =>
    obtain ⟨h, left⟩ := advance_leaves move hk
    have wr : sa.kind = .write := kind.symm.trans hk
    obtain ⟨w, entry, gives⟩ := held_entry _ 0 _ _ writes static wr
    have stored : leftAt (rowStoreBefore R.code m st f) (RowEvent.accesses evs)
        (0 + (RowEvent.accesses acc).length) = some h := by
      rw [count] at after
      rw [Nat.zero_add]
      simp only [leftAt, here, after, Option.bind_eq_bind, Option.bind_some, left]
    rw [stored] at gives
    intro r ty root
    rcases RowShape.advance_write move hk left with put | same
    rotate_left
    · rw [same]
      exact good r ty root
    by_cases same : r = x.place.root
    rotate_left
    · exact (good _ _ root).apart put same
    subst same
    refine (good _ _ root).put put fun h' eq => ?_
    obtain rfl := Option.some.inj eq
    rcases transfer_entry (List.range b.params.length) 0 _ static wr entry with
      none_ | ⟨i, y, t', z, par, name, locs⟩ | ⟨i, y, t', k, par, index, locs, taken, val⟩
    · have plain : sa.isWord = false := by
        obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? static)
        exact pass_plain mem
      have found := matched_storage fits plain
      simp [none_] at found
    · have place : x.place = Place.binding f.act z := binding_place locs fits
      rw [cb] at par
      rw [place] at root
      exfalso
      rcases name with rfl | rfl
      · cases ((named root).decl reach body (StructuralRow.param_decl nodup (List.mem_of_getElem? par))).2
      · exact entry_unnamed reach (named root)
    · have place : x.place = Place.binding f.act y := binding_place locs fits
      rw [cb] at par
      rw [place] at root ⊢
      obtain ⟨rfl, _⟩ := (named root).decl reach body (StructuralRow.param_decl nodup (List.mem_of_getElem? par))
      refine .inl ⟨ty, by simp [Place.binding, RowKept.walk], ?_⟩
      -- the value is what the consumption just before found in the temporary
      subst val
      simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at gives
      have found := gives.2.symm
      unfold foundAt at found
      obtain ⟨u', at', found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨v, before_, get⟩ := Option.bind_eq_some_iff.mp found
      rw [Nat.zero_add] at at' before_
      obtain ⟨sb, _, static', fits'⟩ := placed_at _ _ _ _ matched at'
      rw [taken] at static'
      obtain rfl := Option.some.inj static'
      have place' : u'.place = Place.binding f.act (tempName "arg" i) := binding_place rfl fits'
      rw [place'] at get
      have tys : (paramTys R.prog fn)[i]? = some ty := by simp [paramTys, body, par]
      have there := earlier k (by omega) v before_ (.binding f.act (tempName "arg" i)) ty
        ⟨st, mem, f, inStack, rfl, fn, j, point, .inr ⟨i, rfl, tys⟩⟩
      exact Good.read (q := Place.binding f.act (tempName "arg" i)) there
        (by simp [Place.binding, RowKept.walk]) get

end HandleTypes
end Kernel
