import Whitefoot.DescribeProof.Expressions.ActsRead
import Whitefoot.OpProof.FactsExact

/-!
# The act of an operation's row is taken (#2122)

The act `.row name r args ty` names the result of the row `r` at its operands:
a value of its own, or an older result of the same row at the same operands.
Where the row gives a result at what the operands hold, the act is taken and
its name stands for that result (`row_named`). `count_applies` and
`count_domain` are the one row a statement applies with no operation written:
the `+` by which a counted loop's counter goes on.
-/

namespace Kernel
namespace DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-- The node a row's act leaves its name standing for. -/
structure RowFound (st : State σ) (name r : String) (args : List String) (ty : σ.Ty) (T : State σ)
    (m : SNode σ) (ys : List String) : Prop where
  mem : m ∈ T.nodes
  called : m.name = T.canon name
  kind : m.kind = .val (.row r ys)
  type : m.ty = ty
  same : σ.sameOperands (· == ·) r ys (args.map st.canon) = true
  only : ∀ k ∈ T.nodes, k ∈ st.nodes ∨ k = m
  kept : ∀ k ∈ st.nodes, k ∈ T.nodes

private theorem zip_self : ∀ xs : List String, ((xs.zip xs).all fun (x, y) => x == y) = true
  | [] => rfl
  | x :: xs => by simpa using zip_self xs

theorem applyRow_found (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name : String}
    (fresh : st.fresh name = true) (r : String) (args : List String) (ty : σ.Ty) :
    ∃ m ys, RowFound st name r args ty (st.applyRow name r args ty) m ys := by
  obtain ⟨new, alias_, _, _⟩ := fresh_parts fresh
  have alias_ : st.aliases.lookup name = none := Option.isNone_iff_eq_none.mp alias_
  obtain ⟨T, is⟩ : ∃ T, T = st.applyRow name r args ty := ⟨_, rfl⟩
  rw [← is]
  unfold State.applyRow at is
  dsimp only at is
  split at is
  · rename_i m found
    have mem := List.mem_of_find?_eq_some found
    have p := List.find?_some found
    split at p
    · rename_i s ys kind
      simp only [Bool.and_eq_true, beq_iff_eq] at p
      obtain ⟨⟨rfl, same⟩, type⟩ := p
      have called : (st.alias name m.name).canon name = m.name :=
        alias_canon_self new (fun eq => not_named new mem eq.symm) (wf_canon wf m mem)
      subst is
      exact ⟨m, ys, by rw [alias_nodes]; exact mem, called.symm, kind, (laws.same_ty _ _ type).symm, same,
        fun k memk => Or.inl (by rw [alias_nodes] at memk; exact memk), fun k memk => by rw [alias_nodes]; exact memk⟩
    · cases p
  · have rels := foldl_relsAdded (src := .row) (g := fun (st : State σ) (p : Rel × Nat) =>
      st.addFact s!"{name}:row{p.2}" [] (.rel p.1) .row) (fun s r i => ⟨_, rfl⟩)
      (σ.rowFacts r ((args.map st.canon).map (st.addValue name (.row r (args.map st.canon)) ty).termOf)
        (.name name)).zipIdx (st.addValue name (.row r (args.map st.canon)) ty)
    have rels : RelsAdded (st.addValue name (.row r (args.map st.canon)) ty) _ .row T := by
      rw [is]
      exact rels
    have nodes := rels.nodes
    rw [addValue_new_nodes st name _ ty new] at nodes
    refine ⟨⟨name, .val (.row r (args.map st.canon)), ty⟩, args.map st.canon, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · rw [nodes]
      exact List.mem_cons_self
    · show name = T.canon name
      unfold State.canon
      rw [rels.aliases, addValue_aliases, alias_]
      rfl
    · unfold StateSetting.sameOperands
      rw [Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inl ⟨beq_self_eq_true _, zip_self _⟩
    · intro k memk
      rw [nodes] at memk
      exact (List.mem_cons.1 memk).symm
    · intro k memk
      rw [nodes]
      exact List.mem_cons_of_mem _ memk

private theorem mapM_contents {memo : List (String × Option Held)} : ∀ {xs : List String} {ws : List Owned},
    xs.length = ws.length → (∀ x w, (x, w) ∈ xs.zip ws → contentIn memo x = some (.owned w)) →
      xs.mapM (contentValue memo) = some ws
  | [], [], _, _ => by simp
  | [], _ :: _, len, _ => by cases len
  | _ :: _, [], len, _ => by cases len
  | x :: xs, w :: ws, len, holds => by
    have first := contentValue_of (holds x w (by rw [List.zip_cons_cons]; exact List.mem_cons_self))
    have rest := mapM_contents (Nat.succ.inj len) fun y u mem =>
      holds y u (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ mem)
    rw [List.mapM_cons, first, rest]
    rfl

/-- **A row's act.** Where each operand stands for a value and the row gives a
result of the act's type at them, the act is taken and its name stands for the
result. -/
theorem row_named (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name r : String}
    {args : List String} {ty : σ.Ty} (formed : (Act.row name r args ty).formedIn st = true) (a : ArrivalAt σ)
    {v : SValuation} {ws : List Owned} (len : args.length = ws.length)
    (holds : ∀ x w, (x, w) ∈ args.zip ws → contentIn (evalAll σ v st) (st.canon x) = some (.owned w))
    {w : Owned} (gives : σ.apply r ws = some w) (typed : typedHeld σ (.owned w) ty = true) :
    Named st (.row name r args ty) name a v (.owned w) := by
  have fresh : st.fresh name = true := by
    have parts : (st.fresh name && args.all st.readsVal && st.truthOperands r (args.map st.canon)) = true := formed
    simp only [Bool.and_eq_true] at parts
    exact parts.1.1
  have wf' : (st.applyRow name r args ty).WellFormed = true := (perform_wf transfersExtend laws wf formed).2
  obtain ⟨m, ys, found⟩ := applyRow_found laws wf fresh r args ty
  have operands : (args.map st.canon).mapM (contentValue (evalAll σ v (st.applyRow name r args ty))) = some ws := by
    refine mapM_contents (by rw [List.length_map]; exact len) fun y u mem => ?_
    rw [List.zip_map_left] at mem
    obtain ⟨⟨x, u'⟩, mem, is⟩ := List.mem_map.1 mem
    cases is
    have old := holds x u' mem
    obtain ⟨k, memk, called⟩ := node_of_content old
    have same := content_sub v wf wf' found.kept k memk
    rw [called] at same
    exact same.trans old
  have content : contentIn (evalAll σ v (st.applyRow name r args ty)) m.name = some (.owned w) := by
    rw [node_content wf' v found.mem, evalNode_val found.kind]
    unfold nodeContent
    rw [found.kind]
    dsimp only
    rw [sameOperands_content laws found.same, operands]
    show Option.filter _ ((σ.apply r ws).map Held.owned) = _
    rw [gives]
    exact filter_some_of (inTypeRange_of_typedHeld (by rw [found.type]; exact typed))
  refine ⟨⟨rfl, fun k memk new => ?_⟩, ?_, ?_⟩
  · rcases found.only k memk with old | rfl
    · rw [has_of_mem old] at new
      cases new
    · refine ⟨?_, fun h' eq => ?_⟩
      · show (contentIn (evalAll σ v (st.applyRow name r args ty)) _).isSome = true
        rw [content]
        rfl
      · have eq : contentIn (evalAll σ v (st.applyRow name r args ty)) _ = some h' := eq
        rw [content] at eq
        cases eq
        rw [found.type]
        exact typed
  · show (st.applyRow name r args ty).isVal ((st.applyRow name r args ty).canon name) = true
    rw [← found.called]
    exact isVal_of_node (wf_parts wf').1 found.mem found.kind
  · show contentIn _ ((st.applyRow name r args ty).canon name) = _
    rw [← found.called]
    exact content

/-! ## The counter's row -/

theorem count_parts : rowKeyParts (rowKeyOf "+" []) = ("+", []) := by decide +kernel

theorem spell_add : OpFamily.ofSpelling? "+" = some (.op .add) := by
  first | decide +kernel | decide | rfl

/-- The sum's Domain at a length and one: whether the sum is a length. -/
theorem count_domain {i : Int} (low : IntTy.u64.mem i = true) :
    Op.domainAt .add [] [.int 64 false i, .int 64 false 1] = some (IntTy.u64.mem (i + 1)) := by
  rw [Op.domainAt_single rows_add]
  show (int2? [IntTy.u64.val i, IntTy.u64.val 1]).map _ = _
  rw [int2?_val low (by decide)]
  rfl

/-- A length and one have a sum exactly where the sum is a length. -/
theorem count_applies {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
    (reading : StateReading src prm sp bound) {i : Int} (low : IntTy.u64.mem i = true) :
    σ.apply (rowKeyOf "+" []) [.int 64 false i, .int 64 false 1] =
      if IntTy.u64.mem (i + 1) then some (.int 64 false (i + 1)) else none := by
  have applied : Op.apply .add [] [.int 64 false i, .int 64 false 1] =
      if IntTy.u64.mem (i + 1) then some (.int 64 false (i + 1)) else none := by
    rw [Op.apply_single rows_add]
    unfold ScalarRow.eval
    show (match int2? [IntTy.u64.val i, IntTy.u64.val 1] with
      | some d => if rowAdd.domain .add d then some (rowAdd.value .add d) else none
      | none => none) = _
    rw [int2?_val low (by decide)]
    rfl
  rw [reading.operation, count_parts, reading.table "+" [] _ .add spell_add]
  unfold tableOperation
  rw [spell_add]
  show (match Op.apply .add [] [.int 64 false i, .int 64 false 1],
      Op.domainAt .add [] [.int 64 false i, .int 64 false 1] with
    | some v, _ => (Except.ok v : Except String Owned)
    | none, some false => .error (domainFailureText "+")
    | none, _ => .error s!"no row of {"+"} takes these operands").toOption = _
  rw [applied, count_domain low]
  cases IntTy.u64.mem (i + 1) <;> rfl

end DescribeProof
end Kernel
