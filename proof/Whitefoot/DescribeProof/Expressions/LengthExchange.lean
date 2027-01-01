module

public import Whitefoot.DescribeProof.Expressions.LengthAtoms

/-!
# Counts after an exchange (#2272)

Both old values have been read when the first store is made. The second
write uses the first value node, even if its original binding has changed.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof _root_.Kernel.DescribeProof.Formed StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {x y ver : String} {act : Act σ} {p q : PlaceAt}
  {xs ys : List (Act σ)}

private theorem write_reads (write : p.writing x ver = some act) (ok : act.formedIn st = true) :
    st.readsVal x = true := by
  unfold PlaceAt.writing at write
  split at write
  · cases write
    simp only [Act.formedIn, Bool.and_eq_true] at ok
    exact ok.1.1.1.1.2
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 write
    simp only [Act.formedIn, Bool.and_eq_true] at ok
    exact ok.1.1.1.2

private theorem read_back (laws : StateLaws σ) (wf : WF st) (ok : st.actsFormed xs = true)
    {ty : σ.Ty} (type : RootTypes.valueTy st x = some ty)
    (read : (st.applyAll xs).readsVal x = true) : st.readsVal x = true := by
  have keeps := RootTypes.keeps_acts laws wf ok
  unfold State.readsVal at read ⊢
  rw [keeps.names.canon (RootTypes.known_of_ty type)] at read
  obtain ⟨n, found, _⟩ := node?_of_tyOf (show st.tyOf (st.canon x) = some ty from type)
  unfold State.isVal at read ⊢
  rw [keeps.nodes _ _ found] at read
  rwa [found]

private theorem after_read (laws : StateLaws σ) (entry : HeldReferences.HasEntry st)
    (made : p.reading x = some act) (ok : act.formedIn st = true)
    (read : (st.perform act).readsVal x = true) : OperandCount st [act] x := by
  unfold PlaceAt.reading at made
  split at made
  · cases made
    exact OperandCount.read laws entry ok
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    exact OperandCount.through read

private theorem write_count (front : KeepsCounts st xs) (source : OperandCount st xs x)
    (write : p.writing x ver = some act) : KeepsCounts st (xs ++ [act]) := by
  intro a b prior out taken admitted counts
  obtain ⟨mid, vals, before, last⟩ := taken_split xs taken
  rw [State.applyAll_append] at admitted
  have kept := front before (acts_back last admitted).1 counts
  obtain ⟨_, holds, _⟩ := admitted
  refine kept.bind (x := x) ?_ (source counts before) last holds
  unfold PlaceAt.writing at write
  split at write
  · cases write
    exact .inr (.inr ⟨_, _, _, rfl⟩)
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 write
    exact .inr (.inl ⟨_, _, _, rfl⟩)

private theorem count_next (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : st.actsFormed xs = true) (ok : act.formedIn (st.applyAll xs) = true)
    {ty : σ.Ty} (type : RootTypes.valueTy (st.applyAll xs) x = some ty)
    (source : OperandCount st xs x) : OperandCount st (xs ++ [act]) x := by
  intro a b prior out counts taken w holds _ h value
  obtain ⟨mid, vals, before, last⟩ := taken_split xs taken
  obtain ⟨v, admit, cover, keeps⟩ := fromAct_keeps (from_one last w holds)
  have wf := RootTypes.applyAll_wf laws (wellFormed_iff.1 well) formed
  have next := RootTypes.keeps_act laws wf ok
  obtain ⟨sub, after⟩ := Identities.perform_ok laws wf.wellFormed ok
  rw [State.applyAll_append] at value
  change contentIn (evalAll σ w ((st.applyAll xs).perform act)) (((st.applyAll xs).perform act).canon x) =
    some h at value
  rw [next.names.canon (RootTypes.known_of_ty type),
    HeldReferences.content_kept wf.wellFormed after sub keeps (has_of_tyOf type)] at value
  exact source counts before v admit cover h value

private theorem exchange_writes (laws : StateLaws σ) (entry : HeldReferences.HasEntry st)
    {a b u v : Act σ} {s t : String}
    (first : p.reading x = some a) (second : q.reading y = some b)
    (left : p.writing y s = some u) (right : q.writing x t = some v)
    (formed : st.actsFormed [a, b, u, v] = true) : KeepsCounts st [a, b, u, v] := by
  obtain ⟨ha, rest⟩ := RootTypes.formed_cons formed
  obtain ⟨hb, writes⟩ := RootTypes.formed_cons rest
  obtain ⟨hu, last⟩ := RootTypes.formed_cons writes
  have hv := RootTypes.formed_one last
  have wf := wellFormed_iff.1 entry.1
  have wa := RootTypes.perform_wf laws wf ha
  obtain ⟨ty, type⟩ := main_typed laws entry.1 (reading_main first) ha
  have type' := (RootTypes.keeps_act laws wa hb).value type
  have named := read_back laws wa (xs := [b, u]) (by
    simp only [State.actsFormed, hb, hu, Bool.and_self]) type (write_reads right hv)
  have ownsA : OperandCount st [a] x := after_read laws entry first ha named
  have ownsB : OperandCount (st.perform a) [b] y := after_read laws (entry.acts laws (acts := [a]) (by simp [State.actsFormed, ha]))
    second hb (write_reads left hu)
  have keepA : KeepsCounts st [a] := KeepsCounts.operands (operand_one (reading_operand p x _ first))
  have keepB : KeepsCounts (st.perform a) [b] := KeepsCounts.operands (operand_one (reading_operand q y _ second))
  have keepU : KeepsCounts st ([a] ++ [b] ++ [u]) :=
    write_count (KeepsCounts.append keepA keepB) (OperandCount.after ownsB keepA) left
  have before : st.actsFormed [a] = true := by simp [State.actsFormed, ha]
  have pair : st.actsFormed [a, b] = true := by simp [State.actsFormed, ha, hb]
  have saved : OperandCount st ([a] ++ [b]) x := count_next laws entry.1 before hb type ownsA
  exact write_count keepU (count_next laws entry.1 pair hu type' saved) right

theorem KeepsCounts.exchange (laws : StateLaws σ) (entry : HeldReferences.HasEntry st)
    {rd : ActReads σ} {fuel : Nat} {first second : Tree} {name : String}
    (h : exchangeActs rd fuel name first second = some (xs, x))
    (formed : st.actsFormed xs = true) : KeepsCounts st xs := by
  unfold exchangeActs at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨as, p⟩, left, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨bs, q⟩, right, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, read1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, read2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, write1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, write2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨front, tail⟩ := RootTypes.formed_append formed
  have walks := operand_walks rd fuel
  have ops := operand_append (walks.place _ _ _ left) (walks.place _ _ _ right)
  refine KeepsCounts.append (KeepsCounts.operands ops) ?_
  have changes : KeepsCounts (st.applyAll (as ++ bs)) [_, _, _, _] := exchange_writes laws (entry.acts laws front) read1 read2 write1 write2
    (RootTypes.formed_append (xs := [_, _, _, _]) (ys := [_]) tail).1
  exact KeepsCounts.append (xs := [_, _, _, _]) (ys := [_]) changes (KeepsCounts.operands (operand_one rfl))

theorem KeepsCounts.expr (laws : StateLaws σ) (entry : HeldReferences.HasEntry st)
    {rd : ActReads σ} {fuel : Nat} {name : String} {e : Tree} {prm : RowParams}
    {sp : SourceStateParams σ} {src : Source} {truth : σ.Ty}
    (made : exprActs prm sp src rd truth fuel name e = some (xs, x))
    (formed : st.actsFormed xs = true) : KeepsCounts st xs := by
  by_cases exchange : ∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .exchange
  · obtain ⟨ck, kids, exchanged⟩ := exchange
    simp only [exprActs, kids, exchanged] at made
    obtain ⟨⟨_, _⟩, _, found⟩ := Option.bind_eq_some_iff.1 made
    exact KeepsCounts.exchange laws entry found formed
  · exact KeepsCounts.operands (expr_operands (fun ck kids ex => exchange ⟨ck, kids, ex⟩) made)

end Kernel.DescribeProof
