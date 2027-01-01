module

public import Whitefoot.DescribeProof.Expressions.ProjectedPrefix
public import Whitefoot.DescribeProof.Forms.Holding

/-! # Which installations precede a slice (#2272)

For an exchange, check each write at its own cut. Retain the source
of each block of atomic bindings for the placement proof.
-/

@[expose] public section

namespace Kernel.DescribeProof.ProjectionStages

open FormsProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {xs ys : List (Act σ)} {rd : ActReads σ}
  {fuel : Nat} {name x : String}

def isSlice : Act σ → Bool
  | .slice .. => true
  | _ => false

inductive Blocks : List (Act σ) → Prop
  | ordinary {as : List (Act σ)} (steps : ∀ a ∈ as, LocalInstallation a) : Blocks as
  | openings {as : List (Act σ)} {sp rd tag items}
      (made : stateBinds sp rd tag items = some as)
      (own : ∀ item ∈ items, referentBinding item.1.2.2 = none) : Blocks as
  | append {as bs} (front : Blocks as) (back : Blocks bs) : Blocks (as ++ bs)

def Before (as : List (Act σ)) : Prop :=
  ∀ first act rest, isSlice act = true → as = first ++ act :: rest → Blocks first

theorem Before.local_steps (steps : ∀ a ∈ xs, LocalInstallation a) : Before xs := by
  rintro first act rest _ rfl
  exact .ordinary fun a mem => steps a (List.mem_append_left _ mem)

theorem Before.operands (ops : OperandActs xs) : Before xs :=
  Before.local_steps fun a mem => .operand (ops a mem)

theorem Before.free (no : ∀ a ∈ xs, isSlice a = false) : Before xs := by
  rintro first act rest hit rfl
  rw [no act (List.mem_append_right _ List.mem_cons_self)] at hit
  cases hit

private theorem split_at {first rest : List (Act σ)} {act : Act σ}
    (eq : xs ++ ys = first ++ act :: rest) :
    (∃ tail, xs = first ++ act :: tail) ∨
      ∃ before, first = xs ++ before ∧ ys = before ++ act :: rest := by
  rcases List.append_eq_append_iff.1 eq with ⟨more, left, right⟩ | ⟨more, left, right⟩
  · exact .inr ⟨more, left, right⟩
  · cases more with
    | nil => exact .inr ⟨[], by rw [left, List.append_nil, List.append_nil], right.symm⟩
    | cons a more =>
      rw [List.cons_append] at right
      obtain ⟨same, _⟩ := List.cons.inj right
      subst same
      exact .inl ⟨more, left⟩

theorem Before.append (front : Before xs) (all : Blocks xs) (back : Before ys) : Before (xs ++ ys) := by
  intro first act rest hit eq
  rcases split_at eq with ⟨tail, left⟩ | ⟨pre, rfl, right⟩
  · exact front first act tail hit left
  · exact .append all (back pre act rest hit right)

theorem Before.ending (front : Before xs) (no : ∀ a ∈ ys, isSlice a = false) : Before (xs ++ ys) := by
  intro first act rest hit eq
  rcases split_at eq with ⟨tail, left⟩ | ⟨pre, _, rfl⟩
  · exact front first act tail hit left
  · rw [no act (List.mem_append_right _ List.mem_cons_self)] at hit
    cases hit

theorem Before.take (front : Before xs) (n : Nat) : Before (xs.take n) := by
  intro first act rest hit eq
  apply front first act (rest ++ xs.drop n) hit
  calc
    xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
    _ = _ := by rw [eq, List.append_assoc, List.cons_append]

theorem reading (q : PlaceAt) (n : String) :
    Gives (q.reading (σ := σ) n) fun a => isSlice a = false := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem writing (q : PlaceAt) (v ver : String) :
    Gives (q.writing (σ := σ) v ver) fun a => isSlice a = false := by
  unfold PlaceAt.writing
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem target {p : Tree} (made : targetActs rd fuel name x p = some xs) : Before xs := by
  unfold targetActs at made
  obtain ⟨⟨acts, q⟩, place, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨put, written, made⟩ := Option.bind_eq_some_iff.1 made
  cases made
  apply (Before.operands ((operand_walks rd fuel).place _ _ _ place)).ending
  intro a mem
  rw [List.mem_singleton.1 mem]
  exact writing q x name put written

private theorem exchange_local {rd : ActReads σ} {fuel name left right x}
    (made : exchangeActs rd fuel name left right = some (xs, x)) :
    ∀ a ∈ xs, LocalInstallation a := by
  unfold exchangeActs at made
  obtain ⟨⟨as, p⟩, first, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨⟨bs, q⟩, second, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, read1, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, read2, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, write1, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, write2, made⟩ := Option.bind_eq_some_iff.1 made
  cases made
  have write {z : PlaceAt} {v ver : String} {a : Act σ} (eq : z.writing v ver = some a) :
      a.writes = true := by
    unfold PlaceAt.writing at eq
    split at eq
    · cases eq; rfl
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
      rfl
  intro a mem
  rcases List.mem_append.mp mem with front | tail
  · have ops := operand_walks rd fuel
    exact .operand (operand_append (ops.place _ _ _ first) (ops.place _ _ _ second) a front)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
  rcases tail with rfl | rfl | rfl | rfl | rfl
  · exact .operand (reading_operand p _ _ read1)
  · exact .operand (reading_operand q _ _ read2)
  · exact .write (write write1)
  · exact .write (write write2)
  · exact .operand rfl

theorem exchange {left right : Tree}
    (made : exchangeActs rd fuel name left right = some (xs, x)) : Before xs := by
  exact Before.local_steps (exchange_local made)

theorem expr {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {truth : σ.Ty} {e : Tree}
    (made : exprActs prm sp src rd truth fuel name e = some (xs, x)) : Before xs ∧ Blocks xs := by
  by_cases ex : ∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .exchange
  · obtain ⟨ck, kids, exchanged⟩ := ex
    simp only [exprActs, kids, exchanged] at made
    obtain ⟨⟨_, _⟩, _, found⟩ := Option.bind_eq_some_iff.1 made
    exact ⟨exchange found, .ordinary (exchange_local found)⟩
  · have ops := expr_operands (fun ck kids h => ex ⟨ck, kids, h⟩) made
    exact ⟨Before.operands ops, .ordinary fun a mem => .operand (ops a mem)⟩

theorem moved {pos : SPos} {nm : String → String} {m : PartMove}
    (made : partMoveActs rd fuel pos m nm = some xs) : ∀ a ∈ xs, LocalInstallation a := by
  obtain ⟨holds, held, rfl⟩ := partMoveActs_some made
  have each : ∀ as ∈ holds, ∀ a ∈ as, LocalInstallation a := by
    refine gives_mapM (P := fun as => ∀ a ∈ as, LocalInstallation a) m.held ?_ holds held
    rintro ⟨x, t⟩ _ as produced
    obtain ⟨front, _, atom, rfl, _⟩ := heldActs_some produced
    intro a mem
    rcases List.mem_append.mp mem with op | last
    · exact .operand (atom_operands atom a op)
    · rw [List.mem_singleton.mp last]
      exact .bind (binder_own x pos)
  intro a mem
  rcases List.mem_append.mp mem with front | ends
  · obtain ⟨as, at_, hit⟩ := List.mem_flatten.mp front
    exact each as at_ a hit
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ends
    exact .operand rfl

end Kernel.DescribeProof.ProjectionStages

namespace Kernel.DescribeProof

/-- The held operands of a part move may already have installed several
bindings. The exact prefix before the projection is enough, including
on an edge that drops leaves or adds other steps after the move. -/
theorem OperandPremises.projected_in_move {R : Reader} {src : SourceProgram}
    {m : Machine SourcePt} {past : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {env : Env} {start : EntryStart} {received : start.Formed} {Q : Type} {E : Prop}
    {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)}
    {q : SPos} {written : Tree → Tree}
    (given : OperandPremises env start received m past s f K fn rd q written) (name : String)
    {initial : State (R.setting src)} {entry cut : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop} {before after generated : List (Act (R.setting src))}
    {fuel : Nat} {pos : SPos} {nm : String → String} {move : PartMove}
    (made : partMoveActs rd fuel pos move nm = some generated)
    (within : before.Sublist generated)
    (listed : (SPt.of f.point, some initial, before ++ after) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : EdgeFrom R src m past s f initial entry inputs)
    (taken : ActsTaken (R.setting src) initial before entry cut inputs out)
    (admitted : ∃ v, out v ∧ CoversUnder (R.setting src) (initial.applyAll before) cut v) :
    cut.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none :=
  (given.projected_after_local name listed origin taken
    (fun a mem => ProjectionStages.moved made a (within.subset mem)) admitted).2

end Kernel.DescribeProof
