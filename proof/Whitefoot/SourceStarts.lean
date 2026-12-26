import Whitefoot.SourceViews
import Whitefoot.BodyPositions
import Whitefoot.DescribeProof.Formed.Arrivals

/-!
# The starting calls of an accepted source

WAIT-3's judgment lets a marked call stand only as the right side of a binding
statement or as a whole statement, and only where its callee is a waiting
function of the source. So in an accepted source the row of a statement starts
a context that writes a binding only at a binding statement's starting call
(`let_start`), one that writes none only at a whole statement's
(`whole_start`), and a binding statement's second row, where it moves a part,
starts the call its first would (`moved_binding`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over the judgment of starting calls.
-/

namespace Kernel.SourceStarts

open DescribeProof.Formed

variable {prm : RowParams} {src : Source} {ty : SourceTyping} {scope : List (String × String)}

/-! ## What acceptance says of a marked call -/

theorem spawnCall_shape {e : Tree} {ck : List Tree} (h : spawnCall? e = some ck) :
    e.kids = [.node "call" ck] ∧ hasLeaf ck "spawn" = true := by
  unfold spawnCall? at h
  split at h
  · rename_i kids
    split at h
    · rename_i marked
      cases h
      exact ⟨kids, marked⟩
    · cases h
  · cases h

theorem spawnCall_of {e : Tree} {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (marked : hasLeaf ck "spawn" = true) : spawnCall? e = some ck := by
  simp [spawnCall?, kids, marked]

/-- A marked call is no plain call. -/
theorem callOf_none {e : Tree} {ck : List Tree} (h : spawnCall? e = some ck) : callOf prm src e = none := by
  obtain ⟨kids, marked⟩ := spawnCall_shape h
  simp [callOf, kids, marked]

theorem objectOf_none {e : Tree} {ck : List Tree} (h : spawnCall? e = some ck) : objectOf prm src e = none := by
  obtain ⟨kids, marked⟩ := spawnCall_shape h
  simp [objectOf, kids, marked]

theorem spawnOf_marked {e : Tree} {r : SourceFn × List (String × Tree)} (h : spawnOf prm src e = some r) :
    ∃ ck, spawnCall? e = some ck := by
  unfold spawnOf at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

private theorem accepted_start {c : StartingCall} (h : startingCall c = none) :
    (∀ w, c.place ≠ .other w) ∧ c.calleeWaits = true := by
  cases at_ : c.place with
  | other w => simp [startingCall, at_] at h
  | statement =>
    refine ⟨fun _ eq => (by cases eq), ?_⟩
    cases waits : c.calleeWaits with
    | true => rfl
    | false => simp [startingCall, at_, waits] at h
  | bindingRhs =>
    refine ⟨fun _ eq => (by cases eq), ?_⟩
    cases waits : c.calleeWaits with
    | true => rfl
    | false => simp [startingCall, at_, waits] at h

private theorem start_place {l : String} {p : StartPlace} {n : Tree} : (startingAt prm src ty l p n).place = p := by
  unfold startingAt
  repeat' split
  all_goals rfl

private theorem start_callee {l : String} {p : StartPlace} {n : Tree}
    (h : (startingAt prm src ty l p n).calleeWaits = true) :
    ∃ g gf, prm.callee src (callPath n) = .function g ∧ src.fn? g = some gf := by
  unfold startingAt at h
  split at h
  · split at h
    · exact ⟨_, _, by assumption, by assumption⟩
    · cases h
  · cases h

/-- In an accepted source a statement that holds a marked call is a binding
statement of that call or the call as a whole statement, and the call's callee
is a function of the source [WAIT-3]. -/
theorem placed (accepts : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos} {t : Tree}
    (at' : stmtAt f.body pos = some t) {n : Tree} (mem : n ∈ t.stmt.own) (marked : isSpawnCall n = true) :
    ((spawnBinding? t).isSome = true ∨ (spawnStatement? t).isSome = true) ∧
      ∃ g gf, prm.callee src (callPath n) = .function g ∧ src.fn? g = some gf := by
  have all : (startingCallsOf prm src ty).filterMap startingCall = [] := by
    unfold sourceRejections at accepts
    exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 accepts).1).1
  have one : startingCall (startingAt prm src ty s!"{f.name} {pos}: spawn {"::".intercalate (callPath n)}"
      (if (spawnBinding? t).isSome then .bindingRhs else if (spawnStatement? t).isSome then .statement
        else .other s!"an operand of a {t.stmt.prod}") n) = none := by
    refine List.filterMap_eq_nil_iff.1 all _ ?_
    unfold startingCallsOf
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨pos, mem_bodyPositions at', ?_⟩⟩)
    rw [at']
    exact List.mem_map.2 ⟨n, List.mem_filter.2 ⟨mem, marked⟩, rfl⟩
  obtain ⟨stands, waits⟩ := accepted_start one
  refine ⟨?_, start_callee waits⟩
  rw [start_place] at stands
  by_cases a : (spawnBinding? t).isSome = true
  · exact .inl a
  · by_cases b : (spawnStatement? t).isSome = true
    · exact .inr b
    · exact absurd (by rw [if_neg a, if_neg b]) (stands s!"an operand of a {t.stmt.prod}")

/-! ## The nodes a statement holds of its own -/

theorem own_self {n : Nat} (t : Tree) : t ∈ ownNodes false (n + 1) t := by
  cases t <;> simp [ownNodes]

theorem own_kid {n : Nat} {t k c : Tree} (mem : k ∈ t.kids) (plain : k.prod ≠ "stmt")
    (apart : (t.prod ≠ "if_stmt" ∧ t.prod ≠ "value_if") ∨ (k.prod ≠ "if_stmt" ∧ k.prod ≠ "value_if"))
    (h : c ∈ ownNodes false n k) : c ∈ ownNodes false (n + 1) t := by
  cases t with
  | leaf _ => cases mem
  | node p kids =>
    have mem : k ∈ kids := mem
    simp only [ownNodes, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_flatMap]
    refine .inr ⟨k, mem, ?_⟩
    rw [if_neg]
    · exact h
    · rcases apart with ⟨a, b⟩ | ⟨a, b⟩
      · have a : p ≠ "if_stmt" := a
        have b : p ≠ "value_if" := b
        simp [plain, a, b]
      · simp [plain, a, b]

theorem own_succ : ∀ (n : Nat) (t c : Tree), c ∈ ownNodes false n t → c ∈ ownNodes false (n + 1) t
  | 0, _, _, h => by simp [ownNodes] at h
  | n + 1, .leaf _, _, h => by simpa [ownNodes] using h
  | n + 1, .node p kids, c, h => by
    simp only [ownNodes, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_flatMap] at h ⊢
    refine h.imp id fun ⟨k, mem, h⟩ => ⟨k, mem, ?_⟩
    split at h
    · cases h
    · rw [if_neg (by assumption)]
      exact own_succ n k c h

theorem own_le {n m : Nat} {t c : Tree} (le : n ≤ m) (h : c ∈ ownNodes false n t) : c ∈ ownNodes false m t := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact h
  | succ m ih =>
    by_cases eq : n = m + 1
    · rw [← eq]
      exact h
    · exact own_succ m t c (ih (by omega))

/-- Node `n` stands in a statement of its own, `d` levels below it. -/
def Below (d : Nat) (s n : Tree) : Prop := ∀ m c, c ∈ ownNodes false m n → c ∈ ownNodes false (m + d) s

theorem Below.kid {d : Nat} {s n k : Tree} (h : Below d s n) (mem : k ∈ n.kids) (plain : k.prod ≠ "stmt")
    (apart : (n.prod ≠ "if_stmt" ∧ n.prod ≠ "value_if") ∨ (k.prod ≠ "if_stmt" ∧ k.prod ≠ "value_if")) :
    Below (d + 1) s k := by
  intro m c mine
  have := h (m + 1) c (own_kid mem plain apart mine)
  rwa [show m + (d + 1) = m + 1 + d by omega]

theorem Below.own {d : Nat} {s n : Tree} (h : Below d s n) (small : d < 128) : n ∈ s.own := by
  unfold Tree.own
  refine own_le ?_ (h 1 n (own_self n))
  omega

theorem Below.refl (s : Tree) : Below 0 s s := fun _ _ h => h

theorem Below.le {d d' : Nat} {s n : Tree} (h : Below d s n) (le : d ≤ d') : Below d' s n :=
  fun m c mine => own_le (by omega) (h m c mine)

/-! ## A part move's statement -/

/-- Two calls with the same callee, marked alike. -/
def SameCall (a b : List Tree) : Prop :=
  hasLeaf a "spawn" = hasLeaf b "spawn" ∧ a.find? (·.prod == "callee") = b.find? (·.prod == "callee")

private theorem any_map {p : Tree → Bool} {g : Tree → Tree} (same : ∀ k, p (g k) = p k) :
    ∀ l : List Tree, (l.map g).any p = l.any p
  | [] => rfl
  | k :: l => by simp only [List.map_cons, List.any_cons, same, any_map same l]

private theorem find_map {p : Tree → Bool} {g : Tree → Tree} (same : ∀ k, p (g k) = p k)
    (fixed : ∀ k, p k = true → g k = k) : ∀ l : List Tree, (l.map g).find? p = l.find? p
  | [] => rfl
  | k :: l => by
    simp only [List.map_cons, List.find?_cons, same, find_map same fixed l]
    split
    · rw [fixed k (by assumption)]
    · rfl

private theorem operands_call {e : Tree} {ck' : List Tree} {ops : List Tree}
    (from' : ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e) (h : (withOperands e ops).kids = [.node "call" ck']) :
    ∃ ck, e.kids = [.node "call" ck] ∧ SameCall ck' ck := by
  unfold withOperands at h
  simp only [Tree.kids] at h
  split at h
  · cases h
  · rename_i kids
    have kids : e.kids = _ := kids
    have here := from' _ List.mem_cons_self
    simp only [operandsOf, kids, List.mem_singleton] at here
    cases h
    rcases here with bad | bad
    · simp [Tree.prod] at bad
    · cases bad
  · cases h
  · rename_i ck _ kids
    cases h
    refine ⟨ck, kids, ?_, ?_⟩
    · refine any_map (fun k => ?_) ck
      cases k with
      | leaf t => simp [Tree.prod]
      | node p ks =>
        dsimp only [Tree.prod]
        repeat' split
        all_goals rfl
    · refine find_map (fun k => ?_) (fun k is => ?_) ck
      · cases k with
        | leaf t => simp [Tree.prod]
        | node p ks =>
          dsimp only [Tree.prod]
          repeat' split
          all_goals rfl
      · have is : k.prod = "callee" := by simpa using is
        simp [is]
  · exact ⟨ck', h, rfl, rfl⟩

private theorem operands_single {e c : Tree} {ops : List Tree} (kids : e.kids = [c]) :
    ∃ n, (withOperands e ops).kids = [n] := by
  unfold withOperands
  simp only [Tree.kids]
  split
  · rename_i two
    rw [kids] at two
    cases two
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨c, kids⟩

private theorem hold_from (ended : List String) (held : List (String × Tree)) (a : Tree) :
    (holdOperand scope ended held a).1.prod = "atom" ∨ (holdOperand scope ended held a).1 = a := by
  have atom : ∀ a, (holdAtom scope ended held a).1.prod = "atom" ∨ (holdAtom scope ended held a).1 = a := by
    intro a
    unfold holdAtom
    split
    · exact .inr rfl
    · exact .inl rfl
  unfold holdOperand
  split
  · exact .inl rfl
  · exact atom a

private theorem fold_from {H : Type} {L : List Tree} (F : List Tree × H → Tree → List Tree × H)
    (step : ∀ st a, ∃ x, (F st a).1 = st.1 ++ [x] ∧ (x.prod = "atom" ∨ x = a)) :
    ∀ (l : List Tree) (st : List Tree × H), (∀ x ∈ st.1, x.prod = "atom" ∨ x ∈ L) → (∀ x ∈ l, x ∈ L) →
      ∀ x ∈ (l.foldl F st).1, x.prod = "atom" ∨ x ∈ L
  | [], _, h, _ => h
  | a :: l, st, h, mem => by
    refine fold_from F step l (F st a) ?_ (fun x hx => mem x (List.mem_cons_of_mem _ hx))
    obtain ⟨y, eq, from'⟩ := step st a
    intro x hx
    rw [eq] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · obtain rfl := List.mem_singleton.1 hx
      refine from'.imp id fun e => ?_
      rw [e]
      exact mem a List.mem_cons_self

private theorem fold_one {H : Type} {W : Tree → List Tree → Tree} {Q : List Tree → Prop}
    (F : List Tree × H → Tree → List Tree × H) (a : H) (e : Tree)
    (step : ∀ st, ∃ ops, (F st e).1 = st.1 ++ [W e ops] ∧ Q ops) :
    ∃ ops, (List.foldl F ([], a) [e]).1 = [W e ops] ∧ Q ops := by
  obtain ⟨ops, eq, h⟩ := step ([], a)
  exact ⟨ops, by simpa using eq, h⟩

/-- The statement a part move's second row carries out, of a statement whose
rows evaluate one expression. -/
theorem moved_shape {s e : Tree} {m : PartMove} (h : partMove? scope s = some m) (rows : rowExprs s = [e]) :
    ∃ ops, m.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
      ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e := by
  unfold partMove? at h
  split at h
  · cases h
  · rename_i ended _ _
    dsimp only at h
    cases h
    have main : ∀ l, (∃ ops, l = [withOperands e ops] ∧ ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e) →
        ∃ ops, Tree.node s.prod (withRowExprs s l).kids = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
          ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e := by
      rintro _ ⟨ops, rfl, from'⟩
      exact ⟨ops, rfl, from'⟩
    refine main _ ?_
    rw [rows]
    refine fold_one (W := withOperands) _ _ _ ?_
    rintro ⟨done, held⟩
    dsimp only
    split
    rename_i ops' held' eq
    refine ⟨ops', rfl, fun x hx => ?_⟩
    have hx : x ∈ (ops', held').1 := hx
    rw [← eq] at hx
    refine fold_from _ ?_ _ _ ?_ ?_ x hx
    · rintro ⟨d, hd⟩ a
      have from' := hold_from (scope := scope) ended hd a
      dsimp only
      split
      rename_i a' h' eq'
      first
        | (rw [eq'] at from'
           exact ⟨a', rfl, from'⟩)
        | exact ⟨_, rfl, from'⟩
    · exact fun x hx => .inr (List.mem_of_mem_take hx)
    · exact fun x hx => List.mem_of_mem_drop hx

theorem moved_rows {s : Tree} {m : PartMove} (h : partMove? scope s = some m) : rowExprs s ≠ [] := by
  intro none
  have : endedOwners scope s = [] := by simp [endedOwners, none]
  simp [partMove?, this] at h

/-! ## A binding statement -/

/-- The one shape of a binding statement of a call [GRAM-4]. -/
def letCall (a x b : Tok) (ck : List Tree) (c : Tok) : Tree :=
  .node "let_stmt" [.leaf a, .leaf x, .leaf b, .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]]

theorem binding_shape {t : Tree} {x : String} {ck : List Tree} (h : spawnBinding? t = some (x, ck)) :
    ∃ a y b c, t.stmt = letCall a y b ck c ∧ y.text = x ∧ formOf t.stmt = none ∧ hasLeaf ck "spawn" = true := by
  have prod := spawnBinding_prod h
  unfold spawnBinding? at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i kids
    split at h
    · rename_i cond
      obtain ⟨kind, form⟩ := Bool.and_eq_true_iff.1 cond
      obtain ⟨ck', call, same⟩ := Option.map_eq_some_iff.1 h
      cases same
      obtain ⟨inner, marked⟩ := spawnCall_shape call
      have whole : ∀ {n : Tree} {p : String} {ks : List Tree}, n.prod = p → n.kids = ks → ks ≠ [] → n = .node p ks := by
        intro n p ks hp hk ne
        cases n with
        | leaf _ => exact absurd hk.symm ne
        | node q qs =>
          cases hp
          cases hk
          rfl
      have node := whole prod kids (by simp)
      rw [whole (p := "expr") (by simpa using kind) inner (by simp)] at node
      exact ⟨_, _, _, _, node, rfl, Option.isNone_iff_eq_none.1 form, marked⟩
    · cases h
  · cases h

theorem letCall_binding {a x b c : Tok} {ck : List Tree} (form : formOf (letCall a x b ck c) = none)
    (marked : hasLeaf ck "spawn" = true) : spawnBinding? (letCall a x b ck c) = some (x.text, ck) := by
  have form : formOf (.node "let_stmt" [.leaf a, .leaf x, .leaf b,
      .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]]) = none := form
  simp [spawnBinding?, letCall, Tree.stmt, Tree.prod, Tree.kids, form, spawnCall?, marked]

/-- The second row of a binding statement that moves a part starts the same
call. -/
theorem moved_binding {t : Tree} {x : String} {ck : List Tree} {m : PartMove} (h : spawnBinding? t = some (x, ck))
    (moved : partMove? scope t.stmt = some m) :
    ∃ a y b c ck', m.stmt = letCall a y b ck' c ∧ y.text = x ∧ formOf m.stmt = none ∧ SameCall ck' ck ∧
      hasLeaf ck' "spawn" = true := by
  obtain ⟨a, y, b, c, shape, name, form, marked⟩ := binding_shape h
  rw [shape] at moved form
  have rows : rowExprs (letCall a y b ck c) = [.node "expr" [.node "call" ck]] := by
    simp [rowExprs, letCall, letRights, Tree.prod, Tree.kids, List.findSome?_cons]
  obtain ⟨ops, stmt, from'⟩ := moved_shape moved rows
  obtain ⟨n, one⟩ := operands_single (e := .node "expr" [.node "call" ck]) (ops := ops) rfl
  have inner : ∃ ck', (withOperands (.node "expr" [.node "call" ck]) ops).kids = [.node "call" ck'] := by
    unfold withOperands
    simp only [Tree.kids]
    split
    · rename_i two
      cases two
    · rename_i two
      cases two
    · rename_i two
      cases two
    · exact ⟨_, rfl⟩
    · rename_i other
      exact absurd rfl (other ck)
  obtain ⟨ck', inner⟩ := inner
  obtain ⟨ck0, same0, same⟩ := operands_call from' inner
  cases same0
  have whole : withOperands (.node "expr" [.node "call" ck]) ops = .node "expr" [.node "call" ck'] := by
    have node : withOperands (.node "expr" [.node "call" ck]) ops =
        .node "expr" (withOperands (.node "expr" [.node "call" ck]) ops).kids := rfl
    rw [node, inner]
  have eq : m.stmt = letCall a y b ck' c := by
    rw [stmt, whole]
    simp [withRowExprs, letCall, letRights, Tree.prod, Tree.kids, refill]
  refine ⟨a, y, b, c, ck', eq, name, ?_, same, same.1.trans marked⟩
  rw [eq]
  exact form

/-! ## A start at a statement of another shape -/

private theorem mem_refill {is : Tree → Bool} {x : Tree} : ∀ (ks ns : List Tree), x ∈ refill is ks ns → x ∈ ks ∨ x ∈ ns
  | [], ns, h => by cases ns <;> simp [refill] at h
  | k :: ks, [], h => .inl (by simpa [refill] using h)
  | k :: ks, n :: ns, h => by
    simp only [refill] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr List.mem_cons_self
      · exact (mem_refill ks ns h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl List.mem_cons_self
      · exact (mem_refill ks (n :: ns) h).imp (List.mem_cons_of_mem _) id

/-- Each child of the second row's binding statement has the production of a
child of the statement, and a right side holds an expression of that child or
the one the first row evaluates. -/
private theorem moved_kids {s k : Tree} {es : List Tree} (prod : s.prod = "let_stmt")
    (mem : k ∈ (withRowExprs s es).kids) : ∃ k0 ∈ s.kids, k0.prod = k.prod ∧
      ∀ e ∈ k.kids, k.prod = "ordinary_let_rhs" → e ∈ k0.kids ∨ e ∈ es := by
  simp only [withRowExprs, prod, Tree.kids, List.mem_map] at mem
  obtain ⟨k0, mem, eq⟩ := mem
  refine ⟨k0, mem, ?_⟩
  split at eq
  · rename_i call
    have call : k0.prod = "call" := by simpa using call
    have same : k.prod = "call" := by
      rw [← eq]
      cases found : (es.flatMap Tree.kids).find? (·.prod == "call") with
      | none => simpa using call
      | some n => simpa using List.find?_some found
    exact ⟨call.trans same.symm, fun _ _ other => by rw [same] at other; simp at other⟩
  · split at eq
    · rw [← eq]
      exact ⟨rfl, fun e he _ => mem_refill _ _ he⟩
    · split at eq
      · rename_i place
        have place : k0.prod = "place" := by simpa using place
        have same : k.prod = "place" := by
          rw [← eq]
          cases found : (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")) with
          | none => simpa using place
          | some n => simpa using List.find?_some found
        exact ⟨place.trans same.symm, fun _ _ other => by rw [same] at other; simp at other⟩
      · rw [eq]
        exact ⟨rfl, fun e he _ => .inl he⟩

/-- The children of the expression a binding statement's row evaluates, but
for a move it writes itself, are nodes of the statement. -/
private theorem row_kids {s e n : Tree} (prod : s.prod = "let_stmt") (rows : rowExprs s = [e]) (mem : n ∈ e.kids)
    (plain : n.prod ≠ "stmt") (other : n.prod ≠ "atom") : Below 3 s n := by
  simp only [rowExprs, prod] at rows
  have rows := Option.mem_toList.1 (show e ∈ Option.toList _ by rw [rows]; exact List.mem_singleton_self _)
  obtain ⟨k, inside, eq⟩ := List.exists_of_findSome?_eq_some rows
  have top : ∀ {k : Tree}, k ∈ s.kids → k.prod ≠ "stmt" → Below 1 s k := fun inside plain =>
    (Below.refl s).kid inside plain (.inl (by simp [prod]))
  split at eq
  · cases eq
    obtain rfl := List.mem_singleton.1 mem
    exact (top inside plain).le (by omega)
  · split at eq
    · rename_i right
      have right : k.prod ∈ letRights := by simpa using right
      have kind : e.prod = "expr" := by simpa using List.find?_some eq
      have notStmt : k.prod ≠ "stmt" := fun h => by rw [h] at right; simp [letRights] at right
      exact ((top inside notStmt).kid (List.mem_of_find?_eq_some eq) (by simp [kind]) (.inr (by simp [kind]))).kid mem
        plain (.inl (by simp [kind]))
    · split at eq
      · cases eq
        obtain rfl := List.mem_singleton.1 mem
        exact absurd rfl other
      · cases eq

/-- The rows of statement `s`: its own, or the second one of a part move. -/
def Carries (scope : List (String × String)) (s s' : Tree) : Prop :=
  s' = s ∨ ∃ m, partMove? scope s = some m ∧ s' = m.stmt

theorem Carries.prod {s s' : Tree} (h : Carries scope s s') : s'.prod = s.prod := by
  rcases h with rfl | ⟨m, moved, rfl⟩
  · rfl
  · unfold partMove? at moved
    split at moved
    · cases moved
    · dsimp only at moved
      cases moved
      rfl

private theorem Carries.single {s s' : Tree} (prod : s.prod = "let_stmt") (h : Carries scope s s') :
    s' = s ∨ ∃ e ops, rowExprs s = [e] ∧ s' = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
      ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e := by
  rcases h with rfl | ⟨m, moved, rfl⟩
  · exact .inl rfl
  · have some_ := moved_rows moved
    have shape : ∃ o : Option Tree, rowExprs s = o.toList := by
      simp only [rowExprs, prod]
      exact ⟨_, rfl⟩
    obtain ⟨o, shape⟩ := shape
    cases o with
    | none => exact absurd shape some_
    | some e =>
      obtain ⟨ops, eq, from'⟩ := moved_shape moved shape
      exact .inr ⟨e, ops, shape, eq, from'⟩

/-- A right side of the row's statement is one of the statement's own. -/
theorem Carries.right {s s' k : Tree} (prod : s.prod = "let_stmt") (h : Carries scope s s') (mem : k ∈ s'.kids) :
    hasNode s.kids k.prod = true := by
  rcases h.single prod with rfl | ⟨e, ops, _, rfl, _⟩
  · exact List.any_eq_true.2 ⟨k, mem, by simp⟩
  · obtain ⟨k0, inside, same, _⟩ := moved_kids prod mem
    exact List.any_eq_true.2 ⟨k0, inside, by simp [same]⟩

private theorem let_marked {s s' rhs e : Tree} {ck : List Tree} (prod : s.prod = "let_stmt") (h : Carries scope s s')
    (right : rhs ∈ s'.kids) (side : rhs.prod = "ordinary_let_rhs") (mem : e ∈ rhs.kids) (kind : e.prod = "expr")
    (call : spawnCall? e = some ck) : ∃ n ∈ s.own, isSpawnCall n = true := by
  obtain ⟨inner, marked⟩ := spawnCall_shape call
  have direct : ∀ {k : Tree}, k ∈ s.kids → k.prod = "ordinary_let_rhs" → e ∈ k.kids →
      ∃ n ∈ s.own, isSpawnCall n = true := by
    intro k inside side mem
    refine ⟨.node "call" ck, ((((Below.refl s).kid inside (by simp [side]) (.inl (by simp [prod]))).kid mem
      (by simp [kind]) (.inl (by simp [side]))).kid (by rw [inner]; exact List.mem_singleton_self _)
      (by simp [Tree.prod]) (.inl (by simp [kind]))).own (by omega), ?_⟩
    simp [isSpawnCall, Tree.prod, Tree.kids, marked]
  rcases h.single prod with rfl | ⟨e0, ops, rows, rfl, from'⟩
  · exact direct right side mem
  · obtain ⟨k0, inside, same, holds⟩ := moved_kids prod right
    rcases holds e mem side with here | made
    · exact direct inside (same.trans side) here
    · obtain rfl := List.mem_singleton.1 made
      obtain ⟨ck0, kids, alike⟩ := operands_call from' inner
      refine ⟨.node "call" ck0, (row_kids prod rows (by rw [kids]; exact List.mem_singleton_self _)
        (by simp [Tree.prod]) (by simp [Tree.prod])).own (by omega), ?_⟩
      simp [isSpawnCall, Tree.prod, Tree.kids, ← alike.1, marked]

/-- In an accepted source a `let` row starts a call only at a binding
statement of a starting call. -/
theorem let_start (accepts : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos}
    {t s' rhs e : Tree} {r : SourceFn × List (String × Tree)} (at' : stmtAt f.body pos = some t)
    (h : Carries scope t.stmt s') (prod : s'.prod = "let_stmt")
    (right : s'.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (start : spawnOf prm src e = some r) :
    (spawnBinding? t).isSome = true := by
  have prod : t.stmt.prod = "let_stmt" := h.prod.symm.trans prod
  obtain ⟨ck, call⟩ := spawnOf_marked start
  obtain ⟨n, own, marked⟩ := let_marked prod h (List.mem_of_find?_eq_some right) (by simpa using List.find?_some right)
    (List.mem_of_find?_eq_some expr) (by simpa using List.find?_some expr) call
  rcases (placed accepts hf at' own marked).1 with bound | whole
  · exact bound
  · simp [spawnStatement?, prod] at whole

/-- An expression statement's row starts a call only where the statement is a
starting call, so its function starts one as a whole statement. -/
theorem whole_start {f : SourceFn} {pos : SPos} {t s' c : Tree} {rest : List Tree}
    {r : SourceFn × List (String × Tree)} (at' : stmtAt f.body pos = some t) (h : Carries scope t.stmt s')
    (prod : s'.prod = "expr_stmt") (kids : s'.kids = c :: rest) (start : spawnOf prm src (.node "expr" [c]) = some r) :
    startsWhole f.body = true := by
  have prod : t.stmt.prod = "expr_stmt" := h.prod.symm.trans prod
  obtain ⟨ck, call⟩ := spawnOf_marked start
  obtain ⟨inner, marked⟩ := spawnCall_shape call
  obtain rfl : c = .node "call" ck := List.singleton_inj.1 inner
  refine List.any_eq_true.2 ⟨pos, mem_bodyPositions at', ?_⟩
  rw [at']
  have of_kids : ∀ {ck : List Tree} {rest : List Tree}, t.stmt.kids = .node "call" ck :: rest →
      hasLeaf ck "spawn" = true → (spawnStatement? t).isSome = true := by
    intro ck rest kids marked
    simp [spawnStatement?, prod, kids, marked]
  rcases h with rfl | ⟨m, moved, rfl⟩
  · exact of_kids kids marked
  · cases own : t.stmt.kids with
    | nil =>
      refine absurd ?_ (moved_rows moved)
      simp [rowExprs, prod, own]
    | cons c0 rest0 =>
      have rows : rowExprs t.stmt = [.node "expr" [c0]] := by simp [rowExprs, prod, own]
      obtain ⟨ops, stmt, from'⟩ := moved_shape moved rows
      obtain ⟨n, one⟩ := operands_single (e := .node "expr" [c0]) (ops := ops) rfl
      rw [stmt] at kids
      simp only [withRowExprs, prod, own, Tree.kids, List.flatMap_cons, List.flatMap_nil, List.append_nil] at kids
      have one' : (withOperands (.node "expr" [c0]) ops).kids = [n] := one
      simp only [Tree.kids] at one'
      rw [one'] at kids
      simp only [refill, ↓reduceIte] at kids
      obtain rfl : n = .node "call" ck := (List.cons.inj kids).1
      obtain ⟨ck0, same0, alike⟩ := operands_call from' one
      obtain rfl : c0 = .node "call" ck0 := List.singleton_inj.1 same0
      exact of_kids own (alike.1.symm.trans marked)

/-! ## The callee of a start -/

/-- The start of an accepted binding statement has a callee, but where the
call names none. -/
theorem spawnOf_some {e : Tree} {ck : List Tree} (call : spawnCall? e = some ck)
    (callee : ∃ g gf, prm.callee src (callPath (.node "call" ck)) = .function g ∧ src.fn? g = some gf) :
    (∃ r, spawnOf prm src e = some r) ∨ ck.find? (·.prod == "callee") = none := by
  obtain ⟨g, gf, names, found⟩ := callee
  cases path : ck.find? (·.prod == "callee") with
  | none => exact .inr rfl
  | some c =>
    left
    simp only [callPath, Tree.kids, path] at names
    simp [spawnOf, call, resolveCall, Tree.kids, path, names, found]

end Kernel.SourceStarts
