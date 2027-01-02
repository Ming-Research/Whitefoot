module

public import Whitefoot.SourceViews
public import Whitefoot.ReaderTexts
public import Whitefoot.BodyPositions
public import Whitefoot.DescribeProof.Formed.Arrivals

/-!
# The starting calls of an accepted source

WAIT-3's judgment lets a marked call stand only as the right side of a binding
statement or as a whole statement, and only where its callee is a waiting
function, of the source or an instance of one with no source body that takes
only values (`Startable`). So in an accepted source the row of a statement starts
a context that writes a binding only at a binding statement's starting call
(`let_start`), one that writes none only at a whole statement's
(`whole_start`), and a binding statement's second row, where it moves a part,
starts the call its first would (`moved_binding`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over the judgment of starting calls.
-/

@[expose] public section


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

/-- What a call's callee resolves to is what its written path names. -/
theorem resolved {call : Tree} {r : Callee} (h : resolveCall prm src call = r) (known : ∀ w, r ≠ .unresolved w) :
    prm.callee src (callPath call) = r := by
  unfold resolveCall at h
  split at h
  · rename_i c found
    simp only [callPath, found]
    exact h
  · exact absurd h.symm (known _)

theorem spawnOf_marked {e : Tree} {r : SourceFn × List (String × Tree)} (h : spawnOf prm src e = some r) :
    ∃ ck, spawnCall? e = some ck := by
  unfold spawnOf at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-- A call an instance is read of with the marker `spawn` is a marked call of a
function with no source body. -/
theorem instanceOf_marked {caller : String} {e : Tree} {t : CallTarget} {as : List Tree}
    (h : instanceOf? prm src caller (some "spawn") e = some (t, as)) :
    ∃ ck g, spawnCall? e = some ck ∧ prm.callee src (callPath (.node "call" ck)) = .external g ∧
      instanceAt prm caller (.node "call" ck) = some t := by
  unfold instanceOf? at h
  split at h
  · rename_i ck kids
    split at h
    · cases h
    · rename_i marks
      split at h
      · rename_i g callee
        obtain ⟨t', at_, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        refine ⟨ck, g, spawnCall_of kids ?_, resolved callee (by simp), at_⟩
        cases m : hasLeaf ck "spawn" with
        | true => rfl
        | false => exact absurd (by simp [m]) marks
      · cases h
  · cases h

theorem instance_call {caller : String} {e : Tree} {t : CallTarget} {as : List Tree}
    (h : instanceOf? prm src caller (some "spawn") e = some (t, as)) : ∃ ck, spawnCall? e = some ck := by
  obtain ⟨ck, _, call, _⟩ := instanceOf_marked h
  exact ⟨ck, call⟩

/-- A marked call is no plain call of a function with no source body. -/
theorem instanceOf_unmarked {caller : String} {e : Tree} {ck : List Tree} (h : spawnCall? e = some ck) :
    instanceOf? prm src caller none e = none := by
  obtain ⟨kids, marked⟩ := spawnCall_shape h
  simp [instanceOf?, kids, marked]

/-- The callee of an accepted starting call in the function `caller`: a
function of the source, or an instance of one with no source body, where the
declaration that judges the call waits and takes no reference [WAIT-3, FN-5]. -/
def Startable (prm : RowParams) (src : Source) (caller : String) (n : Tree) : Prop :=
  (∃ g gf, prm.callee src (callPath n) = .function g ∧ src.fn? g = some gf) ∨
    ∃ g t, prm.callee src (callPath n) = .external g ∧ instanceAt prm caller n = some t ∧
      judgedWaits prm caller n t.waits = true ∧ judgedReferences prm caller n t.referenceParams = [] ∧
      StartWritten src caller n

private theorem accepted_start {c : StartingCall} (h : startingCall c = none) :
    (∀ w, c.place ≠ .other w) ∧ c.calleeWaits = true ∧ c.referenceParams = [] := by
  cases at_ : c.place with
  | other w => simp [startingCall, at_] at h
  | statement =>
    refine ⟨fun _ eq => (by cases eq), ?_⟩
    cases waits : c.calleeWaits with
    | false => simp [startingCall, at_, waits] at h
    | true =>
      cases refs : c.referenceParams with
      | nil => exact ⟨rfl, rfl⟩
      | cons p ps => simp [startingCall, at_, waits, refs] at h
  | bindingRhs =>
    refine ⟨fun _ eq => (by cases eq), ?_⟩
    cases waits : c.calleeWaits with
    | false => simp [startingCall, at_, waits] at h
    | true =>
      cases refs : c.referenceParams with
      | nil => exact ⟨rfl, rfl⟩
      | cons p ps => simp [startingCall, at_, waits, refs] at h

private theorem start_place {caller l : String} {p : StartPlace} {n : Tree} :
    (startingAt prm src ty caller l p n).place = p := by
  unfold startingAt
  repeat' split
  all_goals rfl

private theorem start_callee {caller l : String} {p : StartPlace} {n : Tree} (written : StartWritten src caller n)
    (waits : (startingAt prm src ty caller l p n).calleeWaits = true)
    (refs : (startingAt prm src ty caller l p n).referenceParams = []) : Startable prm src caller n := by
  unfold startingAt at waits refs
  cases callee : prm.callee src (callPath n) with
  | function g =>
    cases found : src.fn? g with
    | none => simp [callee, found] at waits
    | some gf => exact .inl ⟨g, gf, callee, found⟩
  | external g =>
    cases inst : instanceAt prm caller n with
    | none => simp [callee, inst] at waits
    | some t =>
      simp only [callee, inst] at waits refs
      exact .inr ⟨g, t, callee, inst, waits, refs, written⟩
  | _ => simp [callee] at waits

/-- In an accepted source a statement that holds a marked call is a binding
statement of that call or the call as a whole statement, and the call's callee
is one a starting call may have [WAIT-3]. -/
theorem placed (accepts : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos} {t : Tree}
    (at' : stmtAt f.body pos = some t) {n : Tree} (mem : n ∈ t.stmt.own) (marked : isSpawnCall n = true) :
    ((spawnBinding? t).isSome = true ∨ (spawnStatement? t).isSome = true) ∧ Startable prm src f.name n := by
  have all : (startingCallsOf prm src ty).filterMap startingCall = [] := by
    unfold sourceRejections at accepts
    exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 accepts).1).1
  have one : startingCall (startingAt prm src ty f.name s!"{f.name} {pos}: spawn {"::".intercalate (callPath n)}"
      (if (spawnBinding? t).isSome then .bindingRhs else if (spawnStatement? t).isSome then .statement
        else .other s!"an operand of a {t.stmt.prod}") n) = none := by
    refine List.filterMap_eq_nil_iff.1 all _ ?_
    unfold startingCallsOf
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨pos, mem_bodyPositions at', ?_⟩⟩)
    rw [at']
    exact List.mem_map.2 ⟨n, List.mem_filter.2 ⟨mem, marked⟩, rfl⟩
  obtain ⟨stands, waits, refs⟩ := accepted_start one
  refine ⟨?_, start_callee ⟨f, hf, rfl, pos, t, at', n, mem, marked, rfl⟩ waits refs⟩
  rw [start_place] at stands
  by_cases a : (spawnBinding? t).isSome = true
  · exact .inl a
  · by_cases b : (spawnStatement? t).isSome = true
    · exact .inr b
    · exact absurd (by rw [ite_eq_right a, ite_eq_right b]) (stands s!"an operand of a {t.stmt.prod}")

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
    rw [ite_eq_right]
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
    · rw [ite_eq_right (by assumption)]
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

/-- The call an expression among a statement's children is, is one of the
statement's own. -/
theorem expr_own {s e : Tree} {ck : List Tree} (mem : e ∈ s.kids) (kind : e.prod = "expr")
    (kids : e.kids = [.node "call" ck]) : Tree.node "call" ck ∈ s.own :=
  (((Below.refl s).kid mem (by simp [kind]) (.inr (by simp [kind]))).kid
    (by rw [kids]; exact List.mem_singleton_self _) (by simp [Tree.prod]) (.inl (by simp [kind]))).own (by omega)

/-! ## A part move's statement -/

/-- Two calls with the same callee, marked alike. -/
def SameCall (a b : List Tree) : Prop :=
  hasLeaf a "spawn" = hasLeaf b "spawn" ∧ a.find? (·.prod == "callee") = b.find? (·.prod == "callee")

theorem SameCall.path {a b : List Tree} (h : SameCall a b) :
    callPath (.node "call" a) = callPath (.node "call" b) := by
  simp only [callPath, Tree.kids, h.2]

theorem SameCall.target {a b : List Tree} {caller : String} (h : SameCall a b) :
    instanceAt prm caller (.node "call" a) = instanceAt prm caller (.node "call" b) := by
  simp only [instanceAt, Tree.kids, h.2]

theorem SameCall.formal {a b : List Tree} {caller : String} (h : SameCall a b) :
    formalCallee prm caller (.node "call" a) = formalCallee prm caller (.node "call" b) := by
  simp only [formalCallee, Tree.kids, h.2]

theorem SameCall.written {a b : List Tree} {caller : String} (h : SameCall a b)
    (w : StartWritten src caller (.node "call" b)) : StartWritten src caller (.node "call" a) := by
  obtain ⟨f, hf, name, pos, s, at', n, mem, marked, callee⟩ := w
  exact ⟨f, hf, name, pos, s, at', n, mem, marked, callee.trans h.2.symm⟩

theorem SameCall.startable {a b : List Tree} {caller : String} (h : SameCall a b)
    (callee : Startable prm src caller (.node "call" b)) : Startable prm src caller (.node "call" a) := by
  unfold Startable judgedWaits judgedReferences at callee ⊢
  rw [h.path, h.target, h.formal]
  exact callee.imp id fun ⟨g, t, names, inst, waits, refs, written⟩ => ⟨g, t, names, inst, waits, refs, h.written written⟩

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

private theorem kids_node (p : String) (ks : List Tree) : (Tree.node p ks).kids = ks := rfl

private theorem of_ite {c d : Bool} {p : String} {a b ks : List Tree} {q : Tree → Bool}
    (hq : ∀ l, q (.node p l) = q (.node p ks)) :
    q (if c = true then .node p a else if d = true then .node p b else .node p ks) = q (.node p ks) := by
  cases c <;> cases d <;> first | rfl | exact hq _

/-- A call with other operands is a call alike. -/
private theorem withOperands_call_marks (p : String) (ck ops : List Tree) :
    ∃ ck', withOperands (.node p [.node "call" ck]) ops = .node p [.node "call" ck'] ∧
      SameCall ck' ck ∧ hasLeaf ck' "musttail" = hasLeaf ck "musttail" := by
  simp only [withOperands, kids_node]
  refine ⟨_, rfl, ⟨?_, ?_⟩, ?_⟩
  · refine any_map (fun k => ?_) ck
    cases k with
    | leaf t => simp [Tree.prod]
    | node p ks =>
      exact of_ite (q := fun k => match k with | .leaf t => t.text == "spawn" | .node _ _ => false) fun _ => rfl
  · refine find_map (fun k => ?_) (fun k is => ?_) ck
    · cases k with
      | leaf t => simp [Tree.prod]
      | node p ks => exact of_ite (q := fun x => x.prod == "callee") fun _ => rfl
    · have is : k.prod = "callee" := by simpa using is
      simp [is]
  · refine any_map (fun k => ?_) ck
    cases k with
    | leaf t => simp [Tree.prod]
    | node p ks =>
      exact of_ite (q := fun k => match k with | .leaf t => t.text == "musttail" | .node _ _ => false) fun _ => rfl

private theorem call_inside {e : Tree} {ck' : List Tree} {ops : List Tree}
    (from' : ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e) (h : (withOperands e ops).kids = [.node "call" ck']) :
    ∃ ck, e.kids = [.node "call" ck] := by
  unfold withOperands at h
  simp only [kids_node] at h
  split at h
  · simp at h
  · rename_i kids
    have here := from' _ List.mem_cons_self
    simp only [List.cons.injEq, and_true] at h
    simp [operandsOf, kids, h, Tree.prod] at here
  · simp at h
  · exact ⟨_, by assumption⟩
  · exact ⟨_, h⟩

theorem operands_call_marks {e : Tree} {ck' : List Tree} {ops : List Tree}
    (from' : ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e) (h : (withOperands e ops).kids = [.node "call" ck']) :
    ∃ ck, e.kids = [.node "call" ck] ∧ SameCall ck' ck ∧
      hasLeaf ck' "musttail" = hasLeaf ck "musttail" := by
  obtain ⟨ck, kids⟩ := call_inside from' h
  cases e with
  | leaf _ => simp [Tree.kids] at kids
  | node p ks =>
    obtain rfl : ks = [.node "call" ck] := kids
    obtain ⟨ck1, eq, same, tail⟩ := withOperands_call_marks p ck ops
    rw [eq] at h
    obtain rfl : ck1 = ck' := by simpa [Tree.kids] using h
    exact ⟨ck, rfl, same, tail⟩

theorem operands_call {e : Tree} {ck' : List Tree} {ops : List Tree}
    (from' : ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e) (h : (withOperands e ops).kids = [.node "call" ck']) :
    ∃ ck, e.kids = [.node "call" ck] ∧ SameCall ck' ck := by
  obtain ⟨ck, kids, same, _⟩ := operands_call_marks from' h
  exact ⟨ck, kids, same⟩

private theorem operands_single {e c : Tree} {ops : List Tree} (kids : e.kids = [c]) :
    ∃ n, (withOperands e ops).kids = [n] := by
  unfold withOperands
  simp only [kids_node]
  split
  · rename_i two
    simp [kids] at two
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
  · dsimp only at h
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
    refine ⟨_, rfl, fold_from _ (fun _ _ => ⟨_, rfl, hold_from _ _ _⟩) _ _ ?_ ?_⟩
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
    simp [rowExprs, letCall, letRights, Tree.prod, Tree.kids]
  obtain ⟨ops, stmt, _⟩ := moved_shape moved rows
  obtain ⟨ck', whole, same, _⟩ := withOperands_call_marks "expr" ck ops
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
child of the statement. A right side holds an expression of that child or the
one the first row evaluates, and a call is the statement's or that
expression's. -/
private theorem moved_kids {s k : Tree} {es : List Tree} (prod : s.prod = "let_stmt")
    (mem : k ∈ (withRowExprs s es).kids) : ∃ k0 ∈ s.kids, k0.prod = k.prod ∧
      (∀ e ∈ k.kids, k.prod ∈ letRights → e ∈ k0.kids ∨ e ∈ es) ∧
      (k.prod = "call" → k = k0 ∨ ∃ e ∈ es, k ∈ e.kids) := by
  simp only [withRowExprs, prod, Tree.kids, List.mem_map] at mem
  obtain ⟨k0, mem, eq⟩ := mem
  refine ⟨k0, mem, ?_⟩
  split at eq
  · rename_i call
    have call : k0.prod = "call" := by simpa using call
    have both : k.prod = "call" ∧ (k = k0 ∨ ∃ e ∈ es, k ∈ e.kids) := by
      rw [← eq]
      cases found : (es.flatMap Tree.kids).find? (·.prod == "call") with
      | none => exact ⟨by simpa using call, .inl rfl⟩
      | some n =>
        obtain ⟨e, he, inside⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some found)
        exact ⟨by simpa using List.find?_some found, .inr ⟨e, he, inside⟩⟩
    obtain ⟨same, from'⟩ := both
    exact ⟨call.trans same.symm, fun _ _ other => by rw [same] at other; simp [letRights] at other, fun _ => from'⟩
  · split at eq
    · rename_i right
      rw [← eq]
      refine ⟨rfl, fun e he _ => mem_refill _ _ he, fun call => ?_⟩
      have call : k0.prod = "call" := call
      rw [call] at right
      simp [letRights] at right
    · split at eq
      · rename_i place
        have place : k0.prod = "place" := by simpa using place
        have same : k.prod = "place" := by
          rw [← eq]
          cases found : (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")) with
          | none => simpa using place
          | some n => simpa using List.find?_some found
        exact ⟨place.trans same.symm, fun _ _ other => by rw [same] at other; simp [letRights] at other,
          fun other => by rw [same] at other; simp at other⟩
      · rw [eq]
        exact ⟨rfl, fun e he _ => .inl he, fun _ => .inl rfl⟩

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

theorem Carries.single {s s' : Tree} (prod : s.prod = "let_stmt") (h : Carries scope s s') :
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
  · obtain ⟨k0, inside, same, _, _⟩ := moved_kids prod mem
    exact List.any_eq_true.2 ⟨k0, inside, by simp [same]⟩

/-- The call a right side of a `let` row makes is one its statement holds of
its own. -/
theorem let_call {s s' rhs e : Tree} {ck : List Tree} (prod : s.prod = "let_stmt") (h : Carries scope s s')
    (right : rhs ∈ s'.kids) (side : rhs.prod ∈ letRights) (mem : e ∈ rhs.kids) (kind : e.prod = "expr")
    (inner : e.kids = [.node "call" ck]) : ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := by
  have direct : ∀ {k : Tree}, k ∈ s.kids → k.prod ∈ letRights → e ∈ k.kids →
      ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := by
    intro k inside side mem
    have plain : k.prod ≠ "stmt" := fun h => by rw [h] at side; simp [letRights] at side
    exact ⟨ck, ((((Below.refl s).kid inside plain (.inl (by simp [prod]))).kid mem
      (by simp [kind]) (.inr (by simp [kind]))).kid (by rw [inner]; exact List.mem_singleton_self _)
      (by simp [Tree.prod]) (.inl (by simp [kind]))).own (by omega), rfl, rfl⟩
  rcases h.single prod with rfl | ⟨e0, ops, rows, rfl, from'⟩
  · exact direct right side mem
  · obtain ⟨k0, inside, same, holds, _⟩ := moved_kids prod right
    rcases holds e mem side with here | made
    · exact direct inside (same ▸ side) here
    · obtain rfl := List.mem_singleton.1 made
      obtain ⟨ck0, kids, alike⟩ := operands_call from' inner
      exact ⟨ck0, (row_kids prod rows (by rw [kids]; exact List.mem_singleton_self _)
        (by simp [Tree.prod]) (by simp [Tree.prod])).own (by omega), alike⟩

/-- A call alike a marked one is marked. -/
theorem SameCall.marked {a b : List Tree} (h : SameCall a b) (marked : hasLeaf a "spawn" = true) :
    isSpawnCall (.node "call" b) = true := by
  simp [isSpawnCall, Tree.prod, Tree.kids, ← h.1, marked]

/-- In an accepted source a `let` row starts a call only at a binding
statement of a starting call, and one whose callee such a call may have. -/
theorem let_start (accepts : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos}
    {t s' rhs e : Tree} {ck : List Tree} (at' : stmtAt f.body pos = some t)
    (h : Carries scope t.stmt s') (prod : s'.prod = "let_stmt")
    (right : s'.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (call : spawnCall? e = some ck) :
    (spawnBinding? t).isSome = true ∧ Startable prm src f.name (.node "call" ck) := by
  have prod : t.stmt.prod = "let_stmt" := h.prod.symm.trans prod
  obtain ⟨inner, marked⟩ := spawnCall_shape call
  obtain ⟨ck0, own, same⟩ := let_call prod h (List.mem_of_find?_eq_some right)
    (by
      have side : rhs.prod = "ordinary_let_rhs" := by simpa using List.find?_some right
      simp [side, letRights])
    (List.mem_of_find?_eq_some expr) (by simpa using List.find?_some expr) inner
  obtain ⟨stands, callee⟩ := placed accepts hf at' own (same.marked marked)
  refine ⟨stands.resolve_right fun whole => ?_, same.startable callee⟩
  simp [spawnStatement?, prod] at whole

/-- The call an expression statement's row evaluates is its statement's. -/
private theorem whole_call {t s' c : Tree} {rest ck : List Tree} (h : Carries scope t.stmt s')
    (prod : s'.prod = "expr_stmt") (kids : s'.kids = c :: rest)
    (inner : (Tree.node "expr" [c]).kids = [.node "call" ck]) :
    ∃ ck0 rest0, t.stmt.kids = .node "call" ck0 :: rest0 ∧ SameCall ck ck0 := by
  have kind : t.stmt.prod = "expr_stmt" := h.prod.symm.trans prod
  obtain rfl : c = .node "call" ck := List.singleton_inj.1 inner
  rcases h with rfl | ⟨m, moved, rfl⟩
  · exact ⟨ck, rest, kids, rfl, rfl⟩
  · cases own : t.stmt.kids with
    | nil =>
      refine absurd ?_ (moved_rows moved)
      simp [rowExprs, kind, own]
    | cons c0 rest0 =>
      have rows : rowExprs t.stmt = [.node "expr" [c0]] := by simp [rowExprs, kind, own]
      obtain ⟨ops, stmt, from'⟩ := moved_shape moved rows
      obtain ⟨n, one⟩ := operands_single (e := .node "expr" [c0]) (ops := ops) rfl
      rw [stmt] at kids
      simp only [withRowExprs, kind, own, kids_node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at kids
      rw [one] at kids
      simp only [refill, ↓reduceIte] at kids
      obtain rfl : n = .node "call" ck := (List.cons.inj kids).1
      obtain ⟨ck0, same0, alike⟩ := operands_call from' one
      obtain rfl : c0 = .node "call" ck0 := List.singleton_inj.1 same0
      exact ⟨ck0, rest0, rfl, alike⟩

/-- An expression statement's row starts a call only where the statement is a
starting call. -/
theorem whole_here {t s' c : Tree} {rest ck : List Tree} (h : Carries scope t.stmt s') (prod : s'.prod = "expr_stmt")
    (kids : s'.kids = c :: rest) (call : spawnCall? (.node "expr" [c]) = some ck) :
    (spawnStatement? t).isSome = true := by
  have kind : t.stmt.prod = "expr_stmt" := h.prod.symm.trans prod
  obtain ⟨ck0, rest0, own, same⟩ := whole_call h prod kids (spawnCall_shape call).1
  have marked : hasLeaf ck0 "spawn" = true := same.1.symm.trans (spawnCall_shape call).2
  simp [spawnStatement?, kind, own, marked]

/-- A function whose expression statement starts a call starts one as a whole
statement. -/
theorem whole_start {f : SourceFn} {pos : SPos} {t s' c : Tree} {rest ck : List Tree}
    (at' : stmtAt f.body pos = some t) (h : Carries scope t.stmt s') (prod : s'.prod = "expr_stmt")
    (kids : s'.kids = c :: rest) (call : spawnCall? (.node "expr" [c]) = some ck) : startsWhole f.body = true := by
  refine List.any_eq_true.2 ⟨pos, mem_bodyPositions at', ?_⟩
  rw [at']
  exact whole_here h prod kids call

/-- In an accepted source an expression statement's row starts a call whose
callee a starting call may have. -/
theorem whole_startable (accepts : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos}
    {t s' c : Tree} {rest ck : List Tree} (at' : stmtAt f.body pos = some t) (h : Carries scope t.stmt s')
    (prod : s'.prod = "expr_stmt") (kids : s'.kids = c :: rest) (call : spawnCall? (.node "expr" [c]) = some ck) :
    Startable prm src f.name (.node "call" ck) := by
  have kind : t.stmt.prod = "expr_stmt" := h.prod.symm.trans prod
  obtain ⟨ck0, rest0, own, same⟩ := whole_call h prod kids (spawnCall_shape call).1
  have mine : Tree.node "call" ck0 ∈ t.stmt.own :=
    ((Below.refl t.stmt).kid (by rw [own]; exact List.mem_cons_self) (by simp [Tree.prod])
      (.inl (by simp [kind]))).own (by omega)
  exact same.startable (placed accepts hf at' mine (same.marked (spawnCall_shape call).2)).2

/-! ## The call of a row of another form -/

/-- A call among the children of an expression with other operands is a call
alike one of the expression's, or stands in the expression. -/
private theorem inside_call {e : Tree} {ck ops : List Tree}
    (from' : ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e) (mem : .node "call" ck ∈ (withOperands e ops).kids) :
    (∃ ck0, .node "call" ck0 ∈ e.kids ∧ SameCall ck ck0) ∨
      ∃ k ∈ e.kids, k.prod = "infix_tail" ∧ .node "call" ck ∈ k.kids := by
  by_cases call : ∃ ck0, e.kids = [.node "call" ck0]
  · obtain ⟨ck0, kids⟩ := call
    cases e with
    | leaf _ => simp [Tree.kids] at kids
    | node p ks =>
      obtain rfl : ks = [.node "call" ck0] := kids
      obtain ⟨ck1, made, same, _⟩ := withOperands_call_marks p ck0 ops
      rw [made] at mem
      obtain rfl : ck = ck1 := by simpa [Tree.kids] using mem
      exact .inl ⟨ck0, List.mem_singleton_self _, same⟩
  obtain ⟨r, eq⟩ : ∃ r, (withOperands e ops).kids = r := ⟨_, rfl⟩
  rw [eq] at mem
  unfold withOperands at eq
  simp only [kids_node] at eq
  split at eq
  · rename_i x op y a b kids
    subst eq
    rcases List.mem_cons.1 mem with same | mem
    · rcases from' _ List.mem_cons_self with atom | from'
      · rw [← same] at atom
        simp [Tree.prod] at atom
      · rw [← same] at from'
        simp only [operandsOf, kids] at from'
        rcases List.mem_cons.1 from' with is | from'
        · exact .inl ⟨ck, by rw [kids, ← is]; exact List.mem_cons_self, rfl, rfl⟩
        · have is := List.mem_singleton.1 from'
          exact .inr ⟨.node "infix_tail" [op, y], by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            by rw [is]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
    · simp at mem
  · rename_i kids
    subst eq
    have same := List.mem_singleton.1 mem
    have here := from' _ List.mem_cons_self
    rw [← same] at here
    simp [operandsOf, kids, Tree.prod] at here
  · subst eq
    simp at mem
  · exact absurd ⟨_, by assumption⟩ call
  · rw [← eq] at mem
    exact .inl ⟨ck, mem, rfl, rfl⟩

/-- The call whose results a `let` row binds one by one is one its statement
holds of its own. -/
theorem tuple_call {s s' : Tree} {ck : List Tree} (prod : s.prod = "let_stmt") (h : Carries scope s s')
    (mem : .node "call" ck ∈ s'.kids) : ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := by
  have direct : .node "call" ck ∈ s.kids → ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := fun mem =>
    ⟨ck, ((Below.refl s).kid mem (by simp [Tree.prod]) (.inl (by simp [prod]))).own (by omega), rfl, rfl⟩
  rcases h.single prod with rfl | ⟨e0, ops, rows, rfl, from'⟩
  · exact direct mem
  · obtain ⟨k0, inside, _, _, calls⟩ := moved_kids prod mem
    rcases calls rfl with rfl | ⟨e, he, mem⟩
    · exact direct inside
    · obtain rfl := List.mem_singleton.1 he
      rcases inside_call from' mem with ⟨ck0, mem, alike⟩ | ⟨k, there, infix_, mem⟩
      · exact ⟨ck0, (row_kids prod rows mem (by simp [Tree.prod]) (by simp [Tree.prod])).own (by omega), alike⟩
      · exact ⟨ck, ((row_kids prod rows there (by simp [infix_]) (by simp [infix_])).kid mem (by simp [Tree.prod])
          (.inl (by simp [infix_]))).own (by omega), rfl, rfl⟩

/-- The statements whose rows evaluate their first expression. -/
def firstKinds : List String := ["if_stmt", "match_stmt", "value_if", "value_match", "set_stmt", "give_stmt"]

/-- The call the first expression of a row is, is one its statement holds of
its own. -/
theorem first_call {s s' e : Tree} {ck : List Tree} (kind : s.prod ∈ firstKinds) (h : Carries scope s s')
    (expr : s'.kids.find? (·.prod == "expr") = some e) (kids : e.kids = [.node "call" ck]) :
    ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := by
  have prod : e.prod = "expr" := by simpa using List.find?_some expr
  rcases h with rfl | ⟨m, moved, rfl⟩
  · exact ⟨ck, expr_own (List.mem_of_find?_eq_some expr) prod kids, rfl, rfl⟩
  · have shape : ∀ e0, rowExprs s = [e0] → s.kids.find? (·.prod == "expr") = some e0 := by
      intro e0 rows
      have toList : ∀ o : Option Tree, o.toList = [e0] → o = some e0 := by
        rintro (_ | _) h
        · cases h
        · exact congrArg some (List.singleton_inj.1 h)
      simp only [firstKinds, List.mem_cons, List.not_mem_nil, or_false] at kind
      rcases kind with k | k | k | k | k | k <;> simp only [rowExprs, k] at rows <;>
        first | exact toList _ rows | cases rows
    have one : ∃ e0, rowExprs s = [e0] := by
      have some_ := moved_rows moved
      simp only [firstKinds, List.mem_cons, List.not_mem_nil, or_false] at kind
      rcases kind with k | k | k | k | k | k <;> simp only [rowExprs, k] at some_ ⊢ <;>
        first
          | exact absurd rfl some_
          | (cases found : s.kids.find? (·.prod == "expr") with
             | none => rw [found] at some_; exact absurd rfl some_
             | some e0 => exact ⟨e0, rfl⟩)
    obtain ⟨e0, rows⟩ := one
    obtain ⟨ops, stmt, from'⟩ := moved_shape moved rows
    have refilled : ∀ l, (withRowExprs s l).kids = refill (·.prod == "expr") s.kids l := by
      intro l
      simp only [firstKinds, List.mem_cons, List.not_mem_nil, or_false] at kind
      rcases kind with k | k | k | k | k | k <;> simp [withRowExprs, k, Tree.kids]
    have mem := List.mem_of_find?_eq_some expr
    rw [stmt, kids_node, refilled] at mem
    rcases mem_refill _ _ mem with mem | made
    · exact ⟨ck, expr_own mem prod kids, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.1 made
      obtain ⟨ck0, inner, alike⟩ := operands_call from' kids
      have first_ := shape e0 rows
      exact ⟨ck0, expr_own (List.mem_of_find?_eq_some first_) (by simpa using List.find?_some first_) inner, alike⟩

/-- The call an expression statement's row evaluates is one its statement
holds of its own. -/
theorem alone_call {s s' c : Tree} {rest ck : List Tree} (prod : s.prod = "expr_stmt") (h : Carries scope s s')
    (kids : s'.kids = c :: rest) (inner : (Tree.node "expr" [c]).kids = [.node "call" ck]) :
    ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := by
  have one : s.stmt = s := by
    unfold Tree.stmt
    split
    · simp [Tree.prod] at prod
    · rfl
  obtain ⟨ck0, rest0, own, same⟩ := whole_call (t := s) (by rw [one]; exact h) (h.prod.trans prod) kids inner
  rw [one] at own
  exact ⟨ck0, ((Below.refl s).kid (by rw [own]; exact List.mem_cons_self) (by simp [Tree.prod])
    (.inl (by simp [prod]))).own (by omega), same⟩

/-- The rows of a `let` statement have children of the statement's
productions, in order. -/
theorem Carries.sides {s s' : Tree} (prod : s.prod = "let_stmt") (h : Carries scope s s') :
    s'.kids.map Tree.prod = s.kids.map Tree.prod := by
  rcases h.single prod with rfl | ⟨e, ops, _, rfl, _⟩
  · rfl
  · simp only [kids_node, withRowExprs, prod, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    split
    · rename_i call
      cases found : ([withOperands e ops].flatMap Tree.kids).find? (·.prod == "call") with
      | none => rfl
      | some n =>
        have call : k.prod = "call" := by simpa using call
        have same : n.prod = "call" := by simpa using List.find?_some found
        exact same.trans call.symm
    · split
      · rfl
      · split
        · rename_i place
          cases found : (([withOperands e ops].flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place") with
          | none => rfl
          | some n =>
            have place : k.prod = "place" := by simpa using place
            have same : n.prod = "place" := by simpa using List.find?_some found
            exact same.trans place.symm
        · rfl

/-! ## The one call a return evaluates -/

theorem refill_count {is : Tree → Bool} : ∀ (ks ns : List Tree), (∀ n ∈ ns, is n = true) →
    ((refill is ks ns).filter is).length = (ks.filter is).length
  | [], ns, _ => by cases ns <;> simp [refill]
  | k :: ks, [], _ => by simp [refill]
  | k :: ks, n :: ns, all => by
    simp only [refill]
    split
    · rename_i at_
      rw [List.filter_cons_of_pos (all n List.mem_cons_self), List.filter_cons_of_pos at_, List.length_cons,
        List.length_cons, refill_count ks ns fun x hx => all x (List.mem_cons_of_mem _ hx)]
    · rename_i at_
      rw [List.filter_cons_of_neg at_, List.filter_cons_of_neg at_, refill_count ks (n :: ns) all]

private theorem refill_one {is : Tree → Bool} {e n : Tree} (hn : is n = true) : ∀ ks : List Tree,
    ks.filter is = [e] → (refill is ks [n]).filter is = [n]
  | [], h => by simp at h
  | k :: ks, h => by
    simp only [refill]
    split
    · rename_i at_
      rw [List.filter_cons_of_pos at_] at h
      have rest : ks.filter is = [] := (List.cons.inj h).2
      rw [List.filter_cons_of_pos hn, rest]
    · rename_i at_
      rw [List.filter_cons_of_neg at_] at h ⊢
      exact refill_one hn ks h

private theorem fold_exprs {H : Type} (F : List Tree × H → Tree → List Tree × H)
    (step : ∀ st a, ∃ x, (F st a).1 = st.1 ++ [x] ∧ x.prod = a.prod) :
    ∀ (l : List Tree) (st : List Tree × H), (∀ x ∈ st.1, x.prod = "expr") → (∀ x ∈ l, x.prod = "expr") →
      ∀ x ∈ (l.foldl F st).1, x.prod = "expr"
  | [], _, h, _ => h
  | a :: l, st, h, all => by
    refine fold_exprs F step l (F st a) ?_ fun x hx => all x (List.mem_cons_of_mem _ hx)
    obtain ⟨y, eq, same⟩ := step st a
    intro x hx
    rw [eq] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · obtain rfl := List.mem_singleton.1 hx
      exact same.trans (all a List.mem_cons_self)

/-- A return's row evaluates its result expressions. -/
theorem return_rows {s : Tree} (prod : s.prod = "return_stmt") :
    rowExprs s = s.kids.filter (·.prod == "expr") := by
  simp [rowExprs, prod]

theorem return_refill {s : Tree} (prod : s.prod = "return_stmt") (l : List Tree) :
    (withRowExprs s l).kids = refill (·.prod == "expr") s.kids l := by
  simp [withRowExprs, prod, Tree.kids]

theorem moved_return {s e : Tree} {m : PartMove} (h : partMove? scope s = some m)
    (prod : s.prod = "return_stmt") (one : m.stmt.kids.filter (·.prod == "expr") = [e]) :
    ∃ e0 ops, s.kids.filter (·.prod == "expr") = [e0] ∧ e = withOperands e0 ops ∧
      ∀ x ∈ ops, x.prod = "atom" ∨ x ∈ operandsOf e0 := by
  have exprs : ∀ x ∈ rowExprs s, x.prod = "expr" := by
    intro x hx
    rw [return_rows prod] at hx
    simpa using (List.mem_filter.1 hx).2
  have single : ∃ e0, rowExprs s = [e0] := by
    have moved := h
    unfold partMove? at moved
    split at moved
    · cases moved
    · dsimp only at moved
      cases moved
      have main : ∀ l, (∀ x ∈ l, x.prod = "expr") →
          (Tree.node s.prod (withRowExprs s l).kids).kids.filter (·.prod == "expr") = [e] →
          ∃ e0, rowExprs s = [e0] := by
        intro l all one
        have count := refill_count (is := (·.prod == "expr")) s.kids l fun n hn => by simpa using all n hn
        rw [kids_node, return_refill prod] at one
        rw [one] at count
        rw [return_rows prod]
        exact List.length_eq_one_iff.1 count.symm
      refine main _ ?_ one
      refine fold_exprs _ ?_ _ _ (fun _ hx => absurd hx (by simp)) exprs
      rintro ⟨done, held⟩ a
      dsimp only
      exact ⟨_, rfl, rfl⟩
  obtain ⟨e0, rows⟩ := single
  obtain ⟨ops, stmt, from'⟩ := moved_shape h rows
  have own : s.kids.filter (·.prod == "expr") = [e0] := (return_rows prod).symm.trans rows
  have kind : (withOperands e0 ops).prod = "expr" := exprs e0 (by rw [rows]; exact List.mem_singleton_self _)
  refine ⟨e0, ops, own, ?_, from'⟩
  rw [stmt, kids_node, return_refill prod,
    refill_one (is := (·.prod == "expr")) (n := withOperands e0 ops) (by simpa using kind) s.kids own] at one
  exact (List.cons.inj one).1.symm

/-- Where a return's row evaluates one expression, a call, the return holds a
call alike of its own. -/
theorem return_call {s s' e : Tree} {ck : List Tree} (prod : s.prod = "return_stmt") (h : Carries scope s s')
    (one : s'.kids.filter (·.prod == "expr") = [e]) (kids : e.kids = [.node "call" ck]) :
    ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := by
  have direct : ∀ {e0 : Tree} {ck0 : List Tree}, s.kids.filter (·.prod == "expr") = [e0] →
      e0.kids = [.node "call" ck0] → Tree.node "call" ck0 ∈ s.own := by
    intro e0 ck0 one kids
    have mem : e0 ∈ s.kids.filter (·.prod == "expr") := by
      rw [one]
      exact List.mem_singleton_self _
    obtain ⟨mem, kind⟩ := List.mem_filter.1 mem
    have kind : e0.prod = "expr" := by simpa using kind
    exact (((Below.refl s).kid mem (by simp [kind]) (.inl (by simp [prod]))).kid
      (by rw [kids]; exact List.mem_singleton_self _) (by simp [Tree.prod]) (.inl (by simp [kind]))).own (by omega)
  rcases h with same | ⟨m, moved, same⟩
  · rw [same] at one
    exact ⟨ck, direct one kids, rfl, rfl⟩
  · rw [same] at one
    obtain ⟨e0, ops, own, eq, from'⟩ := moved_return moved prod one
    rw [eq] at kids
    obtain ⟨ck0, inner, alike⟩ := operands_call from' kids
    exact ⟨ck0, direct own inner, alike⟩

/-! ## The callee of a start -/

/-- A marked call whose callee an accepted one may have, and that calls no
function of the source, has no row of its own as an expression. -/
theorem no_start {act : ActId} {fuel : Nat} {caller : String} {e : Tree} {ck : List Tree}
    (call : spawnCall? e = some ck) (callee : Startable prm src caller (.node "call" ck))
    (none_ : spawnOf prm src e = none) :
    ∃ why, ∀ k : Held → Row SourcePt, withExpr prm src act scope fuel e k = .outside why := by
  obtain ⟨kids, _⟩ := spawnCall_shape call
  cases path : ck.find? (·.prod == "callee") with
  | none =>
    have unnamed : resolveCall prm src (.node "call" ck) = .unresolved "a call with no callee" := by
      simp only [resolveCall, kids_node, path]
    exact ⟨"a call with no callee", fun k => by simp only [withExpr, kids, unnamed]⟩
  | some c =>
    rcases callee with ⟨g, gf, names, found⟩ | ⟨g, t, names, _⟩
    · simp only [callPath, kids_node, path] at names
      simp [spawnOf, call, resolveCall, kids_node, path, names, found] at none_
    · simp only [callPath, kids_node, path] at names
      have named : resolveCall prm src (.node "call" ck) = .external g := by
        simp only [resolveCall, kids_node, path, names]
      exact ⟨s!"no instance of {g} at a call position here", fun k => by simp only [withExpr, kids, named]⟩

end Kernel.SourceStarts
