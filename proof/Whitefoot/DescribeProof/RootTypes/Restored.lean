module

public import Whitefoot.DescribeProof.RootTypes.Referents

/-!
# The statement a part move's second row carries out (#2031)

The second row of a statement that moves a part carries out the statement with
its operands replaced: each by a move of the binding that holds its value, or
kept where it outlives the release (`holdOperand`). The held values are named
by their order (`Numbered`), so the source's tree for that statement is the
statement itself (`restored`), but for the place a destructuring moves, which
no expression writes. So what a form reads in the second
row's statement it reads in the source's.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend

/-! ## The held values by number -/

/-- The held values are named by their order. -/
def Numbered (held : List (String × Tree)) : Prop :=
  ∀ (i : Nat) (x : String × Tree), held[i]? = some x → x.1 = s!"#held{i}"

theorem held_number {i j : Nat} (h : s!"#held{i}" = s!"#held{j}") : i = j :=
  Nat.repr_inj.mp (Formed.append_cancel "#held" h)

theorem lookup_first {β : Type} : ∀ {l : List (String × β)} {i : Nat} {x : String × β}, l[i]? = some x →
    (∀ j y, j < i → l[j]? = some y → y.1 ≠ x.1) → l.lookup x.1 = some x.2
  | [], _, _, h, _ => by simp at h
  | (k, c) :: l, 0, x, h, _ => by
    rw [List.getElem?_cons_zero] at h
    cases h
    rw [List.lookup_cons, beq_self_eq_true]
  | (k, c) :: l, i + 1, x, h, before => by
    rw [List.getElem?_cons_succ] at h
    have ne : (x.1 == k) = false := by
      have := before 0 (k, c) (Nat.succ_pos i) rfl
      exact beq_eq_false_iff_ne.2 fun e => this e.symm
    rw [List.lookup_cons, ne]
    exact lookup_first h fun j y lt hy => before (j + 1) y (Nat.succ_lt_succ lt) hy

theorem Numbered.lookup {held : List (String × Tree)} (n : Numbered held) {i : Nat} {x : String × Tree}
    (h : held[i]? = some x) : held.lookup x.1 = some x.2 :=
  lookup_first h fun j y lt hy e => by
    rw [n i x h, n j y hy] at e
    exact absurd (held_number e) (Nat.ne_of_lt lt)

theorem Numbered.mem {held : List (String × Tree)} (n : Numbered held) {x : String × Tree} (h : x ∈ held) :
    held.lookup x.1 = some x.2 := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  exact n.lookup hi

/-- Two held values of one name are one. -/
theorem Numbered.one {held : List (String × Tree)} (n : Numbered held) {x y : String × Tree} (hx : x ∈ held)
    (hy : y ∈ held) (e : x.1 = y.1) : x = y := by
  have h := n.mem hx
  rw [e, n.mem hy] at h
  exact Prod.ext e (Option.some.inj h).symm

theorem Numbered.head {held : List (String × Tree)} (n : Numbered held) {x : String × Tree} (h : x ∈ held) :
    x.1.toList.head? = some '#' := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  rw [n i x hi]
  exact held_name i

theorem Numbered.nil : Numbered [] := fun _ _ h => by simp at h

theorem Numbered.snoc {held : List (String × Tree)} (n : Numbered held) (a : Tree) :
    Numbered (held ++ [(s!"#held{held.length}", a)]) := by
  intro i x h
  rw [List.getElem?_append] at h
  split at h
  · exact n i x h
  · next ge =>
    have h0 : i - held.length = 0 := by
      cases e : i - held.length with
      | zero => rfl
      | succ k =>
        rw [e] at h
        simp at h
    rw [h0, List.getElem?_cons_zero] at h
    cases h
    have : i = held.length := by omega
    rw [this]

/-! ## The source's tree for an operand -/

variable {m : PartMove}

mutual
/-- A tree the source writes is its own. -/
theorem written_fit (n : Numbered m.held) : ∀ t : Tree, Each Fit t → m.written t = t
  | .leaf t, _ => written_leaf t
  | .node p ks, fit => by
    cases whole : movedWhole? p ks with
    | some x =>
      refine written_unheld whole ?_
      obtain ⟨_, t, shape, is⟩ := moved_whole whole
      have place : Each Fit (.node "place" [.node "pbase" [.leaf t]]) := by
        rcases shape with ⟨w, e⟩ | e
        · exact fit.kid (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        · exact fit.kid (by rw [e]; exact List.mem_cons_self)
      have word : t.text.toList.head? ≠ some '#' :=
        ((place.kid List.mem_cons_self).kid (k := .leaf t) List.mem_cons_self).self
      cases h : m.held.lookup x with
      | none => rfl
      | some a =>
        have head := n.head (StateProof.mem_of_lookup _ h)
        rw [← is] at head
        exact absurd head word
    | none =>
      by_cases callee : p = "callee"
      · subst callee
        exact written_callee ks
      · rw [written_kept whole callee, written_all_fit n ks fun k hk => fit.kid hk]

theorem written_all_fit (n : Numbered m.held) : ∀ ks : List Tree, (∀ k ∈ ks, Each Fit k) → ks.map m.written = ks
  | [], _ => rfl
  | k :: ks, fit => by
    rw [List.map_cons, written_fit n k (fit k List.mem_cons_self),
      written_all_fit n ks fun x hx => fit x (List.mem_cons_of_mem _ hx)]
end

/-- A tree over held values, with what is held so far: whatever is held after
that, the source's tree for it is `a`. -/
def Restores (held : List (String × Tree)) (a : Tree) (r : Tree × List (String × Tree)) : Prop :=
  Numbered r.2 ∧ held <+: r.2 ∧ ∀ m : PartMove, r.2 <+: m.held → Numbered m.held → m.written r.1 = a

/-- The same of the trees done so far, whose source trees are `pre`. -/
def Restored (held : List (String × Tree)) (pre : List Tree) (st : List Tree × List (String × Tree)) : Prop :=
  Numbered st.2 ∧ held <+: st.2 ∧ ∀ m : PartMove, st.2 <+: m.held → Numbered m.held → st.1.map m.written = pre

theorem Restored.start {held : List (String × Tree)} (n : Numbered held) : Restored held [] ([], held) :=
  ⟨n, List.prefix_refl _, fun _ _ _ => rfl⟩

theorem Restored.snoc {held : List (String × Tree)} {pre : List Tree} {st : List Tree × List (String × Tree)}
    (h : Restored held pre st) {a : Tree} {r : Tree × List (String × Tree)} (one : Restores st.2 a r) :
    Restored held (pre ++ [a]) (st.1 ++ [r.1], r.2) := by
  refine ⟨one.1, h.2.1.trans one.2.1, fun m le n => ?_⟩
  rw [List.map_append, h.2.2 m (one.2.1.trans le) n, List.map_singleton, one.2.2 m le n]

/-- A fold keeps what each step carries from the members before it to those up
to it. -/
theorem folded_along {A B : Type} {I : List A → B → Prop} {f : B → A → B} : ∀ (l pre : List A) (b : B), I pre b →
    (∀ pre b, ∀ a ∈ l, I pre b → I (pre ++ [a]) (f b a)) → I (pre ++ l) (l.foldl f b)
  | [], pre, b, h, _ => by
    rw [List.append_nil]
    exact h
  | a :: l, pre, b, h, step => by
    have := folded_along l (pre ++ [a]) (f b a) (step pre b a List.mem_cons_self h)
      fun pre b x hx => step pre b x (List.mem_cons_of_mem _ hx)
    rwa [List.append_assoc] at this

variable {scope : List (String × String)} {ended : List String}

theorem holdAs_restores {as : String → Tree} (takes : as = moveOf ∨ as = readOf) {held : List (String × Tree)}
    {a : Tree} (n : Numbered held) (fit : Each Fit a) : Restores held a (holdAs as scope ended held a) := by
  unfold holdAs
  split
  · exact ⟨n, List.prefix_refl _, fun m _ n' => written_fit n' a fit⟩
  · refine ⟨n.snoc a, List.prefix_append _ _, fun m le n' => ?_⟩
    have here : m.held[held.length]? = some (s!"#held{held.length}", a) := by
      obtain ⟨rest, e⟩ := le
      rw [← e, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    rcases takes with rfl | rfl
    all_goals exact written_held (x := s!"#held{held.length}") rfl (n'.lookup here)

theorem holdStep_restored {held : List (String × Tree)} {pre : List Tree} {st : List Tree × List (String × Tree)}
    {step : Tree} (h : Restored held pre st) (fit : Each Fit step) (is : step.prod = "psuffix") :
    Restored held (pre ++ [step]) (match st, step with
      | (done, held), step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, held) := holdAs readOf scope ended held (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, held) := holdAs readOf scope ended held hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
        | _ => (done ++ [step], held) : List Tree × List (String × Tree)) := by
  obtain ⟨done, held'⟩ := st
  dsimp only
  split
  · next bracket ks rest kids =>
    have all : ∀ k ∈ bracket :: .node "atom" ks :: rest, Each Fit k := fun k hk => fit.kid (by rw [kids]; exact hk)
    have whole : step = .node "psuffix" (bracket :: .node "atom" ks :: rest) := by
      cases step with
      | leaf _ => cases kids
      | node p l =>
        have is : p = "psuffix" := is
        have kids : l = bracket :: .node "atom" ks :: rest := kids
        rw [is, kids]
    have offset := holdAs_restores (.inr rfl) (scope := scope) (ended := ended) h.1
      (all _ (List.mem_cons_of_mem _ List.mem_cons_self))
    dsimp only at offset
    revert offset
    generalize holdAs readOf scope ended held' (.node "atom" ks) = one
    obtain ⟨offset', held₁⟩ := one
    intro offset
    dsimp only
    split
    · next dots hi close =>
      have tail : Each Fit (.node "range_tail" [dots, hi]) :=
        all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have upper := holdAs_restores (.inr rfl) (scope := scope) (ended := ended) offset.1
        (tail.kid (List.mem_cons_of_mem _ List.mem_cons_self))
      dsimp only at upper
      revert upper
      generalize holdAs readOf scope ended held₁ hi = two
      obtain ⟨upper', held₂⟩ := two
      intro upper
      refine h.snoc (r := (_, _)) ⟨upper.1, offset.2.1.trans upper.2.1, fun m le n => ?_⟩
      dsimp only
      rw [is, written_node (by decide) (by decide), whole]
      simp only [List.map_cons]
      rw [written_fit n _ (all _ List.mem_cons_self), offset.2.2 m (upper.2.1.trans le) n,
        written_node (p := "range_tail") (by decide) (by decide), List.map_cons, List.map_singleton, upper.2.2 m le n,
        written_fit n _ (tail.kid List.mem_cons_self),
        written_all_fit n close fun k hk =>
          all k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)))]
    · refine h.snoc (r := (_, _)) ⟨offset.1, offset.2.1, fun m le n => ?_⟩
      dsimp only
      rw [is, written_node (by decide) (by decide), whole]
      simp only [List.map_cons]
      rw [written_fit n _ (all _ List.mem_cons_self), offset.2.2 m le n,
        written_all_fit n rest fun k hk => all k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))]
  · exact h.snoc (r := (step, held')) ⟨h.1, List.prefix_refl _, fun m _ n => written_fit n _ fit⟩

theorem holdOperand_restores {held : List (String × Tree)} {ak : List Tree} (n : Numbered held)
    (fit : Each Fit (.node "atom" ak)) : Restores held (.node "atom" ak) (holdOperand scope ended held (.node "atom" ak)) := by
  unfold holdOperand
  split
  · next amp base steps kids =>
    have kids : ak = [.node "borrow_expr" [amp, .node "place" (base :: steps)]] := kids
    subst kids
    have borrow : Each Fit (.node "borrow_expr" [amp, .node "place" (base :: steps)]) := fit.kid List.mem_cons_self
    have place : Each Fit (.node "place" (base :: steps)) := borrow.kid (List.mem_cons_of_mem _ List.mem_cons_self)
    have all := folded_along (I := Restored held) steps [] ([], held) (Restored.start n)
      (f := fun (done, held) step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, held) := holdAs readOf scope ended held (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, held) := holdAs readOf scope ended held hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
        | _ => (done ++ [step], held))
      fun pre st step hs h => holdStep_restored h (place.kid (List.mem_cons_of_mem _ hs))
        (place.self.2.2 rfl step hs)
    rw [List.nil_append] at all
    refine ⟨all.1, all.2.1, fun m le n => ?_⟩
    have steps' := all.2.2 m le n
    dsimp only at steps' ⊢
    rw [written_single _ (fun _ => node_apart (by decide)), written_node (p := "borrow_expr") (by decide) (by decide), List.map_cons, List.map_singleton,
      written_node (p := "place") (by decide) (by decide), List.map_cons, written_fit n amp (borrow.kid List.mem_cons_self),
      written_fit n base (place.kid List.mem_cons_self)]
    exact congrArg (fun l => Tree.node "atom" [.node "borrow_expr" [amp, .node "place" (base :: l)]]) steps'
  · exact holdAs_restores (.inl rfl) n fit

/-! ## The numbers alone -/

theorem holdAs_numbered {as : String → Tree} {held : List (String × Tree)} (n : Numbered held) (a : Tree) :
    Numbered (holdAs as scope ended held a).2 := by
  unfold holdAs
  split
  · exact n
  · exact n.snoc a

theorem holdOperand_numbered {held : List (String × Tree)} (n : Numbered held) (a : Tree) :
    Numbered (holdOperand scope ended held a).2 := by
  unfold holdOperand
  split
  · next amp base steps _ =>
    exact folded_along (I := fun _ st => Numbered st.2) steps [] ([], held) n
      (f := fun (done, held) step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, held) := holdAs readOf scope ended held (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, held) := holdAs readOf scope ended held hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
        | _ => (done ++ [step], held))
      (by
        rintro _ ⟨done, held⟩ step _ n
        dsimp only
        split
        · next bracket ks rest _ =>
          have offset := holdAs_numbered (scope := scope) (ended := ended) (as := readOf) n (.node "atom" ks)
          revert offset
          generalize holdAs readOf scope ended held (.node "atom" ks) = one
          obtain ⟨lo, held₁⟩ := one
          intro offset
          dsimp only
          split
          · next dots hi close _ =>
            have upper := holdAs_numbered (scope := scope) (ended := ended) (as := readOf) offset hi
            revert upper
            generalize holdAs readOf scope ended held₁ hi = two
            obtain ⟨up, held₂⟩ := two
            exact id
          · exact offset
        · exact n)
  · exact holdAs_numbered n a

/-- Any statement that moves a part names the values it holds by their order. -/
theorem partMove_numbered {s : Tree} (moves : partMove? scope s = some m) : Numbered m.held := by
  unfold partMove? at moves
  generalize endedOwners scope s = owners at moves
  cases owners with
  | nil => cases moves
  | cons owner owners =>
    cases moves
    exact folded_along (I := fun _ st => Numbered st.2) (rowExprs s) [] ([], []) Numbered.nil
      (f := fun (done, held) e =>
        let ops := operandsOf e
        let (ops', held) := (ops.drop (updateOperands s)).foldl (init := (ops.take (updateOperands s), held))
          fun (done, held) a =>
            let (a', held) := holdOperand scope (owner :: owners) held a
            (done ++ [a'], held)
        (done ++ [withOperands e ops'], held))
      fun _ st e _ n => folded_along (I := fun _ st => Numbered st.2) ((operandsOf e).drop (updateOperands s)) []
        ((operandsOf e).take (updateOperands s), st.2) n
        (f := fun (done, held) a =>
          let (a', held) := holdOperand scope (owner :: owners) held a
          (done ++ [a'], held))
        fun _ st a _ n => holdOperand_numbered n a

/-! ## The source's tree for an expression -/

theorem refill_written {is : Tree → Bool} : ∀ (ks ns : List Tree), ns.map m.written = ks.filter is →
    (∀ k ∈ ks, m.written k = k) → (refill is ks ns).map m.written = ks
  | [], ns, _, _ => by simp only [refill, List.map_nil]
  | k :: ks, [], _, same => by
    simp only [refill]
    exact map_same same
  | k :: ks, n :: ns, h, same => by
    simp only [refill]
    split
    · next hk =>
      rw [List.filter_cons, ite_eq_left hk, List.map_cons] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rw [List.map_cons, h1, refill_written ks ns h2 fun x hx => same x (List.mem_cons_of_mem _ hx)]
    · next hk =>
      rw [List.filter_cons, ite_eq_right hk] at h
      rw [List.map_cons, same k List.mem_cons_self,
        refill_written ks (n :: ns) h fun x hx => same x (List.mem_cons_of_mem _ hx)]

/-- The same where the first alone is replaced. -/
theorem refill_first {is : Tree → Bool} : ∀ (ks ns : List Tree), ns.map m.written = (ks.find? is).toList →
    (∀ k ∈ ks, m.written k = k) → (refill is ks ns).map m.written = ks
  | [], ns, _, _ => by simp only [refill, List.map_nil]
  | k :: ks, [], _, same => by
    simp only [refill]
    exact map_same same
  | k :: ks, n :: ns, h, same => by
    simp only [refill]
    split
    · next hk =>
      rw [List.find?_cons_of_pos hk, List.map_cons] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      cases ns with
      | nil =>
        have rest : refill is ks [] = ks := by cases ks <;> simp only [refill]
        rw [List.map_cons, h1, rest, map_same fun x hx => same x (List.mem_cons_of_mem _ hx)]
      | cons _ _ => cases h2
    · next hk =>
      rw [List.find?_cons_of_neg hk] at h
      rw [List.map_cons, same k List.mem_cons_self,
        refill_first ks (n :: ns) h fun x hx => same x (List.mem_cons_of_mem _ hx)]

/-- The productions that write a call's arguments. -/
def argLists : List String := ["atom_list", "fieldinit_list"]

theorem call_lists : (grammar.all fun pr => pr.name != "call" || decide (mostE argLists pr.rhs ≤ 1)) = true := by
  decide +kernel

theorem args_found {ck : List Tree} (d : Derived (.node "call" ck)) {k : Tree} (hk : k ∈ ck)
    (is : argLists.contains k.prod = true) :
    ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") = some k := by
  have same : ∀ x : Tree, (x.prod == "atom_list" || x.prod == "fieldinit_list") = argLists.contains x.prod := fun x => by
    simp only [argLists, List.contains_cons, List.contains_nil, Bool.or_false]
  cases h : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") with
  | none =>
    have := List.find?_eq_none.1 h k hk
    rw [same, is] at this
    exact absurd rfl this
  | some x =>
    have hx := List.find?_some h
    rw [same] at hx
    rw [one_kid (S := argLists) (by decide) call_lists d (List.mem_of_find?_eq_some h) hk hx is]

theorem fieldinit_parts {ks : List Tree} (h : Derived (.node "fieldinit" ks)) : ∃ n c a, ks = [.leaf n, .leaf c, .node "atom" a] ∧ satisfies n .ident = true := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.term .ident, .k ":", .r "atom"] :=
    DeliveryProof.rhs_of (n := "fieldinit") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨l, _, rfl, h1, t1⟩ := DeliveryProof.inv_seqCons shape
  obtain ⟨n, rfl, ident⟩ := DeliveryProof.inv_term h1
  obtain ⟨l, _, rfl, h2, t2⟩ := DeliveryProof.inv_seqCons t1
  obtain ⟨c, rfl, _⟩ := DeliveryProof.inv_term h2
  obtain ⟨_, _, rfl, h3, t3⟩ := DeliveryProof.inv_seqCons t2
  obtain ⟨a, rfl⟩ := ref_one h3
  cases DeliveryProof.inv_seqNil t3
  exact ⟨n, c, a, rfl, ident⟩

theorem fieldinit_shape {ks : List Tree} (h : Derived (.node "fieldinit" ks)) : ∃ n c a, ks = [.leaf n, c, a] := by
  obtain ⟨n, c, a, rfl, _⟩ := fieldinit_parts h
  exact ⟨n, .leaf c, .node "atom" a, rfl⟩

/-- The initializers a construction writes, with other atoms. -/
theorem inits_written (n : Numbered m.held) : ∀ (is ops : List Tree),
    (∀ i ∈ is, i.prod = "fieldinit" ∧ Each Derived i ∧ Each Fit i) →
    ops.map m.written = (is.filterMap fun f => match f.kids with
      | [.leaf n, _, a] => some (some n.text, a)
      | _ => (none : Option (Option String × Tree))).map (·.2) →
    ((is.zip ops).map fun (i, a) => Tree.node i.prod (i.kids.dropLast ++ [a])).map m.written = is
  | [], _, _, _ => rfl
  | i :: is, ops, all, h => by
    obtain ⟨hp, derived, fit⟩ := all i List.mem_cons_self
    obtain ⟨ks, rfl⟩ := node_of hp (by decide)
    obtain ⟨w, c, a, rfl⟩ := fieldinit_shape derived.self
    have here : (Tree.node "fieldinit" [.leaf w, c, a]).kids = [.leaf w, c, a] := rfl
    cases ops with
    | nil => simp [here] at h
    | cons o ops =>
      have h : m.written o :: ops.map m.written = a :: (is.filterMap fun f => match f.kids with
          | [.leaf n, _, a] => some (some n.text, a)
          | _ => (none : Option (Option String × Tree))).map (·.2) := by simpa [here] using! h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rw [List.zip_cons_cons, List.map_cons, List.map_cons,
        inits_written n is ops (fun i hi => all i (List.mem_cons_of_mem _ hi)) h2]
      have one : m.written (.node "fieldinit" [.leaf w, c, o]) = .node "fieldinit" [.leaf w, c, a] := by
        rw [written_node (by decide) (by decide)]
        simp only [List.map_cons, List.map_nil]
        rw [h1, written_leaf, written_fit n c (fit.kid (List.mem_cons_of_mem _ List.mem_cons_self))]
      exact congrArg (· :: is) one

/-- What the source's expressions are, for `withOperands`. -/
structure Written (e : Tree) : Prop where
  prod : e.prod = "expr"
  fit : Each Fit e
  call : ∀ ck, e.kids = [.node "call" ck] → Each Derived (.node "call" ck)
  atoms : ∀ a ∈ operandsOf e, a.prod = "atom"

theorem operand_fit {P : Tree → Prop} {e : Tree} (fit : Each P e) : ∀ a ∈ operandsOf e, Each P a := by
  intro a ha
  unfold operandsOf at ha
  split at ha
  · next x o b hk =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact fit.kid (by rw [hk]; exact List.mem_cons_self)
    · cases List.mem_singleton.1 ha
      exact (fit.kid (k := .node "infix_tail" [o, _]) (by rw [hk]; exact List.mem_cons_of_mem _ List.mem_cons_self)).kid
        (List.mem_cons_of_mem _ List.mem_cons_self)
  · next ak hk =>
    cases List.mem_singleton.1 ha
    exact fit.kid (by rw [hk]; exact List.mem_cons_self)
  · next row rest hk =>
    exact (fit.kid (k := .node "truth_apply" (row :: rest)) (by rw [hk]; exact List.mem_cons_self)).kid
      (List.mem_cons_of_mem _ (List.mem_filter.1 ha).1)
  · next ck hk =>
    have call : Each P (.node "call" ck) := fit.kid (by rw [hk]; exact List.mem_cons_self)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    unfold callArgs at hp
    split at hp
    · next as found =>
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      exact (call.kid (List.mem_of_find?_eq_some found)).kid (List.mem_filter.1 hb).1
    · next q fs _ found =>
      obtain ⟨i, hi, h⟩ := List.mem_filterMap.1 hp
      have init : Each P i := (call.kid (List.mem_of_find?_eq_some found)).kid (List.mem_filter.1 hi).1
      split at h
      · next hk =>
        cases h
        exact init.kid (by rw [hk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · cases h
    · cases hp
  · cases ha

theorem operands_written (n : Numbered m.held) {e : Tree} (W : Written e) {ops : List Tree}
    (h : ops.map m.written = operandsOf e) : m.written (withOperands e ops) = e := by
  obtain ⟨ks, rfl⟩ := node_of W.prod (by decide)
  have node : ∀ {l : List Tree}, l.map m.written = ks → m.written (.node "expr" l) = .node "expr" ks := fun e => by
    rw [written_node (by decide) (by decide), e]
  have fit : ∀ k ∈ ks, Each Fit k := fun k hk => W.fit.kid hk
  unfold withOperands
  refine node ?_
  split
  · next x op y a b hk =>
    have hk : ks = [x, .node "infix_tail" [op, y]] := hk
    subst hk
    have h : [m.written a, m.written b] = [x, y] := h
    cases h
    have tail := fit _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.map_cons, List.map_singleton, written_node (p := "infix_tail") (by decide) (by decide), List.map_cons,
      List.map_singleton, written_fit n op (tail.kid List.mem_cons_self)]
  · next ak a hk =>
    have hk : ks = [.node "atom" ak] := hk
    subst hk
    have h : [m.written a] = [.node "atom" ak] := h
    exact h
  · next row rest hk =>
    have hk : ks = [.node "truth_apply" (row :: rest)] := hk
    subst hk
    have h : _ = rest.filter (·.prod == "atom") := h
    have truth := fit _ List.mem_cons_self
    rw [List.map_singleton, written_node (p := "truth_apply") (by decide) (by decide), List.map_cons,
      written_fit n row (truth.kid List.mem_cons_self),
      refill_written rest _ h fun k hk => written_fit n k (truth.kid (List.mem_cons_of_mem _ hk))]
  · next ck hk =>
    have hk : ks = [.node "call" ck] := hk
    subst hk
    have h : _ = (callArgs ck).map (·.2) := h
    have derived := W.call ck rfl
    have call := fit _ List.mem_cons_self
    rw [List.map_singleton, written_node (p := "call") (by decide) (by decide), List.map_map]
    refine congrArg (fun l => [Tree.node "call" l]) (map_same fun k hk => ?_)
    have kf : Each Fit k := call.kid hk
    show m.written (if k.prod == "atom_list" then _ else if k.prod == "fieldinit_list" then _ else k) = k
    split
    · next is =>
      have found := args_found derived.self hk (by rw [eq_of_beq is]; decide)
      obtain ⟨as, rfl⟩ := node_of (eq_of_beq is) (by decide)
      have args : callArgs ck = (as.filter (·.prod == "atom")).map fun a => (none, a) := by
        unfold callArgs
        rw [found] <;> rfl
      rw [args, List.map_map] at h
      have h : _ = as.filter (·.prod == "atom") := h.trans (map_same fun _ _ => rfl)
      show m.written (.node "atom_list" (refill (·.prod == "atom") as _)) = _
      rw [written_node (by decide) (by decide), refill_written as _ h fun x hx => written_fit n x (kf.kid hx)]
    · split
      · next is =>
        have found := args_found derived.self hk (by rw [eq_of_beq is]; decide)
        obtain ⟨fs, rfl⟩ := node_of (eq_of_beq is) (by decide)
        have args : callArgs ck = (fs.filter (·.prod == "fieldinit")).filterMap fun f =>
            match f.kids with
            | [.leaf n, _, a] => some (some n.text, a)
            | _ => none := by
          unfold callArgs
          rw [found] <;> rfl
        rw [args] at h
        have inits := inits_written n (fs.filter (·.prod == "fieldinit")) _ (fun i hi => by
          obtain ⟨mem, is⟩ := List.mem_filter.1 hi
          exact ⟨eq_of_beq is, (derived.kid hk).kid mem, kf.kid mem⟩) h
        show m.written (.node "fieldinit_list" (refill (·.prod == "fieldinit") fs _)) = _
        rw [written_node (by decide) (by decide)]
        exact congrArg (Tree.node "fieldinit_list") (refill_written fs _ inits fun x hx => written_fit n x (kf.kid hx))
      · exact written_fit n k kf
  · exact map_same fun k hk => written_fit n k (fit k hk)

/-! ## The second row's statement -/

theorem partMove_restored {s : Tree} (e : partMove? scope s = some m) (all : ∀ e ∈ rowExprs s, Written e) :
    Numbered m.held ∧ ∃ es', m.stmt = .node s.prod (withRowExprs s es').kids ∧ es'.map m.written = rowExprs s ∧
      ∀ e' ∈ es', e'.prod = "expr" := by
  unfold partMove? at e
  generalize endedOwners scope s = ended at e
  cases ended with
  | nil => cases e
  | cons owner owners =>
    have e := Option.some.inj e
    have done := folded_along
      (I := fun pre (st : List Tree × List (String × Tree)) => Restored [] pre st ∧ ∀ e' ∈ st.1, e'.prod = "expr")
      (rowExprs s) [] ([], []) ⟨Restored.start Numbered.nil, fun _ h => by cases h⟩
      (f := fun (done, held) e =>
        let ops := operandsOf e
        let (ops', held) := (ops.drop (updateOperands s)).foldl (init := (ops.take (updateOperands s), held))
          fun (done, held) a =>
            let (a', held) := holdOperand scope (owner :: owners) held a
            (done ++ [a'], held)
        (done ++ [withOperands e ops'], held))
      fun pre st e he h => by
        obtain ⟨done, held⟩ := st
        have W := all e he
        have fits : ∀ a ∈ operandsOf e, Each Fit a := fun a ha => operand_fit W.fit a ha
        have inner := folded_along (I := Restored held) ((operandsOf e).drop (updateOperands s))
          ((operandsOf e).take (updateOperands s)) ((operandsOf e).take (updateOperands s), held)
          ⟨h.1.1, List.prefix_refl _, fun m _ n => written_all_fit n _ fun a ha => fits a (List.mem_of_mem_take ha)⟩
          (f := fun (done, held) a =>
            let (a', held) := holdOperand scope (owner :: owners) held a
            (done ++ [a'], held))
          fun pre st a ha h' => by
            obtain ⟨done, held⟩ := st
            have ha := List.mem_of_mem_drop ha
            obtain ⟨ak, rfl⟩ := node_of (W.atoms a ha) (by decide)
            exact h'.snoc (holdOperand_restores (scope := scope) (ended := owner :: owners) h'.1 (fits _ ha))
        rw [List.take_append_drop] at inner
        refine ⟨h.1.snoc (r := (_, _)) ⟨inner.1, inner.2.1, fun m le n => operands_written n W (inner.2.2 m le n)⟩,
          fun e' he' => ?_⟩
        rcases List.mem_append.1 he' with he' | he'
        · exact h.2 e' he'
        · rw [List.mem_singleton.1 he']
          exact W.prod
    rw [List.nil_append] at done
    subst e
    exact ⟨done.1.1, _, rfl, done.1.2.2 _ (List.prefix_refl _) done.1.1, done.2⟩

/-- The second row reads an operand that moves a part by a move of the binding
that holds its value. -/
theorem hold_moved {a : Tree} (moved : (movedPart? a).isSome = true) :
    ∃ z, holdOperand scope ended [] a = (moveOf z.1, [z]) ∧ z.2 = a := by
  have dies : outlives scope ended a ≠ true := by
    intro lives
    unfold movedPart? at moved
    split at moved
    · next w q x steps kids =>
      split at moved
      · exact absurd moved (by simp)
      · next some_ =>
        unfold outlives at lives
        dsimp only at lives
        split at lives
        · next eq =>
          rw [kids] at eq
          cases eq
        · next eq =>
          rw [kids] at eq
          cases eq
        · next eq =>
          rw [kids] at eq
          cases eq
          exact some_ rfl
        · cases lives
    · exact absurd moved (by simp)
  unfold holdOperand
  split
  · next kids =>
    simp [movedPart?, kids] at moved
  · unfold holdAs
    rw [ite_eq_right dies]
    exact ⟨(_, a), rfl, rfl⟩

/-- An expression of one atom that moves a part has the held binding's move in
its place. -/
theorem lone_operand {s e a : Tree} {move : PartMove} (moves : partMove? scope s = some move) (rows : rowExprs s = [e]) (only : operandsOf e = [a]) :
    ∃ z, move.held = [z] ∧ z.2 = a ∧ (movedPart? a).isSome = true ∧
      move.stmt = .node s.prod (withRowExprs s [withOperands e [moveOf z.1]]).kids := by
  obtain ⟨e', he, b, there, moved⟩ := partMove_moves moves
  rw [rows] at he
  obtain rfl := List.mem_singleton.1 he
  rw [only] at there
  obtain rfl := List.mem_singleton.1 there
  have count : updateOperands s = 0 := by
    unfold updateOperands
    split
    · next update =>
      have none_ : endedOwners scope s = [] := by
        simp [endedOwners, updateOperands, update, rows, only]
      unfold partMove? at moves
      rw [none_] at moves
      cases moves
    · rfl
  unfold partMove? at moves
  generalize endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    obtain ⟨z, hold, atom⟩ := hold_moved (scope := scope) (ended := owner :: owners) moved
    simp only [rows, List.foldl_cons, List.foldl_nil, only, count, List.drop_zero, List.take_zero, hold,
      List.nil_append, Option.some.injEq] at moves
    subst moves
    exact ⟨z, rfl, atom, moved, rfl⟩

/-- The expression that takes the place of another has its shape. -/
theorem expr_back {e' : Tree} {l : List Tree} (is : e'.prod = "expr") (h : m.written e' = .node "expr" l) :
    ∃ l', e' = .node "expr" l' ∧ l'.map m.written = l := by
  obtain ⟨l', rfl⟩ := node_of is (by decide)
  rw [written_node (by decide) (by decide)] at h
  injection h with _ h
  exact ⟨l', rfl, h⟩

theorem let_restored (n : Numbered m.held) {s : Tree} (is : s.prod = "let_stmt") (fit : Each Fit s)
    (derived : Derived s) {es' : List Tree} (h : es'.map m.written = rowExprs s) (prods : ∀ e' ∈ es', e'.prod = "expr")
    (apart : ∀ k ∈ s.kids, k.prod ≠ "place") : m.written (.node s.prod (withRowExprs s es').kids) = s := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  show m.written (.node "let_stmt" (ks.map _)) = _
  rw [written_node (by decide) (by decide), List.map_map]
  refine congrArg (Tree.node "let_stmt") (map_same fun k hk => ?_)
  have kf : Each Fit k := fit.kid hk
  have h : es'.map m.written = (ks.findSome? fun k =>
      if k.prod == "call" then some (Tree.node "expr" [k])
      else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
      else if k.prod == "place" && hasLeaf ks "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
      else none).toList := h
  -- The expression found is that of the one kid that can have it.
  have found : ∀ e, (ks.findSome? fun k =>
      if k.prod == "call" then some (Tree.node "expr" [k])
      else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
      else if k.prod == "place" && hasLeaf ks "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
      else none) = some e → letParts.contains k.prod = true →
      (if k.prod == "call" then some (Tree.node "expr" [k])
      else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
      else if k.prod == "place" && hasLeaf ks "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
      else none) = some e := fun e he part => by
    obtain ⟨k0, hk0, h0⟩ := List.exists_of_findSome?_eq_some he
    have part0 : letParts.contains k0.prod = true := by
      split at h0
      · next is => rw [eq_of_beq is]; decide
      · split at h0
        · next is =>
          have mem := List.contains_iff_mem.1 is
          exact List.contains_iff_mem.2 (by
            simp only [letRights, letParts, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
            rcases mem with e | e | e | e <;> simp [e])
        · split at h0
          · next is => rw [eq_of_beq (Bool.and_eq_true_iff.1 is).1]; decide
          · cases h0
    rw [one_kid (S := letParts) (by decide) let_parts derived hk hk0 part part0]
    exact h0
  show m.written (if k.prod == "call" then ((es'.flatMap Tree.kids).find? (·.prod == "call")).getD k
    else if letRights.contains k.prod then .node k.prod (refill (·.prod == "expr") k.kids es')
    else if k.prod == "place" then _ else k) = k
  split
  · next call =>
    have part : letParts.contains k.prod = true := by rw [eq_of_beq call]; decide
    cases es' with
    | nil => exact written_fit n k kf
    | cons e' es' =>
      cases hs : ks.findSome? fun k =>
          if k.prod == "call" then some (Tree.node "expr" [k])
          else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
          else if k.prod == "place" && hasLeaf ks "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
          else none with
      | none =>
        rw [hs] at h
        cases h
      | some e =>
        rw [hs] at h
        have here := found e hs part
        rw [ite_eq_left call] at here
        cases here
        obtain ⟨h1, h2⟩ := List.cons.inj h
        obtain ⟨l', rfl, hl⟩ := expr_back (prods e' List.mem_cons_self) h1
        match l', hl with
        | [], hl => cases hl
        | c :: l', hl =>
          have e : m.written c = k := (List.cons.inj hl).1
          have none1 : l' = [] := List.map_eq_nil_iff.1 (List.cons.inj hl).2
          have none2 : es' = [] := List.map_eq_nil_iff.1 h2
          subst none1 none2
          show m.written (([c].find? (·.prod == "call")).getD k) = k
          cases is : c.prod == "call" with
          | true =>
            rw [List.find?_cons_of_pos (p := fun x : Tree => x.prod == "call") is]
            exact e
          | false =>
            rw [List.find?_cons_of_neg (p := fun x : Tree => x.prod == "call") (by rw [is]; decide)]
            exact written_fit n k kf
  · next call =>
    split
    · next right =>
      have part : letParts.contains k.prod = true := by
        have mem := List.contains_iff_mem.1 right
        exact List.contains_iff_mem.2 (by
          simp only [letRights, letParts, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
          rcases mem with e | e | e | e <;> simp [e])
      obtain ⟨kk, hkk⟩ : ∃ l, k = .node k.prod l := by
        cases k with
        | leaf _ => exact absurd (show letRights.contains "" = true from right) (by decide)
        | node p l => exact ⟨l, rfl⟩
      have same : ∀ x ∈ k.kids, m.written x = x := fun x hx => written_fit n x (kf.kid hx)
      have inner : (refill (·.prod == "expr") k.kids es').map m.written = k.kids := by
        cases es' with
        | nil =>
          have rest : refill (·.prod == "expr") k.kids [] = k.kids := by cases k.kids <;> simp only [refill]
          rw [rest, map_same same]
        | cons e' es' =>
          cases hs : ks.findSome? fun k =>
              if k.prod == "call" then some (Tree.node "expr" [k])
              else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
              else if k.prod == "place" && hasLeaf ks "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
              else none with
          | none =>
            rw [hs] at h
            cases h
          | some e =>
            rw [hs] at h
            have here := found e hs part
            rw [ite_eq_right call, ite_eq_left right] at here
            exact refill_first _ _ (by rw [here]; exact h) same
      have names : k.prod ≠ "atom" ∧ k.prod ≠ "callee" := by
        have mem := List.contains_iff_mem.1 right
        simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with e | e | e | e <;> (rw [e]; decide)
      rw [written_node names.1 names.2, inner]
      rw [hkk] <;> rfl
    · split
      · next is => exact absurd (eq_of_beq is) (apart k hk)
      · exact written_fit n k kf

/-- The source's tree for the statement the second row carries out is the
statement, where it moves no place by a destructuring. -/
theorem restored {s : Tree} (e : partMove? scope s = some m) (all : ∀ e ∈ rowExprs s, Written e) (fit : Each Fit s)
    (derived : Derived s) (apart : s.prod = "let_stmt" → ∀ k ∈ s.kids, k.prod ≠ "place") :
    Numbered m.held ∧ m.stmt.prod = s.prod ∧ m.written m.stmt = s := by
  obtain ⟨n, es', stmt, h, prods⟩ := partMove_restored e all
  refine ⟨n, by rw [stmt]; rfl, ?_⟩
  rw [stmt]
  obtain ⟨e0, he0, _⟩ := partMove_moves e
  have same : ∀ k ∈ s.kids, m.written k = k := fun k hk => written_fit n k (fit.kid hk)
  have found : s.prod ≠ "atom" → s.prod ≠ "callee" → (∃ l, s = .node s.prod l) →
      (withRowExprs s es').kids.map m.written = s.kids → m.written (.node s.prod (withRowExprs s es').kids) = s :=
    fun a c ⟨l, hl⟩ h => by
      rw [written_node a c, h]
      rw [hl] <;> rfl
  have first : withRowExprs s es' = .node s.prod (refill (·.prod == "expr") s.kids es') →
      rowExprs s = (s.kids.find? (·.prod == "expr")).toList → (withRowExprs s es').kids.map m.written = s.kids :=
    fun w r => by
      rw [w]
      exact refill_first s.kids es' (h.trans r) same
  by_cases isLet : s.prod = "let_stmt"
  · exact let_restored n isLet fit derived h prods (apart isLet)
  by_cases isExpr : s.prod = "expr_stmt"
  · obtain ⟨ks, rfl⟩ := node_of isExpr (by decide)
    refine found (show "expr_stmt" ≠ "atom" by decide) (show "expr_stmt" ≠ "callee" by decide) ⟨ks, rfl⟩ ?_
    show (refill (fun _ => true) ks (es'.flatMap Tree.kids)).map m.written = ks
    have h : es'.map m.written = (ks.head?.map fun c => Tree.node "expr" [c]).toList := h
    cases ks with
    | nil => simp only [refill, List.map_nil]
    | cons c l =>
      match es', h, prods with
      | [], h, _ => cases h
      | [e'], h, prods =>
        obtain ⟨l', rfl, hl⟩ := expr_back (prods e' List.mem_cons_self) (List.cons.inj h).1
        match l', hl with
        | [], hl => cases hl
        | [c'], hl =>
          show (refill (fun _ => true) (c :: l) [c']).map m.written = c :: l
          simp only [refill, ite_true]
          rw [List.map_cons, (List.cons.inj hl).1, map_same fun x hx => same x (List.mem_cons_of_mem _ hx)]
        | _ :: _ :: _, hl => cases hl
      | _ :: _ :: _, h, _ => exact absurd (List.cons.inj h).2 (by simp)
  · have others : s.prod ∈ ["return_stmt", "set_stmt", "give_stmt", "if_stmt", "match_stmt", "value_if"] := by
      unfold rowExprs at he0
      split at he0
      all_goals first
        | (next is => rw [is]; decide)
        | cases he0
        | contradiction
    have node : ∃ l, s = .node s.prod l := by
      cases s with
      | leaf _ =>
        have others : "" ∈ ["return_stmt", "set_stmt", "give_stmt", "if_stmt", "match_stmt", "value_if"] := others
        exact absurd others (by decide)
      | node p l => exact ⟨l, rfl⟩
    have refills : withRowExprs s es' = .node s.prod (refill (·.prod == "expr") s.kids es') := by
      unfold withRowExprs
      split
      · next is => exact absurd is isExpr
      · next is => exact absurd is isLet
      · rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at others
    rcases others with is | is | is | is | is | is
    · refine found (by rw [is]; decide) (by rw [is]; decide) node ?_
      have r : rowExprs s = s.kids.filter (·.prod == "expr") := by unfold rowExprs; rw [is] <;> rfl
      rw [refills]
      exact refill_written s.kids es' (h.trans r) same
    all_goals
      exact found (by rw [is]; decide) (by rw [is]; decide) node
        (first refills (by unfold rowExprs; rw [is] <;> rfl))

end Kernel.DescribeProof.RootTypes
