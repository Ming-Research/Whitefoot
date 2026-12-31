module

public import Whitefoot.OwnProofs.ExitStacks

/-!
# The open statement a node's label names (#1584)

`Body.opensOnEntry` labels each node of a body with the atomic statement open
on entry to it, by one forward pass: node `0` is closed, and each later node
takes the first available output of its forward predecessors
(`Body.label_eq`). `Body.atomicsClosed` makes every labelled predecessor agree,
so a successor of a labelled node is labelled with the node's output
(`Body.label_forward`), which `Body.openAfter_backedge` states of a backedge.

A node none of whose events begins or ends a statement leaves the label as it
is (`Node.openAfter_plain`); a node whose one event begins a statement opens
it where none is open (`Node.openAfter_begin`); a node whose one event ends a
statement closes the open one, which it names (`Node.openAfter_end`).
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-! ## The labels one forward pass gives -/

/-- The output of node `i`'s label through its events: the open statement
after the node, where its label is available. -/
def Body.predOut (b : Body Ty) (i : Nat) : Option (Option String) :=
  ((b.opensOnEntry[i]?).bind id).bind fun o => (b.nodes[i]?).bind (·.openAfter o)

/-- The label of node `j` the forward pass gives, from the labels `acc` of the
nodes before it. -/
def Body.labelInto (b : Body Ty) (acc : List (Option (Option String))) (j : Nat) :
    Option (Option String) :=
  if j == 0 then some none
  else ((preds b j).filterMap fun i =>
    ((acc[i]?).bind id).bind fun o => (b.nodes[i]?).bind (·.openAfter o)).head?

/-- One step of the forward pass. -/
def Body.labelStep (b : Body Ty) (acc : List (Option (Option String))) (j : Nat) :
    List (Option (Option String)) :=
  acc ++ [b.labelInto acc j]

omit [DecidableEq Ty] in
theorem Body.opensOnEntry_eq (b : Body Ty) :
    b.opensOnEntry = (List.range b.nodes.length).foldl b.labelStep [] := rfl

omit [DecidableEq Ty] in
theorem Body.labelsUpTo_length (b : Body Ty) (n : Nat) :
    ((List.range n).foldl b.labelStep []).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Body.labelStep, List.length_append, ih, List.length_singleton]

omit [DecidableEq Ty] in
theorem Body.labelsUpTo_getElem? (b : Body Ty) (n : Nat) :
    ∀ i, i < n → ((List.range n).foldl b.labelStep [])[i]? =
      some (b.labelInto ((List.range i).foldl b.labelStep []) i) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hin : i < n
    · have hlen : i < ((List.range n).foldl b.labelStep []).length := by
        rw [Body.labelsUpTo_length]
        exact hin
      show (((List.range n).foldl b.labelStep []) ++ [b.labelInto ((List.range n).foldl b.labelStep []) n])[i]? = _
      rw [List.getElem?_append_left hlen]
      exact ih i hin
    · have hieq : i = n := by omega
      rw [hieq]
      show (((List.range n).foldl b.labelStep []) ++ [b.labelInto ((List.range n).foldl b.labelStep []) n])[n]? = _
      rw [List.getElem?_append_right (by simp [Body.labelsUpTo_length])]
      simp [Body.labelsUpTo_length]

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    have h1 : f a = g a := h a List.mem_cons_self
    have h2 := filterMap_congr_mem l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.filterMap_cons, h1, h2]

omit [DecidableEq Ty] in
/-- The label of node `j`, in terms of the labels of the nodes before it and
their outputs. -/
theorem Body.label_eq (b : Body Ty) {j : Nat} (hj : j < b.nodes.length) :
    (b.opensOnEntry[j]?).bind id =
      if j == 0 then some none else ((preds b j).filterMap b.predOut).head? := by
  have h1 : b.opensOnEntry[j]? =
      some (b.labelInto ((List.range j).foldl b.labelStep []) j) := by
    rw [Body.opensOnEntry_eq]
    exact Body.labelsUpTo_getElem? b _ _ hj
  have hacc : ∀ i, i < j → ((List.range j).foldl b.labelStep [])[i]? = b.opensOnEntry[i]? := by
    intro i hi
    rw [Body.labelsUpTo_getElem? b j i hi, Body.opensOnEntry_eq,
      Body.labelsUpTo_getElem? b b.nodes.length i (by omega)]
  rw [h1]
  simp only [Option.bind_some, id_eq]
  unfold Body.labelInto
  by_cases hc : (j == 0) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]
    congr 1
    apply filterMap_congr_mem
    intro i hi
    have hlt : i < j := List.mem_range.mp (List.mem_filter.mp hi).1
    simp only [Body.predOut, hacc i hlt]

omit [DecidableEq Ty] in
/-- Node `0` is closed on entry. -/
theorem Body.label_zero (b : Body Ty) (h : 0 < b.nodes.length) :
    (b.opensOnEntry[0]?).bind id = some none := by
  rw [Body.label_eq b h]
  simp

omit [DecidableEq Ty] in
/-- A successor of a labelled node is labelled with the node's output. -/
theorem Body.label_forward {b : Body Ty} {j k : Nat} {node : Node Ty} {o : Option String}
    (closed : b.atomicsClosed = true) (formed : b.edgesFormed = true)
    (atNode : b.nodes[j]? = some node) (label : (b.opensOnEntry[j]?).bind id = some o)
    (succ : node.succ.contains k = true) :
    ∃ out, node.openAfter o = some out ∧ (b.opensOnEntry[k]?).bind id = some out := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atNode
  have fm := List.all_eq_true.mp formed j (List.mem_range.mpr lt)
  simp only [atNode] at fm
  have fm1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fm).1).1
  have hkm : k ∈ node.succ := List.contains_iff_mem.mp succ
  have hk := List.all_eq_true.mp fm1 k hkm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hjk, hkn⟩ := hk
  have check := List.all_eq_true.mp closed j (List.mem_range.mpr lt)
  simp only [label, atNode, Option.bind_some] at check
  cases ho : node.openAfter o with
  | none => simp [ho] at check
  | some out =>
    refine ⟨out, rfl, ?_⟩
    have hjmem : j ∈ preds b k :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hjk, by simp [atNode, hkm]⟩
    have hfj : b.predOut j = some out := by
      simp only [Body.predOut, label, atNode, Option.bind_some, ho]
    have hk0 : ¬ (k == 0) = true := by
      intro h
      have := beq_iff_eq.mp h
      omega
    have hlab := Body.label_eq b hkn
    rw [ite_eq_right hk0] at hlab
    obtain ⟨v, hv⟩ : ∃ v, ((preds b k).filterMap b.predOut).head? = some v := by
      cases hL : (preds b k).filterMap b.predOut with
      | nil =>
        exfalso
        have hm : out ∈ (preds b k).filterMap b.predOut := List.mem_filterMap.mpr ⟨j, hjmem, hfj⟩
        rw [hL] at hm
        simp at hm
      | cons v rest => exact ⟨v, rfl⟩
    rw [hv] at hlab
    have hnk : b.nodes[k]? = some b.nodes[k] := List.getElem?_eq_getElem hkn
    have checkk := List.all_eq_true.mp closed k (List.mem_range.mpr hkn)
    simp only [hlab, hnk, Option.bind_some] at checkk
    cases hov : (b.nodes[k]).openAfter v with
    | none => simp [hov] at checkk
    | some outk =>
      simp only [hov, Bool.and_eq_true] at checkk
      have hall := List.all_eq_true.mp checkk.1 j hjmem
      have hvo : out = v := by
        first
          | (simp only [label, atNode, Option.bind_some, ho, Option.isNone_some, Bool.false_or,
              beq_iff_eq, Option.some.injEq] at hall
             exact hall)
          | simpa [label, atNode, ho] using hall
      rw [hlab, hvo]

/-! ## What the events of a node do to the label -/

omit [DecidableEq Ty] in
theorem Ev.openAfter_plain {e : Ev Ty} {o o' : Option String}
    (hb : ∀ x h g, e ≠ Ev.atomicBegin x h g) (he : ∀ x, e ≠ Ev.atomicEnd x)
    (h : Ev.openAfter o e = some o') : o' = o := by
  cases e
  case atomicBegin => exact absurd rfl (hb _ _ _)
  case atomicEnd => exact absurd rfl (he _)
  case ret =>
    cases o with
    | none => exact (Option.some.inj h).symm
    | some => cases h
  case call _ _ _ _ tail =>
    cases tail
    · exact (Option.some.inj h).symm
    · cases o with
      | none => exact (Option.some.inj h).symm
      | some => cases h
  all_goals exact (Option.some.inj h).symm

omit [DecidableEq Ty] in
theorem foldlM_openAfter_plain : ∀ (es : List (Ev Ty)) (o out : Option String),
    (∀ e ∈ es, (∀ x h g, e ≠ Ev.atomicBegin x h g) ∧ ∀ x, e ≠ Ev.atomicEnd x) →
    es.foldlM (fun o e => Ev.openAfter o e) o = some out → out = o
  | [], o, out, _, h => by
    simp only [List.foldlM] at h
    exact (Option.some.inj h).symm
  | e :: es, o, out, hp, h => by
    simp only [List.foldlM] at h
    cases he : Ev.openAfter o e with
    | none => simp [he] at h
    | some o' =>
      rw [he] at h
      have h' : es.foldlM (fun o e => Ev.openAfter o e) o' = some out := by simpa using h
      have h1 := Ev.openAfter_plain (hp e List.mem_cons_self).1 (hp e List.mem_cons_self).2 he
      have h2 := foldlM_openAfter_plain es o' out (fun e' he' => hp e' (List.mem_cons_of_mem _ he')) h'
      rw [h2, h1]

omit [DecidableEq Ty] in
/-- A node with no event that begins or ends a statement leaves the open
statement as it was. -/
theorem Node.openAfter_plain {node : Node Ty} {o out : Option String}
    (hb : ∀ e ∈ node.evs, ∀ x h g, e ≠ Ev.atomicBegin x h g)
    (he : ∀ e ∈ node.evs, ∀ x, e ≠ Ev.atomicEnd x)
    (h : node.openAfter o = some out) : out = o := by
  unfold Node.openAfter at h
  exact foldlM_openAfter_plain node.evs o out (fun e hm => ⟨hb e hm, he e hm⟩) h

omit [DecidableEq Ty] in
/-- A node whose one event begins a statement opens it where none is open. -/
theorem Node.openAfter_begin {node : Node Ty} {o out : Option String} {x : String}
    {h : RPlace Ty} {g : AtomicHead Ty}
    (hev : node.evs = [Ev.atomicBegin x h g]) (hout : node.openAfter o = some out) :
    o = none ∧ out = some x := by
  have e1 : node.openAfter o = Ev.openAfter o (Ev.atomicBegin x h g) := by
    simp [Node.openAfter, hev, List.foldlM]
  rw [e1] at hout
  simp only [Ev.openAfter] at hout
  by_cases hn : o.isNone = true
  · rw [ite_eq_left hn] at hout
    refine ⟨?_, (Option.some.inj hout).symm⟩
    cases o with
    | none => rfl
    | some _ => simp at hn
  · rw [ite_eq_right hn] at hout
    cases hout

omit [DecidableEq Ty] in
/-- A node whose one event ends a statement closes the open one, which the
event names. -/
theorem Node.openAfter_end {node : Node Ty} {o out : Option String} {x : String}
    (hev : node.evs = [Ev.atomicEnd x]) (hout : node.openAfter o = some out) :
    o = some x ∧ out = none := by
  have e1 : node.openAfter o = Ev.openAfter o (Ev.atomicEnd x : Ev Ty) := by
    simp [Node.openAfter, hev, List.foldlM]
  rw [e1] at hout
  simp only [Ev.openAfter] at hout
  by_cases hn : (o == some x) = true
  · rw [ite_eq_left hn] at hout
    exact ⟨beq_iff_eq.mp hn, (Option.some.inj hout).symm⟩
  · rw [ite_eq_right hn] at hout
    cases hout

end Kernel
