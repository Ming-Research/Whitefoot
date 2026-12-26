import Whitefoot.OwnProofs.ExitWholeNames
import Whitefoot.OwnProofs.ExitLabels

/-!
# What the program's form says of an atomic statement's binding (#1584)

The binding of an atomic statement is a reference variable the begin alone
binds, no parameter and no machine name (`Body.atomicsFormed`,
`namesFormed`), and no node where a statement is open begins one, returns or
transfers (`Body.atomicsClosed`). A node's events but the last end no step
(`nodeFormed`), so only the last can begin, end, return or transfer.
-/

namespace Kernel
namespace Guards

variable {Ty : Type} [DecidableEq Ty]

/-! ## The binders of a body -/

omit [DecidableEq Ty] in
theorem mem_atomicBinders {b : Body Ty} {x : String} (hx : x ∈ b.atomicBinders) :
    ∃ node ∈ b.nodes, ∃ (h : RPlace Ty) (g : List (RPlace Ty)), Ev.atomicBegin x h g ∈ node.evs := by
  unfold Body.atomicBinders at hx
  obtain ⟨node, hn, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨e, he, hxe⟩ := List.mem_filterMap.mp hx
  cases e with
  | atomicBegin y h g =>
    have hy : y = x := Option.some.inj hxe
    subst hy
    exact ⟨node, hn, h, g, he⟩
  | _ => simp at hxe

/-- A binder is a reference variable of its body. -/
theorem binder_ref {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty} {x : String}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b) (hx : x ∈ b.atomicBinders) :
    ∃ t, b.decl? x = some (t, BindMode.ref) := by
  obtain ⟨node, hn, h, g, he⟩ := mem_atomicBinders hx
  have hty := (callsTyped_at ht hb hn he).1
  rcases hd : b.decl? x with _ | ⟨t, mode⟩
  · simp [evTyped, hd] at hty
  · refine ⟨t, ?_⟩
    cases mode <;> first | rfl | (simp [evTyped, hd] at hty)

omit [DecidableEq Ty] in
theorem not_own_of_ref {b : Body Ty} {x : String} {t : Ty} (hd : b.decl? x = some (t, BindMode.ref)) :
    b.isOwn x = false := by
  simp [Body.isOwn, hd]

omit [DecidableEq Ty] in
/-- A binder is no machine name. -/
theorem binder_not_machine {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty} {x : String}
    (hn : namesFormed prog = true) (hb : prog[fn]? = some b) (hx : x ∈ b.atomicBinders) :
    machineName x = false := by
  obtain ⟨node, hnd, h, g, he⟩ := mem_atomicBinders hx
  have hbm : b ∈ prog := List.mem_of_getElem? hb
  unfold namesFormed at hn
  have h1 := List.all_eq_true.mp hn b hbm
  have h2 := (Bool.and_eq_true_iff.mp h1).2
  have := List.all_eq_true.mp h2 x
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨node, hnd, List.mem_flatMap.mpr ⟨_, he, by simp [Ev.names]⟩⟩))
  simpa using this

theorem atomicsFormed_of_form {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn : Nat} {b : Body Ty} (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b) :
    b.atomicsFormed = true := by
  simp only [programFormed, Bool.and_eq_true] at hf
  exact List.all_eq_true.mp hf.2.2.1 b (List.mem_of_getElem? hb)

omit [DecidableEq Ty] in
/-- A read or a claim of a cell's word is its node's first event. -/
theorem decide_first {b : Body Ty} (fm : b.atomicsFormed = true) {j : Nat} {node : Node Ty}
    (atNode : b.nodes[j]? = some node) {pre post : List (Ev Ty)} {h : RPlace Ty} {claim : Bool}
    (split : node.evs = pre ++ .decide h claim :: post) : pre = [] := by
  unfold Body.atomicsFormed at fm
  simp only [Bool.and_eq_true] at fm
  have all := List.all_eq_true.mp fm.2 j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atNode).1)
  simp only [atNode, Bool.and_eq_true] at all
  cases pre with
  | nil => rfl
  | cons e rest =>
    have first := all.1
    rw [split] at first
    split at first
    · rename_i one
      simp at one
    · simp [Ev.decides] at first

omit [DecidableEq Ty] in
/-- A binder is no parameter. -/
theorem binder_not_param {b : Body Ty} (fm : b.atomicsFormed = true) {x : String}
    (hx : x ∈ b.atomicBinders) : ∀ (i : Nat) (t : Ty) (m : BindMode), b.params[i]? ≠ some (x, t, m) := by
  simp only [Body.atomicsFormed, Bool.and_eq_true] at fm
  have h := List.all_eq_true.mp fm.1.1.1.2 x hx
  intro i t m hi
  have hany : (b.params.any (·.1 == x)) = true :=
    List.any_eq_true.mpr ⟨(x, t, m), List.mem_of_getElem? hi, by simp⟩
  simp [hany] at h

omit [DecidableEq Ty] in
/-- No reference variable an event binds is a binder. -/
theorem binder_not_boundRef {b : Body Ty} (fm : b.atomicsFormed = true) {node : Node Ty}
    (hn : node ∈ b.nodes) {e : Ev Ty} (he : e ∈ node.evs) {x : String} (hx : x ∈ e.boundRefs) :
    x ∉ b.atomicBinders := by
  simp only [Body.atomicsFormed, Bool.and_eq_true] at fm
  have n := List.all_eq_true.mp fm.1.1.2 node hn
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp n e he)).2
  simpa using List.all_eq_true.mp check x hx

/-! ## What a formed node says -/

theorem steps_of_formed {c : Ctx Ty} {st : AState Ty} {evs : List (Ev Ty)}
    (hf : nodeFormed c st evs = true) : ∀ e ∈ evs.dropLast, e.endsStep = false := by
  unfold nodeFormed at hf
  simp only [Bool.and_eq_true, and_assoc] at hf
  intro e he
  simpa using List.all_eq_true.mp hf.1 e he

theorem own_of_formed {c : Ctx Ty} {st : AState Ty} {evs : List (Ev Ty)}
    (hf : nodeFormed c st evs = true) : ∀ e ∈ evs, ∀ x ∈ e.valueWrites, c.body.isOwn x = true := by
  unfold nodeFormed at hf
  simp only [Bool.and_eq_true, and_assoc] at hf
  intro e he x hx
  exact List.all_eq_true.mp (List.all_eq_true.mp hf.2.2.2.2.2.2.2.1 e he) x hx

/-- A name an event writes whole is not a binder, unless the event is the
statement's begin. -/
theorem wholeName_binder {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty}
    {node : Node Ty} {e : Ev Ty} {x : String}
    (fm : b.atomicsFormed = true) (hnames : namesFormed prog = true) (ht : callsTyped tc prog = true)
    (hb : prog[fn]? = some b) (own : ∀ z ∈ e.valueWrites, b.isOwn z = true)
    (hn : node ∈ b.nodes) (he : e ∈ node.evs) (hx : x ∈ b.atomicBinders)
    (w : WholeNames.Ev.WholeName b e x) : ∃ h g, e = Ev.atomicBegin x h g := by
  rcases w with hv | hr | ⟨h, g, heq⟩ | hm | ⟨f, n, i, t, m, _, hp⟩
  · obtain ⟨t, hd⟩ := binder_ref ht hb hx
    have := own x hv
    simp [not_own_of_ref hd] at this
  · exact (binder_not_boundRef fm hn he hr hx).elim
  · exact ⟨h, g, heq⟩
  · rw [binder_not_machine hnames hb hx] at hm
    cases hm
  · exact (binder_not_param fm hx i t m hp).elim

/-! ## Where a statement is open -/

/-- An event that begins no statement, transfers nor returns. -/
abbrev Quiet (e : Ev Ty) : Prop :=
  (∀ y (h : RPlace Ty) (g : List (RPlace Ty)), e ≠ Ev.atomicBegin y h g) ∧
    (∀ f n, e ≠ Ev.transfer f n) ∧ ∀ s r, e ≠ Ev.ret s r

omit [DecidableEq Ty] in
theorem quiet_of_not_ends {e : Ev Ty} (h : e.endsStep = false) : Quiet e := by
  refine ⟨fun y hh g he => ?_, fun f n he => ?_, fun s r he => ?_⟩ <;> subst he <;>
    simp [Ev.endsStep] at h

omit [DecidableEq Ty] in
theorem plain_of_not_ends {e : Ev Ty} (h : e.endsStep = false) :
    (∀ x (hh : RPlace Ty) (g : List (RPlace Ty)), e ≠ Ev.atomicBegin x hh g) ∧
      ∀ x, e ≠ Ev.atomicEnd x := by
  refine ⟨fun x hh g he => ?_, fun x he => ?_⟩ <;> subst he <;> simp [Ev.endsStep] at h

omit [DecidableEq Ty] in
theorem quiet_of_open {x : String} {e : Ev Ty} {out : Option String}
    (h : Ev.openAfter (some x) e = some out) : Quiet e := by
  refine ⟨fun y hh g he => ?_, fun f n he => ?_, fun s r he => ?_⟩ <;> subst he <;>
    simp [Ev.openAfter] at h

theorem split_last {α : Type} : ∀ (l : List α), l = [] ∨ ∃ (pre : List α) (a : α), l = pre ++ [a]
  | [] => Or.inl rfl
  | x :: xs => by
    rcases split_last xs with rfl | ⟨pre, a, rfl⟩
    · exact Or.inr ⟨[], x, rfl⟩
    · exact Or.inr ⟨x :: pre, a, rfl⟩

theorem dropLast_snoc {α : Type} (pre : List α) (a : α) : (pre ++ [a]).dropLast = pre := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact congrArg (List.cons x) ih

omit [DecidableEq Ty] in
theorem last_of_fold : ∀ (pre : List (Ev Ty)) (l : Ev Ty) (o out : Option String),
    (∀ e ∈ pre, (∀ x (hh : RPlace Ty) (g : List (RPlace Ty)), e ≠ Ev.atomicBegin x hh g) ∧
      ∀ x, e ≠ Ev.atomicEnd x) →
    (pre ++ [l]).foldlM (fun o e => Ev.openAfter o e) o = some out → Ev.openAfter o l = some out
  | [], l, o, out, _, h => by simpa [List.foldlM] using h
  | e :: pre, l, o, out, hp, h => by
    simp only [List.cons_append, List.foldlM] at h
    cases he : Ev.openAfter o e with
    | none => simp [he] at h
    | some o' =>
      rw [he] at h
      have h' : (pre ++ [l]).foldlM (fun o e => Ev.openAfter o e) o' = some out := by simpa using h
      have h1 := Ev.openAfter_plain (hp e List.mem_cons_self).1 (hp e List.mem_cons_self).2 he
      rw [h1] at h'
      exact last_of_fold pre l o out (fun e' he' => hp e' (List.mem_cons_of_mem _ he')) h'

omit [DecidableEq Ty] in
/-- Where a statement is open on entry to a node, no event of the node
begins one, transfers or returns. -/
theorem open_node {node : Node Ty} {x : String} {out : Option String}
    (steps : ∀ e ∈ node.evs.dropLast, e.endsStep = false)
    (h : node.openAfter (some x) = some out) : ∀ e ∈ node.evs, Quiet e := by
  intro e he
  unfold Node.openAfter at h
  rcases split_last node.evs with hnil | ⟨pre, l, hl⟩
  · rw [hnil] at he
    simp at he
  · rw [hl] at he h steps
    rw [dropLast_snoc] at steps
    have hlast := last_of_fold pre l (some x) out (fun e' he' => plain_of_not_ends (steps e' he')) h
    rcases List.mem_append.mp he with hpre | hmem
    · exact quiet_of_not_ends (steps e hpre)
    · have : e = l := List.mem_singleton.mp hmem
      subst this
      exact quiet_of_open hlast

/-- A node a label names as open is formed, so its events neither begin,
transfer nor return. -/
theorem open_label {b : Body Ty} {j : Nat} {node : Node Ty} {x : String}
    (closed : b.atomicsClosed = true) (atNode : b.nodes[j]? = some node)
    (label : (b.opensOnEntry[j]?).bind id = some (some x))
    {c : Ctx Ty} {st : AState Ty} (hf : nodeFormed c st node.evs = true) :
    ∀ e ∈ node.evs, Quiet e := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atNode
  have check := List.all_eq_true.mp closed j (List.mem_range.mpr lt)
  simp only [label, atNode, Option.bind_some] at check
  cases ho : node.openAfter (some x) with
  | none => simp [ho] at check
  | some out => exact open_node (steps_of_formed hf) ho

omit [DecidableEq Ty] in
/-- The label a node leaves is what its last event leaves, where the events before
it end no step. -/
theorem openAfter_last {node : Node Ty} {o out : Option String} {e : Ev Ty}
    (steps : ∀ e ∈ node.evs.dropLast, e.endsStep = false) (hl : node.evs.getLast? = some e)
    (h : node.openAfter o = some out) : Ev.openAfter o e = some out := by
  unfold Node.openAfter at h
  rcases split_last node.evs with hnil | ⟨pre, l, hl'⟩
  · rw [hnil] at hl
    simp at hl
  · rw [hl'] at hl h steps
    rw [dropLast_snoc] at steps
    have hle : l = e := by simpa using hl
    subst hle
    exact last_of_fold pre l o out (fun e' he' => plain_of_not_ends (steps e' he')) h

end Guards
end Kernel
