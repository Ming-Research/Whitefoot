module

public import Whitefoot.TypeProof.ArgumentBindings

/-! # Building the function node at a checked occurrence

The qualifier identifies an interface introduction or a binding. Only
the trailing list can instantiate a function. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (BoundUnit DeclRef Site TyW WTok)
variable {u : BoundUnit} {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path}
  {qualifier items : List TyW} {xs : List Argument}

/-- A complete entry and a nested token use the same selection rules,
but only the latter carries a raw ordinal. -/
inductive CallableAt (sc : NameScope) :
    Point → Site → Modules.Path → List TyW → List TyW → Prop where
  | entry (e : Modules.BindEntry) : e ∈ sc.d.entries →
      CallableAt sc none e.site e.fn e.qualifier e.targs
  | raw {pt s qs q qualifier items} : RawFunction sc pt s qs q qualifier items →
      CallableAt sc pt s q qualifier items

theorem CallableAt.unqualified (atFn : CallableAt sc pt s q qualifier items) (empty : qualifier = []) :
    MemberOccurrence sc.d pt s q := by
  cases atFn with
  | entry e mem => exact .inl ⟨rfl, e, mem, empty, rfl, rfl⟩
  | raw raw =>
    rw [empty] at raw
    exact MemberOccurrence.raw raw

/-- This is the member case of the local induction hypothesis. Its input
is the declared dependency, including when the target lookup failed. -/
def MemberResults (sc : NameScope) : Prop :=
  ∀ pt s q r b j, MemberOccurrence sc.d pt s q → DeclaredMember sc pt s q r b j →
    ∃ src zs i, scopeOf sc r b = some src ∧ Supplied src zs ∧ bindingInterface sc r b = some i

theorem Checked.selected (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (members : MemberResults sc) (atFn : CallableAt sc pt s q qualifier items) :
    Selected sc q pt s qualifier items := by
  have checked : Selected sc q pt s qualifier items ∨ MissingTable sc q pt s qualifier := by
    cases atFn with
    | entry e mem => exact entry_selection h.reports h.ok h.names mem
    | raw raw => exact raw_selection h.reports h.ok h.names raw
  rcases checked with selected | missing
  · exact selected
  obtain ⟨empty, r, b, j, declared, absent⟩ :=
    h.missing_member reports pass records atFn.unqualified missing
  obtain ⟨_, _, _, _, _, table⟩ := members _ _ _ _ _ _ (atFn.unqualified empty) declared
  cases absent.symm.trans table

/-- Every written binder of a forwarded introduction is one name.
Consequently this qualifier cannot hide another callback. -/
theorem introduction_names {r : DeclRef} {gi : Nat} {g : Modules.Generic}
    (introEq : introductionOf sc r items = some (gi, g)) :
    ∀ w ∈ items, ∃ name, itemName w = some name := by
  unfold introductionOf at introEq
  have test := List.find?_some introEq
  have equal : g.binders.map some = items.map itemName := eq_of_beq test
  intro w mem
  have inside : itemName w ∈ items.map itemName := List.mem_map.mpr ⟨_, mem, rfl⟩
  rw [← equal] at inside
  obtain ⟨name, _, eq⟩ := List.mem_map.mp inside
  exact ⟨name, eq.symm⟩

/-- A nonempty qualifier selects a formal by an introduction's binders. -/
theorem qualified {target : FnArgTarget}
    (hit : fnArgTarget sc q pt s qualifier = .ok target) (ne : qualifier ≠ []) :
    (∃ j, target = .formal j) ∧ ∀ w ∈ qualifier, ∃ name, itemName w = some name := by
  have empty : qualifier.isEmpty = false := by
    cases qualifier with
    | nil => exact (ne rfl).elim
    | cons => rfl
  unfold fnArgTarget at hit
  dsimp only at hit
  split at hit
  · simp [empty] at hit
  · rename_i r iface group
    simp only [fnArgIntroduction, empty, Bool.false_eq_true, ↓reduceIte] at hit
    cases introEq : introductionOf sc r qualifier with
    | none => simp [introEq] at hit
    | some introPair =>
      obtain ⟨gi, g⟩ := introPair
      cases idx : iface.members.findIdx? (·.name == q.comps.getLast?.getD "") with
      | none => simp [introEq, idx] at hit
      | some j =>
        simp only [introEq, idx] at hit
        split at hit <;> try contradiction
        rename_i k pos
        cases hit
        exact ⟨⟨k, rfl⟩, introduction_names introEq⟩
  · simp [empty] at hit

theorem Selected.names (sel : Selected sc q pt s qualifier items) :
    ∀ w ∈ qualifier, ∃ name, itemName w = some name := by
  obtain ⟨_, hit, _⟩ := sel
  by_cases empty : qualifier = []
  · simp [empty]
  · exact (qualified hit empty).2

theorem Prefix.whole (ok : ∀ w ∈ items, SourceRecord.arguments 1 w = true) :
    takeItems (items.flatten.length + 1) items.length items.flatten = some (items, []) := by
  simpa only [List.append_nil] using Prefix.replay ok (Nat.lt_succ_self items.flatten.length) []

/-- Keep the operand's child list on every function with trailing
arguments. A formal or a selected member cannot have such children. -/
def FunctionNode (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path)
    (qualifier items : List TyW) (xs : List Argument) (a : Argument) : Prop :=
  Expands sc pt s [.fnArg q items.length qualifier.length :: (qualifier ++ items).flatten] [a] ∧
    a.kind = .fn ∧ (items ≠ [] → ∃ r, a = .function r xs)

private theorem ordinary {target : FnArgTarget} {r : DeclRef}
    (hit : fnArgTarget sc q pt s qualifier = .ok target) (ref : target.ordinaryRef = some r)
    (arity : target.takesArguments sc = false → items = [])
    (ok : ∀ w ∈ qualifier ++ items, SourceRecord.arguments 1 w = true)
    (read : Expands sc pt s items xs) :
    FunctionNode sc pt s q qualifier items xs (.function r xs) := by
  have empty : qualifier = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j, rfl⟩ := (qualified hit ne).1
    cases ref
  subst qualifier
  have allowed : (target.takesArguments sc || items.length == 0) = true := by
    cases takes : target.takesArguments sc with
    | true => rfl
    | false => simp [arity takes]
  exact ⟨.function _ _ _ _ _ _ _ _ _ _ hit ref allowed (Prefix.whole ok) read, rfl,
    fun _ => ⟨r, rfl⟩⟩

theorem Selected.expand (sel : Selected sc q pt s qualifier items) (members : MemberResults sc)
    (atFn : CallableAt sc pt s q qualifier items)
    (ok : ∀ w ∈ qualifier ++ items, SourceRecord.arguments 1 w = true)
    (read : Expands sc pt s items xs) :
    ∃ a, FunctionNode sc pt s q qualifier items xs a := by
  obtain ⟨target, hit, arity⟩ := sel
  cases target with
  | source r d => exact ⟨_, ordinary hit (r := r) rfl arity ok read⟩
  | prelude n => exact ⟨_, ordinary hit (r := .prel n) rfl arity ok read⟩
  | formal j =>
    have empty := arity rfl
    subst items
    rw [List.append_nil] at ok
    unfold FunctionNode
    rw [List.append_nil]
    exact ⟨.fnParam j, .formal _ _ _ _ _ _ _ _ (Prefix.whole ok) hit, rfl,
      fun ne => (ne rfl).elim⟩
  | member r b j =>
    have empty := arity rfl
    have plain : qualifier = [] := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨k, bad⟩ := (qualified hit ne).1
      cases bad
    subst qualifier items
    obtain ⟨_, _, _, loc, body, _⟩ :=
      members _ _ _ _ _ _ (atFn.unqualified rfl) (DeclaredMember.of_target hit)
    obtain ⟨a, one, fn⟩ := body.boundMember loc hit
    exact ⟨a, one, fn, fun ne => (ne rfl).elim⟩

/-- An entry uses its own occurrence site even if the rest of its
binding was expanded from a caller in another module. -/
theorem Checked.entry (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (members : MemberResults sc) {e : Modules.BindEntry} (mem : e ∈ sc.d.entries)
    (read : Expands sc none e.site e.targs xs) :
    ∃ a, Expands sc none e.site [entryItem e] [a] ∧ a.kind = .fn := by
  have shape := h.shape
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  obtain ⟨_, _, _, _, _, _, _, entries, _, _⟩ := shape
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e mem)).2
  have call := CallableAt.entry (sc := sc) e mem
  have sel := h.selected reports pass records members call
  obtain ⟨a, one, fn, _⟩ := sel.expand members call (List.all_eq_true.mp ok) read
  rw [Prefix.entry_item h.shape mem]
  exact ⟨a, one, fn⟩

end Kernel.L3.ArgumentExpansion
