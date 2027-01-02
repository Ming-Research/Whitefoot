module

public import Whitefoot.FormedRows.Held

/-! # The first row saves operands, the second reads expressions -/

@[expose] public section


namespace Kernel.FormedRows

variable {fuel : Nat} {scope : List (String × String)} {ended : List String}

abbrev State := List Tree × List (String × Tree)

def collect (scope : List (String × String)) (ended : List String) : State → Tree → State :=
  fun (done, held) a =>
    let (a', held) := holdOperand scope ended held a
    (done ++ [a'], held)

private theorem collect_all {xs : List Tree} (args : Atoms (fuel / 2) xs) {st : State}
    (prev : Atoms fuel st.1) (saved : Saved fuel st.2) :
    let r := xs.foldl (collect scope ended) st
    Atoms fuel r.1 ∧ r.1.length = st.1.length + xs.length ∧ Saved fuel r.2 := by
  induction xs generalizing st with
  | nil => exact ⟨prev, rfl, saved⟩
  | cons a rest ih =>
    have arg := args a List.mem_cons_self
    have enough := arg.enough
    obtain ⟨next, keep⟩ := held_operand (scope := scope) (ended := ended) arg.shape (by omega) saved
    have ok : Atoms fuel (collect scope ended st a).1 := by
      intro x mem
      rcases List.mem_append.mp mem with m | m
      · exact prev _ m
      cases List.mem_singleton.mp m
      exact next
    obtain ⟨all, len, kept⟩ := ih (fun x m => args _ (List.mem_cons_of_mem _ m)) ok keep
    refine ⟨all, len.trans ?_, kept⟩
    obtain ⟨_, _⟩ := st
    simp only [collect, List.length_append, List.length_cons, List.length_nil]
    omega

def replace (scope : List (String × String)) (ended : List String) (skip : Nat) : State → Tree → State :=
  fun (done, held) e =>
    let ops := operandsOf e
    let (ops', held) := (ops.drop skip).foldl (collect scope ended) (ops.take skip, held)
    (done ++ [withOperands e ops'], held)

/-- The original fits in half the budget. This leaves room for replacing
an offset of one token by the two tokens that read the held one. -/
def Original (fuel : Nat) (e : Tree) := Expression fuel e ∧ Expression (fuel / 2) e

theorem original {ks : List Tree} (h : Within (fuel / 2) (.node "expr" ks)) :
    Original fuel (.node "expr" ks) := by
  have := h.enough
  have full : Within fuel (.node "expr" ks) := ⟨h.toChecked, by omega⟩
  exact ⟨full.expression, h.expression⟩

private theorem replace_all {xs : List Tree} (orig : ∀ e ∈ xs, Original fuel e) {st : State}
    (prev : ∀ e ∈ st.1, Expression fuel e) (saved : Saved fuel st.2) (skip : Nat) :
    let r := xs.foldl (replace scope ended skip) st
    (∀ e ∈ r.1, Expression fuel e) ∧ r.1.length = st.1.length + xs.length ∧ Saved fuel r.2 := by
  induction xs generalizing st with
  | nil => exact ⟨prev, rfl, saved⟩
  | cons e rest ih =>
    obtain ⟨full, half⟩ := orig e List.mem_cons_self
    let ops := operandsOf e
    have tail : Atoms (fuel / 2) (ops.drop skip) :=
      fun a m => half.operands _ (List.mem_of_mem_drop m)
    have before : Atoms fuel (ops.take skip) :=
      fun a m => full.operands _ (List.mem_of_mem_take m)
    obtain ⟨args, len, held⟩ := collect_all (scope := scope) (ended := ended)
      (st := (ops.take skip, st.2)) tail before saved
    have next := full.replace args (len.trans (by
      change (ops.take skip).length + (ops.drop skip).length = ops.length
      rw [← List.length_append, List.take_append_drop]))
    have ok : ∀ x ∈ (replace scope ended skip st e).1, Expression fuel x := by
      intro x mem
      rcases List.mem_append.mp mem with m | m
      · exact prev _ m
      cases List.mem_singleton.mp m
      exact next
    obtain ⟨all, size, kept⟩ := ih (fun x m => orig _ (List.mem_cons_of_mem _ m)) ok held
    refine ⟨all, size.trans ?_, kept⟩
    obtain ⟨_, _⟩ := st
    simp only [replace, List.length_append, List.length_cons, List.length_nil]
    omega

theorem part_move {s : Tree} (orig : ∀ e ∈ rowExprs s, Original fuel e)
    {m : PartMove} (found : partMove? scope s = some m) :
    Saved fuel m.held ∧ ∃ es, (∀ e ∈ es, Expression fuel e) ∧ es.length = (rowExprs s).length ∧
      m.stmt = .node s.prod (withRowExprs s es).kids := by
  unfold partMove? at found
  generalize endedOwners scope s = owners at found
  cases owners with
  | nil => cases found
  | cons owner rest =>
    obtain ⟨all, size, saved⟩ := replace_all (scope := scope) (ended := owner :: rest)
      (st := ([], [])) orig (fun _ h => by cases h) (fun _ h => by cases h) (updateOperands s)
    have eq := Option.some.inj found
    subst m
    exact ⟨saved, _, all, (by simpa using size), rfl⟩

theorem Saved.ends {P : Type} {K : Control P → Prop} {prm : RowParams} {src : Source}
    {act : ActId} {pos : SPos} {xs : List (String × Tree)} (h : Saved fuel xs)
    {next : Row P} (ok : RowEnds K Other next) :
    RowEnds K Other (holdAll prm src act scope fuel pos xs next) := by
  induction xs with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨name, a⟩ := x
    rw [holdAll]
    exact (h _ List.mem_cons_self).ends fun _ =>
      .write _ _ _ (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

/-- A statement with one expression keeps that expression's outer form. -/
theorem single_move {s e : Tree} {m : PartMove} (one : rowExprs s = [e])
    (orig : Original fuel e) (found : partMove? scope s = some m) :
    ∃ ops, Atoms fuel ops ∧ ops.length = (operandsOf e).length ∧ m.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids := by
  unfold partMove? at found
  rw [one] at found
  generalize endedOwners scope s = owners at found
  cases owners with
  | nil => cases found
  | cons owner rest =>
    have eq := Option.some.inj found
    subst m
    let ops := operandsOf e
    let skip := updateOperands s
    have tail : Atoms (fuel / 2) (ops.drop skip) :=
      fun a m => orig.2.operands _ (List.mem_of_mem_drop m)
    have before : Atoms fuel (ops.take skip) :=
      fun a m => orig.1.operands _ (List.mem_of_mem_take m)
    obtain ⟨args, len, _⟩ := collect_all (scope := scope) (ended := owner :: rest)
      (st := (ops.take skip, [])) tail before (fun _ h => by cases h)
    refine ⟨_, args, len.trans ?_, rfl⟩
    change (ops.take skip).length + (ops.drop skip).length = ops.length
    rw [← List.length_append, List.take_append_drop]

end Kernel.FormedRows
