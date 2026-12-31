module

public import Whitefoot.TypeProof.ArgumentHeads

/-! # TYPE-8 at const parameter tokens

The const parameter interval of rawTokens is checked in one walk.
Every function opens a fresh slot. Dropping an expired span changes
the fallback site, but preserves all the faults in its slot. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion.ConstForms

open Modules (TyW WTok Site Generic)
variable {sc : NameScope} {inv : Inventory} {root start tok : Nat} {w : TyW}

abbrev Spans := List (Nat × Nat × Site)

def Safe (spans : Spans) (n : Nat) : Prop :=
  ∀ p ∈ spans, p.2.1 < n

theorem Safe.active {spans : Spans} {n : Nat} (ok : Safe spans n) (tok : Nat) :
    Safe (spans.dropWhile (fun p => p.1 <= tok)) n := by
  induction spans with
  | nil => exact ok
  | cons first rest ih =>
    rw [List.dropWhile]
    split
    · exact ih (fun p hp => ok p (List.mem_cons_of_mem _ hp))
    · exact ok

def Clear (seen : ConstType8) : Prop :=
  seen.types = [] ∧ seen.raw.toList.flatMap List.reverse = []

private theorem clear_push {seen : ConstType8}
    (ok : Clear {seen with raw := seen.raw.push []}) : Clear seen := by
  exact ⟨ok.1, by simpa [Array.toList_push, List.flatMap_append] using ok.2⟩

private theorem record_size (seen : ConstType8) (spans : Spans) (r : Option Modules.Rejection) :
    (seen.record spans r).raw.size = seen.raw.size := by
  cases r <;> cases spans <;> simp [ConstType8.record]

private theorem clear_record {seen : ConstType8} {spans : Spans} {r : Option Modules.Rejection}
    (valid : Safe spans seen.raw.size) (ok : Clear (seen.record spans r)) :
    Clear seen ∧ r = none := by
  cases r with
  | none => exact ⟨ok, rfl⟩
  | some r =>
    cases spans with
    | nil => cases ok.1
    | cons span spans =>
      obtain ⟨stop, i, s⟩ := span
      have lt : i < seen.raw.size := valid _ List.mem_cons_self
      let xs := seen.raw.modify i (r :: ·)
      have h : i < xs.size := by simpa [xs] using lt
      have mem : xs[i] ∈ xs.toList := by
        apply List.mem_of_getElem? (i := i)
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem h]
      have bad : xs[i].reverse = [] := List.flatMap_eq_nil_iff.mp ok.2 _ mem
      simp [xs, Array.getElem_modify] at bad

/-- Each name is judged on its original suffix. A nested name does
not need to consume the siblings that follow it. -/
def Names (sc : NameScope) (inv : Inventory) (tok : Nat) (w : TyW) : Prop :=
  ∀ (pre : TyW) q k rest, w = pre ++ .name q k :: rest →
    ∃ s, constType8At sc inv (tok + pre.length) s (.name q k :: rest) = none

private theorem names_cons {head : WTok}
    (first : ∀ q k, head = .name q k → ∃ s, constType8At sc inv tok s (head :: w) = none)
    (tail : Names sc inv (tok + 1) w) : Names sc inv tok (head :: w) := by
  rintro (_ | ⟨x, pre⟩) q k rest eq
  · cases eq
    exact first q k rfl
  · obtain ⟨_, next⟩ := List.cons.inj eq
    rw [List.length_cons, show tok + (pre.length + 1) = tok + 1 + pre.length by omega]
    exact tail pre q k rest next

private theorem visit_size (sc : NameScope) (inv : Inventory) (root start : Nat)
    (tok : Nat) (spans : Spans) (seen : ConstType8) (w : TyW) :
    (constType8Faults.visit sc inv root start tok spans seen w).raw.size =
      seen.raw.size + (rawIn none sc.d.site w).length := by
  induction w generalizing tok spans seen with
  | nil => rfl
  | cons head rest ih =>
    cases head <;> rw [constType8Faults.visit]
    all_goals first
      | (intro _ _ _ eq; cases eq)
      | (simp only [ih, rawIn, record_size, Array.size_push, List.length_cons] <;> omega)

private theorem visit_clear {spans : Spans} {seen : ConstType8}
    (safe : Safe spans seen.raw.size)
    (ok : Clear (constType8Faults.visit sc inv root start tok spans seen w)) :
    Clear seen ∧ Names sc inv tok w := by
  induction w generalizing tok spans seen with
  | nil =>
    refine ⟨ok, ?_⟩
    intro pre q k rest eq
    simp at eq
  | cons head rest ih =>
    let active := spans.dropWhile (fun p => p.1 <= tok)
    have valid : Safe active seen.raw.size := safe.active tok
    have step (x : WTok) (site : Site)
        (done : Clear (constType8Faults.visit sc inv root start (tok + 1) active
          (seen.record active (constType8At sc inv tok site (x :: rest))) rest)) :
        Clear seen ∧ Names sc inv tok (x :: rest) := by
      obtain ⟨prior, tail⟩ := ih (by rw [record_size]; exact valid) done
      obtain ⟨empty, zero⟩ := clear_record valid prior
      exact ⟨empty, names_cons (fun _ _ _ => ⟨site, zero⟩) tail⟩
    cases head with
    | fnArg q k a =>
      have pushed (stop : Nat) (s : Site) :
          Safe ((stop, seen.raw.size, s) :: active) (seen.raw.push []).size := by
        rw [Array.size_push]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | mem
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (valid p mem)
      rw [constType8Faults.visit] at ok
      obtain ⟨prior, tail⟩ := ih (pushed _ _) ok
      exact ⟨clear_push prior, names_cons (by intro _ _ eq; cases eq) tail⟩
    | _ =>
      all_goals
        rw [constType8Faults.visit] at ok
        · exact step _ _ ok
        · intro _ _ _ eq
          cases eq

def collect (sc : NameScope) (inv : Inventory) (root start : Nat)
    (seen : ConstType8) : Nat × Generic → ConstType8 :=
  fun (i, g) => constType8Faults sc inv (root + i) start g.ty seen

private theorem fold_size (sc : NameScope) (inv : Inventory) (root start : Nat)
    (rows : List (Nat × Generic)) (seen : ConstType8) :
    (rows.foldl (collect sc inv root start) seen).raw.size =
      seen.raw.size + ((rows.map Prod.snd).flatMap fun g => rawIn none sc.d.site g.ty).length := by
  induction rows generalizing seen with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨i, g⟩ := row
    rw [List.foldl_cons, ih, collect, constType8Faults, visit_size, List.map_cons,
      List.flatMap_cons, List.length_append, Nat.add_assoc]

private theorem fold_clear {rows : List (Nat × Generic)} {seen : ConstType8}
    (ok : Clear (rows.foldl (collect sc inv root start) seen)) :
    Clear seen ∧ ∀ g ∈ rows.map Prod.snd, Names sc inv 0 g.ty := by
  induction rows generalizing seen with
  | nil => exact ⟨ok, by simp⟩
  | cons row rows ih =>
    obtain ⟨i, g⟩ := row
    rw [List.foldl_cons] at ok
    obtain ⟨prior, later⟩ := ih ok
    rw [collect, constType8Faults] at prior
    obtain ⟨empty, first⟩ := visit_clear (by intro _ h; contradiction) prior
    exact ⟨empty, List.forall_mem_cons.mpr ⟨first, later⟩⟩

def formals (d : Modules.DeclView) := d.header.generics.filter (·.kind == "const")

def before (d : Modules.DeclView) :=
  (d.header.params ++ d.header.results).flatMap fun p => rawIn none d.site p.ty

def offset (d : Modules.DeclView) :=
  if (formals d).isEmpty then 0 else (before d).length

def interval (d : Modules.DeclView) :=
  (formals d).flatMap fun g => rawIn none d.site g.ty

def checked (sc : NameScope) (inv : Inventory) : ConstType8 :=
  (Modules.indexed (formals sc.d)).foldl (collect sc inv
    (sc.d.constHeader.length + sc.d.applicationRoots.length) (offset sc.d)) {}

theorem size (sc : NameScope) (inv : Inventory) :
    (checked sc inv).raw.size = (interval sc.d).length := by
  rw [checked, fold_size, PartTypes.indexed_snd]
  change 0 + (interval sc.d).length = _
  rw [Nat.zero_add]

theorem names (clean : Clean sc) :
    ∀ g ∈ formals sc.d, Names sc (Inventory.ofProgram sc.pr sc.l3 sc.p) 0 g.ty := by
  have clear : Clear (checked sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) := by
    have h := clean.forms
    simp only [writtenType8Faults, List.append_eq_nil_iff] at h
    constructor
    · have empty := congrArg List.reverse (List.map_eq_nil_iff.mp h.1.2)
      rw [List.reverse_reverse, List.reverse_nil] at empty
      exact empty
    · exact List.map_eq_nil_iff.mp h.1.1.1.1.2
  unfold checked at clear
  have all := (fold_clear clear).2
  rwa [PartTypes.indexed_snd] at all

end Kernel.L3.ArgumentExpansion.ConstForms
