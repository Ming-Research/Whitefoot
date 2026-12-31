module

public import Whitefoot.TypeProof.InputFound
public import Whitefoot.TypeProof.ElabProducts

/-! # The identities a written type names (#1560)

Item elaboration forms a program nominal only from a type-name lookup of a
token it reads, and otherwise type parameters, primitives, prelude types and
the arguments a binding's expansion supplies. Every token it reads is one of
its input stream, so a covered stream whose lookups find identities in `key`
elaborates to types whose identities are in `key`. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef TyW WTok Site)
open ModuleTables (Known known_named known_run known_param)
open InputInventory (known_int known_float known_unit)

/-! ## The results of a read -/

/-- The type arguments of an elaborated item list are known. -/
def ArgsKnown (key : DeclId → Prop) (xs : List TArg) : Prop := ArgsHold (Known key) xs

/-- Every memoized binding expansion is known. -/
def MemoOK (key : DeclId → Prop) (memo : List (BindingKey × List TArg)) : Prop := MemoHolds (Known key) memo

/-- A token's lookup role is covered in the record of the scope. -/
def Covered (sc : NameScope) : WTok → Prop
  | .name q _ => SourceRecord.roleCovered sc.f (sc.p.view sc.f) (typeNameUse q none default) = true
  | _ => True

variable {key : DeclId → Prop}

theorem prim_known {kw : String} {t : Ty} (h : primTy kw = some t) : Known key t := by
  unfold primTy at h
  obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp h
  split at hx <;> cases hx
  all_goals first | exact known_int | exact known_float | exact known_unit

theorem filtered_known {xs : List TArg} (h : ArgsKnown key xs) :
    ∀ t ∈ xs.filterMap (fun | .ty t => some t | _ => none), Known key t := by
  intro t ht
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp ht
  cases a with
  | ty u =>
    cases e
    exact h _ ha
  | c _ => cases e

theorem head_known {l : List Ty} (h : ∀ t ∈ l, Known key t) : Known key (l.headD .unit) := by
  cases l with
  | nil => exact known_unit
  | cons t _ => exact h t List.mem_cons_self

/-- A type name's type names the identity its lookup found, a prelude
identity, or none, with the arguments' identities. -/
theorem named_known (prel : ∀ n, key (.prelude n)) {found : Found} {xs : List TArg} {sc : NameScope}
    (args : ArgsKnown key xs)
    (hit : ∀ r d c, found = .target (.decl r d) c → key (DeclId.ofRef sc.p.stdRoot r)) :
    Known key (namedTy found xs sc) := by
  have ts := filtered_known args
  simp only [namedTy]
  split
  · exact known_param _
  · exact known_named.mpr ⟨hit _ _ _ (by first | rfl | assumption), ts⟩
  · exact known_run.mpr (head_known ts)
  · exact known_named.mpr ⟨prel _, ts⟩
  · exact known_unit

/-- A scope's leaves are known where its covered type-name lookups find
identities in `key`. -/
theorem leaves_known (prel : ∀ n, key (.prelude n)) {sc : NameScope} {pt : Point} {site : Site}
    {Cov : WTok → Prop}
    (look : ∀ q k, Cov (.name q k) → ∀ r d c,
      lookup sc (typeNameUse q pt site) = .ok (.target (.decl r d) c) → key (DeclId.ofRef sc.p.stdRoot r)) :
    Leaves (Known key) sc pt site Cov where
  named q k cov found hl _ args := named_known prel args fun r d c e => by
    subst e
    exact look q k cov r d c hl
  prim _ _ e := prim_known e
  run _ h := known_run.mpr h
  intro _ _ _ _ _ _ _ _ := known_param _

/-- A covered item read in a scope whose covered type-name lookups find
identities in `key`, and whose covered bindings expand to known
arguments, gives known arguments and leaves covered tokens. -/
theorem items_known (prel : ∀ n, key (.prelude n)) {sc : NameScope} {pt : Point} {site : Site}
    {Cov : WTok → Prop}
    {binding : DeclRef → DeclView → ItemElab (List TArg)}
    (look : ∀ q k, Cov (.name q k) → ∀ r d c,
      lookup sc (typeNameUse q pt site) = .ok (.target (.decl r d) c) → key (DeclId.ofRef sc.p.stdRoot r))
    (bind : ∀ q k, Cov (.name q k) → ∀ r b, groupTarget sc pt site q = some (.binding r b) →
      ∀ memo, MemoOK key memo → ∀ xs memo', (binding r b).run memo = .ok (xs, memo') →
        ArgsKnown key xs ∧ MemoOK key memo') :
    ∀ fuel inArgs n ts, (∀ tok ∈ ts, Cov tok) → ∀ memo, MemoOK key memo →
      ∀ xs rest memo', (shapeItems binding sc pt site inArgs fuel n ts).run memo = .ok ((xs, rest), memo') →
        ArgsKnown key xs ∧ (∀ tok ∈ rest, Cov tok) ∧ MemoOK key memo' :=
  items_hold (P := Known key) (Q := Known key) (leaves_known prel look) (fun _ h => h) bind

end Kernel.L3.ModuleInput
