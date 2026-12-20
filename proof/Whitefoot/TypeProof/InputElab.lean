import Whitefoot.TypeProof.InputFound
import Whitefoot.TypeProof.SelectedItems

/-! # The identities a written type names (#1560)

Item elaboration forms a program nominal only from a type-name lookup of a
token it reads, and otherwise type parameters, primitives, prelude types and
the arguments a binding's expansion supplies. Every token it reads is one of
its input stream, so a covered stream whose lookups find identities in `key`
elaborates to types whose identities are in `key`. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef TyW WTok Site)
open InputInventory (Known known_named known_run known_int known_float known_unit known_param)

/-! ## The results of a read -/

/-- The type arguments of an elaborated item list are known. -/
def ArgsKnown (key : DeclId → Prop) (xs : List TArg) : Prop := ∀ t, TArg.ty t ∈ xs → Known key t

/-- Every memoized binding expansion is known. -/
def MemoOK (key : DeclId → Prop) (memo : List (BindingKey × List TArg)) : Prop :=
  ∀ e ∈ memo, ArgsKnown key e.2

/-- A token's lookup role is covered in the record of the scope. -/
def Covered (sc : NameScope) : WTok → Prop
  | .name q _ => SourceRecord.roleCovered sc.f (sc.p.view sc.f) (typeNameUse q none default) = true
  | _ => True

variable {key : DeclId → Prop}

theorem ArgsKnown.nil : ArgsKnown key [] := fun _ h => nomatch h

theorem ArgsKnown.append {xs ys : List TArg} (l : ArgsKnown key xs) (r : ArgsKnown key ys) :
    ArgsKnown key (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact l t h
  · exact r t h

theorem ArgsKnown.cons_c {a : CArg} {xs : List TArg} (h : ArgsKnown key xs) :
    ArgsKnown key (.c a :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with e | e
  · cases e
  · exact h t e

theorem ArgsKnown.cons_ty {u : Ty} {xs : List TArg} (hu : Known key u) (h : ArgsKnown key xs) :
    ArgsKnown key (.ty u :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with e | e
  · cases e
    exact hu
  · exact h t e

theorem prim_known {kw : String} {t : Ty} (h : primTy kw = some t) : Known key t := by
  unfold primTy at h
  obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp h
  split at hx <;> cases hx
  all_goals first | exact known_int | exact known_float | exact known_unit

theorem split_run {α β : Type} {m m' : List (BindingKey × List TArg)}
    {a : ItemElab α} {b : α → ItemElab β} {y : β}
    (ok : (a >>= b).run m = .ok (y, m')) :
    ∃ x mid, a.run m = .ok (x, mid) ∧ (b x).run mid = .ok (y, m') := by
  rw [StateT.run_bind] at ok
  cases h : a.run m with
  | error => rw [h] at ok; cases ok
  | ok pair => rw [h] at ok; exact ⟨pair.1, pair.2, rfl, ok⟩

theorem filtered_known {xs : List TArg} (h : ArgsKnown key xs) :
    ∀ t ∈ xs.filterMap (fun | .ty t => some t | _ => none), Known key t := by
  intro t ht
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp ht
  cases a with
  | ty u =>
    cases e
    exact h u ha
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
  · exact known_param
  · exact known_named.mpr ⟨hit _ _ _ (by first | rfl | assumption), ts⟩
  · exact known_run.mpr (head_known ts)
  · exact known_named.mpr ⟨prel _, ts⟩
  · exact known_unit

theorem group_of {inArgs : Bool} {g : Option GroupTarget} {y : GroupTarget}
    (h : (if inArgs then g else none) = some y) : g = some y := by
  cases inArgs <;> simp_all

theorem taken_mem {fuel n : Nat} {ts ws rest : TyW}
    (h : takeItems fuel n ts = some (ws, rest)) {tok : WTok} (ht : tok ∈ rest) : tok ∈ ts := by
  rw [← Selection.partition_items h]
  exact List.mem_append_right _ ht

/-- A covered item read in a scope whose covered type-name lookups find
identities in `key`, and whose covered bindings expand to known
arguments, gives known arguments and leaves covered tokens. -/
theorem items_known (prel : ∀ n, key (.prelude n)) {sc : NameScope} {pt : Point} {site : Site}
    {binding : DeclRef → DeclView → ItemElab (List TArg)}
    (look : ∀ q k, Covered sc (.name q k) → ∀ r d c,
      lookup sc (typeNameUse q pt site) = .ok (.target (.decl r d) c) → key (DeclId.ofRef sc.p.stdRoot r))
    (bind : ∀ q k, Covered sc (.name q k) → ∀ r b, groupTarget sc pt site q = some (.binding r b) →
      ∀ memo, MemoOK key memo → ∀ xs memo', (binding r b).run memo = .ok (xs, memo') →
        ArgsKnown key xs ∧ MemoOK key memo') :
    ∀ fuel inArgs n ts, (∀ tok ∈ ts, Covered sc tok) → ∀ memo, MemoOK key memo →
      ∀ xs rest memo', (elabItems binding sc pt site inArgs fuel n ts).run memo = .ok ((xs, rest), memo') →
        ArgsKnown key xs ∧ (∀ tok ∈ rest, Covered sc tok) ∧ MemoOK key memo' := by
  intro fuel
  induction fuel with
  | zero =>
    intro inArgs n ts cov memo hm xs rest memo' ok
    cases n with
    | zero => cases ok; exact ⟨ArgsKnown.nil, cov, hm⟩
    | succ => cases ok
  | succ fuel ih =>
    intro inArgs n ts cov memo hm xs rest memo' ok
    cases n with
    | zero => cases ok; exact ⟨ArgsKnown.nil, cov, hm⟩
    | succ n =>
      cases ts with
      | nil => cases ok
      | cons tok ts =>
        have tail : ∀ x ∈ ts, Covered sc x := fun x hx => cov x (List.mem_cons_of_mem _ hx)
        have here : Covered sc tok := cov tok List.mem_cons_self
        rw [elabItems.eq_def] at ok
        cases tok with
        | const c =>
          dsimp only at ok
          cases ec : elabConst sc pt site c with
          | error => rw [ec] at ok; cases ok
          | ok a =>
            rw [ec] at ok
            simp only [pure_bind] at ok
            obtain ⟨⟨as, r⟩, mid, got, done⟩ := split_run ok
            cases done
            obtain ⟨ka, cr, hmid⟩ := ih inArgs n ts tail memo hm as r mid got
            exact ⟨ka.cons_c, cr, hmid⟩
        | prim kw =>
          dsimp only at ok
          cases e : primTy kw with
          | none => rw [e] at ok; cases ok
          | some t =>
            rw [e] at ok
            obtain ⟨⟨as, r⟩, mid, got, done⟩ := split_run ok
            cases done
            obtain ⟨ka, cr, hmid⟩ := ih inArgs n ts tail memo hm as r mid got
            exact ⟨ka.cons_ty (prim_known e), cr, hmid⟩
        | run =>
          dsimp only at ok
          obtain ⟨⟨es, r⟩, mid, sub, ok⟩ := split_run ok
          dsimp only at ok
          obtain ⟨⟨as, t⟩, last, got, done⟩ := split_run ok
          dsimp only at done
          obtain ⟨ke, cr, hmid⟩ := ih false 1 ts tail memo hm es r mid sub
          obtain ⟨ka, ct, hlast⟩ := ih inArgs n r cr mid hmid as t last got
          split at done
          · cases done
            exact ⟨ka.cons_ty (known_run.mpr (ke _ List.mem_cons_self)), ct, hlast⟩
          · cases done
        | fnArg q k =>
          dsimp only at ok
          split at ok
          · rename_i items r take
            split at ok
            · exact ih inArgs n r (fun x hx => tail x (taken_mem take hx)) memo hm xs rest memo' ok
            · cases ok
          · cases ok
        | name q k =>
          dsimp only at ok
          split at ok
          · rename_i u b target
            split at ok
            · cases ok
            · obtain ⟨own, mid, child, ok⟩ := split_run ok
              obtain ⟨⟨as, r⟩, last, got, done⟩ := split_run ok
              cases done
              obtain ⟨ko, hmid⟩ := bind q k here u b (group_of target) memo hm own mid child
              obtain ⟨ka, cr, hlast⟩ := ih inArgs n ts tail mid hmid as r last got
              exact ⟨ko.append ka, cr, hlast⟩
          · rename_i u d target
            split at ok
            · rename_i items r take
              split at ok
              · cases ok
              · rename_i gi g introEq
                obtain ⟨⟨as, t⟩, mid, got, done⟩ := split_run ok
                cases done
                obtain ⟨ka, ct, hmid⟩ :=
                  ih inArgs n r (fun x hx => tail x (taken_mem take hx)) memo hm as t mid got
                refine ⟨ArgsKnown.append ?_ ka, ct, hmid⟩
                intro t' ht'
                obtain ⟨bdr, _, e⟩ := List.mem_map.mp ht'
                dsimp only at e
                split at e
                · cases e
                  exact known_param
                · cases e
            · cases ok
          · split at ok
            · cases ok
            · rename_i found lookupEq
              obtain ⟨⟨as, r⟩, mid, sub, ok⟩ := split_run ok
              dsimp only at ok
              obtain ⟨⟨moreArgs, t⟩, last, got, done⟩ := split_run ok
              cases done
              obtain ⟨ka, cr, hmid⟩ := ih true k ts tail memo hm as r mid sub
              obtain ⟨km, ct, hlast⟩ := ih inArgs n r cr mid hmid moreArgs t last got
              refine ⟨ArgsKnown.cons_ty (named_known prel ka ?_) km, ct, hlast⟩
              intro r' d' c' e
              subst e
              exact look q k here r' d' c' lookupEq

end Kernel.L3.ModuleInput
