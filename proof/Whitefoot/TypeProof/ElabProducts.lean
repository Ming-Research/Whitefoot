module

public import Whitefoot.TypeProof.SelectedItems
public import Whitefoot.TypeProof.BindingTable

/-! # What item elaboration produces (#1619)

Item elaboration forms a type only at a leaf: a type name's lookup with its
arguments, a primitive, a contiguous run of an element, or an interface
introduction's type binder. A binding's name stands for the arguments its
expansion gives. So a predicate that holds of every leaf a scope forms, and
of every argument its bindings expand to, holds of every type it produces.

`items_hold` is the one induction over `shapeItems`' fuel and `binding_hold`
the one over `bindingShapes`' depth. The identities a written type names and
the type parameters a field names are instances. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (DeclRef DeclView WTok TyW Site)

/-- The types of an elaborated item list satisfy `P`. -/
def ArgsHold (P : Ty → Prop) (xs : List TArg) : Prop := ∀ t, TArg.ty t ∈ xs → P t

/-- Every memoized binding expansion satisfies `P`. -/
def MemoHolds (P : Ty → Prop) (memo : List (BindingKey × List TArg)) : Prop :=
  ∀ e ∈ memo, ArgsHold P e.2

variable {P Q : Ty → Prop}

theorem ArgsHold.nil : ArgsHold P [] := fun _ h => nomatch h

theorem ArgsHold.append {xs ys : List TArg} (l : ArgsHold P xs) (r : ArgsHold P ys) :
    ArgsHold P (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact l t h
  · exact r t h

theorem ArgsHold.cons_c {a : CArg} {xs : List TArg} (h : ArgsHold P xs) : ArgsHold P (.c a :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with e | e
  · cases e
  · exact h t e

theorem ArgsHold.cons_ty {u : Ty} {xs : List TArg} (hu : P u) (h : ArgsHold P xs) :
    ArgsHold P (.ty u :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with e | e
  · cases e
    exact hu
  · exact h t e

theorem ArgsHold.lift (lift : ∀ t, Q t → P t) {xs : List TArg} (h : ArgsHold Q xs) : ArgsHold P xs :=
  fun t ht => lift t (h t ht)

theorem split_run {α β : Type} {m m' : List (BindingKey × List TArg)}
    {a : ItemElab α} {b : α → ItemElab β} {y : β}
    (ok : (a >>= b).run m = .ok (y, m')) :
    ∃ x mid, a.run m = .ok (x, mid) ∧ (b x).run mid = .ok (y, m') := by
  rw [StateT.run_bind] at ok
  cases h : a.run m with
  | error => rw [h] at ok; cases ok
  | ok pair => rw [h] at ok; exact ⟨pair.1, pair.2, rfl, ok⟩

theorem group_of {inArgs : Bool} {g : Option GroupTarget} {y : GroupTarget}
    (h : (if inArgs then g else none) = some y) : g = some y := by
  cases inArgs <;> simp_all

theorem taken_mem {fuel n : Nat} {ts rest : TyW} {ws : List TyW}
    (h : takeItems fuel n ts = some (ws, rest)) {tok : WTok} (ht : tok ∈ rest) : tok ∈ ts := by
  rw [← Selection.partition_items h]
  exact List.mem_append_right _ ht

/-- `P` holds of every leaf a scope forms from covered tokens at a point and
site: a type name's type over arguments satisfying `P`, a primitive, a run
of an element satisfying `P`, and an introduction's type binder. -/
structure Leaves (P : Ty → Prop) (sc : NameScope) (pt : Point) (site : Site) (Cov : WTok → Prop) :
    Prop where
  named : ∀ q k, Cov (.name q k) → ∀ found, lookup sc (typeNameUse q pt site) = .ok found →
    ∀ xs, ArgsHold P xs → P (namedTy found xs sc)
  prim : ∀ kw t, primTy kw = some t → P t
  run : ∀ e, P e → P (.run false e)
  intro : ∀ r items j g, introductionOf sc r items = some (j, g) → ∀ b ∈ g.binders,
    Modules.isTypeId b = true → P (.param (typeParamIndex sc.d b))

/-- A covered item read whose leaves satisfy `P`, and whose covered
bindings expand to arguments satisfying `Q`, which implies `P`, gives
arguments satisfying `P` and leaves covered tokens. -/
theorem items_hold {sc : NameScope} {pt : Point} {site : Site} {Cov : WTok → Prop}
    {binding : DeclRef → DeclView → ItemElab (List TArg)}
    (leaves : Leaves P sc pt site Cov) (lift : ∀ t, Q t → P t)
    (bind : ∀ q k, Cov (.name q k) → ∀ r b, groupTarget sc pt site q = some (.binding r b) →
      ∀ memo, MemoHolds Q memo → ∀ xs memo', (binding r b).run memo = .ok (xs, memo') →
        ArgsHold Q xs ∧ MemoHolds Q memo') :
    ∀ fuel inArgs n ts, (∀ tok ∈ ts, Cov tok) → ∀ memo, MemoHolds Q memo →
      ∀ xs rest memo', (shapeItems binding sc pt site inArgs fuel n ts).run memo = .ok ((xs, rest), memo') →
        ArgsHold P xs ∧ (∀ tok ∈ rest, Cov tok) ∧ MemoHolds Q memo' := by
  intro fuel
  induction fuel with
  | zero =>
    intro inArgs n ts cov memo hm xs rest memo' ok
    cases n with
    | zero => cases ok; exact ⟨ArgsHold.nil, cov, hm⟩
    | succ => cases ok
  | succ fuel ih =>
    intro inArgs n ts cov memo hm xs rest memo' ok
    cases n with
    | zero => cases ok; exact ⟨ArgsHold.nil, cov, hm⟩
    | succ n =>
      cases ts with
      | nil => cases ok
      | cons tok ts =>
        have tail : ∀ x ∈ ts, Cov x := fun x hx => cov x (List.mem_cons_of_mem _ hx)
        have here : Cov tok := cov tok List.mem_cons_self
        rw [shapeItems.eq_def] at ok
        cases tok with
        | const c =>
          dsimp only at ok
          cases ec : elabConst sc pt site c with
          | error => rw [ec] at ok; cases ok
          | ok a =>
            rw [ec] at ok
            simp only [pure_bind] at ok
            obtain ⟨⟨as, r⟩, mid, got, done⟩ := split_run ok
            obtain ⟨ka, cr, hmid⟩ := ih inArgs n ts tail memo hm as r mid got
            cases done
            exact ⟨ka.cons_c, cr, hmid⟩
        | prim kw =>
          dsimp only at ok
          cases e : primTy kw with
          | none => rw [e] at ok; cases ok
          | some t =>
            rw [e] at ok
            obtain ⟨⟨as, r⟩, mid, got, done⟩ := split_run ok
            obtain ⟨ka, cr, hmid⟩ := ih inArgs n ts tail memo hm as r mid got
            cases done
            exact ⟨ka.cons_ty (leaves.prim kw t e), cr, hmid⟩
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
            exact ⟨ka.cons_ty (leaves.run _ (ke _ List.mem_cons_self)), ct, hlast⟩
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
              obtain ⟨ko, hmid⟩ := bind q k here u b (group_of target) memo hm own mid child
              obtain ⟨ka, cr, hlast⟩ := ih inArgs n ts tail mid hmid as r last got
              cases done
              exact ⟨(ko.lift lift).append ka, cr, hlast⟩
          · rename_i u d target
            split at ok
            · rename_i items r take
              split at ok
              · cases ok
              · rename_i gi g introEq
                obtain ⟨⟨as, t⟩, mid, got, done⟩ := split_run ok
                obtain ⟨ka, ct, hmid⟩ :=
                  ih inArgs n r (fun x hx => tail x (taken_mem take hx)) memo hm as t mid got
                cases done
                refine ⟨ArgsHold.append ?_ ka, ct, hmid⟩
                intro t' ht'
                obtain ⟨bdr, hb, e⟩ := List.mem_map.mp ht'
                split at e
                · rename_i hty
                  cases e
                  exact leaves.intro u items gi g introEq bdr hb hty
                · cases e
            · cases ok
          · split at ok
            · cases ok
            · rename_i found lookupEq
              obtain ⟨⟨as, r⟩, mid, sub, ok⟩ := split_run ok
              dsimp only at ok
              obtain ⟨⟨moreArgs, t⟩, last, got, done⟩ := split_run ok
              obtain ⟨ka, cr, hmid⟩ := ih true k ts tail memo hm as r mid sub
              obtain ⟨km, ct, hlast⟩ := ih inArgs n r cr mid hmid moreArgs t last got
              cases done
              exact ⟨ArgsHold.cons_ty (leaves.named q k here found lookupEq as ka) km, ct, hlast⟩

/-- One binding step gives what its child read in the binding's scope gives. -/
theorem step_hold {read : NameScope → DeclRef → DeclView → ItemElab (List TArg)} {sc : NameScope}
    {r : DeclRef} {b : DeclView}
    (child : ∀ src, scopeOf sc r b = some src → ∀ q args, b.bindsTo = some (q, args) →
      ∀ memo, MemoHolds P memo → ∀ xs tail memo',
        (shapeItems (read src) src none b.site true (args.flatten.length + 1) args.length args.flatten).run memo =
          .ok ((xs, tail), memo') →
        ArgsHold P xs ∧ MemoHolds P memo')
    {memo memo' : List (BindingKey × List TArg)} {xs : List TArg} (hm : MemoHolds P memo)
    (ok : (bindingShapeStep read sc r b).run memo = .ok (xs, memo')) : ArgsHold P xs ∧ MemoHolds P memo' := by
  unfold bindingShapeStep at ok
  cases loc : scopeOf sc r b with
  | none => rw [loc] at ok; cases ok
  | some src =>
    rw [loc] at ok
    dsimp only at ok
    split at ok
    · rename_i q args bt
      split at ok
      · split at ok
        · cases ok
        · obtain ⟨⟨ys, tail⟩, mid, got, done⟩ := split_run ok
          dsimp only at done
          split at done
          · cases done
          · have res := child src loc q args bt memo hm ys tail mid (BindingProjection.use_ok.mp got)
            cases done
            exact res
      · cases ok
    · cases ok

theorem execute (n : Nat) (sc : NameScope) (u : DeclRef) (v : DeclView) (memo : List (BindingKey × List TArg)) :
    (bindingShapes (n + 1) sc u v).run memo =
      match memo.lookup (BindingKey.mk u v) with
      | some xs => .ok (xs, memo)
      | none => (bindingShapeStep (bindingShapes n) sc u v).run memo >>= fun result =>
        .ok (result.1, (⟨u, v⟩, result.1) :: result.2) := by
  rw [bindingShapes, StateT.run_bind]
  simp only [StateT.run_get, pure_bind]
  cases memo.lookup (BindingKey.mk u v) <;> rfl

theorem lookup_mem {k : BindingKey} {l : List (BindingKey × List TArg)} {v : List TArg}
    (h : l.lookup k = some v) : ∃ k', (k', v) ∈ l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.lookup] at h
    split at h
    · cases h
      exact ⟨a, List.mem_cons_self⟩
    · obtain ⟨k', hk⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩

/-- The scope `scopeOf` gives reads the declaration it was asked for. -/
theorem scopeOf_decl {sc src : NameScope} {r : DeclRef} {b : DeclView} (h : scopeOf sc r b = some src) :
    src.d = b := by
  obtain ⟨⟨k0, g0⟩, _, e⟩ := Option.map_eq_some_iff.mp h
  subst e
  rfl

/-- Bindings read from scopes in `G` expand to arguments satisfying `Q`,
when `Q` holds of every leaf a `G` scope forms at its own site, a covered
binding group of a `G` scope is read in a `G` scope, and a `G` scope's
binding arguments are covered. -/
theorem binding_hold {G : NameScope → Prop} {Cov : NameScope → WTok → Prop}
    (leaves : ∀ src, G src → Leaves Q src none src.d.site (Cov src))
    (closed : ∀ src, G src → ∀ q k, Cov src (.name q k) → ∀ r b,
      groupTarget src none src.d.site q = some (.binding r b) → ∀ src', scopeOf src r b = some src' → G src')
    (covered : ∀ src, G src → ∀ q args, src.d.bindsTo = some (q, args) → ∀ tok ∈ args.flatten, Cov src tok) :
    ∀ depth sc r b, (∀ src, scopeOf sc r b = some src → G src) →
      ∀ memo, MemoHolds Q memo → ∀ xs memo', (bindingShapes depth sc r b).run memo = .ok (xs, memo') →
        ArgsHold Q xs ∧ MemoHolds Q memo' := by
  intro depth
  induction depth with
  | zero => intro sc r b _ memo _ xs memo' ok; cases ok
  | succ depth ih =>
    intro sc r b good memo hm xs memo' ok
    rw [execute] at ok
    split at ok
    · rename_i ys hit
      cases ok
      obtain ⟨k', hk⟩ := lookup_mem hit
      exact ⟨hm _ hk, hm⟩
    · obtain ⟨⟨ys, mid⟩, step, done⟩ : ∃ res, (bindingShapeStep (bindingShapes depth) sc r b).run memo = .ok res ∧
          Except.ok (res.1, (⟨r, b⟩, res.1) :: res.2) =
            (Except.ok (xs, memo') : Except (Option Modules.Rejection) _) := by
        cases hs : (bindingShapeStep (bindingShapes depth) sc r b).run memo with
        | error => rw [hs] at ok; cases ok
        | ok res => rw [hs] at ok; exact ⟨res, rfl, ok⟩
      cases done
      have got := step_hold (P := Q) (read := bindingShapes depth)
        (fun src loc q args bt memo0 hm0 xs0 tail0 memo1 run => by
          have G := good src loc
          have hsd : src.d = b := scopeOf_decl loc
          have lv := leaves src G
          rw [hsd] at lv
          refine (items_hold (P := Q) (Q := Q) (sc := src) (pt := none) (site := b.site) (Cov := Cov src)
            (binding := bindingShapes depth src) lv (fun _ h => h) ?_ _ true _ _ ?_ memo0 hm0 xs0 tail0 memo1
            run).imp_right (fun x => x.2)
          · intro q' k' cov' r' b' hg memo2 hm2 xs2 memo3 run2
            have hg' : groupTarget src none src.d.site q' = some (.binding r' b') := by
              rw [hsd]
              exact hg
            exact ih src r' b' (fun src' hs' => closed src G q' k' cov' r' b' hg' src' hs')
              memo2 hm2 xs2 memo3 run2
          · exact covered src G q args (by rw [hsd]; exact bt)) hm step
      exact ⟨got.1, fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · exact got.1
        · exact got.2 e he⟩

end Kernel.L3.ModuleInput
