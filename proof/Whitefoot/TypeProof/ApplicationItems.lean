module

public import Whitefoot.TypeProof.BindingTable
public import Whitefoot.TypeProof.ConstSources

/-! # Reading a prefix of a binding application

At the stable table, a successful read can be followed by any further
items. The same tokens are consumed, whatever suffix follows them.
-/

@[expose] public section


namespace Kernel.L3.BindingProjection

open Modules (TyW WTok Site)

variable {sc : NameScope} {pt : Point} {site : Site} {inside : Bool}
  {n fuel : Nat} {ts rest : TyW} {ws : List TyW} {xs : List TArg}

private theorem remaining (h : takeItems fuel n ts = some (ws, rest)) :
    rest.length ≤ ts.length := by
  rw [← Selection.partition_items h, List.length_append]
  omega

theorem take_more (h : takeItems fuel n ts = some (ws, rest)) (extra : TyW)
    {more : Nat} (le : ts.length ≤ more) :
    takeItems more n (ts ++ extra) = some (ws, rest ++ extra) := by
  induction fuel generalizing n ts rest ws more with
  | zero =>
    cases n <;> simp [takeItems] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [takeItems]
  | succ fuel ih =>
    cases n with
    | zero =>
      simp [takeItems] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [takeItems]
    | succ n =>
      cases ts with
      | nil => cases h
      | cons tok ts =>
        cases more with
        | zero => simp at le
        | succ more =>
          have bound := Nat.le_of_succ_le_succ le
          simp only [takeItems] at h
          split at h
          · contradiction
          next subs r first =>
            split at h
            · contradiction
            next others tail second =>
              cases h
              have sub := ih first bound
              have tailEq := ih second (Nat.le_trans (remaining first) bound)
              simp only [List.cons_append, takeItems, sub, tailEq]

/-- A table read leaves its input memo untouched. -/
def Runs {α : Type} (a : ItemElab α) (x : α) : Prop :=
  ∀ m, a.run m = .ok (x, m)

theorem Runs.ret {α : Type} (x : α) : Runs (pure x) x := fun _ => rfl

theorem Runs.bind {α β : Type} {a : ItemElab α} {b : α → ItemElab β} {x : α} {y : β}
    (first : Runs a x) (next : Runs (b x) y) : Runs (a >>= b) y := by
  intro m
  rw [StateT.run_bind, first]
  exact next m

private theorem split_run {α β : Type} {m m' : Memo}
    {a : ItemElab α} {b : α → ItemElab β} {y : β}
    (ok : (a >>= b).run m = .ok (y, m')) :
    ∃ x mid, a.run m = .ok (x, mid) ∧ (b x).run mid = .ok (y, m') := by
  rw [StateT.run_bind] at ok
  cases h : a.run m with
  | error => rw [h] at ok; cases ok
  | ok pair => rw [h] at ok; exact ⟨pair.1, pair.2, rfl, ok⟩

abbrev scan (sc : NameScope) (pt : Point) (site : Site) (inside : Bool) :=
  shapeItems (read (stable sc)) sc pt site inside

structure Parsed (sc : NameScope) (pt : Point) (site : Site) (inside : Bool)
    (n : Nat) (ts : TyW) (xs : List TArg) (rest : TyW) : Prop where
  bound : rest.length ≤ ts.length
  run : ∀ fuel, ts.length < fuel → Runs (scan sc pt site inside fuel n ts) (xs, rest)

theorem Parsed.nil (ts : TyW) : Parsed sc pt site inside 0 ts [] ts :=
  ⟨Nat.le_refl _, fun f _ => by cases f <;> exact Runs.ret _⟩

/-- A continuation may consume any number of additional items from
the remainder and an arbitrary new suffix. -/
def Continues (sc : NameScope) (pt : Point) (site : Site) (inside : Bool)
    (n : Nat) (ts : TyW) (xs : List TArg) (rest : TyW) : Prop :=
  ∀ (extra : TyW) {more ys tail}, Parsed sc pt site inside more (rest ++ extra) ys tail →
    Parsed sc pt site inside (n + more) (ts ++ extra) (xs ++ ys) tail

theorem Continues.replay (h : Continues sc pt site inside n ts xs rest) (extra : TyW) :
    Parsed sc pt site inside n (ts ++ extra) xs (rest ++ extra) := by
  simpa only [Nat.add_zero, List.append_nil] using h extra (Parsed.nil _)

private theorem after_head {tok : WTok} {zs : List TArg} {r : TyW}
    (sub : r.length ≤ ts.length) (next : Parsed sc pt site inside n r xs rest)
    (step : ∀ f, ts.length < f →
      Runs (scan sc pt site inside (f + 1) (n + 1) (tok :: ts)) (zs, rest)) :
    Parsed sc pt site inside (n + 1) (tok :: ts) zs rest := by
  refine ⟨Nat.le_trans (Nat.le_trans next.bound sub) (Nat.le_succ _), ?_⟩
  intro f hf
  cases f with
  | zero => omega
  | succ f => exact step f (Nat.lt_of_succ_lt_succ hf)

/-- Replay an existing success. This also handles hidden children of
an atom whose elaborated type has no arguments of its own. -/
theorem continues {m m' : Memo}
    (ok : (scan sc pt site inside fuel n ts).run m = .ok ((xs, rest), m')) :
    Continues sc pt site inside n ts xs rest := by
  unfold scan at ok
  induction fuel generalizing inside n ts xs rest m m' with
  | zero =>
    cases n with
    | zero => cases ok; intro extra more ys tail next; simpa using next
    | succ => cases ok
  | succ fuel ih =>
    cases n with
    | zero => cases ok; intro extra more ys tail next; simpa using next
    | succ n =>
      cases ts with
      | nil => cases ok
      | cons tok ts =>
        rw [shapeItems.eq_def] at ok
        intro extra more ys tail next
        rw [Nat.succ_add, List.cons_append]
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
            have right := ih got extra next
            apply after_head (Nat.le_refl _) right
            intro f hf
            simp only [scan, shapeItems, ec, pure_bind]
            exact Runs.bind (right.run f hf) (Runs.ret _)
        | prim kw =>
          dsimp only at ok
          cases e : primTy kw with
          | none => rw [e] at ok; cases ok
          | some t =>
            rw [e] at ok
            obtain ⟨⟨as, r⟩, mid, got, done⟩ := split_run ok
            cases done
            have right := ih got extra next
            apply after_head (Nat.le_refl _) right
            intro f hf
            simp only [scan, shapeItems, e]
            exact Runs.bind (right.run f hf) (Runs.ret _)
        | run =>
          dsimp only at ok
          obtain ⟨⟨es, r⟩, mid, sub, ok⟩ := split_run ok
          dsimp only at ok
          obtain ⟨⟨as, t⟩, last, got, done⟩ := split_run ok
          dsimp only at done
          split at done
          · cases done
            have left := (ih sub).replay extra
            have right := ih got extra next
            apply after_head left.bound right
            intro f hf
            rw [scan, shapeItems]
            apply Runs.bind (left.run f hf)
            exact Runs.bind (right.run f (Nat.lt_of_le_of_lt left.bound hf)) (Runs.ret _)
          · cases done
        | fnArg q k =>
          dsimp only at ok
          split at ok
          · rename_i items r take
            split at ok
            · rename_i args
              subst inside
              have right := ih ok extra next
              have le : (r ++ extra).length ≤ (ts ++ extra).length := by
                simp only [List.length_append]
                exact Nat.add_le_add_right (remaining take) _
              apply after_head le right
              intro f hf
              rw [scan, shapeItems]
              have bound : ts.length ≤ f + 1 := by simp only [List.length_append] at hf; omega
              simp only [take_more take extra bound, ↓reduceIte]
              exact right.run _ (Nat.lt_of_le_of_lt le hf)
            · cases ok
          · cases ok
        | name q k =>
          dsimp only at ok
          split at ok
          · rename_i u b target
            split at ok
            · cases ok
            · rename_i arity
              obtain ⟨own, mid, child, ok⟩ := split_run ok
              obtain ⟨⟨as, r⟩, last, got, done⟩ := split_run ok
              cases done
              have right := ih got extra next
              apply after_head (Nat.le_refl _) right
              intro f hf
              simp only [scan, shapeItems, target, arity, List.append_assoc]
              have known : Runs (read (stable sc) u b) own :=
                fun _ => read_ok.mpr ⟨(read_ok.mp child).1, rfl⟩
              exact Runs.bind known (Runs.bind (right.run f hf) (Runs.ret _))
          · rename_i u d target
            split at ok
            · rename_i items r take
              split at ok
              · cases ok
              · rename_i gi g introEq
                obtain ⟨⟨as, t⟩, mid, got, done⟩ := split_run ok
                cases done
                have right := ih got extra next
                have le : (r ++ extra).length ≤ (ts ++ extra).length := by
                  simp only [List.length_append]
                  exact Nat.add_le_add_right (remaining take) _
                apply after_head le right
                intro f hf
                have bound : ts.length ≤ f + 1 := by simp only [List.length_append] at hf; omega
                simp only [scan, shapeItems, target, take_more take extra bound, introEq, List.append_assoc]
                exact Runs.bind (right.run f (Nat.lt_of_le_of_lt le hf)) (Runs.ret _)
            · cases ok
          · rename_i target
            split at ok
            · cases ok
            · rename_i found lookupEq
              obtain ⟨⟨as, r⟩, mid, sub, ok⟩ := split_run ok
              dsimp only at ok
              obtain ⟨⟨moreArgs, t⟩, last, got, done⟩ := split_run ok
              cases done
              have left := (ih sub).replay extra
              have right := ih got extra next
              apply after_head left.bound right
              intro f hf
              simp only [scan, shapeItems, target, lookupEq]
              apply Runs.bind (left.run f hf)
              exact Runs.bind (right.run f (Nat.lt_of_le_of_lt left.bound hf)) (Runs.ret _)

end Kernel.L3.BindingProjection
