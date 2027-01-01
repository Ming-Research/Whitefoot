module

public import Whitefoot.Chapter6

/-! # Executable argument lists with a shared binding memo -/

@[expose] public section


namespace Kernel.L3.Scope

open Modules (Site TyW)
variable {sc : NameScope} {pt : Point} {s : Site}

/-- The binding memo is shared by siblings. Keep its initial value explicit
when splitting an expansion, and use the empty memo at a written root. -/
def fromMemo (sc : NameScope) (pt : Point) (s : Site) (m : BindingMemo)
    (ws : List TyW) : Option (List XArg) :=
  ((expandArgsAt (FullArguments.bound sc.p + 1) sc pt s ws).run m).1.1

theorem fromNil (m : BindingMemo) : fromMemo sc pt s m [] = some [] := by
  simp only [fromMemo, expandArgsAt_eq, List.mapM_nil]
  all_goals rfl

theorem fromCons {m m' : BindingMemo} {w : TyW}
    {v : Except (Option Modules.Rejection) (List XArg)}
    (step : (expandItemAt (FullArguments.bound sc.p + 1) sc pt s w).run m = (v, m')) (ws : List TyW) :
    fromMemo sc pt s m (w :: ws) =
      v.toOption.bind (fun xs => (fromMemo sc pt s m' ws).map (xs ++ ·)) := by
  let f := expandItemAt (FullArguments.bound sc.p + 1) sc pt s
  change (f w).run m = (v, m') at step
  have first : (((w :: ws).mapM f).run m).1 = v :: ((ws.mapM f).run m').1 := by
    rw [List.mapM_cons]
    change ((f w).run m).1 :: ((ws.mapM f).run ((f w).run m).2).1 = _
    rw [step]
  simp only [fromMemo, expandArgsAt_eq]
  change ((((w :: ws).mapM f).run m).1.mapM Except.toOption).map List.flatten =
    v.toOption.bind (fun xs =>
      ((((ws.mapM f).run m').1.mapM Except.toOption).map List.flatten).map (xs ++ ·))
  rw [first, List.mapM_cons]
  cases v <;> cases ((ws.mapM f).run m').1.mapM Except.toOption <;> rfl

theorem splitExpansion {m : BindingMemo} {w : TyW} {ws : List TyW} {xs : List XArg}
    (read : fromMemo sc pt s m (w :: ws) = some xs) :
    ∃ ys m' zs, (expandItemAt (FullArguments.bound sc.p + 1) sc pt s w).run m = (.ok ys, m') ∧
      fromMemo sc pt s m' ws = some zs ∧ xs = ys ++ zs := by
  cases step : (expandItemAt (FullArguments.bound sc.p + 1) sc pt s w).run m with
  | mk v next =>
    rw [fromCons step] at read
    cases v with
    | error => cases read
    | ok ys =>
      change (fromMemo sc pt s next ws).map (ys ++ ·) = some xs at read
      obtain ⟨zs, tail, rfl⟩ := Option.map_eq_some_iff.mp read
      refine ⟨ys, next, zs, ?_, tail, rfl⟩
      first | exact step | rfl

/-! ## The kinds of the positions -/

/-- `argumentKinds` from a given memo. -/
def kindsFrom (sc : NameScope) (pt : Point) (s : Site) (m : BindingMemo)
    (ws : List TyW) : Option (List Kind) :=
  (((ws.mapM fun w => itemKinds sc pt s w <$>
    expandItemAt (FullArguments.bound sc.p + 1) sc pt s w).run m).1.mapM id).map List.flatten

theorem kindsNil (m : BindingMemo) : kindsFrom sc pt s m [] = some [] := by
  simp only [kindsFrom, List.mapM_nil]
  all_goals rfl

theorem kindsCons {m m' : BindingMemo} {w : TyW}
    {v : Except (Option Modules.Rejection) (List XArg)}
    (step : (expandItemAt (FullArguments.bound sc.p + 1) sc pt s w).run m = (v, m')) (ws : List TyW) :
    kindsFrom sc pt s m (w :: ws) =
      (itemKinds sc pt s w v).bind (fun ks => (kindsFrom sc pt s m' ws).map (ks ++ ·)) := by
  let f := fun w => itemKinds sc pt s w <$> expandItemAt (FullArguments.bound sc.p + 1) sc pt s w
  have head : (f w).run m = (itemKinds sc pt s w v, m') := by
    change (itemKinds sc pt s w ((expandItemAt (FullArguments.bound sc.p + 1) sc pt s w).run m).1,
      ((expandItemAt (FullArguments.bound sc.p + 1) sc pt s w).run m).2) = _
    rw [step]
  have first : (((w :: ws).mapM f).run m).1 = itemKinds sc pt s w v :: ((ws.mapM f).run m').1 := by
    rw [List.mapM_cons]
    change ((f w).run m).1 :: ((ws.mapM f).run ((f w).run m).2).1 = _
    rw [head]
  change ((((w :: ws).mapM f).run m).1.mapM id).map List.flatten =
    (itemKinds sc pt s w v).bind (fun ks =>
      ((((ws.mapM f).run m').1.mapM id).map List.flatten).map (ks ++ ·))
  rw [first, List.mapM_cons]
  cases itemKinds sc pt s w v <;> cases ((ws.mapM f).run m').1.mapM id <;> rfl

/-- A list that expands has the kinds of its arguments. -/
theorem kindsOf {m : BindingMemo} {ws : List TyW} {xs : List XArg}
    (read : fromMemo sc pt s m ws = some xs) :
    kindsFrom sc pt s m ws = some (xs.map XArg.kindOf) := by
  induction ws generalizing m xs with
  | nil =>
    rw [fromNil] at read
    cases read
    exact kindsNil m
  | cons w ws ih =>
    obtain ⟨ys, m', zs, step, rest, rfl⟩ := splitExpansion read
    rw [kindsCons step, ih rest]
    simp only [itemKinds, Option.bind_some, Option.map_some, List.map_append]

theorem argumentKinds_of {ws : List TyW} {xs : List XArg}
    (read : (expandArgs sc pt s ws).1 = some xs) :
    argumentKinds sc pt s ws = some (xs.map XArg.kindOf) :=
  kindsOf (m := []) read

/-- A list that expands and has no mismatch agrees with the header. -/
theorem kindsAgree_of {ws : List TyW} {xs : List XArg} {ps : List XParam}
    (read : (expandArgs sc pt s ws).1 = some xs)
    (agree : ∀ ks, kindMismatch sc pt s ws (ps.map kindOf) = some ks → False) :
    kindsAgree ps xs = true := by
  cases e : kindsAgree ps xs with
  | true => rfl
  | false =>
    unfold kindsAgree at e
    refine (agree (xs.map XArg.kindOf) ?_).elim
    simp only [kindMismatch, argumentKinds_of read, e, Bool.false_eq_true, ↓reduceIte]

/-! ## Shapes -/

theorem oneType {t : Ty} {w : TyW} (read : shapeTy sc pt s w = .ok t) :
    shapeArgs sc pt s false 1 w = .ok ([.ty t], []) := by
  unfold shapeTy at read
  split at read <;> cases read
  assumption

/-- The contiguous spelling can only elaborate with the unpaged tag. -/
theorem contiguous {t : Ty} {rest : TyW}
    (read : shapeTy sc pt s (.run :: rest) = .ok t) :
    ∃ u, t = .run false u ∧ shapeTy sc pt s rest = .ok u := by
  have get := oneType read
  simp only [shapeArgs, List.length_cons, shapeItems, StateT.run_bind] at get
  let binding := fun r b => bindingShapes (FullArguments.bound sc.p) sc r b
  cases e : (shapeItems binding sc pt s false (rest.length + 1) 1 rest).run [] with
  | error => rw [e] at get; cases get
  | ok data =>
    obtain ⟨⟨es, tail⟩, memo⟩ := data
    rw [e] at get
    rcases es with _ | ⟨x, es⟩
    · cases get
    cases x <;> cases es <;> cases get
    refine ⟨_, rfl, ?_⟩
    simp only [shapeTy, shapeArgs]
    rw [e]
    rfl

theorem contiguous_shape {t : Ty} {w : TyW} (read : shapeTy sc pt s w = .ok t) :
    shapeTy sc pt s (.run :: w) = .ok (.run false t) := by
  have arg := oneType read
  simp only [shapeArgs] at arg
  simp only [shapeTy, shapeArgs, List.length_cons, shapeItems, StateT.run_bind]
  let binding := fun r b => bindingShapes (FullArguments.bound sc.p) sc r b
  cases step : (shapeItems binding sc pt s false (w.length + 1) 1 w).run [] with
  | error => rw [step] at arg; cases arg
  | ok pair =>
    obtain ⟨⟨es, rest⟩, memo⟩ := pair
    rw [step] at arg
    cases arg
    first | rfl | (rw [step] <;> rfl)

end Kernel.L3.Scope
