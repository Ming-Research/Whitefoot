module

public import Whitefoot.References

/-!
# Scope and liveness without the derivation (OWN-17, SET-1, STOR-3)

Which bindings are in scope and live at a node of a body, from the events
alone. Chapter 7's analysis asks the derivation whether a reference is still
valid, and refuses an event over one that is not. Where it refuses nothing, its
scope and liveness are these (`analyzeBody_life`), whatever the derivation
answers. So the releases an edge owes can be read off a body before any answer
is known.
-/

@[expose] public section


namespace Kernel.ReadBodies

/-- The own-mode bindings in scope, in declaration order, and those that are
live [OWN-17]. -/
structure Life where
  scope : List String := []
  live : List String := []
  deriving DecidableEq, Repr

namespace Life

/-- A binding comes into scope live. -/
def bind (s : Life) (x : String) : Life :=
  { scope := if s.scope.contains x then s.scope else s.scope ++ [x]
    live := if s.live.contains x then s.live else s.live ++ [x] }

def kill (s : Life) (x : String) : Life := { s with live := s.live.erase x }

/-- Bindings leave scope. -/
def exit (s : Life) (names : List String) : Life :=
  { scope := s.scope.filter (!names.contains ·), live := s.live.filter (!names.contains ·) }

end Life

variable {Ty : Type} [DecidableEq Ty]

/-- The own-mode binding a written place lies in, if it lies in one. -/
def rootOf (b : Body Ty) (p : RPlace Ty) : Option String :=
  match p.root with
  | .binding x => if b.isOwn x && !p.steps.contains .deref then some x else none
  | _ => none

/-- An operand is used: a consumption ends its whole owner [OWN-16]. -/
def Life.use (b : Body Ty) (s : Life) : Leaf Ty → Life
  | .use p .move => match rootOf b p with
    | some x => s.kill x
    | none => s
  | _ => s

/-- An argument is evaluated. -/
def Life.arg (b : Body Ty) (s : Life) : Arg Ty → Life
  | .own l => s.use b l
  | .ref _ => s

/-- A place is assigned: one that is a complete dead binding is live again
[SET-1]. -/
def Life.assign (b : Body Ty) (s : Life) (p : RPlace Ty) : Life :=
  match rootOf b p with
  | some x => if s.live.contains x then s else if p.steps.isEmpty then s.bind x else s
  | none => s

/-- What an event that nothing refuses does to scope and liveness. -/
def Life.step (b : Body Ty) (s : Life) : Ev Ty → Life
  | .init x v | .share x v _ => (v.leaves.foldl (Life.use b) s).bind x
  | .assign p v => (v.leaves.foldl (Life.use b) s).assign b p
  | .update _ _ args _ => args.foldl (Life.arg b) s
  | .select l _ bs _ | .destructure l bs _ => bs.foldl (fun s x => s.bind x.1) (s.use b l)
  | .call _ args _ dests _ => dests.foldl Life.bind (args.foldl (Life.arg b) s)
  | .ret vs _ => (vs.flatMap Src.leaves).foldl (Life.use b) s
  | .pop _ x | .joinOne x | .input x _ | .handle x _ => s.bind x
  | .close x y => (s.use b (.use (wholeOf y) .move)).bind x
  | .start _ args _ => args.foldl (Life.use b) s
  | .scopeExit scopes => s.exit scopes.flatten
  | _ => s

/-- A move removes the value from the live list but leaves the binding
in scope. An exit after that move removes the name from the scope too. -/
theorem Life.spent_exit (b : Body Ty) (s : Life) (x : String) (names : List String)
    (bound : x ∈ s.scope) (ending : x ∈ names) :
    x ∈ (s.kill x).scope ∧ x ∉ ((s.kill x).step b (.scopeExit (names.map ([·])))).scope ∧
      x ∉ ((s.kill x).step b (.scopeExit (names.map ([·])))).live := by
  have flat : ∀ xs : List String, (xs.map ([·])).flatten = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.flatten_cons, ih]; rfl
  refine ⟨bound, ?_, ?_⟩ <;> simp only [Life.step, Life.exit, flat] <;>
    intro mem <;> simpa [ending] using (List.mem_filter.mp mem).2

/-- Scope and liveness at a function's entry. -/
def Life.entry (b : Body Ty) : Life :=
  b.params.foldl (fun s x => match x.2.2 with
    | .own => s.bind x.1
    | .ref => s) {}

/-- Scope and liveness where two edges meet. -/
def Life.meet (a b : Life) : Life :=
  { scope := a.scope.filter b.scope.contains, live := a.live.filter b.live.contains }

def Life.join : List Life → Life
  | [] => {}
  | s :: rest => rest.foldl Life.meet s

/-- Scope and liveness on entry to each node of a body and after it. -/
structure LifePass where
  ins : List (Option Life)
  outs : List (Option Life)

def LifePass.step (b : Body Ty) (acc : LifePass) (j : Nat) : LifePass :=
  let s := if j == 0 then Life.entry b else Life.join ((preds b j).filterMap fun i => (acc.outs[i]?).bind id)
  let node : Node Ty := (b.nodes[j]?).getD {}
  { ins := acc.ins.set j (some s), outs := acc.outs.set j (some (node.evs.foldl (Life.step b) s)) }

/-- One forward pass over the body. -/
def lifeOf (b : Body Ty) : LifePass :=
  (List.range b.nodes.length).foldl (LifePass.step b)
    { ins := List.replicate b.nodes.length none, outs := List.replicate b.nodes.length none }

/-! ## The analysis has the same scope and liveness -/

/-- The scope and liveness of a state of the analysis. -/
def lifeIn (s : AState Ty) : Life := { scope := s.scope, live := s.live }

omit [DecidableEq Ty] in
private theorem fold_keep {α : Type} {f : AState Ty → α → AState Ty} {g : Life → α → Life}
    (h : ∀ s a, lifeIn (f s a) = g (lifeIn s) a) : ∀ (xs : List α) (s : AState Ty),
    lifeIn (xs.foldl f s) = xs.foldl g (lifeIn s)
  | [], _ => rfl
  | a :: xs, s => by
    rw [List.foldl_cons, List.foldl_cons, fold_keep h xs, h]

omit [DecidableEq Ty] in
private theorem fold_same {α : Type} {f : AState Ty → α → AState Ty} (h : ∀ s a, lifeIn (f s a) = lifeIn s) :
    ∀ (xs : List α) (s : AState Ty), lifeIn (xs.foldl f s) = lifeIn s
  | [], _ => rfl
  | a :: xs, s => by
    rw [List.foldl_cons, fold_same h xs, h]

omit [DecidableEq Ty] in
/-- A fold that collects rejections and ends with none met none, and each of
its steps changed scope and liveness as `g` does. -/
private theorem fold_clean {α : Type} {F : AState Ty × List OwnRejection → α → AState Ty × List OwnRejection}
    {step : AState Ty → α → AState Ty × List OwnRejection} {g : Life → α → Life}
    (hF : ∀ acc a, F acc a = ((step acc.1 a).1, acc.2 ++ (step acc.1 a).2))
    (hs : ∀ s a, (step s a).2 = [] → lifeIn (step s a).1 = g (lifeIn s) a) :
    ∀ (xs : List α) (acc : AState Ty × List OwnRejection), (xs.foldl F acc).2 = [] →
      acc.2 = [] ∧ lifeIn (xs.foldl F acc).1 = xs.foldl g (lifeIn acc.1)
  | [], _, h => ⟨h, rfl⟩
  | a :: xs, acc, h => by
    obtain ⟨h1, h2⟩ := fold_clean hF hs xs (F acc a) h
    rw [hF] at h1
    obtain ⟨before, now⟩ := List.append_eq_nil_iff.mp h1
    refine ⟨before, ?_⟩
    rw [List.foldl_cons, List.foldl_cons, h2, hF, hs _ _ now]

private theorem write_life (c : Ctx Ty) (s : AState Ty) (p : RPlace Ty) : lifeIn (writeEffect c s p) = lifeIn s := by
  unfold writeEffect
  show lifeIn (ite _ _ _) = _
  split
  · rfl
  · refine fold_same (fun _ _ => ?_) _ _
    rfl

/-- A window operation ends references only. -/
private theorem window_life (c : Ctx Ty) (s : AState Ty) (x : RPlace Ty) (w : Ty) (keeps : Loc Ty → Loc Ty → Bool) :
    lifeIn (endWindowRefs c s x w keeps) = lifeIn s := by
  show lifeIn ((resolve s x).foldl (fun s xl =>
    s.invalidate c (.other fun t => intoWindow c w xl t && !keeps xl t) "a window operation ended its bound") s) = _
  refine fold_same (fun _ _ => ?_) _ _
  rfl

private theorem consume_life (c : Ctx Ty) (s : AState Ty) (p : RPlace Ty) :
    lifeIn (consumeEffect c s p) = (lifeIn s).use c.body (.use p .move) := by
  have root : ownRoot c p = rootOf c.body p := rfl
  show _ = match rootOf c.body p with
    | some x => (lifeIn s).kill x
    | none => lifeIn s
  unfold consumeEffect
  rw [root]
  cases rootOf c.body p with
  | some x => rfl
  | none =>
    show lifeIn ((resolve s p).foldl (fun s l =>
      s.invalidate c (.consume l) "a consumption of a prefix of its path") s) = _
    refine fold_same (fun _ _ => ?_) _ _
    rfl

private theorem leaf_life (c : Ctx Ty) (s : AState Ty) (l : Leaf Ty) (h : (useLeaf c s l).2 = []) :
    lifeIn (useLeaf c s l).1 = (lifeIn s).use c.body l := by
  cases l with
  | lit v => rfl
  | use p sp =>
    unfold useLeaf at h ⊢
    cases ha : accessRejection c s p with
    | some r => simp [ha] at h
    | none =>
      cases sp with
      | bare =>
        simp only [ha]
        rfl
      | move =>
        cases hb : consumeRejection c p with
        | some r => simp [ha, hb] at h
        | none =>
          cases hd : countedRejection c c.counted ((resolve s p).map Loc.root) with
          | some r => simp [ha, hb, hd] at h
          | none =>
            simp only [ha, hb, hd]
            exact consume_life c s p

private theorem leaves_life (c : Ctx Ty) (s : AState Ty) (ls : List (Leaf Ty)) (h : (useLeaves c s ls).2 = []) :
    lifeIn (useLeaves c s ls).1 = ls.foldl (Life.use c.body) (lifeIn s) :=
  (fold_clean (F := fun (s, rs) l => let (s', rs') := useLeaf c s l; (s', rs ++ rs'))
    (fun _ _ => rfl) (fun s l => leaf_life c s l) ls (s, []) h).2

private theorem bind_life (c : Ctx Ty) (s : AState Ty) (x : String) :
    lifeIn ((writeEffect c s (wholeOf x)).bind x) = (lifeIn s).bind x := by
  show (lifeIn (writeEffect c s (wholeOf x))).bind x = _
  rw [write_life]

/-- One argument of a call. -/
def argStep (c : Ctx Ty) (s : AState Ty) : Arg Ty → AState Ty × List OwnRejection
  | .own l => useLeaf c s l
  | .ref p => (s, (formationRejection c s p).toList)

private theorem call_life (c : Ctx Ty) (s : AState Ty) (args : List (Arg Ty)) (writes : List (RPlace Ty))
    (dests : List String) (h : (callStep c s args writes dests).2 = []) :
    lifeIn (callStep c s args writes dests).1 = dests.foldl Life.bind (args.foldl (Life.arg c.body) (lifeIn s)) := by
  unfold callStep at h ⊢
  generalize hr : args.foldl (fun (s, rs) a =>
    match a with
    | Arg.own l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')
    | Arg.ref p => (s, rs ++ (formationRejection c s p).toList)) (s, ([] : List OwnRejection)) = r at h ⊢
  obtain ⟨s1, rs⟩ := r
  have clean : rs = [] := (List.append_eq_nil_iff.mp h).1
  have used := (fold_clean (step := argStep c) (g := Life.arg c.body)
    (F := fun (s, rs) a => match a with
      | Arg.own l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')
      | Arg.ref p => (s, rs ++ (formationRejection c s p).toList))
    (fun _ a => by cases a <;> rfl)
    (fun s a ha => by
      cases a with
      | own l => exact leaf_life c s l ha
      | ref p => rfl) args (s, []) (by rw [hr]; exact clean)).2
  rw [hr] at used
  refine (fold_keep (fun s x => bind_life c s x) dests _).trans
    (congrArg (fun l => dests.foldl Life.bind l) ?_)
  refine (fold_same (fun s x => ?_) _ _).trans ((fold_same (fun s p => write_life c s p) _ _).trans used)
  obtain ⟨x, w, k⟩ := x
  exact window_life c s x w _

private theorem target_life {c : Ctx Ty} {s : AState Ty} {p : RPlace Ty} {j : AssignTarget}
    (h : targetJudgment c s p = j) :
    (∀ x, j = .reinit x → (lifeIn s).assign c.body p = (lifeIn s).bind x) ∧
      (j = .displaces → (lifeIn s).assign c.body p = lifeIn s) := by
  have root : ownRoot c p = rootOf c.body p := rfl
  unfold targetJudgment at h
  unfold Life.assign
  dsimp only at h
  rw [root] at h
  generalize rootOf c.body p = o at h ⊢
  cases o with
  | none =>
    refine ⟨fun x e => ?_, fun _ => rfl⟩
    subst e
    dsimp only at h
    repeat' split at h
    all_goals cases h
  | some x =>
    dsimp only at h ⊢
    cases hl : s.live.contains x with
    | true =>
      have e : (lifeIn s).live.contains x = true := hl
      rw [ite_eq_left hl] at h
      rw [ite_eq_left e]
      refine ⟨fun x e => ?_, fun _ => rfl⟩
      subst e
      repeat' split at h
      all_goals cases h
    | false =>
      have e : (lifeIn s).live.contains x = false := hl
      rw [ite_eq_right (Bool.eq_false_iff.mp hl)] at h
      rw [ite_eq_right (Bool.eq_false_iff.mp e)]
      cases he : p.steps.isEmpty with
      | true =>
        rw [ite_eq_left he] at h
        subst h
        rw [ite_eq_left rfl]
        exact ⟨fun y e => (by cases e; rfl), fun e => (by cases e)⟩
      | false =>
        rw [ite_eq_right (Bool.eq_false_iff.mp he)] at h
        subst h
        exact ⟨fun y e => (by cases e), fun e => (by cases e)⟩

private theorem ref_life (c : Ctx Ty) (s : AState Ty) (r : String) (p : RPlace Ty) :
    lifeIn (formRef c s r p).1 = lifeIn s := by
  unfold formRef
  split <;> rfl

/-- The end of an assignment to `p`: `held` refuses the place, `j` judges the
target. -/
def assignEnd (c : Ctx Ty) (p : RPlace Ty) (s : AState Ty) (rs : List OwnRejection)
    (held : Option OwnRejection) (j : AssignTarget) : AState Ty × List OwnRejection :=
  match held with
  | some r => (s, rs ++ [r])
  | none =>
    match j with
    | .rejected r => (s, rs ++ [r])
    | .reinit x => (writeEffect c (s.bind x) p, rs)
    | .displaces => (writeEffect c s p, rs)

private theorem assignEnd_life {c : Ctx Ty} {p : RPlace Ty} {s : AState Ty} {rs : List OwnRejection}
    {held : Option OwnRejection} {j : AssignTarget}
    (target : targetJudgment c s p = j)
    (h : (assignEnd c p s rs held j).2 = []) :
    rs = [] ∧ lifeIn (assignEnd c p s rs held j).1 = (lifeIn s).assign c.body p := by
  cases held with
  | some r => exact (List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2).elim
  | none =>
    cases j with
    | rejected r => exact (List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2).elim
    | reinit x => exact ⟨h, (write_life c (s.bind x) p).trans ((target_life target).1 x rfl).symm⟩
    | displaces => exact ⟨h, (write_life c s p).trans ((target_life target).2 rfl).symm⟩

private theorem assign_eq (c : Ctx Ty) (s : AState Ty) (p : RPlace Ty) (v : Src Ty) :
    evStep c s (.assign p v) =
      assignEnd c p (useLeaves c s v.leaves).1 (useLeaves c s v.leaves).2
        (if (holderOf c p).isSome then accessRejection c (useLeaves c s v.leaves).1 p
          else keyRejection c (useLeaves c s v.leaves).1 p)
        (targetJudgment c (useLeaves c s v.leaves).1 p) := by
  simp only [evStep, assignEnd]
  generalize useLeaves c s v.leaves = u
  obtain ⟨s1, rs⟩ := u
  dsimp only
  generalize (if (holderOf c p).isSome then accessRejection c s1 p else keyRejection c s1 p) = held
  generalize targetJudgment c s1 p = j
  cases held with
  | some r => rfl
  | none => cases j <;> rfl

/-- One event that nothing refuses. -/
theorem evStep_life (c : Ctx Ty) (s : AState Ty) (e : Ev Ty) (h : (evStep c s e).2 = []) :
    lifeIn (evStep c s e).1 = (lifeIn s).step c.body e := by
  cases e with
  | init x v => exact (bind_life c _ x).trans (congrArg (Life.bind · x) (leaves_life c s _ h))
  | share x v t => exact (bind_life c _ x).trans (congrArg (Life.bind · x) (leaves_life c s _ h))
  | assign p v =>
    rw [assign_eq] at h ⊢
    obtain ⟨clean, done⟩ := assignEnd_life rfl h
    exact done.trans (congrArg (fun l => Life.assign c.body l p) (leaves_life c s v.leaves clean))
  | update p f args writes =>
    have called := call_life c s args writes []
    unfold evStep at h ⊢
    cases ha : accessRejection c s p with
    | some r => simp [ha] at h
    | none =>
      simp only [ha] at h ⊢
      generalize callStep c s args writes [] = r at h called ⊢
      obtain ⟨s1, rs⟩ := r
      dsimp only at h called ⊢
      cases hb : placeRejection c s1 p with
      | some r => simp [hb] at h
      | none =>
        simp only [hb] at h ⊢
        exact (write_life c s1 p).trans (called h)
  | swap p q =>
    unfold evStep at h ⊢
    cases ha : swapOperandRejection c s p with
    | some r => simp [ha] at h
    | none =>
      cases hb : swapOperandRejection c s q with
      | some r => simp [ha, hb] at h
      | none =>
        simp only [ha, hb]
        exact (write_life c _ q).trans (write_life c s p)
  | prepareRef _ => rfl
  | read p => rfl
  | formRef r p => exact ref_life c s r p
  | formRange r b lo hi =>
    show lifeIn (formRange c s r b lo hi).1 = _
    unfold formRange
    split
    · rfl
    · exact ref_life c s r _
  | formEntries r m keys i =>
    unfold evStep
    dsimp only
    split <;> rfl
  | test p v => rfl
  | selectRef p v bs =>
    unfold evStep at h ⊢
    cases ha : accessRejection c s p with
    | some r => simp [ha] at h
    | none =>
      simp only [ha]
      unfold selectRef
      refine fold_same (fun _ _ => ?_) _ _
      rfl
  | select l v bs cov =>
    have used := leaf_life c s l (List.append_eq_nil_iff.mp h).1
    exact (fold_keep (g := fun s x => s.bind x.1) (fun s x => bind_life c s x.1) bs _).trans
      (congrArg (fun l => bs.foldl (fun s x => s.bind x.1) l) used)
  | destructure l bs cov =>
    have used := leaf_life c s l (List.append_eq_nil_iff.mp h).1
    exact (fold_keep (g := fun s x => s.bind x.1) (fun s x => bind_life c s x.1) bs _).trans
      (congrArg (fun l => bs.foldl (fun s x => s.bind x.1) l) used)
  | call f args writes dests tail => exact call_life c s args writes dests h
  | ret vs r =>
    cases r with
    | some p => exact (List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2).elim
    | none => exact leaves_life c s _ h
  | storeRef r into => rfl
  | pop b x =>
    unfold evStep popStep at h ⊢
    cases ha : accessRejection c s b with
    | some r => simp [ha] at h
    | none =>
      simp only [ha]
      split
      · refine (bind_life c _ x).trans (congrArg (Life.bind · x) ?_)
        exact window_life c s b _ _
      · exact (bind_life c _ x).trans rfl
  | scopeExit scopes => rfl
  | branch p => rfl
  | start f args dest => exact leaves_life c s args h
  | join => rfl
  | joinOne x => exact bind_life c s x
  | input x t => exact bind_life c s x
  | handle x p => exact bind_life c s x
  | close x y =>
    have used := leaves_life c s [.use (wholeOf y) .move] h
    exact (bind_life c _ x).trans (congrArg (Life.bind · x) used)
  | atomicBegin x p g =>
    show lifeIn ((g.named x p).foldl (fun s y => s.bindRef y.1 [.path ⟨.state y.1, []⟩]) s) = _
    refine fold_same (fun _ _ => ?_) _ _
    rfl
  | atomicEnd x => rfl
  | decide p claim => rfl

omit [DecidableEq Ty] in
private theorem entry_life (b : Body Ty) : lifeIn (entryState b) = Life.entry b := by
  unfold entryState Life.entry
  refine fold_keep (g := fun s x => match x.2.2 with
    | .own => s.bind x.1
    | .ref => s) (fun s x => ?_) b.params {}
  obtain ⟨x, t, m⟩ := x
  cases m <;> rfl

omit [DecidableEq Ty] in
private theorem join_life (c : Ctx Ty) (ps : List (AState Ty)) :
    lifeIn (joinLive c ps).1 = Life.join (ps.map lifeIn) := by
  cases ps with
  | nil => rfl
  | cons s rest =>
    show lifeIn (rest.foldl _ (s, [])).1 = (rest.map lifeIn).foldl Life.meet (lifeIn s)
    generalize ([] : List OwnRejection) = rs
    induction rest generalizing s rs with
    | nil => rfl
    | cons a rest ih =>
      rw [List.foldl_cons, List.map_cons, List.foldl_cons]
      exact ih _ _

private theorem input_life (c : Ctx Ty) (ps : List (AState Ty)) (summary : List (Holder Ty)) :
    lifeIn (passInput c ps summary).1 =
      if c.node == 0 then Life.entry c.body else Life.join (ps.map lifeIn) := by
  unfold passInput
  split
  · exact entry_life c.body
  · exact join_life c ps

private theorem events_life (c : Ctx Ty) (s : AState Ty) (es : List (Ev Ty)) (h : (passEvents c s es).2 = []) :
    lifeIn (passEvents c s es).1 = es.foldl (Life.step c.body) (lifeIn s) :=
  (fold_clean (fun _ _ => rfl) (fun s e => evStep_life c s e) es (s, []) h).2

/-- A pass of the analysis has the scope and liveness of a pass of its own. -/
def Agree (a : PassOut Ty) (l : LifePass) : Prop :=
  a.ins.map (Option.map lifeIn) = l.ins ∧ a.outs.map (Option.map lifeIn) = l.outs

private theorem step_life (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : List (Nat × List (Holder Ty))) (acc : PassOut Ty) (l : LifePass) (j : Nat) (agree : Agree acc l)
    (h : (passStep tc pr b extra acc j).rejections = []) :
    acc.rejections = [] ∧ Agree (passStep tc pr b extra acc j) (LifePass.step b l j) := by
  obtain ⟨ins, outs⟩ := agree
  obtain ⟨before, after⟩ := List.append_eq_nil_iff.mp h
  have before := (List.append_eq_nil_iff.mp before).1
  let c : Ctx Ty := { tc, pr, body := b, node := j, counted := countedAt b j }
  let ps := (preds b j).filterMap fun i => (acc.outs[i]?).bind id
  have lookup : ∀ i : Nat, ((acc.outs[i]?).bind id).map lifeIn = (l.outs[i]?).bind id := by
    intro i
    rw [← outs, List.getElem?_map]
    cases acc.outs[i]? with
    | none => rfl
    | some o => cases o <;> rfl
  have same : ps.map lifeIn = (preds b j).filterMap fun i => (l.outs[i]?).bind id := by
    rw [List.map_filterMap]
    exact congrArg (fun f : Nat → Option Life => (preds b j).filterMap f) (funext lookup)
  have start : lifeIn (passInput c ps (summaryAt extra j)).1 =
      if j == 0 then Life.entry b
      else Life.join ((preds b j).filterMap fun i => (l.outs[i]?).bind id) := by
    rw [input_life, same]
  have finish := events_life c (passInput c ps (summaryAt extra j)).1 ((b.nodes[j]?).getD {}).evs after
  rw [start] at finish
  refine ⟨before, ?_, ?_⟩
  · show (acc.ins.set j (some (passInput c ps (summaryAt extra j)).1)).map (Option.map lifeIn) = _
    rw [List.map_set, ins]
    exact congrArg (fun s => l.ins.set j (some s)) start
  · show (acc.outs.set j (some (passEvents c (passInput c ps (summaryAt extra j)).1
      ((b.nodes[j]?).getD {}).evs).1)).map (Option.map lifeIn) = _
    rw [List.map_set, outs]
    exact congrArg (fun s => l.outs.set j (some s)) finish

private theorem steps_life (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : List (Nat × List (Holder Ty))) : ∀ (js : List Nat) (acc : PassOut Ty) (l : LifePass), Agree acc l →
      (js.foldl (passStep tc pr b extra) acc).rejections = [] →
      acc.rejections = [] ∧ Agree (js.foldl (passStep tc pr b extra) acc) (js.foldl (LifePass.step b) l)
  | [], _, _, agree, h => ⟨h, agree⟩
  | j :: js, acc, l, agree, h => by
    -- A rejection stays, so the step itself made none.
    have clean : ∀ (js : List Nat) (acc : PassOut Ty),
        (js.foldl (passStep tc pr b extra) acc).rejections = [] → acc.rejections = [] := by
      intro js
      induction js with
      | nil => exact fun _ h => h
      | cons i js ih =>
        intro acc h
        have := ih _ h
        exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp this).1).1
    obtain ⟨before, next⟩ := step_life tc pr b extra acc l j agree (clean js _ h)
    exact ⟨before, (steps_life tc pr b extra js _ _ next h).2⟩

/-- A pass that rejects nothing has the scope and liveness of `lifeOf`. -/
theorem runPass_life (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : List (Nat × List (Holder Ty))) (h : (runPass tc pr b extra).rejections = []) :
    (runPass tc pr b extra).ins.map (Option.map lifeIn) = (lifeOf b).ins ∧
      (runPass tc pr b extra).outs.map (Option.map lifeIn) = (lifeOf b).outs :=
  (steps_life tc pr b extra _ _ _ ⟨by simp, by simp⟩ h).2

private theorem settle_pass (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) :
    ∀ (n : Nat) (extra : List (Nat × List (Holder Ty))), ∃ e, (settle tc pr b n extra).1 = runPass tc pr b e
  | 0, extra => ⟨extra, rfl⟩
  | n + 1, extra => by
    unfold settle
    dsimp only
    split
    · exact ⟨extra, rfl⟩
    · exact settle_pass tc pr b n _

/-- Under any answers with which the analysis of a body rejects nothing, its
scope and liveness on entry to each node and after it are those `lifeOf` reads
off the events [OWN-17]. -/
theorem analyzeBody_life (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (h : (analyzeBody tc pr b).rejections = []) :
    (analyzeBody tc pr b).pass.ins.map (Option.map lifeIn) = (lifeOf b).ins ∧
      (analyzeBody tc pr b).pass.outs.map (Option.map lifeIn) = (lifeOf b).outs := by
  obtain ⟨e, he⟩ := settle_pass tc pr b (summaryFuel b) []
  have pass : (analyzeBody tc pr b).pass = runPass tc pr b e := he
  have clean : (analyzeBody tc pr b).pass.rejections = [] := (List.append_eq_nil_iff.mp h).1
  rw [pass] at clean ⊢
  exact runPass_life tc pr b e clean

end Kernel.ReadBodies

#print axioms Kernel.ReadBodies.analyzeBody_life
