import Whitefoot.OwnProofs.RowEditAccess

/-!
# Part L4, block D, part 5c4d. The tests an event's effects pass

A reference that is valid after an event is valid after each operation the
event's judgment makes: an invalidation, a binding or a death. This file
records the invalidating events of those operations (`Steps`), so that the
tests the surviving reference passed are read from the final state.
-/

namespace Kernel.RowEditEvents

variable {Ty : Type} [DecidableEq Ty]

/-- The states reached from `a` by the operations of an event's judgment,
with the events that invalidated in order. -/
inductive Steps (c : Ctx Ty) (a : AState Ty) : AState Ty → List (InvEv (Loc Ty) String) → Prop where
  | refl : Steps c a a []
  | invalidate {b : AState Ty} {evs : List (InvEv (Loc Ty) String)} (s : Steps c a b evs)
      (e : InvEv (Loc Ty) String) (why : String) : Steps c a (b.invalidate c e why) (evs ++ [e])
  | bind {b : AState Ty} {evs : List (InvEv (Loc Ty) String)} (s : Steps c a b evs) (x : String) :
      Steps c a (b.bind x) evs
  | kill {b : AState Ty} {evs : List (InvEv (Loc Ty) String)} (s : Steps c a b evs) (x : String) :
      Steps c a (b.kill x) evs

namespace Steps

variable {c : Ctx Ty} {a b d : AState Ty} {evs es : List (InvEv (Loc Ty) String)}

theorem trans (s1 : Steps c a b evs) (s2 : Steps c b d es) : Steps c a d (evs ++ es) := by
  induction s2 with
  | refl => simpa using s1
  | invalidate s e why ih => simpa [List.append_assoc] using ih.invalidate e why
  | bind s x ih => exact ih.bind x
  | kill s x ih => exact ih.kill x

/-- A reference valid at the end was one of the start and passed the test of every
invalidating event on the way. -/
theorem survive (s : Steps c a b evs) {h : Holder Ty} (valid : h.invalid = none)
    (kept : h ∈ b.holders) :
    h ∈ a.holders ∧ ∀ e ∈ evs, ∀ l ∈ h.targets, invalidates (staticRel c) e l = false := by
  induction s with
  | refl => exact ⟨kept, by simp⟩
  | invalidate s e why ih =>
    obtain ⟨mem, tests⟩ := RowEditAccess.invalidate_survives c _ e why h valid kept
    obtain ⟨m0, t0⟩ := ih mem
    refine ⟨m0, fun x hx l hl => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact t0 x hx l hl
    · rw [List.mem_singleton.mp hx]
      exact tests l hl
  | bind s x ih => exact ih kept
  | kill s x ih => exact ih kept

end Steps

/-- What the references named `r` of a state select. -/
def targetsOf (a : AState Ty) (r : String) : Option (List (Loc Ty)) :=
  (a.holders.find? (·.name == r)).map Holder.targets

theorem find_map_targets (f : Holder Ty → Holder Ty)
    (hf : ∀ h, (f h).name = h.name ∧ (f h).targets = h.targets) (l : List (Holder Ty)) (r : String) :
    ((l.map f).find? (·.name == r)).map Holder.targets = (l.find? (·.name == r)).map Holder.targets := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    have n := (hf h).1
    have tg := (hf h).2
    cases hb : (h.name == r) with
    | true => simp [List.map_cons, List.find?_cons, n, hb, tg]
    | false => simp [List.map_cons, List.find?_cons, n, hb, ih]

theorem resolve_congr {a b : AState Ty} (same : ∀ r, targetsOf a r = targetsOf b r)
    (p : RPlace Ty) : resolve a p = resolve b p := by
  obtain ⟨root, steps⟩ := p
  cases root with
  | binding r =>
    cases steps with
    | nil => rfl
    | cons s rest =>
      cases s with
      | deref =>
        have eq := same r
        simp only [targetsOf] at eq
        simp only [resolve]
        cases ha : a.holders.find? (·.name == r) <;> cases hb : b.holders.find? (·.name == r) <;>
          simp [ha, hb] at eq ⊢ <;> simp [eq]
      | _ => rfl
  | _ => rfl

theorem Steps.resolve_eq {c : Ctx Ty} {a b : AState Ty} {evs : List (InvEv (Loc Ty) String)}
    (s : Steps c a b evs) (p : RPlace Ty) : resolve b p = resolve a p := by
  have same : ∀ r, targetsOf b r = targetsOf a r := by
    induction s with
    | refl => intro r; rfl
    | invalidate s e why ih =>
      intro r
      rw [← ih r]
      exact find_map_targets
        (fun h => if h.invalid.isNone && h.targets.any (invalidates (staticRel c) e) then
          { h with invalid := some why } else h)
        (by intro h; dsimp only; split <;> simp) _ r
    | bind s x ih => exact ih
    | kill s x ih => exact ih
  exact resolve_congr same p

/-! ## The effects -/

theorem foldl_steps {α : Type} (c : Ctx Ty) (edits : List α) (event : α → InvEv (Loc Ty) String)
    (why : String) (a : AState Ty) :
    Steps c a (edits.foldl (fun s x => s.invalidate c (event x) why) a) (edits.map event) := by
  induction edits generalizing a with
  | nil => exact .refl
  | cons x xs ih =>
    have first : Steps c a (a.invalidate c (event x) why) [event x] := by
      simpa using (Steps.refl (c := c) (a := a)).invalidate (event x) why
    exact first.trans (ih _)

/-- A place of a primitive type, whose write the judgment makes no effect of. -/
def Prim (c : Ctx Ty) (p : RPlace Ty) : Prop :=
  ((c.body.placeTy c.tc p).map c.tc.primitive).getD false = true

theorem writeEffect_steps (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    ∃ evs, Steps c a (writeEffect c a p) evs ∧
      (¬ Prim c p → ∀ w ∈ resolve a p, InvEv.write w ∈ evs) := by
  unfold writeEffect
  by_cases hp : ((c.body.placeTy c.tc p).map c.tc.primitive).getD false = true
  · rw [if_pos hp]
    exact ⟨[], .refl, fun n => (n hp).elim⟩
  · rw [if_neg hp]
    exact ⟨(resolve a p).map InvEv.write, foldl_steps c (resolve a p) InvEv.write _ a,
      fun _ w hw => List.mem_map.mpr ⟨w, hw, rfl⟩⟩

/-- The events a consumption of `p` made, where the place has an owner or not. -/
def ConsumeInfo (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (evs : List (InvEv (Loc Ty) String)) : Prop :=
  (∀ x, ownRoot c p = some x → InvEv.consume (Loc.path (wholeOf x)) ∈ evs) ∧
  (ownRoot c p = none → ∀ w ∈ resolve a p, InvEv.consume w ∈ evs)

theorem ConsumeInfo.mono {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty}
    {evs es : List (InvEv (Loc Ty) String)} (h : ConsumeInfo c a p evs) (sub : ∀ e ∈ evs, e ∈ es) :
    ConsumeInfo c a p es :=
  ⟨fun x hx => sub _ (h.1 x hx), fun hn w hw => sub _ (h.2 hn w hw)⟩

theorem ConsumeInfo.resolve {c : Ctx Ty} {a b : AState Ty} {p : RPlace Ty}
    {evs es : List (InvEv (Loc Ty) String)} (h : ConsumeInfo c b p evs)
    (s : Steps c a b es) : ConsumeInfo c a p evs :=
  ⟨h.1, fun hn w hw => h.2 hn w (by rw [s.resolve_eq p]; exact hw)⟩

theorem consumeEffect_steps (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    ∃ evs, Steps c a (consumeEffect c a p) evs ∧ ConsumeInfo c a p evs := by
  unfold consumeEffect ConsumeInfo
  cases h : ownRoot c p with
  | some x =>
    refine ⟨[] ++ [InvEv.consume (Loc.path (wholeOf x))],
      ((Steps.refl (c := c) (a := a)).invalidate _ _).kill x, fun y hy => ?_, fun hn => by cases hn⟩
    have same : x = y := Option.some.inj hy
    subst same
    simp
  | none =>
    exact ⟨(resolve a p).map InvEv.consume, foldl_steps c (resolve a p) InvEv.consume _ a,
      fun y hy => by cases hy, fun _ w hw => List.mem_map.mpr ⟨w, hw, rfl⟩⟩

theorem useLeaf_steps (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) (clean : (useLeaf c a l).2 = []) :
    ∃ evs, Steps c a (useLeaf c a l).1 evs ∧ ∀ p, l = .use p .move → ConsumeInfo c a p evs := by
  cases l with
  | lit v =>
    have e : useLeaf c a (.lit v) = (a, []) := rfl
    exact ⟨[], by rw [e]; exact .refl, fun p h => by cases h⟩
  | use p sp =>
    cases hr : accessRejection c a p with
    | some r =>
      have e : useLeaf c a (.use p sp) = (a, [r]) := by simp [useLeaf, hr]
      rw [e] at clean
      simp at clean
    | none =>
      cases sp with
      | bare =>
        have e : useLeaf c a (.use p .bare) = (a, (spellingRejection c p .bare).toList) := by
          simp [useLeaf, hr]
        exact ⟨[], by rw [e]; exact .refl, fun q h => by cases h⟩
      | move =>
        cases h1 : consumeRejection c p with
        | some r =>
          have e : useLeaf c a (.use p .move) = (a, [r]) := by simp [useLeaf, hr, h1]
          rw [e] at clean
          simp at clean
        | none =>
          cases h2 : countedRejection c c.counted ((resolve a p).map Loc.root) with
          | some r =>
            have e : useLeaf c a (.use p .move) = (a, [r]) := by simp [useLeaf, hr, h1, h2]
            rw [e] at clean
            simp at clean
          | none =>
            have e : useLeaf c a (.use p .move) = (consumeEffect c a p, []) := by
              simp [useLeaf, hr, h1, h2]
            obtain ⟨evs, s, info⟩ := consumeEffect_steps c a p
            refine ⟨evs, by rw [e]; exact s, fun q h => ?_⟩
            have same : p = q := by cases h; rfl
            subst same
            exact info

/-- The fold of `useLeaves`, with its accumulated rejections. -/
def useFrom (c : Ctx Ty) (ls : List (Leaf Ty)) (s : AState Ty) (rs : List OwnRejection) :
    AState Ty × List OwnRejection :=
  ls.foldl (fun (s, rs) l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')) (s, rs)

theorem useFrom_steps (c : Ctx Ty) (ls : List (Leaf Ty)) :
    ∀ (s : AState Ty) (rs : List OwnRejection), (useFrom c ls s rs).2 = [] →
      ∃ evs, Steps c s (useFrom c ls s rs).1 evs ∧
        ∀ l ∈ ls, ∀ p, l = .use p .move → ConsumeInfo c s p evs := by
  induction ls with
  | nil =>
    intro s rs _
    exact ⟨[], .refl, fun l hl => by simp at hl⟩
  | cons l ls ih =>
    intro s rs clean
    have step : useFrom c (l :: ls) s rs =
        useFrom c ls (useLeaf c s l).1 (rs ++ (useLeaf c s l).2) := rfl
    rw [step] at clean ⊢
    obtain ⟨evs2, s2, info2⟩ := ih _ _ clean
    -- no rejection was made
    have rsNil : rs ++ (useLeaf c s l).2 = [] := by
      have all : ∀ (ls : List (Leaf Ty)) (s : AState Ty) (rs : List OwnRejection),
          (useFrom c ls s rs).2 = [] → rs = [] := by
        intro ls
        induction ls with
        | nil => intro s rs h; exact h
        | cons x xs ih' =>
          intro s rs h
          have step' : useFrom c (x :: xs) s rs =
              useFrom c xs (useLeaf c s x).1 (rs ++ (useLeaf c s x).2) := rfl
          rw [step'] at h
          have := ih' _ _ h
          exact (List.append_eq_nil_iff.mp this).1
      exact all _ _ _ clean
    have one : (useLeaf c s l).2 = [] := (List.append_eq_nil_iff.mp rsNil).2
    obtain ⟨evs1, s1, info1⟩ := useLeaf_steps c s l one
    refine ⟨evs1 ++ evs2, s1.trans s2, fun x hx p hxp => ?_⟩
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx
      exact (info1 p hxp).mono fun e he => List.mem_append.mpr (.inl he)
    · exact ((info2 x hx p hxp).resolve s1).mono fun e he => List.mem_append.mpr (.inr he)

theorem useLeaves_steps (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty))
    (clean : (useLeaves c a ls).2 = []) :
    ∃ evs, Steps c a (useLeaves c a ls).1 evs ∧
      ∀ l ∈ ls, ∀ p, l = .use p .move → ConsumeInfo c a p evs := by
  have eq : useLeaves c a ls = useFrom c ls a [] := rfl
  rw [eq] at clean ⊢
  exact useFrom_steps c ls a [] clean

/-- What a write of `p` made, where the place is not primitive. -/
def WriteInfo (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (evs : List (InvEv (Loc Ty) String)) : Prop :=
  ¬ Prim c p → ∀ w ∈ resolve a p, InvEv.write w ∈ evs

theorem WriteInfo.mono {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty}
    {evs es : List (InvEv (Loc Ty) String)} (h : WriteInfo c a p evs) (sub : ∀ e ∈ evs, e ∈ es) :
    WriteInfo c a p es :=
  fun np w hw => sub _ (h np w hw)

theorem WriteInfo.resolve {c : Ctx Ty} {a b : AState Ty} {p : RPlace Ty}
    {evs es : List (InvEv (Loc Ty) String)} (h : WriteInfo c b p evs)
    (s : Steps c a b es) : WriteInfo c a p evs :=
  fun np w hw => h np w (by rw [s.resolve_eq p]; exact hw)

theorem writeInfo_steps (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    ∃ evs, Steps c a (writeEffect c a p) evs ∧ WriteInfo c a p evs :=
  writeEffect_steps c a p

theorem endWindowRefs_steps (c : Ctx Ty) (a : AState Ty) (x : RPlace Ty) (w : Ty)
    (keeps : Loc Ty → Loc Ty → Bool) : ∃ evs, Steps c a (endWindowRefs c a x w keeps) evs :=
  ⟨_, foldl_steps c (resolve a x)
    (fun xl => InvEv.other fun t => intoWindow c w xl t && !keeps xl t) _ a⟩

/-- The effect of one window change of a call's row. -/
def windowStepFn (c : Ctx Ty) : AState Ty → RPlace Ty × Ty × WindowChange → AState Ty :=
  fun s (x, w, k) =>
    endWindowRefs c s x w fun xl t =>
      match k with
      | .removes => false
      | .inserts => ((windowBound xl t).map c.after).getD false

/-- The fold of a call's arguments, with its accumulated rejections. -/
def argsFrom (c : Ctx Ty) (args : List (Arg Ty)) (s : AState Ty) (rs : List OwnRejection) :
    AState Ty × List OwnRejection :=
  args.foldl (fun (s, rs) a =>
    match a with
    | .own l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')
    | .ref p => (s, rs ++ (formationRejection c s p).toList)) (s, rs)

theorem argsFrom_own (c : Ctx Ty) (l : Leaf Ty) (args : List (Arg Ty)) (s : AState Ty)
    (rs : List OwnRejection) :
    argsFrom c (.own l :: args) s rs = argsFrom c args (useLeaf c s l).1 (rs ++ (useLeaf c s l).2) := rfl

theorem argsFrom_ref (c : Ctx Ty) (p : RPlace Ty) (args : List (Arg Ty)) (s : AState Ty)
    (rs : List OwnRejection) :
    argsFrom c (.ref p :: args) s rs = argsFrom c args s (rs ++ (formationRejection c s p).toList) := rfl

theorem argsFrom_rs (c : Ctx Ty) (args : List (Arg Ty)) :
    ∀ (s : AState Ty) (rs : List OwnRejection), (argsFrom c args s rs).2 = [] → rs = [] := by
  induction args with
  | nil => intro s rs h; exact h
  | cons a args ih =>
    intro s rs h
    cases a with
    | own l =>
      rw [argsFrom_own] at h
      exact (List.append_eq_nil_iff.mp (ih _ _ h)).1
    | ref p =>
      rw [argsFrom_ref] at h
      exact (List.append_eq_nil_iff.mp (ih _ _ h)).1

theorem argsFrom_steps (c : Ctx Ty) (args : List (Arg Ty)) :
    ∀ (s : AState Ty) (rs : List OwnRejection), (argsFrom c args s rs).2 = [] →
      ∃ evs, Steps c s (argsFrom c args s rs).1 evs ∧
        ∀ l, Arg.own l ∈ args → ∀ p, l = .use p .move → ConsumeInfo c s p evs := by
  induction args with
  | nil =>
    intro s rs _
    exact ⟨[], .refl, fun l hl => by simp at hl⟩
  | cons a args ih =>
    intro s rs clean
    cases a with
    | own l =>
      rw [argsFrom_own] at clean ⊢
      obtain ⟨evs2, s2, info2⟩ := ih _ _ clean
      have rsNil := argsFrom_rs c args _ _ clean
      have one : (useLeaf c s l).2 = [] := (List.append_eq_nil_iff.mp rsNil).2
      obtain ⟨evs1, s1, info1⟩ := useLeaf_steps c s l one
      refine ⟨evs1 ++ evs2, s1.trans s2, fun x hx p hxp => ?_⟩
      rcases List.mem_cons.mp hx with hx | hx
      · have same : l = x := Arg.own.inj hx.symm
        subst same
        exact (info1 p hxp).mono fun e he => List.mem_append.mpr (.inl he)
      · exact ((info2 x hx p hxp).resolve s1).mono fun e he => List.mem_append.mpr (.inr he)
    | ref q =>
      rw [argsFrom_ref] at clean ⊢
      obtain ⟨evs, st, info⟩ := ih _ _ clean
      refine ⟨evs, st, fun x hx p hxp => ?_⟩
      rcases List.mem_cons.mp hx with hx | hx
      · cases hx
      · exact info x hx p hxp

/-- What a call's effects did, and with which events. -/
theorem callStep_steps (c : Ctx Ty) (a : AState Ty) (args : List (Arg Ty)) (writes : List (RPlace Ty))
    (dest : Option String) (clean : (callStep c a args writes dest).2 = []) :
    ∃ evs, Steps c a (callStep c a args writes dest).1 evs ∧
      (∀ l, Arg.own l ∈ args → ∀ p, l = .use p .move → ConsumeInfo c a p evs) ∧
      ∀ x, dest = some x → WriteInfo c a (wholeOf x) evs := by
  have rs : (callStep c a args writes dest).2 =
      (argsFrom c args a []).2 ++
        (countedRejection c c.counted ((writes.flatMap (resolve (argsFrom c args a []).1)).map Loc.root)).toList := by
    cases dest <;> rfl
  rw [rs] at clean
  have argsClean : (argsFrom c args a []).2 = [] := (List.append_eq_nil_iff.mp clean).1
  obtain ⟨evs1, s1, info1⟩ := argsFrom_steps c args a [] argsClean
  -- the writes of the row
  have writesSteps : ∀ (ws : List (RPlace Ty)) (b : AState Ty), ∃ evs, Steps c b (ws.foldl (writeEffect c) b) evs := by
    intro ws
    induction ws with
    | nil => intro b; exact ⟨[], .refl⟩
    | cons w ws ih =>
      intro b
      obtain ⟨e1, t1, _⟩ := writeInfo_steps c b w
      obtain ⟨e2, t2⟩ := ih (writeEffect c b w)
      exact ⟨_, t1.trans t2⟩
  have windowSteps : ∀ (ws : List (RPlace Ty × Ty × WindowChange)) (b : AState Ty),
      ∃ evs, Steps c b (ws.foldl (windowStepFn c) b) evs := by
    intro ws
    induction ws with
    | nil => intro b; exact ⟨[], .refl⟩
    | cons w ws ih =>
      intro b
      obtain ⟨x, t, k⟩ := w
      obtain ⟨e1, t1⟩ := endWindowRefs_steps c b x t (fun xl t' =>
        match k with
        | .removes => false
        | .inserts => ((windowBound xl t').map c.after).getD false)
      obtain ⟨e2, t2⟩ := ih (windowStepFn c b (x, t, k))
      exact ⟨_, t1.trans t2⟩
  obtain ⟨evs2, s2⟩ := writesSteps writes (argsFrom c args a []).1
  obtain ⟨evs3, s3⟩ := windowSteps (windowChanges c writes) (writes.foldl (writeEffect c) (argsFrom c args a []).1)
  have post : Steps c a ((windowChanges c writes).foldl (windowStepFn c)
      (writes.foldl (writeEffect c) (argsFrom c args a []).1)) (evs1 ++ evs2 ++ evs3) :=
    (s1.trans s2).trans s3
  cases dest with
  | none =>
    refine ⟨evs1 ++ evs2 ++ evs3, post, fun l hl p hp => ?_, fun x hx => by cases hx⟩
    exact (info1 l hl p hp).mono fun e he =>
      List.mem_append.mpr (.inl (List.mem_append.mpr (.inl he)))
  | some x =>
    obtain ⟨evs4, s4, w4⟩ := writeInfo_steps c ((windowChanges c writes).foldl (windowStepFn c)
      (writes.foldl (writeEffect c) (argsFrom c args a []).1)) (wholeOf x)
    refine ⟨evs1 ++ evs2 ++ evs3 ++ evs4, (post.trans s4).bind x, fun l hl p hp => ?_, fun y hy => ?_⟩
    · exact (info1 l hl p hp).mono fun e he =>
        List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl he)))))
    · have same : x = y := Option.some.inj hy
      subst same
      intro np w hw
      have one : resolve a (wholeOf x) = [Loc.path (wholeOf x)] := rfl
      rw [one] at hw
      have two : resolve ((windowChanges c writes).foldl (windowStepFn c)
          (writes.foldl (writeEffect c) (argsFrom c args a []).1)) (wholeOf x) = [Loc.path (wholeOf x)] := rfl
      exact List.mem_append.mpr (.inr (w4 np w (by rw [two]; exact hw)))

end Kernel.RowEditEvents

