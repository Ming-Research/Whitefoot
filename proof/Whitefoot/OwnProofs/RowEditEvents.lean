import Whitefoot.OwnProofs.RowEditFacts

/-!
# Part L4, block D, part 5c4d. The tests an event's effects pass

A reference that is valid after an event is valid after each operation the
event's judgment makes: an invalidation, a binding or a death. This file
records the invalidating events of those operations (`Steps`), so that the
tests the surviving reference passed are read from the final state.
-/

namespace Kernel.RowEditEvents

variable {kw : ReadWidths}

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
  | withBoundWrites {b : AState Ty} {evs : List (InvEv (Loc Ty) String)} (s : Steps c a b evs)
      (writes : List (BoundWrite Ty)) : Steps c a { b with boundWrites := writes } evs

namespace Steps

variable {c : Ctx Ty} {a b d : AState Ty} {evs es : List (InvEv (Loc Ty) String)}

theorem trans (s1 : Steps c a b evs) (s2 : Steps c b d es) : Steps c a d (evs ++ es) := by
  induction s2 with
  | refl => simpa using s1
  | invalidate s e why ih => simpa [List.append_assoc] using ih.invalidate e why
  | bind s x ih => exact ih.bind x
  | kill s x ih => exact ih.kill x
  | withBoundWrites s writes ih => exact ih.withBoundWrites writes

theorem recordWrite (s : Steps c a b evs) (ws : List (Loc Ty)) : Steps c a (b.recordWrite ws) evs :=
  s.withBoundWrites _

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
  | withBoundWrites s writes ih => exact ih kept

/-- It passed the key-set test of every invalidating event at each key set it
depends on, too [PRE-1]. -/
theorem survive_keys (s : Steps c a b evs) {h : Holder Ty} (valid : h.invalid = none)
    (kept : h ∈ b.holders) :
    ∀ e ∈ evs, ∀ k ∈ h.dependencies, invalidates (RowEditAccess.keyRel c) e k.selector = false := by
  induction s with
  | refl => simp
  | invalidate s e why ih =>
    have t0 := ih (RowEditAccess.invalidate_survives c _ e why h valid kept).1
    intro x hx k hk
    rcases List.mem_append.mp hx with hx | hx
    · exact t0 x hx k hk
    · rw [List.mem_singleton.mp hx]
      exact RowEditAccess.invalidate_keys c _ e why h valid kept k hk
  | bind s x ih => exact ih kept
  | kill s x ih => exact ih kept
  | withBoundWrites s writes ih => exact ih kept

end Steps

/-- What the references named `r` of a state select. -/
def targetsOf (a : AState Ty) (r : String) : Option (List (Loc Ty)) :=
  (a.holders.find? (·.name == r)).map Holder.targets

omit [DecidableEq Ty] in
theorem find_map_targets (f : Holder Ty → Holder Ty)
    (hf : ∀ h, (f h).name = h.name ∧ (f h).targets = h.targets) (l : List (Holder Ty)) (r : String) :
    ((l.map f).find? (·.name == r)).map Holder.targets = (l.find? (·.name == r)).map Holder.targets := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    have n := (hf h).1
    have tg := (hf h).2
    cases hb : (h.name == r) with
    | true => simp [List.map_cons, n, hb, tg]
    | false =>
      simp only [List.map_cons, List.find?_cons, n, hb]
      exact ih

omit [DecidableEq Ty] in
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
        (fun h => if h.invalid.isNone && h.endedBy c e then
          { h with invalid := some why } else h)
        (by intro h; split <;> simp) _ r
    | bind s x ih => exact ih
    | kill s x ih => exact ih
    | withBoundWrites s writes ih => exact ih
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
  by_cases hp : ((c.body.placeTy c.tc p).map c.tc.primitive).getD false = true
  · simp only [writeEffect, ite_eq_left hp]
    exact ⟨[], (Steps.refl (c := c) (a := a)).recordWrite _, fun n => (n hp).elim⟩
  · simp only [writeEffect, ite_eq_right hp]
    exact ⟨(resolve a p).map InvEv.write, (foldl_steps c (resolve a p) InvEv.write _ a).recordWrite _,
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
      (((Steps.refl (c := c) (a := a)).invalidate _ _).kill x).recordWrite _,
      fun y hy => ?_, fun hn => by cases hn⟩
    have same : x = y := Option.some.inj hy
    subst same
    simp
  | none =>
    exact ⟨(resolve a p).map InvEv.consume, (foldl_steps c (resolve a p) InvEv.consume _ a).recordWrite _,
      (fun y hy => by cases hy), fun _ w hw => List.mem_map.mpr ⟨w, hw, rfl⟩⟩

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

omit [DecidableEq Ty] in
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
  ⟨_, (foldl_steps c (resolve a x)
    (fun xl => InvEv.other fun t => intoWindow c w xl t && !keeps xl t) _ a).recordWrite _⟩

/-- The effect of one window change of a call's row. -/
def windowStepFn (c : Ctx Ty) : AState Ty → RPlace Ty × Ty × WindowChange → AState Ty :=
  fun s (x, w, k) =>
    endWindowRefs c s x w fun xl t =>
      callKeeps c s k xl t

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
        callKeeps c b k xl t')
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

/-! ## The certificate of an event's accesses -/

/-- A list of accesses that are all reads. -/
def AllRead (l : List (SAccess Ty)) : Prop := ∀ sa ∈ l, sa.kind = .read

omit [DecidableEq Ty] in
theorem AllRead.nil : AllRead ([] : List (SAccess Ty)) := fun sa h => by simp at h

omit [DecidableEq Ty] in
theorem AllRead.append {l m : List (SAccess Ty)} (a : AllRead l) (b : AllRead m) : AllRead (l ++ m) :=
  fun sa h => (List.mem_append.mp h).elim (a sa) (b sa)

omit [DecidableEq Ty] in
theorem AllRead.single {sa : SAccess Ty} (h : sa.kind = .read) : AllRead [sa] :=
  fun x hx => by rw [List.mem_singleton.mp hx]; exact h

omit [DecidableEq Ty] in
theorem allRead_resolveAccesses (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    AllRead (resolveAccesses kw c st p) := fun _ h => resolveAccesses_read h

/-- What can supply the destination of a whole-binding write. -/
def BindingWrite (b : Body Ty) (e : Ev Ty) (y : String) : Prop :=
  y ∈ e.boundRefs ∨ (∃ p guard, e = .atomicBegin y p guard) ∨
  (∃ t, b.decl? y = some (t, .own)) ∨ (b.decl? y = none ∧ isEntryName y = false)

/-- What an access of an event owes a reference that survives it. -/
def AnswersIn (c : Ctx Ty) (e : Ev Ty) (sa : SAccess Ty) (l' : Loc Ty)
    (evs : List (InvEv (Loc Ty) String)) : Prop :=
  ((sa.kind = .write ∨ (sa.kind = .consume ∧ sa.updateTarget = true)) →
    InvEv.write l' ∈ evs ∨
    (∃ (p : RPlace Ty) (t : Ty), sa.place = some p ∧ c.body.placeTy c.tc p = some t ∧
      c.tc.primitive t = true ∧ ∀ i, p.steps.getLast? ≠ some (.measure i)) ∨
    (∃ y, sa.place = none ∧ l' = bindingLoc y ∧
      ((∀ t, c.body.decl? y ≠ some (t, .own)) ∨
        ∃ t, c.body.decl? y = some (t, .own) ∧ c.tc.primitive t = true))) ∧
  ((sa.kind = .consume ∧ sa.updateTarget = false) →
    InvEv.consume l' ∈ evs ∨
    ∃ (y : String) (p : RPlace Ty), sa.place = some p ∧ ownRoot c p = some y ∧ l' = Loc.path p ∧
      InvEv.consume (Loc.path (wholeOf y)) ∈ evs) ∧
  (sa.kind ≠ .read → ∀ y, sa.place = none → l' = bindingLoc y → BindingWrite c.body e y) ∧
  (sa.kind = .write → ∀ p, sa.place = some p → ∀ i, p.steps.getLast? ≠ some (.measure i))

theorem AnswersIn.of_read {c : Ctx Ty} {e : Ev Ty} {sa : SAccess Ty} {l' : Loc Ty}
    {evs : List (InvEv (Loc Ty) String)} (h : sa.kind = .read) : AnswersIn c e sa l' evs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    exfalso
    rcases w with w | ⟨w, _⟩ <;> (rw [h] at w; cases w)
  · intro w
    exfalso
    have k := w.1
    rw [h] at k
    cases k
  · intro w
    exact absurd h w
  · intro w
    exfalso
    rw [h] at w
    cases w

theorem resolve_own {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {y : String}
    (h : ownRoot c p = some y) : resolve a p = [Loc.path p] := by
  obtain ⟨root, steps⟩ := p
  cases root with
  | binding x =>
    cases steps with
    | nil => rfl
    | cons s rest =>
      cases s with
      | deref => simp [ownRoot] at h
      | _ => rfl
  | _ => simp [ownRoot] at h

omit [DecidableEq Ty] in
theorem isOwn_decl {b : Body Ty} {x : String} (h : b.isOwn x = true) :
    ∃ t, b.decl? x = some (t, .own) := by
  unfold Body.isOwn at h
  cases hd : b.decl? x with
  | none => simp [hd] at h
  | some pr =>
    obtain ⟨t, m⟩ := pr
    cases m with
    | own => exact ⟨t, rfl⟩
    | ref => simp [hd] at h

omit [DecidableEq Ty] in
theorem prim_binder {c : Ctx Ty} {y : String} (h : Prim c (wholeOf y)) :
    (∀ t, c.body.decl? y ≠ some (t, .own)) ∨
      ∃ t, c.body.decl? y = some (t, .own) ∧ c.tc.primitive t = true := by
  unfold Prim at h
  cases hd : c.body.decl? y with
  | none => simp [Body.placeTy, wholeOf, hd] at h
  | some pr =>
    obtain ⟨t, m⟩ := pr
    have hp : c.tc.primitive t = true := by simpa [Body.placeTy, wholeOf, stepsTy, hd] using h
    cases m with
    | own => exact Or.inr ⟨t, rfl, hp⟩
    | ref =>
      refine Or.inl fun t' h' => ?_
      cases h'

/-- The write of a whole binding of the event, whose effect was `evs`. -/
theorem binder_cert {c : Ctx Ty} {a : AState Ty} {e : Ev Ty} {y : String}
    {evs : List (InvEv (Loc Ty) String)} (info : WriteInfo c a (wholeOf y) evs)
    (kind : BindingWrite c.body e y) :
    ∀ sa : SAccess Ty, sa = ⟨.write, [bindingLoc y], false, none, none⟩ →
      ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs := by
  intro sa hsa l' hl'
  subst hsa
  have eq : l' = bindingLoc y := List.mem_singleton.mp hl'
  subst eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    by_cases hp : Prim c (wholeOf y)
    · exact Or.inr (Or.inr ⟨y, rfl, rfl, prim_binder hp⟩)
    · exact Or.inl (info hp (bindingLoc y) (List.mem_singleton.mpr rfl))
  · intro w
    exfalso
    have k := w.1
    cases k
  · intro _ y' _ hy
    have same : y = y' := by simpa [bindingLoc] using hy
    subst same
    exact kind
  · intro _ p hp
    simp at hp

/-- A binder written whose name has no declaration or a reference declaration. -/
theorem untyped_binder_cert {c : Ctx Ty} {e : Ev Ty} {y : String}
    {evs : List (InvEv (Loc Ty) String)}
    (nonown : ∀ t, c.body.decl? y ≠ some (t, .own))
    (kind : BindingWrite c.body e y) :
    ∀ sa : SAccess Ty, sa = ⟨.write, [bindingLoc y], false, none, none⟩ →
      ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs := by
  intro sa hsa l' hl'
  subst hsa
  have eq : l' = bindingLoc y := List.mem_singleton.mp hl'
  subst eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    exact Or.inr (Or.inr ⟨y, rfl, rfl, Or.inl nonown⟩)
  · intro w
    exfalso
    have k := w.1
    cases k
  · intro _ y' _ hy
    have same : y = y' := by simpa [bindingLoc] using hy
    subst same
    exact kind
  · intro _ p hp
    simp at hp

theorem leaf_cert (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) (l : Leaf Ty)
    (evs : List (InvEv (Loc Ty) String)) (info : ∀ p, l = .use p .move → ConsumeInfo c a p evs) :
    ∀ sa ∈ leafAccesses kw c a l, ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs := by
  intro sa hs l' hl'
  cases l with
  | lit v => simp [leafAccesses] at hs
  | use p sp =>
    cases sp with
    | bare =>
      simp only [leafAccesses, List.mem_append] at hs
      rcases hs with hs | hs
      · exact .of_read (allRead_resolveAccesses c a p sa hs)
      · exact .of_read (valueRead_read hs)
    | move =>
      simp only [leafAccesses, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | hs
      · exact .of_read (allRead_resolveAccesses c a p sa hs)
      · subst hs
        have inf := info p rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro w
          exfalso
          rcases w with w | ⟨_, w⟩ <;> simp at w
        · intro _
          cases hr : ownRoot c p with
          | some y =>
            right
            have hl'' : l' ∈ resolve a p := hl'
            rw [resolve_own hr] at hl''
            exact ⟨y, p, rfl, hr, List.mem_singleton.mp hl'', inf.1 y hr⟩
          | none => left; exact inf.2 hr l' hl'
        · intro _ y hy
          simp at hy
        · intro w
          exfalso
          simp at w

theorem leaves_cert (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) (ls : List (Leaf Ty))
    (evs : List (InvEv (Loc Ty) String))
    (info : ∀ l ∈ ls, ∀ p, l = .use p .move → ConsumeInfo c a p evs) :
    ∀ sa ∈ ls.flatMap (leafAccesses kw c a), ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs := by
  intro sa hs l' hl'
  obtain ⟨leaf, hleaf, hsa⟩ := List.mem_flatMap.mp hs
  exact leaf_cert c a e leaf evs (info leaf hleaf) sa hsa l' hl'

/-- The tests every reference valid after the event passed, at its targets
and at the key sets it depends on. -/
def Survives (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) (evs : List (InvEv (Loc Ty) String)) : Prop :=
  ∀ h : Holder Ty, h.invalid = none → h ∈ (evStep c a e).1.holders →
    ∀ ev ∈ evs, (∀ l ∈ h.targets, invalidates (staticRel c) ev l = false) ∧
      ∀ k ∈ h.dependencies, invalidates (RowEditAccess.keyRel c) ev k.selector = false

theorem Steps.survives {c : Ctx Ty} {a : AState Ty} {e : Ev Ty} {evs : List (InvEv (Loc Ty) String)}
    (s : Steps c a (evStep c a e).1 evs) : Survives c a e evs :=
  fun _ v kp ev he => ⟨(s.survive v kp).2 ev he, s.survive_keys v kp ev he⟩

omit [DecidableEq Ty] in
theorem any_measure_of_last {l : List (StepR Ty)} {i : Nat} (h : l.getLast? = some (.measure i)) :
    l.any StepR.isMeasure = true := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp h
  rw [hys]
  simp [StepR.isMeasure]

omit [DecidableEq Ty] in
theorem through_of_last {a : AState Ty} {p : RPlace Ty} {i : Nat}
    (h : p.steps.getLast? = some (.measure i)) : ∀ l ∈ resolve a p, l.throughMeasure = true := by
  intro l hl
  obtain ⟨root, steps⟩ := p
  have direct : l = Loc.path ⟨root, steps⟩ → l.throughMeasure = true := by
    intro e
    subst e
    exact any_measure_of_last h
  cases root with
  | binding r =>
    cases steps with
    | nil => simp at h
    | cons s rest =>
      cases s with
      | deref =>
        simp only [resolve] at hl
        cases hf : a.holders.find? (·.name == r) with
        | none =>
          simp only [hf] at hl
          exact direct (List.mem_singleton.mp hl)
        | some hd =>
          simp only [hf] at hl
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
          have hr : rest.getLast? = some (.measure i) := by
            cases rest with
            | nil => simp at h
            | cons x xs => simpa [List.getLast?_cons_cons] using h
          cases t with
          | path q =>
            simp only [Loc.extend, Loc.throughMeasure, RPlace.extend, List.any_append]
            rw [any_measure_of_last hr]
            simp
          | cover q id suf _ =>
            simp only [Loc.extend, Loc.throughMeasure, List.any_append]
            rw [any_measure_of_last hr]
            simp
      | _ => exact direct (List.mem_singleton.mp hl)
  | _ => exact direct (List.mem_singleton.mp hl)

omit [DecidableEq Ty] in
theorem nonmeasure_of_kept {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} (k : Kept c a p)
    {l' : Loc Ty} (hl : l' ∈ resolve a p) : ∀ i, p.steps.getLast? ≠ some (.measure i) := by
  intro i hi
  have := through_of_last (a := a) hi l' hl
  rw [k l' hl] at this
  cases this

/-! ## The events -/

/-- The accesses of an event that reads only. -/
theorem cert_reads (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty)
    (reads : AllRead (evAccesses kw c a k e)) :
    ∃ evs, Survives c a e evs ∧ ∀ sa ∈ evAccesses kw c a k e, ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs :=
  ⟨[], fun _ _ _ ev hev => by simp at hev, fun sa hs _ _ => .of_read (reads sa hs)⟩

theorem cert_init (c : Ctx Ty) (a : AState Ty) (k : Nat) (x : String) (s : Src Ty)
    (facts : EvFacts c a (.init x s)) (clean : (evStep c a (.init x s)).2 = []) :
    ∃ evs, Survives c a (.init x s) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.init x s), ∀ l' ∈ sa.locs, AnswersIn c (.init x s) sa l' evs := by
  have step : evStep c a (.init x s) =
      ((writeEffect c (useLeaves c a s.leaves).1 (wholeOf x)).bind x, (useLeaves c a s.leaves).2) := rfl
  rw [step] at clean
  obtain ⟨evsU, sU, infoU⟩ := useLeaves_steps c a s.leaves clean
  obtain ⟨evsW, sW, wInfo⟩ := writeInfo_steps c (useLeaves c a s.leaves).1 (wholeOf x)
  have total : Steps c a (evStep c a (.init x s)).1 (evsU ++ evsW) := by
    rw [step]
    exact (sU.trans sW).bind x
  refine ⟨evsU ++ evsW, total.survives, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | hs
  · exact leaves_cert c a _ s.leaves (evsU ++ evsW)
      (fun l hl p hp => (infoU l hl p hp).mono fun e he => List.mem_append.mpr (.inl he)) sa hs l' hl'
  · have wi : WriteInfo c a (wholeOf x) (evsU ++ evsW) :=
      (wInfo.resolve sU).mono fun e he => List.mem_append.mpr (.inr he)
    obtain ⟨t, hd⟩ := isOwn_decl (facts.own x (by simp [Ev.valueWrites]))
    exact binder_cert wi (Or.inr (Or.inr (Or.inl ⟨t, hd⟩))) sa hs l' hl'

/-- A close writes its binding whole. The handle it consumes is its control's,
no access of the row's. -/
theorem cert_close (c : Ctx Ty) (a : AState Ty) (k : Nat) (x y : String)
    (facts : EvFacts c a (.close x y)) (clean : (evStep c a (.close x y)).2 = []) :
    ∃ evs, Survives c a (.close x y) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.close x y), ∀ l' ∈ sa.locs, AnswersIn c (.close x y) sa l' evs := by
  let ls : List (Leaf Ty) := [.use (wholeOf y) .move]
  have step : evStep c a (.close x y) =
      ((writeEffect c (useLeaves c a ls).1 (wholeOf x)).bind x, (useLeaves c a ls).2) := rfl
  rw [step] at clean
  obtain ⟨evsU, sU, _⟩ := useLeaves_steps c a ls clean
  obtain ⟨evsW, sW, wInfo⟩ := writeInfo_steps c (useLeaves c a ls).1 (wholeOf x)
  have total : Steps c a (evStep c a (.close x y)).1 (evsU ++ evsW) := by
    rw [step]
    exact (sU.trans sW).bind x
  refine ⟨evsU ++ evsW, total.survives, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_singleton] at hs
  have wi : WriteInfo c a (wholeOf x) (evsU ++ evsW) :=
    (wInfo.resolve sU).mono fun e he => List.mem_append.mpr (.inr he)
  obtain ⟨t, hd⟩ := isOwn_decl (facts.own x (by simp [Ev.valueWrites]))
  exact binder_cert wi (Or.inr (Or.inr (Or.inl ⟨t, hd⟩))) sa hs l' hl'

theorem cert_share (c : Ctx Ty) (a : AState Ty) (k : Nat) (x : String) (s : Src Ty) (t : Ty)
    (clean : (evStep c a (.share x s t)).2 = []) :
    ∃ evs, Survives c a (.share x s t) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.share x s t), ∀ l' ∈ sa.locs, AnswersIn c (.share x s t) sa l' evs := by
  have step : evStep c a (.share x s t) =
      ((writeEffect c (useLeaves c a s.leaves).1 (wholeOf x)).bind x, (useLeaves c a s.leaves).2) := rfl
  rw [step] at clean
  obtain ⟨evsU, sU, infoU⟩ := useLeaves_steps c a s.leaves clean
  obtain ⟨evsW, sW, _⟩ := writeInfo_steps c (useLeaves c a s.leaves).1 (wholeOf x)
  have total : Steps c a (evStep c a (.share x s t)).1 (evsU ++ evsW) := by
    rw [step]
    exact (sU.trans sW).bind x
  refine ⟨evsU ++ evsW, total.survives, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses] at hs
  exact leaves_cert c a _ s.leaves (evsU ++ evsW)
    (fun l hl p hp => (infoU l hl p hp).mono fun e he => List.mem_append.mpr (.inl he)) sa hs l' hl'

theorem cert_start (c : Ctx Ty) (a : AState Ty) (k : Nat) (f : Nat) (args : List (Leaf Ty))
    (dest : Option String) (clean : (evStep c a (.start f args dest)).2 = []) :
    ∃ evs, Survives c a (.start f args dest) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.start f args dest), ∀ l' ∈ sa.locs,
        AnswersIn c (.start f args dest) sa l' evs := by
  have step : evStep c a (.start f args dest) = useLeaves c a args := rfl
  rw [step] at clean
  obtain ⟨evs, s, info⟩ := useLeaves_steps c a args clean
  have total : Steps c a (evStep c a (.start f args dest)).1 evs := by rw [step]; exact s
  refine ⟨evs, total.survives, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses] at hs
  exact leaves_cert c a _ args evs info sa hs l' hl'

theorem cert_ret (c : Ctx Ty) (a : AState Ty) (k : Nat) (s : Option (Src Ty)) (r : Option (RPlace Ty))
    (clean : (evStep c a (.ret s r)).2 = []) :
    ∃ evs, Survives c a (.ret s r) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.ret s r), ∀ l' ∈ sa.locs, AnswersIn c (.ret s r) sa l' evs := by
  cases r with
  | some q =>
    have e2 : (evStep c a (.ret s (some q))).2 =
        (useLeaves c a ((s.map Src.leaves).getD [])).2 ++ [escapeRejection c "the result" "returned"] := rfl
    rw [e2] at clean
    exact absurd clean (by simp)
  | none =>
    have step : evStep c a (.ret s none) = useLeaves c a ((s.map Src.leaves).getD []) := rfl
    rw [step] at clean
    obtain ⟨evs, st, info⟩ := useLeaves_steps c a _ clean
    have total : Steps c a (evStep c a (.ret s none)).1 evs := by rw [step]; exact st
    refine ⟨evs, total.survives, ?_⟩
    intro sa hs l' hl'
    simp only [evAccesses] at hs
    exact leaves_cert c a _ _ evs info sa hs l' hl'

/-- The state an assignment leaves is a write of its target from the state after its operands. -/
theorem assign_shape (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (s : Src Ty)
    (clean : (evStep c a (.assign p s)).2 = []) :
    (useLeaves c a s.leaves).2 = [] ∧
    ∃ st'', (evStep c a (.assign p s)).1 = writeEffect c st'' p ∧
      (st'' = (useLeaves c a s.leaves).1 ∨ ∃ x, st'' = ((useLeaves c a s.leaves).1).bind x) := by
  revert clean
  unfold evStep
  rcases hU : useLeaves c a s.leaves with ⟨st, rs⟩
  dsimp only
  simp only [hU]
  cases hh : (if (holderOf c p).isSome then accessRejection c st p else keyRejection c st p) with
  | some r =>
    intro clean
    exact absurd (List.append_eq_nil_iff.mp clean).2 (by simp)
  | none =>
    cases hj : targetJudgment c st p with
    | rejected r =>
      intro clean
      exact absurd (List.append_eq_nil_iff.mp clean).2 (by simp)
    | reinit x =>
      intro clean
      exact ⟨clean, st.bind x, rfl, Or.inr ⟨x, rfl⟩⟩
    | displaces =>
      intro clean
      exact ⟨clean, st, rfl, Or.inl rfl⟩

/-- A write of a place, from the effects that ended at a state with the place's resolution. -/
theorem place_cert {c : Ctx Ty} {a : AState Ty} {e : Ev Ty} {p : RPlace Ty}
    {evs : List (InvEv (Loc Ty) String)} (sa : SAccess Ty) (hplace : sa.place = some p)
    (hlocs : ∀ l' ∈ sa.locs, l' ∈ resolve a p)
    (hk : sa.kind = .write ∨ (sa.kind = .consume ∧ sa.updateTarget = true))
    (wi : WriteInfo c a p evs) (kept : Kept c a p) :
    ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs := by
  intro l' hl'
  have hl'' := hlocs l' hl'
  refine ⟨fun _ => ?_, fun w => ?_, fun _ y hy => ?_, fun _ p' hp' => ?_⟩
  · by_cases hp : Prim c p
    · right; left
      unfold Prim at hp
      cases hpt : c.body.placeTy c.tc p with
      | none => simp [hpt] at hp
      | some t =>
        exact ⟨p, t, hplace, hpt, by simpa [hpt] using hp, nonmeasure_of_kept kept hl''⟩
    · left
      exact wi hp l' hl''
  · exfalso
    rcases hk with hk | ⟨_, hk2⟩
    · have k1 := w.1
      rw [hk] at k1
      cases k1
    · have k2 := w.2
      rw [hk2] at k2
      cases k2
  · rw [hplace] at hy
    cases hy
  · rw [hplace] at hp'
    obtain rfl := Option.some.inj hp'
    exact nonmeasure_of_kept kept hl''

theorem temp_not_entry (kind : String) (i : Nat) (c : Char) (rest : List Char)
    (hk : kind.toList = c :: rest) (hc : c ≠ 'i') : isEntryName (tempName kind i) = false := by
  have eq : (tempName kind i).toList = '$' :: c :: (rest ++ (toString i).toList) := by
    change ("$" ++ kind ++ toString i).toList = _
    simp only [String.toList_append, hk] <;> rfl
  have e3 : "$in".toList = ['$', 'i', 'n'] := rfl
  unfold isEntryName
  rw [eq, e3]
  simp [hc]

theorem machine_tempName (kind : String) (i : Nat) : machineName (tempName kind i) = true := by
  have h (x : String) : ("$" ++ x).startsWith "$" = true := by
    rw [String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  change machineName ("$" ++ kind ++ toString i) = true
  rw [String.append_assoc]
  simp [machineName, h]

theorem cert_assign (c : Ctx Ty) (a : AState Ty) (k : Nat) (p : RPlace Ty) (s : Src Ty)
    (facts : EvFacts c a (.assign p s)) (clean : (evStep c a (.assign p s)).2 = []) :
    ∃ evs, Survives c a (.assign p s) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.assign p s), ∀ l' ∈ sa.locs, AnswersIn c (.assign p s) sa l' evs := by
  obtain ⟨cleanU, st'', hstate, hst⟩ := assign_shape c a p s clean
  obtain ⟨evsU, sU, infoU⟩ := useLeaves_steps c a s.leaves cleanU
  have S'' : Steps c a st'' evsU := by
    rcases hst with rfl | ⟨x, rfl⟩
    · exact sU
    · exact sU.bind x
  obtain ⟨evsW, sW, wInfo⟩ := writeInfo_steps c st'' p
  have total : Steps c a (evStep c a (.assign p s)).1 (evsU ++ evsW) := by
    rw [hstate]
    exact S''.trans sW
  refine ⟨evsU ++ evsW, total.survives, ?_⟩
  have wi : WriteInfo c a p (evsU ++ evsW) :=
    (wInfo.resolve S'').mono fun e he => List.mem_append.mpr (.inr he)
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append, List.mem_singleton] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · exact leaves_cert c a _ s.leaves (evsU ++ evsW)
      (fun l hl p hp => (infoU l hl p hp).mono fun e he => List.mem_append.mpr (.inl he)) sa hs l' hl'
  · exact .of_read (allRead_resolveAccesses c _ p sa hs)
  · split at hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with hs | hs
      · subst hs; exact .of_read rfl
      · subst hs
        have hnone := facts.machine _ (machine_tempName "old" k)
        exact untyped_binder_cert (fun t h => by rw [hnone] at h; cases h)
          (Or.inr (Or.inr (Or.inr ⟨hnone, temp_not_entry "old" k 'o' ['l', 'd'] rfl (by decide)⟩))) _ rfl l' hl'
    · simp at hs
  · subst hs
    exact place_cert _ rfl (fun l' hl' => by rwa [sU.resolve_eq p] at hl') (Or.inl rfl) wi
      (facts.keptAssign p s rfl) l' hl'

theorem swap_shape (c : Ctx Ty) (a : AState Ty) (p q : RPlace Ty)
    (clean : (evStep c a (.swap p q)).2 = []) :
    ∃ writes, (evStep c a (.swap p q)).1 = { writeEffect c (writeEffect c a p) q with boundWrites := writes } := by
  cases h1 : swapOperandRejection c a p with
  | some r => simp [evStep, h1] at clean
  | none =>
    cases h2 : swapOperandRejection c a q with
    | some r => simp [evStep, h1, h2] at clean
    | none =>
      simp only [evStep, h1, h2]
      exact ⟨_, rfl⟩

theorem cert_swap (c : Ctx Ty) (a : AState Ty) (k : Nat) (p q : RPlace Ty)
    (facts : EvFacts c a (.swap p q)) (clean : (evStep c a (.swap p q)).2 = []) :
    ∃ evs, Survives c a (.swap p q) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.swap p q), ∀ l' ∈ sa.locs, AnswersIn c (.swap p q) sa l' evs := by
  obtain ⟨writes, step⟩ := swap_shape c a p q clean
  obtain ⟨e1, t1, w1⟩ := writeInfo_steps c a p
  obtain ⟨e2, t2, w2⟩ := writeInfo_steps c (writeEffect c a p) q
  have total : Steps c a (evStep c a (.swap p q)).1 (e1 ++ e2) := by
    rw [step]
    exact (t1.trans t2).withBoundWrites writes
  refine ⟨e1 ++ e2, total.survives, ?_⟩
  have wp : WriteInfo c a p (e1 ++ e2) := w1.mono fun e he => List.mem_append.mpr (.inl he)
  have wq : WriteInfo c a q (e1 ++ e2) :=
    (w2.resolve t1).mono fun e he => List.mem_append.mpr (.inr he)
  obtain ⟨kp, kq⟩ := facts.keptSwap p q rfl
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with (hs | hs) | rfl | rfl | rfl | rfl
  · exact .of_read (allRead_resolveAccesses c a p sa hs)
  · exact .of_read (allRead_resolveAccesses c a q sa hs)
  · exact .of_read rfl
  · exact .of_read rfl
  · exact place_cert _ rfl (fun l' h => h) (Or.inl rfl) wp kp l' hl'
  · exact place_cert _ rfl (fun l' h => h) (Or.inl rfl) wq kq l' hl'

theorem update_shape (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (f : Nat) (args : List (Arg Ty))
    (writes : List (RPlace Ty)) (clean : (evStep c a (.update p f args writes)).2 = []) :
    (callStep c a args writes none).2 = [] ∧
      (evStep c a (.update p f args writes)).1 = writeEffect c (callStep c a args writes none).1 p := by
  unfold evStep at clean ⊢
  revert clean
  cases h1 : accessRejection c a p with
  | some r =>
    intro clean
    simp only [h1] at clean
    exact absurd clean (by simp)
  | none =>
    simp only [h1]
    generalize hC : callStep c a args writes none = C
    obtain ⟨st, rs⟩ := C
    dsimp only
    cases h2 : accessRejection c st p with
    | some r =>
      intro clean
      simp only at clean
      exact absurd clean (by simp)
    | none =>
      intro clean
      simp only at clean ⊢
      refine ⟨clean, ?_⟩
      first | rfl | trivial

theorem cert_update (c : Ctx Ty) (a : AState Ty) (k : Nat) (p : RPlace Ty) (f : Nat)
    (args : List (Arg Ty)) (writes : List (RPlace Ty))
    (facts : EvFacts c a (.update p f args writes))
    (clean : (evStep c a (.update p f args writes)).2 = []) :
    ∃ evs, Survives c a (.update p f args writes) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.update p f args writes), ∀ l' ∈ sa.locs,
        AnswersIn c (.update p f args writes) sa l' evs := by
  obtain ⟨cleanC, hstate⟩ := update_shape c a p f args writes clean
  obtain ⟨evsC, sC, infoC, _⟩ := callStep_steps c a args writes none cleanC
  obtain ⟨evsW, sW, wInfo⟩ := writeInfo_steps c (callStep c a args writes none).1 p
  have total : Steps c a (evStep c a (.update p f args writes)).1 (evsC ++ evsW) := by
    rw [hstate]
    exact sC.trans sW
  refine ⟨evsC ++ evsW, total.survives, ?_⟩
  have wi : WriteInfo c a p (evsC ++ evsW) :=
    (wInfo.resolve sC).mono fun e he => List.mem_append.mpr (.inr he)
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append, List.mem_singleton] at hs
  rcases hs with (hs | hs) | hs
  · exact .of_read (allRead_resolveAccesses c a p sa hs)
  · subst hs
    by_cases ht : targetConsumed c p = true
    · simp only [ht, ite_true] at hl' ⊢
      exact place_cert _ rfl (fun l' h => h) (Or.inr ⟨rfl, rfl⟩) wi
        (facts.keptUpdate p f args writes rfl) l' hl'
    · have ht' : targetConsumed c p = false := by simpa using ht
      simp only [ht', Bool.false_eq_true, ite_false] at hl' ⊢
      exact .of_read rfl
  · obtain ⟨arg, harg, hsa⟩ := List.mem_flatMap.mp hs
    cases arg with
    | own l =>
      exact leaf_cert c a _ l (evsC ++ evsW)
        (fun q hq => (infoC l harg q hq).mono fun e he => List.mem_append.mpr (.inl he)) sa hsa l' hl'
    | ref q => exact .of_read (allRead_resolveAccesses c a q sa hsa)

theorem cert_call (c : Ctx Ty) (a : AState Ty) (k : Nat) (f : Nat) (args : List (Arg Ty))
    (writes : List (RPlace Ty)) (dest : Option String) (tail : Bool)
    (facts : EvFacts c a (.call f args writes dest tail))
    (clean : (evStep c a (.call f args writes dest tail)).2 = []) :
    ∃ evs, Survives c a (.call f args writes dest tail) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.call f args writes dest tail), ∀ l' ∈ sa.locs,
        AnswersIn c (.call f args writes dest tail) sa l' evs := by
  have step : evStep c a (.call f args writes dest tail) = callStep c a args writes dest := rfl
  rw [step] at clean
  obtain ⟨evs, s, info, _⟩ := callStep_steps c a args writes dest clean
  have total : Steps c a (evStep c a (.call f args writes dest tail)).1 evs := by
    rw [step]
    exact s
  refine ⟨evs, total.survives, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append] at hs
  rcases hs with hs | hs
  · obtain ⟨arg, harg, hsa⟩ := List.mem_flatMap.mp hs
    cases arg with
    | own l => exact leaf_cert c a _ l evs (info l harg) sa hsa l' hl'
    | ref q => exact .of_read (allRead_resolveAccesses c a q sa hsa)
  · split at hs
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      have hnone := facts.machine _ (machine_tempName "arg" i)
      exact untyped_binder_cert (fun t h => by rw [hnone] at h; cases h)
        (Or.inr (Or.inr (Or.inr ⟨hnone, temp_not_entry "arg" i 'a' ['r', 'g'] rfl (by decide)⟩))) _ rfl l' hl'
    · simp at hs

theorem binders_steps (c : Ctx Ty) (bs : List (String × Nat)) :
    ∀ s : AState Ty, ∃ evs, Steps c s
        (bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) s) evs ∧
      ∀ y ∈ bs.map (·.1), WriteInfo c s (wholeOf y) evs := by
  induction bs with
  | nil => intro s; exact ⟨[], .refl, fun y hy => by simp at hy⟩
  | cons b bs ih =>
    intro s
    obtain ⟨x, i⟩ := b
    obtain ⟨e1, t1, w1⟩ := writeInfo_steps c s (wholeOf x)
    obtain ⟨e2, t2, info2⟩ := ih ((writeEffect c s (wholeOf x)).bind x)
    refine ⟨e1 ++ e2, (t1.bind x).trans t2, fun y hy => ?_⟩
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact w1.mono fun e he => List.mem_append.mpr (.inl he)
    · exact ((info2 y hy).resolve (t1.bind x)).mono fun e he => List.mem_append.mpr (.inr he)

theorem select_shape (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) (v : Nat) (bs : List (String × Nat))
    (cov : List Nat) (clean : (evStep c a (.select l v bs cov)).2 = []) :
    (useLeaf c a l).2 = [] ∧ (evStep c a (.select l v bs cov)).1 =
      bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) (useLeaf c a l).1 := by
  unfold evStep at clean ⊢
  exact ⟨(List.append_eq_nil_iff.mp clean).1, rfl⟩

theorem destructure_shape (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) (bs : List (String × Nat))
    (cov : List Nat) (clean : (evStep c a (.destructure l bs cov)).2 = []) :
    (useLeaf c a l).2 = [] ∧ (evStep c a (.destructure l bs cov)).1 =
      bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) (useLeaf c a l).1 := by
  unfold evStep at clean ⊢
  exact ⟨(List.append_eq_nil_iff.mp clean).1, rfl⟩

/-- The accesses of an operand's binders, written one whole binding each. -/
theorem binders_cert (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) (l : Leaf Ty)
    (bs : List (String × Nat)) (cov : List Nat) (consumes : Bool)
    (facts : EvFacts c a e) (own : ∀ x ∈ bs.map (·.1), x ∈ e.valueWrites)
    (evsL evsB : List (InvEv (Loc Ty) String)) (s' : AState Ty) (sL : Steps c a s' evsL)
    (infoL : ∀ p, l = .use p .move → ConsumeInfo c a p evsL)
    (infoB : ∀ y ∈ bs.map (·.1), WriteInfo c s' (wholeOf y) evsB) :
    ∀ sa ∈ leafAccesses kw c a l ++ bs.map (fun (x, _) => (⟨.write, [bindingLoc x], false, none, none⟩ : SAccess Ty)) ++
        (if consumes = true then
          cov.map (fun i => (⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ : SAccess Ty)) else []),
      ∀ l' ∈ sa.locs, AnswersIn c e sa l' (evsL ++ evsB) := by
  intro sa hs l' hl'
  simp only [List.mem_append] at hs
  rcases hs with (hs | hs) | hs
  · exact leaf_cert c a e l (evsL ++ evsB)
      (fun p hp => (infoL p hp).mono fun e he => List.mem_append.mpr (.inl he)) sa hs l' hl'
  · obtain ⟨⟨x, i⟩, hb, rfl⟩ := List.mem_map.mp hs
    have hx : x ∈ bs.map (·.1) := List.mem_map.mpr ⟨(x, i), hb, rfl⟩
    have wi : WriteInfo c a (wholeOf x) (evsL ++ evsB) :=
      ((infoB x hx).resolve sL).mono fun e he => List.mem_append.mpr (.inr he)
    obtain ⟨t, hd⟩ := isOwn_decl (facts.own x (own x hx))
    exact binder_cert wi (Or.inr (Or.inr (Or.inl ⟨t, hd⟩))) _ rfl l' hl'
  · split at hs
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      have hnone := facts.machine _ (machine_tempName s!"cov{k}_" i)
      have hcov : (s!"cov{k}_").toList = 'c' :: (['o', 'v'] ++ ((toString k).toList ++ "_".toList)) := by
        change ("cov" ++ toString k ++ "_").toList = _
        simp only [String.toList_append] <;> rfl
      exact untyped_binder_cert (fun t h => by rw [hnone] at h; cases h)
        (Or.inr (Or.inr (Or.inr ⟨hnone, temp_not_entry s!"cov{k}_" i 'c' _ hcov (by decide)⟩))) _ rfl l' hl'
    · simp at hs

theorem cert_select (c : Ctx Ty) (a : AState Ty) (k : Nat) (l : Leaf Ty) (v : Nat)
    (bs : List (String × Nat)) (cov : List Nat) (facts : EvFacts c a (.select l v bs cov))
    (clean : (evStep c a (.select l v bs cov)).2 = []) :
    ∃ evs, Survives c a (.select l v bs cov) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.select l v bs cov), ∀ l' ∈ sa.locs,
        AnswersIn c (.select l v bs cov) sa l' evs := by
  obtain ⟨cleanL, hstate⟩ := select_shape c a l v bs cov clean
  obtain ⟨evsL, sL, infoL⟩ := useLeaf_steps c a l cleanL
  obtain ⟨evsB, sB, infoB⟩ := binders_steps c bs (useLeaf c a l).1
  have total : Steps c a (evStep c a (.select l v bs cov)).1 (evsL ++ evsB) := by
    rw [hstate]
    exact sL.trans sB
  refine ⟨evsL ++ evsB, total.survives, ?_⟩
  intro sa hs l' hl'
  exact binders_cert c a k _ l bs cov l.consumes facts
    (fun x hx => facts.own x |> fun _ => by
      obtain ⟨⟨y, i⟩, hb, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨(y, i), hb, rfl⟩) evsL evsB _ sL infoL infoB sa hs l' hl'

theorem cert_destructure (c : Ctx Ty) (a : AState Ty) (k : Nat) (l : Leaf Ty)
    (bs : List (String × Nat)) (cov : List Nat) (facts : EvFacts c a (.destructure l bs cov))
    (clean : (evStep c a (.destructure l bs cov)).2 = []) :
    ∃ evs, Survives c a (.destructure l bs cov) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.destructure l bs cov), ∀ l' ∈ sa.locs,
        AnswersIn c (.destructure l bs cov) sa l' evs := by
  obtain ⟨cleanL, hstate⟩ := destructure_shape c a l bs cov clean
  obtain ⟨evsL, sL, infoL⟩ := useLeaf_steps c a l cleanL
  obtain ⟨evsB, sB, infoB⟩ := binders_steps c bs (useLeaf c a l).1
  have total : Steps c a (evStep c a (.destructure l bs cov)).1 (evsL ++ evsB) := by
    rw [hstate]
    exact sL.trans sB
  refine ⟨evsL ++ evsB, total.survives, ?_⟩
  intro sa hs l' hl'
  exact binders_cert c a k _ l bs cov l.consumes facts
    (fun x hx => by
      obtain ⟨⟨y, i⟩, hb, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨(y, i), hb, rfl⟩) evsL evsB _ sL infoL infoB sa hs l' hl'

/-- A binder that holds a reference, written with no invalidation. -/
theorem ref_binder_cert {c : Ctx Ty} {a : AState Ty} {e : Ev Ty} (facts : EvFacts c a e) {y : String}
    (hy : y ∈ e.boundRefs) (evs : List (InvEv (Loc Ty) String)) :
    ∀ sa : SAccess Ty, sa = ⟨.write, [bindingLoc y], false, none, none⟩ →
      ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs := by
  obtain ⟨t, hd⟩ := facts.refs y hy
  exact untyped_binder_cert (fun t' h => by rw [hd] at h; cases h) (Or.inl hy)

/-- A read or a claim of a cell's word: no read ends a reference, and the word
is at no location. -/
theorem cert_decide (c : Ctx Ty) (a : AState Ty) (k : Nat) (h : RPlace Ty) (claim : Bool) :
    ∃ evs, Survives c a (.decide h claim) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.decide h claim), ∀ l' ∈ sa.locs, AnswersIn c (.decide h claim) sa l' evs := by
  refine ⟨[], fun _ _ _ ev hev => by simp at hev, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with hs | rfl | rfl
  · exact .of_read (allRead_resolveAccesses c a h sa hs)
  · exact .of_read rfl
  · cases hl'

theorem cert_formRef (c : Ctx Ty) (a : AState Ty) (k : Nat) (r : String) (p : RPlace Ty)
    (facts : EvFacts c a (.formRef r p)) :
    ∃ evs, Survives c a (.formRef r p) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.formRef r p), ∀ l' ∈ sa.locs, AnswersIn c (.formRef r p) sa l' evs := by
  refine ⟨[], fun _ _ _ ev hev => by simp at hev, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | hs
  · exact .of_read (allRead_resolveAccesses c a p sa hs)
  · exact ref_binder_cert facts (by simp [Ev.boundRefs]) _ _ hs l' hl'

theorem cert_formEntries (c : Ctx Ty) (a : AState Ty) (k : Nat) (r : String) (m ks : RPlace Ty)
    (i : Sym) (facts : EvFacts c a (.formEntries r m ks i)) :
    ∃ evs, Survives c a (.formEntries r m ks i) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.formEntries r m ks i), ∀ l' ∈ sa.locs,
        AnswersIn c (.formEntries r m ks i) sa l' evs := by
  refine ⟨[], fun _ _ _ ev hev => by simp at hev, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with (hs | hs) | rfl | hs
  · exact .of_read (allRead_resolveAccesses c a m sa hs)
  · exact .of_read (allRead_resolveAccesses c a ks sa hs)
  · exact .of_read rfl
  · exact ref_binder_cert facts (by simp [Ev.boundRefs]) _ _ hs l' hl'

theorem cert_formRange (c : Ctx Ty) (a : AState Ty) (k : Nat) (r : String) (b : RPlace Ty) (lo hi : Sym)
    (facts : EvFacts c a (.formRange r b lo hi)) :
    ∃ evs, Survives c a (.formRange r b lo hi) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.formRange r b lo hi), ∀ l' ∈ sa.locs,
        AnswersIn c (.formRange r b lo hi) sa l' evs := by
  refine ⟨[], fun _ _ _ ev hev => by simp at hev, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses] at hs
  split at hs
  · simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact .of_read (allRead_resolveAccesses c a _ sa hs)
    · exact ref_binder_cert facts (by simp [Ev.boundRefs]) _ _ hs l' hl'
  · simp at hs

theorem cert_selectRef (c : Ctx Ty) (a : AState Ty) (k : Nat) (p : RPlace Ty) (v : Nat)
    (bs : List (String × Nat)) (facts : EvFacts c a (.selectRef p v bs)) :
    ∃ evs, Survives c a (.selectRef p v bs) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.selectRef p v bs), ∀ l' ∈ sa.locs,
        AnswersIn c (.selectRef p v bs) sa l' evs := by
  refine ⟨[], fun _ _ _ ev hev => by simp at hev, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append] at hs
  rcases hs with hs | hs
  · exact .of_read (allRead_resolveAccesses c a p sa hs)
  · obtain ⟨⟨x, i⟩, hb, rfl⟩ := List.mem_map.mp hs
    exact ref_binder_cert facts (List.mem_map.mpr ⟨(x, i), hb, rfl⟩) _ _ rfl l' hl'

theorem cert_atomicBegin (c : Ctx Ty) (a : AState Ty) (k : Nat) (x : String) (h : RPlace Ty)
    (g : List (RPlace Ty)) (facts : EvFacts c a (.atomicBegin x h g)) :
    ∃ evs, Survives c a (.atomicBegin x h g) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.atomicBegin x h g), ∀ l' ∈ sa.locs,
        AnswersIn c (.atomicBegin x h g) sa l' evs := by
  refine ⟨[], fun _ _ _ ev hev => by simp at hev, ?_⟩
  intro sa hs l' hl'
  simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with hs | rfl | rfl
  · exact .of_read (allRead_resolveAccesses c a h sa hs)
  · exact .of_read rfl
  · obtain ⟨t, hd⟩ := facts.begin x h g rfl
    exact untyped_binder_cert (fun t' h' => by rw [hd] at h'; cases h')
      (Or.inr (Or.inl ⟨h, g, rfl⟩)) _ rfl l' hl'

/-- Every event but a window operation and a transfer. -/
theorem ev_cert (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) (facts : EvFacts c a e)
    (clean : (evStep c a e).2 = []) (notPop : ∀ b x, e ≠ .pop b x)
    (notTransfer : ∀ f n, e ≠ .transfer f n) :
    ∃ evs, Survives c a e evs ∧
      ∀ sa ∈ evAccesses kw c a k e, ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs := by
  cases e with
  | init x s => exact cert_init c a k x s facts clean
  | assign p s => exact cert_assign c a k p s facts clean
  | update p f args ws => exact cert_update c a k p f args ws facts clean
  | swap p q => exact cert_swap c a k p q facts clean
  | read p => exact cert_reads c a k _ ((allRead_resolveAccesses c a p).append fun _ h => valueRead_read h)
  | formRef r p => exact cert_formRef c a k r p facts
  | formEntries r m ks i => exact cert_formEntries c a k r m ks i facts
  | formRange r b lo hi => exact cert_formRange c a k r b lo hi facts
  | test p v => exact cert_reads c a k _ ((allRead_resolveAccesses c a p).append (AllRead.single rfl))
  | selectRef p v bs => exact cert_selectRef c a k p v bs facts
  | select l v bs cov => exact cert_select c a k l v bs cov facts clean
  | destructure l bs cov => exact cert_destructure c a k l bs cov facts clean
  | call f args ws dest tail => exact cert_call c a k f args ws dest tail facts clean
  | ret s r => exact cert_ret c a k s r clean
  | storeRef r into => exact cert_reads c a k _ AllRead.nil
  | pop b x => exact absurd rfl (notPop b x)
  | share x s t => exact cert_share c a k x s t clean
  | close x y => exact cert_close c a k x y facts clean
  | scopeExit scopes => exact cert_reads c a k _ AllRead.nil
  | branch p => exact cert_reads c a k _ ((allRead_resolveAccesses c a p).append (AllRead.single rfl))
  | transfer f n => exact absurd rfl (notTransfer f n)
  | start f args dest => exact cert_start c a k f args dest clean
  | join => exact cert_reads c a k _ AllRead.nil
  | joinOne x => exact cert_reads c a k _ AllRead.nil
  | input x t => exact cert_reads c a k _ AllRead.nil
  | handle x h => exact cert_reads c a k _ ((allRead_resolveAccesses c a h).append (AllRead.single rfl))
  | atomicBegin x h g => exact cert_atomicBegin c a k x h g facts
  | atomicEnd x => exact cert_reads c a k _ AllRead.nil
  | decide h claim => exact cert_decide c a k h claim

/-- An end take, for the accesses of it that are reads or write a whole binding:
its destination is written after every reference into its window was ended. -/
theorem cert_pop (c : Ctx Ty) (a : AState Ty) (k : Nat) (b : RPlace Ty) (x : String)
    (facts : EvFacts c a (.pop b x)) (clean : (evStep c a (.pop b x)).2 = []) :
    ∃ evs, Survives c a (.pop b x) evs ∧
      ∀ sa ∈ evAccesses kw c a k (.pop b x), (sa.kind = .read ∨ sa.place = none) →
        ∀ l' ∈ sa.locs, AnswersIn c (.pop b x) sa l' evs := by
  have step : evStep c a (.pop b x) = popStep c a b x := rfl
  rw [step] at clean
  have chk : accessRejection c a b = none := by
    cases hr : accessRejection c a b with
    | none => rfl
    | some r => simp [popStep, hr] at clean
  obtain ⟨st'', evs0, s0, hstep⟩ : ∃ (st'' : AState Ty) (evs0 : List (InvEv (Loc Ty) String)),
      Steps c a st'' evs0 ∧ (evStep c a (.pop b x)).1 = (writeEffect c st'' (wholeOf x)).bind x := by
    cases hp : c.body.placeTy c.tc b with
    | some w =>
      obtain ⟨evsE, sE⟩ := endWindowRefs_steps c a b w (fun _ _ => false)
      exact ⟨_, evsE, sE, by simp [step, popStep, chk, hp]⟩
    | none =>
      exact ⟨_, _, ((Steps.refl (c := c) (a := a)).recordWrite (resolve a b)).invalidate
        (.other fun t => (resolve a b).any (overlapsLoc c.tc c.proves t))
        "a window operation destroyed its selection", by simp [step, popStep, chk, hp]⟩
  obtain ⟨evsW, sW, wInfo⟩ := writeInfo_steps c st'' (wholeOf x)
  have total : Steps c a (evStep c a (.pop b x)).1 (evs0 ++ evsW) := by
    rw [hstep]
    exact (s0.trans sW).bind x
  refine ⟨evs0 ++ evsW, total.survives, ?_⟩
  intro sa hs hkind l' hl'
  simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with hs | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .of_read (allRead_resolveAccesses c a b sa hs)
  · exact .of_read rfl
  · exact .of_read rfl
  · exact .of_read rfl
  · rcases hkind with hk | hk
    · simp at hk
    · have hpn : c.body.placeTy c.tc b = none := by simpa using hk
      simp [hpn] at hl'
  · rcases hkind with hk | hk <;> simp at hk
  · have wi : WriteInfo c a (wholeOf x) (evs0 ++ evsW) :=
      (wInfo.resolve s0).mono fun e he => List.mem_append.mpr (.inr he)
    obtain ⟨t, hd⟩ := isOwn_decl (facts.own x (by simp [Ev.valueWrites]))
    exact binder_cert wi (Or.inr (Or.inr (Or.inl ⟨t, hd⟩))) _ rfl l' hl'


/-- An end take ends every reference that depends on a key set in the filled
slots of its window [OP-10, PRE-1]. -/
theorem pop_keys (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (dest : String)
    (h : Holder Ty) (t : Ty) (valid : h.invalid = none)
    (checked : accessRejection c a p = none) (typed : c.body.placeTy c.tc p = some t)
    (kept : h ∈ (evStep c a (.pop p dest)).1.holders) :
    ∀ w ∈ resolve a p, ∀ k ∈ h.dependencies,
      mayProperPrefixAt c w k.selector = false ∨
        overlapsLoc c.tc c.proves k.selector (w.extend [.part t .filled]) = false := by
  let event : Loc Ty → InvEv (Loc Ty) String := fun w => .other fun l => intoWindow c t w l && !(false : Bool)
  have window : Steps c a (endWindowRefs c a p t (fun _ _ => false)) ((resolve a p).map event) :=
    (foldl_steps c (resolve a p) event _ a).recordWrite _
  obtain ⟨evsW, write, _⟩ := writeInfo_steps c (endWindowRefs c a p t (fun _ _ => false)) (wholeOf dest)
  have step : (evStep c a (.pop p dest)).1 =
      (writeEffect c (endWindowRefs c a p t (fun _ _ => false)) (wholeOf dest)).bind dest := by
    simp only [evStep, popStep, checked, typed]
  rw [step] at kept
  have passed := ((window.trans write).bind dest).survive_keys valid kept
  intro w hw k hk
  have test := passed (event w) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨w, hw, rfl⟩))) k hk
  cases above : mayProperPrefixAt c w k.selector with
  | false => exact Or.inl rfl
  | true => exact Or.inr (by simpa [event, invalidates, intoWindow, above] using test)

/-- Every event of an ordinary node: the accesses of an end take that write a place of its window
are left to `RowPopShares`. -/
theorem cert_event (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) (facts : EvFacts c a e)
    (clean : (evStep c a e).2 = []) (notTransfer : ∀ f n, e ≠ .transfer f n) :
    ∃ evs, Survives c a e evs ∧
      ∀ sa ∈ evAccesses kw c a k e, (∀ b x, e = .pop b x → sa.kind = .read ∨ sa.place = none) →
        ∀ l' ∈ sa.locs, AnswersIn c e sa l' evs := by
  by_cases hp : ∃ b x, e = .pop b x
  · obtain ⟨b, x, rfl⟩ := hp
    obtain ⟨evs, sv, ans⟩ := cert_pop c a k b x facts clean
    exact ⟨evs, sv, fun sa hs pop => ans sa hs (pop b x rfl)⟩
  · obtain ⟨evs, sv, ans⟩ := ev_cert c a k e facts clean (fun b x h => hp ⟨b, x, h⟩) notTransfer
    exact ⟨evs, sv, fun sa hs _ => ans sa hs⟩

end Kernel.RowEditEvents
