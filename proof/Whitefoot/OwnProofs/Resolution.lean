module

public import Whitefoot.OwnProofs.Consequences
public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OwnProofs.SuffixOverlap

/-!
# Part L4, block G, part 2. First-event places [REF-1, REF-2, OWN-17]

The first event starts in the recorded state even if the machine cannot
finish the row. Operand evaluation can end validity and liveness. The
checks at each operand therefore give the required facts on entry too.
-/

@[expose] public section


namespace Kernel
namespace FirstEvent

variable {Ty : Type}

/-- The lookup used by both the access check and static resolution. -/
def Valid (hs : List (Holder Ty)) (x : String) : Prop :=
  ∃ h, hs.find? (·.name == x) = some h ∧ h.invalid = none

/-- Consumption keeps holder names, and can only remove facts needed by
later operands. The names include holders already invalid on entry. -/
structure Restricts (a s : AState Ty) : Prop where
  names : s.holders.map Holder.name = a.holders.map Holder.name
  valid : ∀ x, Valid s.holders x → Valid a.holders x
  live : ∀ x, x ∈ s.live → x ∈ a.live

variable {a s u : AState Ty}

theorem Restricts.refl (a : AState Ty) : Restricts a a :=
  ⟨rfl, fun _ h => h, fun _ h => h⟩

theorem Restricts.trans (h : Restricts a s) (k : Restricts s u) : Restricts a u :=
  ⟨k.names.trans h.names, fun x hv => h.valid x (k.valid x hv), fun x hl => h.live x (k.live x hl)⟩

theorem Restricts.recordWrite (h : Restricts a s) (ws : List (Loc Ty)) : Restricts a (s.recordWrite ws) :=
  ⟨h.names, h.valid, h.live⟩

theorem valid_map (f : Holder Ty → Holder Ty) (hn : ∀ h, (f h).name = h.name)
    (hv : ∀ h, (f h).invalid = none → h.invalid = none) (hs : List (Holder Ty)) (x : String) :
    Valid (hs.map f) x → Valid hs x := by
  induction hs with
  | nil => simp [Valid]
  | cons h hs ih =>
    by_cases he : h.name = x
    · simpa [Valid, List.find?, hn, he] using hv h
    · have hne : (h.name == x) = false := by simp [he]
      simpa only [Valid, List.map_cons, List.find?, hn, hne] using ih

variable [DecidableEq Ty] {c : Ctx Ty} {p : RPlace Ty}

omit [DecidableEq Ty] in
/-- Ending some of the references keeps their names and makes none valid. -/
theorem Restricts.ended (h : Restricts a s) (hit : Holder Ty → Bool) (why : String) :
    Restricts a { s with holders := s.holders.map fun g =>
      if g.invalid.isNone && hit g then { g with invalid := some why } else g } := by
  apply h.trans
  let f := fun g : Holder Ty =>
    if g.invalid.isNone && hit g then { g with invalid := some why }
    else g
  have hn : ∀ g, (f g).name = g.name := by intro g; unfold f; split <;> rfl
  refine ⟨?_, valid_map f hn ?_ s.holders, fun _ h => h⟩
  · change (s.holders.map f).map Holder.name = _
    simp [List.map_map, Function.comp_def, hn]
  · intro g
    unfold f
    split <;> simp

theorem Restricts.invalidate (h : Restricts a s) (c : Ctx Ty) (e : InvEv (Loc Ty) String) (why : String) :
    Restricts a (s.invalidate c e why) := h.ended (·.endedBy c e) why

theorem Restricts.takeTarget (h : Restricts a s) (c : Ctx Ty) (l : Loc Ty) (why : String) :
    Restricts a (s.takeTarget c l why) := h.ended (·.endedByTake c l) why

theorem consumes (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Restricts a (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · rename_i x _
    apply Restricts.recordWrite
    apply ((Restricts.refl a).invalidate c (.consume (.path (wholeOf x)))
      s!"a consumption of {x} or a part of it").trans
    exact ⟨rfl, fun _ h => h, fun _ h => List.mem_of_mem_erase h⟩
  · apply Restricts.recordWrite
    exact Joins.fold_inv (Restricts a) (.refl a) (fun _ h _ _ => h.invalidate _ _ _)

/-- A whole owned operand must also be live. A substituted write may
project from such an operand even when the argument names the whole. -/
def Ready (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop :=
  (∀ x, holderOf c p = some x → Valid a.holders x) ∧
  (∀ x, ownRoot c p = some x → x ∈ a.live)

theorem Ready.place (h : Ready c a p) : placeReady c a p :=
  ⟨h.1, fun x hx _ => h.2 x hx⟩

theorem Restricts.back (h : Restricts a s) (hp : Ready c s p) : Ready c a p :=
  ⟨fun x hx => h.valid x (hp.1 x hx), fun x hx => h.live x (hp.2 x hx)⟩

theorem Restricts.back_place (h : Restricts a s) (hp : placeReady c s p) : placeReady c a p :=
  ⟨fun x hx => h.valid x (hp.1 x hx), fun x hx hs => h.live x (hp.2 x hx hs)⟩

theorem no_owner (hh : holderOf c p ≠ none) : ownRoot c p = none := by
  rcases p with ⟨r, steps⟩
  cases r <;> cases steps <;> try exact (hh rfl).elim
  rename_i step rest
  cases step <;> try exact (hh rfl).elim
  simp [ownRoot]

theorem placed (h : placeRejection c a p = none) : Ready c a p := by
  unfold placeRejection at h
  split at h
  · contradiction
  cases hh : holderOf c p with
  | none =>
    simp only [hh, deadUseRejection] at h
    refine ⟨by simp [hh], ?_⟩
    intro x hx
    rw [hx] at h
    simpa using h
  | some x =>
    have hn := no_owner (c := c) (p := p) (by simp [hh])
    refine ⟨?_, by simp [hn]⟩
    intro y hy
    rw [hh] at hy
    cases hy
    cases hf : a.holders.find? (·.name == x) with
    | none => simp [hh, hf] at h
    | some g =>
      refine ⟨g, hf, ?_⟩
      cases hi : g.invalid with
      | none => rfl
      | some why => simp [hh, hf, hi] at h

theorem access (h : accessRejection c a p = none) : Ready c a p := placed (access_placed h)

theorem formation (h : formationRejection c a p = none) : Ready c a p := by
  unfold formationRejection at h
  split at h
  · contradiction
  split at h
  · contradiction
  · exact access (by assumption)

omit [DecidableEq Ty] in
theorem holder_extend (c : Ctx Ty) (p : RPlace Ty) (ss : List (StepR Ty)) (hd : .deref ∉ ss) :
    holderOf c (p.extend ss) = holderOf c p := by
  rcases p with ⟨r, steps⟩
  cases steps with
  | nil =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      cases s <;> first | exact (hd List.mem_cons_self).elim | cases r <;> rfl
  | cons s ss => cases r <;> cases s <;> rfl

theorem owner_extend (c : Ctx Ty) (p : RPlace Ty) (ss : List (StepR Ty)) (hd : .deref ∉ ss) :
    ownRoot c (p.extend ss) = ownRoot c p := by
  simp [ownRoot, RPlace.extend, hd]

theorem Ready.subst (h : Ready c a p) (path : RowPath) : Ready c a (path.subst p) := by
  have hd : .deref ∉ path.steps.map (RowStep.toStepR (Ty := Ty)) := by
    intro hm
    obtain ⟨s, _, he⟩ := List.mem_map.mp hm
    cases s <;> cases he
  unfold Ready RowPath.subst
  rw [holder_extend _ _ _ hd, owner_extend _ _ _ hd]
  exact h

/-! ## The operands evaluated before an event's writes -/

def leafPlace : Leaf Ty → Option (RPlace Ty)
  | .lit _ => none
  | .use p _ => some p

def argPlace : Arg Ty → Option (RPlace Ty)
  | .own l => leafPlace l
  | .ref p => some p

abbrev Acc (Ty : Type) := AState Ty × List OwnRejection

/-- The rejection list only grows. A successful fold checked each place
in a state reached by restrictions of its initial state. -/
theorem operands {α : Type} (c : Ctx Ty) (place : α → Option (RPlace Ty))
    (step : Acc Ty → α → Acc Ty)
    (one : ∀ z x, Restricts z.1 (step z x).1 ∧
      ((step z x).2 = [] → z.2 = [] ∧ ∀ p, place x = some p → Ready c z.1 p))
    (xs : List α) (z : Acc Ty) :
    Restricts z.1 (xs.foldl step z).1 ∧
    ((xs.foldl step z).2 = [] → z.2 = [] ∧ ∀ p ∈ xs.filterMap place, Ready c z.1 p) := by
  induction xs generalizing z with
  | nil => exact ⟨.refl _, fun h => ⟨h, by simp⟩⟩
  | cons x xs ih =>
    obtain ⟨hs, hok⟩ := one z x
    obtain ⟨ht, hrest⟩ := ih (step z x)
    refine ⟨hs.trans ht, fun h => ?_⟩
    obtain ⟨hx, hr⟩ := hrest h
    obtain ⟨hz, hp⟩ := hok hx
    refine ⟨hz, ?_⟩
    intro p hm
    obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp hm
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hp p he
    · exact hs.back (hr p (List.mem_filterMap.mpr ⟨y, hy, he⟩))

def leafStep (c : Ctx Ty) (z : Acc Ty) (l : Leaf Ty) : Acc Ty :=
  let r := useLeaf c z.1 l
  (r.1, z.2 ++ r.2)

theorem leaf (c : Ctx Ty) (z : Acc Ty) (l : Leaf Ty) :
    Restricts z.1 (leafStep c z l).1 ∧
    ((leafStep c z l).2 = [] → z.2 = [] ∧ ∀ p, leafPlace l = some p → Ready c z.1 p) := by
  constructor
  · change Restricts z.1 (useLeaf c z.1 l).1
    cases l with
    | lit => exact .refl _
    | use p sp =>
      simp only [useLeaf]
      split
      · exact .refl _
      · cases sp with
        | bare => exact .refl _
        | move =>
          cases consumeRejection c p <;>
            cases countedRejection c c.counted ((resolve z.1 p).map Loc.root) <;>
            first | exact Restricts.refl _ | exact consumes c z.1 p
  · intro h
    obtain ⟨hz, hl⟩ := List.append_eq_nil_iff.mp h
    refine ⟨hz, ?_⟩
    cases l with
    | lit => simp [leafPlace]
    | use p sp =>
      intro q he
      cases he
      cases ha : accessRejection c z.1 p with
      | none => exact access ha
      | some r => simp [useLeaf, ha] at hl

theorem leaves (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty)) :
    Restricts a (useLeaves c a ls).1 ∧
    ((useLeaves c a ls).2 = [] → ∀ p ∈ ls.filterMap leafPlace, Ready c a p) := by
  have h := operands c leafPlace (leafStep c) (leaf c) ls (a, [])
  exact ⟨h.1, fun he => (h.2 he).2⟩

def argStep (c : Ctx Ty) (z : Acc Ty) : Arg Ty → Acc Ty
  | .own l => leafStep c z l
  | .ref p => (z.1, z.2 ++ (formationRejection c z.1 p).toList)

theorem argument (c : Ctx Ty) (z : Acc Ty) (x : Arg Ty) :
    Restricts z.1 (argStep c z x).1 ∧
    ((argStep c z x).2 = [] → z.2 = [] ∧ ∀ p, argPlace x = some p → Ready c z.1 p) := by
  cases x with
  | own l => exact leaf c z l
  | ref p =>
    refine ⟨.refl _, fun h => ?_⟩
    obtain ⟨hz, hp⟩ := List.append_eq_nil_iff.mp h
    refine ⟨hz, ?_⟩
    intro q he
    cases he
    exact formation (by simpa using hp)

theorem call_arguments {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : List String}
    (h : (callStep c a args ws d).2 = []) :
    ∀ p ∈ args.filterMap argPlace, Ready c a p := by
  have ha := operands c argPlace (argStep c) (argument c) args (a, [])
  apply (fun h => (ha.2 h).2)
  unfold callStep at h
  exact (List.append_eq_nil_iff.mp h).1

/-- A place that is ready and names no window's part is one the state accepts. -/
theorem Ready.placed (h : Ready c a p) (parts : namesPart p = false) : placeRejection c a p = none := by
  cases hh : holderOf c p with
  | some r =>
    obtain ⟨g, found, valid⟩ := h.1 r hh
    simp [placeRejection, parts, hh, found, valid]
  | none =>
    cases ho : ownRoot c p with
    | none => simp [placeRejection, parts, hh, deadUseRejection, ho]
    | some x => simp [placeRejection, parts, hh, deadUseRejection, ho, h.2 x ho]

/-- A reference operand names no window's part. -/
theorem argument_parts (c : Ctx Ty) : ∀ (args : List (Arg Ty)) (z : Acc Ty), (args.foldl (argStep c) z).2 = [] →
    ∀ p, Arg.ref p ∈ args → namesPart p = false
  | [], _, _, _, mem => absurd mem List.not_mem_nil
  | x :: xs, z, h, p, mem => by
    have clean := ((operands c argPlace (argStep c) (argument c) xs (argStep c z x)).2 h).1
    rcases List.mem_cons.mp mem with rfl | later
    · have formed : formationRejection c z.1 p = none := by simpa using (List.append_eq_nil_iff.mp clean).2
      unfold formationRejection at formed
      split at formed
      · cases formed
      split at formed
      · cases formed
      have placed := access_placed (by assumption)
      cases hn : namesPart p with
      | false => rfl
      | true => simp [placeRejection, hn] at placed
    · exact argument_parts c xs _ h p later

/-- What the state before an accepted call gives of its reference arguments. -/
theorem ref_ready {e : Ev Ty} (clean : (evStep c a e).2 = []) (mem : p ∈ e.refArgs) :
    Ready c a p ∧ namesPart p = false := by
  have call {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : List String} (h : (callStep c a args ws d).2 = [])
      (mem : Arg.ref p ∈ args) : Ready c a p ∧ namesPart p = false := by
    refine ⟨call_arguments h p (List.mem_filterMap.mpr ⟨_, mem, rfl⟩), argument_parts c args (a, []) ?_ p mem⟩
    unfold callStep at h
    exact (List.append_eq_nil_iff.mp h).1
  have written {args : List (Arg Ty)} (mem : p ∈ args.filterMap fun
      | .ref p => some p
      | .own _ => none) : Arg.ref p ∈ args := by
    obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp mem
    cases x with
    | own => cases eq
    | ref => cases eq; exact hx
  cases e with
  | call fn args ws dest tail => exact call (d := dest) clean (written mem)
  | update q f args ws =>
    simp only [evStep] at clean
    split at clean
    · contradiction
    · refine call (ws := ws) (d := []) ?_ (written mem)
      split at clean
      · simp at clean
      · exact clean
  | _ => cases mem

/-- A recorded write comes from one of the reference operands. Both
ordinary calls and updates use this substitution, at different offsets. -/
theorem write_ready {cb : Body Ty} {args : List (Arg Ty)} {off : Nat}
    (ha : ∀ p ∈ args.filterMap argPlace, Ready c a p)
    {i : Nat} {k : RowCat} (hm : (i, k, p) ∈ substRow cb args off) :
    Ready c a p := by
  obtain ⟨j, _, h⟩ := List.mem_flatMap.mp hm
  cases hj : args[j]? with
  | none => simp [hj] at h
  | some arg =>
    cases arg with
    | own => simp [hj] at h
    | ref q =>
      cases hb : cb.params[j + off]? with
      | none => simp [hj, hb] at h
      | some par =>
        obtain ⟨x, t, m⟩ := par
        simp only [hj, hb, List.mem_map, Prod.mk.injEq] at h
        obtain ⟨entry, _, _, _, rfl⟩ := h
        exact (ha q (List.mem_filterMap.mpr ⟨.ref q, List.mem_of_getElem? hj, rfl⟩)).subst entry.path

def Writes (prog : OwnProgram Ty) (e : Ev Ty) : Prop :=
  ∀ sub ws, e.calledRow prog = some (sub, ws) →
    ∀ p ∈ ws, ∃ i, (i, .writes, p) ∈ sub

theorem writes_at {prog : OwnProgram Ty} {b : Body Ty} {node : Node Ty} {e : Ev Ty}
    (hw : writesFromRows prog = true) (hb : b ∈ prog) (hn : node ∈ b.nodes) (he : e ∈ node.evs) :
    Writes prog e := by
  intro sub ws h p hp
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hw b hb) node hn) e he
  rw [h] at hh
  have hm := (Bool.and_eq_true_iff.mp hh).1
  have hc := List.all_eq_true.mp hm p hp
  obtain ⟨⟨i, k, q⟩, hi, hq⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
  by_cases hk : k = .writes
  · simp [hk] at hq
    subst k q
    exact ⟨i, hi⟩
  · simp [hk] at hq

theorem call_ready {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : List String}
    (h : (callStep c a args ws d).2 = []) {cb : Body Ty} {off : Nat}
    (hw : ∀ p ∈ ws, ∃ i, (i, .writes, p) ∈ substRow cb args off)
    (hp : p ∈ ws ++ args.filterMap (fun | .ref q => some q | .own (.use q _) => some q | _ => none)) :
    placeReady c a p := by
  have ha := call_arguments h
  rcases List.mem_append.mp hp with hm | hm
  · obtain ⟨i, hi⟩ := hw p hm
    exact (write_ready ha hi).place
  · obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hm
    apply Ready.place
    apply ha
    refine List.mem_filterMap.mpr ⟨x, hx, ?_⟩
    cases x with
    | ref => exact he
    | own l => cases l <;> exact he

theorem source {src : Src Ty} (h : (useLeaves c a src.leaves).2 = []) (hp : p ∈ src.places) :
    placeReady c a p := by
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp hp
  apply Ready.place
  apply (leaves c a src.leaves).2 h p
  exact List.mem_filterMap.mpr ⟨l, hl, by cases l <;> exact he⟩

theorem assigned {src : Src Ty} (h : (evStep c a (.assign p src)).2 = []) :
    (useLeaves c a src.leaves).2 = [] ∧ placeReady c a p := by
  let s := (useLeaves c a src.leaves).1
  have hs : Restricts a s := (leaves c a src.leaves).1
  have hok : (if (holderOf c p).isSome then accessRejection c s p else keyRejection c s p) = none ∧
      (∀ r, targetJudgment c s p ≠ .rejected r) ∧ (useLeaves c a src.leaves).2 = [] := by
    simp only [evStep] at h
    unfold s
    split at h
    · simp at h
    · rename_i he
      split at h
      · simp at h
      · rename_i ht
        exact ⟨he, by simp [ht], h⟩
      · rename_i notRejected _
        exact ⟨he, notRejected, h⟩
  refine ⟨hok.2.2, hs.back_place ?_⟩
  constructor
  · intro x hx
    have hacc := hok.1
    simp only [hx, Option.isSome_some, ↓reduceIte] at hacc
    exact (access hacc).1 x hx
  · intro x hx hn
    apply Classical.byContradiction
    intro hd
    exact hok.2.1 (c.reject "OWN-17" s!"a write of a place projected from the dead binding {x}")
      (by simp [targetJudgment, hx, hd, hn])

theorem event_ready {prog : OwnProgram Ty} {fn : Nat} {e : Ev Ty}
    (ht : evTyped c.tc prog fn c.body e = true) (hw : Writes prog e)
    (h : (evStep c a e).2 = []) (hp : p ∈ e.places) : placeReady c a p := by
  cases e with
  | init x s | share x s t => exact source (src := s) h hp
  | close x y =>
    obtain rfl := List.mem_singleton.mp hp
    apply Ready.place
    apply (leaves c a [.use (wholeOf y) .move]).2 h
    exact List.mem_filterMap.mpr ⟨_, List.mem_singleton_self _, rfl⟩
  | assign q s =>
    obtain ⟨hs, hq⟩ := assigned h
    rcases List.mem_cons.mp hp with rfl | hm
    · exact hq
    · exact source (src := s) hs hm
  | update q f args ws =>
    cases hb : prog[f]? with
    | none => simp [evTyped, hb] at ht
    | some cb =>
      have hw' := hw (substRow cb args 1) ws (by simp [Ev.calledRow, hb])
      simp only [evStep] at h
      split at h
      · contradiction
      · rename_i hq
        rw [Ev.places, List.cons_append] at hp
        rcases List.mem_cons.mp hp with rfl | hm
        · exact (access hq).place
        · apply call_ready (d := []) _ hw' hm
          split at h
          · simp at h
          · exact h
  | swap x y =>
    simp only [evStep] at h
    split at h <;> try contradiction
    rename_i hx hy
    simp [Ev.places] at hp
    rcases hp with rfl | rfl
    · exact (access (swapOperandAccess hx)).place
    · exact (access (swapOperandAccess hy)).place
  | read q | test q _ | branch q | decide q _ =>
    obtain rfl := List.mem_singleton.mp hp
    exact (access (by simpa [evStep] using h)).place
  | selectRef q v bs =>
    obtain rfl := List.mem_singleton.mp hp
    simp only [evStep] at h
    split at h
    · contradiction
    · exact (access (by assumption)).place
  | formRef x q =>
    obtain rfl := List.mem_singleton.mp hp
    simp only [evStep, formRef] at h
    split at h
    · contradiction
    · exact (formation (by assumption)).place
  | formEntries _ m keys _ =>
    simp only [evStep] at h
    split at h <;> try contradiction
    simp [Ev.places] at hp
    rcases hp with rfl | rfl <;> exact (formation (by assumption)).place
  | formRange x q lo hi =>
    obtain rfl := List.mem_singleton.mp hp
    simp only [evStep, formRange] at h
    split at h
    · contradiction
    · rename_i t _
      unfold formRef at h
      split at h
      · contradiction
      · rename_i hf
        have hr := formation hf
        have hd : .deref ∉ ([StepR.range t lo hi] : List (StepR Ty)) := by simp
        unfold Ready at hr
        rw [holder_extend _ _ _ hd, owner_extend _ _ _ hd] at hr
        exact Ready.place hr
  | select l _ _ _ | destructure l _ _ =>
    cases l with
    | lit => simp [Ev.places] at hp
    | use q sp =>
      obtain rfl := List.mem_singleton.mp hp
      simp only [evStep, List.append_eq_nil_iff] at h
      have hh := (leaf c (a, []) (.use p sp)).2 (by simpa [leafStep] using h.1)
      exact (hh.2 _ rfl).place
  | call f args ws d tail =>
    cases hb : prog[f]? with
    | none => simp [evTyped, hb] at ht
    | some cb =>
      exact call_ready (d := d) h (hw (substRow cb args 0) ws (by simp [Ev.calledRow, hb])) hp
  | ret s r =>
    cases r with
    | some => simp [evStep] at h
    | none =>
      have mem : p ∈ s.flatMap Src.places := by simpa [Ev.places] using hp
      obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp (Src.mem_places.mp mem)
      apply Ready.place
      apply (leaves c a (s.flatMap Src.leaves)).2 h p
      exact List.mem_filterMap.mpr ⟨l, hl, by cases l <;> exact he⟩
  | pop q x =>
    obtain rfl := List.mem_singleton.mp hp
    simp only [evStep, popStep] at h
    split at h
    · contradiction
    · exact (access (by assumption)).place
  | start _ args _ =>
    obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp hp
    apply Ready.place
    apply (leaves c a args).2 h p
    exact List.mem_filterMap.mpr ⟨l, hl, by cases l <;> exact he⟩
  | handle x q =>
    obtain rfl := List.mem_singleton.mp hp
    exact (access (by simpa [evStep] using h)).place
  | atomicBegin x q gd =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    simp only [evStep, List.append_eq_nil_iff] at h
    exact (access (by simpa using List.filterMap_eq_nil_iff.mp h.1 y hy)).place
  | prepareRef | storeRef | scopeExit | join | joinOne | input | atomicEnd => simp [Ev.places] at hp

end FirstEvent

theorem firstEventReady : FirstEventReady := by
  intro C P Ty _ _ R m st f fn j hr b node a hb hn ha e he p hp
  obtain ⟨post, hhead⟩ : ∃ post, node.evs = e :: post := by
    cases hs : node.evs with
    | nil => simp [hs] at he
    | cons x xs =>
      simp [hs] at he
      subst e
      exact ⟨xs, rfl⟩
  have hm : e ∈ node.evs := by simp [hhead]
  have hreal := realizes_of_runs hr
  have ht := (callsTyped_at hreal.2.2.2.1 hb (List.mem_of_getElem? hn) hm).1
  have hw := FirstEvent.writes_at hreal.2.2.2.2.2.2.1 (List.mem_of_getElem? hb)
    (List.mem_of_getElem? hn) hm
  exact FirstEvent.event_ready (c := ctxAt R.tc (R.pr fn) b j) ht hw
    (running_event_not_rejected hr hb hn ha [] e post hhead) hp

namespace FirstEvent

/-! ## Holder names at analysis entries

Static resolution looks up a holder by name before inspecting validity.
Even an invalid holder must therefore belong to a declared reference.
The summaries change targets and validity but introduce no names. -/

variable {Ty : Type} {b : Body Ty} {a s : AState Ty}

def DeclaredNames (b : Body Ty) (hs : List (Holder Ty)) : Prop :=
  ∀ h ∈ hs, b.isRef h.name = true

def Declared (b : Body Ty) (a : AState Ty) : Prop := DeclaredNames b a.holders

theorem Declared.restrict (h : Declared b a) (hs : Restricts a s) : Declared b s := by
  intro x hx
  have hm : x.name ∈ a.holders.map Holder.name := hs.names ▸ List.mem_map_of_mem (f := Holder.name) hx
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact h y hy

theorem Declared.bindRef (h : Declared b a) {x : String} (hx : b.isRef x = true) (ls : List (Loc Ty))
    (subjects : RefSubjects Ty := {}) {capturedRange : Bool} {deps : List (SelectionDep Ty)} :
    Declared b (a.bindRef x ls subjects capturedRange deps) := by
  intro g hg
  rcases List.mem_append.mp hg with hm | hm
  · exact h g (List.mem_filter.mp hm).1
  · rw [List.mem_singleton.mp hm]
    exact hx

theorem param_find (ps rest : List (String × Ty × BindMode)) (x : String) (t : Ty)
    (hn : (ps.map (·.1)).Nodup) (hm : (x, t, .ref) ∈ ps) :
    (ps ++ rest).find? (·.1 == x) = some (x, t, .ref) := by
  induction ps with
  | nil => simp at hm
  | cons p ps ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with he | he
    · subst p
      simp
    · have hx : p.1 ≠ x := by
        intro heq
        exact hne (List.mem_map.mpr ⟨_, he, heq.symm⟩)
      simpa [List.find?, hx] using ih htail he

theorem entry (hn : b.boundNames.Nodup) : Declared b (entryState b) := by
  unfold entryState
  apply Joins.fold_inv (Declared b) (by simp [Declared, DeclaredNames])
  rintro st hs ⟨x, t, m⟩ hm
  cases m with
  | own => exact hs
  | ref =>
    apply hs.bindRef
    simp [Body.isRef, Body.decl?, param_find b.params b.locals x t (List.nodup_append.mp hn).1 hm]

variable [DecidableEq Ty]

theorem Declared.write (h : Declared b a) (c : Ctx Ty) (p : RPlace Ty) :
    Declared b (writeEffect c a p) := by
  unfold writeEffect
  split
  · exact h
  · apply Joins.fold_inv (Declared b) h
    exact fun _ hs _ _ => hs.restrict ((Restricts.refl _).invalidate _ _ _)

theorem Declared.window (h : Declared b a) (c : Ctx Ty) (p : RPlace Ty) (t : Ty)
    (f : Loc Ty → Loc Ty → Bool) : Declared b (endWindowRefs c a p t f) := by
  unfold endWindowRefs
  apply Joins.fold_inv (Declared b) h
  exact fun _ hs _ _ => hs.restrict ((Restricts.refl _).invalidate _ _ _)

theorem Declared.call (h : Declared b a) (c : Ctx Ty) (args : List (Arg Ty)) (ws : List (RPlace Ty))
    (d : List String) : Declared b (callStep c a args ws d).1 := by
  have hs := h.restrict (operands c argPlace (argStep c) (argument c) args (a, [])).1
  have hw : Declared b (ws.foldl (writeEffect c) (args.foldl (argStep c) (a, [])).1) :=
    Joins.fold_inv (Declared b) hs (fun _ h _ _ => h.write _ _)
  unfold callStep
  exact Joins.fold_inv (Declared b) (Joins.fold_inv (Declared b) hw (fun _ h _ _ => h.window _ _ _ _))
    (fun _ h _ _ => h.write _ _)

theorem Declared.pop (h : Declared b a) (c : Ctx Ty) (p : RPlace Ty) (x : String) :
    Declared b (popStep c a p x).1 := by
  unfold popStep
  split
  · exact h
  · split
    · exact (h.window _ _ _ _).write _ _
    · have noted := (Restricts.refl a).recordWrite (resolve a p)
      exact (h.restrict (noted.invalidate _ _ _)).write _ _

theorem Declared.form (h : Declared b a) (c : Ctx Ty) {x : String} (hx : b.isRef x = true)
    (p : RPlace Ty) : Declared b (formRef c a x p).1 := by
  unfold formRef
  split
  · exact h
  · exact h.bindRef hx _ _

theorem Declared.event {prog : OwnProgram Ty} {fn : Nat} {c : Ctx Ty} (h : Declared c.body a)
    (e : Ev Ty) (ht : evTyped c.tc prog fn c.body e = true) : Declared c.body (evStep c a e).1 := by
  cases e with
  | init x src | share x src t =>
    exact (h.restrict (leaves c a src.leaves).1).write c (wholeOf x)
  | close x y => exact (h.restrict (leaves c a [.use (wholeOf y) .move]).1).write c (wholeOf x)
  | assign p src =>
    have hs := h.restrict (leaves c a src.leaves).1
    simp only [evStep]
    split
    · exact hs
    · split
      · exact hs
      · rename_i x _
        exact (Declared.write (a := (useLeaves c a src.leaves).1.bind x) hs c p)
      · exact hs.write c p
  | update p f args ws =>
    have hs := h.call c args ws []
    simp only [evStep]
    split
    · exact h
    · split <;> first | exact hs | exact hs.write c p
  | swap p q =>
    simp only [evStep]
    split <;> first | exact h | exact (h.write c p).write c q
  | read | prepareRef | decide | test | storeRef | branch | join => exact h
  | start _ args _ => exact h.restrict (leaves c a args).1
  | joinOne x | input x _ => exact h.write c (wholeOf x)
  | handle x _ => exact h.write c (wholeOf x)
  | atomicBegin x q gd =>
    refine AState.bindStates_keeps h fun s hs y hy => hs.bindRef ?_ _
    obtain ⟨t, _, decl, _⟩ := Ev.begun_typed ht hy
    simp [Body.isRef, decl]
  | atomicEnd x => exact h.restrict ((Restricts.refl a).invalidate c _ _)
  | formRef x p =>
    apply h.form
    simp only [evTyped] at ht
    split at ht <;> first | contradiction | rename_i t u hx _; simp [Body.isRef, hx]
  | formEntries x p keys i =>
    simp only [evStep]
    split
    · unfold AState.bindEntries
      apply h.bindRef
      simp only [evTyped] at ht
      split at ht <;> first | contradiction | rename_i t tm tk hx _ _; simp [Body.isRef, hx]
    all_goals exact h
  | formRange x p lo hi =>
    have hx : c.body.isRef x = true := by
      simp only [evTyped] at ht
      split at ht <;> first | contradiction | rename_i t u hx _; simp [Body.isRef, hx]
    simp only [evStep, formRange]
    split
    · exact h
    · exact h.form _ hx _
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact h
    · unfold selectRef
      apply Joins.fold_inv (Declared c.body) h
      rintro s hs ⟨x, i⟩ hm
      apply hs.bindRef (subjects := _)
      simp only [evTyped, Bool.and_eq_true] at ht
      obtain ⟨_, ht⟩ := ht
      split at ht
      · try simp only [Bool.and_eq_true] at ht
        have hx := List.all_eq_true.mp ht.2 (x, i) hm
        split at hx
        · rename_i t hd
          simp [Body.isRef, hd]
        · contradiction
      · contradiction
  | select l _ _ _ | destructure l _ _ =>
    simp only [evStep]
    apply Joins.fold_inv (Declared c.body) (h.restrict (leaf c (a, []) l).1)
    exact fun _ hs _ _ => hs.write _ _
  | call => exact h.call _ _ _ _
  | ret src r => cases r <;> exact h.restrict (leaves c a (src.flatMap Src.leaves)).1
  | pop => exact h.pop _ _ _
  | scopeExit scopes =>
    have hs := h.restrict ((Restricts.refl a).invalidate c (.scopeEnd scopes.flatten) "its root left scope")
    intro g hg
    exact hs g (List.mem_filter.mp hg).1

theorem DeclaredNames.join {xs ys : List (Holder Ty)} (hx : DeclaredNames b xs) (hy : DeclaredNames b ys) :
    DeclaredNames b (joinHolders xs ys) := by
  intro h hm
  rcases List.mem_append.mp hm with hl | hr
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
    split <;> exact hx g hg
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact hy g (List.mem_filter.mp hg).1

theorem DeclaredNames.enter {xs : List (Holder Ty)} {live : List String} (hx : DeclaredNames b xs) (j : Nat)
    (ys : List (Holder Ty)) : DeclaredNames b (enterHolders j live xs ys) := by
  intro h hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
  split <;> exact hx g hg

theorem DeclaredNames.atHeader {xs : List (Holder Ty)} (hx : DeclaredNames b xs) (k : Nat)
    (rb : List String) : DeclaredNames b (xs.map (Holder.atHeader k rb)) := by
  intro h hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
  rw [Holder.atHeader_name]
  exact hx g hg

theorem DeclaredNames.entering {xs : List (Holder Ty)} (hx : DeclaredNames b xs) (k : Nat)
    (rb : List String) : DeclaredNames b (xs.map (Holder.joinEntering k rb)) := by
  intro h hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
  rw [Holder.joinEntering_name]
  exact hx g hg

theorem DeclaredNames.keys {xs : List (Holder Ty)} (hx : DeclaredNames b xs) (k : Nat)
    (rb : List String) : DeclaredNames b (xs.map (Holder.joinKeySets k rb)) := by
  intro h hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
  rw [Holder.joinKeySets_name]
  exact hx g hg

theorem input {c : Ctx Ty} {ps : List (AState Ty)} (hn : c.body.boundNames.Nodup)
    (hs : ∀ s ∈ ps, Declared c.body s) (summary : List (Holder Ty)) :
    Declared c.body (passInput c ps summary).1 := by
  have hj : DeclaredNames c.body (joinEdges (ps.map (·.holders))) := by
    cases ps with
    | nil => simp [DeclaredNames, joinEdges]
    | cons s ss =>
      simp only [List.map_cons, joinEdges]
      apply Joins.fold_inv (DeclaredNames c.body) (hs s List.mem_cons_self)
      intro acc ha xs hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact ha.join (hs t (List.mem_cons_of_mem _ ht))
  unfold passInput
  split
  · exact (DeclaredNames.enter ((DeclaredNames.atHeader (entry hn) _ _).entering _ _) _ _).keys _ _
  · simp only [Declared]
    split <;> first | exact (((hj.atHeader _ _).entering _ _).enter _ _).keys _ _ | exact hj

theorem declared_at {prog : OwnProgram Ty} {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {fn j : Nat}
    (hn : namesFormed prog = true) (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hj : j < b.nodes.length) (hs : (analyzeBody tc pr b).pass.ins[j]? = some (some a)) :
    Declared b a := by
  have hnames := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hn b (List.mem_of_getElem? hb))).1
  obtain ⟨extra, _, he⟩ := settle_eq_runPass tc pr b (summaryFuel b) []
  let po := runPass tc pr b extra
  have good (k : Nat) (hk : k < b.nodes.length) :
      Declared b (Joins.input tc pr b extra po k).1 ∧ Declared b (Joins.output tc pr b extra po k).1 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hi : Declared b (Joins.input tc pr b extra po k).1 := by
        apply input (c := ctxAt tc pr b k) hnames
        intro s hm
        obtain ⟨i, hpred, hout⟩ := List.mem_filterMap.mp hm
        have lt := Joins.earlier hpred
        have le := Nat.lt_trans lt hk
        rw [(Joins.recorded tc pr b extra le).after] at hout
        have eq : (Joins.output tc pr b extra po i).1 = s := Option.some.inj hout
        rw [← eq]
        exact (ih i lt le).2
      refine ⟨hi, ?_⟩
      unfold Joins.output passEvents
      apply Joins.fold_inv (init := ((Joins.input tc pr b extra po k).1, []))
        (fun z : Acc Ty => Declared b z.1) hi
      intro z hz e hm
      have hnode : (b.nodes[k]?).getD {} ∈ b.nodes := by
        rw [List.getElem?_eq_getElem hk]
        exact List.getElem_mem hk
      exact Declared.event (c := ctxAt tc pr b k) hz e (callsTyped_at ht hb hnode hm).1
  unfold analyzeBody at hs
  rw [he] at hs
  have hi := (Joins.recorded tc pr b extra hj).before
  have eq : a = (Joins.input tc pr b extra po j).1 := Option.some.inj (Option.some.inj (hs.symm.trans hi))
  exact eq.symm ▸ (good j hj).1

/-! ## Extending the holder's concrete selection -/

variable {tc : TypeCells Ty} {v : Valuation} {store : Store} {act : ActId}

omit [DecidableEq Ty] in
theorem owned_fit {t : Ty} {q : Place} (h : holdsFitExcept tc store t q [] = true) :
    ∃ w, store.get? q = some (.owned w) := by
  unfold holdsFitExcept at h
  cases hg : store.get? q with
  | none => simp [exemptUnder, hg] at h
  | some held =>
    cases held <;> first | exact ⟨_, rfl⟩ | simp [exemptUnder, hg] at h

omit [DecidableEq Ty] in
theorem owned_targets {lent : ObjId → Bool} {held : Held} {ts : List Place} {x : String}
    (hf : heldFits lent tc store [] b x held = true) (ht : held.targets = some ts) :
    ∀ q ∈ ts, ∃ w, store.get? q = some (.owned w) := by
  unfold heldFits at hf
  split at hf
  · replace hf := (Bool.and_eq_true_iff.mp hf).1
    cases held with
    | owned => contradiction
    | ref p =>
      cases ht
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact owned_fit hf
    | range base es =>
      cases ht
      simp only [Held.sel?, selFitsExcept] at hf
      split at hf
      · exact fun q hq => owned_fit (List.all_eq_true.mp hf q hq)
      · contradiction
  · contradiction

omit [DecidableEq Ty] in
theorem exact_selection {held : Held} {ts : List Place} {p : RPlace Ty}
    (ht : held.targets = some ts) (hl : locHolds tc v store act (.path p) ts held.base = true) :
    ∃ x walk, held.sel? = some x ∧ concretize tc v store act p = some walk ∧ x.IsPrefix walk := by
  have hs := (Bool.and_eq_true_iff.mp hl).1
  simp only [locSelects] at hs
  cases hc : concretize tc v store act p with
  | none => simp [hc] at hs
  | some sel =>
    cases held with
    | owned => cases ht
    | ref q =>
      cases ht
      exact ⟨.one q, sel, rfl, rfl, Sel.matchesCapture_prefix (by simpa [hc, Held.base, Sel.places,
        Sel.base?] using hs)⟩
    | range b es =>
      have eq : es = ts := Option.some.inj ht
      subst ts
      exact ⟨.elems b es, sel, rfl, rfl, Sel.matchesCapture_prefix (by simpa [hc, Held.base,
        Sel.places, Sel.base?] using hs)⟩

omit [DecidableEq Ty] in
theorem extend_prefix (rest : List (StepR Ty)) {x walk y : Sel}
    (hp : x.IsPrefix walk) (hr : rest.foldl (ovStep tc v store) (some x) = some y) :
    ∃ z, rest.foldl (ovStep tc v store) (some walk) = some z ∧ y.IsPrefix z := by
  induction rest generalizing x walk with
  | nil => cases hr; exact ⟨walk, rfl, hp⟩
  | cons s ss ih =>
    simp only [List.foldl_cons, ovStep, Option.bind_some] at hr ⊢
    cases h : selStep tc v store x s with
    | none => rw [h, ov_none] at hr; contradiction
    | some u =>
      obtain ⟨z, hz, pre⟩ := selStep_prefix hp h
      rw [h] at hr
      rw [hz]
      exact ih pre hr

omit [DecidableEq Ty] in
/-- What a row path writes below a reference, as its selection's places. -/
theorem row_places {path : RowPath} {h : Held} {q : Place} (hq : q ∈ heldRowPlaces path (some h)) :
    q ∈ ovPlaces (rowSels path.steps h.sel?) := by
  unfold heldRowPlaces at hq
  rw [Option.bind_some] at hq
  cases s : rowSels path.steps h.sel? with
  | none => rw [s] at hq; cases hq
  | some x => rw [s] at hq; exact hq

/-- A captured prefix suffices for an exact path. For a cover the anchor
stays fixed and the row steps can only descend from a captured target. What
the steps write lies in storage a write may reach where the targets do, which
no target through a measure or in a frozen value does. -/
theorem extend_stored {l : Loc Ty} {held : Held}
    {ts : List Place} {steps : List RowStep} {q : Place} (ht : held.targets = some ts)
    (checks : argLocHolds tc v store act l ts held.base = true) (through : l.throughMeasure = false)
    (outside : l.throughContent = false)
    (hq : q ∈ ovPlaces (rowSels steps held.sel?)) :
    (l.extend (steps.map RowStep.toStepR)).stored tc v store act q = true := by
  obtain ⟨rest, hl⟩ := Bool.and_eq_true_iff.mp checks
  have stored := (Bool.and_eq_true_iff.mp rest).2
  rw [through, outside, Bool.false_or, Bool.false_or] at stored
  have hs : ovPlaces held.sel? = ts := by cases held <;> cases ht <;> rfl
  obtain ⟨y, hy, hyq⟩ := rowSels_below hq
  rw [hs] at hy
  obtain ⟨under, plain⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stored y hy)
  cases l with
  | path p =>
    obtain ⟨x, walk, hx, hc, hp⟩ := exact_selection ht hl
    rw [hx] at hq
    rw [Bool.not_eq_true'] at plain
    have more : leavesStorage tc v store (some walk) (steps.map RowStep.toStepR) = false := by
      cases x with
      | one z =>
        cases walk with
        | one => exact leavesStorage_one _ _
        | elems => exact False.elim hp
      | elems b es =>
        cases steps with
        | nil => rfl
        | cons a rest =>
          change q ∈ ovPlaces (rowSels rest none) at hq
          rw [rowSels_none] at hq
          exact absurd hq ov_mem_none
    cases hy : rowSels steps (some x) with
    | none => rw [hy] at hq; exact absurd hq ov_mem_none
    | some z =>
      rw [hy] at hq
      have hy' : (steps.map RowStep.toStepR).foldl (ovStep tc v store) (some x) = some z := by
        rw [fold_rowSteps]
        exact rowReach_of_sels hy
      obtain ⟨w, hw, pre⟩ := extend_prefix _ hp hy'
      refine Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨q, ?_, ov_covers_refl q⟩, ?_⟩
      · change q ∈ selPlaces tc v store act (p.extend (steps.map RowStep.toStepR))
        rw [ov_selPlaces]
        unfold RPlace.extend
        rw [ov_conc_append, hc, hw]
        exact pre.places_subset hq
      · rw [Bool.not_eq_true']
        refine leavesStorage_join plain ?_
        change leavesStorage tc v store (p.steps.foldl (ovStep tc v store) (rootSel store act p.root))
          (steps.map RowStep.toStepR) = false
        rw [show p.steps.foldl (ovStep tc v store) (rootSel store act p.root) = some walk from hc]
        exact more
  | cover anchor tag suf _ =>
    obtain ⟨z, hz, hzy⟩ := List.any_eq_true.mp under
    exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨z, hz, ov_covers_trans hzy hyq⟩, plain⟩

/-- Even if an event has another referent step, that step cannot
redirect the selection. At a root the original target holds an owned
value, and a frozen object's value holds no reference. Below a root the store
can only give an owned value or nothing. -/
theorem enclosed_fold (tc : TypeCells Ty) (v : Valuation) (store : Store) (ts : List Place)
    (ho : ∀ q ∈ ts, ∃ w, store.get? q = some (.owned w)) {outer : Option Sel}
    (steps : List (StepR Ty)) (start : Option Sel) (hs : ovPlaces start = ts)
    (enclosed : ∀ x, start = some x → Joins.EnclosesIn store outer x.places x.base?) :
    ∀ x, steps.foldl (ovStep tc v store) start = some x → Joins.EnclosesIn store outer x.places x.base? := by
  let inside := fun o : Option Sel => (∀ x, o = some x → Joins.EnclosesIn store outer x.places x.base?) ∧
    ∀ q ∈ ovPlaces o, q.path = [] → q ∈ ts ∨ q.root.isFrozen = true
  have hi : inside start := ⟨enclosed, fun q hq _ => .inl (hs ▸ hq)⟩
  suffices inside (steps.foldl (ovStep tc v store) start) from this.1
  apply Joins.fold_inv inside hi
  intro o h step _
  by_cases hd : step = .deref
  · subst step
    have he : ovStep tc v store o .deref = o := by
      cases o with
      | none => rfl
      | some sel =>
        cases sel with
        | elems => rfl
        | one q =>
          have deep (hq : q.path ≠ [] ∨ q.root.isFrozen = true) :
              ovStep tc v store (some (.one q)) .deref = some (.one q) :=
            ov_deref_deep (tc := tc) (val := v) (st := store) hq
          by_cases hq : q.path = []
          · rcases h.2 q (ov_mem_one.mpr rfl) hq with mem | frozen
            · obtain ⟨w, hw⟩ := ho q mem
              simp [ovStep, selStep, hw]
            · exact deep (.inr frozen)
          · exact deep (.inl hq)
    rw [he]
    exact h
  · refine ⟨fun x hx => ?_, fun q hq root => ?_⟩
    · cases o with
      | none => cases hx
      | some y =>
        have self : Joins.EnclosesIn store (some x) x.places x.base? :=
          ⟨fun w hw => .inl (.of_mem hw (ov_covers_refl w)), fun b hb => .inr (by
            cases x with
            | one => cases hb
            | elems base es => cases hb; exact ⟨_, es, rfl, rfl, rfl⟩)⟩
        rw [← hx] at self
        exact (h.1 y rfl).trans (Joins.enclosed_prefix (tc := tc) (v := v) [step] (some y)
          (fun s mem => by rw [List.mem_singleton.mp mem]; exact hd) self)
    · by_cases hc : step = .content
      · exact .inr (ov_content_frozen (hc ▸ ov_places_reach hq))
      obtain ⟨y, hy, cover⟩ := ov_step_cell hd hc (.inl hq)
      obtain ⟨same, tail, path⟩ := ov_covers_iff.mp cover
      have empty := (List.append_eq_nil_iff.mp (path.trans root)).1
      rcases hy with hy | ⟨b, _, n, _, _, rfl⟩
      · have eq : y = q := by
          cases y
          cases q
          simp only [Place.mk.injEq]
          exact ⟨same.symm, empty.trans root.symm⟩
        exact h.2 q (eq ▸ hy) root
      · simp [Place.below] at empty

theorem extend_selection {lent : ObjId → Bool} {held : Held} {ts : List Place} {x : String} {l : Loc Ty}
    (ht : held.targets = some ts) (hf : heldFits lent tc store [] b x held = true)
    (hl : locHolds tc v store act l ts held.base = true)
    (rest : List (StepR Ty)) {sel : Sel} (hr : rest.foldl (ovStep tc v store) held.sel? = some sel)
    (q : Place) (hq : q ∈ sel.places) :
    concretizesB tc v store act (l.extend rest) q = true := by
  cases l with
  | path p =>
    obtain ⟨x, walk, hx, hc, hp⟩ := exact_selection ht hl
    rw [hx] at hr
    obtain ⟨z, hz, pre⟩ := extend_prefix rest hp hr
    have full : concretize tc v store act (p.extend rest) = some z := by
      unfold concretize RPlace.extend
      rw [List.foldl_append]
      change rest.foldl (ovStep tc v store) (concretize tc v store act p) = some z
      rw [hc]
      exact hz
    simp [Loc.extend, concretizesB, full, pre.places_subset hq]
  | cover anchor tag suf _ =>
    have hs : ovPlaces held.sel? = ts := by cases held <;> cases ht <;> rfl
    have outer := Joins.enclosed_of_selects (Bool.and_eq_true_iff.mp hl).1
    have hu := enclosed_fold tc v store ts (owned_targets hf ht) rest held.sel? hs (by
      intro x hx
      have base : held.base = x.base? := by cases held <;> cases hx <;> rfl
      rw [hx] at hs
      have places : x.places = ts := hs
      rw [places, ← base]
      exact outer) sel hr
    exact Joins.under_iff.mpr (hu.1 q hq)

theorem resolve_ready {lent : ObjId → Bool} {trace : History} {rootTy : Root → Option Ty} {a : AState Ty}
    {p : RPlace Ty} {sel : Sel} {c : Ctx Ty}
    (hag : frameAgrees lent tc v store trace rootTy c.body act [] [] a = true)
    (hd : Declared c.body a) (hp : placeReady c a p)
    (hr : resolvePlace tc c.body v store act p = some sel) (q : Place) (hq : q ∈ sel.places) :
    ∃ l ∈ resolve a p, concretizesB tc v store act l q = true := by
  have plain (he : resolve a p = [.path p]) :
      ∃ l ∈ resolve a p, concretizesB tc v store act l q = true := by
    rw [he]
    exact ⟨_, List.mem_singleton_self _, by simp [concretizesB, concretize_of_resolvePlace hr, hq]⟩
  rcases p with ⟨root, steps⟩
  cases root <;> try exact plain rfl
  rename_i x
  cases steps with
  | nil => exact plain rfl
  | cons step rest =>
    cases step <;> try exact plain rfl
    cases hh : a.holders.find? (·.name == x) with
    | none => exact plain (by simp [resolve, hh])
    | some g =>
      have hm := List.mem_of_find?_eq_some hh
      have hn : g.name = x := by simpa using List.find?_some hh
      have hx : c.body.isRef x = true := hn ▸ hd g hm
      obtain ⟨g', hh', hv⟩ := hp.1 x (by simp [holderOf, hx])
      rw [hh] at hh'
      cases hh'
      obtain ⟨held, ts, hs, ht, hw, _, _, hf⟩ := holder_of_frameAgrees hag hm hv
      obtain ⟨l, hl, hloc⟩ := List.any_eq_true.mp hw
      refine ⟨l.extend rest, ?_, extend_selection ht hf hloc rest ?_ q hq⟩
      · simp only [resolve, hh]
        exact List.mem_map.mpr ⟨l, hl, rfl⟩
      · rw [hn] at hs
        simp only [resolvePlace, resolvePlaceWith, List.lookup, hx, ↓reduceIte, hs, Option.bind_some] at hr
        exact hr

end FirstEvent

/-- Each place selected at run time belongs to a static location. The
frame premise supplies the captured selection at the start of the node. -/
theorem resolveAgreesWithConcretize_of_framesAgree (hf : FramesAgree) : SeqRun.ResolveAgreesWithConcretize := by
  intro C P Ty _ _ R m st f fn j hr b node a hb hn ha e he p hp sel hs q hq
  have ready := firstEventReady C P Ty R m st f fn j hr b node a hb hn ha e he p hp
  have hreal := realizes_of_runs hr
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  have hd := FirstEvent.declared_at hreal.2.2.2.2.2.2.2.2.1 hreal.2.2.2.1 hb
    hj (Realized.ins_of_stateAt hb ha)
  exact FirstEvent.resolve_ready (c := ctxAt R.tc (R.pr fn) b j) (frameAgrees_running hf hr hb ha) hd ready hs q hq

end Kernel
