import Whitefoot.OwnProofs.RowNext

/-!
# Stack order for the waiting frames of block F

Activation numbers increase on calls. A reference in the store belongs to
a frame still on the stack and can name bindings at most as new as its own.
A saved destination has a stricter bound because the callee holds it for
the caller. Neither fact depends on the validity of a reference.
-/

namespace Kernel
namespace StackOrder

variable {C P Ty : Type} {n : Nat} {s t : Store} {act : ActId}

/-! ## Where a selection can point -/

private def Before (n : Nat) : Root → Prop
  | .binding a _ => a.2 < n
  | _ => True

private def Targets (n : Nat) (ts : List Place) (base : Option Place) : Prop :=
  (∀ q ∈ ts, Before n q.root) ∧ ∀ b, base = some b → Before n b.root

private def Selected (n : Nat) : Option Sel → Prop
  | none => True
  | some (.one p) => Before n p.root
  | some (.elems b es) => Before n b.root ∧ ∀ q ∈ es, Before n q.root

private theorem Before.mono {k : Nat} {r : Root} (h : Before k r) (le : k ≤ n) :
    Before n r := by
  cases r with
  | binding => exact Nat.lt_of_lt_of_le h le
  | _ => trivial

private theorem Targets.mono {k : Nat} {ts : List Place} {b : Option Place}
    (h : Targets k ts b) (le : k ≤ n) : Targets n ts b :=
  ⟨fun q hq => (h.1 q hq).mono le, fun p hp => (h.2 p hp).mono le⟩

private theorem selected_iff {v : Held} {ts : List Place} (ht : v.targets = some ts) :
    Selected n v.sel? ↔ Targets n ts v.base := by
  cases v <;> simp [Held.targets] at ht
  all_goals subst ts; simp [Selected, Held.sel?, Targets, Held.base, and_comm]

private def Bound (n : Nat) (s : Store) : Prop :=
  ∀ r v, (r, v) ∈ s.roots → Selected n v.sel?

private theorem Bound.get (h : Bound n s) {p : Place} {v : Held}
    (hg : s.get? p = some v) : Selected n v.sel? := by
  by_cases hp : p.path = []
  · have hr : s.root? p.root = some v := by simpa [Store.get?, hp] using hg
    exact h _ _ (ov_root?_mem hr)
  · obtain ⟨_, rfl⟩ := ov_get_deep hp hg
    trivial

private theorem Bound.root (h : Bound n s) (ha : act.2 < n) (r : SRoot) :
    Selected n (rootSel s act r) := by
  cases r with
  | binding => exact ha
  | constant => trivial
  | state => simp only [rootSel]; split <;> trivial
  | refParam =>
    simp only [rootSel]
    split
    · rename_i q he
      exact h _ _ (ov_root?_mem he)
    · rename_i b es he
      exact h _ _ (ov_root?_mem he)
    · trivial

section
variable [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}

private theorem Bound.step (h : Bound n s) {o : Option Sel} (ho : Selected n o) (k : StepR Ty) :
    Selected n (ovStep tc val s o k) := by
  cases o with
  | none => trivial
  | some sel =>
    rw [ov_step_some]
    cases sel with
    | one p =>
      by_cases hk : k = .deref
      · subst k
        simp only [selStep]
        split
        · rename_i q hg
          exact h.get hg
        · rename_i b es hg
          exact h.get hg
        · exact ho
      rcases ov_one_shape (tc := tc) (val := val) (st := s) p k hk with
        he | ⟨_, _, he⟩ | ⟨es, he, slots⟩
      · rw [he]; trivial
      · rw [he]; exact ho
      · rw [he]
        refine ⟨ho, fun q hq => ?_⟩
        obtain ⟨_, rfl⟩ := slots q hq
        exact ho
    | elems b es =>
      by_cases hk : k = .deref
      · subst k; exact ho
      rcases ov_elems_shape (tc := tc) (val := val) (st := s) b es k hk with
        he | ⟨q, hq, he⟩ | ⟨_, sub, he⟩
      · rw [he]; trivial
      · rw [he]; exact ho.2 q hq
      · rw [he]; exact ⟨ho.1, fun q hq => ho.2 q (sub.subset hq)⟩

private theorem Bound.path (h : Bound n s) (ha : act.2 < n) (p : RPlace Ty) :
    Selected n (concretize tc val s act p) := by
  rw [ov_conc_fold]
  exact Joins.fold_inv (Selected n) (h.root ha p.root) (fun _ ho k _ => h.step ho k)

private theorem Bound.place (h : Bound n s) (ha : act.2 < n)
    {l : Loc Ty} {q : Place} (hq : concretizesB tc val s act l q = true) : Before n q.root := by
  have member (p : RPlace Ty) (r : Place) (hr : r ∈ selPlaces tc val s act p) :
      Before n r.root := by
    have hp := h.path (tc := tc) (val := val) ha p
    rw [ov_selPlaces] at hr
    cases he : concretize tc val s act p with
    | none => rw [he] at hr; exact absurd hr ov_mem_none
    | some sel =>
      rw [he] at hp hr
      cases sel with
      | one => rw [ov_mem_one.mp hr]; exact hp
      | elems => exact hp.2 r hr
  cases l with
  | path p =>
    change (selPlaces tc val s act p).contains q = true at hq
    exact member p q (by simpa using hq)
  | cover p _ _ =>
    change (selPlaces tc val s act p).any (fun r => r.covers q) = true at hq
    obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp hq
    rw [(ov_covers_iff.mp hc).1]
    exact member p r hr

/-- A range under a cover can keep the anchor's base even when it
selects no elements. -/
private theorem Bound.location (h : Bound n s) (ha : act.2 < n)
    {l : Loc Ty} {ts : List Place} {base : Option Place}
    (hl : locHolds tc val s act l ts base = true) : Targets n ts base := by
  refine ⟨fun q hq => h.place ha (locHolds_concretizesB hl q hq), ?_⟩
  rintro b rfl
  have hs := (Bool.and_eq_true_iff.mp hl).1
  cases l with
  | path p =>
    have hp := h.path (tc := tc) (val := val) ha p
    simp only [locSelects] at hs
    split at hs
    · simp at hs
    · rename_i b' es he
      rw [he] at hp
      have eq := Option.some.inj (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hs).2)
      rw [eq]
      exact hp.1
    · cases hs
  | cover p _ _ =>
    simp only [locSelects, Bool.and_eq_true] at hs
    rcases Bool.or_eq_true_iff.mp hs.2 with hc | hb
    · exact h.place ha hc
    · split at hb
      · rename_i b' es he
        have hp := h.path (tc := tc) (val := val) ha p
        rw [he] at hp
        rw [← beq_iff_eq.mp hb]
        exact hp.1
      · cases hb

/-- The last two sources are a prepared argument and a copy made by a
transfer from a reference read in the store on entry. -/
private theorem Bound.binding (h : Bound n s) (ha : act.2 < n)
    {c : Ctx Ty} {sa : AState Ty} {es : List (Ev Ty)} {accs : List Access}
    {r : Root} {ts : List Place} {base : Option Place}
    (hm : refBindMatches c val s act sa es accs r ts base = true) :
    (∃ x, r = .binding act x) ∧ Targets n ts base := by
  cases r with
  | binding a x =>
    simp only [refBindMatches, Bool.and_eq_true] at hm
    refine ⟨⟨x, by rw [beq_iff_eq.mp hm.1]⟩, ?_⟩
    have hb := hm.2
    split at hb
    · obtain ⟨_, _, hl⟩ := List.any_eq_true.mp hb
      exact h.location ha hl
    · rcases Bool.or_eq_true_iff.mp hb with ht | hc
      · split at ht
        · obtain ⟨_, _, hi⟩ := List.any_eq_true.mp ht
          have hi' := (Bool.and_eq_true_iff.mp hi).2
          split at hi'
          · obtain ⟨_, _, hl⟩ := List.any_eq_true.mp hi'
            exact h.location ha hl
          · cases hi'
        · cases ht
      · obtain ⟨acc, _, hw⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hc).2
        have hv := (Bool.and_eq_true_iff.mp hw).2
        cases hg : s.get? acc.place with
        | none => simp [hg] at hv
        | some v =>
          simp only [hg, Bool.and_eq_true, beq_iff_eq] at hv
          rw [← hv.2]
          exact (selected_iff hv.1).mp (h.get hg)
  | _ => cases hm

private theorem Bound.actuals (h : Bound n s) (ha : act.2 < n)
    {c : Ctx Ty} {sa : AState Ty} {written : List (Arg Ty)} {ts : List Ty} {vs : List Held}
    (hm : argsMatch c val s t act sa ts written vs = true) :
    ∀ v ∈ vs, Selected n v.sel? := by
  induction ts generalizing written vs with
  | nil => cases written <;> cases vs <;> simp [argsMatch] at hm ⊢
  | cons ty ts ih =>
    cases written with
    | nil => cases hm
    | cons arg rest =>
      cases vs with
      | nil => simp
      | cons v vs =>
        have pair : Selected n v.sel? ∧ argsMatch c val s t act sa ts rest vs = true := by
          cases arg with
          | own =>
            cases v <;> simp only [argsMatch, Bool.and_eq_true] at hm
            · exact ⟨trivial, hm.2⟩
            · cases hm.1
            · cases hm.1
          | ref p =>
            simp only [argsMatch, Bool.and_eq_true] at hm
            refine ⟨?_, hm.2⟩
            have hl := hm.1.1
            cases ht : v.targets with
            | none => simp [ht] at hl
            | some qs =>
              simp only [ht, Bool.and_eq_true, List.any_eq_true] at hl
              obtain ⟨_, _, he⟩ := hl.2
              exact (selected_iff ht).mpr (h.location ha he)
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact pair.1
        · exact ih pair.2 w hw

end

/-! ## References installed by calls and rows -/

private theorem copies {xs ys : List Held} (len : xs.length = ys.length)
    (same : (xs.zip ys).all (fun (a, b) => a.sameRef b) = true)
    (hs : ∀ y ∈ ys, Selected n y.sel?) : ∀ x ∈ xs, Selected n x.sel? := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at same
      intro z hz
      rcases List.mem_cons.mp hz with hz | tail
      · subst x
        have eq := same.1
        simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at eq
        cases ht : z.targets with
        | none => simp [ht] at eq
        | some ts =>
          apply (selected_iff ht).mpr
          rw [eq.2]
          exact (selected_iff (eq.1.2.symm.trans ht)).mp (hs y List.mem_cons_self)
      · exact ih len same.2 (fun a ha => hs a (List.mem_cons_of_mem _ ha)) z tail

private theorem entries {b : Body Ty} {args : List (String × Held)}
    (he : entryArgsMatch b args = true)
    (hf : ∀ v ∈ (args.take b.params.length).map Prod.snd, Selected n v.sel?) :
    ∀ z ∈ args, Selected n z.2.sel? := by
  simp only [entryArgsMatch, Bool.and_eq_true, beq_iff_eq] at he
  have tail : ∀ y ∈ (args.drop b.params.length).map Prod.snd, Selected n y.sel? := by
    apply copies he.1 he.2
    intro y hy
    obtain ⟨⟨p, x, v⟩, hp, hv⟩ := List.mem_filterMap.mp hy
    split at hv
    · cases hv
      exact hf _ (List.mem_map_of_mem (List.of_mem_zip hp).2)
    · cases hv
  intro z hz
  rw [← List.take_append_drop b.params.length args] at hz
  rcases List.mem_append.mp hz with hx | hx
  · exact hf _ (List.mem_map_of_mem hx)
  · exact tail _ (List.mem_map_of_mem hx)

/-- A call saves its destination in the new frame. An update may write
through a reference, so use the selection in the store after the row. -/
private def Push (n : Nat) : Control P → Prop
  | .call _ args dest _ =>
    (∀ z ∈ args, Selected n z.2.sel?) ∧ (∀ d ∈ dest.toList, Before n d.root)
  | _ => True

private theorem Bound.push [DecidableEq Ty] (h : Bound n s) (post : Bound n t) (ha : act.2 < n)
    {c : Ctx Ty} {fn : Nat} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {sa : AState Ty} {es : List (Ev Ty)} {rows : List RowEvent} {val : Valuation} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val sa es t act ctl = true)
    (hm : callArgsMatch c prog val s t act sa es rows ctl = true) : Push n ctl := by
  cases ctl <;> try exact True.intro
  rename_i entry args dest resume
  unfold controlMatches at hc
  generalize nodeReleases c sa es = z at hc
  obtain ⟨_, _⟩ := z
  have hh := (Bool.and_eq_true_iff.mp hc).2
  split at hh
  · rename_i f as ws d he
    constructor
    · cases hb : prog[f]? with
      | none => simp [callArgsMatch, he, hb] at hm
      | some b =>
        simp only [callArgsMatch, he, paramTys, hb, Option.map_some, Option.getD_some,
          List.length_map, Bool.and_eq_true] at hm
        exact entries hm.2 (h.actuals ha hm.1)
    · simp only [Bool.and_eq_true, beq_iff_eq] at hh
      rw [hh.1.2]
      cases d with
      | none => simp
      | some x =>
        intro p hp
        rw [List.mem_singleton.mp hp]
        exact ha
  · rename_i p f as ws he
    constructor
    · cases hb : prog[f]? with
      | none => simp [callArgsMatch, he, hb] at hm
      | some b =>
        simp only [callArgsMatch, he, paramTys, hb, Option.map_some, Option.getD_some,
          List.length_map, Bool.and_eq_true] at hm
        apply entries hm.2
        have hu := hm.1
        split at hu
        · rename_i ty ts x v rest ht hf
          rw [hf, List.map_cons]
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · trivial
          · exact h.actuals ha (Bool.and_eq_true_iff.mp hu).2 w hw
        · cases hu
    · have hd := (Bool.and_eq_true_iff.mp hh).2
      cases dest with
      | none => cases hd
      | some q =>
        obtain ⟨_, _, hq⟩ := List.any_eq_true.mp hd
        intro d hmem
        rw [List.mem_singleton.mp hmem]
        exact post.place ha hq
  · cases hh

/-- All entries count, including entry copies and argument temporaries.
Only a reference needs a holder. Owned values also occur at object roots. -/
private def Refs (acts : List ActId) (s : Store) : Prop :=
  ∀ r v, (r, v) ∈ s.roots → ∀ ts, v.targets = some ts →
    ∃ a ∈ acts, (∃ x, r = .binding a x) ∧ Targets (a.2 + 1) ts v.base

variable {acts : List ActId}

private theorem Refs.bound (h : Refs acts s) (lt : ∀ a ∈ acts, a.2 < n) : Bound n s := by
  intro r v hv
  cases ht : v.targets with
  | none => cases v <;> first | trivial | cases ht
  | some ts =>
    obtain ⟨a, ha, _, htgt⟩ := h r v hv ts ht
    exact (selected_iff ht).mpr (htgt.mono (lt a ha))

private theorem Refs.set (h : Refs acts s) (r : Root) (w : Option Held)
    (hw : ∀ v, w = some v → ∀ ts, v.targets = some ts →
      ∃ a ∈ acts, (∃ x, r = .binding a x) ∧ Targets (a.2 + 1) ts v.base) :
    Refs acts (s.setRoot r w) := by
  intro q v hv
  cases w with
  | none => exact h q v (List.mem_filter.mp hv).1
  | some x =>
    rcases List.mem_cons.mp hv with eq | old
    · cases eq
      exact hw _ rfl
    · exact h q v (List.mem_filter.mp old).1

private theorem Refs.put (h : Refs acts s) {p : Place} {w : Option Held}
    (hp : s.put p w = some t)
    (hw : ∀ v, w = some v → ∀ ts, v.targets = some ts → p.path = [] →
      ∃ a ∈ acts, (∃ x, p.root = .binding a x) ∧ Targets (a.2 + 1) ts v.base) :
    Refs acts t := by
  simp only [Store.put] at hp
  split at hp
  · rename_i he
    cases hp
    exact h.set _ _ fun v hv ts ht => hw v hv ts ht he
  · split at hp
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact h.set _ _ (by simp [Held.targets])
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact h.set _ _ (by simp [Held.targets])
    · cases hp

private theorem Refs.bind (h : Refs acts s) (a : ActId) (args : List (String × Held))
    (ha : ∀ z ∈ args, Selected a.2 z.2.sel?) : Refs (a :: acts) (bindArgs s a args) := by
  unfold bindArgs
  apply Joins.fold_inv (Refs (a :: acts))
  · intro r v hv ts ht
    obtain ⟨b, hb, rest⟩ := h r v hv ts ht
    exact ⟨b, List.mem_cons_of_mem _ hb, rest⟩
  · rintro u hu ⟨x, v⟩ hx
    apply hu.set
    intro y eq ts ht
    have := Option.some.inj eq
    subst y
    exact ⟨a, List.mem_cons_self, ⟨x, rfl⟩,
      ((selected_iff ht).mp (ha (x, v) hx)).mono (Nat.le_succ _)⟩

private theorem Refs.drop (h : Refs (act :: acts) s) : Refs acts (s.dropActivation act) := by
  intro r v hv ts ht
  obtain ⟨old, kept⟩ := List.mem_filter.mp hv
  obtain ⟨a, ha, ⟨x, rfl⟩, bound⟩ := h r v old ts ht
  rcases List.mem_cons.mp ha with rfl | ha
  · simp at kept
  · exact ⟨a, ha, ⟨x, rfl⟩, bound⟩

private theorem Refs.row [DecidableEq Ty] (h : Refs acts s) (ha : act ∈ acts)
    (bound : Bound (act.2 + 1) s)
    {c : Ctx Ty} {fn : Nat} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {sa : AState Ty} {node : Node Ty} {rows : List RowEvent} {ctl : Control P} {val : Valuation}
    {reach : StrandReach} {code : Row P} (run : execRow reach code s [] = .ok t rows ctl)
    (hx : stepActs c fn prog nodeOf val s act sa node t rows ctl = true)
    (hl : stepLeaves c prog val s act sa node t rows ctl = true) : Refs acts t := by
  refine execRow_induction _ _ _ _ _ _ run (fun u _ => Refs acts u) h ?_
  intro row u acc a added next v _ step rest hu
  obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have recorded : ∀ e ∈ added, e ∈ rows := fun e he => by
    rw [eq]
    exact List.mem_append_left _ (List.mem_append_right _ he)
  cases step with
  | read => exact hu
  | consume _ _ _ hp => exact hu.put hp (by simp)
  | @write _ w _ _ _ _ _ _ hp =>
    apply hu.put hp
    intro y eqv ts ht path
    have := Option.some.inj eqv
    subst y
    have recd : RowEvent.refBind a.place.root ts w.base ∈ rows :=
      recorded _ (by simp [RowEvent.ofWrite, path, ht])
    obtain ⟨_, hit⟩ := refBindsMatch_record (stepLeaves_parts hl).1 recd
    exact ⟨act, ha, bound.binding (Nat.lt_succ_self _) hit⟩
  | @claim _ _ _ _ _ _ value _ he _ _ _ hp =>
    cases value with
    | none =>
      simp only [Option.some.injEq] at hp
      subst v
      exact hu
    | some w =>
      have recd := recorded (.access a (some w)) List.mem_cons_self
      simp only [stepActs, Bool.and_eq_true] at hx
      have check := List.all_eq_true.mp hx.1.1.1 _ recd
      have hc : a.claim = true := by rw [he]
      apply hu.put hp
      intro y eqv ts ht
      have := Option.some.inj eqv
      subst y
      simp [hc, ht] at check

/-! ## Ordering the stack -/

private def Frames : Nat → List (Frame P) → Prop
  | _, [] => True
  | n, f :: fs => f.origin = [] ∧ f.act.2 < n ∧
    (∀ d ∈ f.dest.toList, Before f.act.2 d.root) ∧ Frames f.act.2 fs

variable {f : Frame P} {fs : List (Frame P)}

private theorem Frames.member (h : Frames n fs) (g : Frame P) (hg : g ∈ fs) :
    g.act.2 < n ∧ ∀ d ∈ g.dest.toList, Before g.act.2 d.root := by
  induction fs generalizing n with
  | nil => cases hg
  | cons x xs ih =>
    rw [Frames] at h
    rcases List.mem_cons.mp hg with rfl | tail
    · exact ⟨h.2.1, h.2.2.1⟩
    · obtain ⟨lt, dest⟩ := ih h.2.2.2 tail
      exact ⟨Nat.lt_trans lt h.2.1, dest⟩

private theorem Frames.lt (h : Frames n fs) : ∀ a ∈ fs.map Frame.act, a.2 < n := by
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  exact (h.member g hg).1

private theorem Frames.weaken {k : Nat} (h : Frames k fs) (le : k ≤ n) : Frames n fs := by
  cases fs with
  | nil => trivial
  | cons =>
    rw [Frames] at h ⊢
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2.1 le, h.2.2⟩

private theorem Frames.advance (h : Frames n (f :: fs)) (p : P) :
    Frames n ({ f with point := p } :: fs) := by
  simpa only [Frames] using h

private theorem Before.outside {p : Place} (h : Before act.2 p.root) : outsideAct act p = true := by
  unfold outsideAct
  cases he : p.root with
  | binding a x =>
    rw [he] at h
    have ne : a ≠ act := by
      intro eq
      subst a
      exact Nat.lt_irrefl _ h
    simp [ne]
  | _ => rfl

private theorem Refs.outside (h : Refs acts s) {a : ActId} (lt : a.2 < act.2)
    {v : Held} (hv : v ∈ s.activation a) :
    (v.targets.getD []).all (outsideAct act) = true ∧ v.base.toList.all (outsideAct act) = true := by
  obtain ⟨⟨r, w⟩, mem, eq⟩ := List.mem_filterMap.mp hv
  cases r with
  | binding b x =>
    change (if b == a then some w else none) = some v at eq
    split at eq
    · rename_i be
      have := Option.some.inj eq
      subst v
      cases ht : w.targets with
      | none =>
        cases w with
        | owned => exact ⟨rfl, rfl⟩
        | _ => cases ht
      | some ts =>
        obtain ⟨c, _, ⟨y, he⟩, hb⟩ := h _ _ mem ts ht
        have ec : b = c := (Root.binding.inj he).1
        subst c
        have le : b.2 + 1 ≤ act.2 := by rw [beq_iff_eq.mp be]; exact lt
        have bound := hb.mono le
        rw [Option.getD_some, List.all_eq_true, List.all_eq_true]
        refine ⟨fun q hq => Before.outside (bound.1 q hq), fun q hq => ?_⟩
        exact Before.outside (bound.2 q (by simpa using hq))
    · cases eq
  | _ => cases eq

private theorem Frames.ordered (h : Frames n fs) (refs : Refs (fs.map Frame.act) s) :
    StackOrdered s fs := by
  intro younger g older cut
  have suffix : ∃ k, Frames k (g :: older) := by
    subst fs
    clear refs
    induction younger generalizing n with
    | nil => exact ⟨n, h⟩
    | cons x xs ih =>
      rw [List.cons_append, Frames] at h
      exact ih h.2.2.2
  obtain ⟨_, tail⟩ := suffix
  rw [Frames] at tail
  simp only [olderFramesOutside, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro x hx d hd
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Before.outside (tail.2.2.1 d hd)
    · obtain ⟨lt, dest⟩ := tail.2.2.2.member x hm
      exact Before.outside ((dest d hd).mono (Nat.le_of_lt lt))
  · intro x hx
    have lt := (tail.2.2.2.member x hx).1
    have ne : x.act ≠ g.act := by
      intro eq
      rw [eq] at lt
      exact Nat.lt_irrefl _ lt
    refine ⟨by simp [ne], fun v hv => ?_⟩
    simpa only [List.all_eq_true] using refs.outside (act := g.act) lt hv

/-! ## Steps outside the row -/

variable {m u : Machine P} {sid : StrandId} {pend : List Pending}

private theorem emit_acts (m : Machine P) (sid : StrandId) (ks : List EvKind) :
    ((m.emit sid ks).counts []).acts = (m.counts []).acts := by
  rw [Machine.counts, Machine.emit_origins]
  rfl

private theorem handle_acts {os : List ObjId} (h : endHandles m sid os = .ok (u, pend)) :
    (u.counts []).acts = (m.counts []).acts := by
  induction os generalizing m u pend with
  | nil => cases h; rfl
  | cons o os ih =>
    unfold endHandles at h
    split at h
    · cases h
    · rename_i m₁ p h₁
      have eq : (m₁.counts []).acts = (m.counts []).acts := by
        simp only [endHandle] at h₁
        repeat' split at h₁
        all_goals first | (cases h₁; done) | (cases h₁; rw [emit_acts]; rfl)
      split at h
      · cases h
      · rename_i m₂ q h₂
        cases h
        exact (ih h₂).trans eq

private theorem Refs.release {p : Place} {walk : Owned → List ObjId}
    (h : Refs acts m.store) (hr : Kernel.release walk m sid p = .ok (u, pend)) :
    (u.counts []).acts = (m.counts []).acts ∧ Refs acts u.store := by
  unfold Kernel.release at hr
  split at hr
  · rename_i v t hg hp
    have ht := h.put hp (by simp)
    repeat' split at hr
    all_goals first
      | (rw [handle_acts hr, RootsExist.handles hr]
         simp only [emit_acts, Machine.emit_store]; exact ⟨rfl, ht⟩)
      | (cases hr; rw [emit_acts, Machine.emit_store]; exact ⟨rfl, ht⟩)
  · cases hr

/-- An object's root is not a binding, so even a close moving the entire
state into a receiver cannot install a reference. -/
private theorem Refs.object (h : Refs acts s) {k : ObjKind} {o : ObjId} {v : Held}
    (hg : s.get? ⟨k.root o, []⟩ = some v) : v.targets = none := by
  cases ht : v.targets with
  | none => rfl
  | some ts =>
    obtain ⟨_, _, ⟨_, eq⟩, _⟩ := h _ _ (ov_root?_mem (r := k.root o) hg) ts ht
    cases k <;> cases eq

private theorem Refs.life {o : ObjId} {recv : Option Place} (h : Refs acts m.store)
    (he : endOfLife m sid o recv = .ok (u, pend)) :
    (u.counts []).acts = (m.counts []).acts ∧ Refs acts u.store := by
  simp only [endOfLife, Machine.emit_store, Machine.setObj] at he
  split at he
  · cases he
  · split at he
    · cases he
    · split at he
      · split at he
        · cases he
          rw [emit_acts, Machine.emit_store]
          exact ⟨rfl, h⟩
        · cases he
      · split at he
        · cases he
        · split at he
          · cases he
          · rename_i v hv
            split at he
            · cases he
            · rename_i hp
              cases he
              simp only [Machine.counts, Machine.emit_origins, Machine.emit_store, true_and]
              exact (h.set _ none (by simp)).put hp (by simp [h.object hv])

private theorem Refs.write {p : Place} {v : Owned} {holding : List ObjId}
    (h : Refs acts m.store) (hw : lifecycleWrite m sid holding p (.owned v) = .ok u) :
    (u.counts []).acts = (m.counts []).acts ∧ Refs acts u.store := by
  simp only [lifecycleWrite] at hw
  split at hw
  · rename_i t hd hp
    cases hw
    rw [emit_acts, Machine.emit_store]
    exact ⟨rfl, h.put hp (by simp [Held.targets])⟩
  · cases hw

/-- The initial strand keeps its identity through the final return.
The activation counter belongs to its one origin. -/
private def InOrder (m : Machine P) : Prop :=
  ∃ st : Strand P, m.strands = [st] ∧ st.id = [] ∧ st.mode = .run ∧
    Frames (m.counts []).acts st.frames ∧ Refs (st.frames.map Frame.act) m.store

private theorem install {x st : Strand P} (hs : m.strands = [x]) (hx : x.id = [])
    (hi : st.id = []) (hm : st.mode = .run) (hf : Frames (m.counts []).acts st.frames)
    (hr : Refs (st.frames.map Frame.act) m.store) : InOrder (m.setStrand st) :=
  ⟨st, setStrand_one hs (hi.trans hx.symm), hi, hm, hf, hr⟩

private theorem pending {st x : Strand P} {p : Pending} {e : List Effect}
    (hs : m.strands = [x]) (hx : x.id = []) (hi : st.id = []) (hm : st.mode = .run)
    (hf : Frames (m.counts []).acts st.frames) (hr : Refs (st.frames.map Frame.act) m.store)
    (hp : pendingStep m st p = .next u e) : InOrder u := by
  cases p <;> simp only [pendingStep] at hp <;> split at hp
  all_goals first | (cases hp; done) | skip
  · rename_i he
    cases hp
    obtain ⟨eq, ht⟩ := hr.release he
    exact install ((release_strands he).trans hs) hx hi hm (eq.symm ▸ hf) ht
  · rename_i he
    cases hp
    obtain ⟨eq, ht⟩ := hr.life he
    exact install ((endOfLife_strands he).trans hs) hx hi hm (eq.symm ▸ hf) ht

private theorem count_after_set (m : Machine P) (c : Counts) :
    (m.setCounts [] c).counts [] = c := by
  simp [Machine.setCounts, Machine.counts]

private theorem control {st x : Strand P} {env : Env} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} {nodeOf : P → Option (Nat × Nat)}
    (hs : m.strands = [x]) (hx : x.id = []) (hfs : x.frames = f :: fs) (hmode : x.mode = .run)
    (hi : st.id = []) (hm : st.mode = .run)
    (hf : Frames (m.counts []).acts (f :: fs)) (hr : Refs (f.act :: fs.map Frame.act) m.store)
    (go : ControlGoesOn nodeOf ctl) (push : Push (m.counts []).acts ctl)
    (hc : applyControl env m st f fs ctl accs eff = .next u e) : InOrder u := by
  have advance := hf.advance
  rw [Frames] at hf
  have ho := hf.1
  cases ctl
  case goto p =>
    simp only [applyControl] at hc
    cases hc
    exact install hs hx hi hm (advance p) hr
  case call entry args dest resume =>
    simp only [applyControl, ho] at hc
    cases hc
    refine install (x := x) ?_ hx hi hm ?_ ?_
    · simp only [Machine.setCounts, Machine.emit_strands, hs]
    · rw [count_after_set]
      refine ⟨rfl, Nat.lt_succ_self _, push.2, ?_⟩
      simpa only [ho] using advance resume
    · simp only [Machine.setCounts, Machine.emit_store]
      exact hr.bind ([], (m.counts []).acts) args push.1
  case ret result =>
    cases fs with
    | nil =>
      simp only [applyControl, hi, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at hc
      split at hc
      · cases hc
      · cases hc
        refine ⟨x, ?_, hx, hmode, ?_, ?_⟩
        · rw [Machine.emit_strands]; exact hs
        · rw [emit_acts, hfs, Frames]; exact hf
        · rw [Machine.emit_store, hfs]; exact hr
    | cons g rest =>
      have below := hf.2.2.2.weaken (Nat.le_of_lt hf.2.1)
      let popped := { m.emit st.id (activationEnd m.store f.act) with
        store := (m.emit st.id (activationEnd m.store f.act)).store.dropActivation f.act }
      have old : popped.strands = [x] := by
        simp only [popped, Machine.emit_strands, hs]
      have count : (popped.counts []).acts = (m.counts []).acts := by
        simp only [popped, Machine.counts, Machine.emit_origins]
      have stable : Refs ((g :: rest).map Frame.act) popped.store := by
        simp only [popped, Machine.emit_store]
        exact hr.drop
      simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at hc
      repeat' split at hc
      all_goals first
        | (cases hc; done)
        | (cases hc
           exact install (m := popped) old hx hi hm (count.symm ▸ below) stable)
        | (rename_i hw
           cases hc
           obtain ⟨eq, ht⟩ := stable.write hw
           refine install ((lifecycleWrite_strands hw).trans old) hx hi hm ?_ ht
           rw [eq, count]
           exact below)
  case scopeExit ends rel p =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      split
      · exact install hs hx hi hm (advance p) hr
      · refine install (x := x) ?_ hx hi hm ?_ ?_
        · rw [Machine.emit_strands]; exact hs
        · rw [emit_acts]; exact advance p
        · rw [Machine.emit_store]; exact hr
    · cases hc
  case create k walk v d p =>
    cases k
    case shared =>
      simp only [applyControl, ho] at hc
      split at hc
      · rename_i mc he
        cases hc
        refine install (x := x) ?_ hx hi hm ?_ ?_
        · exact (create_strands he).trans hs
        · rw [count_after_set]
          simpa only [ho] using advance p
        · change Refs (f.act :: fs.map Frame.act) mc.store
          exact (hr.set _ (some (.owned v)) (by simp [Held.targets])).put
            (create_ok_store he) (by simp [Held.targets])
      · cases hc
    all_goals exact False.elim go
  all_goals exact False.elim go

/-! ## Execution induction and the two observation points -/

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {st : Strand P}
  {evs : List RowEvent} {ctl : Control P}

/-- This part of a step needs no successful control or successor.
The destination about to be saved can still be local to the running frame. -/
private theorem row (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (run : RunningFrame R.code R.env m sid st f)
    (hf : Frames n (f :: fs)) (hr : Refs (f.act :: fs.map Frame.act) m.store)
    (res : R.result m st f = .ok t evs ctl) :
    Refs (f.act :: fs.map Frame.act) t ∧ ControlGoesOn R.nodeOf ctl ∧ Push n ctl := by
  obtain ⟨_, _, _, hz⟩ := realizes_at real run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨_, _, _, _, hx, hl⟩ := stepRealizes_ok hz
  have top : Frames (f.act.2 + 1) (f :: fs) := by
    rw [Frames] at hf ⊢
    exact ⟨hf.1, Nat.lt_succ_self _, hf.2.2⟩
  have post := hr.row List.mem_cons_self (hr.bound top.lt) res hx hl
  have ctrl := (Bool.and_eq_true_iff.mp hx).2
  exact ⟨post, controlMatches_goesOn ctrl, (hr.bound hf.lt).push (post.bound hf.lt)
    (hf.member f List.mem_cons_self).1 ctrl (stepLeaves_parts hl).2.2.1⟩

private theorem reached (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (reach : Reaches R.code R.env (Machine.start R.code) m) : InOrder m := by
  refine reaches_invariant InOrder ?_ ?_ reach
  · refine ⟨_, rfl, rfl, rfl, ⟨rfl, Nat.zero_lt_one, ?_, True.intro⟩, ?_⟩
    · simp
    · intro r v hv
      cases hv
  intro m m' sid path inv step
  obtain ⟨st, hs, hi, hm, hf, hr⟩ := inv
  obtain ⟨u, e, hu⟩ := stepBy_next step
  have eq : m' = commit u e := by
    simp only [stepBy, hu] at step
    split at step
    · exact (Option.some.inj step).symm
    · cases step
  subst m'
  change InOrder u
  obtain ⟨hend, ⟨x, lookup, hc⟩, hex⟩ := stepStrand_next_shape hu
  have ex := RunShape.strand_eq hs lookup
  subst x
  cases hp : st.pending with
  | cons p ps =>
    rw [stepStrand_pending hend lookup hc hex hp] at hu
    exact pending (st := { st with steps := st.steps + 1, pending := ps }) hs hi hi hm hf hr hu
  | nil =>
    rw [stepStrand_row hend lookup hc hex hp hm] at hu
    unfold rowStep at hu
    have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
    rw [same] at hu
    cases he : st.frames with
    | nil => simp [he] at hu
    | cons f fs =>
      have run : RunningFrame R.code R.env m sid st f := ⟨path, hend, lookup, hp, hm, fs, he⟩
      cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
      | stuck why => simp [he, res] at hu
      | ok t evs ctl =>
        rw [he] at hf hr
        obtain ⟨post, go, push⟩ := row (R := R) real run hf hr res
        simp only [he, res] at hu
        refine control (m := m.afterRow st.id t evs)
          (st := { st with steps := st.steps + 1, frames := f :: fs }) (x := st)
          ?_ hi he hm hi hm ?_ ?_ go ?_ hu
        · rw [Machine.afterRow_strands]; exact hs
        · rw [Machine.afterRow_counts]; exact hf
        · rw [Machine.afterRow_store]; exact post
        · rw [Machine.afterRow_counts]; exact push

theorem atStrand (h : R.Reached m) (mem : st ∈ m.strands) : StackOrdered m.store st.frames := by
  obtain ⟨x, hs, _, _, hf, hr⟩ := reached (R := R) h.1 h.2.2.1
  rw [hs, List.mem_singleton] at mem
  subst st
  exact hf.ordered hr

theorem afterRow (h : R.Reached m) (run : RunningFrame R.code R.env m sid st f)
    (res : R.result m st f = .ok t evs ctl) : StackOrdered t st.frames := by
  obtain ⟨x, hs, _, _, hf, hr⟩ := reached (R := R) h.1 h.2.2.1
  have eq := RunShape.strand_eq hs run.2.2.1
  subst x
  obtain ⟨rest, he⟩ := run.2.2.2.2.2
  rw [he] at hf hr ⊢
  exact hf.ordered (row (R := R) h.1 run hf hr res).1

end
end StackOrder

theorem waitingStackOrder : WaitingStackOrder := by
  intro C P Ty _ _ R m h
  exact ⟨fun _ mem => StackOrder.atStrand h mem, fun _ _ _ _ _ _ => StackOrder.afterRow h⟩

end Kernel
