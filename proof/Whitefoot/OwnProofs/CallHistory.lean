import Whitefoot.OwnProofs.CallEntry

/-!
# Part L4, block F, part 3 (#930): the calls a stack remembers

Every binding and every reference of a store is older than the activation
counter (`StoreBelow`), so an older frame observes nothing of a newer one
(`BelowView`). Each frame of a reached stack remembers the row that called it
(`StackBelow`), from which a return finds the place its result goes to
(`Realized.StepFrom.returnSite`).
-/

namespace Kernel

open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)

variable {C P Ty : Type}

/-! ## Activation numbers

Each successful row access can write a binding only in an existing
activation. The activation counter thus bounds both the active numbers
and every binding in the store, including entries not read by a lookup.
A call increases the bound before adding any of the new bindings. -/

/-- A root no newer than the activations below `n`: a binding of one of
them, or a root that is no binding. -/
def RootBelow (n : Nat) : Root → Prop
  | .binding a _ => a.2 < n
  | _ => True

/-- Captured targets can outlive the value at a place. Their binding
roots still precede the next activation, including an empty range's base. -/
def SelectionBelow (n : Nat) : Option Sel → Prop
  | none => True
  | some (.one p) => RootBelow n p.root
  | some (.elems b es) => RootBelow n b.root ∧ ∀ q ∈ es, RootBelow n q.root

private def RefsBelow (n : Nat) (store : Store) : Prop :=
  ∀ z ∈ store.roots, SelectionBelow n z.2.sel?

/-- At each call boundary the part of the store belonging to older
activations is closed under references. A callee can install references
in its own bindings, but only values in an older binding. -/
def EarlierRefs (n : Nat) (store : Store) : Prop :=
  ∀ z ∈ store.roots, RootBelow n z.1 → SelectionBelow n z.2.sel?

theorem RefsBelow.earlier {n : Nat} {st : Store} (h : RefsBelow n st) :
    EarlierRefs n st := fun z hz _ => h z hz

private def TargetsBelow (n : Nat) (ts : List Place) (base : Option Place) : Prop :=
  (∀ q ∈ ts, RootBelow n q.root) ∧ ∀ b, base = some b → RootBelow n b.root

/-- Writes to bindings record every reference they install. A claim
can also write a binding but its new value cannot be a reference. -/
private structure RowBelow (n : Nat) (cuts : List Nat) (rows : List RowEvent) : Prop where
  binds : ∀ r ts support, .refBind r ts support ∈ rows →
    TargetsBelow n ts support.base ∧ ∀ k ∈ cuts, ¬RootBelow k r
  claims : ∀ a v, .access a (some v) ∈ rows → a.claim = true → v.targets = none

section
variable {n : Nat} {st : Store} {act : ActId}

private theorem RootBelow.succ {r : Root} (h : RootBelow n r) : RootBelow (n + 1) r := by
  cases r with
  | binding => exact Nat.lt_succ_of_lt h
  | _ => trivial

private theorem SelectionBelow.succ {o : Option Sel} (h : SelectionBelow n o) :
    SelectionBelow (n + 1) o := by
  cases o with
  | none => trivial
  | some sel =>
    cases sel with
    | one => exact RootBelow.succ h
    | elems => exact ⟨h.1.succ, fun q hq => (h.2 q hq).succ⟩

theorem selection_targets {v : Held} {ts : List Place} (ht : v.targets = some ts) :
    SelectionBelow n v.sel? ↔ TargetsBelow n ts v.base := by
  cases v <;> simp [Held.targets] at ht
  all_goals subst ts; simp [SelectionBelow, Held.sel?, TargetsBelow, Held.base, and_comm]

private theorem RefsBelow.get (h : RefsBelow n st) {p : Place} {w : Held}
    (hw : st.get? p = some w) : SelectionBelow n w.sel? := by
  by_cases hp : p.path = []
  · have hr : st.root? p.root = some w := by simpa [Store.get?, hp] using hw
    exact h _ (ov_root?_mem hr)
  · obtain ⟨v, rfl⟩ := ov_get_deep hp hw
    trivial

private theorem EarlierRefs.get (h : EarlierRefs n st) {p : Place} {w : Held}
    (hp : RootBelow n p.root) (hw : st.get? p = some w) : SelectionBelow n w.sel? := by
  by_cases he : p.path = []
  · have hr : st.root? p.root = some w := by simpa [Store.get?, he] using hw
    exact h _ (ov_root?_mem hr) hp
  · obtain ⟨v, rfl⟩ := ov_get_deep he hw
    trivial

private theorem EarlierRefs.root (h : EarlierRefs n st) (ha : act.2 < n) (r : SRoot) :
    SelectionBelow n (rootSel st act r) := by
  cases r with
  | binding _ => exact ha
  | constant _ => trivial
  | state _ => simp only [rootSel]; split <;> trivial
  | refParam x =>
    simp only [rootSel]
    split
    · rename_i q hq
      exact h _ (ov_root?_mem hq) ha
    · rename_i b es he
      exact h _ (ov_root?_mem he) ha
    · trivial

variable [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}

private theorem EarlierRefs.step (h : EarlierRefs n st) {o : Option Sel}
    (ho : SelectionBelow n o) (s : StepR Ty) :
    SelectionBelow n (ovStep tc val st o s) := by
  cases o with
  | none => trivial
  | some sel =>
    rw [ov_step_some]
    cases sel with
    | one p =>
      by_cases hs : s = .deref
      · subst s
        simp only [selStep]
        split
        · rename_i q hq
          exact h.get ho hq
        · rename_i b es he
          exact h.get ho he
        · exact ho
      rcases ov_one_shape (tc := tc) (val := val) (st := st) p s hs with
        he | ⟨k, rest, he⟩ | ⟨es, he, slots⟩
      · rw [he]; trivial
      · rw [he]; exact ho
      · rw [he]
        refine ⟨ho, fun q hq => ?_⟩
        obtain ⟨_, rfl⟩ := slots q hq
        exact ho
    | elems b es =>
      by_cases hs : s = .deref
      · subst s; exact ho
      rcases ov_elems_shape (tc := tc) (val := val) (st := st) b es s hs with
        he | ⟨q, hq, he⟩ | ⟨es', sub, he⟩
      · rw [he]; trivial
      · rw [he]; exact ho.2 q hq
      · rw [he]; exact ⟨ho.1, fun q hq => ho.2 q (sub.subset hq)⟩

private theorem EarlierRefs.path (h : EarlierRefs n st) (ha : act.2 < n) (p : RPlace Ty) :
    SelectionBelow n (concretize tc val st act p) := by
  rw [ov_conc_fold]
  exact Joins.fold_inv (SelectionBelow n) (h.root ha p.root) (fun _ ho s _ => h.step ho s)

/-- A cover can name a descendant of a selected place or retain the
base of a range. Both preserve the activation bound. -/
private theorem RefsBelow.location (h : RefsBelow n st) (ha : act.2 < n)
    {l : Loc Ty} {ts : List Place} {base : Option Place}
    (hl : locHolds tc val st act l ts base = true) :
    TargetsBelow n ts base := by
  have hs := (Bool.and_eq_true_iff.mp hl).1
  cases l with
  | path p =>
    have hp := h.earlier.path (tc := tc) (val := val) ha p
    simp only [locSelects] at hs
    split at hs
    · rename_i walk he
      rw [he] at hp
      cases walk with
      | one q =>
        simp [Sel.matchesCapture] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨?_, fun _ he => nomatch he⟩
        intro r hr
        rw [List.mem_singleton.mp hr]
        exact hp
      | elems b es =>
        have hb : base = some b := by
          simp only [Sel.matchesCapture, Bool.and_eq_true, beq_iff_eq] at hs
          exact hs.2
        subst hb
        have pre := Sel.matchesCapture_prefix (x := .elems b ts) (walk := .elems b es) hs
        refine ⟨fun q hq => hp.2 q (pre.places_subset hq), ?_⟩
        intro q hq
        rw [← Option.some.inj hq]
        exact hp.1
    · cases hs
  | cover a target suffix =>
    have hp := h.earlier.path (tc := tc) (val := val) ha a
    have under : ∀ q, concretizesB tc val st act (.cover a target suffix) q = true →
        RootBelow n q.root := by
      intro q hq
      change (selPlaces tc val st act a).any (fun p => p.covers q) = true at hq
      rw [ov_selPlaces] at hq
      obtain ⟨p, hm, hc⟩ := List.any_eq_true.mp hq
      rw [(ov_covers_iff.mp hc).1]
      cases he : concretize tc val st act a with
      | none => rw [he] at hm; exact absurd hm ov_mem_none
      | some sel =>
        rw [he] at hp hm
        cases sel with
        | one r => rw [ov_mem_one.mp hm]; exact hp
        | elems b es => exact hp.2 p hm
    simp only [locSelects, Bool.and_eq_true] at hs
    refine ⟨fun q hq => under q (List.all_eq_true.mp hs.1 q hq), ?_⟩
    rintro b rfl
    rcases Bool.or_eq_true_iff.mp hs.2 with hc | hb
    · exact under b hc
    · split at hb
      · rename_i b' es he
        rw [he] at hp
        rw [← beq_iff_eq.mp hb]
        exact hp.1
      · cases hb

/-- The root a formation starts from is below the bound: a parameter's
entry target comes from the store before the row. -/
private theorem EarlierRefs.formationRoot (h : EarlierRefs n st) (ha : act.2 < n) (now : Store)
    (r : SRoot) : SelectionBelow n (rootSel (formationStore st now act r) act r) := by
  cases r with
  | refParam x =>
    have same : rootSel (formationStore st now act (.refParam x)) act (.refParam x) =
        rootSel st act (.refParam x) := by
      simp [formationStore, rootSel, Store.root?_setRoot_self]
    rw [same]
    exact h.root ha _
  | binding _ => exact ha
  | constant _ => trivial
  | state _ => simp only [formationStore, rootSel]; split <;> trivial

private theorem SelectionBelow.under {o : Option Sel} {q : Place} (h : SelectionBelow n o)
    (hu : Joins.Under o q) : RootBelow n q.root := by
  obtain ⟨p, hp, hc⟩ := hu
  rw [(ov_covers_iff.mp hc).1]
  cases o with
  | none => exact absurd hp ov_mem_none
  | some sel =>
    cases sel with
    | one r => rw [ov_mem_one.mp hp]; exact h
    | elems b es => exact h.2 p hp

/-- A formation without a referent step keeps the root it starts from,
even in a store a row's earlier writes changed. -/
private theorem RefsBelow.formation (h : RefsBelow n st) (ha : act.2 < n) {now : Store}
    {l : Loc Ty} {ts : List Place} {base : Option Place} (hd : Joins.Resolved l)
    (hl : locHolds tc val (formationStore st now act l.known.root) act l ts base = true) :
    TargetsBelow n ts base := by
  have he := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp hl).1
  have hs := Joins.enclose_prefix (tc := tc) (v := val) (st := formationStore st now act l.known.root)
    l.known.steps (rootSel (formationStore st now act l.known.root) act l.known.root) hd he
  have root := h.earlier.formationRoot ha now l.known.root
  refine ⟨fun q hq => root.under (hs.1 q hq), fun q hq => ?_⟩
  rcases hs.2 q hq with hu | ⟨es, heq⟩
  · exact root.under hu
  · rw [heq] at root
    exact root.1

/-- A record a transfer accounts for: a self-tail temporary formed again in
the call store, or a copy of a reference read in the store before the row. -/
private theorem RefsBelow.transfer (h : RefsBelow n st) (ha : act.2 < n)
    {c : Ctx Ty} {store : Store} {sa : AState Ty} {es : List (Ev Ty)} {accs : List Access}
    {r : Root} {ts : List Place} {support : RefSupport}
    (hm : transferBindMatches c val st store act sa es accs r ts support = true) :
    TargetsBelow n ts support.base := by
  cases r with
  | binding a x =>
    simp only [transferBindMatches, Bool.and_eq_true, Bool.or_eq_true] at hm
    rcases hm.2 with ht | hc
    · split at ht
      · obtain ⟨_, _, hi⟩ := List.any_eq_true.mp ht
        have hi' := (Bool.and_eq_true_iff.mp hi).2
        split at hi'
        · obtain ⟨_, _, hl⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hi').2
          have parts := argLocHolds_parts hl
          exact h.formation ha parts.1 parts.2
        · cases hi'
      · cases ht
    · obtain ⟨acc, _, hw⟩ := List.any_eq_true.mp hc.2
      have hv := (Bool.and_eq_true_iff.mp hw).2
      cases hg : st.get? acc.place with
      | none => simp [hg] at hv
      | some v =>
        simp only [hg, Bool.and_eq_true, beq_iff_eq] at hv
        rw [← hv.2]
        exact (selection_targets hv.1).mp (h.get hg)
  | _ => cases hm

omit [DecidableEq Ty] in
/-- An atomic statement's begin records a reference to an object's state. -/
private theorem atomic_targets {evs : List (Ev Ty)} {r : Root} {ts : List Place}
    {support : RefSupport} (h : atomicBindMatches act evs r ts support = true) :
    TargetsBelow n ts support.base := by
  unfold atomicBindMatches at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨_, hb⟩, hts⟩ := h
    have hb' : support = ⟨none, []⟩ := beq_iff_eq.mp hb
    subst hb'
    refine ⟨fun q hq => ?_, fun _ hq => nomatch hq⟩
    cases ts with
    | nil => simp at hq
    | cons t rest =>
      cases rest with
      | cons => simp at hts
      | nil =>
        obtain ⟨tr, tp⟩ := t
        cases tr <;> cases tp <;> simp at hts
        rw [List.mem_singleton.mp hq]
        trivial
  · cases h

/-- The node a realized step of a sequential program is judged against
forms its references from roots it may name, starting from a good state. -/
private theorem nodeChecked [Code C P] {R : Realized C P Ty}
    (hseq : R.prog.sequential = true)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    {fn j : Nat} {c : Ctx Ty} {a : AState Ty} {node : Node Ty}
    (hat : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node)) :
    Creation.Checked c node.evs ∧ Joins.Good Creation.OffState a := by
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some hat
  have ht := real.2.2.2.1
  exact ⟨Creation.checked_at hseq real.2.1 ht hb hn,
    Creation.typed_input hseq real.1 real.2.1 ht hb hi (List.getElem?_eq_some_iff.mp hn).1⟩

private theorem RefsBelow.row {cuts : List Nat} (h : RefsBelow n st) (ha : act.2 < n)
    (older : ∀ k ∈ cuts, k ≤ act.2)
    {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {sa : AState Ty} {node : Node Ty} {store : Store} {rows : List RowEvent} {ctl : Control P}
    {frames : List (Frame P)} {before : Nat → Option Store}
    (checked : Creation.Checked c node.evs) (good : Joins.Good Creation.OffState sa)
    (hx : stepActs c fn prog nodeOf frames val st act before sa node store rows ctl = true)
    (hl : stepLeaves c prog val st act before sa node store rows ctl = true) : RowBelow n cuts rows := by
  constructor
  · intro r ts support hr
    have hm := (stepLeaves_parts hl).refBindsMatch
    unfold refBindsMatch at hm
    rcases matchRefRecords_origin (Bool.and_eq_true_iff.mp hm).2 hr with ⟨cap, hc, hname, hmr⟩ | ht
    · refine ⟨?_, fun k hk => ?_⟩
      · unfold RefCapture.matchesRecord at hmr
        split at hmr
        · contradiction
        · obtain ⟨l, hl', hit⟩ := List.any_eq_true.mp
            (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hmr).1).1
          exact h.formation ha (checked.bound good hc l hl').known hit
      · rw [hname]
        exact Nat.not_lt_of_le (older k hk)
    rcases Bool.or_eq_true_iff.mp ht with ht | ht
    · refine ⟨h.transfer ha ht, fun k hk => ?_⟩
      cases r with
      | binding a x =>
        have he : a = act := by
          simp only [transferBindMatches, Bool.and_eq_true, beq_iff_eq] at ht
          exact ht.1
        subst a
        exact Nat.not_lt_of_le (older k hk)
      | _ => cases ht
    · refine ⟨atomic_targets ht, fun k hk => ?_⟩
      obtain ⟨_, _, _, _, hroot⟩ := atomicBindMatches_root ht
      rw [hroot]
      exact Nat.not_lt_of_le (older k hk)
  · intro a v hm hc
    simp only [stepActs, Bool.and_eq_true] at hx
    have hi := List.all_eq_true.mp hx.1.1.1 _ hm
    cases v <;> simp [hc, Held.targets] at hi ⊢

private theorem RefsBelow.actuals (h : RefsBelow n st) (ha : act.2 < n)
    {c : Ctx Ty} {sa : AState Ty} {written : List (Arg Ty)}
    {ts : List Ty} {vs : List Held}
    (hm : argsMatch c val st act sa ts written vs = true) :
    ∀ v ∈ vs, SelectionBelow n v.sel? := by
  induction ts generalizing written vs with
  | nil => cases written <;> cases vs <;> simp [argsMatch] at hm ⊢
  | cons t ts ih =>
    cases written with
    | nil => cases hm
    | cons arg rest =>
      cases vs with
      | nil => simp
      | cons v vs =>
        intro w hw
        have pair : SelectionBelow n v.sel? ∧
            argsMatch c val st act sa ts rest vs = true := by
          cases arg with
          | own =>
            cases v <;> simp only [argsMatch, Bool.and_eq_true] at hm
            · exact ⟨trivial, hm.2⟩
            · cases hm.1
            · cases hm.1
          | ref p =>
            simp only [argsMatch, Bool.and_eq_true] at hm
            refine ⟨?_, hm.2⟩
            have hl := hm.1.1.1.1.2
            cases ht : v.targets with
            | none => simp [ht] at hl
            | some qs =>
              simp only [ht, List.any_eq_true] at hl
              obtain ⟨_, _, he⟩ := hl
              exact (selection_targets ht).mpr (h.location ha (Bool.and_eq_true_iff.mp he).2)
        rcases List.mem_cons.mp hw with rfl | hw
        · exact pair.1
        · exact ih pair.2 w hw

omit [DecidableEq Ty] in
private theorem copies_below {b : Body Ty} {args : List (String × Held)}
    (he : entryArgsMatch b args = true)
    (hf : ∀ v ∈ (args.take b.params.length).map Prod.snd, SelectionBelow n v.sel?) :
    ∀ z ∈ args, SelectionBelow n z.2.sel? := by
  simp only [entryArgsMatch, Bool.and_eq_true] at he
  obtain ⟨heq, _⟩ := matching_refs _ _ (beq_iff_eq.mp he.1) he.2
  intro z hz
  rw [← List.take_append_drop b.params.length args] at hz
  rcases List.mem_append.mp hz with hx | hx
  · exact hf _ (List.mem_map_of_mem hx)
  · have hm : z.2 ∈ (args.drop b.params.length).map Prod.snd := List.mem_map_of_mem hx
    rw [heq] at hm
    obtain ⟨⟨p, x, v⟩, hp, hv⟩ := List.mem_filterMap.mp hm
    split at hv
    · rw [← Option.some.inj hv]
      exact hf _ (List.mem_map_of_mem (List.of_mem_zip hp).2)
    · cases hv

private theorem RefsBelow.call (h : RefsBelow n st) (ha : act.2 < n)
    {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {sa : AState Ty} {es : List (Ev Ty)} {rows : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (hc : controlMatches c fn prog nodeOf val sa es st act (.call entry args dests resume) = true)
    (hm : callArgsMatch c prog val st act sa es rows (.call entry args dests resume) = true) :
    ∀ z ∈ args, SelectionBelow n z.2.sel? := by
  unfold controlMatches at hc
  generalize nodeReleases c sa es = z at hc
  obtain ⟨_, _⟩ := z
  simp only [Bool.and_eq_true] at hc
  have hh := hc.2
  split at hh
  · rename_i f as ws d he
    cases hb : prog[f]? with
    | none => simp [callArgsMatch, he, hb] at hm
    | some b =>
      simp only [callArgsMatch, he, paramTys, hb, Option.map_some, Option.getD_some,
        List.length_map, Bool.and_eq_true] at hm
      exact copies_below hm.2 (h.actuals ha hm.1)
  · rename_i p f as ws he
    cases hb : prog[f]? with
    | none => simp [callArgsMatch, he, hb] at hm
    | some b =>
      simp only [callArgsMatch, he, paramTys, hb, Option.map_some, Option.getD_some,
        List.length_map, Bool.and_eq_true] at hm
      apply copies_below hm.2
      have hu := hm.1.1
      split at hu
      · rename_i t ts x v rest ht hf
        rw [hf, List.map_cons]
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · trivial
        · exact h.actuals ha (Bool.and_eq_true_iff.mp hu).2 w hw
      · cases hu
  · cases hh

theorem CheckedCall.basesOutside {c : Ctx Ty} {store : Store} {sa : AState Ty}
    {b : Body Ty} {args : List (String × Held)} {written : List (Arg Ty)} {off : Nat}
    {fresh : ActId} (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args) (hr : RefsBelow fresh.2 store) (ha : act.2 < fresh.2) :
    BasesOutside b fresh args := by
  intro x t ht base es ks hv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
  obtain ⟨w, hw, _, _, _, _, _, hs, _⟩ := h.atParam hb hk
  have he := Option.some.inj ((hb.lookup hw).symm.trans (hb.lookup hv))
  subst w
  obtain ⟨_, _, _, _, hl⟩ := hs.location
  have hlt := (hr.location ha (argLocHolds_parts hl).2).2 base rfl
  cases heq : base.root with
  | binding a y =>
    rw [heq] at hlt
    have hn : a ≠ fresh := by
      intro eq
      subst a
      exact Nat.lt_irrefl _ hlt
    simp [outsideAct, heq, hn]
  | _ => simp [outsideAct, heq]

end

private def FitsBelow (n : Nat) (cuts : List Nat) (r : Root) (o : Option Sel) : Prop :=
  SelectionBelow n o ∧ ∀ k ∈ cuts, RootBelow k r → SelectionBelow k o

private theorem FitsBelow.none {n : Nat} {cuts : List Nat} {r : Root} :
    FitsBelow n cuts r none := ⟨True.intro, fun _ _ _ => True.intro⟩

structure StoreBelow (n : Nat) (s : Store) (cuts : List Nat) : Prop where
  active : ∀ a ∈ s.acts, a.2 < n
  bindings : ∀ z ∈ s.roots, RootBelow n z.1
  refs : RefsBelow n s
  earlier : ∀ k ∈ cuts, EarlierRefs k s

namespace StoreBelow

variable {n : Nat} {s t : Store} {cuts : List Nat}

private theorem restrict (h : StoreBelow n s cuts) {ks : List Nat} (sub : ∀ k ∈ ks, k ∈ cuts) :
    StoreBelow n s ks :=
  ⟨h.active, h.bindings, h.refs, fun k hk => h.earlier k (sub k hk)⟩

private theorem empty (h : StoreBelow n s cuts) (a : ActId) (ha : n ≤ a.2) (x : String) :
    s.root? (.binding a x) = none := by
  cases he : s.root? (.binding a x) with
  | none => rfl
  | some v => exact False.elim (Nat.not_lt_of_le ha (h.bindings _ (ov_root?_mem he)))

private theorem existsRoot (h : StoreBelow n s cuts) {p : Place} (he : s.placeExists p = true) :
    RootBelow n p.root := by
  simp only [Store.placeExists, Bool.and_eq_true] at he
  have hr := he.1.1
  cases hp : p.root with
  | binding a x =>
    rw [hp] at hr
    exact h.active a (List.contains_iff_mem.mp hr)
  | _ => trivial

private theorem heldRoot (h : StoreBelow n s cuts) {p : Place} {v : Held} (hg : s.get? p = some v) :
    RootBelow n p.root := by
  cases hr : s.root? p.root with
  | none =>
    cases hp : p.path <;> simp [Store.get?, hp, hr] at hg
  | some w => exact h.bindings _ (ov_root?_mem hr)

private theorem set (h : StoreBelow n s cuts) {r : Root} (hr : RootBelow n r) (v : Option Held)
    (hv : FitsBelow n cuts r (v.bind Held.sel?)) :
    StoreBelow n (s.setRoot r v) cuts := by
  cases v with
  | none =>
    exact ⟨h.active, fun z hz => h.bindings z (List.mem_filter.mp hz).1,
      fun z hz => h.refs z (List.mem_filter.mp hz).1,
      fun k hk z hz => h.earlier k hk z (List.mem_filter.mp hz).1⟩
  | some v =>
    refine ⟨h.active, fun z hz => ?_, fun z hz => ?_, fun k hk z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hr
      · exact h.bindings z (List.mem_filter.mp hz).1
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hv.1
      · exact h.refs z (List.mem_filter.mp hz).1
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hv.2 k hk
      · exact h.earlier k hk z (List.mem_filter.mp hz).1

private theorem put (h : StoreBelow n s cuts) {p : Place} {v : Option Held}
    (hr : RootBelow n p.root) (hp : s.put p v = some t)
    (hv : p.path = [] → FitsBelow n cuts p.root (v.bind Held.sel?)) : StoreBelow n t cuts := by
  simp only [Store.put] at hp
  split at hp
  · cases hp
    exact h.set hr v (hv (by assumption))
  · split at hp
    all_goals first
      | (cases hp; done)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; exact h.set hr _ FitsBelow.none)

private theorem accessPut (h : StoreBelow n s cuts) {a : Access} {holding : List ObjId} {v : Option Held}
    (ha : a.defined s holding = true) (hp : s.put a.place v = some t)
    (hv : a.place.path = [] → FitsBelow n cuts a.place.root (v.bind Held.sel?)) :
    StoreBelow n t cuts := by
  simp only [Access.defined, Bool.and_eq_true] at ha
  exact h.put (h.existsRoot ha.1.1) hp hv

private theorem written {r : StrandReach} {code : Row P} {acc evs : List RowEvent} {ctl : Control P}
    {a : Access} {v : Held} (hb : RowBelow n cuts evs)
    (he : execRow r code s (acc ++ RowEvent.ofWrite a a.place v) = .ok t evs ctl)
    (hp : a.place.path = []) : FitsBelow n cuts a.place.root v.sel? := by
  cases hv : v.targets with
  | none => cases v <;> first | exact FitsBelow.none | cases hv
  | some ts =>
    obtain ⟨more, hm⟩ := own_execRow_extends _ _ _ _ _ _ _ he
    have hit : .refBind a.place.root ts v.support ∈ evs := by
      rw [hm]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp [RowEvent.ofWrite, hp, hv]))
    obtain ⟨ht, hn⟩ := hb.binds _ _ _ hit
    exact ⟨(selection_targets hv).mpr ht, fun k hk hr => False.elim (hn k hk hr)⟩

private theorem claimed {r : StrandReach} {code : Row P} {acc evs : List RowEvent} {ctl : Control P}
    {a : Access} {v : Held} (hb : RowBelow n cuts evs)
    (he : execRow r code s (acc ++ [.access a (some v)]) = .ok t evs ctl)
    (hc : a.claim = true) : FitsBelow n cuts a.place.root v.sel? := by
  obtain ⟨more, hm⟩ := own_execRow_extends _ _ _ _ _ _ _ he
  have hv := hb.claims a v (by rw [hm]; simp) hc
  cases v <;> first | exact FitsBelow.none | cases hv

private theorem row (r : StrandReach) (code : Row P) :
    ∀ {s : Store} {acc : List RowEvent} {t : Store} {evs : List RowEvent} {ctl : Control P},
      StoreBelow n s cuts → execRow r code s acc = .ok t evs ctl → RowBelow n cuts evs →
      StoreBelow n t cuts := by
  induction code with
  | outside why => simp [execRow]
  | finish c =>
    intro s acc t evs ctl h he _
    simp only [execRow, RowResult.ok.injEq] at he
    exact he.1 ▸ h
  | read p k ih =>
    intro s acc t evs ctl h he hb
    simp only [execRow] at he
    split at he <;> first | exact ih _ h he hb | cases he
  | consume p k _ ih =>
    intro s acc t evs ctl h he hb
    simp only [execRow] at he
    split at he
    · exact ih _ (h.accessPut (v := none) (by assumption) (by assumption)
        (fun _ => FitsBelow.none)) he hb
    · cases he
  | write p v next ih =>
    intro s acc t evs ctl h he hb
    simp only [execRow] at he
    split at he
    · exact ih (h.accessPut (by assumption) (by assumption) (written hb he)) he hb
    · cases he
  | claim p u k ih =>
    intro s acc t evs ctl h he hb
    simp only [execRow] at he
    split at he
    · split at he
      · exact ih _ h he hb
      · rename_i new hu
        split at he
        · exact ih _ (h.accessPut (v := some new) (by assumption) (by assumption)
            (fun _ => claimed (v := new) hb he rfl)) he hb
        · cases he
    · cases he

private theorem drop (h : StoreBelow n s cuts) (a : ActId) : StoreBelow n (s.dropActivation a) cuts :=
  ⟨fun b hb => h.active b (List.mem_filter.mp hb).1,
   fun z hz => h.bindings z (List.mem_filter.mp hz).1,
   fun z hz => h.refs z (List.mem_filter.mp hz).1,
   fun k hk z hz => h.earlier k hk z (List.mem_filter.mp hz).1⟩

private theorem bind (h : StoreBelow n s cuts) (o : StrandId) (args : List (String × Held))
    (older : ∀ k ∈ cuts, k ≤ n)
    (ha : ∀ z ∈ args, SelectionBelow n z.2.sel?) :
    StoreBelow (n + 1) (bindArgs s (o, n) args) (n :: cuts) := by
  unfold bindArgs
  apply Joins.fold_inv (fun u => StoreBelow (n + 1) u (n :: cuts))
  · refine ⟨?_, fun z hz => (h.bindings z hz).succ, fun z hz => (h.refs z hz).succ, ?_⟩
    · intro a hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_succ_self n
      · exact Nat.lt_succ_of_lt (h.active _ hx)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h.refs.earlier
      · exact h.earlier k hk
  · intro u hu a hx
    refine hu.set (r := .binding (o, n) a.1) (Nat.lt_succ_self n) (some a.2)
      ⟨(ha a hx).succ, fun k hk hr => False.elim ?_⟩
    have kle : k ≤ n := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Nat.le_refl _
      · exact older k hk
    exact Nat.not_lt_of_le kle hr

end StoreBelow

/-! ## What an older frame can observe

The argument fold may install references into existing storage. It
cannot change any binding of an earlier activation. The activation
bound on captured selections lets us follow even a path that reads
through several bindings. -/

theorem RootBelow.outside {act : ActId} {r : Root} (hr : RootBelow act.2 r) :
    ∀ x, r ≠ .binding act x := by
  intro x hx
  subst r
  exact Nat.lt_irrefl _ hr

def KeepsHeldValid (n : Nat) (u : Store) (tr tr' : History) : Prop :=
  ∀ r, RootBelow n r → ∀ w ts, u.root? r = some w → w.targets = some ts →
    refValid tr r = true → refValid tr' r = true

/-- The part of creation's tracking invariant about the trace is
independent of which absent object witnesses it. A finite object table
always leaves such an identifier. -/
theorem trackedStore {m : Machine P} (safe : Creation.Safe m) :
    ∃ o, Creation.Tracked o m.store m.trace := by
  have upper (ns : List Nat) : ∃ k, ∀ n ∈ ns, n < k := by
    induction ns with
    | nil => exact ⟨0, by simp⟩
    | cons a ns ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨a + k + 1, fun n hn => ?_⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      · have := hk n hn
        omega
  obtain ⟨k, hk⟩ := upper (m.objects.map fun z => z.1.2)
  have ho : Creation.Absent ([], k) m := by
    intro ob hmem
    exact Nat.lt_irrefl k (hk k (List.mem_map.mpr ⟨_, hmem, rfl⟩))
  exact ⟨_, safe.tracked _ ho⟩

theorem recordedHolder {m : Machine P} (safe : Creation.Safe m)
    {r : Root} {w : Held} {ts : List Place}
    (hr : m.store.root? r = some w) (ht : w.targets = some ts) :
    ∃ i, lastBind m.trace r = some (i, ts, w.support) := by
  obtain ⟨_, tracked⟩ := trackedStore safe
  exact (tracked.refs r w ts hr ht).2

private theorem earlier_not_ended {act : ActId} {u : Store} {r : Root}
    (hr : RootBelow act.2 r) : r ∉ u.activationRoots act := by
  intro hm
  obtain ⟨⟨q, w⟩, _, he⟩ := List.mem_filterMap.mp hm
  cases q with
  | binding a x =>
    by_cases ha : a = act
    · subst a
      exact RootBelow.outside hr x (by simpa using he.symm)
    · simp [ha] at he
  | _ => cases he

/-- Every reference an activation below `n` holds depends on key sets
rooted below it. -/
def KeysBelow (n : Nat) (store : Store) : Prop :=
  ∀ r v, RootBelow n r → store.root? r = some v → ∀ q ∈ v.selectors, RootBelow n q.root

/-- A row's store keeps each activation's key sets no newer than it
(`StackOrder.refsAfterRow`). -/
theorem keysAfterRow [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {sid : StrandId}
    {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent} {ctl : Control P} (h : R.Reached m)
    (run : RunningFrame R.code R.env m sid st f) (res : R.result m st f = .ok t evs ctl) (n : Nat) :
    KeysBelow n t := by
  intro r v below hv q hq
  cases ht : v.targets with
  | none => cases v <;> simp [Held.targets, Held.selectors] at ht hq
  | some ts =>
    obtain ⟨a, x, rfl, roots⟩ := StackOrder.refsAfterRow h run res (ov_root?_mem hv) ht
    have near := roots.2 q (List.mem_append_right _ hq)
    cases hr : q.root with
    | binding b y =>
      rw [hr] at near
      exact Nat.lt_of_le_of_lt near.2 below
    | _ => trivial

/-- Ending the current activation cannot affect a reference still held
below it. The recorded base matters even if no element was selected. -/
theorem EarlierRefs.endValid {m : Machine P} {act : ActId}
    (h : EarlierRefs act.2 m.store) (keys : KeysBelow act.2 m.store) (safe : Creation.Safe m) (s : StrandId) :
    KeepsHeldValid act.2 m.store m.trace (m.emit s (activationEnd m act)).trace := by
  intro r hr w ts hw ht hv
  obtain ⟨i, last⟩ := recordedHolder safe hw ht
  have below := (selection_targets ht).mp (h _ (ov_root?_mem hw) hr)
  have sub : ∀ x ∈ (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r),
      x ∈ m.store.activationRoots act := fun x hx => (List.mem_filter.mp hx).1
  unfold activationEnd
  generalize (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) = ends at sub ⊢
  have away (q : Place) (hq : RootBelow act.2 q.root) :
      ends.any (fun x => q.root == x) = false := by
    refine List.any_eq_false.mpr fun x hx => ?_
    have ne : q.root ≠ x := by
      intro eq
      subst x
      exact earlier_not_ended (act := act) hq (sub _ hx)
    simp [ne]
  have keep : ends.contains r = false := by
    cases he : ends.contains r with
    | false => rfl
    | true => exact False.elim (earlier_not_ended hr (sub _ (List.contains_iff_mem.mp he)))
  simp only [Machine.emit, safe.record, ↓reduceIte]
  cases ends with
  | nil => simpa using hv
  | cons a roots =>
    have one (t : History) (e : Event) : t ++ [e].toArray = t.push e := by
      rw [history_cons]
      simp
    rw [List.map_cons, List.map_nil, one]
    apply Creation.valid_push last hv ⟨s, .scopeEnd (a :: roots), m.originOf s, false⟩
      (by simp [Creation.last_push])
    intro ev hit
    change some (.scopeEnd (a :: roots) : InvEv Place Root) = some ev at hit
    cases hit
    refine ⟨List.any_eq_false.mpr ?_, ?_, keep⟩
    · intro q hq ended
      exact Bool.false_ne_true ((away q (below.1 q hq)).symm.trans ended)
    · refine List.any_eq_false.mpr fun q hq ended => ?_
      have low : RootBelow act.2 q.root := by
        rcases List.mem_append.mp hq with hb | hk
        · exact below.2 q (by simpa [Held.support] using hb)
        · exact keys r w hr hw q hk
      exact Bool.false_ne_true ((away q low).symm.trans ended)

structure BelowView (n : Nat) (u v : Store) : Prop where
  root : ∀ r, RootBelow n r → v.root? r = u.root? r
  existsAt : ∀ p : Place, RootBelow n p.root → v.placeExists p = u.placeExists p
  members : ∀ a : ActId, a.2 < n → ∀ x w, (.binding a x, w) ∈ v.roots → (.binding a x, w) ∈ u.roots

namespace BelowView

variable {n : Nat} {u v : Store} {act : ActId}

theorem bind (u : Store) (fresh : ActId) (args : List (String × Held)) :
    BelowView fresh.2 u (bindArgs u fresh args) := by
  refine ⟨fun r hr => bindArgs_other u fresh args r (RootBelow.outside hr),
    fun _ hp => bindArgs_exists u fresh args (RootBelow.outside hp), ?_⟩
  intro a ha x w hm
  rcases bindArgs_roots u fresh args _ hm with h | ⟨y, z, _, he⟩
  · exact h
  · cases he
    exact False.elim (Nat.lt_irrefl _ ha)

theorem drop (u : Store) (act : ActId) : BelowView act.2 u (u.dropActivation act) := by
  have same (r : Root) (hr : RootBelow act.2 r) :
      (u.dropActivation act).root? r = u.root? r := by
    unfold Store.root? Store.dropActivation
    rw [own_find?_filter_of_keeps _ _ (by
      rintro ⟨s, w⟩ hs
      have he : s = r := beq_iff_eq.mp hs
      subst s
      cases r with
      | binding a x =>
        apply bne_iff_ne.mpr
        intro eq
        subst a
        exact Nat.lt_irrefl _ hr
      | _ => rfl)]
  refine ⟨same, ?_, fun _ _ _ _ hm => (List.mem_filter.mp hm).1⟩
  intro p hp
  have existsRoot : (u.dropActivation act).rootExists p.root = u.rootExists p.root := by
    cases he : p.root with
    | binding a x =>
      have hn : a ≠ act := by
        intro eq
        subst a
        exact RootBelow.outside hp x he
      change (u.acts.filter (· != act)).contains a = u.acts.contains a
      have sameAct : (u.acts.filter (· != act)).contains a = true ↔ u.acts.contains a = true := by
        rw [List.contains_iff_mem, List.mem_filter, List.contains_iff_mem]
        simp [hn]
      cases hv : (u.acts.filter (· != act)).contains a <;> cases hu : u.acts.contains a <;>
        rw [hv, hu] at sameAct <;> simp at sameAct ⊢
    | _ => rfl
  simp only [Store.placeExists, existsRoot, Store.holds, Store.get?, same p.root hp]

/-- Committing an owned result in the resuming activation leaves every
older root unchanged, including the prefixes used to test existence. -/
theorem commit (u : Store) (act : ActId) (name : String) (value : Owned) :
    BelowView act.2 u (u.setRoot (.binding act name) (some (.owned value))) := by
  refine ⟨fun _ hr => Store.root?_setRoot_other _ _ (RootBelow.outside hr name), ?_, ?_⟩
  · intro p hp
    have same := Store.root?_setRoot_other u (some (.owned value)) (RootBelow.outside hp name)
    have existsRoot : (u.setRoot (.binding act name) (some (.owned value))).rootExists p.root =
        u.rootExists p.root := by cases p.root <;> rfl
    simp only [Store.placeExists, existsRoot, Store.holds, Store.get?, same]
  · intro a ha x w hm
    rcases List.mem_cons.mp hm with he | old
    · have eq : Root.binding a x = .binding act name := congrArg Prod.fst he
      exact False.elim (RootBelow.outside (r := .binding a x) (act := act) ha name eq)
    exact (List.mem_filter.mp old).1

/-- Any pending sites removed at this step are outside the activations
under consideration. In particular a local result cannot fill a hole
in any value an older frame sees. -/
def Outside (n : Nat) (extra : List Place) : Prop :=
  ∀ d ∈ extra, ¬RootBelow n d.root

theorem noChange (n : Nat) : Outside n [] := by simp [Outside]

private theorem Outside.exempt {extra : List Place} (he : Outside n extra)
    {q : Place} (hq : RootBelow n q.root) (holes : List Place) :
    exemptUnder q (extra ++ holes) = exemptUnder q holes := by
  induction extra with
  | nil => rfl
  | cons d ds ih =>
    have ne : d.root ≠ q.root := by
      intro eq
      exact he d List.mem_cons_self (eq.symm ▸ hq)
    have hd : q.covers d = false := by simp [Place.covers, ne]
    have hq' : d.covers q = false := by simp [Place.covers, Ne.symm ne]
    rw [List.cons_append]
    exact Eq.trans (by simp [exemptUnder, hd, hq'])
      (ih fun z hz => he z (List.mem_cons_of_mem _ hz))

theorem dropRanges (act : ActId) (hw : rangesWellFormed u = true) :
    rangesWellFormed (u.dropActivation act) = true :=
  List.all_eq_true.mpr fun z hz => List.all_eq_true.mp hw z (List.mem_filter.mp hz).1

variable (h : BelowView n u v) (ha : act.2 < n) (hr : EarlierRefs n u)

include h

private theorem get {q : Place} (hq : RootBelow n q.root) :
    v.get? q = u.get? q := by
  simp only [Store.get?, h.root _ hq]

private theorem word {q : Place} (hq : RootBelow n q.root) (i : Nat) :
    wordAt v q i = wordAt u q i := by
  unfold wordAt
  rw [h.get (q := q.below [i]) hq]

/-- The type a place below the view has where the store lays it out. -/
private theorem typedAt_eq [DecidableEq Ty] {rt rt' : Root → Option Ty}
    (ht : ∀ r, RootBelow n r → rt' r = rt r)
    {d : Place} (hd : RootBelow n d.root) (tc : TypeCells Ty) (t : Ty) :
    typedAt tc v rt' t d = typedAt tc u rt t d := by
  obtain ⟨r, p⟩ := d
  have hg := h.get (q := ⟨r, []⟩) hd
  have hrt := ht r hd
  cases r <;> simp only [typedAt, typeUnder, hrt, hg]

/-- The declared types of the roots of a stack whose frames lie below the
view read the same bindings in both stores. -/
private theorem rootTy_eq {R : Realized C P Ty} {frames : List (Frame P)}
    (hf : ∀ w ∈ frames, w.act.2 < n) (r : Root) :
    R.rootTy frames v r = R.rootTy frames u r := by
  cases r with
  | state o =>
    unfold Realized.rootTy stackRootTy
    show List.findSome? _ frames = List.findSome? _ frames
    apply findSome?_congr_mem
    intro w hw
    have e : ∀ x, v.root? (.binding w.act x) = u.root? (.binding w.act x) :=
      fun x => h.root _ (show RootBelow n (.binding w.act x) from hf w hw)
    simp only [e]
  | _ => rfl

/-- Below the view, walking to a slot's storage and reading its descriptor
use only the unchanged root. A newer binding has no declared type in the
waiting stack, so it fails the result check in both stores. -/
theorem pendingPosition_frames [DecidableEq Ty] {R : Realized C P Ty} {frames : List (Frame P)}
    (hf : ∀ w ∈ frames, w.act.2 < n) (d : Place) (t : Ty) :
    pendingPosition R.tc v (R.rootTy frames v) t d =
      pendingPosition R.tc u (R.rootTy frames u) t d := by
  obtain ⟨r, p⟩ := d
  by_cases hd : RootBelow n r
  · have same (q : Place) (hr : q.root = r) : v.get? q = u.get? q :=
      h.get (q := q) (hr.symm ▸ hd)
    have storage (path : Path) :
        RowEdit.storageAt R.tc v (R.rootTy frames v) ⟨r, path⟩ =
          RowEdit.storageAt R.tc u (R.rootTy frames u) ⟨r, path⟩ := by
      have walk (a : Ty) := RowEdit.route_eq (tc := R.tc) ⟨r, []⟩ a path same
      simp only [RowEdit.storageAt, RowEdit.addressTy, h.rootTy_eq (R := R) hf r, walk]
    have words (path : Path) : descriptor v ⟨r, path⟩ = descriptor u ⟨r, path⟩ := by
      simp only [descriptor, h.word (q := ⟨r, path⟩) hd]
    unfold pendingPosition
    rw [h.typedAt_eq (fun r' _ => h.rootTy_eq (R := R) hf r') (d := ⟨r, p⟩) hd R.tc t]
    unfold slotFilled
    split
    · simp only [storage, words]
    · rfl
  · cases r with
    | binding a x =>
      have hnone : ∀ s, R.rootTy frames s (.binding a x) = none := by
        intro s
        have hn : frames.find? (·.act == a) = none := by
          apply List.find?_eq_none.mpr
          intro w hw he
          exact hd (show a.2 < n by rw [← beq_iff_eq.mp he]; exact hf w hw)
        simp [Realized.rootTy, stackRootTy, hn]
      simp only [pendingPosition, typedAt, hnone, Bool.false_and]
    | _ => exact absurd trivial hd

include ha in
theorem binding (x : String) :
    v.root? (.binding act x) = u.root? (.binding act x) :=
  h.root _ ha

include ha in
private theorem rootSelection (r : SRoot) :
    rootSel v act r = rootSel u act r := by
  cases r <;> simp only [rootSel, h.binding ha]

include ha in
private theorem activation {r : Root} (hm : r ∈ v.activationRoots act) :
    ∃ x, r = .binding act x ∧ r ∈ u.activationRoots act := by
  obtain ⟨⟨r', w⟩, hw, he⟩ := List.mem_filterMap.mp hm
  cases r' with
  | binding a x =>
    by_cases eq : a = act
    · subst a
      refine ⟨x, ?_, List.mem_filterMap.mpr ⟨_, h.members act ha x w hw, he⟩⟩
      simpa using he.symm
    · simp [eq] at he
  | _ => cases he

include ha in
private theorem passed (hp : passedRefsOutside u act = true) :
    passedRefsOutside v act = true := by
  apply List.all_eq_true.mpr
  rintro ⟨r,w⟩ hw
  cases r with
  | binding a x =>
    by_cases eq : a = act
    · subst a
      exact List.all_eq_true.mp hp _ (h.members act ha x w hw)
    · simp [passedOutside, eq]
  | _ => rfl

variable [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}

private theorem step {sel : Option Sel} (hs : SelectionBelow n sel) (s : StepR Ty) :
    ovStep tc val v sel s = ovStep tc val u sel s := by
  cases sel with
  | none => rfl
  | some y =>
    rw [ov_step_some, ov_step_some]
    cases y with
    | elems => cases s <;> rfl
    | one q =>
      have hq : RootBelow n q.root := hs
      have hd : descriptor v q = descriptor u q := by simp only [descriptor, h.word hq]
      cases s <;> simp only [selStep, h.get hq, hd]

include hr in
private theorem steps {sel : Option Sel} (hs : SelectionBelow n sel) (ss : List (StepR Ty)) :
    ss.foldl (ovStep tc val v) sel = ss.foldl (ovStep tc val u) sel := by
  induction ss generalizing sel with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons, List.foldl_cons, h.step hs]
    exact ih (hr.step hs s)

include ha hr in
private theorem path (p : RPlace Ty) :
    concretize tc val v act p = concretize tc val u act p := by
  rw [ov_conc_fold, ov_conc_fold, h.rootSelection ha]
  exact h.steps hr (hr.root ha p.root) p.steps

include ha hr in
private theorem len (p : RPlace Ty) : lenOf tc val v act p = lenOf tc val u act p := by
  have ho := hr.path (tc := tc) (val := val) ha p
  unfold lenOf
  rw [h.path ha hr]
  cases he : concretize tc val u act p with
  | none => rfl
  | some sel =>
    cases sel with
    | elems => rfl
    | one q =>
      rw [he] at ho
      exact h.word (q := q) ho Layout.len

omit [DecidableEq Ty] in
private theorem stepShaped {sel : Sel} (hs : SelectionBelow n (some sel)) (s : StepR Ty) :
    sel.stepShaped tc val v s = sel.stepShaped tc val u s := by
  cases sel with
  | elems => cases s <;> rfl
  | one q =>
    have hq : RootBelow n q.root := hs
    have hd : descriptor v q = descriptor u q := by simp only [descriptor, h.word hq]
    cases s <;> simp only [Sel.stepShaped, Sel.lenShaped, h.get hq, hd]

include ha hr in
private theorem shaped (p : RPlace Ty) :
    shapedAlong tc val v act p = shapedAlong tc val u act p := by
  unfold shapedAlong
  congr 1
  funext n
  cases p.steps[n]? with
  | none => rfl
  | some s =>
    have ho := hr.path (tc := tc) (val := val) ha (p.take n)
    rw [h.path ha hr]
    cases hc : concretize tc val u act (p.take n) with
    | none => rfl
    | some sel =>
      rw [hc] at ho
      simp only [Option.all_some]
      exact h.stepShaped ho s

include ha hr in
private theorem pageBound (p : RPlace Ty) (t : Ty) (k : Nat) :
    (concretize tc val u act p).any (Sel.pageBound tc v t k) =
      (concretize tc val u act p).any (Sel.pageBound tc u t k) := by
  have ho := hr.path (tc := tc) (val := val) ha p
  cases hc : concretize tc val u act p with
  | none => rfl
  | some sel =>
    rw [hc] at ho
    cases sel with
    | elems => rfl
    | one q =>
      have hq : RootBelow n q.root := ho
      simp only [Option.any_some, Sel.pageBound, h.word hq]

include ha hr in
private theorem location (l : Loc Ty) (ts : List Place) (base : Option Place) :
    locHolds tc val v act l ts base = locHolds tc val u act l ts base := by
  have hc : concretizesB tc val v act l = concretizesB tc val u act l := by
    funext q
    cases l <;> simp only [concretizesB, h.path ha hr]
  have hb : l.boundedAt tc val v act = l.boundedAt tc val u act := by
    simp only [Loc.boundedAt, boundedIn, Query.holds, h.len ha hr, h.shaped ha hr, h.path ha hr,
      h.pageBound ha hr]
  unfold locHolds
  rw [hb]
  cases l <;> simp only [locSelects, hc, h.path ha hr]

variable {rt rt' : Root → Option Ty}
  (ht : ∀ r, RootBelow n r → rt' r = rt r)

omit [DecidableEq Ty] in
private theorem fit {extra : List Place} (he : Outside n extra)
    {q : Place} (hq : RootBelow n q.root) (tc : TypeCells Ty) (holes : List Place) (t : Ty) :
    holdsFitExcept tc v t q holes = holdsFitExcept tc u t q (extra ++ holes) := by
  simp only [holdsFitExcept, h.get hq, he.exempt hq]

omit [DecidableEq Ty] in
private theorem selected {extra : List Place} (he : Outside n extra)
    {sel : Option Sel} (hs : SelectionBelow n sel) (tc : TypeCells Ty)
    (holes : List Place) (t : Ty) :
    selFitsExcept tc v holes t sel = selFitsExcept tc u (extra ++ holes) t sel := by
  cases sel with
  | none => rfl
  | some y =>
    cases y with
    | one q => exact h.fit he (q := q) hs tc holes t
    | elems b es =>
      simp only [selFitsExcept]
      cases tc.rangeElem? t with
      | none => rfl
      | some e => exact own_all_congr (fun q hq => h.fit he (q := q) (hs.2 q hq) tc holes e)

include ht in
private theorem typed {q : Place} (hq : RootBelow n q.root) (tc : TypeCells Ty) (t : Ty) :
    typedAt tc v rt' t q = typedAt tc u rt t q := by
  have hg := h.get (q := ⟨q.root, []⟩) hq
  have eq := ht q.root hq
  unfold typedAt
  cases he : q.root <;> rw [he] at hg eq <;> simp only [eq, typeUnder, hg]

include ha hr ht in
private theorem bindingType (tc : TypeCells Ty) (t : Ty) (x : String) :
    bindingTyped tc v rt' act t x = bindingTyped tc u rt act t x := by
  simp only [bindingTyped, h.binding ha]
  cases hw : u.root? (.binding act x) with
  | none => rfl
  | some w =>
    have hs : SelectionBelow n w.sel? := hr _ (ov_root?_mem hw) ha
    cases w with
    | owned => rfl
    | ref q => exact h.typed ht (q := q) hs tc t
    | range b es =>
      cases tc.elem t with
      | none => rfl
      | some e => exact own_all_congr (fun q hq => h.typed ht (q := q) (hs.2 q hq) tc e)

omit [DecidableEq Ty] in
private theorem keysLive (hk : KeysBelow n u) {r : Root} (below : RootBelow n r) {w : Held}
    (hw : u.root? r = some w) : selectorRootsLive v w = selectorRootsLive u w :=
  own_all_congr fun q hq => by rw [h.get (hk r w below hw q hq)]

include ha hr in
omit [DecidableEq Ty] in
private theorem fits (hk : KeysBelow n u) {extra : List Place} (outside : Outside n extra)
    {b : Body Ty} {a : AState Ty} {holes : List Place}
    (hf : fitsIn tc u b act (extra ++ holes) a = true) : fitsIn tc v b act holes a = true := by
  have same (x : String) := h.fit outside (q := Place.binding act x) ha tc holes
  have entry (x : String) (t : Ty) :
      selFitsExcept tc v holes t (rootSel v act (.refParam x)) =
        selFitsExcept tc u (extra ++ holes) t (rootSel u act (.refParam x)) := by
    rw [h.rootSelection ha]
    exact h.selected outside (hr.root ha _) tc holes t
  simp only [fitsIn, temporariesFit, Bool.and_eq_true] at hf ⊢
  refine ⟨⟨?_, ?_⟩, List.all_eq_true.mpr ?_⟩
  · simpa only [liveFit, same] using hf.1.1
  · simpa only [entryTargetsFit, entry] using hf.1.2
  · intro r hm
    obtain ⟨x, rfl, hx⟩ := h.activation ha hm
    have before := List.all_eq_true.mp hf.2 _ hx
    simp only [h.binding ha]
    cases hw : u.root? (.binding act x) with
    | none => simpa only [hw] using before
    | some w =>
      have hs : SelectionBelow n w.sel? := hr _ (ov_root?_mem hw) ha
      have he := h.selected outside hs tc holes
      have hl := h.keysLive hk (r := .binding act x) ha hw
      rw [hw] at before
      cases hi : (List.range b.params.length).find? (tempName "arg" · == x) with
      | none => simpa only [hi] using before
      | some i =>
        cases w with
        | owned _ => simpa only [hi, same] using before
        | ref _ | range _ _ => simpa only [hi, he, hl] using before

include ha in
omit [DecidableEq Ty] in
private theorem owners {extra : List Place} {b : Body Ty} {a : AState Ty} {holes releasing : List Place}
    (ho : ownersLive u b act (extra ++ holes) releasing a = true) :
    ownersLive v b act holes releasing a = true := by
  simp only [ownersLive, Bool.and_eq_true, List.all_eq_true] at ho ⊢
  constructor
  · intro r hm
    obtain ⟨x, rfl, hx⟩ := h.activation ha hm
    simpa only [h.binding ha] using ho.1 _ hx
  · intro q hq
    have before := ho.2 q (List.mem_append.mpr (.inr hq))
    cases he : q.root with
    | binding a x =>
      by_cases eq : a = act
      · subst a
        have hb : RootBelow n q.root := by rw [he]; exact ha
        rw [he] at before
        simpa only [h.get hb] using before
      · simp [eq]
    | _ => rfl

include ha hr ht in
theorem frame (hk : KeysBelow n u) {extra : List Place} (outside : Outside n extra)
    {b : Body Ty} {a : AState Ty} {holes releasing : List Place}
    {tr tr' : History} (hv : KeepsHeldValid n u tr tr')
    (hw : rangesWellFormed v = true)
    (hag : frameAgrees tc val u tr rt b act (extra ++ holes) releasing a = true) :
    frameAgrees tc val v tr' rt' b act holes releasing a = true := by
  have old := hag
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at old ⊢
  obtain ⟨⟨⟨hf, ho⟩, ⟨⟨hap, hty⟩, hp, _⟩⟩, _⟩ := old
  refine ⟨⟨⟨h.fits ha hr hk outside hf, h.owners ha (extra := extra) ho⟩, ⟨⟨?_, ?_⟩, h.passed ha hp, hw⟩⟩,
    List.all_eq_true.mpr ?_⟩
  · simpa only [rowsApartHeld, h.binding ha] using hap
  · simpa only [refsTyped, entriesTyped, holderTyped, h.bindingType ha hr ht] using hty
  · intro g hg
    cases hi : g.invalid with
    | some => rfl
    | none =>
      obtain ⟨w, ts, hx, hts, hl, he, ht0, hfit⟩ := holder_of_frameAgrees hag hg hi
      have hs : SelectionBelow n w.sel? := hr _ (ov_root?_mem hx) ha
      have targets := (selection_targets hts).mp hs
      have he' : ts.all v.placeExists = true := by
        apply List.all_eq_true.mpr
        intro q hq
        rw [h.existsAt q (targets.1 q hq)]
        exact List.all_eq_true.mp he q hq
      have hf' : heldFits tc v holes b g.name w = true := by
        simpa only [heldFits, h.selected outside hs tc holes,
          h.keysLive hk (r := .binding act g.name) ha hx] using hfit
      simp only [Option.isSome_none, Bool.false_or, h.binding ha, hx, hts,
        h.location ha hr, hl, he', hv (.binding act g.name) ha w ts hx hts ht0, hf', Bool.true_and]

include ha in
omit [DecidableEq Ty] in
theorem writes (b : Body Ty) :
    writeEntryPlaces v b act = writeEntryPlaces u b act := by
  simp only [writeEntryPlaces, h.binding ha]

include ha in
theorem prepared (hp : noPreparedRefs u act = true) : noPreparedRefs v act = true := by
  unfold noPreparedRefs at hp ⊢
  apply List.all_eq_true.mpr
  rintro ⟨r, w⟩ hw
  cases r with
  | binding a x =>
    by_cases eq : a = act
    · subst a
      exact List.all_eq_true.mp hp _ (h.members act ha x w hw)
    · simp [eq]
  | _ => rfl

include ha in
theorem waits {above : ActId}
    (hab : ∀ b : Body Ty, writeEntryPlaces v b above = writeEntryPlaces u b above)
    {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j fa : Nat} {dests : List Place}
    (hw : waitsHeld tc prog pr u fn j act fa above dests = true) :
    waitsHeld tc prog pr v fn j act fa above dests = true := by
  cases hf : prog[fn]? <;> cases hg : prog[fa]? <;>
    simp only [waitsHeld, hf, hg, Bool.and_eq_true] at hw ⊢ <;> try contradiction
  refine ⟨⟨hw.1.1, h.prepared ha hw.1.2⟩, ?_⟩
  simpa only [waitingRefs, h.writes ha, hab, h.binding ha] using hw.2

end BelowView

/-! ## Operations between rows

Releases and lifecycle writes can change the contents of old bindings.
They cannot allocate a new frame or give its bindings values. -/

private structure KeepsBound (m m' : Machine P) : Prop where
  strands : m'.strands = m.strands
  count : (m'.counts []).acts = (m.counts []).acts
  store : ∀ {n cuts}, StoreBelow n m.store cuts → StoreBelow n m'.store cuts

namespace KeepsBound

variable {m m' m'' : Machine P} {s : StrandId} {pend : List Pending}

private theorem refl (m : Machine P) : KeepsBound m m := ⟨rfl, rfl, id⟩

private theorem trans (h : KeepsBound m m') (h' : KeepsBound m' m'') : KeepsBound m m'' :=
  ⟨h'.strands.trans h.strands, h'.count.trans h.count, fun hb => h'.store (h.store hb)⟩

private theorem emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    KeepsBound m (m.emit s ks) := by
  unfold Machine.emit
  split <;> exact ⟨rfl, rfl, id⟩

private theorem write {holding : List ObjId} {p : Place} {v : Owned}
    (hw : lifecycleWrite m s holding p (.owned v) = .ok m') : KeepsBound m m' := by
  simp only [lifecycleWrite] at hw
  split at hw
  · cases hw
    refine trans ?_ (emit _ _ _)
    exact ⟨rfl, rfl, fun hb => hb.accessPut (v := some (.owned v))
      (by assumption) (by assumption) (fun _ => FitsBelow.none)⟩
  · cases hw

private theorem writes {holding : List ObjId} {pairs : List (Place × Held)}
    (hv : ∀ x ∈ pairs, ∃ v, x.2 = .owned v) :
    ∀ {m m' : Machine P}, writePairs m s holding pairs = .ok m' → KeepsBound m m' := by
  induction pairs with
  | nil =>
    intro m m' h
    simp only [writePairs, Except.ok.injEq] at h
    subst h
    exact refl _
  | cons x rest ih =>
    intro m m' h
    obtain ⟨p, y⟩ := x
    obtain ⟨w, hw⟩ := hv (p, y) List.mem_cons_self
    simp only at hw
    subst hw
    cases h1 : lifecycleWrite m s holding p (.owned w) with
    | error e => simp [writePairs, h1] at h
    | ok m1 =>
      simp only [writePairs, h1] at h
      exact (write h1).trans (ih (fun z hz => hv z (List.mem_cons_of_mem _ hz)) h)

private theorem creation {holding : List ObjId} {o : ObjId} {walk : Owned → List ObjId}
    {v : Owned} {p : Place} (hc : create m s holding o .shared walk v p = .ok m') :
    KeepsBound m m' := by
  simp only [create] at hc
  refine trans ?_ (write hc)
  refine trans ?_ (emit _ _ _)
  exact ⟨rfl, rfl, fun hb => hb.set (r := ObjKind.shared.root o) trivial (some (.owned v))
    FitsBelow.none⟩

private theorem handleEnd {o : ObjId} {r : Option Place}
    (he : endHandle m s o r = .ok (m', pend)) : KeepsBound m m' := by
  simp only [endHandle] at he
  repeat' split at he
  all_goals cases he
  all_goals refine trans ?_ (emit _ _ _); exact ⟨rfl, rfl, id⟩

private theorem handleEnds {os : List ObjId}
    (he : endHandles m s os = .ok (m', pend)) : KeepsBound m m' := by
  induction os generalizing m m' pend with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at he
    rw [← he.1]
    exact refl _
  | cons o os ih =>
    cases h1 : endHandle m s o none with
    | error err => simp [endHandles, h1] at he
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : endHandles m1 s os with
      | error err => simp [endHandles, h1, h2] at he
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [endHandles, h1, h2, Except.ok.injEq, Prod.mk.injEq] at he
        rw [← he.1]
        exact (handleEnd h1).trans (ih h2)

private theorem released {walk : Owned → List ObjId} {p : Place}
    (hr : release walk m s p = .ok (m', pend)) : KeepsBound m m' := by
  cases hg : m.store.get? p with
  | none => simp [release, hg] at hr
  | some v =>
    cases hp : m.store.put p none with
    | none => simp [release, hg, hp] at hr
    | some t =>
      have h : KeepsBound m ({ m with store := t } : Machine P) :=
        ⟨rfl, rfl, fun hb => hb.put (hb.heldRoot hg) hp (fun _ => FitsBelow.none)⟩
      cases v with
      | ref | range =>
        simp only [release, hg, hp] at hr
        cases hr
        exact h.trans (emit _ _ _)
      | owned v =>
        simp only [release, hg, hp] at hr
        refine trans ?_ (handleEnds hr)
        split
        · exact h.trans (emit _ _ _)
        · refine trans ?_ (emit _ _ _)
          exact h.trans (emit _ _ _)

private theorem lifeEnd {o : ObjId} {r : Option Place}
    (he : endOfLife m s o r = .ok (m', pend)) : KeepsBound m m' := by
  cases ho : m.obj? o with
  | none => simp [endOfLife, ho] at he
  | some ob =>
    let u := fun received => (m.setObj o { ob with live := false }).emit s [.endOfLife o received]
    have hu : ∀ received, KeepsBound m (u received) := by
      intro received
      refine trans ?_ (emit _ _ _)
      exact ⟨rfl, rfl, id⟩
    have hroot : ∀ n, RootBelow n (ob.kind.root o) := by
      intro n
      cases ob.kind <;> trivial
    cases r with
    | none =>
      simp only [endOfLife, ho] at he
      repeat' split at he
      all_goals cases he
      exact hu false
    | some p =>
      simp only [endOfLife, ho, Option.isSome] at he
      split at he
      · cases he
      cases hp : (u true).store.placeExists p with
      | false =>
        unfold u at hp
        simp [hp] at he
      | true =>
        unfold u at hp
        simp [hp] at he
        repeat' split at he
        all_goals cases he
        refine (hu true).trans (trans ?_ (emit _ _ _))
        refine ⟨rfl, rfl, ?_⟩
        intro n cuts hb
        refine (hb.set (hroot n) none FitsBelow.none).put (hb.existsRoot hp) (by assumption) ?_
        intro _
        refine ⟨hb.refs.get (p := ⟨ob.kind.root o, []⟩) (by assumption), fun k hk _ => ?_⟩
        exact (hb.earlier k hk).get (p := ⟨ob.kind.root o, []⟩) (hroot k) (by assumption)

end KeepsBound

/-! ## The call saved below each frame

Several nodes may have the same successor. Remember the actual calling
row, its destination and its resume point. Execution can change the
callee's current point while preserving its function, including on a
self transfer. No agreement hypothesis about that earlier row is needed. -/

private def ContinuesIn (nodeOf : P → Option (Nat × Nat)) (fn : Nat) : Control P → Prop
  | .goto p | .scopeExit _ _ p | .create .shared _ _ _ p | .call _ _ _ p =>
    (nodeOf p).map Prod.fst = some fn
  | .ret _ => True
  | _ => False

private theorem continuesIn [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {nodeOf : P → Option (Nat × Nat)} {fn j : Nat}
    {c : Ctx Ty} {a : AState Ty} {node : Node Ty} {val : Valuation} {store : Store}
    {act : ActId} {ctl : Control P}
    (ht : callsTyped tc prog = true) (hat : nodeAt? tc prog pr fn j = some (c, a, node))
    (hk : ctl.realizable = true)
    (hc : controlMatches c fn prog nodeOf val a node.evs store act ctl = true) :
    ContinuesIn nodeOf fn ctl := by
  have nextFn (p : P) (hh : (match nodeOf p with
      | some (f, k) => f == fn &&
        (((c.body.nodes[c.node]?).map fun nd => nd.succ.contains k || nd.back == some k).getD false)
      | none => false) = true) : (nodeOf p).map Prod.fst = some fn := by
    cases hp : nodeOf p with
    | none => simp [hp] at hh
    | some pair =>
      obtain ⟨f, k⟩ := pair
      simp only [hp, Bool.and_eq_true] at hh
      exact congrArg some (beq_iff_eq.mp hh.1)
  have hgo := controlMatches_goesOn hk hc
  unfold controlMatches at hc
  generalize nodeReleases c a node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  cases ctl
  case goto p =>
    simp only [Bool.and_eq_true] at hc
    have hh := hc.2
    split at hh
    · rename_i f n he
      obtain ⟨b, hb, _, hn, _⟩ := nodeAt?_some hat
      have ht' := typed_last_event ht hb hn he
      simp only [evTyped, Bool.and_eq_true] at ht'
      show (nodeOf p).map Prod.fst = some fn
      rw [beq_iff_eq.mp hh, beq_iff_eq.mp ht'.1]
      rfl
    · exact nextFn p (Bool.and_eq_true_iff.mp hh).2
  case scopeExit es rs p =>
    simp only [Bool.and_eq_true] at hc
    exact nextFn p hc.2
  case call entry args dests p =>
    simp only [Bool.and_eq_true] at hc
    have hh := hc.2
    split at hh
    · simp only [Bool.and_eq_true] at hh
      exact nextFn p hh.2
    · simp only [Bool.and_eq_true] at hh
      exact nextFn p hh.1.2
    · cases hh
  case create k w v d p =>
    cases k
    case shared =>
      simp only [Bool.and_eq_true] at hc
      have hh := hc.2
      split at hh
      · simp only [Bool.and_eq_true] at hh
        exact nextFn p hh.2
      · cases hh
    all_goals exact False.elim hgo
  case ret => trivial
  all_goals exact False.elim hgo

section
variable [Code C P] {R : Realized C P Ty}

/-- A non-root frame's destination and the point where its caller waits
come from one execution of the caller's row. Each reference an entry binding
of the caller holds in `now` was there when that row started. The root frame
saves nothing and runs the program's entry function. -/
private def SavedBy (R : Realized C P Ty) (now : Store) (fn : Option Nat) (dests : List Place) :
    List (Frame P) → Prop
  | [] => dests = [] ∧ fn = some 0
  | g :: _ =>
    ∃ m s st f store evs entry args,
      RunningFrame R.code R.env m s st f ∧ f.act = g.act ∧
      R.result m st f = .ok store evs (.call entry args dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = fn ∧ CallScope.EntriesFrom m.store now g.act

/-- Each frame belongs to the one origin and is newer than every caller. -/
def StackBelow (R : Realized C P Ty) (now : Store) : Nat → List (Frame P) → Prop
  | _, [] => True
  | n, f :: fs => f.origin = [] ∧ f.act.2 < n ∧
    SavedBy R now ((R.nodeOf f.point).map Prod.fst) f.dests fs ∧ StackBelow R now f.act.2 fs

/-- The record of the calls survives a change of the store that gives no
waiting frame's entry binding a reference. -/
private theorem StackBelow.keep {now next : Store} : ∀ {n : Nat} {fs : List (Frame P)}, StackBelow R now n fs →
    (∀ g ∈ fs.tail, CallScope.EntriesFrom now next g.act) → StackBelow R next n fs
  | _, [], _, _ => True.intro
  | _, [f], h, _ => by
    simp only [StackBelow] at h ⊢
    exact h
  | _, f :: g :: fs, h, kept => by
    rw [StackBelow] at h ⊢
    obtain ⟨origin, lt, ⟨m, s, st, site, store, evs, entry, args, run, act, res, fn, held⟩, rest⟩ := h
    exact ⟨origin, lt, ⟨m, s, st, site, store, evs, entry, args, run, act, res, fn,
        held.trans (kept g List.mem_cons_self)⟩,
      StackBelow.keep rest fun x hx => kept x (List.mem_of_mem_tail hx)⟩

private theorem StackBelow.advance {now : Store} {n : Nat} {f : Frame P} {fs : List (Frame P)} {p : P}
    (h : StackBelow R now n (f :: fs))
    (hp : (R.nodeOf p).map Prod.fst = (R.nodeOf f.point).map Prod.fst) :
    StackBelow R now n ({ f with point := p } :: fs) := by
  simp only [StackBelow] at h ⊢
  rw [hp]
  exact h

private theorem StackBelow.pop {now : Store} {n : Nat} {f : Frame P} {fs : List (Frame P)}
    (h : StackBelow R now n (f :: fs)) : StackBelow R now n fs := by
  cases fs with
  | nil => exact True.intro
  | cons g gs =>
    simp only [StackBelow] at h ⊢
    obtain ⟨_, hf, _, hg, hlt, hcall, hrest⟩ := h
    exact ⟨hg, Nat.lt_trans hlt hf, hcall, hrest⟩

theorem StackBelow.lt {now : Store} {n : Nat} {fs : List (Frame P)} (h : StackBelow R now n fs) :
    ∀ f ∈ fs, f.act.2 < n := by
  induction fs generalizing n with
  | nil => simp
  | cons g gs ih =>
    rw [StackBelow] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.2.1
    · exact Nat.lt_trans (ih h.2.2.2 f hf) h.2.1

def frameCuts (fs : List (Frame P)) : List Nat :=
  fs.map fun f => f.act.2

private theorem StackBelow.cuts {now : Store} {n : Nat} {fs : List (Frame P)} {f : Frame P}
    (h : StackBelow R now n (f :: fs)) : ∀ k ∈ frameCuts (f :: fs), k ≤ f.act.2 := by
  intro k hk
  change k ∈ f.act.2 :: frameCuts fs at hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact Nat.le_refl _
  · unfold frameCuts at hk
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
    rw [StackBelow] at h
    exact Nat.le_of_lt (StackBelow.lt h.2.2.2 g hg)

private def CallStack (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∃ st : Strand P, StoreBelow (m.counts []).acts m.store (frameCuts st.frames) ∧
    m.strands = [st] ∧ st.id = [] ∧ st.redirect = [] ∧ st.mode = .run ∧
      StackBelow R m.store (m.counts []).acts st.frames

private theorem CallStack.set {m : Machine P} {st x : Strand P}
    (hb : StoreBelow (m.counts []).acts m.store (frameCuts st.frames))
    (hs : m.strands = [x]) (hx : x.id = [])
    (hi : st.id = []) (hd : st.redirect = []) (hm : st.mode = .run)
    (hf : StackBelow R m.store (m.counts []).acts st.frames) : CallStack R (m.setStrand st) :=
  ⟨st, hb, by simp [Machine.setStrand, hs, hx, hi], hi, hd, hm, hf⟩

private theorem KeepsBound.remove (m : Machine P) (s : StrandId) (a : ActId) :
    KeepsBound m ((m.emit s (activationEnd m a)).dropActivation a) := by
  exact (KeepsBound.emit m s (activationEnd m a)).trans ⟨rfl, rfl, fun hb => hb.drop a⟩

/-- A last return keeps the machine or removes the activation a self-tail
transfer began. -/
private theorem KeepsBound.lastReturn (m : Machine P) (s : StrandId) (a : ActId) :
    KeepsBound m (m.lastReturn s a) := by
  rcases Machine.lastReturn_cases m s a with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact .refl m
  · exact KeepsBound.remove m s a

private theorem CallStack.pending [DecidableEq Ty] {m u : Machine P} {st x : Strand P} {p : Pending}
    {e : List Effect} (reach : R.Reached m)
    (hb : StoreBelow (m.counts []).acts m.store (frameCuts st.frames))
    (hs : m.strands = [x]) (hx : x.id = [])
    (hi : st.id = []) (hd : st.redirect = []) (hm : st.mode = .run)
    (hf : StackBelow R m.store (m.counts []).acts st.frames) (h : pendingStep m st p = .next u e) :
    CallStack R u := by
  have install (v : Machine P) (hk : KeepsBound m v) (steps : StackOrder.Plain m.store v.store)
      (ps : List Pending) : CallStack R (v.setStrand { st with pending := ps }) := by
    refine CallStack.set ?_ (hk.strands.trans hs) hx hi hd hm ?_
    · rw [hk.count]
      exact hk.store hb
    · rw [hk.count]
      exact hf.keep fun g _ => .plain steps g.act
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨v, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact install v (KeepsBound.released hr) (StackOrder.Plain.release .refl hr) _
  | endOfLife o r =>
    cases hr : endOfLife m st.id o r with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨v, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact install v (KeepsBound.lifeEnd hr) (StackOrder.life_plain reach hr) _
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      have hk := KeepsBound.remove m st.id act
      refine CallStack.set ?_ (hk.strands.trans hs) hx hi hd hm ?_
      · rw [hk.count]
        exact hk.store hb
      · rw [hk.count]
        refine hf.keep fun g _ => .plain ?_ g.act
        simp only [Machine.dropActivation_store, Machine.emit_store]
        exact .drop .refl act

end

private theorem claims_state (as : List Access) (m : Machine P) :
    (m.noteClaims as).store = m.store ∧ (m.noteClaims as).origins = m.origins := by
  induction as generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    split <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem afterRow_state (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).store = store ∧
    (m.afterRow s store evs).origins = m.origins ∧
    (m.afterRow s store evs).strands = m.strands := by
  unfold Machine.afterRow
  rw [(claims_state _ _).1, (claims_state _ _).2, Machine.noteClaims_strands]
  unfold Machine.emit
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- A return writes only owned results, whether or not a caller receives them. -/
private theorem zip_owned {ds : List Place} {rs : List Owned} :
    ∀ x ∈ ds.zip (rs.map Held.owned), ∃ v, x.2 = Held.owned v := by
  rintro ⟨p, y⟩ hx
  obtain ⟨v, _, hv⟩ := List.mem_map.mp (List.of_mem_zip hx).2
  exact ⟨v, hv.symm⟩

private theorem ite_owned {b : Bool} {ds : List Place} {rs : List Owned} :
    ∀ x ∈ (if b = true then ds.zip (rs.map Held.owned) else []), ∃ v, x.2 = Held.owned v := by
  intro x hx
  split at hx
  · exact zip_owned x hx
  · cases hx

section
variable [Code C P] {R : Realized C P Ty}

/-- The control starts a new activation only on a call. On a return the
caller resumes with its original activation and its own saved call. -/
private theorem CallStack.control {m u : Machine P} {st x : Strand P} {f : Frame P}
    {fs : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    {before : Machine P} {sid : StrandId} {store : Store} {evs : List RowEvent} {fn j : Nat}
    (hb : StoreBelow (m.counts []).acts m.store (frameCuts (f :: fs))) (hs : m.strands = [x])
    (hx : x.id = []) (hd : x.redirect = []) (hm : x.mode = .run) (hfs : x.frames = f :: fs)
    (hi : st.id = []) (hdr : st.redirect = []) (hmode : st.mode = .run)
    (hf : StackBelow R m.store (m.counts []).acts (f :: fs))
    (hrun : RunningFrame R.code R.env before sid x f)
    (hr : R.result before x f = .ok store evs ctl) (hn : R.nodeOf f.point = some (fn, j))
    (hgo : ContinuesIn R.nodeOf fn ctl)
    (hargs : ∀ entry args dests resume, ctl = .call entry args dests resume →
      ∀ z ∈ args, SelectionBelow (m.counts []).acts z.2.sel?)
    (kept : ∀ entry args dests resume, ctl = .call entry args dests resume →
      CallScope.EntriesFrom before.store m.store f.act)
    (h : applyControl R.env m st f fs ctl accs eff = .next u e) : CallStack R u := by
  have ho : f.origin = [] := by rw [StackBelow] at hf; exact hf.1
  have advance (p : P) (hp : (R.nodeOf p).map Prod.fst = some fn) :
      StackBelow R m.store (m.counts []).acts ({ f with point := p } :: fs) :=
    hf.advance (by rw [hn]; exact hp)
  have install (v : Machine P) (y : Strand P) (hk : KeepsBound m v)
      (steps : StackOrder.Plain m.store v.store) (hy : y.id = [])
      (hyd : y.redirect = []) (hym : y.mode = .run)
      (hyf : StackBelow R m.store (m.counts []).acts y.frames)
      (sub : ∀ k ∈ frameCuts y.frames, k ∈ frameCuts (f :: fs)) : CallStack R (v.setStrand y) := by
    refine CallStack.set ?_ (hk.strands.trans hs) hx hy hyd hym ?_
    · rw [hk.count]
      exact (hk.store hb).restrict sub
    · rw [hk.count]
      exact hyf.keep fun g _ => .plain steps g.act
  have same (v : Machine P) (hk : KeepsBound m v) (steps : StackOrder.Plain m.store v.store) :
      CallStack R v := by
    refine ⟨x, ?_, hk.strands.trans hs, hx, hd, hm, ?_⟩
    · rw [hk.count, hfs]
      exact hk.store hb
    · rw [hk.count, hfs]
      exact hf.keep fun g _ => .plain steps g.act
  cases ctl
  case goto p =>
    simp only [applyControl] at h
    cases h
    exact install _ _ (.refl m) .refl hi hdr hmode (advance p hgo) (fun _ hx => hx)
  case call entry args dests resume =>
    simp only [applyControl, ho] at h
    cases h
    refine CallStack.set (x := x) ?_ ?_ hx hi hdr hmode ?_
    · let act : ActId := ([], (m.counts []).acts)
      let v := { m with store := bindArgs m.store act args }
      have older := fun k hk => Nat.le_trans (hf.cuts k hk) (Nat.le_of_lt (hf.lt f List.mem_cons_self))
      exact (KeepsBound.emit v st.id (bindEvents act args)).store
        (hb.bind [] args older (hargs _ _ _ _ rfl))
    · simp only [Machine.setCounts, Machine.emit_strands, hs]
    · have fresh (g : Frame P) (hg : g ∈ f :: fs) (more : List (String × Held)) : CallScope.EntriesFrom m.store
          (bindArgs m.store ([], (m.counts []).acts) more) g.act := by
        refine .bind (fun eq => ?_) more
        have lt := hf.lt g hg
        rw [eq] at lt
        exact Nat.lt_irrefl _ lt
      refine ⟨rfl, Nat.lt_succ_self _, ?_, ?_⟩
      · refine ⟨before, sid, x, f, store, evs, entry, args, hrun, rfl, hr, rfl, ?_⟩
        change CallScope.EntriesFrom before.store
          (({ m with store := bindArgs m.store ([], (m.counts []).acts) args } : Machine P).emit st.id
            (bindEvents ([], (m.counts []).acts) args)).store f.act
        rw [Machine.emit_store]
        exact (kept _ _ _ _ rfl).trans (fresh f List.mem_cons_self args)
      · change StackBelow R (({ m with store := bindArgs m.store ([], (m.counts []).acts) args } : Machine P).emit
          st.id (bindEvents ([], (m.counts []).acts) args)).store (m.counts []).acts _
        rw [Machine.emit_store]
        have moved := (advance resume hgo).keep fun g hg => fresh g (List.mem_cons_of_mem _ hg) args
        simpa only [ho] using moved
  case ret result =>
    have steps := StackOrder.ret_store .refl h
    cases fs with
    | nil =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals cases h
      all_goals first
        | (refine same _ (KeepsBound.trans ?_ (KeepsBound.emit _ _ _)) steps; exact ⟨rfl, rfl, id⟩)
        | exact install _ _ (KeepsBound.lastReturn _ _ _) steps hi hdr hmode True.intro
            (fun _ hx => List.mem_cons_of_mem _ hx)
        | exact install _ _ (KeepsBound.write (by assumption)) steps hi hdr hmode True.intro
            (fun _ hx => List.mem_cons_of_mem _ hx)
    | cons g rest =>
      have hk := KeepsBound.remove m st.id f.act
      simp only [applyControl] at h
      repeat' split at h
      all_goals cases h
      all_goals first
        | exact install _ _ (hk.trans (KeepsBound.writes ite_owned (by assumption))) steps hi hdr hmode hf.pop
            (fun _ hx => List.mem_cons_of_mem _ hx)
        | exact install _ _ (hk.trans (KeepsBound.writes zip_owned (by assumption))) steps hi hdr hmode hf.pop
            (fun _ hx => List.mem_cons_of_mem _ hx)
        | exact install _ _ (hk.trans (KeepsBound.writes (fun _ hx => by cases hx) (by assumption)))
            steps hi hdr hmode hf.pop (fun _ hx => List.mem_cons_of_mem _ hx)
        | exact install _ _ hk steps hi hdr hmode hf.pop (fun _ hx => List.mem_cons_of_mem _ hx)
        | (refine same _ (KeepsBound.trans ?_ (KeepsBound.emit _ _ _)) steps; exact ⟨rfl, rfl, id⟩)
  case scopeExit ends rel p =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine install _ _ ?_ ?_ hi hdr hmode (advance p hgo) (fun _ hx => hx)
      · split
        · exact .refl m
        · exact .emit m _ _
      · split
        · exact .refl
        · rw [Machine.emit_store]
          exact .refl
    · cases h
  case create k w v d p =>
    cases k
    case shared =>
      simp only [applyControl, ho] at h
      split at h
      · rename_i v' hc
        cases h
        have hk := KeepsBound.creation hc
        refine install _ _ ?_ ?_ hi hdr hmode ?_ (fun _ hx => hx)
        · exact ⟨hk.strands, rfl, hk.store⟩
        · change StackOrder.Plain m.store v'.store
          refine .put_plain ?_ (create_ok_store hc) (fun _ e => by cases e; rfl)
          exact .put_plain .refl (Store.put_root _ _ _) (fun _ e => by cases e; rfl)
        · simpa only [ho] using advance p hgo
      · cases h
    all_goals exact False.elim hgo
  all_goals exact False.elim hgo

variable [DecidableEq Ty]

private theorem reached_callStack {m : Machine P} (hseq : R.prog.sequential = true)
    (reached : R.Reached m) : CallStack R m := by
  obtain ⟨hreal, hproves, hr, hconst⟩ := reached
  refine reaches_invariant (CallStack R) ?_ ?_ hr
  · refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
    · intro a ha
      simp only [Machine.start, List.mem_singleton] at ha
      subst a
      exact Nat.zero_lt_one
    · rintro ⟨r, v⟩ hz
      obtain ⟨_, _, _, rfl, rfl⟩ := Machine.start_root_mem hz
      trivial
    · rintro ⟨r, v⟩ hz
      obtain ⟨_, _, _, rfl, rfl⟩ := Machine.start_root_mem hz
      trivial
    · rintro k _ ⟨r, v⟩ hz _
      obtain ⟨_, _, _, rfl, rfl⟩ := Machine.start_root_mem hz
      trivial
    · refine ⟨rfl, Nat.zero_lt_one, ⟨rfl, ?_⟩, True.intro⟩
      show (R.nodeOf (Code.entry R.code)).map Prod.fst = some 0
      simp [hreal.2.2.2.2.2.2.2.2.2.2.1]
  · intro m m' src hrm inv hstep
    obtain ⟨st, hb, hsts, hid, hd, hm, hf⟩ := inv
    have reach : R.Reached m := ⟨hreal, hproves, hrm, hconst⟩
    cases src with
    | host x => exact (RunShape.no_production hsts hm hstep).elim
    | terminate =>
      simp only [stepAt] at hstep
      split at hstep
      · unfold terminateStep at hstep
        split at hstep
        · split at hstep
          · cases hstep
            exact ⟨st, hb, hsts, hid, hd, hm, hf⟩
          · cases hstep
        · cases hstep
      · cases hstep
    | strand s =>
    change stepBy R.code R.env m s = some m' at hstep
    obtain ⟨u, e, hss⟩ := stepBy_next hstep
    have he : m' = commit u e := by
      unfold stepBy at hstep
      simp only [hss] at hstep
      split at hstep
      · exact (Option.some.inj hstep).symm
      · cases hstep
    subst m'
    change CallStack R u
    obtain ⟨hend, ⟨x, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
    have hx := RunShape.strand_eq hsts hs
    subst x
    cases hp : st.pending with
    | cons p ps =>
      rw [stepStrand_pending hend hs hcomp hexh hp] at hss
      exact CallStack.pending reach (st := { st with steps := st.steps + 1, pending := ps })
        hb hsts hid hid hd hm hf hss
    | nil =>
      rw [stepStrand_row hend hs hcomp hexh hp hm] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfs : st.frames with
      | nil => simp [hfs] at hss
      | cons f fs =>
        have hrun : RunningFrame R.code R.env m s st f := ⟨hrm, hend, hs, hp, hm, fs, hfs⟩
        obtain ⟨fn, j, hn, hz⟩ := realizes_at hreal hrun
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfs, hex] at hss
        | ok store evs ctl =>
          rw [hex] at hz
          obtain ⟨c, a, node, hat, ha, hl⟩ := stepRealizes_ok hz
          have hlt := hf.lt f (by simp [hfs])
          rw [hfs] at hb hf
          have hnc := nodeChecked hseq hreal hat
          have hpost := StoreBelow.row _ _ hb hex (hb.refs.row hlt hf.cuts hnc.1 hnc.2 ha hl)
          simp only [stepActs, Bool.and_eq_true] at ha
          have hgo := continuesIn hreal.2.2.2.1 hat (stepRealizes_realizable hseq hz) ha.2
          simp only [hfs, hex] at hss
          obtain ⟨hst, hor, hstr⟩ := afterRow_state m st.id store evs
          have hc : (m.afterRow st.id store evs).counts [] = m.counts [] := by
            simp only [Machine.counts, hor]
          refine CallStack.control (m := m.afterRow st.id store evs)
            (st := { st with frames := f :: fs, steps := st.steps + 1 })
            ?_ (hstr.trans hsts) hid hd hm hfs hid hd hm ?_ hrun hex hn hgo ?_ ?_ hss
          · rw [hc, hst]
            exact hpost
          · rw [hc, hst]
            refine hf.keep fun g hg => .row reach hrun hex fun eq => ?_
            have older := hf
            rw [StackBelow] at older
            have lt := older.2.2.2.lt g hg
            rw [eq] at lt
            exact Nat.lt_irrefl _ lt
          · rintro entry args dests resume rfl
            rw [hc]
            exact hpost.refs.call hlt ha.2 (stepLeaves_parts hl).callArgsMatch
          · rintro entry args dests resume rfl
            rw [hst]
            exact .calls reach hrun hex

end

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

theorem Realized.Reached.stack (h : R.Reached m) (hseq : R.prog.sequential = true)
    (hs : m.strand? s = some st) :
    StoreBelow (m.counts []).acts m.store (frameCuts st.frames) ∧ st.id = [] ∧ st.redirect = [] ∧
      StackBelow R m.store (m.counts []).acts st.frames := by
  obtain ⟨x, hb, hx, hi, hd, _, hf⟩ := reached_callStack (R := R) hseq h
  rw [RunShape.strand_eq hx hs]
  exact ⟨hb, hi, hd, hf⟩

omit [DecidableEq Ty] in
/-- The frames of a stack have distinct activations, so a frame is the
first of the stack with its own. -/
private theorem StackBelow.find : ∀ {now : Store} {n : Nat} {frames : List (Frame P)}, StackBelow R now n frames →
    ∀ g ∈ frames, frames.find? (·.act == g.act) = some g
  | _, _, [], _, g, hg => by cases hg
  | _, _, x :: xs, stack, g, hg => by
    rw [StackBelow] at stack
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · have lt := StackBelow.lt stack.2.2.2 g hg
      have ne : (x.act == g.act) = false := by
        apply Bool.eq_false_iff.mpr
        intro eq
        rw [beq_iff_eq.mp eq] at lt
        exact Nat.lt_irrefl _ lt
      simp only [List.find?_cons, ne]
      exact StackBelow.find stack.2.2.2 g hg

/-- The root frame runs the program's entry, which takes no parameter, so
its row has no entry and it writes nothing through a reference. -/
private theorem StackBelow.bottomWrites {now : Store} {n : Nat} {above : Frame P} (h : R.Reached m)
    (stack : StackBelow R now n [above]) {fa ja : Nat} {ba : Body Ty}
    (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some ba) :
    writeEntryPlaces m.store ba above.act = [] := by
  rw [StackBelow] at stack
  obtain ⟨_, _, saved, _⟩ := stack
  obtain ⟨_, entry⟩ := saved
  rw [point] at entry
  have zero : fa = 0 := by simpa using entry
  subst zero
  have params : ba.params = [] := by
    have hp : entryTakesNothing R.prog = true := h.1.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [entryTakesNothing, body] using hp
  have rows : rowsOnRefParams R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1.2.1).2).1
  unfold writeEntryPlaces
  apply List.flatMap_eq_nil_iff.mpr
  intro e he
  obtain ⟨t, ht⟩ := rowParameter rows (List.mem_of_getElem? body) he
  rw [params] at ht
  cases ht

omit [DecidableEq Ty] in
/-- The declared type of a binding of a stack's frame is its own
function's declaration, an owned one. -/
private theorem rootTy_owner {now : Store} {frames : List (Frame P)} {n : Nat} {store : Store}
    (whole : StackBelow R now n frames) {g : Frame P} (hg : g ∈ frames) {fn k : Nat} {b : Body Ty}
    (point : R.nodeOf g.point = some (fn, k)) (body : R.prog[fn]? = some b) {y : String} {t : Ty}
    (hr : R.rootTy frames store (.binding g.act y) = some t) : b.decl? y = some (t, .own) := by
  have find := StackBelow.find whole g hg
  cases hdecl : b.decl? y with
  | none => simp [Realized.rootTy, stackRootTy, find, point, body, hdecl] at hr
  | some pair =>
    obtain ⟨t', mode⟩ := pair
    cases mode with
    | ref => simp [Realized.rootTy, stackRootTy, find, point, body, hdecl] at hr
    | own =>
      simp [Realized.rootTy, stackRootTy, find, point, body, hdecl] at hr
      rw [hr]

omit [Code C P] [DecidableEq Ty] in
theorem overlaps_of_covers {a b c : Place} (ha : a.covers c = true) (hb : b.covers c = true) :
    a.overlaps b = true := by
  obtain ⟨ra, pa⟩ := ov_covers_iff.mp ha
  obtain ⟨rb, pb⟩ := ov_covers_iff.mp hb
  unfold Place.overlaps
  rcases ov_prefix_total _ _ _ pa pb with ab | ba
  · simp [ov_covers_iff.mpr ⟨rb.symm.trans ra, ab⟩]
  · simp [ov_covers_iff.mpr ⟨ra.symm.trans rb, ba⟩]

omit [Code C P] [DecidableEq Ty] in
/-- Under a whole binding, an exemption is the path of a hole on its root,
so none is a prefix of the path of a place that no hole covers. -/
private theorem exempt_not_prefix {r c : Place} {holes : List Place}
    (hr : r.path = []) (same : c.root = r.root) (clear : ∀ d ∈ holes, d.covers c = false) :
    ∀ p ∈ exemptUnder r holes, ¬ p <+: c.path := by
  intro p mem pre
  obtain ⟨d, hd, eq⟩ := List.mem_filterMap.mp mem
  by_cases cov : r.covers d = true
  · simp only [cov, ↓reduceIte, Option.some.injEq, hr, List.length_nil, List.drop_zero] at eq
    subst eq
    have hit : d.covers c = true :=
      ov_covers_iff.mpr ⟨same.trans (ov_covers_iff.mp cov).1.symm, pre⟩
    rw [clear d hd] at hit
    cases hit
  · simp only [cov, Bool.false_eq_true, ↓reduceIte] at eq
    split at eq
    · rename_i dc
      exfalso
      apply cov
      obtain ⟨root, _⟩ := ov_covers_iff.mp dc
      exact ov_covers_iff.mpr ⟨root.symm, by rw [hr]; exact ⟨_, rfl⟩⟩
    · cases eq

omit [Code C P] [DecidableEq Ty] in
private theorem binding_below {base : Place} {a : ActId} {x : String} (root : base.root = .binding a x)
    (l : Path) : (Place.binding a x).below (base.path ++ l) = base.below l := by
  obtain ⟨r, p⟩ := base
  change r = _ at root
  subst root
  simp [Place.below, Place.binding]

omit [Code C P] [DecidableEq Ty] in
private theorem binding_below_self {base : Place} {a : ActId} {x : String}
    (root : base.root = .binding a x) : (Place.binding a x).below base.path = base := by
  obtain ⟨r, p⟩ := base
  change r = _ at root
  subst root
  simp [Place.below, Place.binding]

omit [Code C P] [DecidableEq Ty] in
/-- Only a slot of a storage needs a membership proof. -/
private theorem slotFilled_of_storage {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {d : Place}
    (member : ∀ base j u, d = base.below [Layout.slots, j] → RowEdit.storageAt tc s rt base = some u →
      slotFilled tc s rt d = true) :
    slotFilled tc s rt d = true := by
  cases path : d.path.reverse with
  | nil => simp [slotFilled, path]
  | cons j rest =>
    cases rest with
    | nil => simp [slotFilled, path]
    | cons k tail =>
      by_cases eq : k = Layout.slots
      · subst k
        let base : Place := ⟨d.root, tail.reverse⟩
        cases storage : RowEdit.storageAt tc s rt base with
        | none =>
          simp only [base] at storage
          simp [slotFilled, path, storage]
        | some u =>
          have shape : d = base.below [Layout.slots, j] := by
            have rev := congrArg List.reverse path
            simp at rev
            exact congrArg (fun xs => (⟨d.root, xs⟩ : Place)) rev
          exact member base j u shape storage
      · simp [slotFilled, path, eq]

omit [Code C P] [DecidableEq Ty] in
/-- An entry binding's selection is the selection its parameter's root
reads. -/
private theorem entrySel (s : Store) (act : ActId) (x : String) :
    (s.root? (.binding act (entryName x))).bind Held.sel? = rootSel s act (.refParam x) := by
  simp only [rootSel]
  cases s.root? (.binding act (entryName x)) with
  | none => rfl
  | some h => cases h <;> rfl

omit [Code C P] [DecidableEq Ty] in
theorem heldRowPlaces_same {s t : Store} {act : ActId} (path : RowPath)
    (same : rootSel s act (.refParam path.param) = rootSel t act (.refParam path.param)) :
    heldRowPlaces path (s.root? (.binding act (entryName path.param))) =
      heldRowPlaces path (t.root? (.binding act (entryName path.param))) := by
  simp only [heldRowPlaces, entrySel, same]

omit [Code C P] [DecidableEq Ty] in
theorem heldTargets_of_rootSel {s : Store} {act : ActId} {n : String} {x : Sel}
    (h : rootSel s act (.refParam n) = some x) :
    heldTargets s (.binding act (entryName n)) = x.places := by
  unfold heldTargets
  simp only [rootSel] at h
  cases hr : s.root? (.binding act (entryName n)) with
  | none => simp [hr] at h
  | some v =>
    rw [hr] at h
    cases v with
    | owned => simp at h
    | ref q =>
      simp only [Option.some.injEq] at h
      subst h
      rfl
    | range b es =>
      simp only [Option.some.injEq] at h
      subst h
      rfl

omit [Code C P] [DecidableEq Ty] in
private theorem present_of_holdsFit {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    (h : holdsFitExcept tc s t q [] = true) : (s.get? q).isSome = true := by
  simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
    show ([] : List Path).contains [] = false from rfl, Bool.false_or] at h
  split at h
  · rename_i v hv
    simp [hv]
  · cases h

omit [Code C P] [DecidableEq Ty] in
private theorem present_of_selFits {tc : TypeCells Ty} {s : Store} {t : Ty} {x : Sel} {q : Place}
    (h : selFitsExcept tc s [] t (some x) = true) (mem : q ∈ x.places) : (s.get? q).isSome = true := by
  cases x with
  | one y =>
    simp only [Sel.places, List.mem_singleton] at mem
    subst mem
    exact present_of_holdsFit h
  | elems b es =>
    simp only [selFitsExcept] at h
    split at h
    · exact present_of_holdsFit (List.all_eq_true.mp h q (by simpa [Sel.places] using mem))
    · cases h

/-- A slot under a place that a frame above the waiting frames writes is in
its storage's window wherever it holds a value. Down the waiting frames from
the writer, each frame either holds the written place in a live binding of
its own activation or covers it by a place it writes itself (`coverHeld`),
and keeps it apart from the results the frame above it saves
(`apartFromDest`), but at a whole local primitive binding, which holds no
slot. The root frame writes nothing (`StackBelow.bottomWrites`), so the walk
ends at the frame that owns the slot's storage. Its live binding fits but at
the results the frames above it save, none of which covers the slot, so its
window counts the slot filled (`slotOfFit`). -/
private theorem ownerSlot (h : R.Reached m) {now : Store} {frames : List (Frame P)} {n : Nat}
    {base : Place} {j : Nat} {u : Ty} {act : ActId} {y : String}
    (whole : StackBelow R now n frames) (root : base.root = .binding act y)
    (storage : RowEdit.storageAt R.tc m.store (R.rootTy frames m.store) base = some u)
    (value : (m.store.get? (base.below [Layout.slots, j])).isSome = true) :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat),
      (∀ g ∈ callers, g ∈ frames) →
      R.SuspendedAgree m frames holes above callers → StackBelow R now k (above :: callers) →
      (∀ d ∈ holes, d.covers (base.below [Layout.slots, j]) = false) →
      ∀ fa ja ba, R.nodeOf above.point = some (fa, ja) → R.prog[fa]? = some ba →
      ∀ q ∈ writeEntryPlaces m.store ba above.act, q.covers (base.below [Layout.slots, j]) = true →
      slotFilled R.tc m.store (R.rootTy frames m.store) (base.below [Layout.slots, j]) = true := by
  intro callers
  induction callers with
  | nil =>
    intro holes above k _ _ stack _ fa ja ba point body q hq _
    rw [StackBelow.bottomWrites h stack point body] at hq
    cases hq
  | cons g rest ih =>
    intro holes above k sub agree stack clear fa ja ba point body q hq cover
    obtain ⟨frame, waits, _, tail⟩ := agree
    obtain ⟨fn, r, fa', ja', gpoint, apoint, held⟩ := waits
    rw [point] at apoint
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj apoint)
    have qroot : q.root = .binding act y := (ov_covers_iff.mp cover).1.symm.trans root
    cases gb : R.prog[fn]? with
    | none => simp [waitsHeld, gb, body] at held
    | some bg =>
      simp only [waitsHeld, gb, body, Bool.and_eq_true] at held
      obtain ⟨_, allows⟩ := held
      split at allows
      · rename_i a ha
        have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allows).1 q hq
        simp only [WaitingView.allows, Bool.and_eq_true] at hv
        obtain ⟨⟨coverH, liveH⟩, apartH⟩ := hv
        have destsClear (notPrim : ∀ t, bg.decl? y = some (t, .own) → act = g.act → R.tc.primitive t = false) :
            ∀ d ∈ above.dests, d.covers (base.below [Layout.slots, j]) = false := by
          intro d hd
          cases dc : d.covers (base.below [Layout.slots, j]) with
          | false => rfl
          | true =>
            exfalso
            have droot : d.root = .binding act y := (ov_covers_iff.mp dc).1.symm.trans root
            have prot : d ∈ protectedDest R.tc bg g.act above.dests := by
              refine List.mem_filter.mpr ⟨hd, ?_⟩
              obtain ⟨dr, dp⟩ := d
              change dr = _ at droot
              subst droot
              cases dp with
              | cons i rest => simp
              | nil =>
                cases hdecl : bg.decl? y with
                | none => simp [hdecl]
                | some pair =>
                  obtain ⟨t, mode⟩ := pair
                  cases mode with
                  | ref => simp [hdecl]
                  | own =>
                    by_cases same : act = g.act
                    · simp [hdecl, notPrim t hdecl same]
                    · simp [hdecl, same]
            have apart := List.all_eq_true.mp apartH d prot
            simp [overlaps_of_covers dc cover] at apart
        by_cases owner : act = g.act
        · subst owner
          obtain ⟨addr, outer, _, _⟩ := RowEdit.storage_facts storage
          obtain ⟨t0, ht0, route0⟩ := Option.bind_eq_some_iff.mp addr
          rw [root] at ht0
          have decl := rootTy_owner whole (sub g List.mem_cons_self) gpoint gb ht0
          have tprim : R.tc.primitive t0 = false := by
            cases hp : R.tc.primitive t0
            · rfl
            · have nil := RowEdit.primitive_leaf hp route0
              rw [nil] at route0
              have eq : t0 = u := Option.some.inj route0
              subst eq
              rw [(Bool.or_eq_false_iff.mp outer).1] at hp
              cases hp
          have live : y ∈ a.live := by simpa [liveHeld, qroot] using liveH
          obtain ⟨fn', j', b', a', gpoint', gbody, gstate, agrees⟩ := frame
          rw [gpoint] at gpoint'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj gpoint')
          rw [gb] at gbody
          obtain rfl := Option.some.inj gbody
          have same : a' = a := by
            have ins := Realized.ins_of_stateAt gb gstate
            rw [ins] at ha
            exact Option.some.inj ha
          subst same
          simp only [frameAgrees, fitsIn, liveFit, Bool.and_eq_true, List.all_eq_true] at agrees
          have fitY := agrees.1.1.1.1.1 y live
          rw [decl] at fitY
          have allClear : ∀ d ∈ holes ++ above.dests, d.covers (base.below [Layout.slots, j]) = false := by
            intro d hd
            rcases List.mem_append.mp hd with hd | hd
            · exact clear d hd
            · exact destsClear (fun t hdecl _ => by
                rw [decl] at hdecl
                cases hdecl
                exact tprim) d hd
          have free := exempt_not_prefix (r := Place.binding g.act y) (c := base.below [Layout.slots, j])
            rfl root allClear
          have top : (exemptUnder (Place.binding g.act y) (holes ++ above.dests)).contains [] = false :=
            Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) ⟨_, rfl⟩
          simp only [holdsFitExcept, top, Bool.false_or] at fitY
          split at fitY
          · rename_i v hv
            have read : (v.at? (base.path ++ [Layout.slots, j])).isSome = true := by
              have eq := CallFill.below hv (base.path ++ [Layout.slots, j])
              rw [binding_below root] at eq
              rw [eq] at value
              simpa using value
            have start : RowEdit.addressTy R.tc m.store (R.rootTy frames m.store) (Place.binding g.act y) =
                some t0 := by
              simp [RowEdit.addressTy, Place.binding, ht0, RowEdit.route]
            have walk : RowEdit.route R.tc m.store (Place.binding g.act y) t0 base.path = some u := by
              rw [root] at route0
              exact route0
            have result := slotOfFit (tc := R.tc) (store := m.store) (rt := R.rootTy frames m.store)
              base.path hv fitY free start walk (by rw [binding_below_self root]; exact storage) read
            rw [binding_below root] at result
            exact result
          · cases fitY
        · have lower : ∃ q' ∈ writeEntryPlaces m.store bg g.act, q'.covers q = true := by
            have ne : (act == g.act) = false := by simpa using owner
            simp only [coverHeld, qroot, ne, Bool.false_or] at coverH
            exact List.any_eq_true.mp coverH
          obtain ⟨q', hq', cq⟩ := lower
          rw [StackBelow] at stack
          refine ih (holes ++ above.dests) g above.act.2 (fun x hx => sub x (List.mem_cons_of_mem _ hx))
            tail stack.2.2.2 ?_ fn r bg gpoint gb q' hq' (ov_covers_trans cq cover)
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact clear d hd
          · exact destsClear (fun _ _ same => (owner same).elim) d hd
      · cases allows

/-- No frame of a reached stack writes a place rooted at a named constant:
down the waiting frames, such a write would be covered by a write of the
frame below (`coverHeld`), and the root frame writes nothing
(`StackBelow.bottomWrites`) [CONST-2]. -/
theorem writesNotConstant (h : R.Reached m) {now : Store} {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat),
      R.SuspendedAgree m frames holes above callers → StackBelow R now k (above :: callers) →
      ∀ fa ja ba, R.nodeOf above.point = some (fa, ja) → R.prog[fa]? = some ba →
      ∀ q ∈ writeEntryPlaces m.store ba above.act, ∀ c, q.root ≠ .constant c := by
  intro callers
  induction callers with
  | nil =>
    intro holes above k _ stack fa ja ba point body q hq
    rw [StackBelow.bottomWrites h stack point body] at hq
    cases hq
  | cons g rest ih =>
    intro holes above k agree stack fa ja ba point body q hq c root
    obtain ⟨_, waits, _, tail⟩ := agree
    obtain ⟨fn, r, fa', ja', gpoint, apoint, held⟩ := waits
    rw [point] at apoint
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj apoint)
    cases gb : R.prog[fn]? with
    | none => simp [waitsHeld, gb, body] at held
    | some bg =>
      simp only [waitsHeld, gb, body, Bool.and_eq_true] at held
      obtain ⟨_, allows⟩ := held
      split at allows
      · have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allows).1 q hq
        simp only [WaitingView.allows, coverHeld, root, Bool.false_or, Bool.and_eq_true] at hv
        obtain ⟨q', hq', cq⟩ := List.any_eq_true.mp hv.1.1
        rw [StackBelow] at stack
        exact ih (holes ++ above.dests) g above.act.2 tail stack.2.2.2 fn r bg gpoint gb q' hq' c
          ((ov_covers_iff.mp cq).1.symm.trans root)
      · cases allows

/-- A slot outside the running frame's activation, under a place its row
writes and holding a value where the row starts, is in its storage's window
there: the waiting frame that owns its storage keeps it (`ownerSlot`). -/
theorem RowContext.entrySlot (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
    (all : d.R.AllAgree d.m) {t z : Place} {act : ActId} {y : String}
    (root : t.root = .binding act y) (value : (d.m.store.get? t).isSome = true)
    (write : z ∈ writeEntryPlaces d.m.store d.b d.f.act) (cover : z.covers t = true) :
    slotFilled d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) t = true := by
  apply slotFilled_of_storage
  intro base j u shape storage
  subst shape
  obtain ⟨_, ended, found, _, _, callers, frames⟩ := d.running
  obtain ⟨_, _, _, stack⟩ := d.reached.stack seq found
  have agree := all.2 ended d.strand d.st found
  rw [frames] at agree stack storage ⊢
  obtain ⟨_, suspended⟩ := agree
  exact ownerSlot (base := base) (j := j) d.reached stack root storage value callers [] d.f _
    (fun g hg => List.mem_cons_of_mem _ hg) suspended stack (fun _ hd => by cases hd)
    d.fn d.j d.b d.point d.body z write cover

/-- A reached entry target holds a value where the row starts: the frame
agrees there with no place exempt (`entryTargetsFit`). -/
theorem RowContext.entryValue (d : RowContext C P Ty) {name : String} {t : Ty} {E : Place}
    (param : (name, t, BindMode.ref) ∈ d.b.params) (inRow : d.b.inRow name = true)
    (target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName name))) :
    (d.m.store.get? E).isSome = true := by
  have ag := d.agrees
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at ag
  have fit := List.all_eq_true.mp ag.1.1.1.1.2 _ param
  have own : (BindMode.ref == BindMode.own) = false := by decide
  simp only [own, inRow, Bool.not_true, Bool.false_or] at fit
  rw [← entrySel] at fit
  unfold heldTargets at target
  cases hr : d.m.store.root? (.binding d.f.act (entryName name)) with
  | none => simp [hr] at target
  | some v =>
    rw [hr] at target fit
    cases v with
    | owned => simp [Held.targets] at target
    | ref q => exact present_of_selFits fit (by simpa [Held.targets, Sel.places] using target)
    | range b es => exact present_of_selFits fit (by simpa [Held.targets, Sel.places] using target)

theorem Realized.StepFrom.rowBound {ctl : Control P}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs ctl) :
    let n := ((m.afterRow st.id store evs).counts f.origin).acts
    StoreBelow n store (frameCuts st.frames) ∧ ∀ g ∈ st.frames, g.act.2 < n := by
  obtain ⟨hb, _, _, hf⟩ := h.1.stack hseq h.2.2.1
  have hlt := hf.lt
  have older : ∀ k ∈ frameCuts st.frames, k ≤ f.act.2 := by
    rw [hs] at hf ⊢
    exact hf.cuts
  rw [hs, StackBelow] at hf
  unfold Realized.result at hr
  obtain ⟨_, _, _, hz⟩ := realizes_at h.1.1 (h.running hp hm hs)
  rw [hr] at hz
  obtain ⟨_, _, _, hat, hx, hl⟩ := stepRealizes_ok hz
  have hnc := nodeChecked hseq h.1.1 hat
  have hpost := StoreBelow.row _ _ hb hr (hb.refs.row hf.2.1 older hnc.1 hnc.2 hx hl)
  have ho := (afterRow_state m st.id store evs).2.1
  have hc : (m.afterRow st.id store evs).counts [] = m.counts [] := by
    simp only [Machine.counts, ho]
  rw [hf.1, hc]
  exact ⟨hpost, hlt⟩

/-- The number used by the call is fresh even after the row has run.
No current frame has it and no old binding can survive under it. -/
theorem Realized.StepFrom.callFresh {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    let a : ActId := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts)
    a ∉ store.acts ∧ (∀ x, store.root? (.binding a x) = none) ∧
      (∀ x v, (.binding a x, v) ∉ store.roots) ∧ (∀ g ∈ st.frames, g.act ≠ a) := by
  intro a
  obtain ⟨hpost, hlt⟩ := h.rowBound hseq hp hm hs hr
  have hn := Nat.lt_irrefl a.2
  refine ⟨fun ha => hn (hpost.active a ha), hpost.empty a (Nat.le_refl _), ?_, ?_⟩
  · intro x v hv
    exact hn (hpost.bindings _ hv)
  · intro g hg he
    have hlt' := hlt g hg
    rw [he] at hlt'
    exact hn hlt'

/-- The saved destination is the one passed by a real call of this
function, with this resume point. A return cannot redirect that place. The
references the caller's entry bindings hold are those its row started with. -/
theorem Realized.StepFrom.returnSite (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hs : st.frames = f :: g :: fs) :
    (∀ p, st.reached p = p) ∧ (∀ u ∈ g :: fs, u.act ≠ f.act) ∧
    ∃ prev sid caller site post events entry args,
      RunningFrame R.code R.env prev sid caller site ∧ site.act = g.act ∧
      R.result prev caller site = .ok post events (.call entry args f.dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = (R.nodeOf f.point).map Prod.fst ∧
      CallScope.EntriesFrom prev.store m.store g.act := by
  obtain ⟨_, _, hd, hf⟩ := h.1.stack hseq h.2.2.1
  rw [hs, StackBelow] at hf
  refine ⟨?_, ?_, hf.2.2.1⟩
  · intro p
    unfold Strand.reached Strand.reach
    split <;> simp [hd, Place.redirectBy]
  · intro u hu he
    have hlt := hf.2.2.2.lt u hu
    rw [he] at hlt
    exact Nat.lt_irrefl _ hlt

omit [Code C P] in
/-- Both ordinary calls and atomic updates end a node, save a successor
of that node and enter the function named by its last event. -/
theorem callEdge {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hn : b.nodes[j]? = some node)
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true) :
    ∃ k fa e ws, R.nodeOf resume = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) ∧
      R.nodeOf entry = some (fa, 0) ∧ node.evs.getLast? = some e ∧ e.callee = some (fa, ws) ∧
      args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [] := by
  let c := ctxAt R.tc (R.pr fn) b j
  have edge (hh : (match R.nodeOf resume with
      | some (i, k) => i == fn &&
        (((c.body.nodes[c.node]?).map fun n => n.succ.contains k || n.back == some k).getD false)
      | none => false) = true) :
      ∃ k, R.nodeOf resume = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
    cases hu : R.nodeOf resume with
    | none => simp [hu] at hh
    | some pair =>
      obtain ⟨i, k⟩ := pair
      simp [hu, c, ctxAt, hn] at hh
      exact ⟨k, by rw [hh.1], hh.2⟩
  unfold controlMatches at hc
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [Bool.and_eq_true] at hc
  have hh := hc.2
  split at hh
  · rename_i fa params ws d he
    simp only [Bool.and_eq_true] at hh
    obtain ⟨k, hk, hed⟩ := edge hh.2
    exact ⟨k, fa, _, ws, hk, hed, beq_iff_eq.mp hh.1.1.1, he, rfl, beq_iff_eq.mp hh.1.1.2⟩
  · rename_i p fa params ws he
    simp only [Bool.and_eq_true] at hh
    obtain ⟨k, hk, hed⟩ := edge hh.1.2
    exact ⟨k, fa, _, ws, hk, hed, beq_iff_eq.mp hh.1.1.1, he, rfl, beq_iff_eq.mp hh.1.1.2⟩
  · cases hh

/-- Recover the receiving place from the actual call of `fn`. In an
update the selection and its variant checks belong to the calling
row, even if a later write changes the store used to interpret the path. Each
reference an entry binding of the caller holds in `now` is the one it held
where that row started. -/
def Realized.ResultSite (R : Realized C P Ty) (now : Store) (g : Frame P) (fn : Nat) (d : Place) (t : Ty) : Prop :=
  ∃ (fi k next : Nat) (b : Body Ty) (node : Node Ty),
  ∃ prev sid caller site post events entry args,
    R.nodeOf g.point = some (fi, next) ∧ (next ∈ node.succ ∨ node.back = some next) ∧
    R.prog[fi]? = some b ∧
    b.nodes[k]? = some node ∧ RunningFrame R.code R.env prev sid caller site ∧
    R.nodeOf site.point = some (fi, k) ∧ site.act = g.act ∧
    R.result prev caller site = .ok post events (.call entry args [d] g.point) ∧
    CallScope.EntriesFrom prev.store now g.act ∧
    ((∃ as ws name, node.evs.getLast? = some (.call fn as ws (some name) false) ∧
        b.decl? name = some (t, .own) ∧ d = Place.binding g.act name) ∨
     (∃ p as ws, node.evs.getLast? = some (.update p fn as ws) ∧
        b.placeTy R.tc p = some t ∧ argumentLayoutTyped R.tc b p = true ∧
        variantsProved (fun q => q.holds R.tc (R.val prev site) post site.act) p = true ∧
        resolvePlace R.tc b (R.val prev site) post site.act p = some (.one d)))

/-- A saved destination requires a declared result of its type. -/
private theorem savedResult {fn j : Nat} {cb : Body Ty} {d : Place}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hs : st.frames = f :: g :: fs)
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some cb)
    (hd : f.dests = [d]) : ∃ t, cb.result = some t ∧ R.ResultSite m.store g fn d t := by
  obtain ⟨_, _, prev, sid, caller, site, post, events, entry, args, hrun, hact, hr, heq, kept⟩ :=
    h.returnSite hseq hs
  obtain ⟨fi, k, hsite, hz⟩ := realizes_at h.1.1 hrun
  unfold Realized.result at hr
  rw [hr] at hz
  rw [hd] at hr
  obtain ⟨c, a, node, hat, ha, hl⟩ := stepRealizes_ok hz
  obtain ⟨b, hbody, _, hnode, hctx⟩ := nodeAt?_some hat
  have ht := h.1.1.2.2.2.1
  have callee (i : Nat) (hi : (R.nodeOf entry == some (i, 0)) = true) : i = fn := by
    rw [beq_iff_eq.mp hi, hn] at heq
    exact Option.some.inj heq
  simp only [stepActs, Bool.and_eq_true] at ha
  have hc := ha.2
  have hedge := hc
  rw [hctx] at hedge
  obtain ⟨next, _, _, _, hresume, edge, _⟩ :=
    callEdge (R := R) (m := prev) (f := site) hnode hedge
  unfold controlMatches at hc
  generalize nodeReleases c a node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [Bool.and_eq_true] at hc
  have hh := hc.2
  split at hh
  · rename_i i eargs writes dest he
    simp only [Bool.and_eq_true] at hh
    have hi := callee i hh.1.1.1
    have hd' := beq_iff_eq.mp hh.1.2
    have hty := typed_last_event ht hbody hnode he
    cases dest with
    | none => simp [hd] at hd'
    | some name =>
      have hdest : d = Place.binding site.act name := by simpa [hd] using hd'
      rw [hi] at he hty
      cases hdecl : b.decl? name with
      | none => simp [evTyped, hb, hdecl] at hty
      | some decl =>
        obtain ⟨t, mode⟩ := decl
        cases mode with
        | ref => simp [evTyped, hb, hdecl] at hty
        | own =>
          cases hv : cb.result with
          | none => simp [evTyped, hb, hdecl, hv] at hty
          | some u =>
            simp only [evTyped, hb, hdecl, hv, Bool.and_eq_true] at hty
            have htu : t = u := beq_iff_eq.mp hty.2.1
            subst u
            refine ⟨t, rfl, fi, k, next, b, node, prev, sid, caller, site, post, events, entry, args,
              hresume, edge, hbody, hnode, hrun, hsite, hact, hr, kept, .inl ⟨eargs, writes, name, he, hdecl, ?_⟩⟩
            rw [hdest, hact]
  · rename_i p i eargs writes he
    simp only [Bool.and_eq_true] at hh
    have hi := callee i hh.1.1.1
    have hty := typed_last_event ht hbody hnode he
    cases hp : b.placeTy R.tc p with
    | none => simp [evTyped, hi, hb, hp] at hty
    | some t =>
      simp only [evTyped, hi, hb, hp, Bool.and_eq_true] at hty
      have hm := (stepLeaves_parts hl).callArgsMatch
      rw [hd] at hm
      obtain ⟨hvariant, d', hd', hsel⟩ := callArgsMatch_update he hm
      obtain rfl := (List.cons.inj hd').1
      rw [hctx] at hvariant hsel
      rw [hi] at he
      obtain ⟨⟨⟨hlayout, hresult⟩, _⟩, _⟩ := hty
      refine ⟨t, beq_iff_eq.mp hresult, fi, k, next, b, node, prev, sid, caller, site, post, events,
        entry, args, hresume, edge, hbody, hnode, hrun, hsite, hact, hr, kept,
        .inr ⟨p, eargs, writes, he, hp, hlayout, hvariant, hsel⟩⟩
  · cases hh

omit [Code C P] [DecidableEq Ty] in
private theorem toList_short (o : Option Place) : o.toList = [] ∨ ∃ d, o.toList = [d] := by
  cases o
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- A call saves at most one result destination: a call's binding or an
update's one place. -/
theorem savedDests (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hs : st.frames = f :: g :: fs) : f.dests = [] ∨ ∃ d, f.dests = [d] := by
  obtain ⟨_, _, prev, sid, caller, site, post, events, entry, args, hrun, _, hr, _⟩ :=
    h.returnSite hseq hs
  obtain ⟨fi, k, _, hz⟩ := realizes_at h.1.1 hrun
  unfold Realized.result at hr
  rw [hr] at hz
  obtain ⟨c, a, node, _, ha, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at ha
  have hc := ha.2
  unfold controlMatches at hc
  generalize nodeReleases c a node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [Bool.and_eq_true] at hc
  have hh := hc.2
  split at hh
  · simp only [Bool.and_eq_true] at hh
    rw [beq_iff_eq.mp hh.1.2]
    exact toList_short _
  · simp only [Bool.and_eq_true] at hh
    have hq := hh.2
    split at hq
    · exact .inr ⟨_, by assumption⟩
    · cases hq
  · cases hh

/-- A successful return to a destination has a value to write, of the
type promised at the call. -/
theorem Realized.StepFrom.received {fn j : Nat} {cb : Body Ty} {d : Place} {r : List Owned}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: g :: fs) (hr : R.result m st f = .ok store evs (.ret r))
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some cb) (hd : f.dests = [d]) :
    ∃ t v, cb.result = some t ∧ r = [v] ∧ fitsTy R.tc t v = true ∧ R.ResultSite m.store g fn d t := by
  obtain ⟨t, ht, hsite⟩ := savedResult h hseq hs hn hb hd
  obtain ⟨v, hv, hfit⟩ := h.returnValue hp hm hs hr hn hb ht
  exact ⟨t, v, ht, hv, hfit, hsite⟩

end

end Kernel
