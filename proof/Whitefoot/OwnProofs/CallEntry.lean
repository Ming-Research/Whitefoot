module

public import Whitefoot.OwnProofs.EntryAnchors
public import Whitefoot.OwnProofs.Interface
public import Whitefoot.OwnProofs.Cover
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OwnProofs.LiveTargets
public import Whitefoot.OwnProofs.NodeAcceptance
public import Whitefoot.OwnProofs.OccupiedReleases
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.RowEntriesTyped
public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.OwnProofs.CallAccess
public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.OwnProofs.CallPosition
public import Whitefoot.OwnProofs.CallReplay
public import Whitefoot.OwnProofs.CallProjection
public import Whitefoot.OwnProofs.RowPrefixBindings
public import Whitefoot.OwnProofs.RowPrefixReferences
public import Whitefoot.OwnProofs.RowPrefixWindows
public import Whitefoot.OwnProofs.RowPrefixes
public import Whitefoot.OwnProofs.SlotOfFit
public import Whitefoot.OwnProofs.StartStore
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.Store
public import Whitefoot.OwnProofs.StructuralRow
public import Whitefoot.RelProofs
public import Whitefoot.OwnProofs.RowHeldFit

/-!
# Part L4, block F, part 3 (#930): the bindings a call makes

What a new activation holds: the names and values bound on entry, what each
reference argument selects, and the cover of the callee's writes by its
caller's row. The last section takes a row's step apart into its events and
its control.
-/

@[expose] public section


namespace Kernel

open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)

variable {C P Ty : Type}

/-- A call compares the substituted paths at its running frame. The
node's answers already hold there, with no premise about races. -/
theorem SeqRun.StepFrom.disjoint [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    {fn j : Nat} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hn : R.nodeOf f.point = some (fn, j))
    (p q : RPlace Ty) (hj : judge R.tc (R.pr fn j) p q = .disjoint)
    (hbp : boundsHold R.tc (R.val m f) m.store f.act p = true)
    (hbq : boundsHold R.tc (R.val m f) m.store f.act q = true)
    (hsp : shapedAlong R.tc (R.val m f) m.store f.act p = true)
    (hsq : shapedAlong R.tc (R.val m f) m.store f.act q = true) :
    ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a.clashes b = false := by
  obtain ⟨⟨hreal, hprov, hreach, _⟩, hagree, hst, hstep, _⟩ := h
  obtain ⟨_, _, hnext⟩ := stepBy_next hstep
  have hend := (stepStrand_next_shape hnext).1
  have hrun : R.Running m s st f := ⟨⟨hreach, hreach.still hstep hst hp hm hs⟩, hend, hst, hp, hm, rest, hs⟩
  have hstack := hagree.2 hend s st hst
  rw [Strand.awaited_run hm, hs] at hstack
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := hstack.1
  simp only [frameAgrees, Bool.and_eq_true] at hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcells⟩ := hreal
  exact ov_disjoint hcells (hprov.answers s st f fn j hrun hn _ (KeyVals.refl _)) hf.1.2.2 p q hj hbp hbq hsp hsq

/-! ## The names and values bound on entry -/

/-- The call binds each parameter and each saved entry copy once. -/
theorem boundNames_nodup [DecidableEq Ty] {prog : OwnProgram Ty} {b : Body Ty}
    (h : namesFormed prog = true) (hb : b ∈ prog) : b.boundNames.Nodup := by
  unfold namesFormed at h
  have hbody := List.all_eq_true.mp h b hb
  rw [Bool.and_eq_true] at hbody
  exact of_decide_eq_true hbody.1

private theorem fold_bind_other (act : ActId) (r : Root) (args : List (String × Held)) (s : Store)
    (h : ∀ x ∈ args.map Prod.fst, r ≠ .binding act x) :
    (args.foldl (fun st a => st.setRoot (.binding act a.1) (some a.2)) s).root? r = s.root? r := by
  induction args generalizing s with
  | nil => rfl
  | cons a args ih =>
    rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact Store.root?_setRoot_other _ _ (h a.1 List.mem_cons_self)

/-- Binding the arguments preserves every root outside the new activation. -/
theorem bindArgs_other (s : Store) (act : ActId) (args : List (String × Held)) (r : Root)
    (h : ∀ x, r ≠ .binding act x) : (bindArgs s act args).root? r = s.root? r := by
  exact fold_bind_other act r args (s.beginActivation act) (fun x _ => h x)

/-- Binding the arguments leaves every other name of the new activation as it
was. -/
theorem bindArgs_unnamed (s : Store) (act : ActId) (args : List (String × Held)) {x : String}
    (h : x ∉ args.map Prod.fst) : (bindArgs s act args).root? (.binding act x) = s.root? (.binding act x) :=
  fold_bind_other act _ args (s.beginActivation act) fun y hy eq => by
    cases eq
    exact h hy

/-- The fold that binds a parameter or entry copy leaves its own argument
there, since no later binding has the same name. -/
theorem bindArgs_lookup (s : Store) (act : ActId) (args : List (String × Held)) {x : String} {v : Held}
    (hd : (args.map Prod.fst).Nodup) (hv : (x, v) ∈ args) :
    (bindArgs s act args).root? (.binding act x) = some v := by
  change (args.foldl (fun st a => st.setRoot (.binding act a.1) (some a.2))
    (s.beginActivation act)).root? (.binding act x) = some v
  generalize s.beginActivation act = store
  induction args generalizing store with
  | nil => cases hv
  | cons a args ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with he | hm
    · subst a
      rw [fold_bind_other]
      · exact Store.root?_setRoot_self _ _ _
      · intro y hy hxy
        cases hxy
        exact hd.1 hy
    · exact ih hd.2 hm _

theorem matching_refs (vs ws : List Held) (hl : vs.length = ws.length)
    (hm : (vs.zip ws).all (fun (v, w) => v.sameRef w) = true) :
    vs = ws ∧ ∀ v ∈ vs, v.targets.isSome = true := by
  induction vs generalizing ws with
  | nil => cases ws <;> simp_all
  | cons v vs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hm
      obtain ⟨rfl, hv⟩ := Held.sameRef_eq hm.1
      obtain ⟨rfl, hs⟩ := ih ws (Nat.succ.inj hl) hm.2
      exact ⟨rfl, fun x hx => (List.mem_cons.mp hx).elim (fun he => he.symm ▸ hv) (hs x)⟩

private theorem split_names (args : List (String × Held)) (xs ys : List String)
    (h : args.map Prod.fst = xs ++ ys) :
    (args.take xs.length).map Prod.fst = xs ∧ (args.drop xs.length).map Prod.fst = ys := by
  induction xs generalizing args with
  | nil => simpa using h
  | cons x xs ih =>
    cases args with
    | nil => simp at h
    | cons a args =>
      simp at h
      obtain ⟨hf, hb⟩ := ih args h.2
      simp [hf, hb, h.1]

private theorem paired_refs (ps : List (String × Ty × BindMode)) (front back : List (String × Held))
    (hf : front.map Prod.fst = ps.map Prod.fst)
    (hb : back.map Prod.fst = (ps.filter (·.2.2 == .ref)).map fun p => entryName p.1)
    (he : back.map Prod.snd = (ps.zip front).filterMap fun (p, (_, h)) =>
      if p.2.2 == .ref then some h else none)
    (hv : ∀ v ∈ back.map Prod.snd, v.targets.isSome = true)
    {x : String} {t : Ty} (hp : (x, t, BindMode.ref) ∈ ps) :
    ∃ v : Held, (x, v) ∈ front ∧ (entryName x, v) ∈ back ∧ v.targets.isSome = true := by
  induction ps generalizing front back with
  | nil => cases hp
  | cons p ps ih =>
    obtain ⟨y, u, mode⟩ := p
    cases front with
    | nil => simp at hf
    | cons a front =>
      obtain ⟨z, v⟩ := a
      simp at hf
      obtain ⟨rfl, hf⟩ := hf
      cases mode with
      | own =>
        simp at hp hb he
        obtain ⟨w, hw, hw', hr⟩ := ih front back hf hb (by simpa using he) hv hp
        exact ⟨w, List.mem_cons_of_mem _ hw, hw', hr⟩
      | ref =>
        cases back with
        | nil => simp at hb
        | cons a back =>
          obtain ⟨n, w⟩ := a
          simp at hb he
          obtain ⟨rfl, hb⟩ := hb
          obtain ⟨rfl, he⟩ := he
          rw [List.map_cons] at hv
          rcases List.mem_cons.mp hp with h | h
          · cases h
            exact ⟨_, List.mem_cons_self, List.mem_cons_self, hv _ List.mem_cons_self⟩
          · obtain ⟨v', hw, hw', hr⟩ := ih front back hf hb (by simpa using he)
              (fun u hu => hv u (List.mem_cons_of_mem _ hu)) h
            exact ⟨v', List.mem_cons_of_mem _ hw, List.mem_cons_of_mem _ hw', hr⟩

/-- The second part of the argument list contains the very same
references as the first, in reference-parameter order. -/
theorem entry_pair {b : Body Ty} {args : List (String × Held)} {x : String} {t : Ty}
    (hn : args.map Prod.fst = b.boundNames) (hm : entriesPaired b args = true)
    (hp : (x, t, BindMode.ref) ∈ b.params) :
    ∃ v : Held, (x, v) ∈ args ∧ (entryName x, v) ∈ args ∧ v.targets.isSome = true := by
  unfold Body.boundNames at hn
  have hs := split_names args _ _ hn
  rw [List.length_map] at hs
  simp only [entriesPaired, Bool.and_eq_true] at hm
  obtain ⟨he, hv⟩ := matching_refs _ _ (beq_iff_eq.mp hm.1) hm.2
  obtain ⟨v, hf, hb, hr⟩ := paired_refs _ _ _ hs.1 hs.2 he hv hp
  refine ⟨v, ?_, ?_, hr⟩
  · rw [← List.take_append_drop b.params.length args]
    exact List.mem_append_left _ hf
  · rw [← List.take_append_drop b.params.length args]
    exact List.mem_append_right _ hb

/-! ## The history of references across a control -/

private theorem refValid_bind (h : History) (s o : StrandId) (r x : Root)
    (ts : List Place) (base : RefSupport) (hv : refValid h r = true ∨ x = r) :
    refValid (h.push ⟨s, .refBind x ts base, o, false⟩) r = true := by
  by_cases hx : x = r
  · subst x
    simp only [refValid, refValidWith, Creation.last_push, beq_self_eq_true, ↓reduceIte,
      Array.size_push, List.all_eq_true]
    intro k hk
    obtain ⟨hk, hi⟩ := List.mem_filter.mp hk
    have hlt := List.mem_range.mp hk
    have hgt := of_decide_eq_true hi
    omega
  · have valid := hv.resolve_right hx
    cases hb : lastBind h r with
    | none => simp [refValid, refValidWith, hb] at valid
    | some b =>
      obtain ⟨i, ps, start⟩ := b
      exact Creation.valid_push hb valid ⟨s, .refBind x ts base, o, false⟩ (by simp [Creation.last_push, hx])
        (by intro ev he; cases he)

theorem history_cons (h : History) (e : Event) (es : List Event) :
    h ++ (e :: es).toArray = h.push e ++ es.toArray := by
  simp

/-- Entry records every reference argument, including empty ranges.
Each binding also preserves every reference already valid. -/
theorem bindEvents_valid (m : Machine P) (s : StrandId) (act : ActId)
    (args : List (String × Held)) (r : Root) (hr : m.record = true)
    (hv : refValid m.trace r = true ∨
      ∃ (x : String) (v : Held) (ts : List Place), (x, v) ∈ args ∧ v.targets = some ts ∧ r = .binding act x) :
    refValid (m.emit s (bindEvents act args)).trace r = true := by
  simp only [Machine.emit, hr, ↓reduceIte]
  generalize m.trace = h at hv ⊢
  induction args generalizing h with
  | nil => simpa [bindEvents] using hv.resolve_right (by simp)
  | cons a args ih =>
    obtain ⟨x, v⟩ := a
    cases ht : v.targets with
    | none =>
      have he : bindEvents act ((x, v) :: args) = bindEvents act args := by
        simp [bindEvents, ht]
      rw [he]
      apply ih
      rcases hv with hv | ⟨y, w, ts, hm, hw, hy⟩
      · exact .inl hv
      rcases List.mem_cons.mp hm with heq | hm
      · cases heq
        simp [ht] at hw
      · exact .inr ⟨y, w, ts, hm, hw, hy⟩
    | some qs =>
      have he : bindEvents act ((x, v) :: args) =
          .refBind (.binding act x) qs v.support :: bindEvents act args := by
        simp [bindEvents, ht]
      rw [he, List.map_cons, history_cons]
      apply ih
      rcases hv with hv | ⟨y, w, ts, hm, hw, hy⟩
      · exact .inl (refValid_bind _ _ _ _ _ _ _ (.inl hv))
      rcases List.mem_cons.mp hm with heq | hm
      · cases heq
        exact .inl (refValid_bind _ _ _ _ _ _ _ (.inr hy.symm))
      · exact .inr ⟨y, w, ts, hm, hw, hy⟩

/-- What the two copies and the binding event give a reference
parameter at the callee's own entry location, under any valuation. -/
private theorem entry_reference [DecidableEq Ty] (tc : TypeCells Ty) (val : Valuation)
    (m : Machine P) (s : StrandId) (act : ActId) (store : Store)
    {b : Body Ty} {args : List (String × Held)} {x : String} {t : Ty}
    (hr : m.record = true) (hd : b.boundNames.Nodup) (hn : args.map Prod.fst = b.boundNames)
    (hm : entriesPaired b args = true) (hp : (x, t, BindMode.ref) ∈ b.params) :
    let st := bindArgs store act args
    ∃ (v : Held) (ts : List Place), (x, v) ∈ args ∧ v.targets = some ts ∧
      st.root? (.binding act x) = some v ∧ st.root? (.binding act (entryName x)) = some v ∧
      refValid (m.emit s (bindEvents act args)).trace (.binding act x) = true ∧
      locHolds tc val st act (.path ⟨.refParam x, []⟩) ts v.base = true := by
  obtain ⟨v, hx, he, hv⟩ := entry_pair hn hm hp
  have hnames : (args.map Prod.fst).Nodup := by rw [hn]; exact hd
  have hcopy := bindArgs_lookup store act args hnames he
  cases ht : v.targets with
  | none => simp [ht] at hv
  | some ts =>
    refine ⟨v, ts, hx, ht, bindArgs_lookup store act args hnames hx, hcopy,
      bindEvents_valid m s act args _ hr (.inr ⟨x, v, ts, hx, ht, rfl⟩), ?_⟩
    cases v <;> simp [Held.targets] at ht
    all_goals
      subst ts
      simp [locHolds, locSelects, Sel.matchesCapture, concretize, rootSel, hcopy, Held.base,
        Loc.boundedAt, Loc.known, boundedIn, shapedAlong]

/-! ## The bindings of the new frame -/

theorem entry_holder {b : Body Ty} {h : Holder Ty}
    (hh : h ∈ (entryState b).holders) :
    ∃ x t, (x, t, BindMode.ref) ∈ b.params ∧
      h = { name := x, targets := [.path ⟨.refParam x, []⟩] } := by
  suffices ∀ g ∈ (entryState b).holders, ∃ x t, (x, t, BindMode.ref) ∈ b.params ∧
      g = { name := x, targets := [.path ⟨.refParam x, []⟩] } from this h hh
  unfold entryState
  apply Joins.fold_inv (fun a : AState Ty => ∀ g ∈ a.holders, ∃ x t, (x, t, BindMode.ref) ∈ b.params ∧
    g = { name := x, targets := [.path ⟨.refParam x, []⟩] })
  · simp
  rintro a ha ⟨x, t, mode⟩ hp g hg
  cases mode with
  | own => exact ha _ hg
  | ref =>
    rcases List.mem_append.mp hg with hm | hm
    · exact ha _ (List.mem_filter.mp hm).1
    · exact ⟨x, t, hp, List.mem_singleton.mp hm⟩

theorem EntriesTyped.BindingsAt.entry {b : Body Ty} {check : String → Ty → Prop}
    (distinct : b.boundNames.Nodup)
    (bound : ∀ x t, (x, t, BindMode.ref) ∈ b.params → check x t ∧ check (entryName x) t) :
    EntriesTyped.BindingsAt b (entryState b) check := by
  rintro x t (⟨h, mem, _, rfl, decl⟩ | ⟨y, rfl, param, _⟩)
  · obtain ⟨y, u, param, rfl⟩ := entry_holder mem
    change b.decl? y = some (t, .ref) at decl
    rw [param_decl distinct param] at decl
    obtain rfl := (Prod.mk.inj (Option.some.inj decl)).1
    exact (bound _ _ param).1
  · exact (bound _ _ param).2

theorem EntriesTyped.FrameBindings.entry {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} (distinct : b.boundNames.Nodup)
    (bound : ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      EntriesTyped.FrozenBinding tc s rt act x t ∧ EntriesTyped.FrozenBinding tc s rt act (entryName x) t) :
    EntriesTyped.FrameBindings tc s rt b act (entryState b) := by
  exact EntriesTyped.BindingsAt.entry distinct bound

/-- A fold of bindings removes old entries only at their own roots. -/
theorem bindArgs_roots (store : Store) (act : ActId) (args : List (String × Held)) :
    ∀ z ∈ (bindArgs store act args).roots, z ∈ store.roots ∨
      ∃ x v, (x, v) ∈ args ∧ z = (.binding act x, v) := by
  unfold bindArgs
  apply Joins.fold_inv (fun st : Store => ∀ z ∈ st.roots, z ∈ store.roots ∨
    ∃ x v, (x, v) ∈ args ∧ z = (.binding act x, v))
  · exact fun _ hz => .inl hz
  rintro st ih ⟨x, v⟩ hv z hz
  rcases List.mem_cons.mp hz with he | hm
  · exact .inr ⟨x, v, hv, he⟩
  · exact ih z (List.mem_filter.mp hm).1

structure EntryBindings (b : Body Ty) (store : Store) (act : ActId)
    (args : List (String × Held)) : Prop where
  fresh : ∀ x v, (.binding act x, v) ∉ store.roots
  distinct : b.boundNames.Nodup
  names : args.map Prod.fst = b.boundNames
  copies : entriesPaired b args = true

namespace EntryBindings

variable {b : Body Ty} {store : Store} {act : ActId} {args : List (String × Held)}

theorem lookup (h : EntryBindings b store act args) {x : String} {v : Held}
    (hv : (x, v) ∈ args) : (bindArgs store act args).root? (.binding act x) = some v :=
  bindArgs_lookup _ _ _ (h.names.symm ▸ h.distinct) hv

private theorem member (h : EntryBindings b store act args) {x : String} {v : Held}
    (hv : (.binding act x, v) ∈ (bindArgs store act args).roots) : (x, v) ∈ args := by
  rcases bindArgs_roots store act args _ hv with hm | ⟨y, w, hw, he⟩
  · exact absurd hm (h.fresh x v)
  · cases he
    exact hw

/-- A reference in the initial bindings comes from a reference
parameter, including when found under its saved name. -/
theorem reference_arg [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {support : String → Held → Prop} (h : EntryBindings b store act args)
    (values : ArgumentValues tc s rt b args support) {x : String} {e : Held}
    (found : (bindArgs store act args).root? (.binding act x) = some e)
    (ref : e.targets.isSome = true) :
    ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (y, e) ∈ args := by
  have arg := h.member (ov_root?_mem found)
  have name : x ∈ b.boundNames := by
    rw [← h.names]
    exact List.mem_map_of_mem arg
  rcases bound_name_cases name with ⟨t, param⟩ | ⟨y, t, param, eq⟩
  · obtain ⟨v, owned, _⟩ := values.owned x t param
    obtain rfl := Option.some.inj (found.symm.trans (h.lookup owned))
    cases ref
  obtain ⟨v, original, copy, _⟩ := entry_pair h.names h.copies param
  have same : (x, v) ∈ args := eq.elim (fun a => a.symm ▸ original) (fun a => a.symm ▸ copy)
  have equal := Option.some.inj ((h.lookup same).symm.trans found)
  exact ⟨y, t, param, equal ▸ original⟩

private theorem root (h : EntryBindings b store act args) {r : Root}
    (hr : r ∈ (bindArgs store act args).activationRoots act) :
    ∃ x v, r = .binding act x ∧ (x, v) ∈ args ∧ x ∈ b.boundNames := by
  obtain ⟨⟨r', v⟩, hm, he⟩ := List.mem_filterMap.mp hr
  cases r' with
  | binding a x =>
    by_cases ha : a = act
    · subst a
      simp at he
      have hv := h.member hm
      exact ⟨x, v, he.symm, hv, by rw [← h.names]; exact List.mem_map_of_mem hv⟩
    · simp [ha] at he
  | _ => cases he

private theorem owners (h : EntryBindings b store act args) :
    ownersLive (bindArgs store act args) b act [] [] (entryState b) = true := by
  unfold ownersLive
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, rfl⟩
  intro r hr
  obtain ⟨x, v, rfl, hv, hx⟩ := h.root hr
  rw [h.lookup hv]
  rcases bound_name_cases hx with ⟨t, hp⟩ | ⟨y, t, hp, he⟩
  · have hl := (NodeEntry.entry_live b x).mpr ⟨t, hp⟩
    simp [param_decl h.distinct hp, hl]
  · obtain ⟨w, hw, hc, ht⟩ := entry_pair h.names h.copies hp
    have hm : (x, w) ∈ args := he.elim (fun e => e.symm ▸ hw) (fun e => e.symm ▸ hc)
    have heq := Option.some.inj ((h.lookup hv).symm.trans (h.lookup hm))
    subst v
    cases w <;> simp [Held.targets, Held.releaseWork] at ht ⊢

end EntryBindings

/-! ## What a reference argument selects

Each selected place has both a value of the expected shape and that
type in its root. Keep those facts together when the stack grows. -/

private theorem bindArgs_acts (store : Store) (act : ActId) (args : List (String × Held)) :
    (bindArgs store act args).acts = act :: store.acts := by
  unfold bindArgs
  refine Joins.fold_inv (fun st : Store => st.acts = act :: store.acts) rfl ?_
  rintro st he ⟨x, v⟩ _
  exact he

private theorem existing_outside {store : Store} {act : ActId} {q : Place}
    (ha : act ∉ store.acts) (hq : store.placeExists q = true) :
    ∀ x, q.root ≠ .binding act x := by
  intro x he
  simp only [Store.placeExists, Bool.and_eq_true] at hq
  have hr := hq.1.1
  rw [he] at hr
  exact ha (List.contains_iff_mem.mp hr)

/-- A place that holds a value lies outside an activation not yet begun. -/
private theorem held_outside {store : Store} {act : ActId} {q : Place} {v : Held}
    (ha : ∀ x w, (Root.binding act x, w) ∉ store.roots) (hq : store.get? q = some v) :
    ∀ x, q.root ≠ .binding act x := by
  intro x he
  have hr : ∃ w, store.root? q.root = some w := by
    cases hr : store.root? q.root with
    | some w => exact ⟨w, rfl⟩
    | none => cases hp : q.path <;> simp [Store.get?, hp, hr] at hq
  obtain ⟨w, hw⟩ := hr
  rw [he] at hw
  exact ha x w (ov_root?_mem hw)

/-- Each key set a reference depends on holds a value where they are live. -/
private theorem key_held {lent : ObjId → Bool} {store : Store} {v : Held} (live : selectorRootsLive lent store v = true)
    {q : Place} (hq : q ∈ v.selectors) : ∃ w, store.get? q = some w := by
  have one := Anchors.backed_of live hq
  cases hg : store.get? q with
  | none => simp [selectorBacked, hg] at one
  | some w => exact ⟨w, rfl⟩

private theorem bindArgs_get (store : Store) (act : ActId) (args : List (String × Held))
    {q : Place} (ho : ∀ x, q.root ≠ .binding act x) :
    (bindArgs store act args).get? q = store.get? q := by
  simp only [Store.get?, bindArgs_other store act args q.root ho]

theorem bindArgs_exists (store : Store) (act : ActId) (args : List (String × Held))
    {q : Place} (ho : ∀ x, q.root ≠ .binding act x) :
    (bindArgs store act args).placeExists q = store.placeExists q := by
  have hr : (bindArgs store act args).rootExists q.root = store.rootExists q.root := by
    cases he : q.root with
    | binding a y =>
      have hn : a ≠ act := by
        intro h
        subst a
        exact ho y he
      simp [Store.rootExists, bindArgs_acts, hn]
    | _ => rfl
  have hg (p : Path) := bindArgs_get store act args (q := ⟨q.root, p⟩) ho
  simp only [Store.placeExists, hr, Store.holds, hg]

section
variable [DecidableEq Ty]

variable {tc : TypeCells Ty} {store : Store} {act : ActId} {rt rt' : Root → Option Ty}
  {b : Body Ty} {args : List (String × Held)} {t : Ty} {v : Held}

/-- The enclosing value can temporarily be incomplete. Only the final
argument targets have to be transported through disjoint edits. -/
theorem TargetAt.edit {q d : Place} {after : Store} (h : TargetAt tc store rt t q)
    (change : RowKept.Edit store after d) (apart : d.overlaps q = false) :
    TargetAt tc after rt t q := by
  have safe : RowKept.Protected d q :=
    RowKept.protect (fun hc => False.elim (by simp [Place.overlaps, hc] at apart))
  refine ⟨change.existsAt safe h.present, ?_, change.typed safe h.typed⟩
  rcases change with rfl | ⟨_, put⟩
  · exact h.fits
  simpa only [holdsFitExcept, StateProof.get?_put_apart put apart] using h.fits

theorem WordAt.edit {q d : Place} {after : Store} (h : WordAt tc store rt t q)
    (change : RowKept.Edit store after d) (apart : d.overlaps q = false) :
    WordAt tc after rt t q := by
  have safe : RowKept.Protected d q :=
    RowKept.protect (fun hc => False.elim (by simp [Place.overlaps, hc] at apart))
  refine ⟨change.existsAt safe h.present, ?_, change.word safe h.word⟩
  rcases change with rfl | ⟨_, put⟩
  · exact h.fits
  simpa only [holdsFitExcept, StateProof.get?_put_apart put apart] using h.fits

theorem ReferenceAt.advance [Code C P] {r : RowDone C P Ty} {i j : Nat} {after : Store}
    {x : Sel} (h : ReferenceAt tc store rt t v) (selected : v.sel? = some x)
    (cuts : CallReplay.Interval r i j store after)
    (edits : CallReplay.During r i j (fun a => a.before = a.after ∨
      (RowKept.Edit a.before a.after a.access.place ∧ (Sel.one a.access.place).beside x))) :
    ReferenceAt tc after rt t v := by
  apply cuts.forward (fun s => ReferenceAt tc s rt t v) h
  intro a lo hi prior
  rcases edits a lo hi with same | ⟨change, apart⟩
  · exact same ▸ prior
  rcases RowKept.edit_of_advance a.advance with same | ⟨writes, _, _⟩
  · exact same ▸ prior
  have nf := a.advance.unfrozen (Access.not_read writes)
  cases v with
  | owned => cases selected
  | ref q =>
    have eq : Sel.one q = x := Option.some.inj selected
    subst x
    have clear := ov_unfrozen nf (apart.1 _ List.mem_cons_self q List.mem_cons_self)
    rcases prior with part | word
    · exact Or.inl (part.edit change clear)
    · exact Or.inr (word.edit change clear)
  | range base es =>
    have eq : Sel.elems base es = x := Option.some.inj selected
    subst x
    obtain ⟨ok, e, elem, all⟩ := prior
    exact ⟨ok, e, elem, fun q hq => (all q hq).edit change
      (ov_unfrozen nf (apart.1 _ List.mem_cons_self q hq))⟩

theorem TargetAt.bind {q : Place} (h : TargetAt tc store rt t q)
    (ha : act ∉ store.acts) (args : List (String × Held))
    (ht : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r) :
    TargetAt tc (bindArgs store act args) rt' t q := by
  have ho := existing_outside ha h.present
  refine ⟨(bindArgs_exists store act args ho).trans h.present, ?_, ?_⟩
  · simpa only [holdsFitExcept, bindArgs_get store act args ho] using h.fits
  · have hg := bindArgs_get store act args (q := ⟨q.root, []⟩) ho
    have hr := ht q.root ho
    have hq := h.typed
    unfold typedAt at hq ⊢
    cases he : q.root <;> rw [he] at hg hr hq <;>
      simpa only [hr, typeUnder, hg] using hq

theorem WordAt.bind {q : Place} (h : WordAt tc store rt t q)
    (ha : act ∉ store.acts) (args : List (String × Held))
    (ht : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r) :
    WordAt tc (bindArgs store act args) rt' t q := by
  have ho := existing_outside ha h.present
  refine ⟨(bindArgs_exists store act args ho).trans h.present, ?_, ?_⟩
  · simpa only [holdsFitExcept, bindArgs_get store act args ho] using h.fits
  · rw [wordTyped_congr (ht q.root ho) (bindArgs_get store act args (q := ⟨q.root, []⟩) ho)]
    exact h.word

theorem ArgumentValues.bindWith {prior next : String → Held → Prop}
    (h : ArgumentValues tc store rt b args prior)
    (ha : act ∉ store.acts) (ht : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r)
    (keep : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ v, (x, v) ∈ args → prior x v → next x v) :
    ArgumentValues tc (bindArgs store act args) rt' b args next := by
  refine ⟨h.owned, ?_, fun x t hp v hv => keep x t hp v hv (h.selectors x t hp v hv),
    fun x t hp written q ks hx => (h.parts x t hp written q ks hx).bind ha args ht⟩
  intro x t hp v hv
  obtain ⟨hr, hk⟩ := h.reference x t hp v hv
  refine ⟨?_, hk⟩
  cases v with
  | owned _ => exact False.elim hr
  | ref q =>
    rcases hr with part | word
    · exact Or.inl (part.bind ha args ht)
    · exact Or.inr (word.bind ha args ht)
  | range base es =>
    obtain ⟨hw, e, he, hs⟩ := hr
    exact ⟨hw, e, he, fun q hq => (hs q hq).bind ha args ht⟩

omit [DecidableEq Ty] in
theorem bindArgs_live {lent : ObjId → Bool} {v : Held} (args : List (String × Held))
    (fresh : ∀ x w, (Root.binding act x, w) ∉ store.roots)
    (live : selectorRootsLive lent store v = true) :
    selectorRootsLive lent (bindArgs store act args) v = true := by
  refine Anchors.live_kept (fun q hq => ?_)
    (.of_all fun x => bindArgs_other store act args (.frozen x) (by simp)) live
  obtain ⟨w, hw⟩ := key_held live hq
  exact bindArgs_get store act args (held_outside fresh hw)

theorem ArgumentValues.bind {lent : ObjId → Bool} (h : ArgumentValues tc store rt b args (LiveSupport lent store))
    (ha : act ∉ store.acts) (fresh : ∀ x v, (Root.binding act x, v) ∉ store.roots)
    (ht : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r) :
    ArgumentValues tc (bindArgs store act args) rt' b args (LiveSupport lent (bindArgs store act args)) := by
  exact h.bindWith ha ht fun _ _ _ _ _ live => bindArgs_live args fresh live

/-- What an argument selects before it is bound, from what it selects after. -/
theorem TargetAt.unbind {q : Place} (h : TargetAt tc (bindArgs store act args) rt t q)
    (ho : ∀ x, q.root ≠ .binding act x) : TargetAt tc store rt t q := by
  refine ⟨(bindArgs_exists store act args ho).symm.trans h.present, ?_, ?_⟩
  · simpa only [holdsFitExcept, bindArgs_get store act args ho] using h.fits
  · have hg := bindArgs_get store act args (q := ⟨q.root, []⟩) ho
    have hq := h.typed
    unfold typedAt at hq ⊢
    cases he : q.root <;> rw [he] at hg hq <;> simpa only [typeUnder, hg] using hq

theorem WordAt.unbind {q : Place} (h : WordAt tc (bindArgs store act args) rt t q)
    (ho : ∀ x, q.root ≠ .binding act x) : WordAt tc store rt t q := by
  refine ⟨(bindArgs_exists store act args ho).symm.trans h.present, ?_, ?_⟩
  · simpa only [holdsFitExcept, bindArgs_get store act args ho] using h.fits
  · rw [← wordTyped_congr (rt := rt) (rt' := rt) rfl (bindArgs_get store act args (q := ⟨q.root, []⟩) ho)]
    exact h.word

theorem ArgumentValues.unbindWith {prior next : String → Held → Prop}
    (h : ArgumentValues tc (bindArgs store act args) rt b args prior)
    (out : ∀ x v, (x, v) ∈ args → ∀ q, q ∈ v.targets.getD [] ∨ q ∈ v.support.places →
      ∀ y, q.root ≠ .binding act y)
    (keep : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ v, (x, v) ∈ args → prior x v → next x v) :
    ArgumentValues tc store rt b args next := by
  refine ⟨h.owned, ?_, ?_, fun x t hp written q ks hx =>
    (h.parts x t hp written q ks hx).unbind (out x _ hx q (.inl (List.mem_singleton_self _)))⟩
  · intro x t hp v hv
    obtain ⟨hr, hk⟩ := h.reference x t hp v hv
    refine ⟨?_, hk⟩
    cases v with
    | owned _ => exact False.elim hr
    | ref q =>
      have away := out x _ hv q (.inl (List.mem_singleton_self _))
      rcases hr with part | word
      · exact Or.inl (part.unbind away)
      · exact Or.inr (word.unbind away)
    | range base es =>
      obtain ⟨hw, e, he, hs⟩ := hr
      exact ⟨hw, e, he, fun q hq => (hs q hq).unbind (out x _ hv q (.inl hq))⟩
  · exact fun x t hp v hv => keep x t hp v hv (h.selectors x t hp v hv)

/-- What a call passes, read in the store before it binds its arguments. -/
theorem ArgumentValues.unbind {lent : ObjId → Bool}
    (h : ArgumentValues tc (bindArgs store act args) rt b args (LiveSupport lent (bindArgs store act args)))
    (out : ∀ x v, (x, v) ∈ args → ∀ q, q ∈ v.targets.getD [] ∨ q ∈ v.support.places →
      ∀ y, q.root ≠ .binding act y) : ArgumentValues tc store rt b args (LiveSupport lent store) := by
  refine h.unbindWith out ?_
  intro x _ _ v hv live
  exact Anchors.live_kept
    (fun q hq => (bindArgs_get store act args (out x v hv q (.inr (List.mem_append_right _ hq)))).symm)
    (.of_all fun x => (bindArgs_other store act args (.frozen x) (by simp)).symm) live

/-- Binding the entry's parameter copies keeps the same caller witnesses.
The reverse direction reads those witnesses in the pre-binding store. -/
theorem ArgumentValues.external_binding {start : EntryStart}
    (ha : start.act ∉ store.acts)
    (out : ∀ x v, (x, v) ∈ start.args → ∀ q, q ∈ v.targets.getD [] ∨ q ∈ v.support.places →
      ∀ y, q.root ≠ .binding start.act y) :
    ArgumentValues tc (bindArgs store start.act start.args) rt b start.args
        (EntryAnchors.Supports b start (bindArgs store start.act start.args)) ↔
      ArgumentValues tc store rt b start.args (EntryAnchors.Supports b start store) := by
  have same {q : Place} (away : ∀ y, q.root ≠ .binding start.act y) :
      (bindArgs store start.act start.args).get? q = store.get? q :=
    bindArgs_get store start.act start.args away
  have frozen := fun i => bindArgs_other store start.act start.args (.frozen i) (by simp)
  constructor
  · intro h
    refine h.unbindWith out ?_
    intro x _ _ v hv support
    exact support.moved
      (fun q mem => (same (out x v hv q (.inr (List.mem_append_right _ mem)))).symm)
      (fun _ away => (same away).symm) (.of_all fun i => (frozen i).symm)
  · intro h
    refine h.bindWith ha (fun _ _ => rfl) ?_
    intro x _ _ v hv support
    exact support.moved
      (fun q mem => same (out x v hv q (.inr (List.mem_append_right _ mem))))
      (fun _ away => same away) (.of_all frozen)

/-- The caller establishes selector values and retains the source of
each frozen place. This supplies the same support on both sides of the
machine's entry bindings without changing any selector list. -/
theorem EntryInputs.external [Code C P] {c : C}
    (args : EntryInputs tc (Machine.start c : Machine P).store rt b
      (Code.entryStart c).act (Code.entryStart c).args
      (fun _ h => ∀ a ∈ h.selectors, selectorBacked ((Machine.start c : Machine P).store.get? a) = true))
    (kept : FrozenKept b (Code.entryStart c)) :
    EntryInputs tc (Machine.start c : Machine P).store rt b
      (Code.entryStart c).act (Code.entryStart c).args
      (EntryAnchors.Supports b (Code.entryStart c) (Machine.start c : Machine P).store) ∧
    ArgumentValues tc (StartState.before (P := P) c) rt b (Code.entryStart c).args
      (EntryAnchors.Supports b (Code.entryStart c) (StartState.before (P := P) c)) := by
  have supported := EntryAnchors.arguments args.values kept
    (fun _ _ held => Machine.start_root?_of_holds (c := c) held)
  refine ⟨⟨args.names, args.copies, args.selections, supported, args.apart⟩, ?_⟩
  rw [StartState.store_eq c] at supported
  exact (ArgumentValues.external_binding (StartState.before_unborn c)
    (fun _ _ arg _ part => StartState.outside c arg part)).mp supported

/-- The same of arguments whose writes the entry permits. -/
theorem EntryArguments.external [Code C P] {c : C}
    (args : EntryArguments tc (Machine.start c : Machine P).store rt b
      (Code.entryStart c).act (Code.entryStart c).args
      (fun _ h => ∀ a ∈ h.selectors, selectorBacked ((Machine.start c : Machine P).store.get? a) = true))
    (kept : FrozenKept b (Code.entryStart c)) :
    EntryArguments tc (Machine.start c : Machine P).store rt b
      (Code.entryStart c).act (Code.entryStart c).args
      (EntryAnchors.Supports b (Code.entryStart c) (Machine.start c : Machine P).store) ∧
    ArgumentValues tc (StartState.before (P := P) c) rt b (Code.entryStart c).args
      (EntryAnchors.Supports b (Code.entryStart c) (StartState.before (P := P) c)) :=
  have ⟨inputs, values⟩ := args.toEntryInputs.external kept
  ⟨⟨inputs, args.keys, args.constants, args.unfrozen⟩, values⟩

theorem ReferenceAt.present (h : ReferenceAt tc store rt t v) :
    (v.targets.getD []).all store.placeExists = true := by
  cases v with
  | owned _ => exact False.elim h
  | ref q => exact List.all_eq_true.mpr (fun p hp => by
      rw [List.mem_singleton.mp hp]
      rcases h with part | word
      · exact part.present
      · exact word.present)
  | range _ es =>
    obtain ⟨_, _, _, hs⟩ := h
    exact List.all_eq_true.mpr (fun p hp => (hs p hp).present)

omit [DecidableEq Ty] in
theorem rangeElem_eq {t e : Ty} (he : tc.rangeElem? t = some e) :
    tc.elem t = some e := by
  unfold TypeCells.rangeElem? at he
  split at he
  · cases he
  · exact he

theorem ReferenceAt.fits (h : ReferenceAt tc store rt t v)
    (hk : (v.base.isNone || (tc.rangeElem? t).isSome) = true) :
    selFitsExcept tc store [] t v.sel? = true := by
  cases v with
  | owned _ => exact False.elim h
  | ref q =>
    rcases h with part | word
    · exact part.fits
    · exact word.fits
  | range _ es =>
    obtain ⟨_, e, he, hs⟩ := h
    have hr : tc.rangeElem? t = some e := by
      cases hr : tc.rangeElem? t with
      | none => simp [Held.base, hr] at hk
      | some _ => exact (rangeElem_eq hr).symm.trans he
    simp only [Held.sel?, selFitsExcept, hr]
    exact List.all_eq_true.mpr (fun p hp => (hs p hp).fits)

/-- A binding that holds what the parameter `x` received holds what an
argument for it may be. -/
theorem ArgumentValues.entryTyped {support : String → Held → Prop} {x n : String} (h : ArgumentValues tc store rt b args support)
    (hp : (x, t, BindMode.ref) ∈ b.params) (hx : (x, v) ∈ args)
    (held : store.root? (.binding act n) = some v) : argTyped tc store rt b act x t n = true := by
  have hr := (h.reference x t hp v hx).1
  unfold argTyped bindingTyped bindingWord
  rw [held]
  cases v with
  | owned _ => exact False.elim hr
  | ref q ks =>
    cases written : b.writesParam x with
    | true => exact Bool.or_eq_true_iff.mpr (.inl (h.parts x t hp written q ks hx).typed)
    | false =>
      rcases hr with part | word
      · exact Bool.or_eq_true_iff.mpr (.inl part.typed)
      · exact Bool.or_eq_true_iff.mpr (.inr word.word)
  | range _ es =>
    obtain ⟨_, e, he, hs⟩ := hr
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    simp only [he]
    exact List.all_eq_true.mpr (fun p hp => (hs p hp).typed)

/-- A passed range retains its base even when the element list is empty.
In that case no element can witness the base's activation. -/
def BasesOutside (b : Body Ty) (act : ActId) (args : List (String × Held)) : Prop :=
  ∀ x t, (x, t, BindMode.ref) ∈ b.params →
    ∀ base es ks, (x, Held.range base es ks) ∈ args → outsideAct act base = true

theorem EntryBindings.wellFormed {support : String → Held → Prop} (h : EntryBindings b store act args)
    (ha : act ∉ store.acts) (hv : ArgumentValues tc store rt b args support)
    (backed : ∀ x v, support x v → ∀ q ∈ v.selectors, selectorBacked (store.get? q) = true)
    (hb : BasesOutside b act args) (hw : rangesWellFormed store = true) :
    heldWellFormed (bindArgs store act args) act = true := by
  have both : ∀ z ∈ (bindArgs store act args).roots,
      passedOutside act z = true ∧ rangeHeldOk z = true := by
    intro z hz
    rcases bindArgs_roots store act args z hz with hm | ⟨x, v, hm, rfl⟩
    · refine ⟨?_, List.all_eq_true.mp hw z hm⟩
      obtain ⟨r, w⟩ := z
      cases r with
      | binding a x =>
        have hn : a ≠ act := by
          intro he
          subst a
          exact h.fresh x w hm
        simp [passedOutside, hn]
      | _ => rfl
    · have hx : x ∈ b.boundNames := by rw [← h.names]; exact List.mem_map_of_mem hm
      rcases bound_name_cases hx with ⟨t, hp⟩ | ⟨y, t, hp, he⟩
      · obtain ⟨u, hu, _⟩ := hv.owned x t hp
        have heq := Option.some.inj ((h.lookup hm).symm.trans (h.lookup hu))
        subst v
        simp [passedOutside, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors, rangeHeldOk]
      · obtain ⟨w, hw', hc, _⟩ := entry_pair h.names h.copies hp
        have hmem : (x, w) ∈ args := he.elim (fun e => e.symm ▸ hw') (fun e => e.symm ▸ hc)
        have heq := Option.some.inj ((h.lookup hm).symm.trans (h.lookup hmem))
        subst v
        have hr := (hv.reference y t hp w hw').1
        constructor
        · have hout : (w.targets.getD []).all (outsideAct act) = true := by
            apply List.all_eq_true.mpr
            intro q hq
            have ho := existing_outside ha (List.all_eq_true.mp hr.present q hq)
            cases hroot : q.root with
            | binding a n =>
              have hn : a ≠ act := by
                intro he
                subst a
                exact ho n hroot
              simp [outsideAct, hroot, hn]
            | _ => simp [outsideAct, hroot]
          apply Bool.or_eq_true_iff.mpr
          refine .inr (Bool.and_eq_true_iff.mpr ⟨hout, List.all_eq_true.mpr fun q hq => ?_⟩)
          rcases List.mem_append.mp hq with hq | hq
          · cases w with
            | range base es ks =>
              obtain rfl : q = base.toPlace := List.mem_singleton.mp hq
              exact hb y t hp base es ks hw'
            | _ => simp [Held.support, Held.base] at hq
          · have live := backed y w (hv.selectors y t hp w hw') q hq
            obtain ⟨z, hz⟩ : ∃ z, store.get? q = some z := by
              cases get : store.get? q with
              | none => simp [get, selectorBacked] at live
              | some z => exact ⟨z, rfl⟩
            have ho := held_outside h.fresh hz
            cases hroot : q.root with
            | binding a n =>
              have hn : a ≠ act := by
                intro he
                subst a
                exact ho n hroot
              simp [outsideAct, hroot, hn]
            | _ => simp [outsideAct, hroot]
        · cases w with
          | range _ _ => exact hr.1
          | _ => rfl
  rw [heldWellFormed, Bool.and_eq_true]
  exact ⟨List.all_eq_true.mpr (fun z hz => (both z hz).1),
    List.all_eq_true.mpr (fun z hz => (both z hz).2)⟩

theorem EntryBindings.fits {support : String → Held → Prop} (h : EntryBindings b store act args)
    (hv : ArgumentValues tc (bindArgs store act args) rt b args support) :
    fitsIn tc (bindArgs store act args) b act [] (entryState b) = true := by
  simp only [fitsIn, liveFit, entryTargetsFit, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨t, hp⟩ := (NodeEntry.entry_live b x).mp hx
    obtain ⟨v, hm, hf⟩ := hv.owned x t hp
    simpa [param_decl h.distinct hp, holdsFitExcept, exemptUnder,
      Place.binding, Store.get?_root, h.lookup hm, fitsTyExcept, fitsTy] using hf
  · rintro ⟨x, t, mode⟩ hp
    cases mode with
    | own => simp
    | ref =>
      obtain ⟨v, hm, hc, _⟩ := entry_pair h.names h.copies hp
      obtain ⟨href, hk⟩ := hv.reference x t hp v hm
      have hf := href.fits hk
      have he : rootSel (bindArgs store act args) act (.refParam x) = v.sel? := by
        rw [rootSel, h.lookup hc]
        cases v <;> rfl
      simp [he, hf]

theorem EntryBindings.typed {support : String → Held → Prop} (h : EntryBindings b store act args)
    (hv : ArgumentValues tc (bindArgs store act args) rt b args support) :
    refsTyped tc (bindArgs store act args) rt b act (entryState b) = true := by
  simp only [refsTyped, entriesTyped]
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro k hk
    cases hp : b.params[k]? with
    | none => rfl
    | some p =>
      obtain ⟨x, t, mode⟩ := p
      cases mode with
      | own => rfl
      | ref =>
        have hm := List.mem_of_getElem? hp
        obtain ⟨v, hx, hc, _⟩ := entry_pair h.names h.copies hm
        exact Bool.or_eq_true_iff.mpr (.inr (hv.entryTyped hm hx (h.lookup hc)))
  · apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨x, t, hp, rfl⟩ := entry_holder hg
    obtain ⟨v, hx, _, _⟩ := entry_pair h.names h.copies hp
    have typed := hv.entryTyped hp hx (h.lookup hx)
    unfold argTyped at typed
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    simp only [holderTyped, param_decl h.distinct hp]
    rcases Bool.or_eq_true_iff.mp typed with part | word
    · exact Bool.or_eq_true_iff.mpr (.inl part)
    · obtain ⟨unwritten, held⟩ := Bool.and_eq_true_iff.mp word
      refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨?_, held⟩))
      simpa [Loc.mayWord, Loc.throughMeasure, Loc.known] using unwritten

theorem EntryBindings.agreeWith {lent : ObjId → Bool} {prior next : String → Held → Prop}
    (h : EntryBindings b store act args)
    (ha : act ∉ store.acts) (hv : ArgumentValues tc store rt b args prior)
    (hb : BasesOutside b act args) (hw : rangesWellFormed store = true)
    (backed : ∀ x v, prior x v → ∀ q ∈ v.selectors, selectorBacked (store.get? q) = true)
    (hv' : ArgumentValues tc (bindArgs store act args) rt' b args next)
    (checked : ∀ x v, next x v → selectorRootsLive lent (bindArgs store act args) v = true)
    (hap : rowsApartHeld (bindArgs store act args) b act = true)
    (m : Machine P) (s : StrandId) (hr : m.record = true) (val : Valuation) :
    frameAgrees lent tc val (bindArgs store act args) (m.emit s (bindEvents act args)).trace
      rt' b act [] [] (entryState b) = true := by
  simp only [frameAgrees, Bool.and_eq_true]
  refine ⟨⟨⟨h.fits hv', h.owners⟩, ⟨⟨hap, h.typed hv'⟩, h.wellFormed ha hv backed hb hw⟩⟩,
    List.all_eq_true.mpr ?_⟩
  intro g hg
  obtain ⟨x, t, hp, rfl⟩ := entry_holder hg
  obtain ⟨v, ts, hx, hts, hroot, _, hvalid, hloc⟩ :=
    entry_reference tc val m s act store hr h.distinct h.names h.copies hp
  obtain ⟨href, hk⟩ := hv'.reference x t hp v hx
  have he := href.present
  rw [hts] at he
  have hf := href.fits hk
  have hl := checked x v (hv'.selectors x t hp v hx)
  simp [hroot, hts, hloc, hvalid, heldFits, param_decl h.distinct hp, hf, hl] at he ⊢
  exact he

/-- The typed head of each actual selection before the fresh bindings
are installed. For a tail call the types here are those of the remaining
stack. Even a range with no elements has a selection. -/
def ArgumentPositions (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (b : Body Ty) (args : List (String × Held)) : Prop :=
  ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ h, (x, h) ∈ args →
    ∀ z, h.sel? = some z → z.inFrozen = true →
      ∃ q k a, EntriesTyped.PositionAt tc store rt q k a t z

/-- Binding arguments preserves the actual head, including a caller
handle absent from the selector list. Replay it once for both copies. -/
theorem EntryBindings.framePositions {support : String → Held → Prop}
    (h : EntryBindings b store act args) (values : ArgumentValues tc store rt b args support)
    (positions : ArgumentPositions tc store rt b args)
    (types : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r) :
    EntriesTyped.FramePositions tc (bindArgs store act args) rt' b act (entryState b) := by
  refine EntriesTyped.BindingsAt.entry
    (check := EntriesTyped.BindingPosition tc (bindArgs store act args) rt' act) h.distinct ?_
  intro x t param
  obtain ⟨v, arg, copy, _⟩ := entry_pair h.names h.copies param
  have ref := (values.reference x t param v arg).1
  obtain ⟨z, sel, shape⟩ : ∃ z, v.sel? = some z ∧ z.wellFormed = true := by
    cases v with
    | owned => exact False.elim ref
    | ref q => exact ⟨.one q, rfl, rfl⟩
    | range base es => exact ⟨.elems base es, rfl, ref.1⟩
  have replay : z.inFrozen = true →
      ∃ q k a, EntriesTyped.PositionAt tc (bindArgs store act args) rt' q k a t z := by
    intro frozen
    obtain ⟨q, k, a, position⟩ := positions x t param v arg z sel frozen
    have outside : ∀ y, q.root ≠ .binding act y := by
      have head := position.head
      unfold RowEdit.handleHead at head
      split at head
      · rename_i _ _ get _
        exact held_outside h.fresh get
      · cases head
    exact ⟨q, k, a, position.kept_root (.of_all fun o => bindArgs_other store act args (.frozen o) (by simp))
      (bindArgs_other store act args q.root outside) (types q.root outside)⟩
  have names : (args.map Prod.fst).Nodup := h.names.symm ▸ h.distinct
  exact ⟨⟨v, z, bindArgs_lookup store act args names arg, sel, shape, replay⟩,
    ⟨v, z, bindArgs_lookup store act args names copy, sel, shape, replay⟩⟩

theorem EntryBindings.frameBindings {support : String → Held → Prop}
    (h : EntryBindings b store act args) (values : ArgumentValues tc store rt b args support)
    (positions : ArgumentPositions tc store rt b args)
    (types : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r) :
    EntriesTyped.FrameBindings tc (bindArgs store act args) rt' b act (entryState b) := by
  exact (h.framePositions values positions types).bindings

/-- The caller supplies the arguments in its store. Binding them preserves
their targets, whereas the new binding events establish validity and the
entry copies witness precisely the locations in the initial state. -/
theorem EntryBindings.agree {lent : ObjId → Bool} (h : EntryBindings b store act args)
    (ha : act ∉ store.acts) (hv : ArgumentValues tc store rt b args (LiveSupport lent store))
    (hb : BasesOutside b act args) (hw : rangesWellFormed store = true)
    (ht : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r)
    (hap : rowsApartHeld (bindArgs store act args) b act = true)
    (m : Machine P) (s : StrandId) (hr : m.record = true) (val : Valuation) :
    frameAgrees lent tc val (bindArgs store act args) (m.emit s (bindEvents act args)).trace
      rt' b act [] [] (entryState b) = true := by
  exact h.agreeWith ha hv hb hw (fun _ _ live _ mem => Anchors.backed_of live mem)
    (hv.bind ha h.fresh ht) (fun _ _ live => live) hap m s hr val

/-- The executable part still checks every machine selector. The proof
component identifies the original caller source for each occurrence, so the
first counts every object as one the caller keeps. -/
def EntryAnchors.InitialFrame (tc : TypeCells Ty) (val : Valuation) (s : Store) (trace : History)
    (rt : Root → Option Ty) (b : Body Ty) (start : EntryStart) : Prop :=
  frameAgrees (fun _ => true) tc val s trace rt b start.act [] [] (entryState b) = true ∧
  ∀ x t, (x, t, BindMode.ref) ∈ b.params →
    ∃ v, (x, v) ∈ start.args ∧ s.root? (.binding start.act x) = some v ∧
      s.root? (.binding start.act (entryName x)) = some v ∧ EntryAnchors.Supports b start s x v

theorem EntryBindings.external_agree {start : EntryStart}
    (h : EntryBindings b store start.act start.args)
    (ha : start.act ∉ store.acts)
    (out : ∀ x v, (x, v) ∈ start.args → ∀ q, q ∈ v.targets.getD [] ∨ q ∈ v.support.places →
      ∀ y, q.root ≠ .binding start.act y)
    (hv : ArgumentValues tc store rt b start.args (EntryAnchors.Supports b start store))
    (hb : BasesOutside b start.act start.args) (hw : rangesWellFormed store = true)
    (hap : rowsApartHeld (bindArgs store start.act start.args) b start.act = true)
    (m : Machine P) (s : StrandId) (hr : m.record = true) (val : Valuation) :
    EntryAnchors.InitialFrame tc val (bindArgs store start.act start.args)
      (m.emit s (bindEvents start.act start.args)).trace rt b start := by
  have bound := (ArgumentValues.external_binding ha out).mpr hv
  refine ⟨h.agreeWith ha hv hb hw (fun _ _ support => support.1) bound
    (fun _ _ support => Anchors.live_all support.1) hap m s hr val, ?_⟩
  intro x t param
  obtain ⟨v, arg, copy, _⟩ := entry_pair h.names h.copies param
  exact ⟨v, arg, h.lookup arg, h.lookup copy, bound.selectors x t param v arg⟩

end

/-! ## Relating arguments and parameters by position

The event omits the value consumed by an update. The machine prepends
that value and appends the callee's entry copies. Index into the middle
part once, for both the declared type and the actual selection. -/

section
variable [DecidableEq Ty] {c : Ctx Ty} {val : Valuation} {st store : Store}
  {act fresh : ActId} {sa : AState Ty} {b : Body Ty} {args : List (String × Held)}
  {written : List (Arg Ty)} {off : Nat}

/-- A location a reference argument or a transfer takes has no referent step. -/
theorem argLocHolds_parts {tc : TypeCells Ty} {val : Valuation} {store : Store}
    {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    {act : ActId} (h : argLocHolds tc val store act l ts base = true) :
    Joins.Resolved l ∧ locHolds tc val store act l ts base = true := by
  simp only [argLocHolds, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun s hs he => ?_, h.2⟩
  subst he
  simp [RPlace.hasDeref, hs] at h

/-- The origin walk needs the selected places and the checks on the
written projections. It does not choose a static candidate at a join. -/
structure ArgumentWalk (c : Ctx Ty) (val : Valuation) (store : Store)
    (act : ActId) (p : RPlace Ty) (v : Held) : Prop where
  bounded : boundedIn (fun q => q.holds c.tc val store act) p = true
  variants : variantsProved (fun q => q.holds c.tc val store act) p = true
  concrete : ∃ sel, v.sel? = some sel ∧ concretize c.tc val store act p = some sel

omit [DecidableEq Ty] in
theorem ArgumentWalk.of_checked {p : RPlace Ty} {v : Held} {x : Sel} {rt : Root → Option Ty}
    (checked : CallReplay.Checked c.tc val store rt act p x) (held : v.sel? = some x) :
    ArgumentWalk c val store act p v :=
  ⟨checked.bounds, checked.variants, x, held, checked.concrete⟩

/-- What the call checks of a reference argument, all in the store left
for the call: the location it selects, its bounds and variants, and its
exact selection [REF-1, REF-4]. -/
structure SelectedArgument (c : Ctx Ty) (val : Valuation) (store : Store)
    (act : ActId) (sa : AState Ty) (p : RPlace Ty) (v : Held) : Prop where
  location : ∃ ts l, v.targets = some ts ∧ l ∈ resolve sa p ∧
    argLocHolds c.tc val store act l ts v.base = true
  formed : resolveFormation c val store act [] p = v.sel?
  keys : v.selectors = formedSelectors c.tc c.body val store act p
  walk : ArgumentWalk c val store act p v

structure TypedArgument (c : Ctx Ty) (t : Ty) (p : RPlace Ty) : Prop where
  referent : argumentReferentTyped c.body p = true
  storage : stepsTyped c.tc c.body p = true
  measures : argumentMeasuresTyped c.tc c.body p = true
  layout : argumentLayoutTyped c.tc c.body p = true
  result : ∃ u, c.body.placeTy c.tc p = some u ∧ tyAgrees c.tc p u t = true

private theorem fold_absent {α β : Type} (step : α → β → Option α) (xs : List β) :
    xs.foldl (fun (o : Option α) x => o.bind fun a => step a x) none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [DecidableEq Ty] in
/-- Checking the upper bound of each re-slice can reject a path. A
successful formation keeps the entire selection, including its order. -/
private theorem resolvePlace_of_formation {p : RPlace Ty} {sel : Sel}
    (h : resolveFormation c val store act [] p = some sel) :
    resolvePlace c.tc c.body val store act p = some sel := by
  have walk (steps : List (StepR Ty)) (start : Option Sel)
      (ok : steps.foldl (fun (o : Option Sel) s =>
        o.bind fun a => formationStep c.tc val store a s) start = some sel) :
      steps.foldl (ovStep c.tc val store) start = some sel := by
    induction steps generalizing start with
    | nil => exact ok
    | cons s rest ih =>
      cases start with
      | none => cases (fold_absent (formationStep c.tc val store) rest).symm.trans ok
      | some a =>
        simp only [List.foldl_cons, Option.bind_some] at ok
        cases hs : formationStep c.tc val store a s with
        | none =>
          rw [hs] at ok
          cases (fold_absent (formationStep c.tc val store) rest).symm.trans ok
        | some b =>
          have same : selStep c.tc val store a s = some b := by
            simp only [formationStep] at hs
            split at hs
            · exact hs
            · contradiction
          rw [hs] at ok
          simp only [List.foldl_cons, ovStep, Option.bind_some, same]
          exact ih _ ok
  rcases p with ⟨root, steps⟩
  have direct := walk steps (rootSel store act root)
  cases root with
  | refParam | constant | state => exact direct h
  | binding x =>
    cases steps with
    | nil => exact h
    | cons s rest =>
      cases s <;> try exact direct h
      simp only [resolveFormation, resolvePlace, resolvePlaceWith, List.lookup] at h ⊢
      split at h
      · rename_i hx
        rw [ite_eq_left hx]
        exact walk rest _ h
      · rename_i hx
        rw [ite_eq_right hx]
        exact direct h

theorem ReferenceAt.forParameter {p : RPlace Ty} {u t : Ty} {v : Held} {rt : Root → Option Ty}
    (hv : ReferenceAt c.tc store rt u v) (h : ArgumentWalk c val store act p v)
    (ht : tyAgrees c.tc p u t = true) : ReferenceAt c.tc store rt t v := by
  by_cases hr : p.formsRange = true
  case neg =>
    simp only [tyAgrees, ite_eq_right hr, beq_iff_eq] at ht
    subst t
    exact hv
  simp only [tyAgrees, ite_eq_left hr, Bool.and_eq_true, beq_iff_eq] at ht
  cases v with
  | owned _ => exact False.elim hv
  | ref q =>
    obtain ⟨sel, eq, hc⟩ := h.concrete
    rw [← eq] at hc
    exact False.elim (single_not_range (q := q) hc hr)
  | range b es =>
    obtain ⟨hok, e, hu, hall⟩ := hv
    exact ⟨hok, e, rangeElem_eq (ht.2.symm.trans hu), hall⟩

theorem fold_prefix {α β : Type} (step : α → β → Option α)
    (xs : List β) (root : Option α) {a : α}
    (hs : xs.foldl (fun (o : Option α) x => o.bind fun v => step v x) root = some a) (n : Nat) :
    ∃ v, (xs.take n).foldl (fun (o : Option α) x => o.bind fun u => step u x) root = some v := by
  rw [← List.take_append_drop n xs, List.foldl_append] at hs
  cases he : (xs.take n).foldl (fun (o : Option α) x => o.bind fun v => step v x) root with
  | none => rw [he, fold_absent] at hs; cases hs
  | some v => exact ⟨v, rfl⟩

omit [DecidableEq Ty] in
private theorem placeTy_fold (tc : TypeCells Ty) (body : Body Ty) (p : RPlace Ty) :
    body.placeTy tc p =
      p.steps.foldl (fun (o : Option Ty) s => o.bind fun u => stepTy tc u s)
        (body.placeTy tc ⟨p.root, []⟩) := by
  have aux (root : Option Ty) :
      (root.bind fun t => stepsTy tc t p.steps) =
        p.steps.foldl (fun (o : Option Ty) s => o.bind fun u => stepTy tc u s)
          (root.bind fun t => stepsTy tc t []) := by
    cases root with
    | none => exact (fold_absent (stepTy tc) p.steps).symm
    | some _ => rfl
  unfold Body.placeTy
  exact aux _

/-- The type and the selection at the same written prefix. The prefix
at a holder ends at its current target, without replaying its origin. -/
structure ArgumentPoint (c : Ctx Ty) (val : Valuation) (store : Store)
    (act : ActId) (p : RPlace Ty) (t : Ty) (sel : Sel) : Prop where
  type : c.body.placeTy c.tc p = some t
  selection : concretize c.tc val store act p = some sel

omit [DecidableEq Ty] in
/-- This needs only the type and selection. An update can have taken
the selected value out of the store already. -/
theorem ArgumentPoint.atPrefix {p : RPlace Ty} {t : Ty} {target : Sel}
    (h : ArgumentPoint c val store act p t target) (n : Nat) :
    ∃ u sel, ArgumentPoint c val store act (p.take n) u sel := by
  obtain ⟨hty, hs⟩ := h
  rw [placeTy_fold] at hty
  obtain ⟨u, hu⟩ := fold_prefix (stepTy c.tc) p.steps _ hty n
  obtain ⟨sel, he⟩ := fold_prefix (selStep c.tc val store) p.steps (rootSel store act p.root) hs n
  refine ⟨u, sel, ?_, he⟩
  rw [placeTy_fold]
  exact hu

theorem ArgumentWalk.point {p : RPlace Ty} {t : Ty} {v : Held}
    (h : ArgumentWalk c val store act p v) (ht : TypedArgument c t p) (n : Nat) :
    ∃ u sel, ArgumentPoint c val store act (p.take n) u sel := by
  obtain ⟨u, hty, _⟩ := ht.result
  obtain ⟨sel, _, hs⟩ := h.concrete
  exact ArgumentPoint.atPrefix (show ArgumentPoint c val store act p u sel from ⟨hty, hs⟩) n

omit [DecidableEq Ty] in
theorem ArgumentPoint.next {p : RPlace Ty} {t u : Ty} {sel sel' : Sel} {s : StepR Ty}
    (h : ArgumentPoint c val store act p t sel)
    (hn : ArgumentPoint c val store act (p.extend [s]) u sel') :
    stepTy c.tc t s = some u ∧ selStep c.tc val store sel s = some sel' := by
  have ht := h.type
  have ht' := hn.type
  have hs := h.selection
  have hs' := hn.selection
  rw [placeTy_fold] at ht ht'
  simp only [RPlace.extend, List.foldl_append, ht, List.foldl_cons, List.foldl_nil, Option.bind_some] at ht'
  unfold concretize at hs hs'
  simp only [RPlace.extend, List.foldl_append, hs, List.foldl_cons, List.foldl_nil, Option.bind_some] at hs'
  exact ⟨ht', hs'⟩

theorem ArgumentWalk.indexBound {p : RPlace Ty} {v : Held} {n : Nat} {t u : Ty}
    {i : Sym} {sel : Sel} (h : ArgumentWalk c val store act p v)
    (hs : p.steps[n]? = some (.index t i)) (hp : ArgumentPoint c val store act (p.take n) u sel) :
    ∃ len, ovLen store (some sel) = some len ∧ val i < len := by
  have hb := List.all_eq_true.mp h.bounded n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  rw [hs] at hb
  rw [← hp.selection]
  exact ov_ltLen (b := p.take n) hb

theorem ArgumentWalk.rangeBound {p : RPlace Ty} {v : Held} {n : Nat} {t u : Ty}
    {lo hi : Sym} {sel : Sel} (h : ArgumentWalk c val store act p v)
    (hs : p.steps[n]? = some (.range t lo hi)) (hp : ArgumentPoint c val store act (p.take n) u sel) :
    ∃ len, ovLen store (some sel) = some len ∧ val hi ≤ len := by
  have hb := List.all_eq_true.mp h.bounded n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  rw [hs] at hb
  rw [← hp.selection]
  exact ov_leLen (b := p.take n) hb

omit [DecidableEq Ty] in
/-- The variant at this prefix is checked in the store left for the
call. The static location may have been computed before a replacement. -/
theorem ArgumentPoint.activeTag {p : RPlace Ty} {n tag i : Nat}
    {u : Ty} {q : Place} (h : variantsProved (fun r => r.holds c.tc val store act) p = true)
    (hs : p.steps[n]? = some (.payload tag i))
    (hp : ArgumentPoint c val store act (p.take n) u (.one q)) :
    ∃ heap parts, store.get? q = some (.owned (.agg heap tag parts)) := by
  have hv := List.all_eq_true.mp h n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  simp only [hs, Query.holds, hp.selection] at hv
  split at hv
  · rename_i heap actual parts he
    rw [beq_iff_eq] at hv
    subst actual
    exact ⟨heap, parts, he⟩
  · cases hv

omit [DecidableEq Ty] in
/-- Both reference arguments and update destinations use this layout
check. A payload additionally needs the current variant. -/
theorem ArgumentPoint.field {p : RPlace Ty} {u w : Ty} {n i : Nat}
    {q : Place} (ht : argumentLayoutTyped c.tc c.body p = true)
    (hs : p.steps[n]? = some (.field i))
    (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hw : stepTy c.tc u (.field i) = some w) :
    c.tc.primitive u = false ∧ c.tc.handle u = false ∧ c.tc.elem u = none ∧
      ∀ heap tag parts, partTy c.tc u (.agg heap tag parts) i = some w := by
  have hf := List.all_eq_true.mp ht n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  simp [hs, hp.type] at hf
  obtain ⟨⟨⟨hpr, hh⟩, he⟩, hv⟩ := hf
  refine ⟨hpr, hh, he, fun heap tag parts => ?_⟩
  simpa [partTy, hv] using (show (c.tc.fields u)[i]? = some w from hw)

omit [DecidableEq Ty] in
theorem ArgumentPoint.payload {p : RPlace Ty} {u w : Ty} {n tag i : Nat}
    {q : Place} (ht : argumentLayoutTyped c.tc c.body p = true)
    (h : variantsProved (fun r => r.holds c.tc val store act) p = true)
    (hs : p.steps[n]? = some (.payload tag i))
    (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hw : stepTy c.tc u (.payload tag i) = some w) :
    c.tc.primitive u = false ∧ c.tc.handle u = false ∧ c.tc.elem u = none ∧ ∃ heap parts,
      store.get? q = some (.owned (.agg heap tag parts)) ∧
      partTy c.tc u (.agg heap tag parts) i = some w := by
  have hf := List.all_eq_true.mp ht n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  have layout : (c.tc.primitive u = false ∧ c.tc.handle u = false) ∧ c.tc.elem u = none := by
    simpa [hs, hp.type] using hf
  obtain ⟨heap, parts, hg⟩ := hp.activeTag h hs
  refine ⟨layout.1.1, layout.1.2, layout.2, heap, parts, hg, ?_⟩
  have hv := Option.bind_eq_some_iff.mp
    (show ((c.tc.variants u)[tag]?).bind (·[i]?) = some w from hw)
  obtain ⟨fields, htag, hi⟩ := hv
  cases he : c.tc.variants u with
  | nil => simp [he] at htag
  | cons variant more =>
    rw [he] at htag
    simpa [partTy, he, htag] using hi

omit [DecidableEq Ty] in
/-- An element-selecting step of a reference argument's place leaves a type
that is neither primitive nor a handle [TYPE-12]. -/
theorem ArgumentPoint.elemBase {p : RPlace Ty} {u : Ty} {n : Nat} {s : StepR Ty} {sel : Sel}
    (ht : argumentLayoutTyped c.tc c.body p = true) (hs : p.steps[n]? = some s)
    (hp : ArgumentPoint c val store act (p.take n) u sel) (slot : s.isSlot = true) :
    c.tc.primitive u = false ∧ c.tc.handle u = false := by
  have hf := List.all_eq_true.mp ht n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  cases s <;> simp only [StepR.isSlot, Bool.false_eq_true] at slot <;> simpa [hs, hp.type] using hf

/-- The common slot check types the actual prefix. The tag may differ
when the step uses offsets within an already selected range. -/
theorem TypedArgument.slotBase {p : RPlace Ty} {t u a : Ty} {n : Nat}
    {s : StepR Ty} {sel : Sel} (ht : TypedArgument c t p)
    (hs : p.steps[n]? = some s) (hb : s.baseTy? = some a)
    (hp : ArgumentPoint c val store act (p.take n) u sel) :
    (c.tc.elem u).isSome = true ∧ ((p.take n).formsRange = true ∨ u = a) := by
  have slot : s.isSlot = true := by
    cases s <;> simp [StepR.baseTy?] at hb <;> rfl
  have useSlot : p.steps.any StepR.isSlot = true :=
    List.any_eq_true.mpr ⟨s, List.mem_of_getElem? hs, slot⟩
  have check := (slot_path_typed ht.storage useSlot).2 n (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨w, hw, he, hbase⟩ := slot_base_typed check hs hb
  have eq : u = w := Option.some.inj (hp.type.symm.trans hw)
  subst w
  exact ⟨he, hbase⟩

/-- A key set's selection is introduced by a formation's record of entries,
never written in a place an argument names [REF-4]. -/
theorem TypedArgument.noKeys {p : RPlace Ty} {t u : Ty} {n : Nat} {i : Sym} {sel : Sel}
    (ht : TypedArgument c t p) (hs : p.steps[n]? = some (.keys i))
    (hp : ArgumentPoint c val store act (p.take n) u sel) : False := by
  have check := (slot_path_typed ht.storage (List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hs, rfl⟩)).2 n
    (List.getElem?_eq_some_iff.mp hs).1
  simp [slotStepTyped, hp.type, hs] at check

/-- A byte key steps from a map [PRE-1]. -/
theorem TypedArgument.keyedBase {p : RPlace Ty} {t u : Ty} {n : Nat} {i : Sym} {sel : Sel}
    (ht : TypedArgument c t p) (hs : p.steps[n]? = some (.key i))
    (hp : ArgumentPoint c val store act (p.take n) u sel) : c.tc.keyed u = true := by
  have check := (slot_path_typed ht.storage (List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hs, rfl⟩)).2 n
    (List.getElem?_eq_some_iff.mp hs).1
  simp only [slotStepTyped, hp.type, hs, Bool.and_eq_true] at check
  exact check.1.1

/-- Even an empty selection has an element type at its written base. -/
theorem TypedArgument.element {p : RPlace Ty} {t u : Ty} {n : Nat}
    {s : StepR Ty} {sel : Sel} (ht : TypedArgument c t p)
    (hs : p.steps[n]? = some s) (he : s.selectsElems = true)
    (hp : ArgumentPoint c val store act (p.take n) u sel) :
    ∃ e, c.tc.elem u = some e := by
  cases s with
  | keys _ => exact (ht.noKeys hs hp).elim
  | range | page | segment | segAll | part =>
    exact Option.isSome_iff_exists.mp (ht.slotBase hs rfl hp).1
  | _ => simp [StepR.selectsElems] at he

omit [DecidableEq Ty] in
/-- The filled offsets of a storage of [WIN-1]'s shape end within its
capacity: its `len`, or the element total of a run of segments. -/
private theorem filled_le_cap {tc : TypeCells Ty} {t : Ty} {v : Owned} {q : Place}
    {len head cap : Nat} (hw : windowShaped tc t v = true)
    (hg : store.get? q = some (.owned v)) (hd : descriptor store q = some (len, head, cap)) :
    filledEnd tc t len cap ≤ cap := by
  unfold descriptor wordAt at hd
  simp only [ov_get_below hg] at hd
  unfold windowShaped windowShapedExcept at hw
  split at hw
  · simp [Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap] at hd
    obtain ⟨rfl, rfl, rfl⟩ := hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.1.1.2
  · cases hw

omit [DecidableEq Ty] in
/-- The slot law gives allocation and the unexempted shape gives occupancy.
Injectivity is only needed to distinguish different offsets. -/
private theorem window_slot {tc : TypeCells Ty} {t : Ty} {v : Owned} {q : Place}
    {len head cap k : Nat} (hl : LawfulCells tc) (he : (tc.elem t).isSome = true)
    (hw : windowShaped tc t v = true)
    (hg : store.get? q = some (.owned v)) (hd : descriptor store q = some (len, head, cap))
    (hk : k < filledEnd tc t len cap) :
    ∃ w, v.at? [Layout.slots, (tc.subscript t).slot head cap k] = some w := by
  have hj := hl.slot_lt t he head cap k (Nat.lt_of_lt_of_le hk (filled_le_cap hw hg hd))
  have hm : (tc.subscript t).slot head cap k ∈
      (offsets 0 (filledEnd tc t len cap)).map ((tc.subscript t).slot head cap) :=
    List.mem_map_of_mem (mem_offsets.mpr ⟨Nat.zero_le k, hk⟩)
  unfold descriptor wordAt at hd
  simp only [ov_get_below hg] at hd
  unfold windowShaped windowShapedExcept at hw
  split at hw
  · simp [Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap] at hd
    obtain ⟨rfl, rfl, rfl⟩ := hd
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    have ho := hw.2 _ (List.mem_range.mpr hj)
    simp only [Bool.false_or] at ho
    split at ho
    · rename_i w hget
      exact ⟨w, by simp [Layout.slots, Owned.at?, Parts.get?, hget]⟩
    · rw [List.contains_iff_mem.mpr hm] at ho
      cases ho
    · cases ho
  · cases hw

def SelectionAt (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (t : Ty) : Sel → Prop
  | .one q => TargetAt tc store rt t q
  | .elems base es =>
    rangeHeldOk (base.root, .range base es) = true ∧
      ∃ e, tc.elem t = some e ∧ ∀ q ∈ es, TargetAt tc store rt e q

/-- What the steps of an argument select: parts of its type, or a descriptor
word. -/
def PlacedAt (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty) (t : Ty) (sel : Sel) : Prop :=
  SelectionAt tc store rt t sel ∨ ∃ q, sel = .one q ∧ WordAt tc store rt t q

theorem PlacedAt.reference {tc : TypeCells Ty} {rt : Root → Option Ty}
    {t : Ty} {sel : Sel} {v : Held} (h : PlacedAt tc store rt t sel)
    (hv : v.sel? = some sel) : ReferenceAt tc store rt t v := by
  cases v with
  | owned _ => cases hv
  | ref q =>
    have eq : Sel.one q = sel := Option.some.inj hv
    subst sel
    rcases h with part | ⟨_, eq, word⟩
    · exact Or.inl part
    · obtain rfl := Sel.one.inj eq
      exact Or.inr word
  | range base es =>
    have eq : Sel.elems base es = sel := Option.some.inj hv
    subst sel
    rcases h with ⟨hok, e, he, hall⟩ | ⟨_, eq, _⟩
    · exact ⟨hok, e, he, hall⟩
    · cases eq

/-- All range forms built from a descriptor use distinct slots of the
same base. The element proof only needs the individual logical offsets. -/
theorem SelectionAt.slots {tc : TypeCells Ty} {rt : Root → Option Ty}
    {t e : Ty} {q : Place} {head cap : Nat} {offs : List Nat}
    (hl : LawfulSubscripts tc) (hinj : (tc.subscript t).injective = true)
    (he : tc.elem t = some e) (hb : ∀ k ∈ offs, k < cap) (hn : offs.Nodup)
    (ht : ∀ k ∈ offs, TargetAt tc store rt e (q.below [Layout.slots, (tc.subscript t).slot head cap k])) :
    SelectionAt tc store rt t (.elems q.run (slotPlaces (tc.subscript t) q head cap offs)) := by
  refine ⟨?_, e, he, ?_⟩
  · simp only [rangeHeldOk, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr ?_,
      RowPrefixReferencesProof.distinct_of_nodup (ov_slotPlaces_nodup hl hinj q head cap hb hn)⟩
    intro p hp
    obtain ⟨j, rfl⟩ := ov_slotsOf_slotPlaces _ _ _ _ _ p hp
    have last (xs : Path) : (xs ++ [Layout.slots, j]).getLastD 0 = j := by
      induction xs with
      | nil => rfl
      | cons x xs ih => cases xs <;> exact ih
    exact beq_iff_eq.mpr (congrArg (fun k => q.below [Layout.slots, k]) (last q.path).symm)
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    exact ht k hk

/-- A subscript of a captured range uses the element at that offset.
No second application of a storage's slot map is involved. -/
theorem SelectionAt.offset {rt : Root → Option Ty} {base : RunBase} {es : List Place}
    {tc : TypeCells Ty} {t u w : Ty} {i : Sym} {sel : Sel}
    (h : SelectionAt tc store rt t (.elems base es))
    (ht : stepTy tc t (.index u i) = some w)
    (hs : selStep tc val store (.elems base es) (.index u i) = some sel) :
    SelectionAt tc store rt w sel := by
  obtain ⟨_, e, he, hall⟩ := h
  have eq : e = w := Option.some.inj (he.symm.trans ht)
  subst w
  change es[val i]?.map Sel.one = some sel at hs
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact hall q (List.mem_of_getElem? hq)

theorem SelectionAt.slice {rt : Root → Option Ty} {base : RunBase} {es : List Place}
    {tc : TypeCells Ty} {t : Ty} (h : SelectionAt tc store rt t (.elems base es))
    (lo hi : Nat) :
    SelectionAt tc store rt t (.elems base ((es.drop lo).take (hi - lo))) := by
  obtain ⟨hok, e, he, hall⟩ := h
  have sub : ((es.drop lo).take (hi - lo)).Sublist es :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  simp only [rangeHeldOk, Bool.and_eq_true] at hok
  refine ⟨?_, e, he, fun q hq => hall q (sub.subset hq)⟩
  simp only [rangeHeldOk, Bool.and_eq_true]
  exact ⟨List.all_eq_true.mpr (fun q hq => List.all_eq_true.mp hok.1 q (sub.subset hq)),
    RowPrefixReferencesProof.distinct_of_nodup (List.Pairwise.sublist sub (ov_distinct_nodup es hok.2))⟩

/-! ## Values selected inside an argument

The recursive checks of a field and an occupied slot use the parent's
remaining fuel. A reference to the child checks it with its own size,
which `RowKept.transport` allows once the new fuel covers the child. -/

section
variable {tc : TypeCells Ty} {n m : Nat}

omit [DecidableEq Ty] in
private theorem field_at_fit {ts : List Ty} {ps : Parts} {k i : Nat} {u : Ty}
    (hf : partsFitF (fitsF tc n) [] k ts ps = true) (hi : ts[i]? = some u) :
    ∃ w, ps.get? i = some (some w) ∧ fitsTy tc u w = true := by
  induction ts generalizing ps k i with
  | nil => simp at hi
  | cons t ts ih =>
    cases ps with
    | nil => cases hf
    | vacant r => simp [partsFitF, pathsUnder] at hf
    | full w r =>
      simp [partsFitF, pathsUnder] at hf
      cases i with
      | zero =>
        have eq : t = u := Option.some.inj hi
        subst u
        exact ⟨w, rfl, RowKept.transport tc n t [] w w (.inl rfl) hf.1 _ (Nat.lt_succ_self _)⟩
      | succ i => exact ih (ps := r) (k := k + 1) (i := i) hf.2 hi

end

section
variable {tc : TypeCells Ty} {t u e : Ty} {rt : Root → Option Ty}
  {q : Place} {v w : Owned} {heap : Bool} {tag i : Nat} {ps : Parts}

omit [DecidableEq Ty] in
private theorem aggregate_field_fit
    (hf : fitsTy tc t (.agg heap tag ps) = true) (he : tc.elem t = none)
    (hi : partTy tc t (.agg heap tag ps) i = some u) :
    ∃ w, (Owned.agg heap tag ps).at? [i] = some w ∧ fitsTy tc u w = true := by
  simp only [fitsTy, fitsF, show ([] : List Path).contains [] = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he] at hf
  have hb := hf.2
  cases hv : tc.variants t with
  | nil =>
    simp only [partTy, hv] at hi
    simp only [hv] at hb
    by_cases ks : tc.keySet t = true ∧ (tc.fields t).isEmpty = true
    · have none : tc.fields t = [] := by simpa using ks.2
      simp [none] at hi
    rw [ite_eq_right ks] at hb
    obtain ⟨w, hget, hfit⟩ := field_at_fit hb hi
    exact ⟨w, by simp [Owned.at?, hget], hfit⟩
  | cons fs rest =>
    cases ht : (fs :: rest)[tag]? with
    | none => simp [hv, ht] at hb
    | some fields =>
      simp only [partTy, hv, ht, Option.getD_some] at hi
      simp only [hv, ht, Bool.and_eq_true] at hb
      obtain ⟨w, hget, hfit⟩ := field_at_fit hb.2 hi
      exact ⟨w, by simp [Owned.at?, hget], hfit⟩

omit [DecidableEq Ty] in
/-- `storage_fit_except` for a value that fits everywhere. -/
private theorem storage_fit (hf : fitsTy tc t (.agg heap tag ps) = true) (he : tc.elem t = some e) :
    (tc.keyed t = true ∨ windowShaped tc t (.agg heap tag ps) = true) ∧
    ∀ j w, (Owned.agg heap tag ps).at? [Layout.slots, j] = some w → fitsTy tc e w = true := by
  obtain ⟨shape, fits⟩ := storage_fit_except (ex := []) hf rfl he
  exact ⟨shape, fun j w read =>
    RowKept.transport tc _ e [] w w (.inl rfl) (fits j w read rfl) _ (Nat.lt_succ_self _)⟩

omit [DecidableEq Ty] in
/-- Every key of a map that fits names an entry, which fits [PRE-1]. -/
private theorem keyed_present (hf : fitsTy tc t (.agg heap tag ps) = true) (he : tc.elem t = some e)
    (keyed : tc.keyed t = true) (j : Nat) :
    ∃ w, (Owned.agg heap tag ps).at? [Layout.slots, j] = some w ∧ fitsTy tc e w = true := by
  obtain ⟨cap, s, rfl, absent, fits⟩ := keyed_fit_except (ex := []) hf rfl he keyed
  obtain ⟨w, read, fit⟩ := Sparse.fits_get absent s 0 j fits
  exact ⟨w, map_read.trans read, RowKept.transport tc _ e [] w w (.inl rfl) fit _ (Nat.lt_succ_self _)⟩
theorem TargetAt.value (h : TargetAt tc store rt t q) :
    ∃ v, store.get? q = some (.owned v) ∧ fitsTy tc t v = true := by
  have hf := h.fits
  simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
    show ([] : List Path).contains [] = false from rfl, Bool.false_or] at hf
  split at hf
  · rename_i v hg
    exact ⟨v, hg, hf⟩
  · cases hf

theorem TargetAt.aggregate (h : TargetAt tc store rt t q)
    (hp : tc.primitive t = false) (hh : tc.handle t = false) :
    ∃ heap tag ps, store.get? q = some (.owned (.agg heap tag ps)) ∧
      fitsTy tc t (.agg heap tag ps) = true := by
  obtain ⟨v, hg, hf⟩ := h.value
  cases v with
  | agg heap tag ps => exact ⟨heap, tag, ps, hg, hf⟩
  | _ => simp [fitsTy, fitsF, hp, hh] at hf

omit [DecidableEq Ty] in
/-- Existence of the parent supplies the active root. The read of the
child gives the remaining prefix and the last part's bound. -/
private theorem child_present (h : store.placeExists q = true)
    (hg : store.get? q = some (.owned v)) (hw : v.at? [i] = some w) :
    store.placeExists (q.below [i]) = true := by
  simp only [Store.placeExists, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨h.1.1, ?_⟩, ?_⟩
  · intro n hn
    simp [Place.below] at hn
    change store.holds ⟨q.root, (q.path ++ [i]).take n⟩ = true
    rw [List.take_append_of_le_length (by omega : n ≤ q.path.length)]
    by_cases he : n = q.path.length
    · subst n
      simp [Store.holds, hg]
    exact h.1.2 n (List.mem_range.mpr (by omega))
  · cases v with
    | agg heap tag ps =>
      simp only [Owned.at?] at hw
      split at hw
      · rename_i a ha
        have bound := rel_parts_get?_lt ps i (some a) ha
        simp [Place.below, hg, bound]
      · cases hw
    | keyed _ => simp [Place.below, hg]
    | _ => cases hw

omit [DecidableEq Ty] in
private theorem child_read {path : Path} (h : store.placeExists q = true)
    (hg : store.get? q = some (.owned v)) (hw : v.at? path = some w) :
    store.placeExists (q.below path) = true ∧ store.get? (q.below path) = some (.owned w) := by
  induction path generalizing q v with
  | nil =>
    have eq : v = w := Option.some.inj hw
    subst w
    simpa [Place.below] using And.intro h hg
  | cons i rest ih =>
    rw [show i :: rest = [i] ++ rest from rfl, ov_at?_append] at hw
    obtain ⟨a, ha, hw⟩ := Option.bind_eq_some_iff.mp hw
    have hga : store.get? (q.below [i]) = some (.owned a) := by rw [ov_get_below hg, ha]; rfl
    simpa [Place.below] using ih (child_present h hg ha) hga hw

end

/-! ## Relative paths inside a reference argument

When reading further through a selected value, keep the path from its
original binding. The type of a nested part must still be its type
there, including when a step spans both the slots and an element. -/

section
variable {tc : TypeCells Ty} {t u e : Ty} {rt : Root → Option Ty}
  {q : Place} {v w : Owned} {heap : Bool} {tag i : Nat} {ps : Parts}

/-- A typed position can be the start of a further projection, even
when the argument starts at a holder deep inside its root. Factor the
already checked path out of the walk from the declaration. -/
theorem TargetAt.project {path : Path} (h : TargetAt tc store rt t q)
    (hg : store.get? q = some (.owned v)) (hw : v.at? path = some w) (hf : fitsTy tc u w = true)
    (part : typeAtPath tc t v path = some u) :
    TargetAt tc store rt u (q.below path) := by
  obtain ⟨hex, hget⟩ := child_read h.present hg hw
  refine ⟨hex, ?_, ?_⟩
  · simpa [holdsFitExcept, exemptUnder, hget, fitsTyExcept, fitsTy] using hf
  · exact CallFill.typed_below h.typed hg part

theorem TargetAt.part (h : TargetAt tc store rt t q)
    (hg : store.get? q = some (.owned (.agg heap tag ps))) (he : tc.elem t = none)
    (hi : partTy tc t (.agg heap tag ps) i = some u) :
    TargetAt tc store rt u (q.below [i]) := by
  obtain ⟨v, hv, hf⟩ := h.value
  have eq := Held.owned.inj (Option.some.inj (hv.symm.trans hg))
  subst v
  obtain ⟨w, hw, hfit⟩ := aggregate_field_fit hf he hi
  exact h.project hg hw hfit (by simp [typeAtPath, fitsTy_agg_steps hf, he, hi])

theorem TargetAt.storage {len head cap : Nat} (h : TargetAt tc store rt t q)
    (he : tc.elem t = some e) (hd : descriptor store q = some (len, head, cap)) :
    ∃ v, store.get? q = some (.owned v) ∧ windowShaped tc t v = true ∧
      ∀ j w, v.at? [Layout.slots, j] = some w → fitsTy tc e w = true := by
  obtain ⟨v, hg, hf⟩ := h.value
  have hl := (ov_desc_words hd).1
  unfold wordAt at hl
  rw [ov_get_below hg] at hl
  cases v with
  | agg heap tag ps =>
    obtain ⟨shape, fits⟩ := storage_fit hf he
    refine ⟨_, hg, shape.resolve_left fun keyed => ?_, fits⟩
    obtain ⟨_, _, rfl, _⟩ := keyed_fit_except (ex := []) hf rfl he keyed
    simp [RowKept.mapParts, Layout.len, Owned.at?, Parts.get?] at hl
  | keyed _ => simp [fitsTy, fitsF] at hf
  | _ => simp [Owned.at?] at hl

theorem TargetAt.slot {len head cap k : Nat} (h : TargetAt tc store rt t q)
    (hl : LawfulCells tc) (he : tc.elem t = some e)
    (hd : descriptor store q = some (len, head, cap)) (hk : k < filledEnd tc t len cap) :
    TargetAt tc store rt e (q.below [Layout.slots, (tc.subscript t).slot head cap k]) := by
  obtain ⟨v, hg, hw, fit⟩ := h.storage he hd
  obtain ⟨w, hget⟩ := window_slot hl (by simp [he]) hw hg hd hk
  have steps : (tc.primitive t || tc.handle t) = false := by
    obtain ⟨v0, hg0, hf0⟩ := h.value
    have same : v0 = v := Held.owned.inj (Option.some.inj (hg0.symm.trans hg))
    subst same
    cases v0 with
    | agg heap tag ps => exact fitsTy_agg_steps hf0
    | keyed _ => simp [fitsTy, fitsF] at hf0
    | _ => simp [Owned.at?] at hget
  exact h.project hg hget (fit _ w hget) (by simp [typeAtPath, steps, he])

omit [DecidableEq Ty] in
/-- In a full storage, a read witnesses membership in the current
window. -/
private theorem occupied_slot {j : Nat} (base : RowEdit.storageAt tc store rt q = some t)
    (get : store.get? q = some (.owned v)) (shape : windowShaped tc t v = true)
    (read : v.at? [Layout.slots, j] = some w) :
    slotFilled tc store rt (q.below [Layout.slots, j]) = true :=
  occupied_slot_except base get shape rfl read

/-- An inherited slot need not have been selected by a subscript in
this event. Use the saved physical index. Either a read of the slot or
its window membership suffices once the enclosing value fits. -/
theorem TargetAt.inheritedSlot {j : Nat} (h : TargetAt tc store rt t q)
    (law : LawfulCells tc) (base : RowEdit.storageAt tc store rt q = some t)
    (el : tc.elem t = some e)
    (ready : store.holds (q.below [Layout.slots, j]) = true ∨
      slotFilled tc store rt (q.below [Layout.slots, j]) = true) :
    TargetAt tc store rt e (q.below [Layout.slots, j]) ∧
      slotFilled tc store rt (q.below [Layout.slots, j]) = true := by
  obtain ⟨_, outer, _⟩ := RowEdit.storage_facts base
  obtain ⟨hp, hh⟩ := Bool.or_eq_false_iff.mp outer
  obtain ⟨heap, tag, ps, get, full⟩ := h.aggregate hp hh
  obtain ⟨shape, fits⟩ := storage_fit full el
  by_cases keyed : tc.keyed t = true
  · obtain ⟨x, atSlot, fit⟩ := keyed_present full el keyed j
    exact ⟨h.project get atSlot fit (by simp [typeAtPath, hp, hh, el]), SlotFilled.keyed_slot base keyed j⟩
  have shape := shape.resolve_left keyed
  rcases ready with read | filled
  · rw [Store.holds, CallFill.below get] at read
    obtain ⟨_, hit⟩ := Option.isSome_iff_exists.mp read
    obtain ⟨x, atSlot, _⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨h.project get atSlot (fits j x atSlot) (by simp [typeAtPath, hp, hh, el]),
      occupied_slot base get shape atSlot⟩
  refine ⟨?_, filled⟩
  have self : (⟨q.root, q.path⟩ : Place) = q := by cases q; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base] at filled
  have filled := (Bool.or_eq_true_iff.mp filled).resolve_left keyed
  cases hd : descriptor store q with
  | none => simp [hd] at filled
  | some triple =>
    obtain ⟨len, head, cap⟩ := triple
    rw [hd] at filled
    obtain ⟨k, mem, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp filled)
    subst j
    exact h.slot law el hd (mem_offsets.mp mem).2

/-- A captured place may end at an unexamined slot. All earlier slots
hold parents of the place. The last one needs either a read or the
window check, independently of the declaration's element type. -/
def SlotsReady (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty) (d : Place) : Prop :=
  ∀ x, x.covers d = true → store.holds x = true ∨ slotFilled tc store rt x = true

omit [DecidableEq Ty] in
theorem slotsReady_of_exists {d : Place} (existsAt : store.placeExists d = true)
    (last : store.holds d = true ∨ slotFilled tc store rt d = true) :
    SlotsReady tc store rt d := by
  intro x cover
  obtain ⟨same, rest, eq⟩ := ov_covers_iff.mp cover
  cases rest with
  | nil =>
    have equal : d = x := by
      obtain ⟨r, p⟩ := d
      obtain ⟨a, l⟩ := x
      simp only [Place.mk.injEq]
      exact ⟨same, by simpa using eq.symm⟩
    exact equal ▸ last
  | cons i rest =>
    left
    have lt : x.path.length < d.path.length := by rw [← eq]; simp
    simp only [Store.placeExists, Bool.and_eq_true, List.all_eq_true, List.mem_range] at existsAt
    have held := existsAt.1.2 x.path.length lt
    rw [same, ← eq, List.take_append_of_le_length (Nat.le_refl _), List.take_length] at held
    exact held

/-- Descend from an intact argument origin along a captured physical
path. At a proper descendant this also recovers slot membership from
the shape of its parent. A path of length zero says nothing about
the storage outside that origin. -/
theorem TargetAt.followPath (law : LawfulCells tc) :
    ∀ (l : Path) {q : Place} {t : Ty},
      TargetAt tc store rt t q → RowEdit.addressTy tc store rt q = some t →
      RowEdit.route tc store q t l = some u → SlotsReady tc store rt (q.below l) →
      TargetAt tc store rt u (q.below l) ∧ (l ≠ [] → slotFilled tc store rt (q.below l) = true)
  | [], q, t, full, _, route, _ => by
    have eq : t = u := Option.some.inj route
    subst u
    exact ⟨by simpa [Place.below] using full, fun ne => (ne rfl).elim⟩
  | i :: rest, q, t, full, addr, route, ready => by
    rw [RowEdit.route] at route
    split at route
    · contradiction
    rename_i data
    have outer := Bool.eq_false_iff.mpr data
    obtain ⟨hp, hh⟩ := Bool.or_eq_false_iff.mp outer
    cases el : tc.elem t with
    | none =>
      obtain ⟨heap, tag, ps, get, _⟩ := full.aggregate hp hh
      simp only [el, get] at route
      obtain ⟨a, field, tail⟩ := Option.bind_eq_some_iff.mp route
      have step : RowEdit.route tc store q t [i] = some a := by
        simp [RowEdit.route, outer, el, get, field]
      have next := full.part get el field
      have sub : SlotsReady tc store rt ((q.below [i]).below rest) := by
        simpa [Place.below] using ready
      obtain ⟨result, filled⟩ :=
        TargetAt.followPath law rest next (CallFill.descend addr step) tail sub
      refine ⟨by simpa [Place.below] using result, fun _ => ?_⟩
      by_cases nil : rest = []
      · subst rest
        exact SlotFilled.field addr i
      · simpa [Place.below] using filled nil
    | some e =>
      cases rest with
      | nil => simp [el] at route
      | cons j tail =>
        have eq : i = Layout.slots := by
          by_cases same : i = Layout.slots
          · exact same
          · simp [el, same] at route
        subst i
        simp only [el, beq_self_eq_true, ↓reduceIte] at route
        have base : RowEdit.storageAt tc store rt q = some t := by
          simp [RowEdit.storageAt, addr, hp, hh, el]
        have step : RowEdit.route tc store q t [Layout.slots, j] = some e := by
          simp [RowEdit.route, outer, el]
        have sub : SlotsReady tc store rt ((q.below [Layout.slots, j]).below tail) := by
          simpa [Place.below] using ready
        obtain ⟨next, member⟩ := full.inheritedSlot law base el
          (sub _ (ov_covers_below (q.below [Layout.slots, j]) tail))
        obtain ⟨result, filled⟩ :=
          TargetAt.followPath law tail next (CallFill.descend addr step) route sub
        refine ⟨by simpa [Place.below] using result, fun _ => ?_⟩
        by_cases nil : tail = []
        · subst tail
          exact member
        · simpa [Place.below] using filled nil

theorem TargetAt.follow {d : Place} (full : TargetAt tc store rt t q)
    (law : LawfulCells tc) (addr : RowEdit.addressTy tc store rt q = some t)
    (under : q.covers d = true) (target : RowEdit.addressTy tc store rt d = some u)
    (ready : SlotsReady tc store rt d) :
    TargetAt tc store rt u d ∧ (q ≠ d → slotFilled tc store rt d = true) := by
  obtain ⟨same, tail, path⟩ := ov_covers_iff.mp under
  have eq : d = q.below tail := by
    cases d; cases q
    simp only [Place.below, Place.mk.injEq]
    exact ⟨same, path.symm⟩
  subst d
  obtain ⟨a, decl, start⟩ := Option.bind_eq_some_iff.mp addr
  simp only [RowEdit.addressTy, Place.below, decl, Option.bind_some] at target
  have rest := RowEdit.route_cut (tail := tail) start target
  have self : Place.below ⟨q.root, []⟩ q.path = q := by cases q; rfl
  rw [self] at rest
  obtain ⟨hit, filled⟩ := TargetAt.followPath law tail full
    (by simp [RowEdit.addressTy, decl, start]) rest ready
  refine ⟨hit, fun ne => filled ?_⟩
  rintro rfl
  exact ne (by simp [Place.below])

theorem TargetAt.interval {len head cap lo hi : Nat} (h : TargetAt tc store rt t q)
    (hl : LawfulCells tc) (hinj : (tc.subscript t).injective = true)
    (he : tc.elem t = some e) (hd : descriptor store q = some (len, head, cap))
    (hb : hi ≤ filledEnd tc t len cap) :
    SelectionAt tc store rt t (.elems q.run (slotPlaces (tc.subscript t) q head cap (offsets lo hi))) := by
  obtain ⟨v, hg, hw, _⟩ := h.storage he hd
  have bound (k) (hk : k ∈ offsets lo hi) : k < filledEnd tc t len cap :=
    Nat.lt_of_lt_of_le (mem_offsets.mp hk).2 hb
  refine SelectionAt.slots hl.1 hinj he ?_ (ov_offsets_nodup lo hi) ?_
  · exact fun k hk => Nat.lt_of_lt_of_le (bound k hk) (filled_le_cap hw hg hd)
  · exact fun k hk => h.slot hl he hd (bound k hk)

end

section
variable {rt : Root → Option Ty} {p : RPlace Ty} {t u w : Ty} {q : Place} {v : Held} {n i : Nat}

/-- The offset exception in the argument typing check only applies to
a list of already selected elements, never to a descriptor read. -/
theorem TypedArgument.storageAt {s : StepR Ty} {a : Ty} (ht : TypedArgument c t p)
    (hs : p.steps[n]? = some s) (hb : s.baseTy? = some a)
    (hp : ArgumentPoint c val store act (p.take n) u (.one q)) : u = a := by
  exact (ht.slotBase hs hb hp).2.resolve_left (single_not_range hp.selection)

/-- An index, a range or a page of a single place has a base that is not
a run of segments, whose `len` counts segments [TYPE-12, OP-13]. -/
theorem TypedArgument.unsegmented {s : StepR Ty} {a : Ty} (ht : TypedArgument c t p)
    (hs : p.steps[n]? = some s)
    (hk : (∃ i, s = .index a i) ∨ (∃ lo hi, s = .range a lo hi) ∨ ∃ k, s = .page a k)
    (hp : ArgumentPoint c val store act (p.take n) u (.one q)) : c.tc.segmented u = false := by
  have slot : s.isSlot = true := by
    rcases hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have useSlot : p.steps.any StepR.isSlot = true :=
    List.any_eq_true.mpr ⟨s, List.mem_of_getElem? hs, slot⟩
  have check := (slot_path_typed ht.storage useSlot).2 n (List.getElem?_eq_some_iff.mp hs).1
  have hr : (p.take n).formsRange = false := by
    cases h : (p.take n).formsRange
    · rfl
    · exact (single_not_range hp.selection h).elim
  cases hseg : c.tc.segmented u with
  | false => rfl
  | true =>
    rcases hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [slotStepTyped, hp.type, hs, hr, hseg] at check

theorem TypedArgument.fieldAt (ht : TypedArgument c t p)
    (hs : p.steps[n]? = some (.field i)) (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hw : stepTy c.tc u (.field i) = some w) (h : TargetAt c.tc store rt u q) :
    TargetAt c.tc store rt w (q.below [i]) := by
  obtain ⟨hp', hh, he, lookup⟩ := hp.field ht.layout hs hw
  obtain ⟨heap, tag, ps, hg, _⟩ := h.aggregate hp' hh
  exact h.part hg he (lookup heap tag ps)

theorem TypedArgument.payloadAt {tag : Nat} (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v)
    (hs : p.steps[n]? = some (.payload tag i)) (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hw : stepTy c.tc u (.payload tag i) = some w) (h : TargetAt c.tc store rt u q) :
    TargetAt c.tc store rt w (q.below [i]) := by
  obtain ⟨_, _, he, _, _, hg, hi⟩ := hp.payload ht.layout arg.variants hs hw
  exact h.part hg he hi

theorem TypedArgument.indexAt {a : Ty} {k : Sym} {sel : Sel} (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v) (hlaw : LawfulCells c.tc)
    (hs : p.steps[n]? = some (.index a k)) (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hw : stepTy c.tc u (.index a k) = some w)
    (hsel : selStep c.tc val store (.one q) (.index a k) = some sel)
    (h : TargetAt c.tc store rt u q) :
    ∃ r, sel = .one r ∧ TargetAt c.tc store rt w r := by
  have eq : u = a := ht.storageAt (a := a) hs rfl hp
  subst a
  have unseg := ht.unsegmented hs (.inl ⟨k, rfl⟩) hp
  obtain ⟨len, hl, hk⟩ := arg.indexBound hs hp
  cases hd : descriptor store q with
  | none => simp [selStep, hd] at hsel
  | some d =>
    obtain ⟨n', head, cap⟩ := d
    have en : len = n' := Option.some.inj (hl.symm.trans (ov_desc_words hd).1)
    subst n'
    simp [selStep, hd, slotPlaces] at hsel
    exact ⟨_, hsel.symm, h.slot (e := w) hlaw hw hd (by simpa [filledEnd, unseg] using hk)⟩

end

section
variable {rt : Root → Option Ty} {p : RPlace Ty} {t u w : Ty} {q : Place} {v : Held}
  {n : Nat} {a : Ty} {lo hi k : Sym} {sel sel' : Sel} {sa' : AState Ty}

omit [DecidableEq Ty] in
private theorem step_written {s : StepR Ty} (hs : p.steps[n]? = some s)
    (hnd : s ≠ .deref) : s ∈ (writtenSteps c p).2 := by
  have hm := List.mem_of_getElem? hs
  unfold writtenSteps
  cases hh : holderOf c p with
  | none => exact hm
  | some x =>
    unfold holderOf at hh
    split at hh
    · rename_i r rest hr he
      rw [he] at hm ⊢
      exact (List.mem_cons.mp hm).resolve_left hnd
    · cases hh

private theorem range_injective (hl : LawfulCells c.tc) (hr : rangeRejection c sa' p = none)
    (hs : p.steps[n]? = some (.range a lo hi)) : (c.tc.subscript a).injective = true := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (step_written (c := c) hs (by simp))
  unfold rangeRejection at hr
  have chk := List.findSome?_eq_none_iff.mp hr j
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
  apply hl.2.2.1 a
  intro hh
  simp [hj, hh] at chk

omit [DecidableEq Ty] in
private theorem page_injective (hl : LawfulCells c.tc) (hr : selectorRejection c p = none)
    (hs : p.steps[n]? = some (.page a k)) : (c.tc.subscript a).injective = true := by
  have chk := List.findSome?_eq_none_iff.mp hr _ (step_written (c := c) hs (by simp))
  apply hl.2.2.2.1 a
  by_cases h : 0 < c.tc.pageSize a
  · exact h
  · simp [h] at chk

omit [DecidableEq Ty] in
private theorem segmented_base (hr : selectorRejection c p = none)
    (hs : p.steps[n]? = some (.segAll a) ∨ ∃ k, p.steps[n]? = some (.segment a k)) :
    c.tc.segmented a = true := by
  cases h : c.tc.segmented a with
  | true => rfl
  | false =>
    rcases hs with hs | ⟨k, hs⟩
    all_goals
      have chk := List.findSome?_eq_none_iff.mp hr _ (step_written (c := c) hs (by simp))
      simp [h] at chk

theorem TypedArgument.rangeAt (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v)
    (hl : LawfulCells c.tc) (hr : rangeRejection c sa' p = none)
    (hs : p.steps[n]? = some (.range a lo hi))
    (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hx : selStep c.tc val store (.one q) (.range a lo hi) = some sel)
    (h : TargetAt c.tc store rt u q) : SelectionAt c.tc store rt u sel := by
  have eq : u = a := ht.storageAt (a := a) hs rfl hp
  subst a
  have unseg := ht.unsegmented hs (.inr (.inl ⟨lo, hi, rfl⟩)) hp
  obtain ⟨e, he⟩ := ht.element hs rfl hp
  obtain ⟨m, hm, hb⟩ := arg.rangeBound hs hp
  cases hd : descriptor store q with
  | none => simp [selStep, hd] at hx
  | some d =>
    obtain ⟨len, head, cap⟩ := d
    have en : m = len := Option.some.inj (hm.symm.trans (ov_desc_words hd).1)
    subst m
    simp [selStep, hd] at hx
    subst sel
    exact h.interval hl (range_injective hl hr hs) he hd (by simpa [filledEnd, unseg] using hb)

omit [DecidableEq Ty] in
private theorem segmentBound {tc : TypeCells Ty} {run : Owned} {len head cap i a b : Nat}
    (hl : LawfulCells tc) (ht : tc.segmented u = true) (hw : windowShaped tc u run = true)
    (hg : store.get? q = some (.owned run)) (hd : descriptor store q = some (len, head, cap))
    (hit : tc.segmentExtent u run i = some (a, b)) : b ≤ cap := by
  obtain ⟨total, htotal, _, hb⟩ := (hl.2.2.2.2.1 u ht).2.1 run i a b hw hit
  have hc := (ov_desc_words hd).2
  unfold wordAt at hc
  rw [ov_get_below hg] at hc
  have eq : total = cap := by
    unfold windowShaped windowShapedExcept at hw
    split at hw
    · simp [Owned.at?, Parts.get?, Layout.cap] at hc
      simp [storedTotal] at htotal
      omega
    · cases hw
  exact eq ▸ hb

theorem TypedArgument.segmentAt (ht : TypedArgument c t p)
    (hl : LawfulCells c.tc) (hr : selectorRejection c p = none)
    (hs : p.steps[n]? = some (.segment a k))
    (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hx : selStep c.tc val store (.one q) (.segment a k) = some sel)
    (h : TargetAt c.tc store rt u q) : SelectionAt c.tc store rt u sel := by
  have eq : u = a := ht.storageAt (a := a) hs rfl hp
  subst a
  obtain ⟨e, he⟩ := ht.element hs rfl hp
  have htseg := segmented_base (n := n) hr (.inr ⟨k, hs⟩)
  have hinj := (hl.2.2.2.2.1 u htseg).1
  cases hd : descriptor store q with
  | none =>
    obtain ⟨w, hg, _⟩ := h.value
    simp [selStep, hg, hd] at hx
  | some d =>
    obtain ⟨len, head, cap⟩ := d
    obtain ⟨w, hg, hw, _⟩ := h.storage he hd
    cases hm : c.tc.segmentExtent u w (val k) with
    | none => simp [selStep, hd, hg, hm] at hx
    | some ab =>
      obtain ⟨l, r⟩ := ab
      have hb := segmentBound hl htseg hw hg hd hm
      simp [selStep, hd, hg, hm] at hx
      subst sel
      exact h.interval hl hinj he hd (by simpa [filledEnd, htseg] using hb)

end

section
variable {rt : Root → Option Ty} {p : RPlace Ty} {t u w : Ty} {v : Held}
  {n : Nat} {sel sel' : Sel} {sa' : AState Ty}

/-- Each measure `p` takes of selected entries outside every frozen value is at a
place that holds a value of the word's type. -/
def LengthsPlaced (c : Ctx Ty) (val : Valuation) (store : Store) (rt : Root → Option Ty) (act : ActId)
    (p : RPlace Ty) : Prop :=
  ∀ (n i : Nat) b es, p.steps[n]? = some (.measure i) →
    concretize c.tc val store act (p.take n) = some (.elems b es) → b.root.isFrozen = false →
    PlacedAt c.tc store rt c.tc.word (.one (b.below [Layout.lengths, es.length]))

/-- A measure of an argument's part is one of its descriptor words, which
holds a value of the word's type [MSR-1]. -/
theorem TypedArgument.measureAt {q : Place} {i : Nat} (ht : TypedArgument c t p) (hl : LawfulCells c.tc)
    (hs : p.steps[n]? = some (.measure i)) (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (nf : q.root.isFrozen = false) (h : TargetAt c.tc store rt u q) : PlacedAt c.tc store rt c.tc.word (.one (q.below [i])) := by
  have hm := List.all_eq_true.mp ht.measures n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  simp only [hs, hp.type, Option.any_some, Bool.and_eq_true] at hm
  obtain ⟨_, get, fits⟩ := RowHeldFit.word_value hl hm.1 h.fits rfl
  have there := RowHeldFit.below_there h.present get
  have holds : holdsFitExcept c.tc store c.tc.word (q.below [i]) [] = true :=
    RowHeldFit.holdsFit_mk get (fits _)
  by_cases const : ∃ k, q.root = .constant k
  · obtain ⟨k, root⟩ := const
    exact Or.inl ⟨there, holds, by simp [typedAt, Place.below, root]⟩
  · exact Or.inr ⟨_, rfl, there, holds,
      wordTyped_of_storage hm.1 h.typed (fun k root => const ⟨k, root⟩)
        (RowEdit.typedAt_some (fun k root => const ⟨k, root⟩) nf h.typed)⟩

/-- No step leaves a descriptor word, whose type has no parts [TYPE-2]. -/
theorem TypedArgument.wordEnd {q : Place} {s : StepR Ty} (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v) (hl : LawfulCells c.tc) (hs : p.steps[n]? = some s)
    (hnd : s ≠ .deref) (plain : s ≠ .content) (hp : ArgumentPoint c val store act (p.take n) c.tc.word (.one q))
    (hw : stepTy c.tc c.tc.word s = some w) : False := by
  have prim : c.tc.primitive c.tc.word = true := hl.word_primitive
  have no (h : c.tc.primitive c.tc.word = false) : False := by
    rw [prim] at h
    cases h
  cases s with
  | deref => exact hnd rfl
  | field i => exact no (hp.field ht.layout hs hw).1
  | payload tag i => exact no (hp.payload ht.layout arg.variants hs hw).1
  | measure i =>
    have hm := List.all_eq_true.mp ht.measures n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
    simp [hs, hp.type, prim, wordPath] at hm
  | content => exact plain rfl
  | _ => exact no (hp.elemBase ht.layout hs rfl).1

/-- Follow one step other than a measure or one into a frozen value below the
argument's own root or captured target. Only a step out of a single place can need a storage
descriptor. -/
theorem TypedArgument.advance {s : StepR Ty} (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v) (hl : LawfulCells c.tc)
    (part : ∀ i, s ≠ .measure i)
    (hnp : namesPart p = false) (hr : rangeRejection c sa' p = none)
    (hsel : selectorRejection c p = none) (hs : p.steps[n]? = some s) (hnd : s ≠ .deref) (plain : s ≠ .content)
    (hp : ArgumentPoint c val store act (p.take n) u sel)
    (hw : stepTy c.tc u s = some w)
    (hx : selStep c.tc val store sel s = some sel')
    (h : SelectionAt c.tc store rt u sel) : SelectionAt c.tc store rt w sel' := by
  cases s with
  | deref => exact False.elim (hnd rfl)
  | part a k =>
    have hpart : namesPart p = true := List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hs, rfl⟩
    rw [hnp] at hpart
    cases hpart
  | field i =>
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      have eq : Sel.one (q.below [i]) = sel' := Option.some.inj hx
      subst sel'
      exact ht.fieldAt hs hp hw h
  | payload tag i =>
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      have eq : Sel.one (q.below [i]) = sel' := Option.some.inj hx
      subst sel'
      exact ht.payloadAt arg hs hp hw h
  | measure i => exact (part i rfl).elim
  | content => exact (plain rfl).elim
  | index a k =>
    cases sel with
    | elems b es => exact SelectionAt.offset h hw hx
    | one q =>
      obtain ⟨r, rfl, hq⟩ := ht.indexAt arg hl hs hp hw hx h
      exact hq
  | key i =>
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      obtain ⟨hpr, hh⟩ := hp.elemBase ht.layout hs rfl
      have el : c.tc.elem u = some w := hw
      obtain ⟨heap, tag, ps, get, fit⟩ := TargetAt.aggregate h hpr hh
      obtain ⟨x, read, inner⟩ := keyed_present fit el (ht.keyedBase hs hp) (val i)
      rcases ov_sel_key (tc := c.tc) (val := val) (st := store) q i with no | pick
      · rw [no] at hx; contradiction
      rw [pick] at hx
      obtain rfl := Option.some.inj hx
      exact TargetAt.project h get read inner (by simp [typeAtPath, hpr, hh, el])
  | keys i => exact (ht.noKeys hs hp).elim
  | range a lo hi =>
    have ew : u = w := Option.some.inj hw
    subst w
    cases sel with
    | one q => exact ht.rangeAt arg hl hr hs hp hx h
    | elems b es =>
      simp only [selStep] at hx
      split at hx
      · cases hx
      · obtain rfl := Option.some.inj hx
        exact SelectionAt.slice h (val lo) (val hi)
  | segment a k =>
    have ew : u = w := Option.some.inj hw
    subst w
    cases sel with
    | elems _ _ => cases hx
    | one q => exact ht.segmentAt hl hsel hs hp hx h
  | page a k =>
    have ew : u = w := Option.some.inj hw
    subst w
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      have eq : u = a := ht.storageAt (a := a) hs rfl hp
      subst a
      have unseg := ht.unsegmented hs (.inr (.inr ⟨k, rfl⟩)) hp
      obtain ⟨e, he⟩ := ht.element hs rfl hp
      cases hd : descriptor store q with
      | none => simp [selStep, hd] at hx
      | some d =>
        obtain ⟨len, head, cap⟩ := d
        simp [selStep, hd] at hx
        subst sel'
        exact TargetAt.interval h hl (page_injective hl hsel hs) he hd
          (by simpa [filledEnd, unseg] using Nat.min_le_right ((val k + 1) * c.tc.pageSize u) len)
  | segAll a =>
    have ew : u = w := Option.some.inj hw
    subst w
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      have eq : u = a := ht.storageAt (a := a) hs rfl hp
      subst a
      obtain ⟨e, he⟩ := ht.element hs rfl hp
      have htseg := segmented_base (n := n) hsel (.inl hs)
      have hinj := (hl.2.2.2.2.1 u htseg).1
      cases hd : descriptor store q with
      | none => simp [selStep, hd] at hx
      | some d =>
        obtain ⟨len, head, cap⟩ := d
        simp [selStep, hd] at hx
        subst sel'
        exact TargetAt.interval h hl hinj he hd (by simp [filledEnd, htseg])

/-- Follow one step of an argument to a selection outside every frozen value, a
measure included. The length of
selected entries is where `lengths` finds it. -/
theorem TypedArgument.follow {s : StepR Ty} (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v) (hl : LawfulCells c.tc)
    (hnp : namesPart p = false) (hr : rangeRejection c sa' p = none)
    (hsel : selectorRejection c p = none) (hs : p.steps[n]? = some s) (hnd : s ≠ .deref) (plain : s ≠ .content)
    (hp : ArgumentPoint c val store act (p.take n) u sel)
    (hw : stepTy c.tc u s = some w)
    (hx : selStep c.tc val store sel s = some sel') (out : sel'.inFrozen = false)
    (lengths : LengthsPlaced c val store rt act p)
    (h : PlacedAt c.tc store rt u sel) : PlacedAt c.tc store rt w sel' := by
  rcases h with h | ⟨q, rfl, word⟩
  · by_cases measure : ∃ i, s = .measure i
    · obtain ⟨i, rfl⟩ := measure
      have ty : c.tc.word = w := Option.some.inj hw
      subst w
      cases sel with
      | elems b es =>
        simp only [selStep] at hx
        split at hx
        · obtain rfl := Option.some.inj hx
          exact lengths n i b es hs hp.selection out
        · cases hx
      | one q =>
        have eq : Sel.one (q.below [i]) = sel' := Option.some.inj hx
        subst sel'
        exact ht.measureAt hl hs hp out h
    · exact Or.inl (ht.advance arg hl (fun i eq => measure ⟨i, eq⟩) hnp hr hsel hs hnd plain hp hw hx h)
  · obtain rfl := wordTyped_ty word.word
    exact (ht.wordEnd arg hl hs hnd plain hp hw).elim

omit [DecidableEq Ty] in
/-- The same sequence of typed prefixes drives a reference argument
and a copying update. At a reference variable the induction starts
after its referent step, with the actual selection held there. -/
theorem ArgumentPoint.propagate {target : Sel}
    (finish : ArgumentPoint c val store act p t target) (K : Ty → Sel → Prop)
    (start : Nat) (hlen : start ≤ p.steps.length)
    (hbase : ∀ u sel, ArgumentPoint c val store act (p.take start) u sel → K u sel)
    (advance : ∀ {n s u w sel sel'}, start ≤ n → p.steps[n]? = some s →
      ArgumentPoint c val store act (p.take n) u sel →
      stepTy c.tc u s = some w → selStep c.tc val store sel s = some sel' →
      K u sel → K w sel') : K t target := by
  have walk (m : Nat) (low : start ≤ m) (high : m ≤ p.steps.length) :
      ∀ u sel, ArgumentPoint c val store act (p.take m) u sel → K u sel := by
    induction m with
    | zero =>
      have eq : start = 0 := by omega
      subst start
      exact hbase
    | succ m ih =>
      by_cases eq : start = m + 1
      · subst start
        exact hbase
      intro w sel' hp'
      obtain ⟨u, sel, hp⟩ := finish.atPrefix m
      have hm : m < p.steps.length := by omega
      have hs : p.steps[m]? = some p.steps[m] := List.getElem?_eq_getElem hm
      have ext : p.take (m + 1) = (p.take m).extend [p.steps[m]] := by
        unfold RPlace.take RPlace.extend
        rw [List.take_add_one, hs] <;> rfl
      rw [ext] at hp'
      obtain ⟨hw, hx⟩ := hp.next hp'
      exact advance (by omega) hs hp hw hx (ih (by omega) (by omega) u sel hp)
  apply walk _ hlen (Nat.le_refl _) t target
  rw [show p.take p.steps.length = p by simp [RPlace.take]]
  exact finish

/-- What a written path selects shares its base. -/
theorem ArgumentPoint.sibs {u : Ty} (h : ArgumentPoint c val store act p u sel)
    (wf : rangesWellFormed store = true) : SibsO (some sel) := by
  have walk := ov_sibs_fold (tc := c.tc) (val := val) wf p.steps (ov_root_sibs (act := act) wf p.root).1
  have ends : p.steps.foldl (ovStep c.tc val store) (rootSel store act p.root) = some sel := h.selection
  rwa [ends] at walk

omit [DecidableEq Ty] in
/-- A step that selects outside every frozen value starts outside and enters
none. -/
private theorem step_unfrozen {tc : TypeCells Ty} {x y : Sel} {a : StepR Ty} (sibs : SibsO (some x))
    (h : selStep tc val store x a = some y) (ha : a ≠ .deref) (out : y.inFrozen = false) :
    x.inFrozen = false ∧ a ≠ .content := by
  have plain : a ≠ .content := by
    rintro rfl
    obtain ⟨o, rfl⟩ := RowOperands.selStep_enters h
    exact Bool.noConfusion (show true = false from out)
  refine ⟨?_, plain⟩
  have below : RowOperands.under x.storage.root x := by
    cases x with
    | one q => exact rfl
    | elems b es =>
      exact ⟨rfl, fun e he => by
        obtain ⟨k, rfl⟩ := sibs e he
        rfl⟩
  have root : (RowOperands.anchor y).root = x.storage.root :=
    RowOperands.under_anchor (RowOperands.selStep_under below ha plain h)
  have side : (RowOperands.anchor y).root.isFrozen = y.inFrozen := by cases y <;> rfl
  rw [root] at side
  exact side.trans out

/-- The start skips exactly the referent step, if present. All later
prefixes are typed in the same store in which the call takes its arguments.
The argument selects outside every frozen value, and so does each prefix. -/
theorem TypedArgument.fromBase (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v) (hl : LawfulCells c.tc)
    (hnp : namesPart p = false) (hr : rangeRejection c sa' p = none)
    (hsel : selectorRejection c p = none) (lengths : LengthsPlaced c val store rt act p)
    (wf : rangesWellFormed store = true) (out : ∀ x, v.sel? = some x → x.inFrozen = false)
    (start : Nat) (hlen : start ≤ p.steps.length)
    (hbase : ∀ u sel, ArgumentPoint c val store act (p.take start) u sel → sel.inFrozen = false →
      PlacedAt c.tc store rt u sel)
    (hnd : ∀ n s, start ≤ n → p.steps[n]? = some s → s ≠ .deref) :
    ReferenceAt c.tc store rt t v := by
  obtain ⟨u, htype, ha⟩ := ht.result
  obtain ⟨sel, hv, hs⟩ := arg.concrete
  have finish : ArgumentPoint c val store act p u sel := ⟨htype, hs⟩
  have result := finish.propagate (fun u x => x.inFrozen = false → PlacedAt c.tc store rt u x) start hlen hbase
    (fun lo step point ty pick prev side => by
      obtain ⟨before, plain⟩ := step_unfrozen (point.sibs wf) pick (hnd _ _ lo step) side
      exact ht.follow arg hl hnp hr hsel step (hnd _ _ lo step) plain point ty pick side lengths (prev before))
  exact ReferenceAt.forParameter ((result (out sel hv)).reference hv) arg ha

/-- A copy retains the old value at its destination. For the type
walk only the ancestors of that destination matter, even if an
intermediate selection represents a longer range. -/
def CopyAt (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (d : Place) (t : Ty) : Sel → Prop
  | .one q => q.covers d = true → typedAt tc s rt t q = true
  | .elems _ es => ∀ q ∈ es, q.covers d = true → ∀ e, tc.elem t = some e →
      typedAt tc s rt e q = true

variable {d q : Place} {old : Owned}

theorem copiedParent (read : store.get? d = some (.owned old))
    {path : Path} (under : (q.below path).covers d = true) :
    ∃ v, store.get? q = some (.owned v) ∧ ∃ w, v.at? path = some w := by
  obtain ⟨same, tail, eq⟩ := ov_covers_iff.mp under
  obtain ⟨root, found, deep⟩ := rel_get?_owned (r := d.root) (path := d.path) read
  rw [same] at found
  rw [← eq] at deep
  change root.at? ((q.path ++ path) ++ tail) = some old at deep
  rw [List.append_assoc, ov_at?_append] at deep
  obtain ⟨parent, get, rest⟩ := Option.bind_eq_some_iff.mp deep
  rw [ov_at?_append] at rest
  obtain ⟨v, hv, _⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨parent, rel_get?_of_root found get, v, hv⟩

/-- A position under a named constant is typed by its declaration alone. -/
private theorem constant_typed {tc : TypeCells Ty} {path : Path} {k : String}
    (root : q.root = .constant k) : typedAt tc store rt t (q.below path) = true := by
  obtain ⟨r, p⟩ := q
  change r = _ at root
  subst r
  rfl

theorem CopyAt.slot {tc : TypeCells Ty} (read : store.get? d = some (.owned old))
    (atBase : CopyAt tc store rt d u (.one q)) (k : Nat)
    (under : (q.below [Layout.slots, k]).covers d = true) (el : tc.elem u = some w)
    (steps : tc.primitive u = false ∧ tc.handle u = false) :
    typedAt tc store rt w (q.below [Layout.slots, k]) = true := by
  obtain ⟨v, get, _⟩ := copiedParent read under
  exact CallFill.typed_below (atBase (ov_covers_trans (ov_covers_below _ _) under)) get
    (by simp [typeAtPath, steps.1, steps.2, el])

theorem CopyAt.slots {tc : TypeCells Ty} {q : RunBase} {es : List Place}
    (read : store.get? d = some (.owned old)) (atBase : CopyAt tc store rt d u (.one q))
    (slots : SlotsOf q es) (steps : tc.primitive u = false ∧ tc.handle u = false) :
    CopyAt tc store rt d u (.elems q es) := by
  intro x mem under e el
  obtain ⟨k, rfl⟩ := slots x mem
  exact CopyAt.slot read atBase k under el steps

/-- `there` gives the destination's address: a field step above it leaves a
value with parts, not the entries of a map. -/
theorem CopyAt.advance {s : StepR Ty}
    (read : store.get? d = some (.owned old))
    (there : (∀ k, d.root ≠ .constant k) → ∃ e, RowEdit.addressTy c.tc store rt d = some e)
    (layout : argumentLayoutTyped c.tc c.body p = true)
    (tags : variantsProved (fun r => r.holds c.tc val store act) p = true)
    (kept : p.steps.any StepR.isMeasure = false) (hnp : namesPart p = false)
    (hs : p.steps[n]? = some s) (hnd : s ≠ .deref)
    (hp : ArgumentPoint c val store act (p.take n) u sel)
    (hw : stepTy c.tc u s = some w)
    (hx : selStep c.tc val store sel s = some sel') (nf : d.root.isFrozen = false)
    (h : CopyAt c.tc store rt d u sel) : CopyAt c.tc store rt d w sel' := by
  cases s with
  | deref => exact (hnd rfl).elim
  | part a k =>
    have bad : namesPart p = true := List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hs, rfl⟩
    rw [hnp] at bad
    contradiction
  | measure i => exact (List.any_eq_false.mp kept _ (List.mem_of_getElem? hs) rfl).elim
  | content =>
    obtain ⟨o, rfl⟩ := RowOperands.selStep_enters hx
    intro under
    rw [(ov_covers_iff.mp under).1] at nf
    cases nf
  | field i =>
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      have eq : Sel.one (q.below [i]) = sel' := Option.some.inj hx
      subst sel'
      intro under
      obtain ⟨hpr, hh, he, part⟩ := hp.field layout hs hw
      obtain ⟨v, get, child, present⟩ := copiedParent read under
      have cover := ov_covers_trans (ov_covers_below _ _) under
      cases v with
      | agg heap tag ps =>
        exact CallFill.typed_below (h cover) get
          (by simp [typeAtPath, hpr, hh, he, part heap tag ps])
      | keyed _ =>
        have root : d.root = q.root := (ov_covers_iff.mp cover).1
        by_cases const : ∃ k, q.root = .constant k
        · obtain ⟨k, eq⟩ := const
          exact constant_typed eq
        have named : ∀ k, q.root ≠ .constant k := fun k eq => const ⟨k, eq⟩
        obtain ⟨e, addr⟩ := there fun k eq => named k (root.symm.trans eq)
        have above := CallFill.address_prefix named (h cover) cover addr
        obtain ⟨v, get', part'⟩ := CallFill.address_part above he under addr
        obtain rfl := Held.owned.inj (Option.some.inj (get.symm.trans get'))
        simp [partTy] at part'
      | _ => simp [Owned.at?] at present
  | payload tag i =>
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      have eq : Sel.one (q.below [i]) = sel' := Option.some.inj hx
      subst sel'
      intro under
      obtain ⟨hpr, hh, he, _, _, get, part⟩ := hp.payload layout tags hs hw
      exact CallFill.typed_below (h (ov_covers_trans (ov_covers_below _ _) under)) get
        (by simp [typeAtPath, hpr, hh, he, part])
  | index a k =>
    cases sel with
    | elems b es =>
      change es[val k]?.map Sel.one = some sel' at hx
      obtain ⟨q, get, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact fun under => h q (List.mem_of_getElem? get) under w hw
    | one q =>
      cases hd : descriptor store q with
      | none => simp [selStep, hd] at hx
      | some triple =>
        obtain ⟨len, head, cap⟩ := triple
        rw [ov_sel_index hd] at hx
        obtain rfl := Option.some.inj hx
        exact fun under => CopyAt.slot read h _ under hw (hp.elemBase layout hs rfl)
  | key i =>
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      rcases ov_sel_key (tc := c.tc) (val := val) (st := store) q i with no | pick
      · rw [no] at hx; contradiction
      rw [pick] at hx
      obtain rfl := Option.some.inj hx
      exact fun under => CopyAt.slot read h _ under hw (hp.elemBase layout hs rfl)
  | keys i =>
    have ew : u = w := Option.some.inj hw
    subst w
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      rcases ov_sel_keys (tc := c.tc) (val := val) (st := store) q i with no | ⟨es, pick, slots, _⟩
      · rw [no] at hx; contradiction
      rw [pick] at hx
      obtain rfl := Option.some.inj hx
      exact CopyAt.slots read h slots (hp.elemBase layout hs rfl)
  | segment a k =>
    have ew : u = w := Option.some.inj hw
    subst w
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      rcases ov_sel_segment (tc := c.tc) (val := val) (st := store) q a k with
        no | ⟨head, cap, lo, hi, pick⟩
      · rw [no] at hx; contradiction
      rw [pick] at hx
      obtain rfl := Option.some.inj hx
      exact CopyAt.slots read h (ov_slotsOf_slotPlaces _ _ _ _ _) (hp.elemBase layout hs rfl)
  | range a lo hi =>
    have ew : u = w := Option.some.inj hw
    subst w
    cases sel with
    | elems b es =>
      simp only [selStep] at hx
      split at hx
      · cases hx
      · obtain rfl := Option.some.inj hx
        have sub : ((es.drop (val lo)).take (val hi - val lo)).Sublist es :=
          (List.take_sublist _ _).trans (List.drop_sublist _ _)
        exact fun x mem => h x (sub.subset mem)
    | one q =>
      cases hd : descriptor store q with
      | none => simp [selStep, hd] at hx
      | some triple =>
        obtain ⟨len, head, cap⟩ := triple
        simp [selStep, hd] at hx
        subst sel'
        exact CopyAt.slots read h (ov_slotsOf_slotPlaces _ _ _ _ _) (hp.elemBase layout hs rfl)
  | page a _ | segAll a =>
    have ew : u = w := Option.some.inj hw
    subst w
    cases sel with
    | elems _ _ => cases hx
    | one q =>
      cases hd : descriptor store q with
      | none => simp [selStep, hd] at hx
      | some triple =>
        obtain ⟨len, head, cap⟩ := triple
        simp [selStep, hd] at hx
        subst sel'
        exact CopyAt.slots read h (ov_slotsOf_slotPlaces _ _ _ _ _) (hp.elemBase layout hs rfl)

theorem copiedPosition (read : store.get? d = some (.owned old)) (nf : d.root.isFrozen = false)
    (there : (∀ k, d.root ≠ .constant k) → ∃ e, RowEdit.addressTy c.tc store rt d = some e)
    (ty : c.body.placeTy c.tc p = some t)
    (layout : argumentLayoutTyped c.tc c.body p = true)
    (tags : variantsProved (fun r => r.holds c.tc val store act) p = true)
    (kept : p.steps.any StepR.isMeasure = false) (hnp : namesPart p = false)
    (pick : resolvePlace c.tc c.body val store act p = some (.one d))
    (start : Nat) (hlen : start ≤ p.steps.length)
    (hbase : ∀ u sel, ArgumentPoint c val store act (p.take start) u sel →
      CopyAt c.tc store rt d u sel)
    (hnd : ∀ n s, start ≤ n → p.steps[n]? = some s → s ≠ .deref) :
    typedAt c.tc store rt t d = true := by
  have finish : ArgumentPoint c val store act p t (.one d) :=
    ⟨ty, concretize_of_resolvePlace pick⟩
  have result := finish.propagate (CopyAt c.tc store rt d) start hlen hbase
    (fun lo step point a b prev =>
      CopyAt.advance read there layout tags kept hnp step (hnd _ _ lo step) point a b nf prev)
  exact result (ov_covers_refl _)

end

/-- What a call asks of the value it passes for an argument of a parameter of
type `t`. -/
def ArgumentMatch (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId)
    (sa : AState Ty) (t : Ty) (v : Held) : Arg Ty → Prop
  | .own _ => ∃ w, v = .owned w ∧ fitsTy c.tc t w = true
  | .ref p => SelectedArgument c val store act sa p v ∧
      (v.base.isNone || (c.tc.rangeElem? t).isSome) = true

theorem argsMatch_at {ts : List Ty} {vs : List Held} {i : Nat} {t : Ty} {a : Arg Ty} {v : Held}
    (hm : argsMatch c val store act sa ts written vs = true)
    (ht : ts[i]? = some t) (ha : written[i]? = some a) (hv : vs[i]? = some v) :
    ArgumentMatch c val store act sa t v a := by
  induction ts generalizing written vs i with
  | nil => simp at ht
  | cons u us ih =>
    cases written with
    | nil => simp at ha
    | cons arg rest =>
      cases vs with
      | nil => simp at hv
      | cons w ws =>
        cases i with
        | succ j =>
          refine ih (i := j) (written := rest) (vs := ws) ?_ ht ha hv
          cases arg with
          | own _ =>
            cases w <;> simp only [argsMatch, Bool.and_eq_true] at hm <;> exact hm.2
          | ref _ =>
            simp only [argsMatch, Bool.and_eq_true] at hm
            exact hm.2
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ht ha hv
          subst u
          subst arg
          subst w
          cases a with
          | own _ =>
            cases v <;> simp only [argsMatch, Bool.and_eq_true] at hm
            · exact ⟨_, rfl, hm.1⟩
            · cases hm.1
            · cases hm.1
          | ref p =>
            simp only [argsMatch, Bool.and_eq_true] at hm
            obtain ⟨⟨⟨⟨⟨hk, hl⟩, hb⟩, hv⟩, hs, keys, _⟩, _⟩ := hm
            have exactSel : ∃ sel, resolveFormation c val store act [] p = some sel ∧ v.sel? = some sel := by
              cases he : resolveFormation c val store act [] p with
              | none => simp [he] at hs
              | some sel =>
                refine ⟨sel, rfl, ?_⟩
                cases v <;> cases sel <;> simp [he, Held.selects, Held.sel?] at hs ⊢ <;> grind
            obtain ⟨sel, formed, held⟩ := exactSel
            refine ⟨⟨?_, formed.trans held.symm, beq_iff_eq.mp keys, hb, hv, sel, held,
              concretize_of_resolvePlace (resolvePlace_of_formation formed)⟩, hk⟩
            · cases he : v.targets with
              | none => simp [he] at hl
              | some ts =>
                simp only [he, List.any_eq_true] at hl
                obtain ⟨l, hmem, hh⟩ := hl
                exact ⟨ts, l, rfl, hmem, hh⟩

/-- The accumulator of `callStep`. A move in an earlier argument can
change the state in which a later reference is formed. -/
abbrev checkActual (c : Ctx Ty) :
    AState Ty × List OwnRejection → Arg Ty → AState Ty × List OwnRejection :=
  fun (s, rs) a =>
    match a with
    | .own l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')
    | .ref p => (s, rs ++ (formationRejection c s p).toList)

/-- Earlier arguments may consume a binding or invalidate a reference.
They introduce neither live bindings nor valid holders, and leave the
targets used for static resolution in place. -/
structure EarlierSources (before after : AState Ty) : Prop where
  live : ∀ x ∈ after.live, x ∈ before.live
  valid : ∀ g ∈ after.holders, g.invalid = none → g ∈ before.holders
  targets : ∀ x, (after.holders.find? (·.name == x)).map Holder.targets =
    (before.holders.find? (·.name == x)).map Holder.targets

omit [DecidableEq Ty] in
theorem EarlierSources.refl (a : AState Ty) : EarlierSources a a :=
  ⟨fun _ h => h, fun _ h _ => h, fun _ => rfl⟩

omit [DecidableEq Ty] in
theorem EarlierSources.resolve_eq {a : AState Ty} (h : EarlierSources sa a) (p : RPlace Ty) :
    resolve a p = resolve sa p := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding x =>
    cases steps with
    | nil => rfl
    | cons s rest =>
      cases s with
      | deref =>
        have ht := h.targets x
        cases ha : a.holders.find? (·.name == x) <;> cases hs : sa.holders.find? (·.name == x) <;>
          simp [resolve, ha, hs] at ht ⊢
        rw [ht]
      | _ => rfl
  | _ => rfl

omit [DecidableEq Ty] in
theorem EarlierSources.kill {a : AState Ty} (h : EarlierSources sa a) (x : String) :
    EarlierSources sa (a.kill x) :=
  ⟨fun y hy => h.live y (List.mem_of_mem_erase hy), h.valid, h.targets⟩

theorem EarlierSources.invalidate {a : AState Ty} (h : EarlierSources sa a)
    (c : Ctx Ty) (e : InvEv (Loc Ty) String) (why : String) :
    EarlierSources sa (a.invalidate c e why) := by
  refine ⟨h.live, ?_, ?_⟩
  · intro g hg hv
    obtain ⟨g', hg', he⟩ := List.mem_map.mp hg
    split at he
    · subst g
      cases hv
    · subst g
      exact h.valid g' hg' hv
  · intro x
    refine Eq.trans ?_ (h.targets x)
    let mark := fun g : Holder Ty =>
      if g.invalid.isNone && g.endedBy c e then
        { g with invalid := some why } else g
    have name (g : Holder Ty) : (mark g).name = g.name := by unfold mark; split <;> rfl
    have same (g : Holder Ty) : (mark g).targets = g.targets := by unfold mark; split <;> rfl
    change ((a.holders.map mark).find? (·.name == x)).map Holder.targets = _
    simp [Function.comp_def, name, same]

omit [DecidableEq Ty] in
theorem EarlierSources.recordWrite {a : AState Ty} (h : EarlierSources sa a)
    (ws : List (Loc Ty)) : EarlierSources sa (a.recordWrite ws) :=
  ⟨h.live, h.valid, h.targets⟩

theorem EarlierSources.consume {a : AState Ty} (h : EarlierSources sa a)
    (c : Ctx Ty) (p : RPlace Ty) : EarlierSources sa (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · exact ((h.invalidate _ _ _).kill _).recordWrite _
  · dsimp only
    exact (Joins.fold_inv (EarlierSources sa) h (fun _ ha _ _ => ha.invalidate _ _ _)).recordWrite _

theorem EarlierSources.leaf {a : AState Ty} (h : EarlierSources sa a)
    (c : Ctx Ty) (l : Leaf Ty) : EarlierSources sa (useLeaf c a l).1 := by
  cases l with
  | lit => exact h
  | use p sp =>
    simp only [useLeaf]
    split
    · exact h
    · cases sp with
      | bare => exact h
      | move =>
        cases consumeRejection c p <;>
          cases countedRejection c c.counted ((resolve a p).map Loc.root) <;>
          first | exact h | exact h.consume c p

private theorem earlier_sources (c : Ctx Ty) (sa : AState Ty) (xs : List (Arg Ty)) :
    EarlierSources sa (xs.foldl (checkActual c) (sa, [])).1 := by
  apply Joins.fold_inv (fun acc : AState Ty × List OwnRejection => EarlierSources sa acc.1)
  · exact .refl _
  rintro ⟨a, rs⟩ ha arg _
  cases arg with
  | own l => exact EarlierSources.leaf ha c l
  | ref _ => exact ha

theorem EarlierSources.write {a : AState Ty} (h : EarlierSources sa a)
    (c : Ctx Ty) (p : RPlace Ty) : EarlierSources sa (writeEffect c a p) := by
  unfold writeEffect
  dsimp only
  split
  · exact h.recordWrite _
  · exact (Joins.fold_inv (EarlierSources sa) h (fun _ ha _ _ => ha.invalidate _ _ _)).recordWrite _

private theorem earlier_writes (c : Ctx Ty) (a : AState Ty) (ws : List (RPlace Ty)) :
    EarlierSources a (ws.foldl (writeEffect c) a) :=
  Joins.fold_inv (EarlierSources a) (.refl a) (fun _ h p _ => h.write c p)

/-- A structural write tests every resolution against every possible target
and every location a holder's key sets and handles are selected at. A holder that
survives that fold passed each test. -/
theorem survivesWrite {g : Holder Ty} {p : RPlace Ty}
    (hg : g ∈ (writeEffect c sa p).holders) (hv : g.invalid = none)
    (structural : ((c.body.placeTy c.tc p).map c.tc.primitive).getD false = false) :
    ∀ w ∈ resolve sa p, (∀ l ∈ g.targets, mayProperPrefixAt c w l = false) ∧
      ∀ k ∈ g.supports, mayPrefixOrSelf c.tc c.proves w k = false := by
  simp only [writeEffect, structural, Bool.false_eq_true, ↓reduceIte] at hg
  let step := fun (s : AState Ty) w =>
    s.invalidate c (.write w) "a write of a proper prefix of its path"
  refine (Joins.fold_back (f := step) (init := sa) (xs := resolve sa p)
    (fun s => g ∈ s.holders)
    (fun w => (∀ l ∈ g.targets, mayProperPrefixAt c w l = false) ∧
      ∀ k ∈ g.supports, mayPrefixOrSelf c.tc c.proves w k = false) ?_ hg).2
  intro s w mem
  simp only [step, AState.invalidate] at mem
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
  split at eq
  · subst g
    cases hv
  · rename_i no
    subst g
    have kept : y.endedBy c (.write w) = false := by simpa [hv] using no
    unfold Holder.endedBy at kept
    obtain ⟨miss, keys⟩ := Bool.or_eq_false_iff.mp kept
    refine ⟨hy, fun l hl => ?_, fun k hk => ?_⟩
    · simpa [invalidates, staticRel] using List.any_eq_false.mp miss l hl
    · simpa [invalidates, staticRel] using List.any_eq_false.mp keys k hk

/-- Keep the distinction between a primitive store and a structural
write when reading the caller's validity test. -/
def PassedWrite (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (g : Holder Ty) : Prop :=
  ((c.body.placeTy c.tc p).map c.tc.primitive).getD false = false →
    ∀ w ∈ resolve a p, (∀ l ∈ g.targets, mayProperPrefixAt c w l = false) ∧
      ∀ k ∈ g.supports, mayPrefixOrSelf c.tc c.proves w k = false

abbrev callWindow (c : Ctx Ty) : AState Ty → RPlace Ty × Ty × WindowChange → AState Ty :=
  fun s (x, w, k) => endWindowRefs c s x w fun xl t =>
    callKeeps c s k xl t

private theorem earlier_windows (c : Ctx Ty) (a : AState Ty) (ws : List (RPlace Ty)) :
    EarlierSources a ((windowChanges c ws).foldl (callWindow c) a) := by
  refine Joins.fold_inv (EarlierSources a) (.refl a) ?_
  rintro s h ⟨x, w, k⟩ _
  simp only [callWindow, endWindowRefs]
  exact (Joins.fold_inv (EarlierSources a) h (fun _ ha _ _ => ha.invalidate _ _ _)).recordWrite _

omit [DecidableEq Ty] in
theorem EarlierSources.trans {a a' : AState Ty} (h : EarlierSources sa a) (h' : EarlierSources a a') :
    EarlierSources sa a' :=
  ⟨fun x hx => h.live x (h'.live x hx), fun g hg hv => h.valid g (h'.valid g hg hv) hv,
    fun x => (h'.targets x).trans (h.targets x)⟩

private theorem earlier_call (c : Ctx Ty) (sa : AState Ty) (written : List (Arg Ty)) (ws : List (RPlace Ty)) :
    EarlierSources sa (callStep c sa written ws []).1 :=
  ((earlier_sources c sa written).trans (earlier_writes c _ ws)).trans (earlier_windows c _ ws)

private theorem survivesCall {g : Holder Ty} {ws : List (RPlace Ty)} {dest : List String}
    (hg : g ∈ (callStep c sa written ws dest).1.holders) (hv : g.invalid = none) :
    g ∈ sa.holders ∧ ∀ p ∈ ws, PassedWrite c sa p g := by
  let input := (written.foldl (checkActual c) (sa, [])).1
  let output := ws.foldl (writeEffect c) input
  have after : g ∈ output.holders := by
    have prev := earlier_windows c output ws
    have bound : ∀ z ∈ (callStep c sa written ws dest).1.holders, z.invalid = none →
        z ∈ ((windowChanges c ws).foldl (callWindow c) output).holders :=
      Joins.fold_inv (xs := dest) (f := fun s x => (writeEffect c s (wholeOf x)).bind x)
        (fun s : AState Ty => ∀ z ∈ s.holders, z.invalid = none →
          z ∈ ((windowChanges c ws).foldl (callWindow c) output).holders)
        (fun _ mem _ => mem)
        (fun s kept x _ z mem valid => kept z (((EarlierSources.refl s).write c (wholeOf x)).valid z mem valid) valid)
    exact prev.valid g (bound g hg hv) hv
  have args : EarlierSources sa input := earlier_sources c sa written
  refine ⟨args.valid g ((earlier_writes c input ws).valid g after hv) hv, ?_⟩
  intro p hp structural
  obtain ⟨left, right, eq⟩ := List.append_of_mem hp
  unfold output at after
  rw [eq, List.foldl_append, List.foldl_cons] at after
  have mem := (earlier_writes c _ right).valid g after hv
  rw [← args.resolve_eq p, ← (earlier_writes c input left).resolve_eq p]
  exact survivesWrite mem hv structural

theorem survivesEvent {g : Holder Ty} {ws : List (RPlace Ty)} {e : Ev Ty} {fn : Nat}
    (hc : e.callee = some (fn, ws)) (ok : (evStep c sa e).2 = [])
    (hg : g ∈ (evStep c sa e).1.holders) (hv : g.invalid = none) :
    g ∈ sa.holders ∧ ∀ p ∈ ws, PassedWrite c sa p g := by
  cases e with
  | call fn' args writes dest tail =>
    cases tail <;> simp [Ev.callee] at hc
    obtain ⟨_, eq⟩ := hc
    subst ws
    exact survivesCall (c := c) (sa := sa) (written := args) (dest := dest) hg hv
  | update p fn' args writes =>
    simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨_, eq⟩ := hc
    subst ws
    simp only [evStep] at hg ok
    split at hg
    · rename_i rejected
      simp [rejected] at ok
    · cases h : callStep c sa args writes [] with
      | mk a rs =>
        simp only [h] at hg
        have before : g ∈ a.holders := by
          split at hg
          · exact hg
          · exact ((EarlierSources.refl a).write c p).valid g hg hv
        exact survivesCall (c := c) (sa := sa) (written := args) (dest := [])
          (by rw [h]; exact before) hv
  | _ => cases hc

theorem updateReady {p : RPlace Ty} {fn : Nat} {ws : List (RPlace Ty)}
    (ok : (evStep c sa (.update p fn written ws)).2 = []) : FirstEvent.Ready c sa p := by
  apply FirstEvent.access
  cases check : accessRejection c sa p with
  | none => rfl
  | some _ => simp [evStep, check] at ok

/-- The update writes its target after applying the callee's effects.
Those effects and the intervening moves can invalidate holders but
cannot change the locations tested by this last write. -/
theorem survivesUpdate {g : Holder Ty} {p : RPlace Ty} {fn : Nat}
    {ws : List (RPlace Ty)}
    (ok : (evStep c sa (.update p fn written ws)).2 = [])
    (hg : g ∈ (evStep c sa (.update p fn written ws)).1.holders) (hv : g.invalid = none) :
    g ∈ sa.holders ∧ PassedWrite c sa p g := by
  have same : resolve (callStep c sa written ws []).1 p = resolve sa p := (earlier_call c sa written ws).resolve_eq p
  have survives := survivesEvent (e := .update p fn written ws) (fn := fn) (ws := ws) rfl ok hg hv
  refine ⟨survives.1, ?_⟩
  have after : g ∈ (writeEffect c (callStep c sa written ws []).1 p).holders := by
    simp only [evStep] at hg ok
    split at hg
    · rename_i rejected
      simp [rejected] at ok
    · rename_i allowed
      cases h : callStep c sa written ws [] with
      | mk a rs =>
        simp only [h] at hg
        split at hg
        · rename_i rejected
          simp [allowed, h, rejected] at ok
        · exact hg
  intro structural
  rw [← same]
  exact survivesWrite after hv structural

private theorem actuals_clean {acc : AState Ty × List OwnRejection}
    (h : (written.foldl (checkActual c) acc).2 = []) : acc.2 = [] := by
  induction written generalizing acc with
  | nil => exact h
  | cons a rest ih =>
    have hx := ih (acc := checkActual c acc a) h
    obtain ⟨s, rs⟩ := acc
    cases a with
    | ref p => exact (List.append_eq_nil_iff.mp hx).1
    | own l =>
      cases he : useLeaf c s l with
      | mk s' rs' =>
        simp only [he] at hx
        exact (List.append_eq_nil_iff.mp hx).1

private theorem move_accepted {acc : AState Ty × List OwnRejection} {p : RPlace Ty}
    (h : (written.foldl (checkActual c) acc).2 = [])
    (member : Arg.own (.use p .move) ∈ written) : consumeRejection c p = none := by
  induction written generalizing acc with
  | nil => cases member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨s, rs⟩ := acc
      have clean := actuals_clean (c := c) (written := rest)
        (acc := checkActual c (s, rs) (.own (.use p .move))) h
      cases reject : consumeRejection c p with
      | none => rfl
      | some bad =>
        cases access : accessRejection c s p <;> simp [useLeaf, access, reject] at clean
    · exact ih (acc := checkActual c acc a) h later

private theorem actual_formed {acc : AState Ty × List OwnRejection}
    {i : Nat} {p : RPlace Ty} (h : (written.foldl (checkActual c) acc).2 = [])
    (hi : written[i]? = some (.ref p)) :
    formationRejection c ((written.take i).foldl (checkActual c) acc).1 p = none := by
  induction written generalizing acc i with
  | nil => cases hi
  | cons a rest ih =>
    cases i with
    | zero =>
      have ha : a = .ref p := Option.some.inj hi
      subst a
      obtain ⟨s, rs⟩ := acc
      have hr := actuals_clean (c := c) (written := rest) (acc := checkActual c (s, rs) (.ref p)) h
      have hn : (formationRejection c s p).toList = [] := (List.append_eq_nil_iff.mp hr).2
      change formationRejection c s p = none
      cases he : formationRejection c s p <;> simp [he] at hn ⊢
    | succ i =>
      rw [List.take_succ_cons, List.foldl_cons]
      exact ih (acc := checkActual c acc a) (i := i) h hi

theorem call_actuals {ws : List (RPlace Ty)} {dest : List String}
    (h : (callStep c sa written ws dest).2 = []) :
    (written.foldl (checkActual c) (sa, [])).2 = [] := by
  unfold callStep at h
  exact (List.append_eq_nil_iff.mp h).1

theorem update_actuals {target : RPlace Ty} {f : Nat} {ws : List (RPlace Ty)}
    (h : (evStep c sa (.update target f written ws)).2 = []) :
    (written.foldl (checkActual c) (sa, [])).2 = [] := by
  apply call_actuals (ws := ws) (dest := [])
  cases he : callStep c sa written ws [] with
  | mk s rs =>
    simp only [evStep, he] at h
    split at h
    · cases h
    · split at h
      · exact (List.append_eq_nil_iff.mp h).1
      · exact h

structure CheckedCall (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (sa : AState Ty) (b : Body Ty) (args : List (String × Held))
    (written : List (Arg Ty)) (off : Nat) : Prop where
  typed : argsTyped c.tc c.body b written off = true
  accepted : (written.foldl (checkActual c) (sa, [])).2 = []
  leading : ∀ k < off, ∀ t v, (b.params.map (·.2.1))[k]? = some t →
    ((args.take b.params.length).map Prod.snd)[k]? = some v →
    ∃ w, v = .owned w ∧ fitsTy c.tc t w = true
  rest : argsMatch c val store act sa ((b.params.map (·.2.1)).drop off) written
    (((args.take b.params.length).map Prod.snd).drop off) = true

theorem CheckedCall.formation (h : CheckedCall c val st store act sa b args written off)
    {i : Nat} {p : RPlace Ty} (hi : written[i]? = some (.ref p)) :
    let s := ((written.take i).foldl (checkActual c) (sa, [])).1
    namesPart p = false ∧ accessRejection c s p = none ∧
      rangeRejection c s p = none ∧ selectorRejection c p = none := by
  have hf := actual_formed h.accepted hi
  unfold formationRejection at hf
  dsimp only
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · rename_i ha
      split at hf
      · cases hf
      · split at hf
        · cases hf
        · rename_i hr
          have hs : selectorRejection c p = none := by
            cases hs : selectorRejection c p with
            | none => rfl
            | some r => rw [hs] at hf; simp [Option.orElse] at hf
          refine ⟨?_, ha, hr, hs⟩
          cases hn : namesPart p with
          | false => rfl
          | true => simp [accessRejection, placeRejection, hn] at ha

inductive ArgumentOrigin (b : Body Ty) (a : AState Ty) : RPlace Ty → Prop where
  | own (x : String) (t : Ty) (xs : List (StepR Ty)) (hd : b.decl? x = some (t, .own))
      (hl : x ∈ a.live) (hn : .deref ∉ xs) : ArgumentOrigin b a ⟨.binding x, xs⟩
  | holder (g : Holder Ty) (t : Ty) (xs : List (StepR Ty)) (hd : b.decl? g.name = some (t, .ref))
      (hg : g ∈ a.holders) (hv : g.invalid = none) (hn : .deref ∉ xs)
      (resolved : resolve a ⟨.binding g.name, .deref :: xs⟩ = g.targets.map (·.extend xs)) :
      ArgumentOrigin b a ⟨.binding g.name, .deref :: xs⟩
  | constant (x : String) (t : Ty) (xs : List (StepR Ty))
      (hd : b.consts.find? (·.1 == x) = some (x, t)) (hn : .deref ∉ xs) :
      ArgumentOrigin b a ⟨.constant x, xs⟩

omit [DecidableEq Ty] in
/-- A place without a referent step stands on no reference's key sets but a
parameter's. -/
theorem direct_selectors {r : SRoot} {xs : List (StepR Ty)} (nd : .deref ∉ xs)
    (named : ∀ x, r ≠ .refParam x) : pathSelectors store act (fun _ => none) ⟨r, xs⟩ = [] := by
  cases r with
  | refParam x => exact absurd rfl (named x)
  | binding x =>
    cases xs with
    | nil => rfl
    | cons a _ =>
      cases a with
      | deref => exact absurd List.mem_cons_self nd
      | _ => rfl
  | _ => cases xs <;> rfl

/-- Match the source check to the actual argument and carry that
same selection to the boundary used by the overlap comparison, with the checks
of its steps and each key set and handle it records. -/
theorem ArgumentOrigin.replay [Code C P] {d : RowDone C P Ty}
    {pre : List (Ev Ty)} {prior : List RowEvent} {i j k : Nat} {p : RPlace Ty} {v : Held}
    {s now : Store} {z : Sel} {rt : Root → Option Ty}
    (origin : ArgumentOrigin d.b sa p) (cut : d.boundary pre s prior)
    (eval : CallReplay.Evaluation d rt i j k s now store) (law : LawfulCells d.R.tc)
    (fresh : RowEdit.fresh d.context val d.m.store now rt d.f.act (d.captures pre).refs p = some z)
    (arg : SelectedArgument d.context val store d.f.act sa p v) :
    v.sel? = some z ∧ resolveFormation d.context val s d.f.act [] p = v.sel? ∧
      ArgumentWalk d.context val s d.f.act p v ∧ CallReplay.LengthsHeld d.R.tc val s rt d.f.act p ∧
      RowEdit.fresh d.context val s s rt d.f.act [] p = some z ∧
      (∀ k ∈ v.selectors, k ∈ formedSelectors d.R.tc d.b val s d.f.act p) ∧
      ∀ name xs, p = ⟨.binding name, .deref :: xs⟩ →
        s.root? (.binding d.f.act name) = store.root? (.binding d.f.act name) := by
  have suffix := RowBinding.fresh_suffix fresh
  obtain ⟨y, held, _⟩ := arg.walk.concrete
  have last := arg.formed.trans held
  have result : z = y ∧ resolveFormation d.context val s d.f.act [] p = some y ∧
      CallReplay.Checked d.R.tc val s rt d.f.act p y ∧ CallReplay.Replayed d val rt s store p y := by
    cases origin with
    | own x _ xs _ _ nd =>
      exact eval.direct (p := ⟨.binding x, xs⟩) (x := .one (Place.binding d.f.act x))
        law nd (fun _ => rfl) fresh last
    | constant x _ xs _ nd =>
      exact eval.direct (p := ⟨.constant x, xs⟩) (x := .one ⟨.constant x, []⟩)
        law nd (fun _ => rfl) fresh last
    | holder g _ xs hd _ _ nd _ =>
      exact eval.through (name := g.name) law cut (by simp [Body.isRef, hd]) nd fresh last
  obtain ⟨rfl, formed, checked, x, atCall, atCut, walk, back⟩ := result
  have starts : ∀ name xs, p = ⟨.binding name, .deref :: xs⟩ →
      s.root? (.binding d.f.act name) = store.root? (.binding d.f.act name) := by
    intro name ys eq
    cases origin with
    | own _ _ _ _ _ plain | constant _ _ _ _ plain =>
      cases eq <;> exact absurd List.mem_cons_self plain
    | holder g _ xs hd _ _ _ _ =>
      cases eq
      have hh : holderOf d.context ⟨.binding g.name, .deref :: ys⟩ = some g.name := by
        have hr : d.context.body.isRef g.name = true := by
          show d.b.isRef g.name = true
          simp [Body.isRef, hd]
        simp [holderOf, hr]
      unfold RowOperands.startSel at atCall
      rw [hh] at atCall
      change (store.root? (.binding d.f.act g.name)).bind Held.sel? = some x at atCall
      obtain ⟨h, stored, sel⟩ := Option.bind_eq_some_iff.mp atCall
      have ref : h.sel? ≠ none := by rw [sel]; simp
      have middle := eval.last.reference (fun a lo hi => (eval.following a lo hi).imp_right And.right) stored ref
      have before := eval.first.reference (fun a lo hi => (eval.preceding a lo hi).imp_right CallReplay.Clear.put)
        middle ref
      exact before.trans stored.symm
  refine ⟨held, formed.trans held.symm, ArgumentWalk.of_checked checked held, checked.lengths, ?_, fun k hk => ?_,
    starts⟩
  · unfold RowEdit.fresh
    rw [RowOperands.resolve_split, RowOperands.start_same, atCut]
    exact walk
  rw [arg.keys] at hk
  rcases List.mem_append.mp hk with own | crossed
  · refine List.mem_append_left _ ?_
    cases origin with
    | own _ _ _ _ _ plain | constant _ _ _ _ plain =>
      rw [direct_selectors plain (fun _ eq => by cases eq)] at own
      cases own
    | holder g _ xs _ _ _ _ _ =>
      show k ∈ ((s.root? (.binding d.f.act g.name)).map Held.selectors).getD []
      rw [starts _ _ rfl]
      exact own
  · exact List.mem_append_right _ (RowOperands.crossed_back suffix atCall atCut
      (fun front rest q cut => back front (.content :: rest) q cut) crossed)

private theorem no_referent {xs : List (StepR Ty)} (hn : (!xs.contains .deref) = true) :
    .deref ∉ xs := by
  intro hm
  rw [List.contains_iff_mem.mpr hm] at hn
  cases hn

/-- Recover the live binding or valid holder before evaluating the
arguments, even though formation was checked after the earlier ones. -/
theorem CheckedCall.origin (h : CheckedCall c val st store act sa b args written off)
    {i : Nat} {p : RPlace Ty} {v : Held} {t : Ty} (hi : written[i]? = some (.ref p))
    (ht : TypedArgument c t p) (arg : SelectedArgument c val store act sa p v) :
    ArgumentOrigin c.body sa p := by
  let s := ((written.take i).foldl (checkActual c) (sa, [])).1
  have earlier : EarlierSources sa s := earlier_sources c sa (written.take i)
  obtain ⟨hnp, ha, _, _⟩ := h.formation hi
  replace ha : placeRejection c s p = none := access_placed ha
  have hf := ht.referent
  obtain ⟨u, sel, hp⟩ := arg.walk.point ht 0
  have hy := hp.type
  obtain ⟨root, xs⟩ := p
  cases root with
  | refParam x => cases xs <;> simp [argumentReferentTyped] at hf
  | state x => simp [RPlace.take, Body.placeTy] at hy
  | constant x =>
    have hn : .deref ∉ xs := no_referent (xs := xs) hf
    cases hd : c.body.consts.find? (·.1 == x) with
    | none => simp [RPlace.take, Body.placeTy, hd] at hy
    | some z =>
      obtain ⟨y, t⟩ := z
      have eq : y = x := by simpa using List.find?_some hd
      subst y
      exact .constant x t xs hd hn
  | binding x =>
    by_cases via : ∃ rest, xs = .deref :: rest
    · obtain ⟨rest, rfl⟩ := via
      change (c.body.isRef x && !rest.contains .deref) = true at hf
      obtain ⟨hr, hnd⟩ := Bool.and_eq_true_iff.mp hf
      simp only [placeRejection, hnp, holderOf, hr, Bool.false_eq_true, ↓reduceIte] at ha
      cases hg : s.holders.find? (·.name == x) with
      | none => simp [hg] at ha
      | some g =>
        have hx : g.name = x := by simpa using List.find?_some hg
        have hv : g.invalid = none := by
          cases he : g.invalid with
          | none => rfl
          | some why => simp [hg, he] at ha
        have hm := earlier.valid g (List.mem_of_find?_eq_some hg) hv
        subst x
        cases hd : c.body.decl? g.name with
        | none => simp [Body.isRef, hd] at hr
        | some decl =>
          obtain ⟨ty, mode⟩ := decl
          have hm' : mode = .ref := by simpa [Body.isRef, hd] using hr
          subst mode
          refine .holder g ty rest hd hm hv (no_referent hnd) ?_
          rw [← earlier.resolve_eq]
          simp [resolve, hg]
    · have own : (c.body.isOwn x && !xs.contains .deref) = true := by
        cases xs with
        | nil => exact hf
        | cons step rest =>
          cases step with
          | deref => exact False.elim (via ⟨rest, rfl⟩)
          | _ => exact hf
      have hh : holderOf c ⟨.binding x, xs⟩ = none := by
        cases xs with
        | nil => rfl
        | cons step rest =>
          cases step with
          | deref => exact False.elim (via ⟨rest, rfl⟩)
          | _ => rfl
      have ho : ownRoot c ⟨.binding x, xs⟩ = some x := by simp only [ownRoot, own, ↓reduceIte]
      have hl : x ∈ s.live := by
        cases hc : s.live.contains x with
        | true => exact List.contains_iff_mem.mp hc
        | false => simp only [placeRejection, hnp, hh, deadUseRejection, ho, hc,
            Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at ha
      obtain ⟨hb, hnd⟩ := Bool.and_eq_true_iff.mp own
      cases hd : c.body.decl? x with
      | none => simp [Body.isOwn, hd] at hb
      | some decl =>
        obtain ⟨ty, mode⟩ := decl
        have hm : mode = .own := by simpa [Body.isOwn, hd] using hb
        subst mode
        exact .own x ty xs hd (earlier.live _ hl) (no_referent hnd)

omit [DecidableEq Ty] in
theorem ArgumentOrigin.live {p : RPlace Ty} {l : Loc Ty} {name : String}
    (origin : ArgumentOrigin b sa p) (loc : l ∈ resolve sa p) (root : l.root = .binding name)
    (held : ∀ g ∈ sa.holders, g.invalid = none → ∀ r ∈ g.targets,
      r.root = .binding name → name ∈ sa.live) : name ∈ sa.live := by
  cases origin with
  | own x t xs hd live nd =>
    have eq : resolve sa ⟨.binding x, xs⟩ = [.path ⟨.binding x, xs⟩] := by
      cases xs with
      | nil => rfl
      | cons s rest =>
        cases s with
        | deref => exact (nd List.mem_cons_self).elim
        | _ => rfl
    rw [eq] at loc
    rw [List.mem_singleton.mp loc] at root
    change SRoot.binding x = .binding name at root
    exact SRoot.binding.inj root ▸ live
  | constant x t xs =>
    have eq : l = .path ⟨.constant x, xs⟩ := List.mem_singleton.mp loc
    rw [eq] at root
    cases root
  | holder g _ xs _ hg hv _ eq =>
    rw [eq] at loc
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp loc
    exact held g hg hv r mem (by cases r <;> exact root)

omit [DecidableEq Ty] in
theorem EntryBindings.position (h : EntryBindings b store fresh args)
    {k : Nat} {x : String} {t : Ty} {mode : BindMode} (hk : b.params[k]? = some (x, t, mode)) :
    ∃ v, (x, v) ∈ args ∧ ((args.take b.params.length).map Prod.snd)[k]? = some v := by
  have hn := h.names
  unfold Body.boundNames at hn
  have hf := (split_names args _ _ hn).1
  rw [List.length_map] at hf
  have hx := congrArg (fun xs : List String => xs[k]?) hf
  simp only [List.getElem?_map, hk, Option.map_some] at hx
  cases he : (args.take b.params.length)[k]? with
  | none => simp [he] at hx
  | some z =>
    obtain ⟨y, v⟩ := z
    have hy : y = x := by simpa [he] using hx
    subst y
    exact ⟨v, List.mem_of_mem_take (List.mem_of_getElem? he), by simp only [List.getElem?_map, he, Option.map_some]⟩

omit [DecidableEq Ty] in
/-- The machine binds a parameter's value at the parameter's own index. -/
theorem EntryBindings.at_param (h : EntryBindings b store fresh args)
    {k : Nat} {x : String} {t : Ty} {mode : BindMode} (hk : b.params[k]? = some (x, t, mode))
    {v : Held} (hv : (x, v) ∈ args) : args[k]? = some (x, v) := by
  have hn := h.names
  unfold Body.boundNames at hn
  have hf := (split_names args _ _ hn).1
  rw [List.length_map] at hf
  have hx := congrArg (fun xs : List String => xs[k]?) hf
  simp only [List.getElem?_map, hk, Option.map_some] at hx
  have hlt : k < b.params.length := (List.getElem?_eq_some_iff.mp hk).1
  cases he : (args.take b.params.length)[k]? with
  | none => simp [he] at hx
  | some z =>
    obtain ⟨y, w⟩ := z
    have hy : y = x := by simpa [he] using hx
    subst y
    have hw := List.mem_of_mem_take (List.mem_of_getElem? he)
    have eq := Option.some.inj ((h.lookup hw).symm.trans (h.lookup hv))
    subst eq
    rwa [List.getElem?_take_of_lt hlt] at he

/-- What the call checks of the value at a parameter's index: an owned value fits
the parameter's type, and a reference is the one its argument forms. -/
theorem CheckedCall.atIndex (h : CheckedCall c val st store act sa b args written off)
    {k : Nat} {x : String} {t : Ty} {mode : BindMode} {v : Held} (hk : b.params[k]? = some (x, t, mode))
    (hv : ((args.take b.params.length).map Prod.snd)[k]? = some v)
    (ref : mode = .ref → v.targets.isSome = true) :
    match (generalizing := false) mode with
    | .own => ∃ w, v = .owned w ∧ fitsTy c.tc t w = true
    | .ref => ∃ i p, k = i + off ∧ written[i]? = some (.ref p) ∧
        TypedArgument c t p ∧ SelectedArgument c val store act sa p v ∧
        (v.base.isNone || (c.tc.rangeElem? t).isSome) = true := by
  have ht : (b.params.map (·.2.1))[k]? = some t := by simp only [List.getElem?_map, hk, Option.map_some]
  by_cases hlt : k < off
  · obtain ⟨w, rfl, hf⟩ := h.leading k hlt t v ht hv
    cases mode with
    | own => exact ⟨_, rfl, hf⟩
    | ref => cases ref rfl
  · have hy := h.typed
    simp only [argsTyped, Bool.and_eq_true, beq_iff_eq] at hy
    have hklt := (List.getElem?_eq_some_iff.mp hk).1
    let i := k - off
    have he : i + off = k := Nat.sub_add_cancel (Nat.le_of_not_gt hlt)
    have hi : i < written.length := by omega
    have hty := List.all_eq_true.mp hy.2 i (List.mem_range.mpr hi)
    have ha := List.getElem?_eq_getElem hi
    have hmatch := argsMatch_at h.rest (i := i) (t := t) (v := v)
      (by rw [List.getElem?_drop, Nat.add_comm, he, ht]) ha
      (by rw [List.getElem?_drop, Nat.add_comm, he, hv])
    rw [he, hk, ha] at hty
    cases hw : written[i] with
    | own l =>
      rw [hw] at hty hmatch
      cases mode with
      | ref => cases hty
      | own => exact hmatch
    | ref p =>
      rw [hw] at hty hmatch ha
      cases mode with
      | own => cases hty
      | ref =>
        simp only [Bool.and_eq_true] at hty
        obtain ⟨⟨⟨⟨hr, hs⟩, hm⟩, hf⟩, ht⟩ := hty
        refine ⟨i, p, he.symm, ha, ⟨hr, hs, hm, hf, ?_⟩, hmatch⟩
        cases hu : c.body.placeTy c.tc p with
        | none => simp [hu] at ht
        | some u => exact ⟨u, rfl, by simpa only [hu] using ht⟩

theorem CheckedCall.atParam (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args)
    {k : Nat} {x : String} {t : Ty} {mode : BindMode} (hk : b.params[k]? = some (x, t, mode)) :
    ∃ v, (x, v) ∈ args ∧
      (match (generalizing := false) mode with
       | .own => ∃ w, v = .owned w ∧ fitsTy c.tc t w = true
       | .ref => ∃ i p, k = i + off ∧ written[i]? = some (.ref p) ∧
           TypedArgument c t p ∧ SelectedArgument c val store act sa p v ∧
           (v.base.isNone || (c.tc.rangeElem? t).isSome) = true) := by
  obtain ⟨v, hx, hv⟩ := hb.position hk
  refine ⟨v, hx, h.atIndex hk hv ?_⟩
  rintro rfl
  obtain ⟨v', hm, _, hr⟩ := entry_pair hb.names hb.copies (List.mem_of_getElem? hk)
  have he := Option.some.inj ((hb.lookup hm).symm.trans (hb.lookup hx))
  exact he ▸ hr

/-- The store at a call need only supply the origins used by its actuals.
A reference starts with the value of the holder at the call, including
when an earlier event in this node rebound it. Of one into a frozen value
nothing is asked at the declared types, which leave that value out. -/
structure ArgumentRoots (c : Ctx Ty) (store : Store) (rt : Root → Option Ty)
    (act : ActId) (sa : AState Ty) (written : List (Arg Ty)) : Prop where
  own : ∀ (i : Nat) x u xs, written[i]? = some (.ref ⟨.binding x, xs⟩) →
    c.body.decl? x = some (u, .own) → x ∈ sa.live → .deref ∉ xs →
    TargetAt c.tc store rt u (Place.binding act x)
  holder : ∀ (i : Nat) (g : Holder Ty) u xs, written[i]? = some (.ref ⟨.binding g.name, .deref :: xs⟩) →
    c.body.decl? g.name = some (u, .ref) → g ∈ sa.holders → g.invalid = none → .deref ∉ xs →
    ∃ v sel, store.root? (.binding act g.name) = some v ∧ v.sel? = some sel ∧
      (sel.inFrozen = false → PlacedAt c.tc store rt u sel)

omit [DecidableEq Ty] in
/-- Resolution may replace the initial dereference by a path or a
cover. Every measure in the written suffix survives that replacement.
Use the actual location from argument matching, since a universal
check of the resolved locations alone could hold for an empty list. -/
theorem noMeasure_of_resolved {p : RPlace Ty} {l : Loc Ty}
    (mem : l ∈ resolve sa p) (kept : (!l.throughMeasure) = true) :
    p.steps.any StepR.isMeasure = false := by
  apply Bool.eq_false_iff.mpr
  intro hm
  unfold resolve at mem
  split at mem
  · rename_i r xs hr hs
    rw [hs] at hm
    change xs.any StepR.isMeasure = true at hm
    split at mem
    · obtain ⟨loc, _, rfl⟩ := List.mem_map.mp mem
      cases loc <;> simp [Loc.extend, Loc.throughMeasure, RPlace.extend, List.any_append, hm] at kept
    · rw [List.mem_singleton.mp mem] at kept
      simp [Loc.throughMeasure, hs, StepR.isMeasure, hm] at kept
  · rw [List.mem_singleton.mp mem] at kept
    simp [Loc.throughMeasure, hm] at kept

theorem CheckedCall.reference {rt : Root → Option Ty} {before : Store}
    (h : CheckedCall c val st store act sa b args written off)
    (hl : LawfulCells c.tc) {some_ : List (Arg Ty)} (roots : ArgumentRoots c before rt act sa some_)
    (constants : constantsHeld c.tc [c.body] before = true)
    {i j : Nat} {p : RPlace Ty} {t : Ty} {v : Held}
    (hi : written[i]? = some (.ref p)) (hj : some_[j]? = some (.ref p)) (ht : TypedArgument c t p)
    (arg : SelectedArgument c val store act sa p v)
    (replayed : ArgumentWalk c val before act p v) (lengths : LengthsPlaced c val before rt act p)
    (wf : rangesWellFormed before = true) (out : ∀ x, v.sel? = some x → x.inFrozen = false) :
    ReferenceAt c.tc before rt t v := by
  obtain ⟨hnp, _, hr, hsel⟩ := h.formation hi
  cases h.origin hi ht arg with
  | own x u xs hd live hn =>
    refine ht.fromBase replayed hl hnp hr hsel lengths wf out 0 (Nat.zero_le _) ?_ ?_
    · intro w sel hp _
      have eq : u = w := by simpa [Body.placeTy, RPlace.take, hd, stepsTy] using hp.type
      have es : Sel.one (Place.binding act x) = sel := Option.some.inj hp.selection
      subst w sel
      exact Or.inl (roots.own j x u xs hj hd live hn)
    · intro n s _ hs he
      subst s
      exact hn (List.mem_of_getElem? hs)
  | constant x u xs hd hn =>
    refine ht.fromBase replayed hl hnp hr hsel lengths wf out 0 (Nat.zero_le _) ?_ ?_
    · intro w sel hp _
      have eq : u = w := by simpa [Body.placeTy, RPlace.take, hd, stepsTy] using hp.type
      have es : Sel.one ⟨.constant x, []⟩ = sel := Option.some.inj hp.selection
      subst w sel
      have hc := List.all_eq_true.mp constants c.body (by simp)
      have hv := List.all_eq_true.mp hc (x, u) (List.mem_of_find?_eq_some hd)
      refine Or.inl ⟨rfl, ?_, rfl⟩
      simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
        show ([] : List Path).contains [] = false from rfl, Bool.false_or]
      exact hv
    · intro n s _ hs he
      subst s
      exact hn (List.mem_of_getElem? hs)
  | holder g u xs hd hg hv hn _ =>
    refine ht.fromBase replayed hl hnp hr hsel lengths wf out 1 (by simp) ?_ ?_
    · intro w sel hp side
      have eq : u = w := by
        simpa [Body.placeTy, RPlace.take, hd, stepsTy, stepTy] using hp.type
      subst w
      obtain ⟨z, start, hz, hs, ready⟩ := roots.holder j g u xs hj hd hg hv hn
      have es : start = sel := by
        cases z with
        | owned _ => cases hs
        | ref _ | range _ _ =>
          have e := hp.selection
          simp only [RPlace.take, List.take_succ_cons, List.take_zero, concretize, rootSel,
            List.foldl_cons, Option.bind_some, List.foldl_nil, selStep, Place.binding,
            Store.get?_root, hz] at e
          exact Option.some.inj (hs.symm.trans e)
      subst sel
      exact ready side
    · intro n s low hs he
      subst s
      cases n with
      | zero => omega
      | succ n =>
        have hh : xs[n]? = some .deref := hs
        exact hn (List.mem_of_getElem? hh)

/-- Owned values come directly from realization. Each reference follows
its written path from the origin selected by the caller. -/
theorem CheckedCall.values {lent : ObjId → Bool} (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args) {rt : Root → Option Ty}
    (refs : ∀ (i : Nat) name p t v, written[i]? = some (.ref p) →
      b.params[i + off]? = some (name, t, BindMode.ref) →
      TypedArgument c t p → SelectedArgument c val store act sa p v →
      ReferenceAt c.tc store rt t v)
    (parts : ∀ (i : Nat) name p t q ks, written[i]? = some (.ref p) →
      b.params[i + off]? = some (name, t, BindMode.ref) → b.writesParam name = true →
      TypedArgument c t p → SelectedArgument c val store act sa p (.ref q ks) →
      TargetAt c.tc store rt t q)
    (keys : ∀ (i : Nat) name p t v, written[i]? = some (.ref p) →
      b.params[i + off]? = some (name, t, BindMode.ref) →
      TypedArgument c t p → SelectedArgument c val store act sa p v → selectorRootsLive lent store v = true) :
    ArgumentValues c.tc store rt b args (LiveSupport lent store) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t hp
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨v, hm, w, rfl, hf⟩ := h.atParam hb hk
    exact ⟨w, hm, hf⟩
  · intro x t hp v hv
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨w, hm, i, p, eq, ha, ht, hs, kind⟩ := h.atParam hb hk
    have he := Option.some.inj ((hb.lookup hm).symm.trans (hb.lookup hv))
    subst w
    exact ⟨refs i x p t v ha (eq ▸ hk) ht hs, kind⟩
  · intro x t hp v hv
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨w, hm, i, p, eq, ha, ht, hs, _⟩ := h.atParam hb hk
    have he := Option.some.inj ((hb.lookup hm).symm.trans (hb.lookup hv))
    subst w
    exact keys i x p t v ha (eq ▸ hk) ht hs
  · intro x t hp written q ks hv
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨w, hm, i, p, eq, ha, ht, hs, _⟩ := h.atParam hb hk
    have he := Option.some.inj ((hb.lookup hm).symm.trans (hb.lookup hv))
    subst w
    exact parts i x p t q ks ha (eq ▸ hk) written ht hs

/-- A range a call passes keeps its base and distinct elements. -/
theorem CheckedCall.argumentRange (h : CheckedCall c val st store act sa b args written off)
    (law : LawfulCells c.tc) (ranges : rangesWellFormed store = true) {i : Nat} {p : RPlace Ty} {v : Held}
    (hi : written[i]? = some (.ref p)) (arg : SelectedArgument c val store act sa p v) (r : Root) :
    rangeHeldOk (r, v) = true := by
  obtain ⟨parts, _, range, selectors⟩ := h.formation hi
  obtain ⟨sel, eq, _⟩ := arg.walk.concrete
  exact RowPrefixReferencesProof.formed_range law ranges parts range selectors (arg.formed.trans eq) eq r

/-- What holds of every owned value and of each reference argument as the call
checked it holds of every value the call passes, a parameter's entry copy
included. -/
theorem CheckedCall.passed (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args) {Q : Held → Prop} (owned : ∀ w, Q (.owned w))
    (refs : ∀ (i : Nat) x p v t, (x, v) ∈ args → written[i]? = some (.ref p) →
      b.params[i + off]? = some (x, t, .ref) → TypedArgument c t p → SelectedArgument c val store act sa p v → Q v) :
    ∀ n v, (n, v) ∈ args → Q v := by
  intro n v hv
  have bound : n ∈ b.boundNames := by
    rw [← hb.names]
    exact List.mem_map_of_mem hv
  rcases bound_name_cases bound with ⟨t, hp⟩ | ⟨y, t, hp, he⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨w, hm, u, rfl, _⟩ := h.atParam hb hk
    obtain rfl := Option.some.inj ((hb.lookup hv).symm.trans (hb.lookup hm))
    exact owned u
  · obtain ⟨w, hw, hc, _⟩ := entry_pair hb.names hb.copies hp
    have hm : (n, w) ∈ args := he.elim (fun e => e.symm ▸ hw) (fun e => e.symm ▸ hc)
    rw [Option.some.inj ((hb.lookup hv).symm.trans (hb.lookup hm))]
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨w', hm', i, p, eq, ha, ht, hs, _⟩ := h.atParam hb hk
    rw [Option.some.inj ((hb.lookup hw).symm.trans (hb.lookup hm'))]
    exact refs i y p w' t hm' ha (eq ▸ hk) ht hs

/-- Each value the call passes has its key sets live where each reference
argument's are: a value parameter's is owned, and an entry copy is its
parameter's reference. -/
theorem CheckedCall.passedKeys {lent : ObjId → Bool} (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args)
    (keys : ∀ (i : Nat) p v t, written[i]? = some (.ref p) → (∃ x, b.params[i + off]? = some (x, t, .ref)) →
      TypedArgument c t p → SelectedArgument c val store act sa p v → selectorRootsLive lent store v = true) :
    ∀ n v, (n, v) ∈ args → selectorRootsLive lent store v = true :=
  h.passed hb (Q := fun v => selectorRootsLive lent store v = true) (fun _ => rfl)
    fun i x p v t _ ha hp ht hs => keys i p v t ha ⟨x, hp⟩ ht hs

/-- A substituted row keeps the position in the written argument list,
even on an update where the first parameter has no written argument. -/
structure RowActual (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (sa : AState Ty) (b : Body Ty) (written : List (Arg Ty)) (off : Nat)
    (e : RowEntry) (i : Nat) (p : RPlace Ty) (v : Held) : Prop where
  param : ∃ t, b.params[i + off]? = some (e.path.param, t, BindMode.ref) ∧ TypedArgument c t p
  actual : written[i]? = some (.ref p)
  selection : SelectedArgument c val store act sa p v

theorem RowActual.substituted {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held}
    (h : RowActual c val st store act sa b written off e i p v) (he : e ∈ b.row) :
    (i, e.cat, e.path.subst p) ∈ substRow b written off := by
  obtain ⟨t, hp, _⟩ := h.param
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h.actual).1, ?_⟩
  simp only [h.actual, hp]
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩

theorem CheckedCall.rowActual (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args) {e : RowEntry}
    (hp : ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params) :
    ∃ i p v, RowActual c val st store act sa b written off e i p v ∧
      (bindArgs store fresh args).root? (.binding fresh (entryName e.path.param)) = some v ∧
      args[i + off]? = some (e.path.param, v) := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
  obtain ⟨v, hm, i, p, rfl, hi, hty, hs, _⟩ := h.atParam hb hk
  obtain ⟨w, hw, hc, _⟩ := entry_pair hb.names hb.copies ht
  have eq := Option.some.inj ((hb.lookup hw).symm.trans (hb.lookup hm))
  subst w
  exact ⟨i, p, v, ⟨⟨t, hk, hty⟩, hi, hs⟩, hb.lookup hc, hb.at_param hk hm⟩

def ComparedRows (c : Ctx Ty) (sa : AState Ty) (b : Body Ty)
    (written : List (Arg Ty)) (off : Nat) : Prop :=
  ∀ i p j k q, (i, RowCat.writes, p) ∈ substRow b written off →
    (j, k, q) ∈ substRow b written off → i ≠ j →
    ∀ l ∈ resolve sa p, ∀ r ∈ resolve sa q, judgeLoc c.tc c.proves l r = .disjoint

/-- Keep the actual location from before the row together with its
exact selection in the store used for binding. The static comparison
is made after appending the effect path to that same location. -/
structure CallRowSelection (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (sa : AState Ty) (b : Body Ty) (written : List (Arg Ty)) (off : Nat)
    (e : RowEntry) (i : Nat) (p : RPlace Ty) (v : Held) (l : Loc Ty) : Prop
    extends RowActual c val st store act sa b written off e i p v where
  resolved : l ∈ resolve sa p
  checks : argLocHolds c.tc val store act l (v.targets.getD []) v.base = true

theorem CallRowSelection.holds {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held} {l : Loc Ty}
    (h : CallRowSelection c val st store act sa b written off e i p v l) :
    locHolds c.tc val store act l (v.targets.getD []) v.base = true :=
  (argLocHolds_parts h.checks).2

theorem RowActual.pick {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held}
    (h : RowActual c val st store act sa b written off e i p v) :
    ∃ l, CallRowSelection c val st store act sa b written off e i p v l ∧
      l.extend (e.path.steps.map RowStep.toStepR) ∈ resolve sa (e.path.subst p) := by
  obtain ⟨ts, l, ht, hl, holds⟩ := h.selection.location
  refine ⟨l, ⟨h, hl, by simpa only [ht, Option.getD_some] using holds⟩, ?_⟩
  rw [RowComparison.resolve_row_subst]
  exact List.mem_map_of_mem hl

/-- The static facts shared by every substituted write at the call.
The event records that path for invalidation and the caller's row
accounts for every resolution of it. -/
def AttributedWrites (c : Ctx Ty) (sa : AState Ty) (b : Body Ty)
    (written : List (Arg Ty)) (off : Nat) (ws : List (RPlace Ty)) : Prop :=
  ∀ i p, (i, RowCat.writes, p) ∈ substRow b written off →
    p ∈ ws ∧ ∀ l ∈ resolve sa p, underRow c.tc c.proves c.body.row true l = true

/-- A write visible to the waiting caller starts at a target of the
corresponding reference argument. An entry copy supplies it even when
the callee later rebinds its parameter. -/
theorem CheckedCall.writeActualIn (h : CheckedCall c val st store act sa b args written off)
    {part : Body Ty} (within : ∀ e ∈ part.row, e ∈ b.row)
    (hb : EntryBindings b store fresh args)
    (href : ∀ e ∈ b.row, ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params)
    {ws : List (RPlace Ty)} (hw : AttributedWrites c sa b written off ws) {q : Place}
    (hq : q ∈ writeEntryPlaces (bindArgs store fresh args) part fresh) :
    ∃ e i p v l, e ∈ part.row ∧ e.cat = .writes ∧
      CallRowSelection c val st store act sa b written off e i p v l ∧
      q ∈ heldRowPlaces e.path (some v) ∧ e.path.subst p ∈ ws ∧
      underRow c.tc c.proves c.body.row true (l.extend (e.path.steps.map RowStep.toStepR)) = true ∧
      args[i + off]? = some (e.path.param, v) := by
  obtain ⟨e, mem, hm⟩ := List.mem_flatMap.mp hq
  have he := within e mem
  by_cases hcat : e.cat = .writes
  · obtain ⟨i, p, v, ha, hv, bound⟩ := h.rowActual (e := e) hb (href e he)
    obtain ⟨l, hl, hres⟩ := ha.pick
    have hs := ha.substituted he
    rw [hcat] at hs
    obtain ⟨hmem, hu⟩ := hw i _ hs
    have htarget : q ∈ heldRowPlaces e.path (some v) := by
      simpa [hcat, hv] using hm
    exact ⟨e, i, p, v, l, mem, hcat, hl, htarget, hmem, hu _ hres, bound⟩
  · simp [hcat] at hm

theorem CheckedCall.writeActual (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args)
    (href : ∀ e ∈ b.row, ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params)
    {ws : List (RPlace Ty)} (hw : AttributedWrites c sa b written off ws) {q : Place}
    (hq : q ∈ writeEntryPlaces (bindArgs store fresh args) b fresh) :
    ∃ e i p v l, e ∈ b.row ∧ e.cat = .writes ∧
      CallRowSelection c val st store act sa b written off e i p v l ∧
      q ∈ heldRowPlaces e.path (some v) ∧ e.path.subst p ∈ ws ∧
      underRow c.tc c.proves c.body.row true (l.extend (e.path.steps.map RowStep.toStepR)) = true ∧
      args[i + off]? = some (e.path.param, v) :=
  h.writeActualIn (fun _ he => he) hb href hw hq

/-- A structural entry of the callee's row stays structural when a call
substitutes an actual that gives it a place to write (`StructuralRow`). -/
theorem RowActual.structural {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held} {q : Place}
    (a : RowActual c val st store act sa b written off e i p v) (names : b.boundNames.Nodup)
    (hq : q ∈ heldRowPlaces e.path (some v)) (parts : b.structural c.tc e.path.place = true) :
    c.body.structural c.tc (e.path.subst p) = true := by
  obtain ⟨t, hp, typed⟩ := a.param
  obtain ⟨u, hu, agrees⟩ := typed.result
  obtain ⟨sel, held, conc⟩ := a.selection.walk.concrete
  exact StructuralRow.substituted names (List.mem_of_getElem? hp) typed.layout hu agrees held conc hq parts

omit [DecidableEq Ty] in
/-- An argument uses the holder found by the analysis before the
last event, including a holder invalidated by the event itself. -/
theorem ArgumentOrigin.ready {p : RPlace Ty} (origin : ArgumentOrigin c.body sa p)
    (good : Joins.Good (fun _ => True) sa) :
    .deref ∉ (writtenSteps c p).2 ∧
      (holderOf c p).all (fun r => (sa.holders.find? (·.name == r)).any (·.invalid.isNone)) = true := by
  cases origin with
  | own x _ xs _ _ nd =>
    have hh : holderOf c ⟨.binding x, xs⟩ = none := by
      cases xs with
      | nil => rfl
      | cons a _ =>
        cases a with
        | deref => exact (nd List.mem_cons_self).elim
        | _ => rfl
    simp [writtenSteps, hh, nd]
  | constant _ _ _ _ nd => exact ⟨nd, rfl⟩
  | holder g _ xs hd hg hv nd _ =>
    have found := good.holders.lookup hg
    have hh : holderOf c ⟨.binding g.name, .deref :: xs⟩ = some g.name := by
      simp [holderOf, Body.isRef, hd]
    simp [writtenSteps, hh, nd, found, hv]

omit [DecidableEq Ty] in
/-- An argument starts outside every frozen value, or at what a valid reference
holds. -/
theorem ArgumentOrigin.starts {p : RPlace Ty} (origin : ArgumentOrigin c.body sa p) {st : Store} {act : ActId}
    {x : Sel} (start : RowOperands.startSel c st act [] p = some x) :
    (∀ q ∈ x.places, q.root.isFrozen = false) ∨
      ∃ g ∈ sa.holders, g.invalid = none ∧ (st.root? (.binding act g.name)).bind Held.sel? = some x := by
  cases origin with
  | own y _ xs _ _ nd =>
    refine .inl fun q hq => ?_
    have hh : holderOf c ⟨.binding y, xs⟩ = none := by
      cases xs with
      | nil => rfl
      | cons a _ =>
        cases a with
        | deref => exact (nd List.mem_cons_self).elim
        | _ => rfl
    unfold RowOperands.startSel at start
    rw [hh] at start
    obtain rfl := Option.some.inj start
    rw [List.mem_singleton.mp hq]
    rfl
  | constant y _ xs _ _ =>
    refine .inl fun q hq => ?_
    have hh : holderOf c ⟨.constant y, xs⟩ = none := rfl
    unfold RowOperands.startSel at start
    rw [hh] at start
    obtain rfl := Option.some.inj start
    rw [List.mem_singleton.mp hq]
    rfl
  | holder g _ xs hd hg hv _ _ =>
    have hh : holderOf c ⟨.binding g.name, .deref :: xs⟩ = some g.name := by
      simp [holderOf, Body.isRef, hd]
    unfold RowOperands.startSel at start
    rw [hh] at start
    exact .inr ⟨g, hg, hv, start⟩

/-- Compare the argument itself when the update takes its old value. -/
theorem RowActual.baseOperand {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held}
    {u : Store} {G : TargetMap} {rt : Root → Option Ty}
    (a : RowActual c val st store act sa b written off e i p v)
    (h : CheckedCall c val st store act sa b args written off)
    (good : Joins.Good (fun _ => True) sa)
    (shared : targetsShared c.tc val u rt c.body act G sa = true) (wf : rangesWellFormed u = true)
    (formed : resolveFormation c val u act [] p = v.sel?) :
    ∃ x, v.sel? = some x ∧ SibsO (some x) ∧
      (x.inFrozen = false → ∃ l ∈ resolve sa p, RowComparison.Selected c.tc val u act G l x) := by
  obtain ⟨_, _, ht⟩ := a.param
  obtain ⟨nd, valid⟩ := (h.origin a.actual ht a.selection).ready good
  obtain ⟨x, hx, _⟩ := a.selection.walk.concrete
  exact ⟨x, hx, RowComparison.operand (c := c) good shared wf nd valid (formed.trans hx)⟩

/-- Use one successful formation at the common boundary. The effect
path extends its location only when the captured selection projects
storage. A range length therefore cannot become a child of a slot. -/
theorem RowActual.operand {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held}
    {u : Store} {G : TargetMap} {rt : Root → Option Ty} {q : Place}
    (a : RowActual c val st store act sa b written off e i p v)
    (h : CheckedCall c val st store act sa b args written off)
    (good : Joins.Good (fun _ => True) sa)
    (shared : targetsShared c.tc val u rt c.body act G sa = true) (wf : rangesWellFormed u = true)
    (formed : resolveFormation c val u act [] p = v.sel?)
    (hq : q ∈ heldRowPlaces e.path (some v)) (nf : q.root.isFrozen = false) :
    ∃ l ∈ resolve sa p, ∃ y : Sel, q ∈ y.places ∧
      RowComparison.Selected c.tc val u act G (l.extend (e.path.steps.map RowStep.toStepR)) y := by
  obtain ⟨x, hx, sibs, located⟩ := a.baseOperand h good shared wf formed
  obtain ⟨l, hl, sel⟩ := located ((RowComparison.row_side hx sibs hq).symm.trans nf)
  change q ∈ ((rowSels e.path.steps v.sel?).map Sel.places).getD [] at hq
  rw [hx] at hq
  cases hy : rowSels e.path.steps (some x) with
  | none => simp [hy] at hq
  | some y =>
    refine ⟨l, hl, y, by simpa [hy] using hq, sel.extend ?_ ((RowComparison.stepsFrom_row _ _ _ _ _).trans (rowReach_of_sels hy))⟩
    intro mem
    obtain ⟨a, _, ha⟩ := List.mem_map.mp mem
    cases a <;> cases ha

/-- On entry the two selections of the comparison are those of the actuals
that supplied the entry copies. -/
theorem CheckedCall.rowsApart (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args)
    (href : ∀ e ∈ b.row, ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params)
    (hcomp : ComparedRows c sa b written off)
    {u : Store} {G : TargetMap} {rt : Root → Option Ty}
    (good : Joins.Good (fun _ => True) sa)
    (shared : targetsShared c.tc val u rt c.body act G sa = true)
    (facts : RowComparison.Facts c.tc c.proves val st u act)
    (roots : ∀ name, rootSel u act (.refParam name) = rootSel st act (.refParam name))
    (ground : RowComparison.Ground c val st act) (opened : StatesOpened c.body st u act)
    (formed : ∀ e i p v, RowActual c val st store act sa b written off e i p v →
      resolveFormation c val u act [] p = v.sel?) :
    rowsApartHeld (bindArgs store fresh args) b fresh = true := by
  unfold rowsApartHeld
  apply List.all_eq_true.mpr
  intro e he
  by_cases hw : e.cat = .writes
  · simp only [show (e.cat != .writes) = false by simp [hw], Bool.false_or]
    apply List.all_eq_true.mpr
    intro e' he'
    by_cases hn : e'.path.param = e.path.param
    · simp [hn]
    simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_or]
    obtain ⟨i, p, v, hv, hx, _⟩ := h.rowActual (e := e) hb (href e he)
    obtain ⟨j, p', v', hv', hy, _⟩ := h.rowActual (e := e') hb (href e' he')
    have hne : i ≠ j := by
      rintro rfl
      obtain ⟨_, hi, _⟩ := hv.param
      obtain ⟨_, hj, _⟩ := hv'.param
      exact hn (Prod.mk.inj (Option.some.inj (hj.symm.trans hi))).1
    have hs := hv.substituted he
    rw [hw] at hs
    simp only [hx, hy]
    exact by
      have wf := (Bool.and_eq_true_iff.mp facts.held).2
      obtain ⟨x, sx, wx, atx⟩ := hv.baseOperand h good shared wf (formed _ _ _ _ hv)
      obtain ⟨y, sy, wy, aty⟩ := hv'.baseOperand h good shared wf (formed _ _ _ _ hv')
      by_cases frozen : x.inFrozen = true ∨ y.inFrozen = true
      · exact RowComparison.heldApart_frozen wx wy sx sy frozen
      rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at frozen
      obtain ⟨l, hl, lx⟩ := atx frozen.1
      obtain ⟨r, hr, ry⟩ := aty frozen.2
      obtain ⟨_, _, left⟩ := hv.param
      obtain ⟨_, _, right⟩ := hv'.param
      have dl := RowComparison.argumentSuffix (c := c) good
        ((h.origin hv.actual left hv.selection).ready good).1 hl
      have dr := RowComparison.argumentSuffix (c := c) good
        ((h.origin hv'.actual right hv'.selection).ready good).1 hr
      exact RowComparison.heldApart facts roots ground opened lx ry dl dr sx sy
        (hcomp _ _ _ _ _ hs (hv'.substituted he') hne
          (l.extend (e.path.steps.map RowStep.toStepR))
            (by rw [RowComparison.resolve_row_subst]; exact List.mem_map_of_mem hl)
          (r.extend (e'.path.steps.map RowStep.toStepR))
            (by rw [RowComparison.resolve_row_subst]; exact List.mem_map_of_mem hr))
  · simp [hw]

theorem checked_update (matched : Owned → Bool)
    (ts : List Ty) (front : List (String × Held))
    (h : (match ts, front with
          | t :: tys, (_, .owned v) :: rest =>
            fitsTy c.tc t v && matched v &&
              argsMatch c val store act sa tys written (rest.map Prod.snd)
          | _, _ => false) = true) :
    (∀ k < 1, ∀ t v, ts[k]? = some t → (front.map Prod.snd)[k]? = some v →
      ∃ w, v = .owned w ∧ fitsTy c.tc t w = true) ∧
    argsMatch c val store act sa (ts.drop 1) written ((front.map Prod.snd).drop 1) = true ∧
    ∃ t name old, ts[0]? = some t ∧ front[0]? = some (name, .owned old) ∧
      fitsTy c.tc t old = true ∧ matched old = true := by
  cases ts with
  | nil => cases h
  | cons t ts =>
    cases front with
    | nil => cases h
    | cons z rest =>
      obtain ⟨x, held⟩ := z
      cases held with
      | owned w =>
        simp only [Bool.and_eq_true] at h
        refine ⟨?_, h.2, t, x, w, rfl, rfl, h.1⟩
        intro k hk u v hu hv
        have he : k = 0 := by omega
        subst k
        have ht : t = u := Option.some.inj hu
        have hw : Held.owned w = v := Option.some.inj hv
        exact ⟨w, hw.symm, ht ▸ h.1.1⟩
      | _ => cases h

/-! ## Local storage retained across a call -/

/-- The first parameter accounted for by the written arguments in
`Ev.calledRow`. An update supplies parameter zero from its target. -/
def callOffset : Ev Ty → Nat
  | .update .. => 1
  | _ => 0

private theorem argumentSources_at {before : Nat → Option Store} {rt : Store → Root → Option Ty}
    {s : CaptureState Ty} {n i : Nat} {ts : List Ty} {xs : List (Arg Ty)} {p : RPlace Ty} {t : Ty}
    (h : argumentSources c val st rt act before s n ts xs = true)
    (hi : xs[i]? = some (.ref p)) (ht : ts[i]? = some t) :
    ∃ now x, before (n + (earlierAccesses (keyWidths val) c s.input xs i).length) = some now ∧
      RowEdit.fresh c val st now (RowEdit.writtenTy c val st now (rt now) act s.refs s.selectors p) act s.refs p =
        some x ∧
      RowEdit.selectionPlaced c.tc now (RowEdit.writtenTy c val st now (rt now) act s.refs s.selectors p) t x = true := by
  induction xs generalizing i n ts with
  | nil => simp at hi
  | cons a xs ih =>
    cases ts with
    | nil => simp at ht
    | cons u ts =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ht
        subst a u
        rw [argumentSources] at h
        obtain ⟨now, snap, source⟩ := any_witness (Bool.and_eq_true_iff.mp h).1
        simp only [sourceTyped] at source
        obtain ⟨x, fresh, ty⟩ := any_witness source
        exact ⟨now, x, by simpa [earlierAccesses] using snap, fresh, placed_of_source ty⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ht
        cases a with
        | own l =>
          rw [argumentSources] at h
          simpa only [earlierAccesses, List.take_succ_cons, List.flatMap_cons, List.length_append,
            Nat.add_assoc] using ih h hi ht
        | ref q =>
          rw [argumentSources] at h
          simpa only [earlierAccesses, List.take_succ_cons, List.flatMap_cons, List.length_append,
            Nat.add_assoc] using ih (Bool.and_eq_true_iff.mp h).2 hi ht

/-- Recover the checked formation at a written argument, even when the
call invalidates its holder. Parameter zero of an update has already
been read or taken, and has no position in the written list. -/
theorem RowWhole.referenceSource [Code C P] (d : RowWhole C P Ty)
    {e : Ev Ty} {fa i : Nat} {ws : List (RPlace Ty)} {p : RPlace Ty} {t : Ty} {name : String}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some b)
    (hi : (callActuals e)[i]? = some (.ref p))
    (ht : b.params[i + callOffset e]? = some (name, t, BindMode.ref)) :
    let s := d.captures d.node.evs.dropLast
    let n := argumentStart d.widths d.context s e + (earlierAccesses d.widths d.context s.input (callActuals e) i).length
    ∃ now x, d.snapshot n = some now ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store now (d.typesIn now s p)
        d.f.act s.refs p = some x ∧
      RowEdit.selectionPlaced d.R.tc now (d.typesIn now s p) t x = true := by
  let s := d.captures d.node.evs.dropLast
  have source := d.event_source_checks (pre := d.node.evs.dropLast) (post := []) (split_last last)
  have check : argumentSources d.context (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames)
      d.f.act d.snapshot s (argumentStart d.widths d.context s e) ((paramTys d.R.prog fa).drop (callOffset e))
      (callActuals e) = true := by
    cases e with
    | call f xs _ _ tail =>
      cases tail with
      | true => cases callee
      | false =>
        simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
        obtain ⟨rfl, rfl⟩ := callee
        exact source
    | update q f xs _ =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
      obtain ⟨rfl, rfl⟩ := callee
      have one (ts : List Ty) : ts.drop 1 = ts.tail := by cases ts <;> rfl
      simpa only [eventSources, argumentStart, callOffset, callActuals, one, s] using source
    | _ => cases callee
  have ty : ((paramTys d.R.prog fa).drop (callOffset e))[i]? = some t := by
    rw [List.getElem?_drop, Nat.add_comm]
    simp only [paramTys, body, Option.map_some, Option.getD_some, List.getElem?_map, ht]
  exact argumentSources_at check hi ty

omit [DecidableEq Ty] in
/-- The written arguments and offset of an event that calls, in the
shape `RowCallApart` reads them. -/
theorem callee_shape {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
    (hc : e.callee = some (fa, ws)) {args : List (Arg Ty)} {off : Nat}
    (ha : args = callActuals e) (ho : off = callOffset e) :
    match (generalizing := false) e with
    | .call _ actual _ _ false => args = actual ∧ off = 0
    | .update _ _ actual _ => args = actual ∧ off = 1
    | _ => False := by
  subst ha ho
  cases e with
  | call f xs ws' d tail => cases tail <;> simp [Ev.callee, callActuals, callOffset] at hc ⊢
  | update p f xs ws' => simp [callActuals, callOffset]
  | _ => simp [Ev.callee] at hc

/-- The two different consumption flags force distinct positions in
the comparison, even if the two written places happen to be equal. -/
theorem moveApart {e : Ev Ty} {q p : RPlace Ty}
    (apart : argumentsApart c sa e = true)
    (take : (true, q) ∈ e.argPlaces c) (pass : (false, p) ∈ e.argPlaces c) :
    ∀ l ∈ resolve sa q, ∀ r ∈ resolve sa p, judgeLoc c.tc c.proves l r = .disjoint := by
  let sel := (e.argPlaces c).map fun (k, q) => (k, resolve sa q)
  have ht : (true, resolve sa q) ∈ sel := List.mem_map.mpr ⟨_, take, rfl⟩
  have hp : (false, resolve sa p) ∈ sel := List.mem_map.mpr ⟨_, pass, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  have diff : i ≠ j := by
    rintro rfl
    cases hi.symm.trans hj
  have pairs := List.all_eq_true.mp (Bool.and_eq_true_iff.mp apart).1 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  have pair := List.all_eq_true.mp pairs j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
  dsimp only [sel] at hi hj
  simp only [beq_eq_false_iff_ne.mpr diff, Bool.false_or, hi, hj] at pair
  intro l hl r hr
  simpa [overlapsLoc] using List.all_eq_true.mp (List.all_eq_true.mp pair l hl) r hr

/-- A later written move is compared to argument zero even when
the target was also taken. Its filtered argument index is positive. -/
theorem updateMoveApart {fa : Nat} {ws : List (RPlace Ty)} {p q : RPlace Ty}
    (apart : argumentsApart c sa (.update p fa written ws) = true)
    (member : Arg.own (.use q .move) ∈ written) :
    ∀ l ∈ resolve sa q, ∀ r ∈ resolve sa p, judgeLoc c.tc c.proves l r = .disjoint := by
  let places := (Ev.update p fa written ws).argPlaces c
  let sel := places.map fun (k, a) => (k, resolve sa a)
  have head : sel[0]? = some (targetConsumed c p, resolve sa p) := by
    simp [sel, places, Ev.argPlaces]
  have mem : (true, resolve sa q) ∈ sel.tail := by
    simp only [sel, places, Ev.argPlaces, List.map_cons, List.tail_cons]
    refine List.mem_map.mpr ⟨(true, q), ?_, rfl⟩
    exact List.mem_filterMap.mpr ⟨.own (.use q .move), member, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have other : sel[i + 1]? = some (true, resolve sa q) := by
    simpa only [sel, places, Ev.argPlaces, List.map_cons, List.tail_cons,
      List.getElem?_cons_succ] using hi
  obtain ⟨h₀, _⟩ := List.getElem?_eq_some_iff.mp head
  obtain ⟨h₁, _⟩ := List.getElem?_eq_some_iff.mp other
  unfold argumentsApart at apart
  replace apart := (Bool.and_eq_true_iff.mp apart).1
  have pair := List.all_eq_true.mp (List.all_eq_true.mp apart (i + 1) (List.mem_range.mpr h₁))
    0 (List.mem_range.mpr h₀)
  dsimp only [sel, places] at head other
  simp only [head, other, show (i + 1 == 0) = false by simp, Bool.false_or] at pair
  intro l hl r hr
  simpa [overlapsLoc] using List.all_eq_true.mp (List.all_eq_true.mp pair l hl) r hr

/-- Read both checks at the end of the node, in the state left by
its preceding events. No temporary release can be pending at a call. -/
theorem lastCallChecks {es : List (Ev Ty)} {e : Ev Ty} {fn : Nat} {ws : List (RPlace Ty)}
    (formed : nodeFormed c sa es = true) (apart : nodeArgsApart c sa es = true)
    (last : es.getLast? = some e) (call : e.callee = some (fn, ws)) :
    let before := stateBeforeLast c sa es
    argumentsApart c before e = true ∧
      ∀ p, Arg.own (.use p .move) ∈ callActuals e → siblingReleases c p = [] := by
  have empty : (nodeReleases c sa es).1 = [] := by
    simp only [nodeFormed, Bool.and_eq_true, and_assoc] at formed
    have h := formed.2.1
    rw [last] at h
    cases e with
    | call _ _ _ _ tail =>
      cases tail
      · simpa [Ev.endsStep] using h
      · cases call
    | update => simpa [Ev.endsStep] using h
    | _ => cases call
  have tailEmpty (k : Nat) (s : AState Ty) (d d' : Ev Ty) (ds : List (Ev Ty))
      (hn : (nodeReleasesFrom c k s (d :: d' :: ds)).1 = []) :
      (nodeReleasesFrom c (k + 1) (evStep c s d).1 (d' :: ds)).1 = [] := by
    have eq : (nodeReleasesFrom c k s (d :: d' :: ds)).1 =
        evTempReleases c s k d ++
          (nodeReleasesFrom c (k + 1) (evStep c s d).1 (d' :: ds)).1 := by
      cases d <;> rfl
    rw [eq] at hn
    exact (List.append_eq_nil_iff.mp hn).2
  have go (pre : List (Ev Ty)) (k : Nat) (s : AState Ty)
      (hn : (nodeReleasesFrom c k s (pre ++ [e])).1 = [])
      (ha : nodeArgsApart c s (pre ++ [e]) = true) :
      argumentsApart c (pre.foldl (fun a d => (evStep c a d).1) s) e = true ∧
        ∀ p, Arg.own (.use p .move) ∈ callActuals e → siblingReleases c p = [] := by
    induction pre generalizing k s with
    | nil =>
      refine ⟨(Bool.and_eq_true_iff.mp ha).1, ?_⟩
      intro p hp
      cases e with
      | call | update =>
        simp only [List.nil_append, nodeReleasesFrom, List.append_nil, evTempReleases] at hn
        exact List.flatMap_eq_nil_iff.mp hn _ hp
      | _ => cases call
    | cons d pre ih =>
      refine ih (k + 1) (evStep c s d).1 ?_ (Bool.and_eq_true_iff.mp ha).2
      cases pre <;> exact tailEmpty k s d _ _ hn
  rw [split_last last] at empty apart
  exact go es.dropLast 0 sa empty apart

/-- Moving a proper part of an owned binding would also owe a
release of the remainder, even if it had no sibling fields. -/
private theorem moveIsWhole {q : RPlace Ty} {name : String}
    (ho : ownRoot c q = some name) (empty : siblingReleases c q = []) :
    q = wholeOf name := by
  obtain ⟨root, xs⟩ := q
  cases root with
  | binding x =>
    have root := ho
    simp only [ownRoot] at root
    split at root
    · rename_i h
      have eq : x = name := Option.some.inj root
      subst name
      have own := (Bool.and_eq_true_iff.mp h).1
      cases hd : c.body.decl? x with
      | none => simp [Body.isOwn, hd] at own
      | some pair =>
        cases xs with
        | nil => rfl
        | cons step rest => simp [siblingReleases, ho, hd] at empty
    · cases root
  | _ => cases ho

/-- The move is an evaluated operand, so its written place also has
a physical type. This rules out the state-root exception allowed by
the consumption check for paths that cannot be written directly. -/
theorem CheckedCall.movedBinding (h : CheckedCall c val st store act sa b args written off)
    (empty : ∀ p, Arg.own (.use p .move) ∈ written → siblingReleases c p = [])
    {p : RPlace Ty} (member : Arg.own (.use p .move) ∈ written)
    {t : Ty} (type : c.body.placeTy c.tc p = some t) :
    ∃ name, ownRoot c p = some name ∧ p = wholeOf name := by
  have ok := move_accepted h.accepted member
  cases root : ownRoot c p with
  | some name => exact ⟨name, rfl, moveIsWhole root (empty p member)⟩
  | none =>
    cases base : p.root <;> simp [consumeRejection, root, base, Body.placeTy] at ok type

theorem wholeOverlaps {l : Loc Ty} {name : String}
    (hr : l.root = .binding name) :
    judgeLoc c.tc c.proves (.path (wholeOf name)) l ≠ .disjoint := by
  cases l with
  | path p =>
    change p.root = .binding name at hr
    cases hs : p.steps <;> simp [judgeLoc, judge, wholeOf, hr, hs, judgeSteps]
  | cover a t xs _ =>
    change a.root = .binding name at hr
    have eq := separatedBefore_of_prefix c.tc c.proves (a := a) (q := wholeOf name)
      hr.symm (.inl ⟨_, rfl⟩)
    simp [judgeLoc, eq]

theorem moveVersusRef {e : Ev Ty} {name : String} {p : RPlace Ty} {l : Loc Ty}
    (apart : argumentsApart c sa e = true)
    (hp : Arg.ref p ∈ callActuals e) (hl : l ∈ resolve sa p)
    (hq : Arg.own (.use (wholeOf name) .move) ∈ callActuals e) :
    judgeLoc c.tc c.proves (.path (wholeOf name)) l = .disjoint := by
  have take : (true, wholeOf name) ∈ e.argPlaces c := by
    cases e with
    | call => exact List.mem_filterMap.mpr ⟨_, hq, rfl⟩
    | update => exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, hq, rfl⟩)
    | _ => cases hp
  have pass : (false, p) ∈ e.argPlaces c := by
    cases e with
    | call => exact List.mem_filterMap.mpr ⟨_, hp, rfl⟩
    | update => exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, hp, rfl⟩)
    | _ => cases hp
  exact moveApart apart take pass _ List.mem_cons_self l hl

theorem notMoved {e : Ev Ty} {name : String} {p : RPlace Ty} {l : Loc Ty}
    (apart : argumentsApart c sa e = true)
    (empty : ∀ q, Arg.own (.use q .move) ∈ callActuals e → siblingReleases c q = [])
    (hp : Arg.ref p ∈ callActuals e) (hl : l ∈ resolve sa p) (hr : l.root = .binding name) :
    ∀ q, Arg.own (.use q .move) ∈ callActuals e → ownRoot c q ≠ some name := by
  intro q hq ho
  have eq := moveIsWhole ho (empty q hq)
  subst q
  exact wholeOverlaps (c := c) hr (moveVersusRef apart hp hl hq)

private theorem consumeKeepsLive {name : String} {p : RPlace Ty}
    (hl : name ∈ sa.live) (hn : ownRoot c p ≠ some name) :
    name ∈ (consumeEffect c sa p).live := by
  unfold consumeEffect
  cases hx : ownRoot c p with
  | some x =>
    have ne : name ≠ x := by rintro rfl; exact hn hx
    exact (List.mem_erase_of_ne ne).mpr hl
  | none => exact Joins.fold_inv (fun s : AState Ty => name ∈ s.live) hl (fun _ h _ _ => h)

private theorem argumentsKeepLive {name : String} (hl : name ∈ sa.live)
    (hn : ∀ q, Arg.own (.use q .move) ∈ written → ownRoot c q ≠ some name) :
    name ∈ (written.foldl (checkActual c) (sa, [])).1.live := by
  refine Joins.fold_inv (fun z : AState Ty × List OwnRejection => name ∈ z.1.live) hl ?_
  rintro ⟨s, rs⟩ live arg mem
  cases arg with
  | ref => exact live
  | own l =>
    change name ∈ (useLeaf c s l).1.live
    cases l with
    | lit => exact live
    | use q sp =>
      simp only [useLeaf]
      split
      · exact live
      · cases sp with
        | bare => exact live
        | move =>
          cases consumeRejection c q <;>
            cases countedRejection c c.counted ((resolve s q).map Loc.root) <;>
            first | exact live | exact consumeKeepsLive live (hn q mem)

private theorem writeKeepsLive {name : String} (hl : name ∈ sa.live) (c : Ctx Ty) (p : RPlace Ty) :
    name ∈ (writeEffect c sa p).live := by
  unfold writeEffect
  split
  · exact hl
  · exact Joins.fold_inv (fun s : AState Ty => name ∈ s.live) hl (fun _ h _ _ => h)

/-- An accepted update leaves live the binding its target is in: the target is
accessed again after the arguments are used and the callee's writes are done. -/
theorem updateTargetLive {p : RPlace Ty} {fn : Nat} {ws : List (RPlace Ty)}
    (ok : (evStep c sa (.update p fn written ws)).2 = []) (live : LiveTargets.TargetsLive sa)
    (refs : ∀ g ∈ sa.holders, c.body.isRef g.name = true) {l : Loc Ty} (loc : l ∈ resolve sa p)
    (nd : l.known.hasDeref = false) {y : String} (root : l.root = .binding y) (own : c.body.isOwn y = true) :
    y ∈ (evStep c sa (.update p fn written ws)).1.live := by
  have earlier := earlier_call c sa written ws
  have targets : LiveTargets.TargetsLive (callStep c sa written ws []).1 :=
    (LiveTargets.TrackedLive.call live.tracked c written ws []).all
  have again : placeRejection c (callStep c sa written ws []).1 p = none := by
    simp only [evStep] at ok
    split at ok
    · cases ok
    · split at ok
      · simp at ok
      · assumption
  have step : (evStep c sa (.update p fn written ws)).1 = writeEffect c (callStep c sa written ws []).1 p := by
    simp only [evStep] at ok ⊢
    split at ok
    · cases ok
    · simp only [again]
  rw [step]
  refine writeKeepsLive ?_ c p
  generalize (callStep c sa written ws []).1 = a at earlier targets again
  rw [← earlier.resolve_eq p] at loc
  have parts : namesPart p = false := by
    cases h : namesPart p with
    | false => rfl
    | true => simp [placeRejection, h] at again
  obtain ⟨proot, steps⟩ := p
  have direct : l = .path ⟨proot, steps⟩ → y ∈ a.live := by
    rintro rfl
    have proot : proot = .binding y := root
    subst proot
    have plain : steps.contains StepR.deref = false := nd
    have held : holderOf c ⟨.binding y, steps⟩ = none := by
      unfold holderOf
      split
      · rename_i eq
        have eq : steps = _ := eq
        rw [eq] at plain
        simp at plain
      · rfl
    have top : ownRoot c ⟨.binding y, steps⟩ = some y := by
      simp only [ownRoot, own, plain, Bool.not_false, Bool.and_self, ↓reduceIte]
    simpa [placeRejection, parts, held, deadUseRejection, top] using again
  unfold resolve at loc
  split at loc
  · rename_i r rest hr he
    have hr : proot = .binding r := hr
    have he : steps = .deref :: rest := he
    subst hr he
    split at loc
    · rename_i g found
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp loc
      have old := earlier.targets r
      rw [found, Option.map_some] at old
      obtain ⟨g', found', _⟩ := Option.map_eq_some_iff.mp old.symm
      have name : g'.name = r := by simpa using List.find?_some found'
      have ref := refs g' (List.mem_of_find?_eq_some found')
      rw [name] at ref
      have held : holderOf c (⟨.binding r, .deref :: rest⟩ : RPlace Ty) = some r := by simp [holderOf, ref]
      have valid : g.invalid = none := by
        cases hg : g.invalid with
        | none => rfl
        | some w => simp [placeRejection, parts, held, found, hg] at again
      rw [LiveTargets.root_extend] at root
      exact targets g (List.mem_of_find?_eq_some found) valid t ht y root
    · exact direct (List.mem_singleton.mp loc)
  · exact direct (List.mem_singleton.mp loc)

private theorem callKeepsLive {name : String} (hl : name ∈ sa.live)
    (hn : ∀ q, Arg.own (.use q .move) ∈ written → ownRoot c q ≠ some name)
    (ws : List (RPlace Ty)) (dest : List String) :
    name ∈ (callStep c sa written ws dest).1.live := by
  let input := (written.foldl (checkActual c) (sa, [])).1
  let output := ws.foldl (writeEffect c) input
  have writtenLive : name ∈ output.live :=
    Joins.fold_inv (fun s : AState Ty => name ∈ s.live) (argumentsKeepLive hl hn)
      (fun _ h p _ => writeKeepsLive h c p)
  have windowLive : name ∈ ((windowChanges c ws).foldl (callWindow c) output).live := by
    refine Joins.fold_inv (fun s : AState Ty => name ∈ s.live) writtenLive ?_
    rintro s h ⟨x, w, k⟩ _
    simp only [callWindow, endWindowRefs]
    exact Joins.fold_inv (fun s : AState Ty => name ∈ s.live) h (fun _ h' _ _ => h')
  refine Joins.fold_inv (xs := dest) (f := fun s x => (writeEffect c s (wholeOf x)).bind x)
    (fun s : AState Ty => name ∈ s.live) windowLive ?_
  intro s h x _
  have after := writeKeepsLive h c (wholeOf x)
  simp only [AState.bind]
  split
  · exact after
  · exact List.mem_append_left _ after

/-- A proper part of a moved argument cannot be passed as a
reference, even when a cover hides its depth. -/
theorem localArgumentLive {e : Ev Ty} {fn : Nat} {ws : List (RPlace Ty)}
    {es : List (Ev Ty)} {p : RPlace Ty} {l : Loc Ty} {name : String}
    (formed : nodeFormed c sa es = true) (apart : nodeArgsApart c sa es = true)
    (last : es.getLast? = some e) (call : e.callee = some (fn, ws))
    (pass : Arg.ref p ∈ callActuals e)
    (loc : l ∈ resolve (stateBeforeLast c sa es) p) (root : l.root = .binding name)
    (live : name ∈ (stateBeforeLast c sa es).live) :
    name ∈ (evStep c (stateBeforeLast c sa es) e).1.live := by
  obtain ⟨pairs, empty⟩ := lastCallChecks formed apart last call
  have hn := notMoved pairs empty pass loc root
  cases e with
  | call _ _ writes dest _ => exact callKeepsLive live hn writes dest
  | update target _ args writes =>
    have h := callKeepsLive live hn writes []
    simp only [evStep]
    split
    · exact live
    · change name ∈ (callStep c (stateBeforeLast c sa es) args writes []).1.live at h
      cases eq : callStep c (stateBeforeLast c sa es) args writes [] with
      | mk a rs =>
        rw [eq] at h
        split
        · exact h
        · exact writeKeepsLive (sa := a) h c target
  | _ => cases call

/-- Both controls bind the same signature, including its entry copies.
Only an update has a leading argument outside the event's argument list. -/
theorem checked_call {prog : OwnProgram Ty} {fn fa : Nat} {evs : List (Ev Ty)}
    {rows : List RowEvent}
    {e : Ev Ty} {ws : List (RPlace Ty)} {a : AState Ty} {entry resume : P} {dests : List Place}
    (he : evs.getLast? = some e) (hc : e.callee = some (fa, ws)) (hb : prog[fa]? = some b)
    (ht : evTyped c.tc prog fn c.body e = true)
    (hn : (evStep c (stateBeforeLast c a evs) e).2 = [])
    (hm : callArgsMatch c prog val store act a evs rows (.call entry args dests resume) = true) :
    entriesPaired b args = true ∧
      e.calledRow prog = some (substRow b (callActuals e) (callOffset e), ws) ∧
      CheckedCall c val st store act (stateBeforeLast c a evs) b args (callActuals e) (callOffset e) := by
  cases e with
  | call f as writes d tail =>
    cases tail with
    | true => cases hc
    | false =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨hf, hw⟩ := hc
      subst fa
      subst ws
      simp only [evTyped, hb, Bool.and_eq_true] at ht
      simp only [callArgsMatch, he, paramTys, hb, Option.map_some, Option.getD_some,
        List.length_map, Bool.and_eq_true] at hm
      exact ⟨(Bool.and_eq_true_iff.mp hm.2).2, by simp [Ev.calledRow, hb, callActuals, callOffset],
        ht.1.1, call_actuals (ws := writes) (dest := d) hn,
        fun _ hk => False.elim (Nat.not_lt_zero _ hk), hm.1⟩
  | update p f as writes =>
    simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨hf, hw⟩ := hc
    subst fa
    subst ws
    have hty : argsTyped c.tc c.body b as 1 = true := by
      cases hp : c.body.placeTy c.tc p with
      | none => simp [evTyped, hb, hp] at ht
      | some t =>
        simp only [evTyped, hb, hp, Bool.and_eq_true] at ht
        exact ht.2
    simp only [callArgsMatch, he, paramTys, hb, Option.map_some, Option.getD_some,
      List.length_map, Bool.and_eq_true] at hm
    have hu := checked_update (c := c) (val := val) (store := store)
      (act := act) (sa := stateBeforeLast c a evs) (written := as)
      (updateMatches c val store act a (stateBeforeLast c a evs) evs rows p dests)
      (b.params.map (fun p : String × Ty × BindMode => p.2.1)) (args.take b.params.length) hm.1.1
    exact ⟨(Bool.and_eq_true_iff.mp hm.2).2, by simp [Ev.calledRow, hb, callActuals, callOffset], hty,
      update_actuals hn, hu.1, hu.2.1⟩
  | _ => cases hc

end

/-! ## Coverage of a callee's writes by its caller -/

section
variable {tc : TypeCells Ty} {val : Valuation} {st : Store}

variable [DecidableEq Ty]

/-- An effect suffix adds no referent step. For a cover, attribution
checks the anchor directly. -/
private theorem resolvedBeforeRow {l : Loc Ty} {d : RowPath}
    (nd : (!(l.extend (d.steps.map RowStep.toStepR)).known.hasDeref) = true) :
    Joins.Resolved l := by
  rintro s mem rfl
  have bad : StepR.deref ∈ (l.extend (d.steps.map RowStep.toStepR)).known.steps := by
    cases l with
    | path => exact List.mem_append_left _ mem
    | cover => exact mem
  exact no_referent (xs := (l.extend (d.steps.map RowStep.toStepR)).known.steps) nd bad

/-- The root of an attributed place is determined independently in
each store. No equality of the descriptors read in the two stores is
needed when the static roots themselves are apart. A place in a frozen value is
under none of them. -/
private theorem selectedRoot {act : ActId} {l : Loc Ty} {x : Place}
    (passed : passedRefsOutside st act = true) (nd : Joins.Resolved l)
    (hit : concretizesB tc val st act l x = true) (nf : x.root.isFrozen = false) : RootOK act l.root x.root := by
  have under : Joins.Under (concretize tc val st act l.known) x := by
    cases l with
    | path p =>
      have mem : x ∈ selPlaces tc val st act p := List.contains_iff_mem.mp hit
      rw [ov_selPlaces] at mem
      exact .of_mem mem (ov_covers_refl x)
    | cover => exact (Joins.under_iff.mp hit).under nf
  obtain ⟨y, hy, cover⟩ := under.reach
  rw [ov_conc_fold] at hy
  obtain ⟨r, hr, ry⟩ := ov_fold_covers_nd l.known.steps nd _ y hy
    (.inl ((congrArg Root.isFrozen (ov_covers_iff.mp cover).1).symm.trans nf))
  rw [(ov_covers_iff.mp (ov_covers_trans ry cover)).1, ← Joins.known_root l]
  exact ov_root_ok passed _ r hr

theorem localSelectionRoot {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    {x : Place} {name : String} (hd : Joins.Resolved l)
    (hit : locHolds tc val st act l ts base = true) (hx : x ∈ ts)
    (passed : passedRefsOutside st act = true) (root : x.root = .binding act name) :
    l.root = .binding name := by
  have ok := selectedRoot passed hd (locHolds_concretizesB hit x hx) ((congrArg Root.isFrozen root).trans rfl)
  rw [root] at ok
  cases eq : l.root with
  | binding n =>
    rw [eq] at ok
    change Root.binding act name = .binding act n at ok
    cases ok
    rfl
  | refParam n => rw [eq] at ok; exact (ok name rfl).elim
  | constant n => rw [eq] at ok; cases ok
  | state n => rw [eq] at ok; obtain ⟨o, he⟩ := ok; cases he

/-- An entry reference points outside this activation. A local
write therefore comes from a location with that same binding root. -/
theorem localWriteRoot {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    {x : Place} {pr : Query Ty → Bool} {row : List RowEntry} {d : RowPath} {name : String}
    (hit : locHolds tc val st act l ts base = true) (hx : x ∈ ts)
    (under : underRow tc pr row true (l.extend (d.steps.map RowStep.toStepR)) = true)
    (passed : passedRefsOutside st act = true) (root : (x.below d.below).root = .binding act name) :
    l.root = .binding name := by
  have hd := resolvedBeforeRow (l := l) (d := d) (Bool.and_eq_true_iff.mp under).1
  exact localSelectionRoot hd hit hx passed root

end

/-- Every effect entry has a reference parameter. Its saved entry
target is read even when the parameter has since been rebound. -/
theorem rowParameter {prog : OwnProgram Ty} {b : Body Ty} {e : RowEntry}
    (params : rowsOnRefParams prog = true) (hb : b ∈ prog) (he : e ∈ b.row) :
    ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params := by
  have hr := List.all_eq_true.mp params b hb
  obtain ⟨⟨x, t, mode⟩, hp, hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr e he)
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  exact ⟨t, by rw [← hx.1, ← hx.2]; exact hp⟩

theorem entryWrite {b : Body Ty} {e : RowEntry} {store : Store} {act : ActId}
    {z : Place} (he : e ∈ b.row) (hw : e.cat = .writes)
    (hz : z ∈ heldRowPlaces e.path (store.root? (.binding act (entryName e.path.param)))) :
    z ∈ writeEntryPlaces store b act := by
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  simp only [hw, beq_self_eq_true, ↓reduceIte]
  exact hz

/-! ## The row and its control -/

private theorem noteClaims_record (as : List Access) (m : Machine P) :
    (m.noteClaims as).record = m.record := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem afterRow_record {m : Machine P} (h : m.record = true) (s : StrandId) (store : Store)
    (evs : List RowEvent) : (m.afterRow s store evs).record = true := by
  unfold Machine.afterRow
  rw [noteClaims_record]
  simp [Machine.emit, h]

theorem typed_last_event [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {ev : Ev Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (he : node.evs.getLast? = some ev) :
    evTyped tc prog fn b ev = true := by
  exact (callsTyped_at ht hb (List.mem_of_getElem? hn) (Ev.mem_of_getLast? he)).1

section
variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent}

theorem SeqRun.StepFrom.running {rest : List (Frame P)}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) : R.Running m s st f := by
  obtain ⟨_, _, hnext⟩ := stepBy_next h.2.2.2.1
  exact ⟨⟨h.1.2.2.1, h.1.2.2.1.still h.2.2.2.1 h.2.2.1 hp hm hs⟩, (stepStrand_next_shape hnext).1, h.2.2.1, hp, hm, rest, hs⟩

theorem SeqRun.StepFrom.strandId (h : R.StepFrom m s st m') : st.id = s := by
  have hst := h.2.2.1
  unfold Machine.strand? at hst
  simpa using List.find?_some hst

theorem SeqRun.StepFrom.beforeRow {rest : List (Frame P)}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) :
    R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f rest := by
  have ha := h.2.1.2 (h.running hp hm hs).2.1 s st h.2.2.1
  rw [Strand.awaited_run hm, hp, hs] at ha
  rw [hs]
  exact ha

/-- Calls add their result place to the holes of all older callers.
Returns leave those callers with just the holes already on the stack. -/
theorem SeqRun.StepFrom.waitingAfterRow {rest : List (Frame P)} {ctl : Control P}
    (h : R.StepFrom m s st m') (hw : SuspendedFramesAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: rest)
    (hr : R.result m st f = .ok store evs ctl) :
    (R.valuedAt m).SuspendedAgree (m.afterRow st.id store evs) st.frames ctl.pendingDest f rest := by
  obtain ⟨ha, hb⟩ := h.beforeRow hp hm hs
  rw [h.strandId]
  exact hw C P Ty R m s st f rest store evs ctl h.1 (h.running hp hm hs) hs ha hb h.2.2.2.2.2.1 hr

/-- Realization at the actual running frame of this step needs only the
reached machine and the step, including when no race premise is available. -/
theorem SeqRun.StepFrom.realizesRow {rest : List (Frame P)} {ctl : Control P} {fn j : Nat}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs ctl)
    (hnode : R.nodeOf f.point = some (fn, j)) :
    stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act (rowStoreBefore R.code m st f) st.frames
      (.ok store evs ctl) = true := by
  have hreal := realizes_at_node h.1.1 (h.running hp hm hs) hnode
  unfold Realized.result at hr
  rw [hr] at hreal
  exact hreal

/-- The values a return carries, where its function declares results, are one
for each in order, by the typing of the return event and the control match,
and each has the shape checked by `retFits`. -/
theorem SeqRun.StepFrom.returnValues {rest : List (Frame P)} {r : List Owned}
    {fn j : Nat} {b : Body Ty}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs (.ret r))
    (hnode : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) (declared : b.results ≠ []) :
    r.length = b.results.length ∧ ∀ x ∈ r.zip b.results, fitsTy R.tc x.2 x.1 = true := by
  obtain ⟨c, a, node, hat, ha, hl⟩ := stepRealizes_ok (h.realizesRow hp hm hs hr hnode)
  obtain ⟨b', hb', _, hn, hc⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases hb'
  simp only [stepActs, Bool.and_eq_true] at ha
  have hctl := ha.2
  constructor
  · unfold controlMatches at hctl
    generalize nodeReleases c a node.evs = z at hctl
    obtain ⟨rels, ends⟩ := z
    have hk := (Bool.and_eq_true_iff.mp hctl).2
    split at hk
    · rename_i ss _ he
      have ht := typed_last_event h.1.1.2.2.2.1 hb hn he
      have some_ : b.results.isEmpty = false := by simpa using declared
      simp only [evTyped, some_, Bool.false_and, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ht
      exact (beq_iff_eq.mp hk).trans ht.1
    · cases hk
  · have hfit := (stepLeaves_parts hl).retFits
    rw [hc] at hfit
    exact fun x mem => List.all_eq_true.mp hfit x mem

/-- A successful step with a defined row commits exactly the result of
its control, after the row's writes and its recorded events. -/
theorem SeqRun.StepFrom.control {rest : List (Frame P)} {ctl : Control P}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs ctl) :
    ∃ n e, applyControl R.env (m.afterRow st.id store evs) { st with steps := st.steps + 1 } f rest
      ctl (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
        = .next n e ∧ m' = commit n e := by
  obtain ⟨_, _, hst, hstep, _⟩ := h
  obtain ⟨n, e, hss⟩ := stepBy_next hstep
  refine ⟨n, e, ?_, ?_⟩
  · obtain ⟨hend, ⟨st', hst', hc⟩, hx⟩ := stepStrand_next_shape hss
    rw [hst] at hst'
    cases hst'
    rw [stepStrand_row hend hst hc hx hp hm] at hss
    have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
    unfold Realized.result at hr
    unfold rowStep at hss
    rw [hreach] at hss
    simpa only [Machine.afterRow, hs, hr] using hss
  · unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep

end

end Kernel
