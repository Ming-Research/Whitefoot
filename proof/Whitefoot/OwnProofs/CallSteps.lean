import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.ConstantsKept
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.OccupiedReleases
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.RowKept
import Whitefoot.OwnProofs.RowKeySets
import Whitefoot.OwnProofs.CallAccess
import Whitefoot.OwnProofs.CallFill
import Whitefoot.OwnProofs.CallPosition
import Whitefoot.OwnProofs.CallReplay
import Whitefoot.OwnProofs.CallProjection
import Whitefoot.OwnProofs.RowPrefixBindings
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowPrefixWindows
import Whitefoot.OwnProofs.RowPrefixes
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Waiting
import Whitefoot.RelProofs

/-!
# Part L4, block F, part 3 (#930): a call and a return keep the frame invariant

A call saves the caller at its resume edge, where the result is still
pending. A return uses the destination saved by that call. The proof
tracks the call site through the intervening steps, including transfers.
The caller's resume edge and a loop head at the callee's entry both use
the settled pass of block E.
-/

namespace Kernel

open CallAccess (callActuals earlierAccesses argumentStart)

variable {C P Ty : Type}

/-- A call compares the substituted paths at its running frame. The
node's answers already hold there, with no premise about races. -/
theorem Realized.StepFrom.disjoint [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    {fn j : Nat} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hn : R.nodeOf f.point = some (fn, j))
    (p q : RPlace Ty) (hj : judge R.tc (R.pr fn j) p q = .disjoint)
    (hbp : boundsHold R.tc (R.val m f) m.store f.act p = true)
    (hbq : boundsHold R.tc (R.val m f) m.store f.act q = true)
    (hsp : shapedAlong R.tc (R.val m f) m.store f.act p = true)
    (hsq : shapedAlong R.tc (R.val m f) m.store f.act q = true) :
    ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a.overlaps b = false := by
  obtain ⟨⟨hreal, hprov, hreach, _⟩, hagree, hst, hstep, _⟩ := h
  obtain ⟨_, _, hnext⟩ := stepBy_next hstep
  have hend := (stepStrand_next_shape hnext).1
  have hrun : RunningFrame R.code R.env m s st f := ⟨hreach, hend, hst, hp, hm, rest, hs⟩
  have hstack := hagree.2 hend s st hst
  rw [hs] at hstack
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := hstack.1
  simp only [frameAgrees, Bool.and_eq_true] at hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcells⟩ := hreal
  exact ov_disjoint hcells (hprov m s st f fn j hrun hn _ (KeyVals.refl _)) hf.1.2.2 p q hj hbp hbq hsp hsq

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

private theorem sameRef_eq {v w : Held} (h : v.sameRef w = true) :
    v = w ∧ v.targets.isSome = true := by
  cases v <;> cases w <;> simp [Held.sameRef, Held.targets, Held.base, Held.selectors] at h ⊢ <;> grind

private theorem matching_refs (vs ws : List Held) (hl : vs.length = ws.length)
    (hm : (vs.zip ws).all (fun (v, w) => v.sameRef w) = true) :
    vs = ws ∧ ∀ v ∈ vs, v.targets.isSome = true := by
  induction vs generalizing ws with
  | nil => cases ws <;> simp_all
  | cons v vs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hm
      obtain ⟨rfl, hv⟩ := sameRef_eq hm.1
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
private theorem entry_pair {b : Body Ty} {args : List (String × Held)} {x : String} {t : Ty}
    (hn : args.map Prod.fst = b.boundNames) (hm : entryArgsMatch b args = true)
    (hp : (x, t, BindMode.ref) ∈ b.params) :
    ∃ v : Held, (x, v) ∈ args ∧ (entryName x, v) ∈ args ∧ v.targets.isSome = true := by
  unfold Body.boundNames at hn
  have hs := split_names args _ _ hn
  rw [List.length_map] at hs
  simp only [entryArgsMatch, Bool.and_eq_true] at hm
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

private theorem history_cons (h : History) (e : Event) (es : List Event) :
    h ++ (e :: es).toArray = h.push e ++ es.toArray := by
  simp

/-- Entry records every reference argument, including empty ranges.
Each binding also preserves every reference already valid. -/
private theorem bindEvents_valid (m : Machine P) (s : StrandId) (act : ActId)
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
    (hm : entryArgsMatch b args = true) (hp : (x, t, BindMode.ref) ∈ b.params) :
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

private theorem param_decl {b : Body Ty} {x : String} {t : Ty} {mode : BindMode}
    (hd : b.boundNames.Nodup) (hp : (x, t, mode) ∈ b.params) :
    b.decl? x = some (t, mode) := by
  unfold Body.boundNames at hd
  have hn : (b.params.map Prod.fst).Nodup := (List.nodup_append.mp hd).1
  unfold Body.decl?
  clear hd
  generalize b.params = ps at hn hp ⊢
  induction ps with
  | nil => cases hp
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      simp
    · have hne : p.1 ≠ x := by
        intro he
        apply hn.1
        rw [he]
        exact List.mem_map_of_mem hm
      simpa [List.find?, hne] using ih hn.2 hm

private theorem entry_holder {b : Body Ty} {h : Holder Ty}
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

private theorem bound_name_cases {b : Body Ty} {x : String} (hx : x ∈ b.boundNames) :
    (∃ t, (x, t, BindMode.own) ∈ b.params) ∨
      ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) := by
  rcases List.mem_append.mp hx with hp | hs
  · obtain ⟨⟨y, t, mode⟩, hm, rfl⟩ := List.mem_map.mp hp
    cases mode with
    | own => exact .inl ⟨t, hm⟩
    | ref => exact .inr ⟨y, t, hm, .inl rfl⟩
  · obtain ⟨⟨y, t, mode⟩, hm, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hp, hm⟩ := List.mem_filter.mp hm
    have he : mode = .ref := beq_iff_eq.mp hm
    subst mode
    exact .inr ⟨y, t, hp, .inr rfl⟩

/-- Neither an ordinary parameter nor a saved entry copy can be
mistaken for an argument temporary of a self transfer. -/
private theorem bound_not_arg [DecidableEq Ty] {prog : OwnProgram Ty} {b : Body Ty}
    (hf : namesFormed prog = true) (hb : b ∈ prog) :
    ∀ x ∈ b.boundNames, x.startsWith "$arg" = false := by
  have h := List.all_eq_true.mp hf b hb
  rw [Bool.and_eq_true] at h
  intro x hx
  rw [String.startsWith_string_eq_false_iff]
  rcases List.mem_append.mp hx with hp | he
  · have hh := List.all_eq_true.mp h.2 x (List.mem_append_left _ (List.mem_append_left _
      (by rw [List.map_append]; exact List.mem_append_left _ hp)))
    intro hs
    have hpre : x.startsWith "$" = true := by
      obtain ⟨ys, hy⟩ := hs
      exact String.startsWith_string_iff.mpr ⟨['a', 'r', 'g'] ++ ys, hy⟩
    simp [machineName, hpre] at hh
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    have he : entryName p.1 = "$in" ++ p.1 := by first | rfl | simp [entryName]
    rw [he, String.toList_append]
    rintro ⟨ys, hy⟩
    change ['$','a','r','g'] ++ ys = ['$','i','n'] ++ p.1.toList at hy
    cases hy

/-- A fold of bindings removes old entries only at their own roots. -/
private theorem bindArgs_roots (store : Store) (act : ActId) (args : List (String × Held)) :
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

private structure EntryBindings (b : Body Ty) (store : Store) (act : ActId)
    (args : List (String × Held)) : Prop where
  fresh : ∀ x v, (.binding act x, v) ∉ store.roots
  distinct : b.boundNames.Nodup
  names : args.map Prod.fst = b.boundNames
  copies : entryArgsMatch b args = true
  noArgs : ∀ x ∈ b.boundNames, x.startsWith "$arg" = false

namespace EntryBindings

variable {b : Body Ty} {store : Store} {act : ActId} {args : List (String × Held)}

private theorem lookup (h : EntryBindings b store act args) {x : String} {v : Held}
    (hv : (x, v) ∈ args) : (bindArgs store act args).root? (.binding act x) = some v :=
  bindArgs_lookup _ _ _ (h.names.symm ▸ h.distinct) hv

private theorem member (h : EntryBindings b store act args) {x : String} {v : Held}
    (hv : (.binding act x, v) ∈ (bindArgs store act args).roots) : (x, v) ∈ args := by
  rcases bindArgs_roots store act args _ hv with hm | ⟨y, w, hw, he⟩
  · exact absurd hm (h.fresh x v)
  · cases he
    exact hw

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

private theorem temporary (h : EntryBindings b store act args) (i : Nat) :
    (bindArgs store act args).root? (.binding act (tempName "arg" i)) = none := by
  cases he : (bindArgs store act args).root? (.binding act (tempName "arg" i)) with
  | none => rfl
  | some v =>
    have hn := h.noArgs (tempName "arg" i) (by
      rw [← h.names]
      exact List.mem_map_of_mem (h.member (ov_root?_mem he)))
    have ht : tempName "arg" i = "$arg" ++ toString i := by first | rfl | simp [tempName]
    rw [String.startsWith_string_eq_false_iff, ht, String.toList_append] at hn
    exact absurd ⟨_, rfl⟩ hn

private theorem owners (h : EntryBindings b store act args) :
    ownersLive (bindArgs store act args) b act [] [] (entryState b) = true := by
  unfold ownersLive
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, rfl⟩
  intro r hr
  obtain ⟨x, v, rfl, hv, hx⟩ := h.root hr
  rw [h.lookup hv]
  rcases bound_name_cases hx with ⟨t, hp⟩ | ⟨y, t, hp, he⟩
  · have hl := (SelfTransfer.entry_live b x).mpr ⟨t, hp⟩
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
private theorem key_held {store : Store} {v : Held} (live : selectorRootsLive store v = true)
    {q : Place} (hq : q ∈ v.selectors) : ∃ w, store.get? q = some w := by
  have one := List.all_eq_true.mp live q hq
  cases hg : store.get? q with
  | none => simp [selectorBacked, hg] at one
  | some w => exact ⟨w, rfl⟩

private theorem bindArgs_get (store : Store) (act : ActId) (args : List (String × Held))
    {q : Place} (ho : ∀ x, q.root ≠ .binding act x) :
    (bindArgs store act args).get? q = store.get? q := by
  simp only [Store.get?, bindArgs_other store act args q.root ho]

private theorem bindArgs_exists (store : Store) (act : ActId) (args : List (String × Held))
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

private structure TargetAt (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (t : Ty) (q : Place) : Prop where
  present : store.placeExists q = true
  fits : holdsFitExcept tc store t q [] = true
  typed : typedAt tc store rt t q = true

private def ReferenceAt (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (t : Ty) : Held → Prop
  | .owned _ => False
  | .ref q _ => TargetAt tc store rt t q
  | .range base es _ =>
    rangeHeldOk (base.root, .range base es) = true ∧
      ∃ e, tc.elem t = some e ∧ ∀ q ∈ es, TargetAt tc store rt e q

private structure ArgumentValues (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (b : Body Ty) (args : List (String × Held)) : Prop where
  owned : ∀ x t, (x, t, BindMode.own) ∈ b.params →
    ∃ v, (x, Held.owned v) ∈ args ∧ fitsTy tc t v = true
  reference : ∀ x t, (x, t, BindMode.ref) ∈ b.params →
    ∀ v, (x, v) ∈ args → ReferenceAt tc store rt t v ∧
      (v.base.isNone || (tc.rangeElem? t).isSome) = true
  selectors : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ v, (x, v) ∈ args → selectorRootsLive store v = true

variable {tc : TypeCells Ty} {store : Store} {act : ActId} {rt rt' : Root → Option Ty}
  {b : Body Ty} {args : List (String × Held)} {t : Ty} {v : Held}

/-- The enclosing value can temporarily be incomplete. Only the final
argument targets have to be transported through disjoint edits. -/
private theorem TargetAt.edit {q d : Place} {after : Store} (h : TargetAt tc store rt t q)
    (change : RowKept.Edit store after d) (apart : d.overlaps q = false) :
    TargetAt tc after rt t q := by
  have safe : RowKept.Protected d q :=
    RowKept.protect (fun hc => False.elim (by simp [Place.overlaps, hc] at apart))
  refine ⟨change.existsAt safe h.present, ?_, change.typed safe h.typed⟩
  rcases change with rfl | ⟨_, put⟩
  · exact h.fits
  simpa only [holdsFitExcept, StateProof.get?_put_apart put apart] using h.fits

private theorem ReferenceAt.advance [Code C P] {r : RowContext C P Ty} {i j : Nat} {after : Store}
    {x : Sel} (h : ReferenceAt tc store rt t v) (selected : v.sel? = some x)
    (cuts : CallReplay.Interval r i j store after)
    (edits : CallReplay.During r i j (fun a => a.before = a.after ∨
      (RowKept.Edit a.before a.after a.access.place ∧ (Sel.one a.access.place).beside x))) :
    ReferenceAt tc after rt t v := by
  apply cuts.forward (fun s => ReferenceAt tc s rt t v) h
  intro a lo hi prior
  rcases edits a lo hi with same | ⟨change, apart⟩
  · exact same ▸ prior
  cases v with
  | owned => cases selected
  | ref q =>
    have eq : Sel.one q = x := Option.some.inj selected
    subst x
    exact TargetAt.edit prior change (apart.1 _ List.mem_cons_self _ List.mem_cons_self)
  | range base es =>
    have eq : Sel.elems base es = x := Option.some.inj selected
    subst x
    obtain ⟨ok, e, elem, all⟩ := prior
    exact ⟨ok, e, elem, fun q hq => (all q hq).edit change (apart.1 _ List.mem_cons_self q hq)⟩

private theorem TargetAt.bind {q : Place} (h : TargetAt tc store rt t q)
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

private theorem ArgumentValues.bind (h : ArgumentValues tc store rt b args)
    (ha : act ∉ store.acts) (fresh : ∀ x v, (Root.binding act x, v) ∉ store.roots)
    (ht : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r) :
    ArgumentValues tc (bindArgs store act args) rt' b args := by
  refine ⟨h.owned, ?_, ?_⟩
  rotate_left
  · intro x t hp v hv
    have live := h.selectors x t hp v hv
    refine List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨w, hw⟩ := key_held live hq
    rw [bindArgs_get store act args (held_outside fresh hw)]
    exact List.all_eq_true.mp live q hq
  intro x t hp v hv
  obtain ⟨hr, hk⟩ := h.reference x t hp v hv
  refine ⟨?_, hk⟩
  cases v with
  | owned _ => exact False.elim hr
  | ref q => exact TargetAt.bind hr ha args ht
  | range base es =>
    obtain ⟨hw, e, he, hs⟩ := hr
    exact ⟨hw, e, he, fun q hq => (hs q hq).bind ha args ht⟩

private theorem ReferenceAt.present (h : ReferenceAt tc store rt t v) :
    (v.targets.getD []).all store.placeExists = true := by
  cases v with
  | owned _ => exact False.elim h
  | ref q => exact List.all_eq_true.mpr (fun p hp => by
      rw [List.mem_singleton.mp hp]
      exact TargetAt.present h)
  | range _ es =>
    obtain ⟨_, _, _, hs⟩ := h
    exact List.all_eq_true.mpr (fun p hp => (hs p hp).present)

omit [DecidableEq Ty] in
private theorem rangeElem_eq {t e : Ty} (he : tc.rangeElem? t = some e) :
    tc.elem t = some e := by
  unfold TypeCells.rangeElem? at he
  split at he
  · cases he
  · exact he

private theorem ReferenceAt.fits (h : ReferenceAt tc store rt t v)
    (hk : (v.base.isNone || (tc.rangeElem? t).isSome) = true) :
    selFitsExcept tc store [] t v.sel? = true := by
  cases v with
  | owned _ => exact False.elim h
  | ref q => exact TargetAt.fits h
  | range _ es =>
    obtain ⟨_, e, he, hs⟩ := h
    have hr : tc.rangeElem? t = some e := by
      cases hr : tc.rangeElem? t with
      | none => simp [Held.base, hr] at hk
      | some _ => exact (rangeElem_eq hr).symm.trans he
    simp only [Held.sel?, selFitsExcept, hr]
    exact List.all_eq_true.mpr (fun p hp => (hs p hp).fits)

private theorem ReferenceAt.typed (h : ReferenceAt tc store rt t v) :
    (match v with
     | .ref q _ => typedAt tc store rt t q
     | .range _ es _ =>
       match tc.elem t with
       | some e => es.all (typedAt tc store rt e)
       | none => false
     | _ => true) = true := by
  cases v with
  | owned _ => rfl
  | ref q => exact TargetAt.typed h
  | range _ es =>
    obtain ⟨_, e, he, hs⟩ := h
    simp only [he]
    exact List.all_eq_true.mpr (fun p hp => (hs p hp).typed)

/-- A passed range retains its base even when the element list is empty.
In that case no element can witness the base's activation. -/
private def BasesOutside (b : Body Ty) (act : ActId) (args : List (String × Held)) : Prop :=
  ∀ x t, (x, t, BindMode.ref) ∈ b.params →
    ∀ base es ks, (x, Held.range base es ks) ∈ args → outsideAct act base = true

private theorem EntryBindings.wellFormed (h : EntryBindings b store act args)
    (ha : act ∉ store.acts) (hv : ArgumentValues tc store rt b args)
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
              obtain rfl : q = base := by simpa [Held.support, Held.base] using hq
              exact hb y t hp q es ks hw'
            | _ => simp [Held.support, Held.base] at hq
          · obtain ⟨z, hz⟩ := key_held (hv.selectors y t hp w hw') hq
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

private theorem EntryBindings.fits (h : EntryBindings b store act args)
    (hv : ArgumentValues tc (bindArgs store act args) rt b args) :
    fitsIn tc (bindArgs store act args) b act [] (entryState b) = true := by
  simp only [fitsIn, liveFit, entryTargetsFit, temporariesFit, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨t, hp⟩ := (SelfTransfer.entry_live b x).mp hx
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
  · intro r hr
    obtain ⟨x, _, rfl, _, hx⟩ := h.root hr
    simp [isArgName, h.noArgs x hx]

private theorem EntryBindings.typed (h : EntryBindings b store act args)
    (hv : ArgumentValues tc (bindArgs store act args) rt b args) :
    refsTyped tc (bindArgs store act args) rt b act (entryState b) = true := by
  simp only [refsTyped, entriesTyped, holderTyped, bindingTyped]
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
        have ht := (hv.reference x t hm v hx).1.typed
        rw [Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨.inr ?_, ?_⟩
        · rw [h.lookup hc]
          cases v <;> exact ht
        · rw [h.temporary] <;> rfl
  · apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨x, t, hp, rfl⟩ := entry_holder hg
    obtain ⟨v, hx, _, _⟩ := entry_pair h.names h.copies hp
    have ht := (hv.reference x t hp v hx).1.typed
    simp only [param_decl h.distinct hp, h.lookup hx]
    cases v <;> exact ht

/-- The caller supplies the arguments in its store. Binding them preserves
their targets, whereas the new binding events establish validity and the
entry copies witness precisely the locations in the initial state. -/
private theorem EntryBindings.agree (h : EntryBindings b store act args)
    (ha : act ∉ store.acts) (hv : ArgumentValues tc store rt b args)
    (hb : BasesOutside b act args) (hw : rangesWellFormed store = true)
    (ht : ∀ r, (∀ x, r ≠ .binding act x) → rt' r = rt r)
    (hap : rowsApartHeld (bindArgs store act args) b act = true)
    (m : Machine P) (s : StrandId) (hr : m.record = true) (val : Valuation) :
    frameAgrees tc val (bindArgs store act args) (m.emit s (bindEvents act args)).trace
      rt' b act [] [] (entryState b) = true := by
  have hv' := hv.bind ha h.fresh ht
  simp only [frameAgrees, Bool.and_eq_true]
  refine ⟨⟨⟨h.fits hv', h.owners⟩, ⟨⟨hap, h.typed hv'⟩, h.wellFormed ha hv hb hw⟩⟩,
    List.all_eq_true.mpr ?_⟩
  intro g hg
  obtain ⟨x, t, hp, rfl⟩ := entry_holder hg
  obtain ⟨v, ts, hx, hts, hroot, _, hvalid, hloc⟩ :=
    entry_reference tc val m s act store hr h.distinct h.names h.copies hp
  obtain ⟨href, hk⟩ := hv'.reference x t hp v hx
  have he := href.present
  rw [hts] at he
  have hf := href.fits hk
  have hl := hv'.selectors x t hp v hx
  simp [hroot, hts, hloc, hvalid, heldFits, param_decl h.distinct hp, hf, hl] at he ⊢
  exact he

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
private theorem argLocHolds_parts {tc : TypeCells Ty} {val : Valuation} {store : Store}
    {l : Loc Ty} {ts : List Place} {base : Option Place}
    {act : ActId} (h : argLocHolds tc val store act l ts base = true) :
    Joins.Resolved l ∧ locHolds tc val store act l ts base = true := by
  simp only [argLocHolds, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun s hs he => ?_, h.2⟩
  subst he
  simp [RPlace.hasDeref, hs] at h

/-- The origin walk needs the selected places and the checks on the
written projections. It does not choose a static candidate at a join. -/
private structure ArgumentWalk (c : Ctx Ty) (val : Valuation) (store : Store)
    (act : ActId) (p : RPlace Ty) (v : Held) : Prop where
  bounded : boundedIn (fun q => q.holds c.tc val store act) p = true
  variants : variantsProved (fun q => q.holds c.tc val store act) p = true
  concrete : ∃ sel, v.sel? = some sel ∧ concretize c.tc val store act p = some sel

omit [DecidableEq Ty] in
private theorem ArgumentWalk.of_checked {p : RPlace Ty} {v : Held} {x : Sel}
    (checked : CallReplay.Checked c.tc val store act p x) (held : v.sel? = some x) :
    ArgumentWalk c val store act p v :=
  ⟨checked.bounds, checked.variants, x, held, checked.concrete⟩

/-- What the call checks of a reference argument, all in the store left
for the call: the location it selects, its bounds and variants, and its
exact selection [REF-1, REF-4]. -/
private structure SelectedArgument (c : Ctx Ty) (val : Valuation) (store : Store)
    (act : ActId) (sa : AState Ty) (p : RPlace Ty) (v : Held) : Prop where
  location : ∃ ts l, v.targets = some ts ∧ l ∈ resolve sa p ∧
    argLocHolds c.tc val store act l ts v.base = true
  formed : resolveFormation c val store act [] p = v.sel?
  keys : v.selectors = pathSelectors store act (fun _ => none) p
  walk : ArgumentWalk c val store act p v

private structure TypedArgument (c : Ctx Ty) (t : Ty) (p : RPlace Ty) : Prop where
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

private theorem split_last {α : Type} {es : List α} {e : α} (he : es.getLast? = some e) :
    es = es.dropLast ++ [e] := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    cases xs with
    | nil => simp at he; subst e; rfl
    | cons y ys =>
      rw [List.getLast?_cons_cons] at he
      exact congrArg (List.cons x) (ih he)

/-- A one-place selection cannot be the result of a range-forming step.
This applies to both a written prefix and the argument passed. -/
private theorem single_not_range {p : RPlace Ty} {q : Place} {tc : TypeCells Ty}
    (hc : concretize tc val store act p = some (.one q)) (hr : p.formsRange = true) : False := by
  obtain ⟨r, steps⟩ := p
  simp only [RPlace.formsRange] at hr
  cases hl : steps.getLast? with
  | none => rw [hl] at hr; cases hr
  | some s =>
    rw [hl] at hr
    rw [split_last hl, ov_conc_snoc] at hc
    obtain ⟨sel, _, hs⟩ := Option.bind_eq_some_iff.mp hc
    cases s <;> simp at hr
    all_goals cases sel <;> simp [selStep, Option.map_eq_some_iff] at hs
    all_goals split at hs <;> simp [Option.map_eq_some_iff] at hs

private theorem ReferenceAt.forParameter {p : RPlace Ty} {u t : Ty} {v : Held} {rt : Root → Option Ty}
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

private theorem fold_prefix {α β : Type} (step : α → β → Option α)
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
private structure ArgumentPoint (c : Ctx Ty) (val : Valuation) (store : Store)
    (act : ActId) (p : RPlace Ty) (t : Ty) (sel : Sel) : Prop where
  type : c.body.placeTy c.tc p = some t
  selection : concretize c.tc val store act p = some sel

omit [DecidableEq Ty] in
/-- This needs only the type and selection. An update can have taken
the selected value out of the store already. -/
private theorem ArgumentPoint.atPrefix {p : RPlace Ty} {t : Ty} {target : Sel}
    (h : ArgumentPoint c val store act p t target) (n : Nat) :
    ∃ u sel, ArgumentPoint c val store act (p.take n) u sel := by
  obtain ⟨hty, hs⟩ := h
  rw [placeTy_fold] at hty
  obtain ⟨u, hu⟩ := fold_prefix (stepTy c.tc) p.steps _ hty n
  obtain ⟨sel, he⟩ := fold_prefix (selStep c.tc val store) p.steps (rootSel store act p.root) hs n
  refine ⟨u, sel, ?_, he⟩
  rw [placeTy_fold]
  exact hu

private theorem ArgumentWalk.point {p : RPlace Ty} {t : Ty} {v : Held}
    (h : ArgumentWalk c val store act p v) (ht : TypedArgument c t p) (n : Nat) :
    ∃ u sel, ArgumentPoint c val store act (p.take n) u sel := by
  obtain ⟨u, hty, _⟩ := ht.result
  obtain ⟨sel, _, hs⟩ := h.concrete
  exact ArgumentPoint.atPrefix (show ArgumentPoint c val store act p u sel from ⟨hty, hs⟩) n

omit [DecidableEq Ty] in
private theorem ArgumentPoint.next {p : RPlace Ty} {t u : Ty} {sel sel' : Sel} {s : StepR Ty}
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

private theorem ArgumentWalk.indexBound {p : RPlace Ty} {v : Held} {n : Nat} {t u : Ty}
    {i : Sym} {sel : Sel} (h : ArgumentWalk c val store act p v)
    (hs : p.steps[n]? = some (.index t i)) (hp : ArgumentPoint c val store act (p.take n) u sel) :
    ∃ len, ovLen store (some sel) = some len ∧ val i < len := by
  have hb := List.all_eq_true.mp h.bounded n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  rw [hs] at hb
  rw [← hp.selection]
  exact ov_ltLen (b := p.take n) hb

private theorem ArgumentWalk.rangeBound {p : RPlace Ty} {v : Held} {n : Nat} {t u : Ty}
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
private theorem ArgumentPoint.activeTag {p : RPlace Ty} {n tag i : Nat}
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
private theorem ArgumentPoint.field {p : RPlace Ty} {u w : Ty} {n i : Nat}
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
private theorem ArgumentPoint.payload {p : RPlace Ty} {u w : Ty} {n tag i : Nat}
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
private theorem ArgumentPoint.elemBase {p : RPlace Ty} {u : Ty} {n : Nat} {s : StepR Ty} {sel : Sel}
    (ht : argumentLayoutTyped c.tc c.body p = true) (hs : p.steps[n]? = some s)
    (hp : ArgumentPoint c val store act (p.take n) u sel) (slot : s.isSlot = true) :
    c.tc.primitive u = false ∧ c.tc.handle u = false := by
  have hf := List.all_eq_true.mp ht n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  cases s <;> simp only [StepR.isSlot, Bool.false_eq_true] at slot <;> simpa [hs, hp.type] using hf

/-- The common slot check types the actual prefix. The tag may differ
when the step uses offsets within an already selected range. -/
private theorem TypedArgument.slotBase {p : RPlace Ty} {t u a : Ty} {n : Nat}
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
private theorem TypedArgument.noKeys {p : RPlace Ty} {t u : Ty} {n : Nat} {i : Sym} {sel : Sel}
    (ht : TypedArgument c t p) (hs : p.steps[n]? = some (.keys i))
    (hp : ArgumentPoint c val store act (p.take n) u sel) : False := by
  have check := (slot_path_typed ht.storage (List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hs, rfl⟩)).2 n
    (List.getElem?_eq_some_iff.mp hs).1
  simp [slotStepTyped, hp.type, hs] at check

/-- A byte key steps from a map [PRE-1]. -/
private theorem TypedArgument.keyedBase {p : RPlace Ty} {t u : Ty} {n : Nat} {i : Sym} {sel : Sel}
    (ht : TypedArgument c t p) (hs : p.steps[n]? = some (.key i))
    (hp : ArgumentPoint c val store act (p.take n) u sel) : c.tc.keyed u = true := by
  have check := (slot_path_typed ht.storage (List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hs, rfl⟩)).2 n
    (List.getElem?_eq_some_iff.mp hs).1
  simp only [slotStepTyped, hp.type, hs, Bool.and_eq_true] at check
  exact check.1.1

/-- Even an empty selection has an element type at its written base. -/
private theorem TypedArgument.element {p : RPlace Ty} {t u : Ty} {n : Nat}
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

private def SelectionAt (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty)
    (t : Ty) : Sel → Prop
  | .one q => TargetAt tc store rt t q
  | .elems base es =>
    rangeHeldOk (base.root, .range base es) = true ∧
      ∃ e, tc.elem t = some e ∧ ∀ q ∈ es, TargetAt tc store rt e q

private theorem SelectionAt.reference {tc : TypeCells Ty} {rt : Root → Option Ty}
    {t : Ty} {sel : Sel} {v : Held} (h : SelectionAt tc store rt t sel)
    (hv : v.sel? = some sel) : ReferenceAt tc store rt t v := by
  cases v with
  | owned _ => cases hv
  | ref q =>
    have eq : Sel.one q = sel := Option.some.inj hv
    subst sel
    exact h
  | range base es =>
    have eq : Sel.elems base es = sel := Option.some.inj hv
    subst sel
    obtain ⟨hok, e, he, hall⟩ := h
    exact ⟨hok, e, he, hall⟩

/-- All range forms built from a descriptor use distinct slots of the
same base. The element proof only needs the individual logical offsets. -/
private theorem SelectionAt.slots {tc : TypeCells Ty} {rt : Root → Option Ty}
    {t e : Ty} {q : Place} {head cap : Nat} {offs : List Nat}
    (hl : LawfulSubscripts tc) (hinj : (tc.subscript t).injective = true)
    (he : tc.elem t = some e) (hb : ∀ k ∈ offs, k < cap) (hn : offs.Nodup)
    (ht : ∀ k ∈ offs, TargetAt tc store rt e (q.below [Layout.slots, (tc.subscript t).slot head cap k])) :
    SelectionAt tc store rt t (.elems q (slotPlaces (tc.subscript t) q head cap offs)) := by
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
private theorem SelectionAt.offset {rt : Root → Option Ty} {base : Place} {es : List Place}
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

private theorem SelectionAt.slice {rt : Root → Option Ty} {base : Place} {es : List Place}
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

omit [DecidableEq Ty] in
/-- A part that no exemption names holds a value that fits its type but
at the exemptions under it. -/
private theorem field_at_except {ex : List Path} {ts : List Ty} {ps : Parts} {k i : Nat} {u : Ty}
    (hf : partsFitF (fitsF tc n) ex k ts ps = true) (hi : ts[i]? = some u)
    (kept : (pathsUnder ex (k + i)).contains [] = false) :
    ∃ w, ps.get? i = some (some w) ∧ fitsF tc n u w (pathsUnder ex (k + i)) = true := by
  induction ts generalizing ps k i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero =>
      have eq : t = u := by simpa using hi
      subst u
      simp only [Nat.add_zero] at kept ⊢
      cases ps with
      | nil => simp [partsFitF] at hf
      | vacant r =>
        have nm : [] ∉ pathsUnder ex k := fun mem => by simp at kept; exact kept mem
        simp [partsFitF, nm] at hf
      | full w r =>
        simp only [partsFitF, kept, Bool.false_or, Bool.and_eq_true] at hf
        exact ⟨w, rfl, hf.1⟩
    | succ i =>
      have idx : k + 1 + i = k + (i + 1) := by omega
      have hi' : ts[i]? = some u := by simpa using hi
      cases ps with
      | nil => simp [partsFitF] at hf
      | vacant r =>
        simp only [partsFitF, Bool.and_eq_true] at hf
        obtain ⟨w, hw, fw⟩ := ih (ps := r) (k := k + 1) (i := i) hf.2 hi' (by rw [idx]; exact kept)
        exact ⟨w, by simpa [Parts.get?] using hw, by rw [← idx]; exact fw⟩
      | full x r =>
        simp only [partsFitF, Bool.and_eq_true] at hf
        obtain ⟨w, hw, fw⟩ := ih (ps := r) (k := k + 1) (i := i) hf.2 hi' (by rw [idx]; exact kept)
        exact ⟨w, by simpa [Parts.get?] using hw, by rw [← idx]; exact fw⟩

omit [DecidableEq Ty] in
/-- An occupied slot that no exemption names holds a value that fits the
element type but at the exemptions under it. -/
private theorem slot_at_except {e : Ty} {sl : List Path} {ps : Parts} {k i : Nat} {w : Owned}
    (hf : slotsFitF (fitsF tc n e) sl k ps = true) (hg : ps.get? i = some (some w))
    (kept : (pathsUnder sl (k + i)).contains [] = false) :
    fitsF tc n e w (pathsUnder sl (k + i)) = true := by
  induction i generalizing ps k with
  | zero =>
    simp only [Nat.add_zero] at kept ⊢
    cases ps with
    | nil => simp [Parts.get?] at hg
    | vacant r => simp [Parts.get?] at hg
    | full x r =>
      have eq : x = w := by simpa [Parts.get?] using hg
      subst eq
      simp only [slotsFitF, kept, Bool.false_or, Bool.and_eq_true] at hf
      exact hf.1
  | succ i ih =>
    have idx : k + 1 + i = k + (i + 1) := by omega
    cases ps with
    | nil => simp [Parts.get?] at hg
    | vacant r =>
      simp only [slotsFitF] at hf
      have fit := ih (ps := r) (k := k + 1) hf (by simpa [Parts.get?] using hg) (by rw [idx]; exact kept)
      rw [idx] at fit
      exact fit
    | full x r =>
      simp only [slotsFitF, Bool.and_eq_true] at hf
      have fit := ih (ps := r) (k := k + 1) hf.2 (by simpa [Parts.get?] using hg) (by rw [idx]; exact kept)
      rw [idx] at fit
      exact fit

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
      simp only [hv, ht] at hb
      obtain ⟨w, hget, hfit⟩ := field_at_fit hb hi
      exact ⟨w, by simp [Owned.at?, hget], hfit⟩

omit [DecidableEq Ty] in
/-- `aggregate_field_fit` for a value that fits but at the relative paths
`ex`, at a field that none of them names. -/
private theorem part_fit_except {n : Nat} {ex : List Path}
    (hf : fitsF tc (n + 1) t (.agg heap tag ps) ex = true) (top : ex.contains [] = false)
    (he : tc.elem t = none) (hi : partTy tc t (.agg heap tag ps) i = some u)
    (kept : (pathsUnder ex i).contains [] = false) :
    ∃ w, (Owned.agg heap tag ps).at? [i] = some w ∧ fitsF tc n u w (pathsUnder ex i) = true := by
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he] at hf
  have hb := hf.2
  cases hv : tc.variants t with
  | nil =>
    simp only [partTy, hv] at hi
    simp only [hv] at hb
    by_cases ks : tc.keySet t = true ∧ (tc.fields t).isEmpty = true
    · have none : tc.fields t = [] := by simpa using ks.2
      simp [none] at hi
    rw [ite_eq_right ks] at hb
    obtain ⟨w, hget, hfit⟩ := field_at_except (k := 0) hb hi (by simpa using kept)
    exact ⟨w, by simp [Owned.at?, hget], by simpa using hfit⟩
  | cons fs rest =>
    cases ht : (fs :: rest)[tag]? with
    | none => simp [hv, ht] at hb
    | some fields =>
      simp only [partTy, hv, ht, Option.getD_some] at hi
      simp only [hv, ht] at hb
      obtain ⟨w, hget, hfit⟩ := field_at_except (k := 0) hb hi (by simpa using kept)
      exact ⟨w, by simp [Owned.at?, hget], by simpa using hfit⟩

omit [DecidableEq Ty] in
/-- A map that fits but at the relative paths `ex` has the parts of a map. The
entry of a key it does not store fits, and so does each entry it stores that
`ex` does not name [PRE-1]. -/
private theorem keyed_fit_except {n : Nat} {ex : List Path}
    (hf : fitsF tc (n + 1) t (.agg heap tag ps) ex = true) (top : ex.contains [] = false)
    (he : tc.elem t = some e) (keyed : tc.keyed t = true) :
    ∃ cap s, ps = RowKept.mapParts cap s ∧ fitsF tc n e (.agg false 0 .nil) [] = true ∧
      s.fits (fitsF tc n e) (pathsUnder ex Layout.slots) 0 = true := by
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, keyed] at hf
  have shape := hf.2
  obtain ⟨cap, s, rfl⟩ : ∃ cap s, ps = RowKept.mapParts cap s := by
    split at shape
    · first | exact ⟨_, _, rfl⟩ | (refine ⟨_, _, ?_⟩; assumption)
    · contradiction
  simp only [RowKept.mapParts, Bool.and_eq_true] at shape
  exact ⟨cap, s, rfl, shape.1.2, shape.2⟩

private theorem map_read {cap : Int} {s : Sparse} {j : Nat} :
    (Owned.agg heap tag (RowKept.mapParts cap s)).at? [Layout.slots, j] = s.get j := by
  simp only [RowKept.mapParts, Layout.slots, Owned.at?, Parts.get?]
  cases s.get j <;> rfl

omit [DecidableEq Ty] in
/-- An entry read from a map fits but at the exemptions under it, stored or
not. -/
private theorem entry_fit_except {n j : Nat} {holes : List Path} {s : Sparse}
    (absent : fitsF tc n e (.agg false 0 .nil) [] = true) (fits : s.fits (fitsF tc n e) holes 0 = true)
    (read : s.get j = some w) (kept : (pathsUnder holes j).contains [] = false) :
    fitsF tc n e w (pathsUnder holes j) = true := by
  cases hq : s.find? j with
  | none =>
    have eq : some (Owned.agg false 0 .nil) = some w := by
      rw [← read]; simp [Sparse.get, hq, Sparse.unpack]
    rw [← Option.some.inj eq]
    exact fitsF_with_holes tc n e _ _ absent
  | some qs =>
    have found := RowKept.find_of_fits s 0 fits j qs hq
    rw [Nat.zero_add] at found
    obtain ⟨ne, fit⟩ := found.resolve_left (by rw [kept]; exact Bool.false_ne_true)
    have eq : some (Owned.agg false 1 qs) = some w := by
      rw [← read]
      cases qs with
      | nil => exact absurd rfl ne
      | vacant _ | full _ _ => simp [Sparse.get, hq, Sparse.unpack]
    rw [← Option.some.inj eq]
    exact fit

omit [DecidableEq Ty] in
/-- A storage that fits but at the relative paths `ex` is a map, or its window
exempts exactly the slots `ex` names. A slot none of them names fits the
element type but at the exemptions under it. -/
private theorem storage_fit_except {n : Nat} {ex : List Path}
    (hf : fitsF tc (n + 1) t (.agg heap tag ps) ex = true) (top : ex.contains [] = false)
    (he : tc.elem t = some e) :
    (tc.keyed t = true ∨ windowShapedExcept tc t (.agg heap tag ps)
        (fun j => (pathsUnder (pathsUnder ex Layout.slots) j).contains []) = true) ∧
    ∀ j w, (Owned.agg heap tag ps).at? [Layout.slots, j] = some w →
      (pathsUnder (pathsUnder ex Layout.slots) j).contains [] = false →
      fitsF tc n e w (pathsUnder (pathsUnder ex Layout.slots) j) = true := by
  by_cases keyed : tc.keyed t = true
  · obtain ⟨cap, s, rfl, absent, fits⟩ := keyed_fit_except hf top he keyed
    exact ⟨.inl keyed, fun j w ha kept => entry_fit_except absent fits (map_read.symm.trans ha) kept⟩
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, keyed] at hf
  obtain ⟨hw, hs⟩ := hf.2
  refine ⟨.inr hw, ?_⟩
  intro j w ha kept
  split at hs
  · simp only [Layout.slots, Owned.at?, Parts.get?] at ha
    split at ha
    · rename_i a hg
      have eq : a = w := Option.some.inj ha
      subst w
      simpa using slot_at_except (k := 0) hs hg (by simpa using kept)
    · cases ha
  · cases hs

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

private theorem TargetAt.value (h : TargetAt tc store rt t q) :
    ∃ v, store.get? q = some (.owned v) ∧ fitsTy tc t v = true := by
  have hf := h.fits
  simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
    show ([] : List Path).contains [] = false from rfl, Bool.false_or] at hf
  split at hf
  · rename_i v hg
    exact ⟨v, hg, hf⟩
  · cases hf

private theorem TargetAt.aggregate (h : TargetAt tc store rt t q)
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
private theorem TargetAt.project {path : Path} (h : TargetAt tc store rt t q)
    (hg : store.get? q = some (.owned v)) (hw : v.at? path = some w) (hf : fitsTy tc u w = true)
    (part : typeAtPath tc t v path = some u) :
    TargetAt tc store rt u (q.below path) := by
  obtain ⟨hex, hget⟩ := child_read h.present hg hw
  refine ⟨hex, ?_, ?_⟩
  · simpa [holdsFitExcept, exemptUnder, hget, fitsTyExcept, fitsTy] using hf
  · exact CallFill.typed_below h.typed hg part

private theorem TargetAt.part (h : TargetAt tc store rt t q)
    (hg : store.get? q = some (.owned (.agg heap tag ps))) (he : tc.elem t = none)
    (hi : partTy tc t (.agg heap tag ps) i = some u) :
    TargetAt tc store rt u (q.below [i]) := by
  obtain ⟨v, hv, hf⟩ := h.value
  have eq := Held.owned.inj (Option.some.inj (hv.symm.trans hg))
  subst v
  obtain ⟨w, hw, hfit⟩ := aggregate_field_fit hf he hi
  exact h.project hg hw hfit (by simp [typeAtPath, fitsTy_agg_steps hf, he, hi])

private theorem TargetAt.storage {len head cap : Nat} (h : TargetAt tc store rt t q)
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

private theorem TargetAt.slot {len head cap k : Nat} (h : TargetAt tc store rt t q)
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
/-- In a storage whose window exempts the slots `free` names, a read of a
slot it does not exempt witnesses membership in the current window. No
inference like this is valid at an exempt slot. -/
private theorem occupied_slot_except {j : Nat} {free : Nat → Bool}
    (base : RowEdit.storageAt tc store rt q = some t)
    (get : store.get? q = some (.owned v)) (shape : windowShapedExcept tc t v free = true)
    (kept : free j = false) (read : v.at? [Layout.slots, j] = some w) :
    slotFilled tc store rt (q.below [Layout.slots, j]) = true := by
  have self : (⟨q.root, q.path⟩ : Place) = q := by cases q; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base]
  unfold windowShapedExcept at shape
  split at shape
  · simp only [Layout.slots, Owned.at?, Parts.get?] at read
    split at read
    · rename_i x hx
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at shape
      have bound := rel_parts_get?_lt _ _ _ hx
      rw [shape.1.1.1] at bound
      have hit := shape.2 j (List.mem_range.mpr bound)
      rw [kept, Bool.false_or, hx] at hit
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      simpa [descriptor, wordAt, ov_get_below get, Layout.len, Layout.head, Layout.cap,
        Owned.at?, Parts.get?] using hit
    · contradiction
  · contradiction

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
private theorem TargetAt.inheritedSlot {j : Nat} (h : TargetAt tc store rt t q)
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

omit [DecidableEq Ty] in
/-- Follow a physical address down a value that fits but at the relative
paths `ex`, none of which is a prefix of the address of a slot. The window
of the slot's storage counts the slot filled once it holds a value: an
exemption frees only the parts it names. -/
private theorem slotOfFit {j : Nat} : ∀ (l : Path) {q : Place} {t : Ty} {n : Nat} {v : Owned}
    {ex : List Path},
    store.get? q = some (.owned v) → fitsF tc n t v ex = true →
    (∀ p ∈ ex, ¬ p <+: l ++ [Layout.slots, j]) →
    RowEdit.addressTy tc store rt q = some t → RowEdit.route tc store q t l = some u →
    RowEdit.storageAt tc store rt (q.below l) = some u →
    (v.at? (l ++ [Layout.slots, j])).isSome = true →
    slotFilled tc store rt (q.below (l ++ [Layout.slots, j])) = true
  | [], q, t, n, v, ex, get, fit, free, _, route, base, read => by
    have eq : t = u := Option.some.inj route
    subst u
    have hb : RowEdit.storageAt tc store rt q = some t := by simpa [Place.below] using base
    obtain ⟨_, outer, e, el⟩ := RowEdit.storage_facts hb
    obtain ⟨hp, hh⟩ := Bool.or_eq_false_iff.mp outer
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp read
    have top : ex.contains [] = false :=
      Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) ⟨_, rfl⟩
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      cases v with
      | agg heap tag ps =>
        have kept : (pathsUnder (pathsUnder ex Layout.slots) j).contains [] = false :=
          Bool.eq_false_iff.mpr fun mem =>
            free _ (mem_pathsUnder.mp (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)))
              (List.prefix_refl _)
        rcases (storage_fit_except fit top el).1 with keyed | shape
        · exact SlotFilled.keyed_slot hb keyed j
        · simpa [Place.below] using occupied_slot_except hb get shape kept (by simpa using hw)
      | _ => simp [fitsF, hp, hh, show ([] : Path) ∉ ex from fun mem => free [] mem ⟨_, rfl⟩] at fit
  | i :: rest, q, t, n, v, ex, get, fit, free, addr, route, base, read => by
    have top : ex.contains [] = false :=
      Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) ⟨_, rfl⟩
    rw [RowEdit.route] at route
    split at route
    · contradiction
    rename_i data
    have outer := Bool.eq_false_iff.mpr data
    obtain ⟨hp, hh⟩ := Bool.or_eq_false_iff.mp outer
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      cases v with
      | agg heap tag ps =>
        cases el : tc.elem t with
        | none =>
          simp only [el, get] at route
          obtain ⟨a, field, tail⟩ := Option.bind_eq_some_iff.mp route
          have step : RowEdit.route tc store q t [i] = some a := by
            simp [RowEdit.route, outer, el, get, field]
          have kept : (pathsUnder ex i).contains [] = false :=
            Bool.eq_false_iff.mpr fun mem =>
              free _ (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)) ⟨rest ++ [Layout.slots, j], rfl⟩
          obtain ⟨w, hw, fw⟩ := part_fit_except fit top el field kept
          have child : store.get? (q.below [i]) = some (.owned w) := by
            rw [CallFill.below get [i], hw] <;> rfl
          have sub : ∀ p ∈ pathsUnder ex i, ¬ p <+: rest ++ [Layout.slots, j] := by
            intro p mem pre
            obtain ⟨t', ht⟩ := pre
            exact free _ (mem_pathsUnder.mp mem) ⟨t', by simp [ht]⟩
          have deeper : (w.at? (rest ++ [Layout.slots, j])).isSome = true := by
            rw [show i :: rest ++ [Layout.slots, j] = [i] ++ (rest ++ [Layout.slots, j]) from rfl,
              ov_at?_append, hw] at read
            exact read
          have result := slotOfFit rest child fw sub (CallFill.descend addr step) tail
            (by simpa [Place.below] using base) deeper
          simpa [Place.below] using result
        | some e =>
          cases rest with
          | nil => simp [el] at route
          | cons k tail =>
            have eq : i = Layout.slots := by
              by_cases same : i = Layout.slots
              · exact same
              · simp [el, same] at route
            subst i
            simp only [el, beq_self_eq_true, ↓reduceIte] at route
            have step : RowEdit.route tc store q t [Layout.slots, k] = some e := by
              simp [RowEdit.route, outer, el]
            rw [show Layout.slots :: k :: tail ++ [Layout.slots, j] =
                [Layout.slots, k] ++ (tail ++ [Layout.slots, j]) from rfl, ov_at?_append] at read
            cases hw : (Owned.agg heap tag ps).at? [Layout.slots, k] with
            | none =>
              rw [hw] at read
              cases read
            | some w =>
              have deeper : (w.at? (tail ++ [Layout.slots, j])).isSome = true := by
                rw [hw] at read
                exact read
              have kept : (pathsUnder (pathsUnder ex Layout.slots) k).contains [] = false :=
                Bool.eq_false_iff.mpr fun mem =>
                  free _ (mem_pathsUnder.mp (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)))
                    ⟨tail ++ [Layout.slots, j], rfl⟩
              have fw := (storage_fit_except fit top el).2 k w hw kept
              have child : store.get? (q.below [Layout.slots, k]) = some (.owned w) := by
                rw [CallFill.below get [Layout.slots, k], hw] <;> rfl
              have sub : ∀ p ∈ pathsUnder (pathsUnder ex Layout.slots) k,
                  ¬ p <+: tail ++ [Layout.slots, j] := by
                intro p mem pre
                obtain ⟨t', ht⟩ := pre
                exact free _ (mem_pathsUnder.mp (mem_pathsUnder.mp mem)) ⟨t', by simp [ht]⟩
              have result := slotOfFit tail child fw sub (CallFill.descend addr step) route
                (by simpa [Place.below] using base) deeper
              simpa [Place.below] using result
      | _ => simp [fitsF, hp, hh, show ([] : Path) ∉ ex from fun mem => free [] mem ⟨_, rfl⟩] at fit

/-- A captured place may end at an unexamined slot. All earlier slots
hold parents of the place. The last one needs either a read or the
window check, independently of the declaration's element type. -/
private def SlotsReady (tc : TypeCells Ty) (store : Store) (rt : Root → Option Ty) (d : Place) : Prop :=
  ∀ x, x.covers d = true → store.holds x = true ∨ slotFilled tc store rt x = true

omit [DecidableEq Ty] in
private theorem slotsReady_of_exists {d : Place} (existsAt : store.placeExists d = true)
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
private theorem TargetAt.followPath (law : LawfulCells tc) :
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

private theorem TargetAt.follow {d : Place} (full : TargetAt tc store rt t q)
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

private theorem TargetAt.interval {len head cap lo hi : Nat} (h : TargetAt tc store rt t q)
    (hl : LawfulCells tc) (hinj : (tc.subscript t).injective = true)
    (he : tc.elem t = some e) (hd : descriptor store q = some (len, head, cap))
    (hb : hi ≤ filledEnd tc t len cap) :
    SelectionAt tc store rt t (.elems q (slotPlaces (tc.subscript t) q head cap (offsets lo hi))) := by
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
private theorem TypedArgument.storageAt {s : StepR Ty} {a : Ty} (ht : TypedArgument c t p)
    (hs : p.steps[n]? = some s) (hb : s.baseTy? = some a)
    (hp : ArgumentPoint c val store act (p.take n) u (.one q)) : u = a := by
  exact (ht.slotBase hs hb hp).2.resolve_left (single_not_range hp.selection)

/-- An index, a range or a page of a single place has a base that is not
a run of segments, whose `len` counts segments [TYPE-12, OP-13]. -/
private theorem TypedArgument.unsegmented {s : StepR Ty} {a : Ty} (ht : TypedArgument c t p)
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

private theorem TypedArgument.fieldAt (ht : TypedArgument c t p)
    (hs : p.steps[n]? = some (.field i)) (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hw : stepTy c.tc u (.field i) = some w) (h : TargetAt c.tc store rt u q) :
    TargetAt c.tc store rt w (q.below [i]) := by
  obtain ⟨hp', hh, he, lookup⟩ := hp.field ht.layout hs hw
  obtain ⟨heap, tag, ps, hg, _⟩ := h.aggregate hp' hh
  exact h.part hg he (lookup heap tag ps)

private theorem TypedArgument.payloadAt {tag : Nat} (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v)
    (hs : p.steps[n]? = some (.payload tag i)) (hp : ArgumentPoint c val store act (p.take n) u (.one q))
    (hw : stepTy c.tc u (.payload tag i) = some w) (h : TargetAt c.tc store rt u q) :
    TargetAt c.tc store rt w (q.below [i]) := by
  obtain ⟨_, _, he, _, _, hg, hi⟩ := hp.payload ht.layout arg.variants hs hw
  exact h.part hg he hi

private theorem TypedArgument.indexAt {a : Ty} {k : Sym} {sel : Sel} (ht : TypedArgument c t p)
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

private theorem TypedArgument.rangeAt (ht : TypedArgument c t p)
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

private theorem TypedArgument.segmentAt (ht : TypedArgument c t p)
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

/-- Follow one step below the argument's own root or captured target.
Only a step out of a single place can need a storage descriptor. -/
private theorem TypedArgument.advance {s : StepR Ty} (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v) (hl : LawfulCells c.tc)
    (kept : p.steps.any StepR.isMeasure = false)
    (hnp : namesPart p = false) (hr : rangeRejection c sa' p = none)
    (hsel : selectorRejection c p = none) (hs : p.steps[n]? = some s) (hnd : s ≠ .deref)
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
  | measure i =>
    exact (List.any_eq_false.mp kept _ (List.mem_of_getElem? hs) rfl).elim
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
      have eq : Sel.elems b ((es.drop (val lo)).take (val hi - val lo)) = sel' := Option.some.inj hx
      subst sel'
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

omit [DecidableEq Ty] in
/-- The same sequence of typed prefixes drives a reference argument
and a copying update. At a reference variable the induction starts
after its referent step, with the actual selection held there. -/
private theorem ArgumentPoint.propagate {target : Sel}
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

/-- The start skips exactly the referent step, if present. All later
prefixes are typed in the same store in which the call takes its arguments. -/
private theorem TypedArgument.fromBase (ht : TypedArgument c t p)
    (arg : ArgumentWalk c val store act p v) (hl : LawfulCells c.tc)
    (kept : p.steps.any StepR.isMeasure = false)
    (hnp : namesPart p = false) (hr : rangeRejection c sa' p = none)
    (hsel : selectorRejection c p = none) (start : Nat) (hlen : start ≤ p.steps.length)
    (hbase : ∀ u sel, ArgumentPoint c val store act (p.take start) u sel →
      SelectionAt c.tc store rt u sel)
    (hnd : ∀ n s, start ≤ n → p.steps[n]? = some s → s ≠ .deref) :
    ReferenceAt c.tc store rt t v := by
  obtain ⟨u, htype, ha⟩ := ht.result
  obtain ⟨sel, hv, hs⟩ := arg.concrete
  have finish : ArgumentPoint c val store act p u sel := ⟨htype, hs⟩
  have result := finish.propagate (SelectionAt c.tc store rt) start hlen hbase
    (fun lo step point ty pick prev =>
      ht.advance arg hl kept hnp hr hsel step (hnd _ _ lo step) point ty pick prev)
  exact ReferenceAt.forParameter (result.reference hv) arg ha

/-- A copy retains the old value at its destination. For the type
walk only the ancestors of that destination matter, even if an
intermediate selection represents a longer range. -/
private def CopyAt (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (d : Place) (t : Ty) : Sel → Prop
  | .one q => q.covers d = true → typedAt tc s rt t q = true
  | .elems _ es => ∀ q ∈ es, q.covers d = true → ∀ e, tc.elem t = some e →
      typedAt tc s rt e q = true

variable {d q : Place} {old : Owned}

private theorem copiedParent (read : store.get? d = some (.owned old))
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

private theorem CopyAt.slot {tc : TypeCells Ty} (read : store.get? d = some (.owned old))
    (atBase : CopyAt tc store rt d u (.one q)) (k : Nat)
    (under : (q.below [Layout.slots, k]).covers d = true) (el : tc.elem u = some w)
    (steps : tc.primitive u = false ∧ tc.handle u = false) :
    typedAt tc store rt w (q.below [Layout.slots, k]) = true := by
  obtain ⟨v, get, _⟩ := copiedParent read under
  exact CallFill.typed_below (atBase (ov_covers_trans (ov_covers_below _ _) under)) get
    (by simp [typeAtPath, steps.1, steps.2, el])

private theorem CopyAt.slots {tc : TypeCells Ty} {es : List Place}
    (read : store.get? d = some (.owned old)) (atBase : CopyAt tc store rt d u (.one q))
    (slots : SlotsOf q es) (steps : tc.primitive u = false ∧ tc.handle u = false) :
    CopyAt tc store rt d u (.elems q es) := by
  intro x mem under e el
  obtain ⟨k, rfl⟩ := slots x mem
  exact CopyAt.slot read atBase k under el steps

/-- `there` gives the destination's address: a field step above it leaves a
value with parts, not the entries of a map. -/
private theorem CopyAt.advance {s : StepR Ty}
    (read : store.get? d = some (.owned old))
    (there : (∀ k, d.root ≠ .constant k) → ∃ e, RowEdit.addressTy c.tc store rt d = some e)
    (layout : argumentLayoutTyped c.tc c.body p = true)
    (tags : variantsProved (fun r => r.holds c.tc val store act) p = true)
    (kept : p.steps.any StepR.isMeasure = false) (hnp : namesPart p = false)
    (hs : p.steps[n]? = some s) (hnd : s ≠ .deref)
    (hp : ArgumentPoint c val store act (p.take n) u sel)
    (hw : stepTy c.tc u s = some w)
    (hx : selStep c.tc val store sel s = some sel')
    (h : CopyAt c.tc store rt d u sel) : CopyAt c.tc store rt d w sel' := by
  cases s with
  | deref => exact (hnd rfl).elim
  | part a k =>
    have bad : namesPart p = true := List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hs, rfl⟩
    rw [hnp] at bad
    contradiction
  | measure i => exact (List.any_eq_false.mp kept _ (List.mem_of_getElem? hs) rfl).elim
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
      have eq : Sel.elems b ((es.drop (val lo)).take (val hi - val lo)) = sel' := Option.some.inj hx
      subst sel'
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

private theorem copiedPosition (read : store.get? d = some (.owned old))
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
      CopyAt.advance read there layout tags kept hnp step (hnd _ _ lo step) point a b prev)
  exact result (ov_covers_refl _)

end

private def ArgumentMatch (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId)
    (sa : AState Ty) (t : Ty) (v : Held) : Arg Ty → Prop
  | .own _ => ∃ w, v = .owned w ∧ fitsTy c.tc t w = true
  | .ref p => SelectedArgument c val store act sa p v ∧
      (v.base.isNone || (c.tc.rangeElem? t).isSome) = true

private theorem argsMatch_at {ts : List Ty} {vs : List Held} {i : Nat} {t : Ty} {a : Arg Ty} {v : Held}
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
private abbrev checkActual (c : Ctx Ty) :
    AState Ty × List OwnRejection → Arg Ty → AState Ty × List OwnRejection :=
  fun (s, rs) a =>
    match a with
    | .own l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')
    | .ref p => (s, rs ++ (formationRejection c s p).toList)

/-- Earlier arguments may consume a binding or invalidate a reference.
They introduce neither live bindings nor valid holders, and leave the
targets used for static resolution in place. -/
private structure EarlierSources (before after : AState Ty) : Prop where
  live : ∀ x ∈ after.live, x ∈ before.live
  valid : ∀ g ∈ after.holders, g.invalid = none → g ∈ before.holders
  targets : ∀ x, (after.holders.find? (·.name == x)).map Holder.targets =
    (before.holders.find? (·.name == x)).map Holder.targets

omit [DecidableEq Ty] in
private theorem EarlierSources.refl (a : AState Ty) : EarlierSources a a :=
  ⟨fun _ h => h, fun _ h _ => h, fun _ => rfl⟩

omit [DecidableEq Ty] in
private theorem EarlierSources.resolve_eq {a : AState Ty} (h : EarlierSources sa a) (p : RPlace Ty) :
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
private theorem EarlierSources.kill {a : AState Ty} (h : EarlierSources sa a) (x : String) :
    EarlierSources sa (a.kill x) :=
  ⟨fun y hy => h.live y (List.mem_of_mem_erase hy), h.valid, h.targets⟩

private theorem EarlierSources.invalidate {a : AState Ty} (h : EarlierSources sa a)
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
private theorem EarlierSources.recordWrite {a : AState Ty} (h : EarlierSources sa a)
    (ws : List (Loc Ty)) : EarlierSources sa (a.recordWrite ws) :=
  ⟨h.live, h.valid, h.targets⟩

private theorem EarlierSources.consume {a : AState Ty} (h : EarlierSources sa a)
    (c : Ctx Ty) (p : RPlace Ty) : EarlierSources sa (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · exact ((h.invalidate _ _ _).kill _).recordWrite _
  · dsimp only
    exact (Joins.fold_inv (EarlierSources sa) h (fun _ ha _ _ => ha.invalidate _ _ _)).recordWrite _

private theorem EarlierSources.leaf {a : AState Ty} (h : EarlierSources sa a)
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

private theorem EarlierSources.write {a : AState Ty} (h : EarlierSources sa a)
    (c : Ctx Ty) (p : RPlace Ty) : EarlierSources sa (writeEffect c a p) := by
  unfold writeEffect
  dsimp only
  split
  · exact h.recordWrite _
  · exact (Joins.fold_inv (EarlierSources sa) h (fun _ ha _ _ => ha.invalidate _ _ _)).recordWrite _

private theorem earlier_writes (c : Ctx Ty) (a : AState Ty) (ws : List (RPlace Ty)) :
    EarlierSources a (ws.foldl (writeEffect c) a) :=
  Joins.fold_inv (EarlierSources a) (.refl a) (fun _ h p _ => h.write c p)

/-- A structural write tests every resolution against every possible
target. A holder that survives that fold passed each test. -/
private theorem survivesWrite {g : Holder Ty} {p : RPlace Ty}
    (hg : g ∈ (writeEffect c sa p).holders) (hv : g.invalid = none)
    (structural : ((c.body.placeTy c.tc p).map c.tc.primitive).getD false = false) :
    ∀ w ∈ resolve sa p, ∀ l ∈ g.targets, mayProperPrefix c.tc c.proves w l = false := by
  simp only [writeEffect, structural, Bool.false_eq_true, ↓reduceIte] at hg
  let step := fun (s : AState Ty) w =>
    s.invalidate c (.write w) "a write of a proper prefix of its path"
  refine (Joins.fold_back (f := step) (init := sa) (xs := resolve sa p)
    (fun s => g ∈ s.holders)
    (fun w => ∀ l ∈ g.targets, mayProperPrefix c.tc c.proves w l = false) ?_ hg).2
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
    have miss := (Bool.or_eq_false_iff.mp kept).1
    refine ⟨hy, fun l hl => ?_⟩
    simpa [invalidates, staticRel] using List.any_eq_false.mp miss l hl

/-- Keep the distinction between a primitive store and a structural
write when reading the caller's validity test. -/
private def PassedWrite (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (g : Holder Ty) : Prop :=
  ((c.body.placeTy c.tc p).map c.tc.primitive).getD false = false →
    ∀ w ∈ resolve a p, ∀ l ∈ g.targets, mayProperPrefix c.tc c.proves w l = false

private abbrev callWindow (c : Ctx Ty) : AState Ty → RPlace Ty × Ty × WindowChange → AState Ty :=
  fun s (x, w, k) => endWindowRefs c s x w fun xl t =>
    match k with
    | .removes => false
    | .inserts => ((windowBound xl t).map c.after).getD false

private theorem earlier_windows (c : Ctx Ty) (a : AState Ty) (ws : List (RPlace Ty)) :
    EarlierSources a ((windowChanges c ws).foldl (callWindow c) a) := by
  refine Joins.fold_inv (EarlierSources a) (.refl a) ?_
  rintro s h ⟨x, w, k⟩ _
  simp only [callWindow, endWindowRefs]
  exact (Joins.fold_inv (EarlierSources a) h (fun _ ha _ _ => ha.invalidate _ _ _)).recordWrite _

private theorem survivesCall {g : Holder Ty} {ws : List (RPlace Ty)} {dest : Option String}
    (hg : g ∈ (callStep c sa written ws dest).1.holders) (hv : g.invalid = none) :
    g ∈ sa.holders ∧ ∀ p ∈ ws, PassedWrite c sa p g := by
  let input := (written.foldl (checkActual c) (sa, [])).1
  let output := ws.foldl (writeEffect c) input
  have after : g ∈ output.holders := by
    have prev := earlier_windows c output ws
    cases dest with
    | none => exact prev.valid g hg hv
    | some name => exact (prev.write c (wholeOf name)).valid g hg hv
  have args : EarlierSources sa input := earlier_sources c sa written
  refine ⟨args.valid g ((earlier_writes c input ws).valid g after hv) hv, ?_⟩
  intro p hp structural
  obtain ⟨left, right, eq⟩ := List.append_of_mem hp
  unfold output at after
  rw [eq, List.foldl_append, List.foldl_cons] at after
  have mem := (earlier_writes c _ right).valid g after hv
  rw [← args.resolve_eq p, ← (earlier_writes c input left).resolve_eq p]
  exact survivesWrite mem hv structural

private theorem survivesEvent {g : Holder Ty} {ws : List (RPlace Ty)} {e : Ev Ty} {fn : Nat}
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
    · cases h : callStep c sa args writes none with
      | mk a rs =>
        simp only [h] at hg
        have before : g ∈ a.holders := by
          split at hg
          · exact hg
          · exact ((EarlierSources.refl a).write c p).valid g hg hv
        exact survivesCall (c := c) (sa := sa) (written := args) (dest := none)
          (by rw [h]; exact before) hv
  | _ => cases hc

private theorem updateReady {p : RPlace Ty} {fn : Nat} {ws : List (RPlace Ty)}
    (ok : (evStep c sa (.update p fn written ws)).2 = []) : FirstEvent.Ready c sa p := by
  apply FirstEvent.access
  cases check : accessRejection c sa p with
  | none => rfl
  | some _ => simp [evStep, check] at ok

/-- The update writes its target after applying the callee's effects.
Those effects and the intervening moves can invalidate holders but
cannot change the locations tested by this last write. -/
private theorem survivesUpdate {g : Holder Ty} {p : RPlace Ty} {fn : Nat}
    {ws : List (RPlace Ty)}
    (ok : (evStep c sa (.update p fn written ws)).2 = [])
    (hg : g ∈ (evStep c sa (.update p fn written ws)).1.holders) (hv : g.invalid = none) :
    g ∈ sa.holders ∧ PassedWrite c sa p g := by
  let input := (written.foldl (checkActual c) (sa, [])).1
  let output := ws.foldl (writeEffect c) input
  have same : resolve (callStep c sa written ws none).1 p = resolve sa p :=
    ((earlier_windows c output ws).resolve_eq p).trans
      (((earlier_writes c input ws).resolve_eq p).trans ((earlier_sources c sa written).resolve_eq p))
  have survives := survivesEvent (e := .update p fn written ws) (fn := fn) (ws := ws) rfl ok hg hv
  refine ⟨survives.1, ?_⟩
  have after : g ∈ (writeEffect c (callStep c sa written ws none).1 p).holders := by
    simp only [evStep] at hg ok
    split at hg
    · rename_i rejected
      simp [rejected] at ok
    · rename_i allowed
      cases h : callStep c sa written ws none with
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

private theorem call_actuals {ws : List (RPlace Ty)} {dest : Option String}
    (h : (callStep c sa written ws dest).2 = []) :
    (written.foldl (checkActual c) (sa, [])).2 = [] := by
  unfold callStep at h
  cases dest <;> exact (List.append_eq_nil_iff.mp h).1

private theorem update_actuals {target : RPlace Ty} {f : Nat} {ws : List (RPlace Ty)}
    (h : (evStep c sa (.update target f written ws)).2 = []) :
    (written.foldl (checkActual c) (sa, [])).2 = [] := by
  apply call_actuals (ws := ws) (dest := none)
  cases he : callStep c sa written ws none with
  | mk s rs =>
    simp only [evStep, he] at h
    split at h
    · cases h
    · split at h
      · exact (List.append_eq_nil_iff.mp h).1
      · exact h

private structure CheckedCall (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (sa : AState Ty) (b : Body Ty) (args : List (String × Held))
    (written : List (Arg Ty)) (off : Nat) : Prop where
  typed : argsTyped c.tc c.body b written off = true
  kept : argsKeepMeasures sa written = true
  accepted : (written.foldl (checkActual c) (sa, [])).2 = []
  leading : ∀ k < off, ∀ t v, (b.params.map (·.2.1))[k]? = some t →
    ((args.take b.params.length).map Prod.snd)[k]? = some v →
    ∃ w, v = .owned w ∧ fitsTy c.tc t w = true
  rest : argsMatch c val store act sa ((b.params.map (·.2.1)).drop off) written
    (((args.take b.params.length).map Prod.snd).drop off) = true

private theorem CheckedCall.formation (h : CheckedCall c val st store act sa b args written off)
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
          | true => simp [accessRejection, hn] at ha

private inductive ArgumentOrigin (b : Body Ty) (a : AState Ty) : RPlace Ty → Prop where
  | own (x : String) (t : Ty) (xs : List (StepR Ty)) (hd : b.decl? x = some (t, .own))
      (hl : x ∈ a.live) (hn : .deref ∉ xs) : ArgumentOrigin b a ⟨.binding x, xs⟩
  | holder (g : Holder Ty) (t : Ty) (xs : List (StepR Ty)) (hd : b.decl? g.name = some (t, .ref))
      (hg : g ∈ a.holders) (hv : g.invalid = none) (hn : .deref ∉ xs)
      (resolved : resolve a ⟨.binding g.name, .deref :: xs⟩ = g.targets.map (·.extend xs)) :
      ArgumentOrigin b a ⟨.binding g.name, .deref :: xs⟩
  | constant (x : String) (t : Ty) (xs : List (StepR Ty))
      (hd : b.consts.find? (·.1 == x) = some (x, t)) (hn : .deref ∉ xs) :
      ArgumentOrigin b a ⟨.constant x, xs⟩

/-- Match the source check to the actual argument and carry that
same selection to the boundary used by the overlap comparison. -/
private theorem ArgumentOrigin.replay [Code C P] {d : RowContext C P Ty}
    {pre : List (Ev Ty)} {prior : List RowEvent} {i j k : Nat} {p : RPlace Ty} {v : Held}
    {s now : Store} {z : Sel} {rt : Root → Option Ty}
    (origin : ArgumentOrigin d.b sa p) (cut : d.boundary pre s prior)
    (eval : CallReplay.Evaluation d rt i j k s now store) (law : LawfulCells d.R.tc)
    (fresh : RowEdit.fresh d.context val d.m.store now rt d.f.act (d.captures pre).refs p = some z)
    (arg : SelectedArgument d.context val store d.f.act sa p v) :
    v.sel? = some z ∧ resolveFormation d.context val s d.f.act [] p = v.sel? ∧
      ArgumentWalk d.context val s d.f.act p v := by
  obtain ⟨y, held, _⟩ := arg.walk.concrete
  have last := arg.formed.trans held
  have result : z = y ∧ resolveFormation d.context val s d.f.act [] p = some y ∧
      CallReplay.Checked d.R.tc val s d.f.act p y := by
    cases origin with
    | own x _ xs _ _ nd =>
      exact eval.direct (p := ⟨.binding x, xs⟩) (x := .one (Place.binding d.f.act x))
        law nd (fun _ => rfl) fresh last
    | constant x _ xs _ nd =>
      exact eval.direct (p := ⟨.constant x, xs⟩) (x := .one ⟨.constant x, []⟩)
        law nd (fun _ => rfl) fresh last
    | holder g _ xs hd _ _ nd _ =>
      exact eval.through (name := g.name) law cut (by simp [Body.isRef, hd]) nd fresh last
  obtain ⟨rfl, formed, checked⟩ := result
  exact ⟨held, formed.trans held.symm, ArgumentWalk.of_checked checked held⟩

private theorem no_referent {xs : List (StepR Ty)} (hn : (!xs.contains .deref) = true) :
    .deref ∉ xs := by
  intro hm
  rw [List.contains_iff_mem.mpr hm] at hn
  cases hn

/-- Recover the live binding or valid holder before evaluating the
arguments, even though formation was checked after the earlier ones. -/
private theorem CheckedCall.origin (h : CheckedCall c val st store act sa b args written off)
    {i : Nat} {p : RPlace Ty} {v : Held} {t : Ty} (hi : written[i]? = some (.ref p))
    (ht : TypedArgument c t p) (arg : SelectedArgument c val store act sa p v) :
    ArgumentOrigin c.body sa p := by
  let s := ((written.take i).foldl (checkActual c) (sa, [])).1
  have earlier : EarlierSources sa s := earlier_sources c sa (written.take i)
  obtain ⟨hnp, ha, _, _⟩ := h.formation hi
  change accessRejection c s p = none at ha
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
      simp only [accessRejection, hnp, holderOf, hr, Bool.false_eq_true, ↓reduceIte] at ha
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
        | false => simp only [accessRejection, hnp, hh, deadUseRejection, ho, hc,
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
private theorem ArgumentOrigin.live {p : RPlace Ty} {l : Loc Ty} {name : String}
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
private theorem EntryBindings.position (h : EntryBindings b store fresh args)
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
private theorem EntryBindings.at_param (h : EntryBindings b store fresh args)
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

private theorem CheckedCall.atParam (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args)
    {k : Nat} {x : String} {t : Ty} {mode : BindMode} (hk : b.params[k]? = some (x, t, mode)) :
    ∃ v, (x, v) ∈ args ∧
      (match mode with
       | .own => ∃ w, v = .owned w ∧ fitsTy c.tc t w = true
       | .ref => ∃ i p, k = i + off ∧ written[i]? = some (.ref p) ∧
           TypedArgument c t p ∧ SelectedArgument c val store act sa p v ∧
           (v.base.isNone || (c.tc.rangeElem? t).isSome) = true) := by
  obtain ⟨v, hx, hv⟩ := hb.position hk
  refine ⟨v, hx, ?_⟩
  have ht : (b.params.map (·.2.1))[k]? = some t := by simp only [List.getElem?_map, hk, Option.map_some]
  by_cases hlt : k < off
  · obtain ⟨w, rfl, hf⟩ := h.leading k hlt t v ht hv
    cases mode with
    | own => exact ⟨_, rfl, hf⟩
    | ref =>
      obtain ⟨v', hm, _, hr⟩ := entry_pair hb.names hb.copies (List.mem_of_getElem? hk)
      have he := Option.some.inj ((hb.lookup hm).symm.trans (hb.lookup hx))
      subst v'
      cases hr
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

/-- The store at a call need only supply the origins used by its actuals.
A reference starts with the value of the holder at the call, including
when an earlier event in this node rebound it. -/
private structure ArgumentRoots (c : Ctx Ty) (store : Store) (rt : Root → Option Ty)
    (act : ActId) (sa : AState Ty) (written : List (Arg Ty)) : Prop where
  own : ∀ (i : Nat) x u xs, written[i]? = some (.ref ⟨.binding x, xs⟩) →
    c.body.decl? x = some (u, .own) → x ∈ sa.live → .deref ∉ xs →
    TargetAt c.tc store rt u (Place.binding act x)
  holder : ∀ (i : Nat) (g : Holder Ty) u xs, written[i]? = some (.ref ⟨.binding g.name, .deref :: xs⟩) →
    c.body.decl? g.name = some (u, .ref) → g ∈ sa.holders → g.invalid = none → .deref ∉ xs →
    ∃ v sel, store.root? (.binding act g.name) = some v ∧ v.sel? = some sel ∧
      SelectionAt c.tc store rt u sel

omit [DecidableEq Ty] in
/-- Resolution may replace the initial dereference by a path or a
cover. Every measure in the written suffix survives that replacement.
Use the actual location from argument matching, since a universal
check of the resolved locations alone could hold for an empty list. -/
private theorem noMeasure_of_resolved {p : RPlace Ty} {l : Loc Ty}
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

private theorem CheckedCall.noMeasure (h : CheckedCall c val st store act sa b args written off)
    {i : Nat} {p : RPlace Ty} {v : Held} (hi : written[i]? = some (.ref p))
    (arg : SelectedArgument c val store act sa p v) : p.steps.any StepR.isMeasure = false := by
  obtain ⟨_, l, _, mem, _⟩ := arg.location
  have all : (resolve sa p).all (fun l => !l.throughMeasure) = true :=
    List.all_eq_true.mp h.kept _ (List.mem_of_getElem? hi)
  exact noMeasure_of_resolved mem (List.all_eq_true.mp all l mem)

private theorem CheckedCall.reference {rt : Root → Option Ty} {before : Store}
    (h : CheckedCall c val st store act sa b args written off)
    (hl : LawfulCells c.tc) (roots : ArgumentRoots c before rt act sa written)
    (constants : constantsHeld c.tc [c.body] before = true)
    {i : Nat} {p : RPlace Ty} {t : Ty} {v : Held}
    (hi : written[i]? = some (.ref p)) (ht : TypedArgument c t p)
    (arg : SelectedArgument c val store act sa p v)
    (replayed : ArgumentWalk c val before act p v) :
    ReferenceAt c.tc before rt t v := by
  obtain ⟨hnp, _, hr, hsel⟩ := h.formation hi
  have kept := h.noMeasure hi arg
  cases h.origin hi ht arg with
  | own x u xs hd live hn =>
    refine ht.fromBase replayed hl kept hnp hr hsel 0 (Nat.zero_le _) ?_ ?_
    · intro w sel hp
      have eq : u = w := by simpa [Body.placeTy, RPlace.take, hd, stepsTy] using hp.type
      have es : Sel.one (Place.binding act x) = sel := Option.some.inj hp.selection
      subst w sel
      exact roots.own i x u xs hi hd live hn
    · intro n s _ hs he
      subst s
      exact hn (List.mem_of_getElem? hs)
  | constant x u xs hd hn =>
    refine ht.fromBase replayed hl kept hnp hr hsel 0 (Nat.zero_le _) ?_ ?_
    · intro w sel hp
      have eq : u = w := by simpa [Body.placeTy, RPlace.take, hd, stepsTy] using hp.type
      have es : Sel.one ⟨.constant x, []⟩ = sel := Option.some.inj hp.selection
      subst w sel
      have hc := List.all_eq_true.mp constants c.body (by simp)
      have hv := List.all_eq_true.mp hc (x, u) (List.mem_of_find?_eq_some hd)
      refine ⟨rfl, ?_, rfl⟩
      simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
        show ([] : List Path).contains [] = false from rfl, Bool.false_or]
      exact hv
    · intro n s _ hs he
      subst s
      exact hn (List.mem_of_getElem? hs)
  | holder g u xs hd hg hv hn _ =>
    refine ht.fromBase replayed hl kept hnp hr hsel 1 (by simp) ?_ ?_
    · intro w sel hp
      have eq : u = w := by
        simpa [Body.placeTy, RPlace.take, hd, stepsTy, stepTy] using hp.type
      subst w
      obtain ⟨z, start, hz, hs, ready⟩ := roots.holder i g u xs hi hd hg hv hn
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
      exact ready
    · intro n s low hs he
      subst s
      cases n with
      | zero => omega
      | succ n =>
        have hh : xs[n]? = some .deref := hs
        exact hn (List.mem_of_getElem? hh)

/-- Owned values come directly from realization. Each reference follows
its written path from the origin selected by the caller. -/
private theorem CheckedCall.values (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args) {rt : Root → Option Ty}
    (refs : ∀ (i : Nat) name p t v, written[i]? = some (.ref p) →
      b.params[i + off]? = some (name, t, BindMode.ref) →
      TypedArgument c t p → SelectedArgument c val store act sa p v →
      ReferenceAt c.tc store rt t v)
    (keys : ∀ (i : Nat) p t v, written[i]? = some (.ref p) →
      TypedArgument c t p → SelectedArgument c val store act sa p v → selectorRootsLive store v = true) :
    ArgumentValues c.tc store rt b args := by
  refine ⟨?_, ?_, ?_⟩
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
    obtain ⟨w, hm, i, p, _, ha, ht, hs, _⟩ := h.atParam hb hk
    have he := Option.some.inj ((hb.lookup hm).symm.trans (hb.lookup hv))
    subst w
    exact keys i p t v ha ht hs

/-- A substituted row keeps the position in the written argument list,
even on an update where the first parameter has no written argument. -/
private structure RowActual (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (sa : AState Ty) (b : Body Ty) (written : List (Arg Ty)) (off : Nat)
    (e : RowEntry) (i : Nat) (p : RPlace Ty) (v : Held) : Prop where
  param : ∃ t, b.params[i + off]? = some (e.path.param, t, BindMode.ref) ∧ TypedArgument c t p
  actual : written[i]? = some (.ref p)
  selection : SelectedArgument c val store act sa p v

private theorem RowActual.substituted {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held}
    (h : RowActual c val st store act sa b written off e i p v) (he : e ∈ b.row) :
    (i, e.cat, e.path.subst p) ∈ substRow b written off := by
  obtain ⟨t, hp, _⟩ := h.param
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h.actual).1, ?_⟩
  simp only [h.actual, hp]
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩

private theorem CheckedCall.rowActual (h : CheckedCall c val st store act sa b args written off)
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

private def ComparedRows (c : Ctx Ty) (sa : AState Ty) (b : Body Ty)
    (written : List (Arg Ty)) (off : Nat) : Prop :=
  ∀ i p j k q, (i, RowCat.writes, p) ∈ substRow b written off →
    (j, k, q) ∈ substRow b written off → i ≠ j →
    ∀ l ∈ resolve sa p, ∀ r ∈ resolve sa q, judgeLoc c.tc c.proves l r = .disjoint

/-- Keep the actual location from before the row together with its
exact selection in the store used for binding. The static comparison
is made after appending the effect path to that same location. -/
private structure CallRowSelection (c : Ctx Ty) (val : Valuation) (st store : Store) (act : ActId)
    (sa : AState Ty) (b : Body Ty) (written : List (Arg Ty)) (off : Nat)
    (e : RowEntry) (i : Nat) (p : RPlace Ty) (v : Held) (l : Loc Ty) : Prop
    extends RowActual c val st store act sa b written off e i p v where
  resolved : l ∈ resolve sa p
  holds : locHolds c.tc val store act l (v.targets.getD []) v.base = true

private theorem RowActual.pick {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held}
    (h : RowActual c val st store act sa b written off e i p v) :
    ∃ l, CallRowSelection c val st store act sa b written off e i p v l ∧
      l.extend (e.path.steps.map RowStep.toStepR) ∈ resolve sa (e.path.subst p) := by
  obtain ⟨ts, l, ht, hl, holds⟩ := h.selection.location
  refine ⟨l, ⟨h, hl, by simpa only [ht, Option.getD_some] using (argLocHolds_parts holds).2⟩, ?_⟩
  rw [RowComparison.resolve_row_subst]
  exact List.mem_map_of_mem hl

/-- The static facts shared by every substituted write at the call.
The event records that path for invalidation and the caller's row
accounts for every resolution of it. -/
private def AttributedWrites (c : Ctx Ty) (sa : AState Ty) (b : Body Ty)
    (written : List (Arg Ty)) (off : Nat) (ws : List (RPlace Ty)) : Prop :=
  ∀ i p, (i, RowCat.writes, p) ∈ substRow b written off →
    p ∈ ws ∧ ∀ l ∈ resolve sa p, underRow c.tc c.proves c.body.row true l = true

/-- A write visible to the waiting caller starts at a target of the
corresponding reference argument. An entry copy supplies it even when
the callee later rebinds its parameter. There are no argument
temporaries at entry. -/
private theorem CheckedCall.writeActualIn (h : CheckedCall c val st store act sa b args written off)
    {part : Body Ty} (same : part.params = b.params) (within : ∀ e ∈ part.row, e ∈ b.row)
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
  rw [same] at hm
  by_cases hcat : e.cat = .writes
  · obtain ⟨i, p, v, ha, hv, bound⟩ := h.rowActual (e := e) hb (href e he)
    obtain ⟨l, hl, hres⟩ := ha.pick
    have hs := ha.substituted he
    rw [hcat] at hs
    obtain ⟨hmem, hu⟩ := hw i _ hs
    have htarget : q ∈ heldRowPlaces e.path (some v) := by
      cases hi : b.params.findIdx? (·.1 == e.path.param) <;>
        simpa [hcat, hi, hv, hb.temporary] using hm
    exact ⟨e, i, p, v, l, mem, hcat, hl, htarget, hmem, hu _ hres, bound⟩
  · simp [hcat] at hm

private theorem CheckedCall.writeActual (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args)
    (href : ∀ e ∈ b.row, ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params)
    {ws : List (RPlace Ty)} (hw : AttributedWrites c sa b written off ws) {q : Place}
    (hq : q ∈ writeEntryPlaces (bindArgs store fresh args) b fresh) :
    ∃ e i p v l, e ∈ b.row ∧ e.cat = .writes ∧
      CallRowSelection c val st store act sa b written off e i p v l ∧
      q ∈ heldRowPlaces e.path (some v) ∧ e.path.subst p ∈ ws ∧
      underRow c.tc c.proves c.body.row true (l.extend (e.path.steps.map RowStep.toStepR)) = true ∧
      args[i + off]? = some (e.path.param, v) :=
  h.writeActualIn rfl (fun _ he => he) hb href hw hq

omit [DecidableEq Ty] in
private theorem placeTy_extend {b : Body Ty} {tc : TypeCells Ty} {p : RPlace Ty} {t : Ty}
    (h : b.placeTy tc p = some t) (ss : List (StepR Ty)) :
    b.placeTy tc (p.extend ss) = stepsTy tc t ss := by
  have aux (root : Option Ty) (xs : List (StepR Ty))
      (h : root.bind (fun a => stepsTy tc a xs) = some t) :
      root.bind (fun a => stepsTy tc a (xs ++ ss)) = stepsTy tc t ss := by
    cases root with
    | none => cases h
    | some a =>
      change stepsTy tc a xs = some t at h
      change stepsTy tc a (xs ++ ss) = stepsTy tc t ss
      unfold stepsTy at h ⊢
      rw [List.foldl_append, h]
  unfold Body.placeTy at h
  exact aux _ p.steps h

omit [DecidableEq Ty] in
/-- A range is formed from an aggregate, whose type the range keeps. -/
private theorem range_base {b : Body Ty} {tc : TypeCells Ty} {p : RPlace Ty} {u : Ty}
    (layout : argumentLayoutTyped tc b p = true) (type : b.placeTy tc p = some u)
    (range : p.formsRange = true) : tc.primitive u = false := by
  unfold argumentLayoutTyped at layout
  simp only [RPlace.formsRange] at range
  cases last : p.steps.getLast? with
  | none => rw [last] at range; cases range
  | some s =>
    rw [last] at range
    have atLast : p.steps[p.steps.length - 1]? = some s := by
      rw [← List.getLast?_eq_getElem?]
      exact last
    have check := List.all_eq_true.mp layout _
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atLast).1)
    have shape : p = (p.take (p.steps.length - 1)).extend [s] := by
      have eq := split_last last
      rw [List.dropLast_eq_take] at eq
      exact congrArg (fun xs => (⟨p.root, xs⟩ : RPlace Ty)) eq
    cases s <;> simp at range
    all_goals
      simp only [atLast] at check
      obtain ⟨t, ht, ok⟩ := any_witness check
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
      rw [shape, placeTy_extend ht] at type
      have eq : t = u := Option.some.inj type
      rw [← eq]
      exact ok.1

/-- A structural entry of the callee's row stays structural when a call
substitutes an actual that gives it a place to write. The argument and the
parameter have one type, except at a range, which gives no place below its
elements and is formed from an aggregate. -/
private theorem RowActual.structural {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held} {q : Place}
    (a : RowActual c val st store act sa b written off e i p v) (names : b.boundNames.Nodup)
    (hq : q ∈ heldRowPlaces e.path (some v)) (parts : b.structural c.tc e.path.place = true) :
    c.body.structural c.tc (e.path.subst p) = true := by
  obtain ⟨t, hp, typed⟩ := a.param
  have decl := param_decl names (List.mem_of_getElem? hp)
  obtain ⟨u, hu, agrees⟩ := typed.result
  have below : c.body.placeTy c.tc (e.path.subst p) =
      stepsTy c.tc u (e.path.steps.map RowStep.toStepR) := placeTy_extend hu _
  have here : b.placeTy c.tc e.path.place = stepsTy c.tc t (e.path.steps.map RowStep.toStepR) := by
    simp [Body.placeTy, RowPath.place, decl]
  unfold Body.structural at parts ⊢
  rw [below]
  rw [here] at parts
  by_cases range : p.formsRange = true
  · have none : e.path.steps = [] := by
      obtain ⟨sel, held, conc⟩ := a.selection.walk.concrete
      cases v with
      | owned => cases held
      | ref x =>
        have eq : Sel.one x = sel := Option.some.inj held
        rw [← eq] at conc
        exact (single_not_range conc range).elim
      | range base es =>
        rw [heldRowPlaces_range] at hq
        cases steps : e.path.steps with
        | nil => rfl
        | cons s ss => simp [steps] at hq
    rw [none]
    simp [stepsTy, range_base typed.layout hu range]
  · simp only [tyAgrees, ite_eq_right range, beq_iff_eq] at agrees
    rw [agrees]
    exact parts

omit [DecidableEq Ty] in
/-- An argument uses the holder found by the analysis before the
last event, including a holder invalidated by the event itself. -/
private theorem ArgumentOrigin.ready {p : RPlace Ty} (origin : ArgumentOrigin c.body sa p)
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

/-- Compare the argument itself when the update takes its old value. -/
private theorem RowActual.baseOperand {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held}
    {u : Store} {G : TargetMap} {rt : Root → Option Ty}
    (a : RowActual c val st store act sa b written off e i p v)
    (h : CheckedCall c val st store act sa b args written off)
    (good : Joins.Good (fun _ => True) sa)
    (shared : targetsShared c.tc val u rt c.body act G sa = true)
    (formed : resolveFormation c val u act [] p = v.sel?) :
    ∃ l ∈ resolve sa p, ∃ x, v.sel? = some x ∧ RowComparison.Selected c.tc val u act G l x := by
  obtain ⟨_, _, ht⟩ := a.param
  obtain ⟨nd, valid⟩ := (h.origin a.actual ht a.selection).ready good
  obtain ⟨x, hx, _⟩ := a.selection.walk.concrete
  obtain ⟨l, hl, sel⟩ := RowComparison.operand (c := c) good shared nd valid (formed.trans hx)
  exact ⟨l, hl, x, hx, sel⟩

/-- Use one successful formation at the common boundary. The effect
path extends its location only when the captured selection projects
storage. A range length therefore cannot become a child of a slot. -/
private theorem RowActual.operand {e : RowEntry} {i : Nat} {p : RPlace Ty} {v : Held}
    {u : Store} {G : TargetMap} {rt : Root → Option Ty} {q : Place}
    (a : RowActual c val st store act sa b written off e i p v)
    (h : CheckedCall c val st store act sa b args written off)
    (good : Joins.Good (fun _ => True) sa)
    (shared : targetsShared c.tc val u rt c.body act G sa = true)
    (formed : resolveFormation c val u act [] p = v.sel?)
    (hq : q ∈ heldRowPlaces e.path (some v)) :
    ∃ l ∈ resolve sa p, ∃ y : Sel, q ∈ y.places ∧
      RowComparison.Selected c.tc val u act G (l.extend (e.path.steps.map RowStep.toStepR)) y := by
  obtain ⟨l, hl, x, hx, sel⟩ := a.baseOperand h good shared formed
  change q ∈ ((rowSels e.path.steps v.sel?).map Sel.places).getD [] at hq
  rw [hx] at hq
  cases hy : rowSels e.path.steps (some x) with
  | none => simp [hy] at hq
  | some y =>
    refine ⟨l, hl, y, by simpa [hy] using hq, sel.extend ?_ ((RowComparison.stepsFrom_row _ _ _ _ _).trans hy)⟩
    intro mem
    obtain ⟨a, _, ha⟩ := List.mem_map.mp mem
    cases a <;> cases ha

/-- On entry the second pair of roots in the comparison, if present,
consists of empty argument temporaries. For the first pair, take the
two selections from the actuals that supplied the entry copies. -/
private theorem CheckedCall.rowsApart (h : CheckedCall c val st store act sa b args written off)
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
    simp only [List.zip_cons_cons, List.all_cons, hx, hy, Bool.and_eq_true]
    constructor
    · obtain ⟨l, hl, x, sx, lx⟩ := hv.baseOperand h good shared (formed _ _ _ _ hv)
      obtain ⟨r, hr, y, sy, ry⟩ := hv'.baseOperand h good shared (formed _ _ _ _ hv')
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
    · cases b.params.findIdx? (·.1 == e.path.param) <;>
        cases b.params.findIdx? (·.1 == e'.path.param) <;> simp [hb.temporary]
  · simp [hw]

private theorem checked_update (matched : Owned → Bool)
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
private def callOffset : Ev Ty → Nat
  | .update .. => 1
  | _ => 0

private theorem argumentSources_at {before : Nat → Option Store} {rt : Store → Root → Option Ty}
    {s : CaptureState Ty} {n i : Nat} {ts : List Ty} {xs : List (Arg Ty)} {p : RPlace Ty} {t : Ty}
    (h : argumentSources c val st rt act before s n ts xs = true)
    (hi : xs[i]? = some (.ref p)) (ht : ts[i]? = some t) :
    ∃ now x, before (n + (earlierAccesses c s.input xs i).length) = some now ∧
      RowEdit.fresh c val st now (rt now) act s.refs p = some x ∧
      RowEdit.selectionTyped c.tc now (rt now) t x = true := by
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
        unfold sourceTyped at source
        obtain ⟨x, fresh, ty⟩ := any_witness source
        exact ⟨now, x, by simpa [earlierAccesses] using snap, fresh, ty⟩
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
private theorem RowRun.referenceSource [Code C P] (d : RowRun C P Ty)
    {e : Ev Ty} {fa i : Nat} {ws : List (RPlace Ty)} {p : RPlace Ty} {t : Ty} {name : String}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some b)
    (hi : (callActuals e)[i]? = some (.ref p))
    (ht : b.params[i + callOffset e]? = some (name, t, BindMode.ref)) :
    let s := d.captures d.node.evs.dropLast
    let n := argumentStart d.context s e + (earlierAccesses d.context s.input (callActuals e) i).length
    ∃ now x, d.snapshot n = some now ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store now (d.R.rootTy d.st.frames now)
        d.f.act s.refs p = some x ∧
      RowEdit.selectionTyped d.R.tc now (d.R.rootTy d.st.frames now) t x = true := by
  let s := d.captures d.node.evs.dropLast
  have source := d.event_source_checks (pre := d.node.evs.dropLast) (post := []) (split_last last)
  have check : argumentSources d.context (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames)
      d.f.act d.snapshot s (argumentStart d.context s e) ((paramTys d.R.prog fa).drop (callOffset e))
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
private theorem callee_shape {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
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
private theorem moveApart {e : Ev Ty} {q p : RPlace Ty}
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
private theorem updateMoveApart {fa : Nat} {ws : List (RPlace Ty)} {p q : RPlace Ty}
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
private theorem lastCallChecks {es : List (Ev Ty)} {e : Ev Ty} {fn : Nat} {ws : List (RPlace Ty)}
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
private theorem CheckedCall.movedBinding (h : CheckedCall c val st store act sa b args written off)
    (empty : ∀ p, Arg.own (.use p .move) ∈ written → siblingReleases c p = [])
    {p : RPlace Ty} (member : Arg.own (.use p .move) ∈ written)
    {t : Ty} (type : c.body.placeTy c.tc p = some t) :
    ∃ name, ownRoot c p = some name ∧ p = wholeOf name := by
  have ok := move_accepted h.accepted member
  cases root : ownRoot c p with
  | some name => exact ⟨name, rfl, moveIsWhole root (empty p member)⟩
  | none =>
    cases base : p.root <;> simp [consumeRejection, root, base, Body.placeTy] at ok type

private theorem wholeOverlaps {l : Loc Ty} {name : String}
    (hr : l.root = .binding name) :
    judgeLoc c.tc c.proves (.path (wholeOf name)) l ≠ .disjoint := by
  cases l with
  | path p =>
    change p.root = .binding name at hr
    cases hs : p.steps <;> simp [judgeLoc, judge, wholeOf, hr, hs, judgeSteps]
  | cover a t xs =>
    change a.root = .binding name at hr
    have eq := separatedBefore_of_prefix c.tc c.proves (a := a) (q := wholeOf name)
      hr.symm (.inl ⟨_, rfl⟩)
    simp [judgeLoc, eq]

private theorem moveVersusRef {e : Ev Ty} {name : String} {p : RPlace Ty} {l : Loc Ty}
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

private theorem notMoved {e : Ev Ty} {name : String} {p : RPlace Ty} {l : Loc Ty}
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

private theorem callKeepsLive {name : String} (hl : name ∈ sa.live)
    (hn : ∀ q, Arg.own (.use q .move) ∈ written → ownRoot c q ≠ some name)
    (ws : List (RPlace Ty)) (dest : Option String) :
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
  cases dest with
  | none => exact windowLive
  | some x =>
    have after := writeKeepsLive windowLive c (wholeOf x)
    change name ∈ ((writeEffect c ((windowChanges c ws).foldl (callWindow c) output) (wholeOf x)).bind x).live
    simp only [AState.bind]
    split
    · exact after
    · exact List.mem_append_left _ after

/-- A proper part of a moved argument cannot be passed as a
reference, even when a cover hides its depth. -/
private theorem localArgumentLive {e : Ev Ty} {fn : Nat} {ws : List (RPlace Ty)}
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
    have h := callKeepsLive live hn writes none
    simp only [evStep]
    split
    · exact live
    · change name ∈ (callStep c (stateBeforeLast c sa es) args writes none).1.live at h
      cases eq : callStep c (stateBeforeLast c sa es) args writes none with
      | mk a rs =>
        rw [eq] at h
        split
        · exact h
        · exact writeKeepsLive (sa := a) h c target
  | _ => cases call

/-- Both controls bind the same signature, including its entry copies.
Only an update has a leading argument outside the event's argument list. -/
private theorem checked_call {prog : OwnProgram Ty} {fn fa : Nat} {evs : List (Ev Ty)}
    {rows : List RowEvent}
    {e : Ev Ty} {ws : List (RPlace Ty)} {a : AState Ty} {entry resume : P} {dests : List Place}
    (he : evs.getLast? = some e) (hc : e.callee = some (fa, ws)) (hb : prog[fa]? = some b)
    (ht : evTyped c.tc prog fn c.body e = true)
    (hk : argsKeepMeasures (stateBeforeLast c a evs) (callActuals e) = true)
    (hn : (evStep c (stateBeforeLast c a evs) e).2 = [])
    (hm : callArgsMatch c prog val store act a evs rows (.call entry args dests resume) = true) :
    entryArgsMatch b args = true ∧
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
      exact ⟨hm.2, by simp [Ev.calledRow, hb, callActuals, callOffset],
        ht.1.1, hk, call_actuals (ws := writes) (dest := d) hn,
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
    exact ⟨hm.2, by simp [Ev.calledRow, hb, callActuals, callOffset], hty, hk,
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
needed when the static roots themselves are apart. -/
private theorem selectedRoot {act : ActId} {l : Loc Ty} {x : Place}
    (passed : passedRefsOutside st act = true) (nd : Joins.Resolved l)
    (hit : concretizesB tc val st act l x = true) : RootOK act l.root x.root := by
  have under : Joins.Under (concretize tc val st act l.known) x := by
    cases l with
    | path p =>
      have mem : x ∈ selPlaces tc val st act p := List.contains_iff_mem.mp hit
      rw [ov_selPlaces] at mem
      exact ⟨x, mem, ov_covers_refl x⟩
    | cover => exact Joins.under_iff.mp hit
  obtain ⟨y, hy, cover⟩ := under
  rw [ov_conc_fold] at hy
  obtain ⟨r, hr, ry⟩ := ov_fold_covers_nd l.known.steps nd _ y hy
  rw [(ov_covers_iff.mp (ov_covers_trans ry cover)).1, ← Joins.known_root l]
  exact ov_root_ok passed _ r hr

/-- A successful projection gives a place of the extended location.
An exact page capture may be shorter than the current page. In that
case only the empty suffix projects storage and the captured elements
are already selected by the path. A cover keeps its anchor. -/
private theorem writeSelection {act : ActId} {l : Loc Ty} {v : Held} {q : Place} {d : RowPath}
    (hit : locHolds tc val st act l (v.targets.getD []) v.base = true)
    (hq : q ∈ heldRowPlaces d (some v)) :
    concretizesB tc val st act (l.extend (d.steps.map RowStep.toStepR)) q = true := by
  cases l with
  | cover a t tail =>
    obtain ⟨x, hx, rfl⟩ := heldRowPlaces_target hq
    obtain ⟨y, hy, cov⟩ := Joins.under_iff.mp (locHolds_concretizesB hit x hx)
    exact Joins.under_iff.mpr ⟨y, hy, ov_covers_trans cov (ov_covers_below x _)⟩
  | path p =>
    cases v with
    | owned => simp at hq
    | ref x =>
      have one : concretize tc val st act p = (Held.ref x).sel? := by
        have hc := (Bool.and_eq_true_iff.mp hit).1
        cases he : concretize tc val st act p with
        | none => simp [locSelects, he] at hc
        | some w =>
          have pref : (Sel.one x).IsPrefix w :=
            Sel.matchesCapture_prefix (x := .one x) (walk := w) (steps := p.steps)
              (by simpa only [locSelects, he, Held.targets, Held.base, Option.getD_some,
                Sel.places, Sel.base?] using hc)
          cases w with
          | elems => exact False.elim pref
          | one y => exact congrArg (fun z => some (Sel.one z)) (Eq.symm (show x = y from pref))
      change (selPlaces tc val st act (d.subst p)).contains q = true
      rw [selPlaces_subst d p one]
      exact List.contains_iff_mem.mpr hq
    | range b es =>
      rw [heldRowPlaces_range] at hq
      cases hd : d.steps with
      | cons => simp [hd] at hq
      | nil =>
        have hx : q ∈ es := by simpa [hd] using hq
        simpa [Loc.extend, RPlace.extend, hd] using locHolds_concretizesB hit q hx

private theorem localSelectionRoot {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option Place}
    {x : Place} {name : String} (hd : Joins.Resolved l)
    (hit : locHolds tc val st act l ts base = true) (hx : x ∈ ts)
    (passed : passedRefsOutside st act = true) (root : x.root = .binding act name) :
    l.root = .binding name := by
  have ok := selectedRoot passed hd (locHolds_concretizesB hit x hx)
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
private theorem localWriteRoot {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option Place}
    {x : Place} {pr : Query Ty → Bool} {row : List RowEntry} {d : RowPath} {name : String}
    (hit : locHolds tc val st act l ts base = true) (hx : x ∈ ts)
    (under : underRow tc pr row true (l.extend (d.steps.map RowStep.toStepR)) = true)
    (passed : passedRefsOutside st act = true) (root : (x.below d.below).root = .binding act name) :
    l.root = .binding name := by
  have hd := resolvedBeforeRow (l := l) (d := d) (Bool.and_eq_true_iff.mp under).1
  exact localSelectionRoot hd hit hx passed root

/-- Follow the successful substituted selection back to the prefix
the caller's row covers, just as for a direct write. -/
private theorem attributedCover {act : ActId} {l : Loc Ty} {v : Held} {q : Place}
    {pr : Query Ty → Bool} {row : List RowEntry} {d : RowPath}
    (hit : locHolds tc val st act l (v.targets.getD []) v.base = true)
    (hq : q ∈ heldRowPlaces d (some v))
    (under : underRow tc pr row true (l.extend (d.steps.map RowStep.toStepR)) = true)
    (outside : OutsideActivation act q ∨ ∃ c, q.root = .constant c) :
    ∃ e ∈ row, e.cat = .writes ∧
      ∃ z ∈ heldRowPlaces e.path (st.root? (.binding act (entryName e.path.param))), z.covers q = true := by
  have conc := writeSelection hit hq
  obtain ⟨e, he, hw, _, z, hz, covers⟩ := selectedEntry under conc
    (outside.imp id fun ⟨_, root⟩ => constantSelected under conc root)
  rw [selPlaces_entry] at hz
  exact ⟨e, he, hw, z, hz, covers⟩

end

/-- Every effect entry has a reference parameter. Its saved entry
target is read even when the parameter has since been rebound. -/
private theorem rowParameter {prog : OwnProgram Ty} {b : Body Ty} {e : RowEntry}
    (params : rowsOnRefParams prog = true) (hb : b ∈ prog) (he : e ∈ b.row) :
    ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params := by
  have hr := List.all_eq_true.mp params b hb
  obtain ⟨⟨x, t, mode⟩, hp, hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr e he)
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  exact ⟨t, by rw [← hx.1, ← hx.2]; exact hp⟩

private theorem entryWrite {b : Body Ty} {e : RowEntry} {store : Store} {act : ActId}
    {z : Place} (he : e ∈ b.row) (hw : e.cat = .writes)
    (hz : z ∈ heldRowPlaces e.path (store.root? (.binding act (entryName e.path.param)))) :
    z ∈ writeEntryPlaces store b act := by
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  simp only [hw, beq_self_eq_true, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨entryName e.path.param, List.mem_cons_self, hz⟩

/-! ## The row and its control -/

private theorem noteClaims_record (as : List Access) (m : Machine P) :
    (m.noteClaims as).record = m.record := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

private theorem afterRow_record {m : Machine P} (h : m.record = true) (s : StrandId) (store : Store)
    (evs : List RowEvent) : (m.afterRow s store evs).record = true := by
  unfold Machine.afterRow
  rw [noteClaims_record]
  simp [Machine.emit, h]

private theorem typed_last_event [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {ev : Ev Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (he : node.evs.getLast? = some ev) :
    evTyped tc prog fn b ev = true := by
  exact (callsTyped_at ht hb (List.mem_of_getElem? hn) (Ev.mem_of_getLast? he)).1

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent}

private theorem Realized.StepFrom.running {rest : List (Frame P)}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) : RunningFrame R.code R.env m s st f := by
  obtain ⟨_, _, hnext⟩ := stepBy_next h.2.2.2.1
  exact ⟨h.1.2.2.1, (stepStrand_next_shape hnext).1, h.2.2.1, hp, hm, rest, hs⟩

private theorem Realized.StepFrom.strandId (h : R.StepFrom m s st m') : st.id = s := by
  have hst := h.2.2.1
  unfold Machine.strand? at hst
  simpa using List.find?_some hst

private theorem Realized.StepFrom.beforeRow {rest : List (Frame P)}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) :
    R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f rest := by
  have ha := h.2.1.2 (h.running hp hm hs).2.1 s st h.2.2.1
  rw [hp, hs] at ha
  rw [hs]
  exact ha

/-- Calls add their result place to the holes of all older callers.
Returns leave those callers with just the holes already on the stack. -/
theorem Realized.StepFrom.waitingAfterRow {rest : List (Frame P)} {ctl : Control P}
    (h : R.StepFrom m s st m') (hw : SuspendedFramesAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: rest)
    (hr : R.result m st f = .ok store evs ctl) :
    (R.valuedAt m).SuspendedAgree (m.afterRow st.id store evs) st.frames ctl.pendingDest f rest := by
  obtain ⟨ha, hb⟩ := h.beforeRow hp hm hs
  rw [h.strandId]
  exact hw C P Ty R m s st f rest store evs ctl h.1 (h.running hp hm hs) hs ha hb hr

/-- Realization at the actual running frame of this step needs only the
reached machine and the step, including when no race premise is available. -/
theorem Realized.StepFrom.realizesRow {rest : List (Frame P)} {ctl : Control P} {fn j : Nat}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs ctl)
    (hnode : R.nodeOf f.point = some (fn, j)) :
    stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act (rowStoreBefore R.code m st f) st.frames
      (.ok store evs ctl) = true := by
  obtain ⟨_, _, hn, hreal⟩ := realizes_at h.1.1 (h.running hp hm hs)
  rw [hnode] at hn
  simp only [Option.some.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, rfl⟩ := hn
  unfold Realized.result at hr
  rw [hr] at hreal
  exact hreal

/-- A declared result is present by the typing of the return event and
the control match. Its value then has the shape checked by `retFits`. -/
theorem Realized.StepFrom.returnValue {rest : List (Frame P)} {r : List Owned}
    {fn j : Nat} {b : Body Ty} {t : Ty}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs (.ret r))
    (hnode : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hresult : b.result = some t) :
    ∃ v, r = [v] ∧ fitsTy R.tc t v = true := by
  obtain ⟨c, a, node, hat, ha, hl⟩ := stepRealizes_ok (h.realizesRow hp hm hs hr hnode)
  obtain ⟨b', hb', _, hn, hc⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases hb'
  simp only [stepActs, Bool.and_eq_true] at ha
  have hctl := ha.2
  match r with
  | [v] =>
    have hfit := (stepLeaves_parts hl).retFits
    exact ⟨v, rfl, by simpa [retFits, hc, hresult] using hfit⟩
  | _ :: _ :: _ =>
    unfold controlMatches at hctl
    generalize nodeReleases c a node.evs = z at hctl
    obtain ⟨rels, ends⟩ := z
    cases he : node.evs.getLast? with
    | none => simp [he] at hctl
    | some ev =>
      cases ev <;> simp [he] at hctl
      cases ‹Option (Src Ty)› <;> simp at hctl
  | [] =>
    unfold controlMatches at hctl
    generalize nodeReleases c a node.evs = z at hctl
    obtain ⟨rels, ends⟩ := z
    cases he : node.evs.getLast? with
    | none => simp [he] at hctl
    | some ev =>
      have ht := typed_last_event h.1.1.2.2.2.1 hb hn he
      cases ev <;> simp [he] at hctl
      cases ‹Option (Src Ty)› <;> simp [evTyped, hresult] at ht hctl

/-- A successful step with a defined row commits exactly the result of
its control, after the row's writes and its recorded events. -/
theorem Realized.StepFrom.control {rest : List (Frame P)} {ctl : Control P}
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

/-- A return from the last frame either ends execution or leaves the
one strand with an empty stack. Neither case has a caller to restore. -/
theorem returnAgrees_last {r : List Owned} (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = [f])
    (hr : R.result m st f = .ok store evs (.ret r)) : R.AllAgree m' := by
  obtain ⟨x, hxs, _, _⟩ := reached_shape hseq h.1.1 h.1.2.2.1
  have hsingle : m.strands = [st] := by rw [RunShape.strand_eq hxs h.2.2.1, hxs]
  have hstr : (m.afterRow st.id store evs).strands = [st] := by
    simp only [Machine.afterRow, Machine.noteClaims_strands, Machine.emit_strands, hsingle]
  have hrec := afterRow_record h.2.1.1 st.id store evs
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  have empty {n : Machine P} (hn : n.record = true) (hns : n.strands = [st]) (w : Strand P)
      (hid : w.id = st.id) (hw0 : w.frames = []) : R.AllAgree (commit (n.setStrand w) e) := by
    refine ⟨hn, fun _ x u hu => ?_⟩
    unfold Machine.strand? at hu
    have hu' := List.mem_of_find?_eq_some hu
    simp [commit, Machine.setStrand, hns, hid] at hu'
    subst u
    rw [hw0]
    exact True.intro
  have hlast : ((m.afterRow st.id store evs).lastReturn st.id f.act).record = true := by
    rcases Machine.lastReturn_cases (m.afterRow st.id store evs) st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;>
      rw [eq]
    · exact hrec
    · show (Machine.emit _ _ _).record = true
      rw [Machine.emit_record]
      exact hrec
  simp only [applyControl] at hc
  repeat' split at hc
  all_goals cases hc
  · simp [Realized.AllAgree, commit, Machine.emit, hrec]
  all_goals first
    | exact empty hlast ((Machine.lastReturn_strands _ _ _).trans hstr) _ rfl rfl
    | rename_i n hw
      have hnr : n.record = true := by
        simp only [lifecycleWrite] at hw
        split at hw
        · cases hw
          simpa [Machine.emit_record] using hrec
        · cases hw
      exact empty hnr ((lifecycleWrite_strands hw).trans hstr) _ rfl rfl

end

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

private theorem RefsBelow.earlier {n : Nat} {st : Store} (h : RefsBelow n st) :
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

private theorem selection_targets {v : Held} {ts : List Place} (ht : v.targets = some ts) :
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

private theorem CheckedCall.basesOutside {c : Ctx Ty} {store : Store} {sa : AState Ty}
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

private structure StoreBelow (n : Nat) (s : Store) (cuts : List Nat) : Prop where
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

private theorem RootBelow.outside {act : ActId} {r : Root} (hr : RootBelow act.2 r) :
    ∀ x, r ≠ .binding act x := by
  intro x hx
  subst r
  exact Nat.lt_irrefl _ hr

private def KeepsHeldValid (n : Nat) (u : Store) (tr tr' : History) : Prop :=
  ∀ r, RootBelow n r → ∀ w ts, u.root? r = some w → w.targets = some ts →
    refValid tr r = true → refValid tr' r = true

/-- The part of creation's tracking invariant about the trace is
independent of which absent object witnesses it. A finite object table
always leaves such an identifier. -/
private theorem trackedStore {m : Machine P} (safe : Creation.Safe m) :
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

private theorem recordedHolder {m : Machine P} (safe : Creation.Safe m)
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
private theorem EarlierRefs.endValid {m : Machine P} {act : ActId}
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

private structure BelowView (n : Nat) (u v : Store) : Prop where
  root : ∀ r, RootBelow n r → v.root? r = u.root? r
  existsAt : ∀ p : Place, RootBelow n p.root → v.placeExists p = u.placeExists p
  members : ∀ a : ActId, a.2 < n → ∀ x w, (.binding a x, w) ∈ v.roots → (.binding a x, w) ∈ u.roots

namespace BelowView

variable {n : Nat} {u v : Store} {act : ActId}

private theorem bind (u : Store) (fresh : ActId) (args : List (String × Held)) :
    BelowView fresh.2 u (bindArgs u fresh args) := by
  refine ⟨fun r hr => bindArgs_other u fresh args r (RootBelow.outside hr),
    fun _ hp => bindArgs_exists u fresh args (RootBelow.outside hp), ?_⟩
  intro a ha x w hm
  rcases bindArgs_roots u fresh args _ hm with h | ⟨y, z, _, he⟩
  · exact h
  · cases he
    exact False.elim (Nat.lt_irrefl _ ha)

private theorem drop (u : Store) (act : ActId) : BelowView act.2 u (u.dropActivation act) := by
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
private theorem commit (u : Store) (act : ActId) (name : String) (value : Owned) :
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
private def Outside (n : Nat) (extra : List Place) : Prop :=
  ∀ d ∈ extra, ¬RootBelow n d.root

private theorem noChange (n : Nat) : Outside n [] := by simp [Outside]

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

private theorem dropRanges (act : ActId) (hw : rangesWellFormed u = true) :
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
private theorem pendingPosition_frames [DecidableEq Ty] {R : Realized C P Ty} {frames : List (Frame P)}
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
private theorem binding (x : String) :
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
private theorem frame (hk : KeysBelow n u) {extra : List Place} (outside : Outside n extra)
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
private theorem writes (b : Body Ty) :
    writeEntryPlaces v b act = writeEntryPlaces u b act := by
  simp only [writeEntryPlaces, h.binding ha]

include ha in
private theorem prepared (hp : noPreparedRefs u act = true) : noPreparedRefs v act = true := by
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
private theorem waits {above : ActId}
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
come from one execution of the caller's row. The root frame saves nothing
and runs the program's entry function. -/
private def SavedBy (R : Realized C P Ty) (fn : Option Nat) (dests : List Place) :
    List (Frame P) → Prop
  | [] => dests = [] ∧ fn = some 0
  | g :: _ =>
    ∃ m s st f store evs entry args,
      RunningFrame R.code R.env m s st f ∧ f.act = g.act ∧
      R.result m st f = .ok store evs (.call entry args dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = fn

/-- Each frame belongs to the one origin and is newer than every caller. -/
private def StackBelow (R : Realized C P Ty) : Nat → List (Frame P) → Prop
  | _, [] => True
  | n, f :: fs => f.origin = [] ∧ f.act.2 < n ∧
    SavedBy R ((R.nodeOf f.point).map Prod.fst) f.dests fs ∧ StackBelow R f.act.2 fs

private theorem StackBelow.advance {n : Nat} {f : Frame P} {fs : List (Frame P)} {p : P}
    (h : StackBelow R n (f :: fs))
    (hp : (R.nodeOf p).map Prod.fst = (R.nodeOf f.point).map Prod.fst) :
    StackBelow R n ({ f with point := p } :: fs) := by
  simp only [StackBelow] at h ⊢
  rw [hp]
  exact h

private theorem StackBelow.pop {n : Nat} {f : Frame P} {fs : List (Frame P)}
    (h : StackBelow R n (f :: fs)) : StackBelow R n fs := by
  cases fs with
  | nil => exact True.intro
  | cons g gs =>
    simp only [StackBelow] at h ⊢
    obtain ⟨_, hf, _, hg, hlt, hcall, hrest⟩ := h
    exact ⟨hg, Nat.lt_trans hlt hf, hcall, hrest⟩

private theorem StackBelow.lt {n : Nat} {fs : List (Frame P)} (h : StackBelow R n fs) :
    ∀ f ∈ fs, f.act.2 < n := by
  induction fs generalizing n with
  | nil => simp
  | cons g gs ih =>
    rw [StackBelow] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.2.1
    · exact Nat.lt_trans (ih h.2.2.2 f hf) h.2.1

private def frameCuts (fs : List (Frame P)) : List Nat :=
  fs.map fun f => f.act.2

private theorem StackBelow.cuts {n : Nat} {fs : List (Frame P)} {f : Frame P}
    (h : StackBelow R n (f :: fs)) : ∀ k ∈ frameCuts (f :: fs), k ≤ f.act.2 := by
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
      StackBelow R (m.counts []).acts st.frames

private theorem CallStack.set {m : Machine P} {st x : Strand P}
    (hb : StoreBelow (m.counts []).acts m.store (frameCuts st.frames))
    (hs : m.strands = [x]) (hx : x.id = [])
    (hi : st.id = []) (hd : st.redirect = []) (hm : st.mode = .run)
    (hf : StackBelow R (m.counts []).acts st.frames) : CallStack R (m.setStrand st) :=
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

private theorem CallStack.pending {m u : Machine P} {st x : Strand P} {p : Pending} {e : List Effect}
    (hb : StoreBelow (m.counts []).acts m.store (frameCuts st.frames))
    (hs : m.strands = [x]) (hx : x.id = [])
    (hi : st.id = []) (hd : st.redirect = []) (hm : st.mode = .run)
    (hf : StackBelow R (m.counts []).acts st.frames) (h : pendingStep m st p = .next u e) :
    CallStack R u := by
  have install (v : Machine P) (hk : KeepsBound m v) (ps : List Pending) :
      CallStack R (v.setStrand { st with pending := ps }) := by
    refine CallStack.set ?_ (hk.strands.trans hs) hx hi hd hm ?_
    · rw [hk.count]
      exact hk.store hb
    · rw [hk.count]
      exact hf
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨v, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact install v (KeepsBound.released hr) _
  | endOfLife o r =>
    cases hr : endOfLife m st.id o r with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨v, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact install v (KeepsBound.lifeEnd hr) _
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
        exact hf

end

private theorem claims_state (as : List Access) (m : Machine P) :
    (m.noteClaims as).store = m.store ∧ (m.noteClaims as).origins = m.origins := by
  induction as generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    split <;> (try split) <;> exact ⟨rfl, rfl⟩

private theorem afterRow_state (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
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
    (hf : StackBelow R (m.counts []).acts (f :: fs))
    (hrun : RunningFrame R.code R.env before sid x f)
    (hr : R.result before x f = .ok store evs ctl) (hn : R.nodeOf f.point = some (fn, j))
    (hgo : ContinuesIn R.nodeOf fn ctl)
    (hargs : ∀ entry args dests resume, ctl = .call entry args dests resume →
      ∀ z ∈ args, SelectionBelow (m.counts []).acts z.2.sel?)
    (h : applyControl R.env m st f fs ctl accs eff = .next u e) : CallStack R u := by
  have ho : f.origin = [] := by rw [StackBelow] at hf; exact hf.1
  have advance (p : P) (hp : (R.nodeOf p).map Prod.fst = some fn) :
      StackBelow R (m.counts []).acts ({ f with point := p } :: fs) :=
    hf.advance (by rw [hn]; exact hp)
  have install (v : Machine P) (y : Strand P) (hk : KeepsBound m v) (hy : y.id = [])
      (hyd : y.redirect = []) (hym : y.mode = .run)
      (hyf : StackBelow R (m.counts []).acts y.frames)
      (sub : ∀ k ∈ frameCuts y.frames, k ∈ frameCuts (f :: fs)) : CallStack R (v.setStrand y) := by
    refine CallStack.set ?_ (hk.strands.trans hs) hx hy hyd hym ?_
    · rw [hk.count]
      exact (hk.store hb).restrict sub
    · rw [hk.count]
      exact hyf
  have same (v : Machine P) (hk : KeepsBound m v) : CallStack R v := by
    refine ⟨x, ?_, hk.strands.trans hs, hx, hd, hm, ?_⟩
    · rw [hk.count, hfs]
      exact hk.store hb
    · rw [hk.count, hfs]
      exact hf
  cases ctl
  case goto p =>
    simp only [applyControl] at h
    cases h
    exact install _ _ (.refl m) hi hdr hmode (advance p hgo) (fun _ hx => hx)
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
    · refine ⟨rfl, Nat.lt_succ_self _, ?_, ?_⟩
      · exact ⟨before, sid, x, f, store, evs, entry, args, hrun, rfl, hr, rfl⟩
      · simpa only [ho] using advance resume hgo
  case ret result =>
    cases fs with
    | nil =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals cases h
      all_goals first
        | (apply same; refine KeepsBound.trans ?_ (KeepsBound.emit _ _ _); exact ⟨rfl, rfl, id⟩)
        | exact install _ _ (KeepsBound.lastReturn _ _ _) hi hdr hmode True.intro
            (fun _ hx => List.mem_cons_of_mem _ hx)
        | exact install _ _ (KeepsBound.write (by assumption)) hi hdr hmode True.intro
            (fun _ hx => List.mem_cons_of_mem _ hx)
    | cons g rest =>
      have hk := KeepsBound.remove m st.id f.act
      simp only [applyControl] at h
      repeat' split at h
      all_goals cases h
      all_goals first
        | exact install _ _ (hk.trans (KeepsBound.writes ite_owned (by assumption))) hi hdr hmode hf.pop
            (fun _ hx => List.mem_cons_of_mem _ hx)
        | exact install _ _ (hk.trans (KeepsBound.writes zip_owned (by assumption))) hi hdr hmode hf.pop
            (fun _ hx => List.mem_cons_of_mem _ hx)
        | exact install _ _ (hk.trans (KeepsBound.writes (fun _ hx => by cases hx) (by assumption)))
            hi hdr hmode hf.pop (fun _ hx => List.mem_cons_of_mem _ hx)
        | exact install _ _ hk hi hdr hmode hf.pop (fun _ hx => List.mem_cons_of_mem _ hx)
        | (apply same; refine KeepsBound.trans ?_ (KeepsBound.emit _ _ _); exact ⟨rfl, rfl, id⟩)
  case scopeExit ends rel p =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine install _ _ ?_ hi hdr hmode (advance p hgo) (fun _ hx => hx)
      split
      · exact .refl m
      · exact .emit m _ _
    · cases h
  case create k w v d p =>
    cases k
    case shared =>
      simp only [applyControl, ho] at h
      split at h
      · rename_i v' hc
        cases h
        have hk := KeepsBound.creation hc
        refine install _ _ ?_ hi hdr hmode ?_ (fun _ hx => hx)
        · exact ⟨hk.strands, rfl, hk.store⟩
        · simpa only [ho] using advance p hgo
      · cases h
    all_goals exact False.elim hgo
  all_goals exact False.elim hgo

variable [DecidableEq Ty]

private theorem reached_callStack {m : Machine P} (hseq : R.prog.sequential = true)
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hr : Reaches R.code R.env (Machine.start R.code) m) : CallStack R m := by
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
      exact CallStack.pending (st := { st with steps := st.steps + 1, pending := ps })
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
            ?_ (hstr.trans hsts) hid hd hm hfs hid hd hm ?_ hrun hex hn hgo ?_ hss
          · rw [hc, hst]
            exact hpost
          · rw [hc]
            exact hf
          · rintro entry args dests resume rfl
            rw [hc]
            exact hpost.refs.call hlt ha.2 (stepLeaves_parts hl).callArgsMatch

end

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

private theorem Realized.Reached.stack (h : R.Reached m) (hseq : R.prog.sequential = true)
    (hs : m.strand? s = some st) :
    StoreBelow (m.counts []).acts m.store (frameCuts st.frames) ∧ st.id = [] ∧ st.redirect = [] ∧
      StackBelow R (m.counts []).acts st.frames := by
  obtain ⟨x, hb, hx, hi, hd, _, hf⟩ := reached_callStack (R := R) hseq h.1 h.2.2.1
  rw [RunShape.strand_eq hx hs]
  exact ⟨hb, hi, hd, hf⟩

/-- The frames of a stack have distinct activations, so a frame is the
first of the stack with its own. -/
private theorem StackBelow.find : ∀ {n : Nat} {frames : List (Frame P)}, StackBelow R n frames →
    ∀ g ∈ frames, frames.find? (·.act == g.act) = some g
  | _, [], _, g, hg => by cases hg
  | _, x :: xs, stack, g, hg => by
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
private theorem StackBelow.bottomWrites {n : Nat} {above : Frame P} (h : R.Reached m)
    (stack : StackBelow R n [above]) {fa ja : Nat} {ba : Body Ty}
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

/-- The declared type of a binding of a stack's frame is its own
function's declaration, an owned one. -/
private theorem rootTy_owner {frames : List (Frame P)} {n : Nat} {store : Store}
    (whole : StackBelow R n frames) {g : Frame P} (hg : g ∈ frames) {fn k : Nat} {b : Body Ty}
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
private theorem overlaps_of_covers {a b c : Place} (ha : a.covers c = true) (hb : b.covers c = true) :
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
private theorem heldRowPlaces_same {s t : Store} {act : ActId} (path : RowPath)
    (same : rootSel s act (.refParam path.param) = rootSel t act (.refParam path.param)) :
    heldRowPlaces path (s.root? (.binding act (entryName path.param))) =
      heldRowPlaces path (t.root? (.binding act (entryName path.param))) := by
  simp only [heldRowPlaces, entrySel, same]

omit [Code C P] [DecidableEq Ty] in
private theorem heldTargets_of_rootSel {s : Store} {act : ActId} {n : String} {x : Sel}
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
private theorem ownerSlot (h : R.Reached m) {frames : List (Frame P)} {n : Nat}
    {base : Place} {j : Nat} {u : Ty} {act : ActId} {y : String}
    (whole : StackBelow R n frames) (root : base.root = .binding act y)
    (storage : RowEdit.storageAt R.tc m.store (R.rootTy frames m.store) base = some u)
    (value : (m.store.get? (base.below [Layout.slots, j])).isSome = true) :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat),
      (∀ g ∈ callers, g ∈ frames) →
      R.SuspendedAgree m frames holes above callers → StackBelow R k (above :: callers) →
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
private theorem writesNotConstant (h : R.Reached m) {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P) (k : Nat),
      R.SuspendedAgree m frames holes above callers → StackBelow R k (above :: callers) →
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
private theorem RowContext.entrySlot (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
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
private theorem RowContext.entryValue (d : RowContext C P Ty) {name : String} {t : Ty} {E : Place}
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

private theorem Realized.StepFrom.rowBound {ctl : Control P}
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
function, with this resume point. A return cannot redirect that place. -/
theorem Realized.StepFrom.returnSite (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hs : st.frames = f :: g :: fs) :
    (∀ p, st.reached p = p) ∧ (∀ u ∈ g :: fs, u.act ≠ f.act) ∧
    ∃ prev sid caller site post events entry args,
      RunningFrame R.code R.env prev sid caller site ∧ site.act = g.act ∧
      R.result prev caller site = .ok post events (.call entry args f.dests g.point) ∧
      (R.nodeOf entry).map Prod.fst = (R.nodeOf f.point).map Prod.fst := by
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
private theorem callEdge {entry resume : P} {args : List (String × Held)} {dests : List Place}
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
row, even if a later write changes the store used to interpret the path. -/
def Realized.ResultSite (R : Realized C P Ty) (g : Frame P) (fn : Nat) (d : Place) (t : Ty) : Prop :=
  ∃ (fi k next : Nat) (b : Body Ty) (node : Node Ty),
  ∃ prev sid caller site post events entry args,
    R.nodeOf g.point = some (fi, next) ∧ (next ∈ node.succ ∨ node.back = some next) ∧
    R.prog[fi]? = some b ∧
    b.nodes[k]? = some node ∧ RunningFrame R.code R.env prev sid caller site ∧
    R.nodeOf site.point = some (fi, k) ∧ site.act = g.act ∧
    R.result prev caller site = .ok post events (.call entry args [d] g.point) ∧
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
    (hd : f.dests = [d]) : ∃ t, cb.result = some t ∧ R.ResultSite g fn d t := by
  obtain ⟨_, _, prev, sid, caller, site, post, events, entry, args, hrun, hact, hr, heq⟩ :=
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
              hresume, edge, hbody, hnode, hrun, hsite, hact, hr, .inl ⟨eargs, writes, name, he, hdecl, ?_⟩⟩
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
        entry, args, hresume, edge, hbody, hnode, hrun, hsite, hact, hr,
        .inr ⟨p, eargs, writes, he, hp, hlayout, hvariant, hsel⟩⟩
  · cases hh

omit [Code C P] [DecidableEq Ty] in
private theorem toList_short (o : Option Place) : o.toList = [] ∨ ∃ d, o.toList = [d] := by
  cases o
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- A call saves at most one result destination: a call's binding or an
update's one place. -/
private theorem savedDests (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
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
    ∃ t v, cb.result = some t ∧ r = [v] ∧ fitsTy R.tc t v = true ∧ R.ResultSite g fn d t := by
  obtain ⟨t, ht, hsite⟩ := savedResult h hseq hs hn hb hd
  obtain ⟨v, hv, hfit⟩ := h.returnValue hp hm hs hr hn hb ht
  exact ⟨t, v, ht, hv, hfit, hsite⟩

end

/-! ## The caller's resume edge -/

private theorem accepted_last_event [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {e : Ev Ty} (ha : accepted tc pr prog = true)
    (hn : nodeAt? tc prog pr fn j = some (c, a, node)) (he : node.evs.getLast? = some e) :
    (evStep c (stateBeforeLast c a node.evs) e).2 = [] :=
  event_not_rejected ha hn node.evs.dropLast e [] (split_last he)

private theorem typed_callee [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {fn fa : Nat} {b : Body Ty} {e : Ev Ty} {ws : List (RPlace Ty)}
    (ht : evTyped tc prog fn b e = true) (hc : e.callee = some (fa, ws)) :
    ∃ cb, prog[fa]? = some cb := by
  cases hb : prog[fa]? with
  | some cb => exact ⟨cb, rfl⟩
  | none =>
    cases e with
    | call f as writes d tail =>
      cases tail <;> simp [Ev.callee] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp [evTyped, hb] at ht
    | update p f as writes =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp [evTyped, hb] at ht
    | _ => cases hc

private theorem call_not_transfer [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
    (hf : nodeFormed c a node.evs = true) (he : node.evs.getLast? = some e)
    (hcall : e.callee = some (fa, ws)) : node.transfers = false := by
  simp only [nodeFormed, Bool.and_eq_true, and_assoc] at hf
  cases ht : node.transfers with
  | false => rfl
  | true =>
    unfold Node.transfers at ht
    obtain ⟨ev, hm, hv⟩ := List.any_eq_true.mp ht
    rw [split_last he] at hm
    rcases List.mem_append.mp hm with h | h
    · have hh := List.all_eq_true.mp hf.1 ev h
      cases ev <;> simp [Ev.isTransfer, Ev.endsStep] at hv hh
    · have heq := List.mem_singleton.mp h
      subst ev
      cases e <;> simp [Ev.isTransfer, Ev.callee] at hv hcall

/-- Only scope exits come after a self-tail call (`tailCallEnds`), so a list
whose last event is neither a self-tail call nor a scope exit holds none. -/
private theorem no_tail_of_ends [DecidableEq Ty] {e : Ev Ty} (nt : e.isTailCall = false)
    (ne : e.isScopeExit = false) {evs : List (Ev Ty)} (ends : tailCallEnds evs = true)
    (last : evs.getLast? = some e) : evs.any Ev.isTailCall = false := by
  induction evs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : x.isTailCall with
    | true =>
      have exits : xs.all Ev.isScopeExit = true := by
        simpa [tailCallEnds, List.findIdx?_cons, hx] using ends
      cases xs with
      | nil =>
        have : x = e := by simpa using last
        subst this
        rw [hx] at nt
        cases nt
      | cons y ys =>
        rw [List.getLast?_cons_cons] at last
        rw [List.all_eq_true.mp exits e (Ev.mem_of_getLast? last)] at ne
        cases ne
    | false =>
      have ends' : tailCallEnds xs = true := by
        cases hi : xs.findIdx? Ev.isTailCall with
        | none => simp [tailCallEnds, hi]
        | some i => simpa [tailCallEnds, List.findIdx?_cons, hx, hi] using ends
      cases xs with
      | nil => simp [hx]
      | cons y ys =>
        rw [List.getLast?_cons_cons] at last
        rw [List.any_cons, hx, Bool.false_or]
        exact ih ends' last

/-- A node whose last event calls and resumes makes no self-tail call: only
scope exits come after one (`tailCallEnds`), and that event is neither. -/
private theorem call_no_tail [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
    (hf : nodeFormed c a node.evs = true) (he : node.evs.getLast? = some e)
    (hcall : e.callee = some (fa, ws)) : node.evs.any Ev.isTailCall = false := by
  have ends : tailCallEnds node.evs = true := by
    cases h : tailCallEnds node.evs with
    | true => rfl
    | false => simp [nodeFormed, h] at hf
  refine no_tail_of_ends ?_ ?_ ends he
  · cases e with
    | call f x w y tail => cases tail <;> simp_all [Ev.callee, Ev.isTailCall]
    | _ => rfl
  · cases e with
    | scopeExit _ => simp [Ev.callee] at hcall
    | _ => rfl

private theorem edge_lt [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j k : Nat} {b : Body Ty} {node : Node Ty}
    (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hedge : k ∈ node.succ ∨ node.back = some k) :
    k < b.nodes.length := by
  simp only [programFormed, Bool.and_eq_true] at hf
  have he := List.all_eq_true.mp hf.1.1.1.2 b (List.mem_of_getElem? hb)
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  unfold Body.edgesFormed at he
  have h := List.all_eq_true.mp he j (List.mem_range.mpr hj)
  simp only [hn, Bool.and_eq_true] at h
  rcases hedge with hs | hs
  · have hh := List.all_eq_true.mp h.1 k hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.2
  · have hh := h.2
    rw [hs] at hh
    exact Nat.lt_of_le_of_lt (of_decide_eq_true hh) hj

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent} {entry resume : P}
  {args : List (String × Held)} {dests : List Place}

private theorem pass_last {c : Ctx Ty} {a : AState Ty} {es : List (Ev Ty)} {e : Ev Ty}
    (he : es.getLast? = some e) :
    (passEvents c a es).1 = (evStep c (stateBeforeLast c a es) e).1 := by
  conv =>
    lhs
    rw [Joins.passEvents_fst, split_last he, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private theorem Realized.Reached.edgeStates {fn j k : Nat} {b : Body Ty} {node : Node Ty}
    {a : AState Ty} {e : Ev Ty}
    (h : R.Reached m) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) (he : node.evs.getLast? = some e)
    (hed : k ∈ node.succ ∨ node.back = some k) :
    let c := ctxAt R.tc (R.pr fn) b j
    let o := (evStep c (stateBeforeLast c a node.evs) e).1
    ∃ u, R.outAt fn j = some o ∧ R.stateAt fn k = some u ∧
      Joins.Transfer k (o.atHeader k (reboundAt b k)) u := by
  obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have hk := edge_lt h.1.2.1 hb hn hed
  have eq := Option.some.inj (Option.some.inj
    ((pass.atNode hj).before.symm.trans (Realized.ins_of_stateAt hb ha)))
  have ho := (pass.atNode hj).after
  simp only [Joins.output, eq, hn, Option.getD_some, pass_last he] at ho
  have hu := (pass.atNode hk).before
  exact ⟨_, Realized.outAt_of (R := R) hb ho, Realized.stateAt_of (R := R) hb hu,
    Joins.edge_transfer pass h.1.2.1 hb hn hed (by rw [ho]; rfl) hu⟩

omit [Code C P] in
/-- A parameter's entry location as a loop head at node zero takes it. -/
private theorem entry_header_targets {b : Body Ty} {y : Holder Ty} (rb : List String)
    (hy : y ∈ (entryState b).holders) :
    ∃ x, y.name = x ∧ (Loc.path ⟨.refParam x, []⟩ : Loc Ty) ∈ (Holder.atHeader 0 rb y).targets := by
  obtain ⟨x, _, _, rfl⟩ := entry_holder hy
  refine ⟨x, rfl, ?_⟩
  unfold Holder.atHeader
  split
  · exact List.mem_eraseDups.mpr (by simp [Loc.atHeader, RPlace.atHeader, headerSteps])
  · simp

omit [Code C P] in
/-- At a callee's entry its valuation is the same on both sides of the
transfer into node zero. A variable a loop at node zero may rebind starts
from its parameter's entry location, which the frame agreement makes
select what the parameter holds. -/
private theorem entry_carried {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {a : AState Ty} {rb : List String}
    (ht : Joins.Transfer 0 ((entryState b).atHeader 0 rb) a)
    (hf : frameAgrees tc val store trace rt b act [] [] (entryState b) = true) :
    CapturesCarried tc rb a val val store act := by
  intro g hg hv
  refine ⟨fun _ _ => ?_, fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
  obtain ⟨y, hy, hn, hyv, hret⟩ := ht.refs g hg hv
  obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
  rw [Holder.atHeader_invalid] at hyv
  rw [Holder.atHeader_name] at hn
  obtain ⟨x, hx, hmem⟩ := entry_header_targets rb hy0
  have h0 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).2 y0 hy0
  simp only [hyv, Option.isSome_none, Bool.false_or] at h0
  unfold holderSelected
  rw [← hn]
  split at h0
  · rename_i held hheld
    rw [hheld]
    split at h0
    · rename_i ts hts
      simp only [hts]
      obtain ⟨l, hl, hloc⟩ := List.any_eq_true.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h0).1).1).1
      obtain ⟨_, _, _, rfl⟩ := entry_holder hy0
      simp only [List.mem_singleton] at hl
      subst hl
      have has : Joins.Has (fun l => Joins.Resolved l ∧ locHolds tc val store act l ts held.base = true)
          (Holder.atHeader 0 rb _).targets :=
        ⟨_, hmem, fun _ hs => by simp [Loc.known] at hs, by simpa [← hx] using hloc⟩
      obtain ⟨l', hl', _, hh⟩ := hret.1 (Joins.stable_holds tc val store act ts held.base) has
      exact List.any_eq_true.mpr ⟨l', hl', hh⟩
    · cases h0
  · cases h0

/-- A callee's first node can itself be a loop head. Its state keeps each
valid holder's entering target, with unchanged binding liveness. -/
private theorem Realized.Reached.atEntry {fn : Nat} {b : Body Ty} {frames : List (Frame P)}
    (h : R.Reached m) (hn : R.nodeOf f.point = some (fn, 0)) (hb : R.prog[fn]? = some b)
    (hj : 0 < b.nodes.length)
    (hf : frameAgrees R.tc (R.val m' f) m'.store m'.trace (R.rootTy frames m'.store) b f.act
      [] [] (entryState b) = true) : R.FrameAgreesAt m' frames f [] [] := by
  obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
  have ha := Realized.stateAt_of (R := R) hb (pass.atNode hj).before
  have ht := Joins.entry_transfer hj (Realized.ins_of_stateAt hb ha)
  have hg := Joins.entry_good (allow := fun _ => True) b (fun _ => trivial)
  exact ⟨fn, 0, b, _, hn, hb, ha, ht.agrees hg (entry_carried ht hf) hf⟩

/-- Read both halves of realization at the body and input state
already identified by the running frame. -/
private theorem Realized.StepFrom.realizedNode {fn j : Nat} {b : Body Ty} {a : AState Ty}
    {ctl : Control P} (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs ctl) (hfn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    ∃ node, b.nodes[j]? = some node ∧
      nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true ∧
      controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
        node.evs store f.act ctl = true ∧
      stepLeaves (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) m.store f.act
        (rowStoreBefore R.code m st f) a node store evs ctl = true := by
  obtain ⟨c, a', node, hat, hacts, hleaves⟩ := stepRealizes_ok (h.realizesRow hp hm hs hr hfn)
  obtain ⟨b', hb', hin, hn, rfl⟩ := nodeAt?_some hat
  have heq := Option.some.inj (hb'.symm.trans hb)
  subst b'
  have heq := Option.some.inj (Option.some.inj (hin.symm.trans (Realized.ins_of_stateAt hb ha)))
  subst a'
  simp only [stepActs, Bool.and_eq_true] at hacts
  exact ⟨node, hn, nodeFormed_of_programFormed h.1.1.2.1 hat, hacts.2, hleaves⟩

/-- The resume edge allows the same pending result as the row. Keep the
edge's source state, since the resume node can be a loop head, whose
state a loop's later arrivals also give. -/
private theorem Realized.StepFrom.resumeAlong {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} {e : Ev Ty} (h : R.StepFrom m s st m')
    (hrow : RowEventsAgreeShared)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hnt : node.transfers = false) (he : node.evs.getLast? = some e)
    (ha : R.stateAt fn j = some a)
    (hag : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store)
      b f.act [] [] a = true) (hed : k ∈ node.succ ∨ node.back = some k) :
    let c := ctxAt R.tc (R.pr fn) b j
    let o := (evStep c (stateBeforeLast c a node.evs) e).1
    ∃ u, R.outAt fn j = some o ∧ R.stateAt fn k = some u ∧
      Joins.Transfer k (o.atHeader k (reboundAt b k)) u ∧
      frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
        (R.rootTy st.frames store) b f.act dests [] o = true := by
  intro c o
  obtain ⟨u, ho, hu, tr⟩ := h.1.edgeStates hb hn ha he hed
  have row := hrow C P Ty R m s st f fn j b node a o store evs (.call entry args dests resume)
    h.1 (h.running hp hm hs) hfn hb hn hnt ha ho hag
    (Realized.shares_of_running h.2.2.2.2 (h.running hp hm hs) hfn hb ha) hr
  simp only [Control.pendingDest, Control.releasedPlaces] at row
  refine ⟨u, ho, hu, tr, ?_⟩
  rw [h.strandId]
  exact row

/-- At the resume edge, before installing the arguments, the caller's
state after the row already agrees except at the result destination. The
valuation is that of the calling frame before the step. -/
theorem Realized.StepFrom.callResume (h : R.StepFrom m s st m')
    (hrow : RowEventsAgreeShared)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    ∃ fn j b node a k u fa e ws,
      R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      R.stateAt fn j = some a ∧ R.nodeOf resume = some (fn, k) ∧
      (k ∈ node.succ ∨ node.back = some k) ∧ R.stateAt fn k = some u ∧
      R.nodeOf entry = some (fa, 0) ∧ node.evs.getLast? = some e ∧ e.callee = some (fa, ws) ∧
      args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [] ∧
      callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a
        node.evs evs (.call entry args dests resume) = true ∧
      (let c := ctxAt R.tc (R.pr fn) b j
       let o := (evStep c (stateBeforeLast c a node.evs) e).1
       R.outAt fn j = some o ∧ Joins.Transfer k (o.atHeader k (reboundAt b k)) u ∧
         frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
           (R.rootTy st.frames store) b f.act dests [] o = true) := by
  obtain ⟨fn, j, b, a, hfn, hb, ha, hag⟩ := (h.beforeRow hp hm hs).1
  obtain ⟨node, hn, hformed, hc, hl⟩ := h.realizedNode hp hm hs hr hfn hb ha
  obtain ⟨k, fa, e, ws, hk, hed, hentry, he, hcall, hnames⟩ :=
    callEdge (R := R) (m := m) (f := f) hn hc
  have hnt := call_not_transfer hformed he hcall
  obtain ⟨u, ho, hu, tr, out⟩ := h.resumeAlong hrow hp hm hs hr hfn hb hn hnt he ha hag hed
  exact ⟨fn, j, b, node, a, k, u, fa, e, ws, hfn, hb, hn, ha, hk, hed, hu,
    hentry, he, hcall, hnames, (stepLeaves_parts hl).callArgsMatch, ⟨ho, tr, out⟩⟩

/-- Read the shared event check at the call. The state used by the
comparison must be the one after the preceding events of this node. -/
private theorem atLastEvent {fn j : Nat} {b : Body Ty} {node : Node Ty}
    {a : AState Ty} {e : Ev Ty}
    {ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool}
    (hg : programEvsAll R.tc R.pr R.prog ok = true) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e) :
    let c := ctxAt R.tc (R.pr fn) b j
    ok fn b c (stateBeforeLast c a node.evs) e = true := by
  let c := ctxAt R.tc (R.pr fn) b j
  let step := fun (z : Bool × AState Ty) (d : Ev Ty) =>
    (z.1 && ok fn b c z.2 d, (evStep c z.2 d).1)
  have state (ds : List (Ev Ty)) (z : Bool × AState Ty) :
      (ds.foldl step z).2 = ds.foldl (fun s d => (evStep c s d).1) z.2 := by
    induction ds generalizing z with
    | nil => rfl
    | cons d ds ih => exact ih (step z d)
  unfold programEvsAll at hg
  have hf := List.all_eq_true.mp hg fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb] at hf
  have hj := List.all_eq_true.mp hf j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  simp only [Realized.ins_of_stateAt hb ha, hn, Option.bind_some, id] at hj
  change (node.evs.foldl step (true, a)).1 = true at hj
  rw [split_last he, List.foldl_append, List.foldl_cons, List.foldl_nil] at hj
  have ht := (Bool.and_eq_true_iff.mp hj).2
  change ok fn b c (node.evs.dropLast.foldl step (true, a)).2 e = true at ht
  rw [state] at ht
  exact ht

private theorem Realized.Reached.comparedRows (h : R.Reached m)
    {fn j fa : Nat} {b cb : Body Ty} {node : Node Ty} {a : AState Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)} {written : List (Arg Ty)} {off : Nat}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e) (hcb : R.prog[fa]? = some cb)
    (hrow : e.calledRow R.prog = some (substRow cb written off, ws)) :
    let c := ctxAt R.tc (R.pr fn) b j
    (∀ d ∈ cb.row, ∃ t, (d.path.param, t, BindMode.ref) ∈ cb.params) ∧
      ComparedRows c (stateBeforeLast c a node.evs) cb written off := by
  obtain ⟨_, hform, _, _, _, _, _, hcomp, _⟩ := h.1
  constructor
  · have hparams : rowsOnRefParams R.prog = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hform).2).1
    intro d hd
    exact rowParameter hparams (List.mem_of_getElem? hcb) hd
  · unfold refArgsApart at hcomp
    have hall := atLastEvent (R := R) hcomp hb hn ha he
    simp only [hrow] at hall
    intro i p j' k q hi hj hne l hl r hr
    have hw := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hall).2 (i, .writes, p) hi
    simp only [show (RowCat.writes != .writes) = false from rfl, Bool.false_or] at hw
    have hp := List.all_eq_true.mp hw (j', k, q) hj
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hp
    have hd := List.all_eq_true.mp (List.all_eq_true.mp hp l hl) r hr
    simpa [overlapsLoc] using hd

private theorem Realized.Reached.comparedArguments (h : R.Reached m)
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a) :
    nodeArgsApart (ctxAt R.tc (R.pr fn) b j) a node.evs = true := by
  have hg := h.1.2.2.1
  unfold programArgsApart at hg
  have hf := List.all_eq_true.mp hg fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb] at hf
  have hj := List.all_eq_true.mp hf j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  simpa only [ctxAt, Realized.ins_of_stateAt hb ha, hn, Option.bind_some, id] using hj

/-- When a call passes a reference rooted at its own result binding,
the previous value has to fit even though the result has yet to arrive.
The argument comparison preserves occupancy, and the result-landing
rule makes the live binding primitive, so `pendingFit` checks its shape.
This applies to a reference passed through a holder too. -/
private theorem callResultArgumentFit (d : RowContext C P Ty)
    {fa : Nat} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)} {name : String}
    {t : Ty} {p : RPlace Ty} {l : Loc Ty}
    (last : d.node.evs.getLast? = some (.call fa actuals writes (some name) false))
    (pending : Place.binding d.f.act name ∈ d.ctl.pendingDest)
    (decl : d.b.decl? name = some (t, .own))
    (live : name ∈ (stateBeforeLast d.context d.input d.node.evs).live)
    (passed : Arg.ref p ∈ actuals)
    (loc : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (root : l.root = .binding name) :
    holdsFitExcept d.R.tc d.store t (Place.binding d.f.act name) [] = true := by
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  obtain ⟨pairs, empty⟩ := lastCallChecks formed apart last (fn := fa) (ws := writes) rfl
  have notTaken := notMoved pairs empty passed loc root
  have tail := call_no_tail formed last (fa := fa) (ws := writes) rfl
  have present := Occupancy.present_at_call d (split_last last) tail live notTaken
  have land : resultsLandDead d.R.tc d.R.pr d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).1).2
  unfold resultsLandDead at land
  have site := atLastEvent (R := d.R) land d.body d.atNode d.state last
  have alive := List.contains_iff_mem.mpr live
  have prim : d.R.tc.primitive t = true := by
    change name ∈ (stateBeforeLast (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.input d.node.evs).live at live
    simpa [live, decl] using site
  have checked := (stepLeaves_parts d.toRowRun.stepChecks.2).pendingFit
  have hd : d.context.body.decl? name = some (t, .own) := decl
  have hp : d.context.tc.primitive t = true := prim
  simp only [pendingFit, last, alive, Bool.not_true, Bool.false_or, hd, Option.any, hp,
    List.all_eq_true] at checked
  have fit := checked _ pending
  cases hg : d.store.get? (Place.binding d.f.act name) with
  | none => simp [Store.holds, hg] at present
  | some x =>
    cases x with
    | ref | range => simp [hg] at fit
    | owned v =>
      rw [hg] at fit
      simpa [holdsFitExcept, exemptUnder, hg, fitsTyExcept, fitsTy] using
        (show fitsTy d.R.tc t v = true from fit)

private theorem Realized.Reached.attributedWrites (h : R.Reached m)
    {fn j : Nat} {b cb : Body Ty} {node : Node Ty} {a : AState Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)} {written : List (Arg Ty)} {off : Nat}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e)
    (hrow : e.calledRow R.prog = some (substRow cb written off, ws)) :
    let c := ctxAt R.tc (R.pr fn) b j
    AttributedWrites c (stateBeforeLast c a node.evs) cb written off ws := by
  obtain ⟨_, _, _, _, _, hc, hw, _⟩ := h.1
  unfold rowsCover at hc
  have hall := atLastEvent (R := R) (Bool.and_eq_true_iff.mp hc).2 hb hn ha he
  have cover := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hall).1).2
  have body := List.all_eq_true.mp hw b (List.mem_of_getElem? hb)
  have events := List.all_eq_true.mp body node (List.mem_of_getElem? hn)
  have paths := List.all_eq_true.mp events e (Ev.mem_of_getLast? he)
  simp only [hrow] at cover paths
  intro c i p hp
  refine ⟨?_, fun l hl => ?_⟩
  · have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp paths).2
    refine List.contains_iff_mem.mp (hm p ?_)
    exact List.mem_filterMap.mpr ⟨(i, .writes, p), hp, by simp⟩
  · have hu := List.all_eq_true.mp cover (i, .writes, p) hp
    exact List.all_eq_true.mp hu l hl

/-- The caller's structural entries cover each structural substituted write
(`structuralWritesCovered`). -/
private theorem Realized.Reached.attributedStructural (h : R.Reached m)
    {fn j : Nat} {b cb : Body Ty} {node : Node Ty} {a : AState Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)} {written : List (Arg Ty)} {off : Nat}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e)
    (hrow : e.calledRow R.prog = some (substRow cb written off, ws)) :
    let c := ctxAt R.tc (R.pr fn) b j
    ∀ i p, (i, RowCat.writes, p) ∈ substRow cb written off → b.structural R.tc p = true →
      ∀ l ∈ resolve (stateBeforeLast c a node.evs) p,
        underRow R.tc c.proves (b.structuralRow R.tc).row true l = true := by
  obtain ⟨_, _, _, _, _, hc, _⟩ := h.1
  unfold rowsCover at hc
  have parts := (Bool.and_eq_true_iff.mp hc).1
  unfold structuralWritesCovered at parts
  have hall := atLastEvent (R := R) parts hb hn ha he
  have cover := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hall).1).2
  simp only [hrow] at cover
  intro c i p hp structural l hl
  have hu := List.all_eq_true.mp cover (i, .writes, p) hp
  have write : (RowCat.writes != .writes) = false := by decide
  simp only [write, structural, Bool.not_true, Bool.false_or] at hu
  exact List.all_eq_true.mp hu l hl

/-- A write is covered where the waiting activation's entries cover each one
outside it. -/
private theorem coverHeld_outside {act : ActId} {ws : List Place} {q : Place}
    (h : OutsideActivation act q ∨ (∃ c, q.root = .constant c) → ∃ p ∈ ws, p.covers q = true) :
    coverHeld act ws q = true := by
  unfold coverHeld
  cases eq : q.root with
  | binding a x =>
    by_cases hx : a = act
    · simp [hx]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr (h (.inl ⟨a, x, eq, hx⟩))))
  | constant c => exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr (h (.inr ⟨c, eq⟩))))
  | _ => rfl

/-- The actual node and resume edge witness the call link. The caller's
write entries and valid holders are read in the row's store. Only the
callee's entry targets need the new bindings. -/
private theorem waitsAtCall {fn j k fa : Nat} {b cb : Body Ty} {node : Node Ty}
    {u : AState Ty} {e : Ev Ty} {ws : List (RPlace Ty)}
    {act fresh : ActId} {args : List (String × Held)} {dests : List Place}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k) (hu : R.stateAt fn k = some u)
    (he : node.evs.getLast? = some e) (hcall : e.callee = some (fa, ws))
    (hcb : R.prog[fa]? = some cb) (ha : act.2 < fresh.2)
    (ready : noPreparedRefs store act = true)
    (sep : (writeEntryPlaces (bindArgs store fresh args) cb fresh).all
      (apartFromDest (protectedDest R.tc b act dests)) = true)
    (hcov : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      OutsideActivation act q ∨ (∃ c, q.root = .constant c) →
        ∃ p ∈ writeEntryPlaces store b act, p.covers q = true)
    (hstr : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
      OutsideActivation act q ∨ (∃ c, q.root = .constant c) →
        ∃ p ∈ writeEntryPlaces store (b.structuralRow R.tc) act, p.covers q = true)
    (hprot : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
      ∀ z ∈ u.holders, z.invalid = none → ∀ w, store.root? (.binding act z.name) = some w →
        (∀ p ∈ w.targets.getD [], machineRel.properPrefix q p = false) ∧
        (∀ p, w.base = some p → q.covers p = false))
    (hlive : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      ∀ x, q.root = .binding act x → x ∈ u.live) :
    waitsHeld R.tc R.prog R.pr (bindArgs store fresh args) fn k act fa fresh dests = true := by
  have view := BelowView.bind store fresh args
  simp only [waitsHeld, hb, hcb, Realized.ins_of_stateAt hb hu, Option.bind_some, id,
    waitingRefs, view.writes ha, view.binding ha, Bool.and_eq_true]
  refine ⟨⟨List.any_eq_true.mpr ?_, view.prepared ha ready⟩,
    List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · refine ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1, ?_⟩
    have edge : (node.succ.contains k || node.back == some k) = true := by simpa using hed
    simp only [hn, edge, Bool.true_and, he]
    cases e with
    | call callee actuals writes dest tail =>
      cases tail with
      | true => cases hcall
      | false => exact beq_iff_eq.mpr (Prod.mk.inj (Option.some.inj hcall)).1
    | update => exact beq_iff_eq.mpr (Prod.mk.inj (Option.some.inj hcall)).1
    | _ => cases hcall
  · intro q hq
    simp only [WaitingView.allows, liveHeld, Bool.and_eq_true]
    refine ⟨⟨coverHeld_outside (hcov q hq), ?_⟩, List.all_eq_true.mp sep q hq⟩
    cases eq : q.root with
    | binding a x =>
      by_cases hx : a = act
      · subst a
        simp [hlive q hq x eq]
      · simp [hx]
    | _ => rfl
  · intro q hq
    simp only [WaitingView.allowsStructural, protectHeld, Bool.and_eq_true]
    refine ⟨coverHeld_outside (hstr q hq), ?_⟩
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨z, hz, hx⟩ := List.mem_filterMap.mp hw
    cases hi : z.invalid with
    | some => simp [hi] at hx
    | none =>
      have found : store.root? (.binding act z.name) = some w := by simpa [hi] using hx
      obtain ⟨ht, hbase⟩ := hprot q hq z hz hi w found
      refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun p hp => by simp [ht p hp]), ?_⟩
      cases hbp : w.base with
      | none => rfl
      | some p => simp [hbase p hbp]

/-- An ordinary result goes to a whole owned binding. An entry write
rooted there would make that binding live before the call, so the
result-landing check permits it only for a primitive. For an update use
the comparison at this push, even at a shared resume point. -/
private theorem Realized.StepFrom.callDestination {fn j fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a : AState Ty} {e : Ev Ty} {ws : List (RPlace Ty)} {fresh : ActId}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e) (hc : e.callee = some (fa, ws))
    (hcb : R.prog[fa]? = some cb) (hen : R.nodeOf entry = some (fa, 0))
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true)
    (updates : ∀ u : UpdatePush R,
      (writeEntryPlaces u.after.store u.body u.callee.act).all (apartFromDest [u.dest]) = true)
    (bound : m'.store = bindArgs store fresh args)
    (pushed : ∃ x, m'.strand? s = some x ∧ x.frames =
      { point := entry, act := fresh, dests, origin := f.origin } :: { f with point := resume } :: fs)
    (live : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      ∀ name, q.root = .binding f.act name →
        name ∈ (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs).live) :
    (writeEntryPlaces (bindArgs store fresh args) cb fresh).all
      (apartFromDest (protectedDest R.tc b f.act dests)) = true := by
  unfold controlMatches at ctrl
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = z at ctrl
  obtain ⟨rels, ends⟩ := z
  cases e with
  | call i actuals writes name tail =>
    cases tail with
    | true => cases hc
    | false =>
      have eq : i = fa := (Prod.mk.inj (Option.some.inj hc)).1
      subst i
      simp only [he, Bool.and_eq_true] at ctrl
      have hd := beq_iff_eq.mp ctrl.2.1.2
      cases name with
      | none =>
        simp only [Option.map_none, Option.toList_none] at hd
        subst hd
        exact List.all_eq_true.mpr fun _ _ => rfl
      | some name =>
        simp only [Option.map_some, Option.toList_some] at hd
        subst hd
        have typed := typed_last_event h.1.1.2.2.2.1 hb hn he
        obtain ⟨t, decl⟩ : ∃ t, b.decl? name = some (t, .own) := by
          cases de : b.decl? name with
          | none => simp [evTyped, hcb, de] at typed
          | some pair =>
            obtain ⟨ty, mode⟩ := pair
            cases mode with
            | ref => simp [evTyped, hcb, de] at typed
            | own => exact ⟨ty, rfl⟩
        have land : resultsLandDead R.tc R.pr R.prog = true :=
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1.1.2.1).1).2
        unfold resultsLandDead at land
        have site := atLastEvent (R := R) land hb hn ha he
        cases prim : R.tc.primitive t with
        | true =>
          refine List.all_eq_true.mpr fun q _ => ?_
          simp [protectedDest, Place.binding, decl, prim, apartFromDest]
        | false =>
          refine List.all_eq_true.mpr fun q hq => ?_
          have ne : q.root ≠ .binding f.act name := by
            intro root
            have held := live q hq name root
            simp [decl, prim, held] at site
          simp [protectedDest, Place.binding, decl, prim, apartFromDest, Place.overlaps,
            Place.covers, ne, Ne.symm ne]
  | update target i actuals writes =>
    have eq : i = fa := (Prod.mk.inj (Option.some.inj hc)).1
    subst i
    simp only [he, Bool.and_eq_true] at ctrl
    have hq := ctrl.2.2
    obtain ⟨d, rfl⟩ : ∃ d, dests = [d] := by
      rcases dests with _ | ⟨d, _ | ⟨_, _⟩⟩
      · simp at hq
      · exact ⟨d, rfl⟩
      · simp at hq
    have lookup : nodeAt? R.tc R.prog R.pr fn j =
        some (ctxAt R.tc (R.pr fn) b j, a, node) := by
      simp [nodeAt?, hb, Realized.ins_of_stateAt hb ha, hn, ctxAt]
    let push : UpdatePush R :=
      ⟨m, m', s, st, f, fs, store, evs,
        { point := entry, act := fresh, dests := [d], origin := f.origin },
        args, d, resume, fn, j, fa, ctxAt R.tc (R.pr fn) b j, a, node, cb, target,
        actuals, writes, h, hp, hm, hs, hfn, lookup, he, hr, hen, hcb, pushed, rfl⟩
    have sep : (writeEntryPlaces m'.store cb fresh).all (apartFromDest [d]) = true :=
      updates push
    rw [bound] at sep
    refine List.all_eq_true.mpr fun q hq => ?_
    have one := List.all_eq_true.mp sep q hq
    unfold apartFromDest at one
    unfold apartFromDest protectedDest
    exact List.all_eq_true.mpr fun x hx => List.all_eq_true.mp one x (List.mem_filter.mp hx).1
  | _ => cases hc

/-- In the state before a node's last event, every location of a valid
holder rooted at a local binding names a binding the state holds live: the
settled pass gives it on entry to the node (`LiveTargets.pass_live`, #1013),
and every event before the last keeps it (`LiveTargets.TargetsLive.events`). -/
private theorem Realized.StepFrom.targetsBeforeLast (h : R.StepFrom m s st m') {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) :
    LiveTargets.TargetsLive (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) := by
  obtain ⟨hacc, hform, _, htyped, _⟩ := h.1.1
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hn
  obtain ⟨ex, hp⟩ := Joins.final_pass hacc hform hb
  have ins := Realized.ins_of_stateAt hb ha
  have eqi := Option.some.inj (Option.some.inj ((hp.atNode hj).before.symm.trans ins))
  have hNF : LiveTargets.NodesFormed R.tc (R.pr fn) R.prog fn b := by
    intro k hk e he
    obtain ⟨nd, hnd⟩ : ∃ nd, b.nodes[k]? = some nd := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [hnd, Option.getD_some] at he
    have hfk := Creation.formed_at hform hb (hp.atNode hk).before hnd
    have hty := callsTyped_at htyped hb (List.mem_of_getElem? hnd) he
    simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at hfk
    exact ⟨hfk.1.2 e he, hfk.1.1.1.1.1.2 e he, hty.1⟩
  have htl := (LiveTargets.pass_live hp hform hb hNF j hj).1
  rw [eqi] at htl
  have hev : ∀ e ∈ node.evs.dropLast, LiveTargets.EvFormed (ctxAt R.tc (R.pr fn) b j) R.prog fn e := by
    intro e he
    have hall := hNF j hj e
    rw [hn, Option.getD_some] at hall
    exact hall (List.dropLast_subset _ he)
  exact htl.events (ctxAt R.tc (R.pr fn) b j) node.evs.dropLast hev

private theorem Realized.StepFrom.liveBeforeLast (h : R.StepFrom m s st m') {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) :
    ∀ g ∈ (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs).holders, g.invalid = none →
      ∀ r ∈ g.targets, ∀ name, r.root = .binding name →
        name ∈ (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs).live :=
  fun g hg hv r hr name hroot => h.targetsBeforeLast hb hn ha g hg hv r hr name hroot

theorem noteClaims_ended : ∀ (accs : List Access) (n : Machine P),
    (n.noteClaims accs).ended = n.ended
  | [], _ => rfl
  | a :: as, n => by
    have ih := noteClaims_ended as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem emit_ended (n : Machine P) (x : StrandId) (ks : List EvKind) :
    (n.emit x ks).ended = n.ended := by
  unfold Machine.emit
  split <;> rfl

/-- A call's step leaves the machine running. -/
private theorem Realized.StepFrom.callEnded (h : R.StepFrom m s st m') (hp : st.pending = [])
    (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) : m'.ended = none := by
  have hend := (h.running hp hm hs).2.1
  have row : (m.afterRow st.id store evs).ended = m.ended := by
    unfold Machine.afterRow
    rw [noteClaims_ended, emit_ended]
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  simp only [applyControl] at hc
  cases hc
  simp only [commit, Machine.setStrand, Machine.setCounts, emit_ended, row, hend]

private def Realized.StepFrom.callContext (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j fa : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty} {e : Ev Ty}
    {ws : List (RPlace Ty)}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (ho : R.outAt fn j = some (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) e).1)
    (he : node.evs.getLast? = some e) (hc : e.callee = some (fa, ws)) : RowContext C P Ty := by
  have ordinary : node.transfers = false := by
    obtain ⟨node', hn', formed, _, _⟩ := h.realizedNode hp hm hs hr hfn hb ha
    have nodeEq := Option.some.inj (hn'.symm.trans hn)
    subst node'
    exact call_not_transfer formed he hc
  have entryAgrees :
      frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true := by
    obtain ⟨fn', j', b', a', hfn', hb', ha', ag⟩ := (h.beforeRow hp hm hs).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hfn'.symm.trans hfn))
    have eb := Option.some.inj (hb'.symm.trans hb)
    subst b'
    have ea := Option.some.inj (ha'.symm.trans ha)
    subst a'
    exact ag
  exact
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _, store, events := evs,
      ctl := .call entry args dests resume, reached := h.1, running := h.running hp hm hs,
      point := hfn, body := hb, atNode := hn, ordinary, state := ha,
      out := ho, result := hr, agrees := entryAgrees,
      shared := Realized.shares_of_running h.2.2.2.2 (h.running hp hm hs) hfn hb ha }

section

variable {d : RowContext C P Ty} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
  {before now : Store} {prior : List RowEvent} {cb : Body Ty}

/-- An ordinary consumption after target evaluation can be identified
with the source move. Preserve its name for the argument comparison. -/
private theorem CheckedCall.writtenMove
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (x : RowAccess d.toRowRun)
    (lo : argumentStart d.context (d.captures d.node.evs.dropLast) e ≤
      (RowEvent.accesses x.prior).length) :
    x.before = x.after ∨ ∃ name,
      Arg.own (.use (wholeOf name) .move) ∈ callActuals e ∧
      ownRoot d.context (wholeOf name) = some name ∧
      x.access.place = Place.binding d.f.act name ∧
      x.before.put x.access.place none = some x.after := by
  have start := (CallAccess.bounds (r := d.toRowRun) (split_last last) callee 0).1
  rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee x (Nat.le_trans start lo) with
    read | ⟨index, _⟩ | ⟨p, member, _, take⟩
  · exact .inl read
  · omega
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  have empty := (lastCallChecks formed apart last callee).2
  obtain ⟨t, ty, _⟩ := take.typed
  obtain ⟨name, own, rfl⟩ := h.movedBinding empty member ty
  exact .inr ⟨name, member, own, take.binding, take.put⟩

/-- Reads and the whole-binding moves of written arguments preserve
any root that the static argument check kept out of those moves. -/
private theorem CheckedCall.writtenRoot
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (snapshot : d.snapshot (argumentStart d.context (d.captures d.node.evs.dropLast) e) = some now)
    (root : Root) (avoid : ∀ name, Arg.own (.use (wholeOf name) .move) ∈ callActuals e →
      ownRoot d.context (wholeOf name) = some name → root ≠ .binding d.f.act name) :
    d.store.root? root = now.root? root := by
  obtain ⟨_, limit⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee 0
  obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
  have interval : CallReplay.Interval d (argumentStart d.context (d.captures d.node.evs.dropLast) e)
      (RowEvent.accesses d.events).length now d.store :=
    ⟨snapshot, path.storeBefore, Nat.le_trans (Nat.le_add_right _ _) limit, Nat.le_refl _⟩
  apply interval.forward (fun u => u.root? root = now.root? root) rfl
  intro x lo _ old
  rcases h.writtenMove (d := d) last callee x lo with read | ⟨name, member, own, atRoot, put⟩
  · exact read ▸ old
  rw [atRoot] at put
  have eq : x.before.setRoot (.binding d.f.act name) none = x.after := Option.some.inj put
  rw [← eq, Store.root?_setRoot_other _ _ (avoid name member own)]
  exact old

/-- For an update, the target's root is unchanged from immediately
after the read or take until the call. The selection at the event
boundary determines which of a holder's possible roots to use. -/
private theorem CheckedCall.updateRoot {p : RPlace Ty} {actuals : List (Arg Ty)}
    {l : Loc Ty} {G : TargetMap} {sel : Sel} {dest : Place}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args actuals 1)
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (snapshot : d.snapshot (argumentStart d.context (d.captures d.node.evs.dropLast)
      (.update p fa actuals ws)) = some now)
    (member : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (chosen : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l sel)
    (target : dest ∈ sel.places) (held : heldWellFormed before d.f.act = true) :
    d.store.root? dest.root = now.root? dest.root := by
  have callee : (Ev.update p fa actuals ws).callee = some (fa, ws) := rfl
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  have pairs := (lastCallChecks formed apart last callee).1
  refine CheckedCall.writtenRoot (d := d) (e := .update p fa actuals ws) h last callee snapshot dest.root ?_
  intro name move _ localRoot
  have root := localSelectionRoot chosen.resolved chosen.holds target
    (Bool.and_eq_true_iff.mp held).1 localRoot
  have disjoint := updateMoveApart (c := d.context) pairs (q := wholeOf name) move
    _ List.mem_cons_self l member
  exact wholeOverlaps (c := d.context) root disjoint

/-- A begin is its node's only event, so a node that ends in a call or an
update begins no atomic statement. -/
private theorem callBeginsNothing (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws)) :
    d.node.beginsAtomic = false := by
  cases begins : d.node.beginsAtomic with
  | false => rfl
  | true =>
    unfold Node.beginsAtomic at begins
    obtain ⟨ev, mem, is⟩ := List.any_eq_true.mp begins
    cases ev with
    | atomicBegin x p g =>
      rw [d.toRowRun.atomic_only mem] at last
      have eq : Ev.atomicBegin x p g = e := Option.some.inj last
      rw [← eq] at callee
      cases callee
    | _ => cases is

/-- The roots keep their types through such a node's row. -/
private theorem spanTypes {i j : Nat} {s u : Store} (noBegin : d.node.beginsAtomic = false)
    (span : CallReplay.Interval d i j s u) :
    d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames s :=
  span.forward (fun t => d.R.rootTy d.st.frames t = d.R.rootTy d.st.frames s) rfl
    fun x _ _ before => (RowShares.access_types d noBegin x).trans before

/-- A reference still held at the call was present before the last
event. Neither reading the first operand nor clearing an owned value
can install a new reference. -/
private theorem RowContext.holderBefore {root : Root} {y : Sel}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (after : (d.store.root? root).bind Held.sel? = some y) :
    (before.root? root).bind Held.sel? = some y := by
  have span : CallReplay.Interval d (d.captures d.node.evs.dropLast).accesses
      (RowEvent.accesses d.events).length before d.store := by
    obtain ⟨start, stop⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee 0
    obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
    exact ⟨(d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1, path.storeBefore,
      Nat.le_trans start (Nat.le_trans (Nat.le_add_right _ _) stop), Nat.le_refl _⟩
  exact span.holder (by
      intro a lo _
      rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee a lo with
        read | ⟨_, _, _, _, _, _, _, _, _, take⟩ | ⟨_, _, _, take⟩
      · exact .inl read
      · exact .inr take.put
      · exact .inr take.put) after

/-- The stores before the event, immediately after its first operand
and at the call. The record identifies the old value in the first
store. The written arguments leave the affected root alone. -/
private structure UpdateRead (tc : TypeCells Ty) (rt : Root → Option Ty)
    (s t u : Store) (dest : Place) (ty : Ty) (old : Owned) (take : Bool) : Prop where
  read : s.get? dest = some (.owned old)
  first : (take = true ∧ s.put dest none = some t ∧ RowEdit.addressTy tc s rt dest = some ty) ∨
    (take = false ∧ t = s)
  same : u.root? dest.root = t.root? dest.root

/-- The access record types a take in the store before the clear.
For a copy use the exact path and tags checked at the call. The
descriptor for the slot test is the one before the first operand. -/
private theorem UpdateRead.positions {tc : TypeCells Ty} {rt : Root → Option Ty}
    {s t u : Store} {dest : Place} {ty : Ty} {old : Owned} {take : Bool}
    (h : UpdateRead tc rt s t u dest ty old take)
    (copy : u.root? dest.root = s.root? dest.root → u.get? dest = some (.owned old) →
      typedAt tc u rt ty dest = true)
    (slot : slotFilled tc s rt dest = true) :
    pendingPosition tc t rt ty dest = true ∧ pendingPosition tc u rt ty dest = true := by
  have position := (CallFill.position_root (tc := tc) (rt := rt) (t := ty) h.same).2
  suffices ready : pendingPosition tc t rt ty dest = true from ⟨ready, position.trans ready⟩
  rcases h.first with ⟨_, put, addr⟩ | ⟨_, rfl⟩
  · have change : RowKept.Edit s t dest := .inr ⟨none, put⟩
    have typed := change.typed (RowKept.protect (fun _ => Nat.le_refl _))
      (EntriesTyped.typed_of_address addr ⟨_, h.read⟩)
    exact Bool.and_eq_true_iff.mpr ⟨typed, (CallFill.slot_eq change).trans slot⟩
  · have typed := copy h.same ((StateProof.get?_of_same_root dest h.same).trans h.read)
    rw [CallFill.typed_root h.same] at typed
    exact Bool.and_eq_true_iff.mpr ⟨typed, slot⟩

private theorem CheckedCall.updateRead {p : RPlace Ty} {actuals : List (Arg Ty)}
    {dest : Place} {old : Owned} {ty : Ty} {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args actuals 1)
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (held : heldWellFormed before d.f.act = true)
    (ready : FirstEvent.Ready d.context (stateBeforeLast d.context d.input d.node.evs) p)
    (type : d.b.placeTy d.R.tc p = some ty)
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true) :
    ∃ t, d.snapshot (argumentStart d.context (d.captures d.node.evs.dropLast)
      (.update p fa actuals ws)) = some t ∧
      UpdateRead d.R.tc (d.R.rootTy d.st.frames before) before t d.store dest ty old
        (targetConsumed d.context p) := by
  obtain ⟨l, hl, sel, mem, chosen⟩ := CallAccess.selectedTarget (d := d)
    (split_last last) cut good shared ready pending selected matched
  obtain ⟨_, t, _, _, atT, first⟩ := CallAccess.target (r := d.toRowRun)
    (split_last last) cut pending selected matched
  have same := h.updateRoot (d := d) last atT hl chosen mem held
  refine ⟨t, atT, ?_⟩
  rcases first with ⟨take, get, put, a, declared, addr⟩ | ⟨copy, eq, get⟩
  · have eq := Option.some.inj (declared.symm.trans type)
    subst a
    exact ⟨get, .inl ⟨take, put, addr⟩, same⟩
  · have read := (StateProof.get?_of_same_root dest same).symm.trans get
    exact ⟨eq ▸ read, .inr ⟨copy, eq⟩, same⟩

omit [Code C P] in
/-- Only the path to the copied value needs to survive the other
argument moves. At a range, use its saved elements in order. -/
private theorem CopyAt.of_qualified {tc : TypeCells Ty} {rt : Root → Option Ty}
    {dest : Place} {old : Owned} {ty : Ty} {x : Sel}
    (typed : RowEdit.selectionTyped tc before rt ty x = true)
    (same : now.root? dest.root = before.root? dest.root)
    (read : now.get? dest = some (.owned old)) : CopyAt tc now rt dest ty x := by
  have one {q : Place} {a : Ty} (addr : RowEdit.addressTy tc before rt q = some a)
      (under : q.covers dest = true) : typedAt tc now rt a q = true := by
    have keep : now.root? q.root = before.root? q.root := by
      rw [← (ov_covers_iff.mp under).1]
      exact same
    have addr' := (CallFill.position_root (tc := tc) (rt := rt) (t := a) (d := q) keep).1.trans addr
    obtain ⟨v, get, _⟩ := copiedParent (q := q) (path := []) read
      (by simpa [Place.below] using under)
    exact EntriesTyped.typed_of_address addr' ⟨_, get⟩
  cases x with
  | one q => exact one (beq_iff_eq.mp typed)
  | elems base es =>
    obtain ⟨_, a, _, _, he, _, elems⟩ := RowEdit.range_types typed
    intro q mem under u el
    obtain rfl := Option.some.inj ((rangeElem_eq he).symm.trans el)
    exact one (elems q mem) under

omit [Code C P] in
private theorem CopyAt.of_entry {tc : TypeCells Ty} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {name : String} {t : Ty} {sel : Sel} {dest : Place}
    (entries : entriesTyped tc store rt b act = true)
    (param : (name, t, BindMode.ref) ∈ b.params) (hit : b.inRow name = true)
    (root : rootSel store act (.refParam name) = some sel) :
    CopyAt tc store rt dest t sel ∧ ∀ b es, sel = .elems b es → (tc.elem t).isSome = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp param
  have ok := List.all_eq_true.mp entries i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  simp only [hi, hit, Bool.not_true, Bool.false_or, Bool.and_eq_true] at ok
  have typed := ok.1
  cases get : store.root? (.binding act (entryName name)) with
  | none => simp [rootSel, get] at root
  | some v =>
    cases v with
    | owned => simp [rootSel, get] at root
    | ref q =>
      simp [rootSel, get] at root
      subst sel
      exact ⟨fun _ => by simpa only [bindingTyped, get] using typed, fun _ _ eq => nomatch eq⟩
    | range base es =>
      simp [rootSel, get] at root
      subst sel
      constructor
      · intro q mem _ e el
        simp only [bindingTyped, get, el] at typed
        exact List.all_eq_true.mp typed q mem
      · intro _ _ _
        simp only [bindingTyped, get] at typed
        split at typed
        · rename_i el
          simp [el]
        · cases typed

/-- A resolved parameter used as an update target has an entry in
the enclosing row. Consequently its saved binding is among those
whose types the row agreement checks. -/
private theorem RowContext.copyEntry (row : RowEventsAgreeShared)
    {name : String} {steps : List (StepR Ty)} {actuals : List (Arg Ty)}
    {t : Ty} {sel : Sel} {dest : Place}
    (last : d.node.evs.getLast? = some (.update ⟨.refParam name, steps⟩ fa actuals ws))
    (point : ArgumentPoint d.context (d.R.val d.m d.f) d.store d.f.act
      ⟨.refParam name, []⟩ t sel) :
    CopyAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest t sel ∧
      ∀ b es, sel = .elems b es → (d.R.tc.elem t).isSome = true := by
  obtain ⟨_, formed, _, _, _, cover, _, _, names, _⟩ := d.reached.1
  unfold rowsCover at cover
  have all := atLastEvent (R := d.R) (Bool.and_eq_true_iff.mp cover).2 d.body d.atNode d.state last
  have under : underRow d.R.tc d.context.proves d.b.row true
      (.path ⟨.refParam name, steps⟩) = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 _ List.mem_cons_self
  obtain ⟨entry, mem, checked⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp under).2
  have eq : entry.path.param = name := by
    simp only [entryCovers, Bool.and_eq_true, beq_iff_eq] at checked
    exact checked.1.1.1
  subst name
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  have body := List.mem_of_getElem? d.body
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b body) entry mem
  obtain ⟨⟨x, u, m⟩, hm, same⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨rfl, rfl⟩ := same
  have decl := param_decl (boundNames_nodup names body) hm
  have ty : u = t := by
    have ht : d.b.placeTy d.R.tc ⟨.refParam entry.path.param, []⟩ = some t := point.type
    simpa [Body.placeTy, decl, stepsTy] using ht
  subst t
  have ag := row C P Ty d.R d.m d.strand d.st d.f d.fn d.j d.b d.node d.input d.output
    d.store d.events d.ctl d.reached d.running d.point d.body d.atNode d.ordinary
    d.state d.out d.agrees d.shared d.result
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at ag
  exact CopyAt.of_entry ag.1.2.1.2.1 hm (List.any_eq_true.mpr ⟨entry, mem, by simp⟩) point.selection

/-- A direct target at a local starts at an owned binding. For the
empty path this follows from the check on whole value writes. For a
projection the check on reference variables excludes a missing deref. -/
private theorem RowContext.copyLocal {name : String} {steps : List (StepR Ty)}
    {actuals : List (Arg Ty)} {t : Ty} {sel : Sel} {dest : Place}
    (last : d.node.evs.getLast? = some (.update ⟨.binding name, steps⟩ fa actuals ws))
    (nd : .deref ∉ steps)
    (point : ArgumentPoint d.context (d.R.val d.m d.f) d.store d.f.act
      ⟨.binding name, []⟩ t sel) :
    CopyAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest t sel := by
  have eq : Sel.one (Place.binding d.f.act name) = sel := Option.some.inj point.selection
  subst sel
  have ty : d.b.placeTy d.R.tc ⟨.binding name, []⟩ = some t := point.type
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at formed
  have declared : d.b.decl? name = some (t, .own) := by
    cases hd : d.b.decl? name with
    | none => simp [Body.placeTy, hd] at ty
    | some decl =>
      obtain ⟨u, mode⟩ := decl
      have same : u = t := by simpa [Body.placeTy, hd, stepsTy] using ty
      subst u
      cases mode with
      | own => rfl
      | ref =>
        cases steps with
        | nil =>
          have own : d.b.isOwn name = true :=
            formed.1.1.1.2 _ (Ev.mem_of_getLast? last) name List.mem_cons_self
          simp [Body.isOwn, hd] at own
        | cons first rest =>
          have proj : (Ev.update ⟨.binding name, first :: rest⟩ fa actuals ws).projectionsFormed d.b = true :=
            formed.1.1.1.1.1.2 _ (Ev.mem_of_getLast? last)
          have ne : first ≠ .deref := fun eq => nd (by rw [eq]; exact List.mem_cons_self)
          simp [Ev.projectionsFormed, Ev.places, Body.isRef, hd, ne] at proj
  obtain ⟨_, frames⟩ := d.running.2.2.2.2.2
  have rt : d.R.rootTy d.st.frames d.store (.binding d.f.act name) = some t := by
    simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, declared]
  intro _
  simp [typedAt, typeUnder, Place.binding, Place.covers, rt]

/-- A copied first operand is a read. The old value at its saved
position and the checked layout and tags type that position even if
the update itself invalidates the holder it read through. -/
private theorem RowContext.copyType {p : RPlace Ty} {actuals : List (Arg Ty)}
    {dest : Place} {old : Owned} {ty : Ty} {G : TargetMap}
    (seq : d.R.prog.sequential = true) (row : RowEventsAgreeShared)
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals ws)).2 = [])
    (type : d.b.placeTy d.R.tc p = some ty)
    (layout : argumentLayoutTyped d.R.tc d.b p = true)
    (tags : variantsProved (fun r => r.holds d.R.tc (d.R.val d.m d.f) d.store d.f.act) p = true)
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true)
    (same : d.store.root? dest.root = before.root? dest.root)
    (read : d.store.get? dest = some (.owned old)) :
    typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty dest = true := by
  have access : accessRejection d.context (stateBeforeLast d.context d.input d.node.evs) p = none := by
    cases reject : accessRejection d.context (stateBeforeLast d.context d.input d.node.evs) p with
    | none => rfl
    | some why => simp [evStep, reject] at ok
  have noPart : namesPart p = false := by
    cases bad : namesPart p with
    | false => rfl
    | true => simp [accessRejection, bad] at access
  have kept : p.steps.any StepR.isMeasure = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, measures, _⟩ := d.reached.1
    unfold measuresKept at measures
    have atCall := atLastEvent (R := d.R) measures d.body d.atNode d.state last
    obtain ⟨l, mem, _⟩ := CallAccess.selectedTarget (d := d)
      (split_last last) cut good shared (FirstEvent.access access) pending selected matched
    exact noMeasure_of_resolved mem (List.all_eq_true.mp (Bool.and_eq_true_iff.mp atCall).1 l mem)
  have nd : .deref ∉ (writtenSteps d.context p).2 := by
    obtain ⟨_, _, checked, _⟩ := CallAccess.target (r := d.toRowRun)
      (split_last last) cut pending selected matched
    exact RowBinding.fresh_suffix checked
  -- the steps the target access formed in the store before the event, which
  -- give the destination's address there and so at the call
  obtain ⟨z, _, formed, inside, _⟩ := CallAccess.target (r := d.toRowRun)
    (split_last last) cut pending selected matched
  have noParts : ∀ t w, StepR.part t w ∉ p.steps := by
    intro t w mem
    have bad : namesPart p = true := List.any_eq_true.mpr ⟨_, mem, rfl⟩
    rw [noPart] at bad
    cases bad
  have noWord : ∀ i, StepR.measure i ∉ p.steps :=
    fun _ mem => List.any_eq_false.mp kept _ mem rfl
  have address (q : Place) (root : dest.root = q.root) :
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) q =
        RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q := by
    rw [Realized.rootTy_store seq _ d.store before]
    exact (CallFill.position_root (tc := d.R.tc) (t := ty) (d := q) (by rw [← root]; exact same)).1
  cases ref : holderOf d.context p with
  | none =>
    have plain : .deref ∉ p.steps := by simpa [writtenSteps, ref] using nd
    have base : ∀ t sel, ArgumentPoint d.context (d.R.val d.m d.f) d.store d.f.act (p.take 0) t sel →
        CopyAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest t sel ∧
          ∀ b es, sel = .elems b es → (d.R.tc.elem t).isSome = true := by
      clear formed inside
      intro t sel point
      obtain ⟨root, steps⟩ := p
      cases root with
      | binding x =>
        have eq : Sel.one (Place.binding d.f.act x) = sel := Option.some.inj point.selection
        exact ⟨RowContext.copyLocal (d := d) last plain point,
          fun _ _ range => nomatch eq.trans range⟩
      | refParam x => exact RowContext.copyEntry (d := d) row last point
      | state x => simp [Body.placeTy] at type
      | constant x =>
        have eq : Sel.one ⟨.constant x, []⟩ = sel := Option.some.inj point.selection
        subst sel
        exact ⟨fun _ => rfl, fun _ _ range => nomatch range⟩
    have there : (∀ k, dest.root ≠ .constant k) → ∃ e,
        RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest = some e := by
      intro named
      obtain ⟨u, sel, point⟩ := ArgumentPoint.atPrefix (c := d.context) (p := p) (t := ty)
        (target := .one dest) ⟨type, concretize_of_resolvePlace selected⟩ 0
      obtain ⟨copy, elems⟩ := base u sel point
      have chosen : rootSel d.store d.f.act p.root = some sel := point.selection
      have start : rootSel (formationStore d.m.store before d.f.act p.root) d.f.act p.root = some sel := by
        rw [← chosen]
        cases root : p.root with
        | refParam x =>
          rw [(rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1 x]
          simp [formationStore, rootSel, Store.root?_setRoot_self]
        | binding | constant => rfl
        | state x => simp [Body.placeTy, root] at type
      unfold RowEdit.fresh at formed
      rw [RowBinding.direct_resolution plain, start] at formed
      rw [address dest rfl]
      refine FormedFit.addressed p.steps sel formed noParts noWord ?_ dest inside (ov_covers_refl _)
      intro q mem under
      have root : dest.root = q.root := (ov_covers_iff.mp under).1
      have typed : ∃ a, typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) a q = true := by
        cases sel with
        | one q' =>
          obtain rfl := List.mem_singleton.mp mem
          exact ⟨_, copy under⟩
        | elems b es =>
          obtain ⟨e, el⟩ := Option.isSome_iff_exists.mp (elems b es rfl)
          exact ⟨e, copy q mem under e el⟩
      obtain ⟨a, typed⟩ := typed
      exact ⟨a, (address q root).symm.trans
        (CallFill.typed_place_address (fun k eq => named k (root.trans eq)) typed)⟩
    exact copiedPosition (c := d.context) read there type layout tags kept noPart selected 0
      (Nat.zero_le _) (fun t sel point => (base t sel point).1)
      (fun _ _ _ hs eq => plain (eq ▸ List.mem_of_getElem? hs))
  | some name =>
    obtain ⟨g, found, valid⟩ := (FirstEvent.access access).1 name ref
    have named : g.name = name := by simpa using List.find?_some found
    subst name
    obtain ⟨xs, rfl, isRef⟩ := RowBinding.holder_shape ref
    have plain : .deref ∉ xs := by simpa [writtenSteps, ref] using nd
    have actRef : d.b.isRef g.name = true := isRef
    have path : xs.foldl (fun (acc : Option Sel) s => acc.bind fun sel =>
        selStep d.R.tc (d.R.val d.m d.f) d.store sel s)
        ((d.store.root? (.binding d.f.act g.name)).bind Held.sel?) = some (.one dest) := by
      simpa [resolvePlace, resolvePlaceWith, actRef] using selected
    obtain ⟨x, held⟩ := fold_prefix (selStep d.R.tc (d.R.val d.m d.f) d.store) xs _ path 0
    change (d.store.root? (.binding d.f.act g.name)).bind Held.sel? = some x at held
    have callee : (Ev.update (Ty := Ty) ⟨.binding g.name, .deref :: xs⟩ fa actuals ws).callee =
        some (fa, ws) := rfl
    have beforeHeld := RowContext.holderBefore (d := d) last callee cut held
    obtain ⟨a, decl, typed⟩ : ∃ a, d.b.decl? g.name = some (a, .ref) ∧
        RowEdit.selectionTyped d.R.tc before (d.R.rootTy d.st.frames before) a x = true := by
      obtain ⟨v, root, pick⟩ := Option.bind_eq_some_iff.mp beforeHeld
      have targets : v.targets = some x.places := by
        cases v <;> simp [Held.sel?] at pick <;> subst x <;> rfl
      have hit := List.all_eq_true.mp shared g (List.mem_of_find?_eq_some found)
      cases hd : d.b.decl? g.name with
      | none => simp [Body.isRef, hd] at actRef
      | some pair =>
        obtain ⟨u, mode⟩ := pair
        cases mode with
        | own => simp [Body.isRef, hd] at actRef
        | ref =>
          simp only [valid, Option.isSome_none, Bool.false_or, root, targets, Bool.and_eq_true,
            Held.qualified, hd, pick] at hit
          exact ⟨u, rfl, hit.1⟩
    have there : ∃ e,
        RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest = some e := by
      have walk : xs.foldl (fun o a => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f)
          before (d.R.rootTy d.st.frames before) y a) (some x) = some z := by
        rcases RowBinding.bound_lookup (d := d) cut beforeHeld with missing | captured
        · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, missing, beforeHeld] using formed
        · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, captured] using formed
      obtain ⟨e, _, each⟩ := RowFormedStep.typed_places typed
      rw [address dest rfl]
      exact FormedFit.addressed xs x walk (fun t w m => noParts t w (List.mem_cons_of_mem _ m))
        (fun i m => noWord i (List.mem_cons_of_mem _ m)) (fun q mem _ => ⟨e, each q mem⟩)
        dest inside (ov_covers_refl _)
    refine copiedPosition (c := d.context) read (fun _ => there) type layout tags kept noPart selected 1
      (by simp) ?_ ?_
    · intro t sel point
      have same' : a = t := by
        have ht : d.b.placeTy d.R.tc ⟨.binding g.name, [.deref]⟩ = some t := point.type
        simpa [Body.placeTy, decl, stepsTy, stepTy] using ht
      subst a
      have picked : x = sel := by
        obtain ⟨v, hv, pick⟩ := Option.bind_eq_some_iff.mp held
        have atRef : concretize d.R.tc (d.R.val d.m d.f) d.store d.f.act
            ⟨.binding g.name, [.deref]⟩ = some sel := point.selection
        cases v with
        | owned => cases pick
        | ref _ | range _ _ =>
          simp only [concretize, rootSel, List.foldl_cons, Option.bind_some, List.foldl_nil,
            selStep, Place.binding, Store.get?_root, hv] at atRef
          exact Option.some.inj (pick.symm.trans atRef)
      subst sel
      rw [Realized.rootTy_store seq _ d.store before]
      exact CopyAt.of_qualified typed same read
    · intro n s lo step eq
      subst s
      cases n with
      | zero => omega
      | succ i => exact plain (List.mem_of_getElem? (show xs[i]? = some .deref from step))

/-- A binding present at an event boundary still has its activation.
The prefix can contain claims as well as reads, writes and moves. -/
private theorem RowPrefix.boundAt {reach : StrandReach} {start next : Row P} {s u : Store}
    (path : RowPrefix reach start s next u prior) (roots : FrameStep.Bound s) :
    FrameStep.Bound u := by
  induction path with
  | entry => exact roots
  | step _ advance ih =>
    cases advance with
    | read => exact ih
    | consume _ _ _ put => exact FrameStep.put_bound put ih (.inl rfl)
    | write _ hd put => exact FrameStep.put_bound put ih (.inr (FrameStep.defined_root hd))
    | @claim _ _ _ _ _ _ value _ _ hd _ _ put =>
      cases value with
      | none => cases Option.some.inj put; exact ih
      | some => exact FrameStep.put_bound put ih (.inr (FrameStep.defined_root hd))

/-- Restore a whole origin even when the saved place is a field or a
slot under it. The inverse of the take restores lookups, including at
the whole binding. Other roots need no reordering argument. -/
private theorem UpdateRead.bindingFit {tc : TypeCells Ty} {rt : Root → Option Ty}
    {s t u : Store} {dest : Place} {ty a : Ty} {old : Owned} {take : Bool}
    {act : ActId} {name : String}
    (h : UpdateRead tc rt s t u dest ty old take)
    (pos : pendingPosition tc t rt ty dest = true)
    (fit : fitsTy tc ty old = true)
    (decl : rt (.binding act name) = some a)
    (after : holdsFitExcept tc t a (Place.binding act name) [dest] = true) :
    holdsFitExcept tc s a (Place.binding act name) [] = true := by
  by_cases same : dest.root = .binding act name
  · rcases h.first with ⟨_, clear, _⟩ | ⟨_, rfl⟩
    · obtain ⟨v, put, _, reads⟩ := CallReplay.restoreTake h.read clear
      have full := CallFill.binding (u := v) (.inr ⟨_, put⟩) same pos
        ((reads dest).trans h.read) fit decl after
      simpa only [holdsFitExcept, reads] using full
    · exact CallFill.binding (.inl rfl) same pos h.read fit decl after
  have eq : t.root? (.binding act name) = s.root? (.binding act name) := by
    rcases h.first with ⟨_, clear, _⟩ | ⟨_, rfl⟩
    · obtain ⟨_, set, _⟩ := FrameStep.put_root clear
      rw [set, Store.root?_setRoot_other _ _ (Ne.symm same)]
    · rfl
  have unchanged := StateProof.get?_of_same_root (Place.binding act name) eq
  rw [holdsFitExcept, unchanged] at after
  simpa [holdsFitExcept, exemptUnder, Place.covers, Place.binding, same, Ne.symm same] using after

/-- The ordinary call saves an optional result binding. The update
takes or reads its first argument before evaluating its written list.
Only the position and the old value are needed to restore fit. -/
private inductive FirstOperand (d : RowContext C P Ty) (before : Store) : Ev Ty → Prop where
  | call {fn : Nat} {xs : List (Arg Ty)} {writes : List (RPlace Ty)} {name : Option String}
      (pending : d.ctl.pendingDest = (name.map (Place.binding d.f.act)).toList) :
      FirstOperand d before (.call fn xs writes name false)
  | update {p : RPlace Ty} {fn : Nat} {xs : List (Arg Ty)} {writes : List (RPlace Ty)}
      {now : Store} {dest : Place} {ty : Ty} {old : Owned}
      (pending : d.ctl.pendingDest = [dest])
      (snapshot : d.snapshot (argumentStart d.context (d.captures d.node.evs.dropLast)
        (.update p fn xs writes)) = some now)
      (read : UpdateRead d.R.tc (d.R.rootTy d.st.frames before) before now d.store dest ty old
        (targetConsumed d.context p))
      (pos : pendingPosition d.R.tc now (d.R.rootTy d.st.frames before) ty dest = true)
      (fit : fitsTy d.R.tc ty old = true) :
      FirstOperand d before (.update p fn xs writes)

/-- Named constants keep their initial contents up to the actual
boundary, even if the node has already written other roots. -/
private theorem RowContext.constantsBefore (cut : d.boundary d.node.evs.dropLast before prior)
    {b : Body Ty} (member : b ∈ d.R.prog) : constantsHeld d.R.tc [b] before = true := by
  have hc := constantsHeld_reached d.reached.2.2.2 d.reached.2.2.1
  have body := List.all_eq_true.mp hc b member
  obtain ⟨row, _, rest⟩ := cut.2.2
  have suffix := ConstantsKept.execRow_consts d.st.reach row rest
  have whole := ConstantsKept.execRow_consts d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.result
  simp only [constantsHeld, List.all_cons, List.all_nil, Bool.and_true]
  apply List.all_eq_true.mpr
  rintro ⟨x, t⟩ hx
  have eq : before.get? ⟨.constant x, []⟩ = d.m.store.get? ⟨.constant x, []⟩ :=
    (suffix x).symm.trans (whole x)
  simpa only [eq] using List.all_eq_true.mp body (x, t) hx

/-- A held reference can have come from another function. In that
case the declaration used by the physical route can be in any body
of the program. -/
private theorem RowContext.constantTarget {q : Place} {u : Ty}
    (cut : d.boundary d.node.evs.dropLast before prior) (law : LawfulCells d.R.tc)
    (constant : q.root.isConstant = true)
    (addr : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some u)
    (ready : SlotsReady d.R.tc before (d.R.rootTy d.st.frames before) q) :
    TargetAt d.R.tc before (d.R.rootTy d.st.frames before) u q ∧
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) q = true := by
  obtain ⟨name, hr⟩ : ∃ name, q.root = .constant name := by
    cases eq : q.root <;> simp [Root.isConstant, eq] at constant ⊢
  obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp addr
  have rt : d.R.rootTy d.st.frames before (.constant name) = some a := by
    rw [← hr]
    exact ha
  have find (prog : OwnProgram Ty)
      (found : (prog.findSome? fun b => (b.consts.find? (·.1 == name)).map Prod.snd) = some a) :
      ∃ b ∈ prog, (name, a) ∈ b.consts := by
    induction prog with
    | nil => cases found
    | cons b bs ih =>
      rw [List.findSome?_cons] at found
      cases h : b.consts.find? (·.1 == name) with
      | none =>
        rw [h] at found
        obtain ⟨body, member, decl⟩ := ih found
        exact ⟨body, List.mem_cons_of_mem _ member, decl⟩
      | some pair =>
        obtain ⟨x, t⟩ := pair
        have same : x = name := by simpa using List.find?_some h
        have ty : t = a := by rw [h] at found; exact Option.some.inj found
        subst x t
        exact ⟨b, List.mem_cons_self, List.mem_of_find?_eq_some h⟩
  obtain ⟨b, member, decl⟩ := find d.R.prog rt
  have fits := List.all_eq_true.mp (List.all_eq_true.mp
    (RowContext.constantsBefore (d := d) cut member) b List.mem_cons_self) (name, a) decl
  let base : Place := ⟨.constant name, []⟩
  have full : TargetAt d.R.tc before (d.R.rootTy d.st.frames before) a base := by
    refine ⟨rfl, ?_, rfl⟩
    simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
      show ([] : List Path).contains [] = false from rfl, Bool.false_or]
    exact fits
  have whole : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) base = some a := by
    simp [RowEdit.addressTy, base, rt, RowEdit.route]
  have cover : base.covers q = true := ov_covers_iff.mpr ⟨hr, q.path, rfl⟩
  obtain ⟨target, slot⟩ := full.follow law whole cover addr ready
  refine ⟨target, ?_⟩
  by_cases same : base = q
  · rw [← same]; rfl
  · exact slot same

/-- The first argument's actual read gives existence, including the
parents of the selected slot. For constants the original storage still
fits. Only a binding can need evidence about earlier changes. -/
private theorem RowContext.inheritedSlot {dest : Place} {old : Owned}
    (seq : d.R.prog.sequential = true) (cut : d.boundary d.node.evs.dropLast before prior)
    (read : before.get? dest = some (.owned old))
    (binding : ∀ act name u, dest.root = .binding act name →
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true) :
    slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
  apply SlotFilled.of_physical
  intro u addr
  cases hr : dest.root with
  | binding act name => exact binding act name u hr addr
  | state o => simp [RowEdit.addressTy, hr, RowKept.state_untyped seq] at addr
  | frozen _ | word _ => simp [RowEdit.addressTy, hr, Realized.rootTy, stackRootTy] at addr
  | constant _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
    obtain ⟨_, path, _⟩ := cut.2.2
    have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
    have roots (r : Root) (present : (before.root? r).isSome = true) : before.rootExists r = true := by
      cases r with
      | binding act name => exact List.contains_iff_mem.mpr (bound act name present)
      | _ => rfl
    obtain ⟨existsAt, held⟩ := rel_placeExists_of_get roots read
    exact (RowContext.constantTarget (d := d) cut law (by rw [hr]; rfl) addr
      (slotsReady_of_exists existsAt (.inl held))).2

/-- An update's destination outside the activation lies under a place a
`writes` entry of the running frame's row selects in the store the row
started from: the row covers the target's resolution (`rowsCover`), and the
entry selections are those of the row's start (`RowPrefixReferences`). A
target rooted at a reference parameter names that parameter's entry. -/
private theorem RowContext.updateWrite (d : RowContext C P Ty) {G : TargetMap} {p : RPlace Ty}
    {fa : Nat} {actuals : List (Arg Ty)} {ws : List (RPlace Ty)} {before : Store}
    {prior : List RowEvent} {dest : Place} {old : Owned}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals ws)).2 = [])
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true)
    (outside : OutsideActivation d.f.act dest) :
    ∃ e ∈ d.b.row, e.cat = .writes ∧ (∀ name, p.root = .refParam name → e.path.param = name) ∧
      ∃ z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        z.covers dest = true := by
  obtain ⟨l, hl, sel, mem, chosen⟩ := CallAccess.selectedTarget (d := d) (split_last last) cut good shared
    (updateReady ok) pending selected matched
  have conc := locHolds_concretizesB chosen.holds dest mem
  obtain ⟨_, _, _, _, _, cover, _⟩ := d.reached.1
  have all := atLastEvent (R := d.R) (Bool.and_eq_true_iff.mp cover).2 d.body d.atNode d.state last
  have under : underRow d.R.tc d.context.proves d.b.row true l = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 l hl
  obtain ⟨e, he, hw, hroot, r, hr, covers⟩ := selectedEntry under conc (.inl outside)
  rw [selPlaces_entry] at hr
  obtain ⟨x, _, _, same, _⟩ := CallAccess.targetAt (r := d.toRowRun) (split_last last) cut
  have roots := ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 x).1 e.path.param
  rw [same] at roots
  rw [heldRowPlaces_same e.path roots] at hr
  refine ⟨e, he, hw, ?_, r, hr, covers⟩
  intro name proot
  have one : resolve (stateBeforeLast d.context d.input d.node.evs) p = [.path p] := by
    simp only [resolve, proot]
  rw [one, List.mem_singleton] at hl
  subst hl
  have eq : p.root = .refParam e.path.param := hroot
  rw [proot] at eq
  cases eq
  rfl

/-- An update's destination is not rooted at a named constant: the row
cover refuses a location that starts at one, and a place a reference
parameter's `writes` entry selects is not one (`writesNotConstant`)
[CONST-2, SET-1]. -/
private theorem RowContext.updateNotConstant (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
    (all : d.R.AllAgree d.m) {G : TargetMap} {p : RPlace Ty}
    {fa : Nat} {actuals : List (Arg Ty)} {ws : List (RPlace Ty)} {before : Store}
    {prior : List RowEvent} {dest : Place} {old : Owned}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals ws)).2 = [])
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true)
    {c : String} (root : dest.root = .constant c) : False := by
  obtain ⟨l, hl, _, mem, chosen⟩ := CallAccess.selectedTarget (d := d) (split_last last) cut good shared
    (updateReady ok) pending selected matched
  have conc := locHolds_concretizesB chosen.holds dest mem
  obtain ⟨_, _, _, _, _, cover, _⟩ := d.reached.1
  have atCall := atLastEvent (R := d.R) (Bool.and_eq_true_iff.mp cover).2 d.body d.atNode d.state last
  have under : underRow d.R.tc d.context.proves d.b.row true l = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp atCall).2 l hl
  obtain ⟨e, he, hw, _, r, hr, covers⟩ := selectedEntry under conc (.inr (constantSelected under conc root))
  rw [selPlaces_entry] at hr
  obtain ⟨x, _, _, same, _⟩ := CallAccess.targetAt (r := d.toRowRun) (split_last last) cut
  have roots := ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 x).1 e.path.param
  rw [same] at roots
  rw [heldRowPlaces_same e.path roots] at hr
  have write := entryWrite he hw hr
  obtain ⟨_, ended, found, _, _, callers, frames⟩ := d.running
  obtain ⟨_, _, _, stack⟩ := d.reached.stack seq found
  have agree := all.2 ended d.strand d.st found
  rw [frames] at agree stack
  obtain ⟨_, suspended⟩ := agree
  exact writesNotConstant d.reached callers [] d.f _ suspended stack d.fn d.j d.b d.point d.body r write c
    ((ov_covers_iff.mp covers).1.symm.trans root)

/-- A reached entry target outside the activation that a written place
covers is in its storage's window at a boundary: the waiting frame that owns
it keeps it there where the row starts (`entrySlot`), and the row keeps it
there up to the boundary (`RowBoundarySelected`'s entry-window clause). -/
private theorem RowContext.entryWindow (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
    (all : d.R.AllAgree d.m) (selectedAt : RowBoundarySelected) {pre : List (Ev Ty)} {before : Store}
    {prior : List RowEvent} (cut : d.boundary pre before prior)
    {name : String} {t : Ty} {E z : Place} {act : ActId} {y : String}
    (param : (name, t, BindMode.ref) ∈ d.b.params) (inRow : d.b.inRow name = true)
    (target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName name)))
    (root : E.root = .binding act y) (away : act ≠ d.f.act)
    (write : z ∈ writeEntryPlaces d.m.store d.b d.f.act) (cover : z.covers E = true) :
    slotFilled d.R.tc before (d.R.rootTy d.st.frames before) E = true := by
  have start := d.entrySlot seq all root (d.entryValue param inRow target) write cover
  have hole : E ∈ rowEntryTargets d.m.store d.b d.f.act d.j := by
    unfold rowEntryTargets rowHoles
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(name, t, .ref), param, ?_⟩
    simp only [inRow, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact target
  exact (selectedAt C P Ty d _ _ _ cut).1 E hole (by simp [outsideAct, root, away]) start

/-- Slot membership of an update destination that a reference
parameter's entry selects: the parameter's place covers it in the row's
written places, so the waiting frame that owns it keeps it in its window
where the row starts, and the row keeps it there up to the boundary. -/
private theorem RowContext.entryUpdateSlot (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
    (all : d.R.AllAgree d.m) (selectedAt : RowBoundarySelected) {G : TargetMap} {p : RPlace Ty} {fa : Nat} {actuals : List (Arg Ty)}
    {ws : List (RPlace Ty)} {before : Store} {prior : List RowEvent} {dest : Place} {old : Owned}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals ws)).2 = [])
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true) :
    ∀ name x, p.root = .refParam name → rootSel before d.f.act (.refParam name) = some x →
      dest ∈ x.places → before.get? dest = some (.owned old) → ∀ act y u, dest.root = .binding act y →
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
  intro name x proot lookup mem _ act y _ droot _
  obtain ⟨acc, _, _, same, _⟩ := CallAccess.targetAt (r := d.toRowRun) (split_last last) cut
  have roots := ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 acc).1 name
  rw [same, lookup] at roots
  have ag := d.agrees
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at ag
  have passed := ag.1.2.2.1
  have notHere := ov_root_ok passed (.refParam name) dest (by rw [← roots]; exact mem)
  have away : act ≠ d.f.act := fun eq => notHere y (by rw [droot, eq])
  obtain ⟨e, he, hw, param, z, hz, cover⟩ :=
    d.updateWrite last cut good shared ok pending selected matched ⟨act, y, droot, away⟩
  have eq := param name proot
  subst eq
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  obtain ⟨t, decl⟩ := rowParameter rows (List.mem_of_getElem? d.body) he
  have inRow : d.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, he, by simp⟩
  have target : dest ∈ heldTargets d.m.store (.binding d.f.act (entryName e.path.param)) := by
    rw [heldTargets_of_rootSel roots.symm]
    exact mem
  exact d.entryWindow seq all selectedAt cut decl inRow target droot away (entryWrite he hw hz) cover

/-- Slot membership of an update destination that a valid holder's
selection reaches at the boundary before the event. Inside the activation,
or strictly under a reached entry target, `RowBoundarySelected` gives it.
Otherwise the destination is a reached entry target itself: the row's
written places cover it, and the waiting frame that owns it keeps it. -/
private theorem RowContext.holderUpdateSlot (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
    (all : d.R.AllAgree d.m) (selectedAt : RowBoundarySelected) {G : TargetMap} {p : RPlace Ty} {fa : Nat}
    {actuals : List (Arg Ty)}
    {ws : List (RPlace Ty)} {before : Store} {prior : List RowEvent} {dest : Place} {old : Owned}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals ws)).2 = [])
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true) :
    ∀ g ∈ (stateBeforeLast d.context d.input d.node.evs).holders,
      g.invalid = none → holderOf d.context p = some g.name → ∀ x,
      (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x →
      dest ∈ x.places → before.get? dest = some (.owned old) → ∀ act y u, dest.root = .binding act y →
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
  intro g mem valid _ x lookup inSel _ act y _ droot _
  have mem' : g ∈ (d.captures d.node.evs.dropLast).input.holders := by
    rw [(d.toRowRun.capturePositions _).2.2.1]
    exact mem
  obtain ⟨w, sel, occ, _⟩ := (selectedAt C P Ty d _ _ _ cut).2 g mem' valid
  rw [sel.root, Option.bind_some] at lookup
  have places : w.targets = x.places := by
    have hp := sel.places
    cases hw : w.held with
    | owned _ => simp [hw, Held.sel?] at lookup
    | ref q =>
      simp only [hw, Held.sel?, Option.some.injEq] at lookup
      simp only [hw, Held.targets, Option.some.injEq] at hp
      rw [← hp, ← lookup]
      rfl
    | range b es =>
      simp only [hw, Held.sel?, Option.some.injEq] at lookup
      simp only [hw, Held.targets, Option.some.injEq] at hp
      rw [← hp, ← lookup]
      rfl
  have qw : dest ∈ w.targets := by
    rw [places]
    exact inSel
  cases hout : outsideAct d.f.act dest with
  | false => exact occ dest qw (.inl hout)
  | true =>
    have away : act ≠ d.f.act := fun eq => by simp [outsideAct, droot, eq] at hout
    obtain ⟨e, he, hw, _, z, hz, cover⟩ :=
      d.updateWrite last cut good shared ok pending selected matched ⟨act, y, droot, away⟩
    have rows : rowsOnRefParams d.R.prog = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
    obtain ⟨t, decl⟩ := rowParameter rows (List.mem_of_getElem? d.body) he
    have inRow : d.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, he, by simp⟩
    cases hr : d.m.store.root? (.binding d.f.act (entryName e.path.param)) with
    | none =>
      rw [hr] at hz
      simp [heldRowPlaces, rowSels_none] at hz
    | some v =>
      rw [hr] at hz
      obtain ⟨E, hE, rfl⟩ := heldRowPlaces_target hz
      have target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName e.path.param)) := by
        simpa [heldTargets, hr] using hE
      have under : E.covers dest = true := ov_covers_trans (ov_covers_below E _) cover
      by_cases eq : E = dest
      · subst eq
        exact d.entryWindow seq all selectedAt cut decl inRow target droot away
          (entryWrite he hw (by rw [hr]; exact hz)) cover
      · have hole : E ∈ rowEntryTargets d.m.store d.b d.f.act d.j := by
          unfold rowEntryTargets rowHoles
          apply List.mem_append_left
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨(e.path.param, t, .ref), decl, ?_⟩
          simp only [inRow, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          exact target
        exact occ dest qw (.inr ⟨E, hole, under, eq⟩)

/-- The access supplies the slot bound for a newly formed target.
For an inherited slot we still need occupancy of the particular entry
or holder at this boundary. The same position then serves both the
origin recovery and the suspended frame. -/
private theorem CheckedCall.firstUpdate {p : RPlace Ty} {actuals : List (Arg Ty)}
    {dest : Place} {old : Owned} {ty : Ty} {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args actuals 1)
    (seq : d.R.prog.sequential = true) (row : RowEventsAgreeShared)
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (held : heldWellFormed before d.f.act = true)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals ws)).2 = [])
    (type : d.b.placeTy d.R.tc p = some ty)
    (layout : argumentLayoutTyped d.R.tc d.b p = true)
    (tags : variantsProved (fun r => r.holds d.R.tc (d.R.val d.m d.f) d.store d.f.act) p = true)
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true)
    (fit : fitsTy d.R.tc ty old = true)
    (entry : ∀ name x, p.root = .refParam name → rootSel before d.f.act (.refParam name) = some x →
      dest ∈ x.places → before.get? dest = some (.owned old) → ∀ act y u, dest.root = .binding act y →
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true)
    (holder : ∀ g ∈ (stateBeforeLast d.context d.input d.node.evs).holders,
      g.invalid = none → holderOf d.context p = some g.name → ∀ x,
      (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x →
      dest ∈ x.places → before.get? dest = some (.owned old) → ∀ act y u, dest.root = .binding act y →
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true) :
    FirstOperand d before (.update p fa actuals ws) ∧
      pendingPosition d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty dest = true ∧
      ∃ mid, d.snapshot (argumentStart d.context (d.captures d.node.evs.dropLast)
          (.update p fa actuals ws)) = some mid ∧
        UpdateRead d.R.tc (d.R.rootTy d.st.frames before) before mid d.store dest ty old
          (targetConsumed d.context p) ∧
        pendingPosition d.R.tc mid (d.R.rootTy d.st.frames before) ty dest = true ∧
        slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
  obtain ⟨t, snapshot, read⟩ := h.updateRead (d := d) last cut good shared held (updateReady ok)
    type pending selected matched
  have slot : slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
    rcases CallPosition.update (r := d) (split_last last) cut good shared ok pending selected matched with
      fresh | ⟨name, x, root, lookup, mem⟩ | ⟨g, live, valid, ref, x, lookup, mem⟩
    · exact fresh
    · exact RowContext.inheritedSlot (d := d) seq cut read.read (entry name x root lookup mem read.read)
    · exact RowContext.inheritedSlot (d := d) seq cut read.read (holder g live valid ref x lookup mem read.read)
  have copy := RowContext.copyType (d := d) seq row last cut good shared ok type layout tags
    pending selected matched
  rw [Realized.rootTy_store seq _ d.store before] at copy ⊢
  obtain ⟨position, after⟩ := read.positions copy slot
  exact ⟨.update pending snapshot read position fit, after, t, snapshot, read, position, slot⟩

/-- The last event can invalidate a holder, but the live owner of a
passed reference cannot be among the moved arguments. Recover the
binding before the event, not just its unconsumed parts after it. -/
private theorem CheckedCall.localArgument
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (first : FirstOperand d before e)
    (output : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) e).1)
    (row : RowEventsAgreeShared) {x : String} {a : Ty} {p : RPlace Ty} {l : Loc Ty}
    (passed : Arg.ref p ∈ callActuals e)
    (loc : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (root : l.root = .binding x) (decl : d.b.decl? x = some (a, .own))
    (live : x ∈ (stateBeforeLast d.context d.input d.node.evs).live) :
    TargetAt d.R.tc before (d.R.rootTy d.st.frames before) a (Place.binding d.f.act x) := by
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  obtain ⟨pairs, empty⟩ := lastCallChecks formed apart last callee
  have survives : x ∈ d.output.live := by
    rw [output]
    exact localArgumentLive formed apart last callee passed loc root live
  have after : holdsFitExcept d.R.tc d.store a (Place.binding d.f.act x) d.ctl.pendingDest = true := by
    have ag := row C P Ty d.R d.m d.strand d.st d.f d.fn d.j d.b d.node d.input d.output
      d.store d.events d.ctl d.reached d.running d.point d.body d.atNode d.ordinary
      d.state d.out d.agrees d.shared d.result
    simp only [frameAgrees, fitsIn, liveFit, Bool.and_eq_true, List.all_eq_true] at ag
    have fit := ag.1.1.1.1.1 x survives
    rw [decl] at fit
    exact fit
  have keep (t : Store)
      (snapshot : d.snapshot (argumentStart d.context (d.captures d.node.evs.dropLast) e) = some t) :
      d.store.get? (Place.binding d.f.act x) = t.get? (Place.binding d.f.act x) := by
    apply StateProof.get?_of_same_root
    apply h.writtenRoot (d := d) last callee snapshot
    intro name moved own eq
    have same : x = name := (Root.binding.inj eq).2
    subst name
    exact notMoved pairs empty passed loc root _ moved own
  have rt : d.R.rootTy d.st.frames before (.binding d.f.act x) = some a := by
    obtain ⟨_, frames⟩ := d.running.2.2.2.2.2
    simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, decl]
  have full : holdsFitExcept d.R.tc before a (Place.binding d.f.act x) [] = true := by
    cases first with
    | @call fn xs writes name pending =>
      have same := keep before (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
      have fit : holdsFitExcept d.R.tc d.store a (Place.binding d.f.act x) [] = true := by
        rw [pending] at after
        cases name with
        | none => exact after
        | some y =>
          by_cases eq : y = x
          · subst y
            exact callResultArgumentFit d last (by simp [pending]) decl live passed loc root
          · simpa [holdsFitExcept, exemptUnder, Place.covers, Place.binding, eq, Ne.symm eq] using after
      simpa only [holdsFitExcept, same] using fit
    | update pending snapshot read pos fit =>
      apply read.bindingFit pos fit rt
      rw [pending, holdsFitExcept, keep _ snapshot] at after
      exact after
  refine ⟨?_, full, by simp [typedAt, typeUnder, Place.binding, Place.covers, rt]⟩
  obtain ⟨_, path, _⟩ := cut.2.2
  have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
  have active := bound d.f.act x (holds_of_holdsFitExcept_nil full)
  simp [Store.placeExists, Place.binding, Store.rootExists, active]

/-- At a reference argument the earlier part of the event can contain
a marked take. From its snapshot onwards every move is whole. -/
private theorem CheckedCall.evaluation
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (i : Nat) (snapshot : d.snapshot (argumentStart d.context (d.captures d.node.evs.dropLast) e +
      (earlierAccesses d.context (d.captures d.node.evs.dropLast).input (callActuals e) i).length) = some now) :
    let a := d.captures d.node.evs.dropLast
    let n := argumentStart d.context a e + (earlierAccesses d.context a.input (callActuals e) i).length
    CallReplay.Evaluation d (d.R.rootTy d.st.frames now) a.accesses n
      (RowEvent.accesses d.events).length before now d.store := by
  obtain ⟨start, limit⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee i
  have init := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
  have noBegin := callBeginsNothing (d := d) last callee
  have first : CallReplay.Interval d _ _ before now :=
    ⟨init, snapshot, Nat.le_trans start (Nat.le_add_right _ _), limit⟩
  refine ⟨first, ⟨snapshot, path.storeBefore, limit, Nat.le_refl _⟩, ?_, ?_⟩
  · intro x lo hi
    have roots : d.R.rootTy d.st.frames x.before = d.R.rootTy d.st.frames now :=
      (spanTypes (d := d) noBegin
        ⟨init, x.path.storeBefore, lo, Nat.le_trans (Nat.le_of_lt hi) limit⟩).trans
        (spanTypes (d := d) noBegin first).symm
    rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee x lo with
      read | ⟨_, _, _, _, _, _, _, _, _, take⟩ | ⟨_, _, _, take⟩
    · exact .inl read
    · exact .inr ⟨take.put, take.source roots⟩
    · exact .inr ⟨take.put, take.source roots⟩
  · intro x lo _
    rcases h.writtenMove (d := d) last callee x (Nat.le_trans (Nat.le_add_right _ _) lo) with
      read | ⟨name, _, _, binding, put⟩
    · exact .inl read
    · exact .inr ⟨by rw [binding]; rfl, put⟩

/-- A single comparison store for all arguments, even if a later move
or the callee's write invalidates the holder used by this argument.
Its formation checks are taken at its own snapshot. -/
private theorem CheckedCall.argumentBefore
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    {i : Nat} {name : String} {p : RPlace Ty} {t : Ty} {v : Held}
    (actual : (callActuals e)[i]? = some (.ref p))
    (param : cb.params[i + callOffset e]? = some (name, t, BindMode.ref))
    (typed : TypedArgument d.context t p)
    (arg : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) p v) :
    resolveFormation d.context (d.R.val d.m d.f) before d.f.act [] p = v.sel? ∧
      ArgumentWalk d.context (d.R.val d.m d.f) before d.f.act p v := by
  obtain ⟨now, z, snapshot, source, _⟩ := d.toRowRun.referenceSource last callee body actual param
  have origin := h.origin actual typed arg
  have eval := h.evaluation (d := d) last callee cut i snapshot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  exact (origin.replay (d := d) cut eval law source arg).2

/-- Both a normal move and a marked take are apart from the final
selection of a reference argument. A range is compared with its base
as well as its elements, including when that list is empty. -/
private theorem CheckedCall.argumentEdits {G : TargetMap} {l : Loc Ty} {x : Sel} {p : RPlace Ty}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    (arg : Arg.ref p ∈ callActuals e)
    (loc : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (right : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x) :
    CallReplay.During d (d.captures d.node.evs.dropLast).accesses (RowEvent.accesses d.events).length
      (fun a => a.before = a.after ∨
        (RowKept.Edit a.before a.after a.access.place ∧ (Sel.one a.access.place).beside x)) := by
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  obtain ⟨pairs, empty⟩ := lastCallChecks formed apart last callee
  intro a lo _
  rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee a lo with
    read | ⟨index, _, _, q, f, xs, writes, eq, mark, take⟩ | ⟨q, member, _, take⟩
  · exact .inl read
  · subst e
    have atNode : nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
      simp [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, d.atNode, RowRun.context, ctxAt]
    have ready := updateReady (accepted_last_event d.reached.1.1 atNode last)
    obtain ⟨r, hr, sel, mem, left⟩ :=
      CallAccess.selectedTake (d := d) (split_last last) cut good shared ready index take
    have consume : (true, q) ∈ (Ev.update q f xs writes).argPlaces d.context := by
      simp [Ev.argPlaces, mark]
    have pass : (false, p) ∈ (Ev.update q f xs writes).argPlaces d.context :=
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨.ref p, arg, rfl⟩)
    have sep := moveApart (c := d.context) pairs consume pass r hr l loc
    have clear := (RowComparison.compare facts left right).2.2 (by simp [overlapsLoc]; exact sep)
    refine .inr ⟨.inr ⟨none, take.put⟩, ?_, ?_, ?_⟩
    · intro w hw
      rw [List.mem_singleton.mp hw]
      exact clear.1 _ mem
    · intro w hw
      rw [List.mem_singleton.mp hw]
      exact clear.2.1 _ mem
    · intro _ _ _ hb
      cases hb
  · obtain ⟨t, ty, _⟩ := take.typed
    obtain ⟨name, _, rfl⟩ := h.movedBinding empty member ty
    have left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G
        (.path (wholeOf name)) (.one (Place.binding d.f.act name)) :=
      RowComparison.direct (by simp [wholeOf]) rfl
    have sep := moveVersusRef (c := d.context) pairs arg loc member
    refine .inr ⟨.inr ⟨none, take.put⟩, ?_⟩
    rw [take.binding]
    exact (RowComparison.compare facts left right).2.2 (by simp [overlapsLoc]; exact sep)

/-- The boundary types the selection from the root declarations. A
fitting value supplies the read needed for the frame's type judgment. -/
private theorem TargetAt.of_fit {tc : TypeCells Ty} {rt : Root → Option Ty}
    {q : Place} {t : Ty} (bound : FrameStep.Bound before)
    (addr : RowEdit.addressTy tc before rt q = some t)
    (fit : holdsFitExcept tc before t q [] = true) : TargetAt tc before rt t q := by
  obtain ⟨w, get⟩ := FirstEvent.owned_fit fit
  refine ⟨(rel_placeExists_of_get ?_ get).1, fit, EntriesTyped.typed_of_address addr ⟨_, get⟩⟩
  intro r hr
  cases r with
  | binding act name => exact List.contains_iff_mem.mpr (bound act name hr)
  | _ => rfl

private theorem SelectionAt.of_fit {tc : TypeCells Ty} {rt : Root → Option Ty}
    {x : Sel} {t : Ty} (bound : FrameStep.Bound before)
    (typed : RowEdit.selectionTyped tc before rt t x = true)
    (fit : ∀ q ∈ x.places, ∀ u, RowEdit.addressTy tc before rt q = some u →
      holdsFitExcept tc before u q [] = true) : SelectionAt tc before rt t x := by
  cases x with
  | one q =>
    have addr : RowEdit.addressTy tc before rt q = some t := beq_iff_eq.mp typed
    exact TargetAt.of_fit bound addr (fit q List.mem_cons_self _ addr)
  | elems base es =>
    obtain ⟨_, a, _, _, he, _, elems⟩ := RowEdit.range_types typed
    exact ⟨(Bool.and_eq_true_iff.mp typed).2, a, rangeElem_eq he,
      fun q hq => TargetAt.of_fit bound (elems q hq) (fit q hq _ (elems q hq))⟩

/-- A target in the calling activation is reached from a live owner.
Use the location of the holder itself to find that owner, then the
extended location to exclude moving it during this call. The physical
walk starts in the recovered value, before a possible marked take. -/
private theorem CheckedCall.localHolder {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (initial : FirstOperand d before e)
    (output : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) e).1)
    (row : RowEventsAgreeShared)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (live : LiveTargets.TargetsLive (stateBeforeLast d.context d.input d.node.evs))
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    {g : Holder Ty} {xs : List (StepR Ty)} {l : Loc Ty} {x : Sel} {q : Place} {u : Ty}
    (passed : Arg.ref ⟨.binding g.name, .deref :: xs⟩ ∈ callActuals e)
    (mem : g ∈ (stateBeforeLast d.context d.input d.node.evs).holders)
    (valid : g.invalid = none) (hl : l ∈ g.targets)
    (chosen : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x)
    (target : q ∈ x.places) (addr : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some u)
    (inside : outsideAct d.f.act q ≠ true)
    (ready : SlotsReady d.R.tc before (d.R.rootTy d.st.frames before) q) :
    holdsFitExcept d.R.tc before u q [] = true := by
  obtain ⟨name, hr⟩ : ∃ name, q.root = .binding d.f.act name := by
    cases eq : q.root with
    | binding act name =>
      have same : act = d.f.act := by simpa [outsideAct, eq] using inside
      exact ⟨name, by rw [same]⟩
    | _ => simp [outsideAct, eq] at inside
  have root := localSelectionRoot chosen.resolved chosen.holds target
    (Bool.and_eq_true_iff.mp facts.held).1 hr
  have loc : l.extend xs ∈ resolve (stateBeforeLast d.context d.input d.node.evs)
      ⟨.binding g.name, .deref :: xs⟩ := by
    simp only [resolve, good.holders.lookup mem]
    exact List.mem_map_of_mem hl
  obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp addr
  have rt : d.R.rootTy d.st.frames before (.binding d.f.act name) = some a := by
    rw [← hr]
    exact ha
  have decl : d.b.decl? name = some (a, .own) := by
    obtain ⟨_, frames⟩ := d.running.2.2.2.2.2
    cases hd : d.b.decl? name with
    | none => simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd] at rt
    | some pair =>
      obtain ⟨t, mode⟩ := pair
      cases mode with
      | ref => simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd] at rt
      | own =>
        have eq : t = a := by simpa [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd] using rt
        rw [eq]
  have full := h.localArgument (d := d) last callee cut initial output row passed loc
    ((LiveTargets.root_extend l xs).trans root) decl (live g mem valid l hl name root)
  have whole : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before)
      (Place.binding d.f.act name) = some a := by
    simp [RowEdit.addressTy, Place.binding, rt, RowEdit.route]
  have cover : (Place.binding d.f.act name).covers q = true :=
    ov_covers_iff.mpr ⟨hr, q.path, rfl⟩
  exact (full.follow facts.cells whole cover addr ready).1.fits

/-- Use the holder's actual selection at the last boundary, even for
a reference invalidated by the call. A local or a constant needs only
existence and slot evidence. For an older activation use the fit at
the selected place itself. An empty range needs only its base check. -/
private theorem CheckedCall.argumentRoots {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (initial : FirstOperand d before e)
    (output : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) e).1)
    (row : RowEventsAgreeShared)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (live : LiveTargets.TargetsLive (stateBeforeLast d.context d.input d.node.evs))
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (source : ∀ (g : Holder Ty) (xs : List (StepR Ty)),
      Arg.ref ⟨.binding g.name, .deref :: xs⟩ ∈ callActuals e →
      g ∈ (stateBeforeLast d.context d.input d.node.evs).holders → g.invalid = none →
      .deref ∉ xs → ∀ l ∈ g.targets, ∀ x,
      (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x →
      RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x →
      ∀ q ∈ x.places, ∀ u, RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some u →
        if outsideAct d.f.act q && !q.root.isConstant then holdsFitExcept d.R.tc before u q [] = true
        else before.placeExists q = true ∧ (before.holds q = true ∨
          slotFilled d.R.tc before (d.R.rootTy d.st.frames before) q = true)) :
    ArgumentRoots d.context before (d.R.rootTy d.st.frames before) d.f.act
      (stateBeforeLast d.context d.input d.node.evs) (callActuals e) := by
  constructor
  · intro i x u xs actual decl live nd
    have loc : Loc.path ⟨.binding x, xs⟩ ∈
        resolve (stateBeforeLast d.context d.input d.node.evs) ⟨.binding x, xs⟩ := by
      cases xs with
      | nil => exact List.mem_cons_self
      | cons a xs =>
        cases a <;> first | exact List.mem_cons_self | exact (nd List.mem_cons_self).elim
    exact h.localArgument (d := d) last callee cut initial output row
      (List.mem_of_getElem? actual) loc rfl decl live
  · intro i g t xs actual decl mem valid nd
    change d.b.decl? g.name = some (t, .ref) at decl
    obtain ⟨l, hl, x, lookup, chosen⟩ := RowComparison.holder good shared mem valid
    have passed := List.mem_of_getElem? actual
    have values := source g xs passed mem valid nd l hl x lookup chosen
    obtain ⟨v, root, sel⟩ := Option.bind_eq_some_iff.mp lookup
    have targets : v.targets = some x.places := by
      cases v <;> simp [Held.sel?] at sel <;> subst x <;> rfl
    have hit := List.all_eq_true.mp shared g mem
    simp only [valid, Option.isSome_none, Bool.false_or, root, targets, Bool.and_eq_true,
      Held.qualified, decl, sel] at hit
    obtain ⟨_, path, _⟩ := cut.2.2
    have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
    refine ⟨v, x, root, sel, SelectionAt.of_fit bound hit.1 ?_⟩
    intro q target u addr
    have evidence := values q target u addr
    split at evidence
    · exact evidence
    rename_i here
    have ready := slotsReady_of_exists evidence.1 evidence.2
    cases constant : q.root.isConstant with
    | true => exact (RowContext.constantTarget (d := d) cut facts.cells constant addr ready).1.fits
    | false =>
      exact h.localHolder (d := d) last callee cut initial output row good live facts
        passed mem valid hl chosen target addr (by simpa [constant] using here) ready

/-- What `CheckedCall.argumentRoots` asks of each holder a call passes,
read in the store at the boundary before the call's event: a place in an
older activation holds a fitting value, and any other place exists and
is held or in its storage's window. -/
private def PassedReady (d : RowContext C P Ty) (e : Ev Ty) (before : Store) (G : TargetMap) : Prop :=
  ∀ (g : Holder Ty) (xs : List (StepR Ty)),
    Arg.ref ⟨.binding g.name, .deref :: xs⟩ ∈ callActuals e →
    g ∈ (stateBeforeLast d.context d.input d.node.evs).holders → g.invalid = none →
    .deref ∉ xs → ∀ l ∈ g.targets, ∀ x,
    (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x →
    RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x →
    ∀ q ∈ x.places, ∀ u, RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some u →
      if outsideAct d.f.act q && !q.root.isConstant then holdsFitExcept d.R.tc before u q [] = true
      else before.placeExists q = true ∧ (before.holds q = true ∨
        slotFilled d.R.tc before (d.R.rootTy d.st.frames before) q = true)

/-- The place of a consumed argument is one the call names. -/
private theorem consumed_place {q : RPlace Ty} (callee : e.callee = some (fa, ws))
    (member : Arg.own (.use q .move) ∈ callActuals e) : q ∈ e.places := by
  have operand : Leaf.use q .move ∈ ownOperands (callActuals e) :=
    List.mem_filterMap.mpr ⟨_, member, rfl⟩
  cases e with
  | call => exact RowKeyEdits.operand_place (m := .move) operand
  | update => exact RowKeyEdits.operand_place (m := .move) operand
  | _ => simp [Ev.callee] at callee

/-- The call compared each key set a reference argument depends on with
every argument it consumes (`argSetsApart`) [EFF-5]. -/
private theorem RowContext.consumedApart (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb) {p : RPlace Ty}
    (passed : Arg.ref p ∈ callActuals e) {k : SelectionDep Ty}
    (dep : k ∈ dependenciesOf (stateBeforeLast d.context d.input d.node.evs) p) {q : RPlace Ty}
    (consumed : (true, q) ∈ e.argPlaces d.context) :
    ∀ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) q,
      overlapsLoc d.context.tc d.context.proves l k.selector = false := by
  obtain ⟨_, _, _, _, _, _, _, compared, _⟩ := d.reached.1
  unfold refArgsApart at compared
  have all := atLastEvent (R := d.R) compared d.body d.atNode d.state last
  obtain ⟨rows, writes, row⟩ : ∃ rows writes, e.calledRow d.R.prog = some (rows, writes) := by
    cases e with
    | call f args w dest tail =>
      cases tail with
      | true => simp [Ev.callee] at callee
      | false =>
        simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
        obtain ⟨rfl, _⟩ := callee
        exact ⟨substRow cb args 0, w, by simp [Ev.calledRow, body]⟩
    | update _ f args w =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
      obtain ⟨rfl, _⟩ := callee
      exact ⟨substRow cb args 1, w, by simp [Ev.calledRow, body]⟩
    | _ => simp [Ev.callee] at callee
  simp only [row] at all
  have sets := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).1).1
  unfold argSetsApart at sets
  simp only [List.all_eq_true] at sets
  have reference : p ∈ e.refArgs := by
    cases e with
    | call => exact List.mem_filterMap.mpr ⟨_, passed, rfl⟩
    | update => exact List.mem_filterMap.mpr ⟨_, passed, rfl⟩
    | _ => simp [Ev.callee] at callee
  intro l hl
  have apart := sets p reference k dep q
    (List.mem_append_right _ (List.mem_filterMap.mpr ⟨(true, q), consumed, by simp⟩)) l hl
  exact (Bool.not_eq_true' _).mp apart

/-- The boundary witnesses share the row's targets in the store there. -/
private theorem RowContext.sharedAtCut (d : RowContext C P Ty) (boundaries : RowBoundaryWitnesses)
    {G : TargetMap} {u : Store} {prior : List RowEvent}
    (hg : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store)
      d.b d.f.act G d.input = true)
    (cut : d.boundary d.node.evs.dropLast u prior) :
    targetsShared d.R.tc (d.R.val d.m d.f) u (d.R.rootTy d.st.frames u) d.b d.f.act G
      (stateBeforeLast d.context d.input d.node.evs) = true := by
  unfold stateBeforeLast
  rw [← (d.toRowRun.capturePositions _).2.2.1]
  apply List.all_eq_true.mpr
  intro h hm
  cases hi : h.invalid with
  | some _ => simp
  | none =>
    obtain ⟨w, ⟨root, targets, member, holds, qual, known⟩, below⟩ :=
      boundaries C P Ty d G hg _ _ _ cut h hm hi
    simp only [Option.isSome_none, Bool.false_or, root, targets, Bool.and_eq_true, List.any_eq_true]
    exact ⟨qual, w.loc, member, ⟨holds, known⟩, below⟩

/-- A reference argument reaches the callee with every key set it depends on
live. Each was live at the boundary before the call's event
(`RowBoundarySelected`), and the call's own accesses clear only what it
consumes, which covers none of them: a key set of an argument of the caller
lies outside the activation (`RowKeySets.entry_apart`), and the call compared
every other one with what it consumes [EFF-5, PRE-1]. -/
private theorem CheckedCall.argumentKeysLive
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (boundaries : RowBoundaryWitnesses) (selectedAt : RowBoundarySelected)
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    {i : Nat} {p : RPlace Ty} {v : Held} {t : Ty} (actual : (callActuals e)[i]? = some (.ref p))
    (typed : TypedArgument d.context t p)
    (arg : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) p v) : selectorRootsLive d.store v = true := by
  have passed := List.mem_of_getElem? actual
  have origin := h.origin actual typed arg
  have ready := origin.ready good
  have keys := arg.keys
  have quiet (empty : pathSelectors d.store d.f.act (fun _ => none) p = []) :
      selectorRootsLive d.store v = true := by
    unfold selectorRootsLive
    rw [keys, empty]
    rfl
  cases origin with
  | own x _ xs _ _ nd =>
    apply quiet
    cases xs with
    | nil => rfl
    | cons a _ =>
      cases a with
      | deref => exact absurd List.mem_cons_self nd
      | _ => rfl
  | constant _ _ xs => exact quiet (by cases xs <;> rfl)
  | holder g _ xs hd hg hv _ _ =>
    change v.selectors = ((d.store.root? (.binding d.f.act g.name)).map Held.selectors).getD [] at keys
    cases stored : d.store.root? (.binding d.f.act g.name) with
    | none =>
      unfold selectorRootsLive
      rw [keys, stored]
      rfl
    | some held =>
    rw [stored] at keys
    change v.selectors = held.selectors at keys
    suffices live : selectorRootsLive d.store held = true by
      unfold selectorRootsLive at live ⊢
      rw [keys]
      exact live
    by_cases ref : held.sel? = none
    · cases held with
      | owned => rfl
      | ref => simp [Held.sel?] at ref
      | range => simp [Held.sel?] at ref
    have span : CallReplay.Interval d (d.captures d.node.evs.dropLast).accesses
        (RowEvent.accesses d.events).length before d.store := by
      obtain ⟨start, stop⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee 0
      obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
      exact ⟨(d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1, path.storeBefore,
        Nat.le_trans start (Nat.le_trans (Nat.le_add_right _ _) stop), Nat.le_refl _⟩
    have held0 : before.root? (.binding d.f.act g.name) = some held := by
      refine span.reference ?_ stored ref
      intro a lo _
      rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee a lo with
        read | ⟨_, _, _, _, _, _, _, _, _, take⟩ | ⟨_, _, _, take⟩
      · exact .inl read
      · exact .inr take.put
      · exact .inr take.put
    have stEq : (d.captures d.node.evs.dropLast).input = stateBeforeLast d.context d.input d.node.evs :=
      (d.toRowRun.capturePositions _).2.2.1
    have hg' : g ∈ (d.captures d.node.evs.dropLast).input.holders := by
      rw [stEq]
      exact hg
    obtain ⟨w, sel, _, _, live⟩ := (selectedAt C P Ty d _ _ _ cut).2 g hg' hv
    obtain rfl : held = w.held := Option.some.inj (held0.symm.trans sel.root)
    have events : d.node.evs = d.node.evs.dropLast ++ [e] := split_last last
    have hp : d.node.evs.dropLast <+: d.node.evs := ⟨[e], events.symm⟩
    have inNode : e ∈ d.node.evs := by
      rw [events]
      exact List.mem_append_right _ List.mem_cons_self
    have noBegin : ∀ e' ∈ d.node.evs, ∀ n p guard, e' ≠ .atomicBegin n p guard := by
      intro e' he n p guard eq
      subst eq
      rw [d.toRowRun.atomic_only he] at last
      obtain rfl := Option.some.inj last
      simp [Ev.callee] at callee
    obtain ⟨G, shared⟩ := d.shared
    have keyed := RowKeySets.boundaries_keyed d shared noBegin _ _ _ cut
    have targets : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
        d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true :=
      d.sharedAtCut boundaries shared.1 cut
    obtain ⟨facts, roots⟩ := d.comparisonAt cut
    apply List.all_eq_true.mpr
    intro q hq
    apply span.forward (fun s => selectorBacked (s.get? q) = true) (List.all_eq_true.mp live q hq)
    intro a lo _ backed
    by_cases same : a.before = a.after
    · rw [← same]
      exact backed
    rcases RowKept.edit_of_advance a.advance with eq | ⟨writes, edit, _⟩
    · exact absurd eq same
    suffices misses : a.access.place.covers q = false from
      (edit.head (by rw [misses]; exact Bool.false_ne_true)).backed backed
    rcases keyed g hg' hv w.held held0 q hq with entry | selects
    · exact RowKeySets.entry_apart d shared.2.2 a writes entry
    have found := good.holders.lookup hg
    have holder : holderOf d.context ⟨.binding g.name, .deref :: xs⟩ = some g.name := by
      simp [holderOf, Body.isRef, hd]
    obtain ⟨k, hk, _, u, vals, reads⟩ := StateLanding.hasSet_deps holder found selects
    have factsAt : RowComparison.Facts d.R.tc d.context.proves u d.m.store before d.f.act :=
      ⟨facts.cells, facts.held, RowKeyEdits.answers_under d vals, fun _ _ _ _ ha hx hy =>
        RowComparison.compared (RowKeyEdits.comparisons_under d u before (StatesApart.at_boundary d cut)) ha (hx.comparedAt roots)
          (hy.comparedAt roots)⟩
    have apart {r : RPlace Ty} {l : Loc Ty} {x : Sel} (consumed : (true, r) ∈ e.argPlaces d.context)
        (named : r ∈ e.places) (hl : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) r)
        (left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x)
        (mem : a.access.place ∈ x.places) : a.access.place.covers q = false := by
      have plain := SelectorIdentities.resolved (RowKeyEdits.prefix_separate d.toRowRun hp)
        (SelectorIdentities.headName_place (RowKeyEdits.node_named d.toRowRun e inNode) named) l
        (by rw [stEq]; exact hl)
      have clear := (RowComparison.compare factsAt (RowKeyEdits.selected_plain plain vals q left)
        (RowComparison.selected (RowKeyEdits.reads_selects (KeySets.reads_iff.mp reads)))).2.2
          (RowContext.consumedApart (d := d) last callee body passed hk consumed l hl)
      have one := clear.1 _ mem q (List.mem_singleton_self _)
      cases hit : a.access.place.covers q with
      | false => rfl
      | true => simp [Place.overlaps, hit] at one
    rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee a lo with
      read | ⟨index, _, _, r, f, xs', ws', eq, mark, take⟩ | ⟨r, member, _, take⟩
    · exact absurd read same
    · subst e
      have atNode : nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
        simp [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, d.atNode, RowRun.context, ctxAt]
      have ready := updateReady (accepted_last_event d.reached.1.1 atNode last)
      obtain ⟨l, hl, x, mem, left⟩ :=
        CallAccess.selectedTake (d := d) (split_last last) cut good targets ready index take
      exact apart (by simp [Ev.argPlaces, mark]) (List.mem_append.mpr (.inl List.mem_cons_self)) hl left mem
    · have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
      have empty := (lastCallChecks formed (d.reached.comparedArguments d.body d.atNode d.state) last callee).2
      obtain ⟨_, ty, _⟩ := take.typed
      obtain ⟨name, _, rfl⟩ := h.movedBinding empty member ty
      have left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G
          (.path (wholeOf name)) (.one (Place.binding d.f.act name)) :=
        RowComparison.direct (by simp [wholeOf]) rfl
      have consumed : (true, wholeOf name) ∈ e.argPlaces d.context := by
        cases e with
        | call => exact List.mem_filterMap.mpr ⟨_, member, by simp⟩
        | update => exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, member, by simp⟩)
        | _ => simp [Ev.callee] at callee
      exact apart consumed (consumed_place callee member) (by simp [resolve, wholeOf]) left
        (by rw [take.binding]; exact List.mem_singleton_self _)

/-- Start the full-fit walk before any argument is evaluated and
transport only its final selection across the reads and clears. -/
private theorem CheckedCall.valuesAtCall {G : TargetMap} {fresh : ActId}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (boundaries : RowBoundaryWitnesses) (selectedAt : RowBoundarySelected) (seq : d.R.prog.sequential = true)
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    (bind : EntryBindings cb d.store fresh args)
    (roots : ArgumentRoots d.context before (d.R.rootTy d.st.frames before) d.f.act
      (stateBeforeLast d.context d.input d.node.evs) (callActuals e)) :
    ArgumentValues d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb args := by
  rw [Realized.rootTy_store seq _ d.store before]
  refine h.values bind ?_ (fun i p t v actual typed arg =>
    h.argumentKeysLive (d := d) boundaries selectedAt last callee body cut good actual typed arg)
  intro i name p t v actual param typed arg
  obtain ⟨formed, path⟩ := h.argumentBefore (d := d) last callee body cut actual param typed arg
  have ref := h.reference facts.cells roots
    (RowContext.constantsBefore (d := d) cut (List.mem_of_getElem? d.body)) actual typed arg path
  obtain ⟨nd, valid⟩ := (h.origin actual typed arg).ready good
  obtain ⟨x, hx, _⟩ := arg.walk.concrete
  obtain ⟨l, hl, right⟩ := RowComparison.operand (c := d.context) good shared nd valid (formed.trans hx)
  obtain ⟨start, limit⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee 0
  obtain ⟨_, _, _, finish, _⟩ := d.finalBoundary
  have first := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  exact ref.advance (r := d) (i := (d.captures d.node.evs.dropLast).accesses)
    (j := (RowEvent.accesses d.events).length) hx
    ⟨first, finish.storeBefore, Nat.le_trans start (Nat.le_trans (Nat.le_add_right _ _) limit), Nat.le_refl _⟩
    (h.argumentEdits (d := d) last callee cut good shared facts (List.mem_of_getElem? actual) hl right)

private theorem CheckedCall.rowBefore
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    (entry : RowEntry) (i : Nat) (p : RPlace Ty) (v : Held)
    (row : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb (callActuals e) (callOffset e) entry i p v) :
    resolveFormation d.context (d.R.val d.m d.f) before d.f.act [] p = v.sel? := by
  obtain ⟨_, param, typed⟩ := row.param
  exact (h.argumentBefore (d := d) last callee body cut row.actual param typed row.selection).1

end

/-- Before a call invalidates any holder, keep the same witness for both
the known prefix and the walk from its captured target. -/
private theorem RowContext.sharedBeforeLast (d : RowContext C P Ty)
    (boundaries : RowBoundaryWitnesses) {e : Ev Ty} (last : d.node.evs.getLast? = some e) :
    ∃ (G : TargetMap) (u : Store) (prior : List RowEvent),
      targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store)
        d.b d.f.act G d.input = true ∧
      d.boundary d.node.evs.dropLast u prior ∧
      Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs) ∧
      targetsShared d.R.tc (d.R.val d.m d.f) u (d.R.rootTy d.st.frames u) d.b d.f.act G
        (stateBeforeLast d.context d.input d.node.evs) = true ∧
      RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store u d.f.act ∧
      ∀ name, rootSel u d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
  obtain ⟨G, hg⟩ := d.shares
  have hp : d.node.evs.dropLast <+: d.node.evs := ⟨[e], (split_last last).symm⟩
  obtain ⟨u, prior, cut⟩ := d.toRowRun.boundary_exists _ hp
  refine ⟨G, u, prior, hg, cut, ?_, d.sharedAtCut boundaries hg cut, d.comparisonAt cut⟩
  unfold stateBeforeLast
  rw [← (d.toRowRun.capturePositions _).2.2.1]
  exact RowEdit.prefix_good (d := d.toRowRun) hp

/-! ### The call projection -/

omit [DecidableEq Ty] in
/-- The written arguments and offset `RowCallApart` reads off an event that
calls are those the event's call checks. -/
private theorem callee_actuals {e : Ev Ty} {args : List (Arg Ty)} {off : Nat}
    (h : match (generalizing := false) e with
      | .call _ actual _ _ false => args = actual ∧ off = 0
      | .update _ _ actual _ => args = actual ∧ off = 1
      | _ => False) : args = callActuals e ∧ off = callOffset e := by
  cases e with
  | call f xs ws d tail =>
    cases tail with
    | true => exact h.elim
    | false => exact h
  | update p f xs ws => exact h
  | _ => exact h.elim

/-- A store has bindings of finitely many activations. -/
private theorem unused_act (store : Store) :
    ∃ act : ActId, ∀ x v, (Root.binding act x, v) ∉ store.roots := by
  have bound : ∃ n : Nat, ∀ a x v, (Root.binding a x, v) ∈ store.roots → a.2 < n := by
    generalize store.roots = rs
    induction rs with
    | nil => exact ⟨0, fun _ _ _ h => by cases h⟩
    | cons r rs ih =>
      obtain ⟨n, h⟩ := ih
      obtain ⟨root, held⟩ := r
      let m := match root with
        | .binding a _ => a.2 + 1
        | _ => 0
      refine ⟨n + m, fun a x v hm => ?_⟩
      rcases List.mem_cons.mp hm with eq | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        show a.2 < n + (a.2 + 1)
        omega
      · exact Nat.lt_of_lt_of_le (h a x v hm) (Nat.le_add_right _ _)
  obtain ⟨n, h⟩ := bound
  exact ⟨([], n), fun x v hm => Nat.lt_irrefl _ (h _ x v hm)⟩

/-- What the step of a row that ends in a call checks of the values it
passes, read from the row itself. The activation the values are bound in is
any the store does not use. -/
private theorem RowContext.checkedCall (d : RowContext C P Ty) {entry resume : P}
    {bindings : List (String × Held)} {dests : List Place} {e : Ev Ty} {fa : Nat}
    {ws : List (RPlace Ty)} {cb : Body Ty}
    (ctl : d.ctl = .call entry bindings dests resume) (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb) :
    (∃ fresh, EntryBindings cb d.store fresh bindings) ∧
      CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
        (stateBeforeLast d.context d.input d.node.evs) cb bindings (callActuals e) (callOffset e) := by
  have args := (stepLeaves_parts d.stepChecks.2).callArgsMatch
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at args ctrl
  obtain ⟨_, fa', e', ws', _, _, _, last', callee', names⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  have same : e' = e := Option.some.inj (last'.symm.trans last)
  rw [same] at callee'
  have target : fa' = fa := (Prod.mk.inj (Option.some.inj (callee'.symm.trans callee))).1
  rw [target] at names
  obtain ⟨accepted, _, _, typed, _, _, _, _, namesOk, measures, _⟩ := d.reached.1
  have kept : argsKeepMeasures (stateBeforeLast d.context d.input d.node.evs) (callActuals e) = true := by
    unfold measuresKept at measures
    have ok := atLastEvent (R := d.R) measures d.body d.atNode d.state last
    cases e with
    | call => exact ok
    | update => exact (Bool.and_eq_true_iff.mp ok).2
    | _ => rfl
  obtain ⟨copies, _, checked⟩ := checked_call (c := d.context) last callee body
    (typed_last_event typed d.body d.atNode last) kept
    (accepted_last_event accepted d.toRowRun.nodeAtRow last) args
  have mem := List.mem_of_getElem? body
  simp only [body, Option.map_some, Option.getD_some] at names
  obtain ⟨fresh, free⟩ := unused_act d.store
  exact ⟨⟨fresh, free, boundNames_nodup namesOk mem, names, copies, bound_not_arg namesOk mem⟩, checked⟩

/-- A structural write a callee may make through its row is a proper prefix
of no selection of a holder that survives the call. The call checks REF-2's
question between their locations, and both locations select what the row left
in the store at the boundary before the call. The program may run atomic
statements and start strands. -/
theorem rowCallApart : RowCallApart := by
  intro C P Ty _ _ d e fa off i cb args ws entry bindings dest resume r p v h held c a
    ctl last callee body shape actual bound mem _ _ before _ valid root _ tests q hq
  obtain ⟨rfl, rfl⟩ := callee_actuals shape
  obtain ⟨⟨fresh, bind⟩, call⟩ := d.checkedCall ctl last callee body
  obtain ⟨_, formed, _⟩ := d.reached.1
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  obtain ⟨i', p', v', row, _, bound'⟩ :=
    call.rowActual (e := r) bind (rowParameter rows (List.mem_of_getElem? body) mem)
  have index : i' = i := by
    have names : (bindings.map Prod.fst).Nodup := bind.names.symm ▸ bind.distinct
    have left : (bindings.map Prod.fst)[i' + callOffset e]? = some r.path.param := by
      rw [List.getElem?_map, bound']
      rfl
    have right : (bindings.map Prod.fst)[i + callOffset e]? = some r.path.param := by
      rw [List.getElem?_map, bound]
      rfl
    have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp left).1 names).mp
      (left.trans right.symm)
    omega
  subst i'
  have place : p' = p := Arg.ref.inj (Option.some.inj (row.actual.symm.trans actual))
  subst p'
  have value : v' = v := (Prod.mk.inj (Option.some.inj (bound'.symm.trans bound))).2
  subst v'
  obtain ⟨G, u, prior, _, cut, good, shared, facts, _⟩ :=
    d.sharedBeforeLast RowShares.rowBoundaryWitnesses last
  have atBoundary := call.rowBefore (d := d) last callee body cut r i p v row
  obtain ⟨l, hl, y, hy, left⟩ := row.operand call good shared atBoundary hq
  obtain ⟨t, ht, z, now, right⟩ := RowComparison.holder good shared before valid
  cases sel : held.sel? with
  | none =>
    cases held with
    | owned => exact ⟨fun _ m => by simp [Held.targets] at m, fun _ m => by simp [Held.base] at m⟩
    | ref => cases sel
    | range => cases sel
  | some z' =>
    have earlier := RowContext.holderBefore (d := d) (root := .binding d.f.act h.name) (y := z')
      last callee cut (by rw [root]; exact sel)
    have eq : z = z' := Option.some.inj (now.symm.trans earlier)
    subst z'
    have apart := (RowComparison.compare facts left right).1 (tests l hl t ht)
    have same : held.targets.getD [] = z.places ∧ held.base = z.base? := by
      cases held with
      | owned => cases sel
      | ref => cases sel; exact ⟨rfl, rfl⟩
      | range => cases sel; exact ⟨rfl, rfl⟩
    rw [same.1, same.2]
    exact ⟨apart.1 q hy, apart.2 q hy⟩

/-- Part 5c4e: the node induction's witnesses, the running frame's map, the
tests at two covers of one identity and the call projection. -/
theorem rowSharingInduction : RowSharingInduction :=
  fun _ _ _ _ _ _ =>
    ⟨RowShares.rowBoundaryWitnesses, RowShares.rowKeepsSharing, RowShares.rowCoversApart, rowCallApart⟩

/-- Whether a place lies outside an activation depends on its root alone. -/
private theorem outsideAct_of_root {act : ActId} {p q : Place} (h : p.root = q.root) :
    outsideAct act p = outsideAct act q := by
  unfold outsideAct
  rw [h]

private theorem outside_root {act : ActId} {q : Place} (h : outsideAct act q = true) (y : String) :
    q.root ≠ .binding act y := by
  intro eq
  simp [outsideAct, eq] at h

/-- Holes of other roots exempt nothing. -/
private theorem exempt_apart {q : Place} {holes : List Place} (apart : ∀ H ∈ holes, H.root ≠ q.root) :
    exemptUnder q holes = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro H hH
  have outer : q.covers H = false :=
    Bool.eq_false_iff.mpr fun c => apart H hH (ov_covers_iff.mp c).1
  have inner : H.covers q = false :=
    Bool.eq_false_iff.mpr fun c => apart H hH (ov_covers_iff.mp c).1.symm
  simp [outer, inner]

/-- Where no hole covers the place, no exemption is the place itself. -/
private theorem exempt_free {q : Place} {holes : List Place}
    (apart : ∀ H ∈ holes, H.covers q = false) : (exemptUnder q holes).contains [] = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨H, hH, hf⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
  have hq := apart H hH
  simp only [hq, Bool.false_eq_true, ↓reduceIte] at hf
  split at hf
  · rename_i under
    obtain ⟨same, rest, eq⟩ := ov_covers_iff.mp under
    have hd := Option.some.inj hf
    rw [← eq, List.drop_left] at hd
    subst hd
    have self : H = q := by
      obtain ⟨r, p⟩ := H
      obtain ⟨r', p'⟩ := q
      simp only [List.append_nil] at eq
      simp only [Place.mk.injEq]
      exact ⟨same, eq.symm⟩
    rw [self, ov_covers_refl] at hq
    cases hq
  · cases hf

private theorem holdsFitExcept_congr {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    {holes holes' : List Place} (h : exemptUnder q holes = exemptUnder q holes') :
    holdsFitExcept tc s t q holes = holdsFitExcept tc s t q holes' := by
  unfold holdsFitExcept
  rw [h]

private theorem holdsFitExcept_root {tc : TypeCells Ty} {s s' : Store} {t : Ty} {q : Place}
    {holes : List Place} (same : s.root? q.root = s'.root? q.root) :
    holdsFitExcept tc s t q holes = holdsFitExcept tc s' t q holes := by
  unfold holdsFitExcept
  rw [StateProof.get?_of_same_root q same]

/-- A hole neither above nor below the place exempts nothing there. -/
private theorem holdsFitExcept_drop {tc : TypeCells Ty} {s : Store} {t : Ty} {q H : Place}
    {holes : List Place} (outer : q.covers H = false) (inner : H.covers q = false) :
    holdsFitExcept tc s t q (H :: holes) = holdsFitExcept tc s t q holes := by
  apply holdsFitExcept_congr
  simp only [exemptUnder, List.filterMap_cons, outer, inner, Bool.false_eq_true, ↓reduceIte]

private theorem read_fit {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    (h : holdsFitExcept tc s t q [] = true) :
    ∃ w, s.get? q = some (.owned w) ∧ fitsTy tc t w = true := by
  obtain ⟨w, get⟩ := FirstEvent.owned_fit h
  refine ⟨w, get, ?_⟩
  simpa [holdsFitExcept, exemptUnder, get, fitsTy, fitsTyExcept] using h

/-- A place no hole covers holds an owned value where it fits. -/
private theorem read_of_free {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place} {holes : List Place}
    (h : holdsFitExcept tc s t q holes = true) (free : (exemptUnder q holes).contains [] = false) :
    ∃ w, s.get? q = some (.owned w) := by
  unfold holdsFitExcept at h
  simp only [free, Bool.false_or] at h
  cases hg : s.get? q with
  | none => simp [hg] at h
  | some held => cases held <;> first | exact ⟨_, rfl⟩ | simp [hg] at h

/-- The place of a fitting selection, typed as the selection is. -/
private theorem selFits_member {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {holes : List Place}
    {t : Ty} {x : Sel} {q : Place} (fit : selFitsExcept tc s holes t (some x) = true)
    (typed : RowEdit.selectionTyped tc s rt t x = true) (mem : q ∈ x.places) :
    ∃ a, RowEdit.addressTy tc s rt q = some a ∧ holdsFitExcept tc s a q holes = true := by
  cases x with
  | one p =>
    have eq : q = p := List.mem_singleton.mp mem
    subst eq
    exact ⟨t, beq_iff_eq.mp typed, fit⟩
  | elems b es =>
    obtain ⟨_, a, _, _, he, _, elems⟩ := RowEdit.range_types typed
    simp only [selFitsExcept, he] at fit
    exact ⟨a, elems q mem, List.all_eq_true.mp fit q mem⟩

/-- Fill the holes strictly inside a place with the fitting values they
hold, one at a time, and drop each hole apart from it. -/
private theorem fillNested {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty} {q : Place}
    {act : ActId} {name : String} (root : q.root = .binding act name) (here : typedAt tc s rt t q = true)
    (addr : RowEdit.addressTy tc s rt q = some t) :
    ∀ holes : List Place, (∀ H ∈ holes, H.covers q = false) →
      (∀ H ∈ holes, q.covers H = true → ∃ e w, pendingPosition tc s rt e H = true ∧
        s.get? H = some (.owned w) ∧ fitsTy tc e w = true) →
      holdsFitExcept tc s t q holes = true → holdsFitExcept tc s t q [] = true
  | [], _, _, fit => fit
  | H :: rest, apart, inner, fit => by
    have tail := fillNested root here addr rest (fun K hK => apart K (List.mem_cons_of_mem _ hK))
      (fun K hK => inner K (List.mem_cons_of_mem _ hK))
    by_cases under : q.covers H = true
    · obtain ⟨e, w, pos, get, fits⟩ := inner H List.mem_cons_self under
      have rootH : H.root = .binding act name := (ov_covers_iff.mp under).1.trans root
      exact tail (CallFill.fill (show RowKept.Edit s s H from Or.inl rfl) rootH pos get fits here
        (fun _ _ => addr) (fun cover => by rw [apart H List.mem_cons_self] at cover; cases cover) fit)
    · rw [holdsFitExcept_drop (Bool.eq_false_iff.mpr under) (apart H List.mem_cons_self)] at fit
      exact tail fit

/-- A begin's waiting binder waits for a captured state. -/
private theorem waitingBinder_state {P : Type} {ctl : Control P} {node : Node Ty} {x : String} {q : Place}
    (h : ctl.waitingBinder node = some (x, q)) : ∃ o, q.root = .state o := by
  cases ctl with
  | atomicBegin o _ _ =>
    simp only [Control.waitingBinder] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨o, rfl⟩
    · cases h
  | _ => simp [Control.waitingBinder] at h

/-- The open statement's state is a captured state. -/
private theorem openState_state {b : Body Ty} {j : Nat} {s : Store} {act : ActId} {q : Place}
    (h : b.openState j s act = some q) : ∃ o, q.root = .state o := by
  unfold Body.openState at h
  obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp h
  unfold boundState at hx
  split at hx
  · obtain rfl := Option.some.inj hx
    exact ⟨_, rfl⟩
  · cases hx

/-- The content exemptions of a selection beyond the row's holes are
captured states. -/
private theorem selectionHoles_state {P : Type} {entry : Store} {b : Body Ty} {act : ActId} {j : Nat}
    {node : Node Ty} {ctl : Control P} {name : String} {H : Place}
    (h : H ∈ selectionHoles entry b act j node ctl name) :
    H ∈ rowHoles entry b act ctl.pendingDest ∨ ∃ o, H.root = .state o := by
  unfold selectionHoles at h
  rcases List.mem_append.mp h with h | h
  · exact .inl h
  · right
    have opened (hq : H ∈ (b.openState j entry act).toList) : ∃ o, H.root = .state o := by
      cases ho : b.openState j entry act with
      | none => simp [ho] at hq
      | some q =>
        simp only [ho, Option.toList_some, List.mem_singleton] at hq
        subst hq
        exact openState_state ho
    unfold referentHoles at h
    split at h
    · exact opened h
    · rename_i x q hw
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact waitingBinder_state hw
        · exact opened h
      · exact opened h

/-- A reached entry target holds a value of the shape its parameter's type
gives, typed so, where the row ends, but at the places its control writes
later: the row's own agreement gives both. -/
private theorem RowContext.entryTargetAt (d : RowContext C P Ty) (row : RowEventsAgreeShared)
    {E : Place} (hole : E ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ t, typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) t E = true ∧
      holdsFitExcept d.R.tc d.store t E d.ctl.pendingDest = true := by
  have ag := row C P Ty d.R d.m d.strand d.st d.f d.fn d.j d.b d.node d.input d.output
    d.store d.events d.ctl d.reached d.running d.point d.body d.atNode d.ordinary
    d.state d.out d.agrees d.shared d.result
  simp only [frameAgrees, fitsIn, refsTyped, Bool.and_eq_true] at ag
  have fit := ag.1.1.1.1.2
  have typed := ag.1.2.1.2.1
  simp only [entryTargetsFit] at fit
  simp only [entriesTyped] at typed
  simp only [rowHoles, List.nil_append, List.mem_flatMap] at hole
  obtain ⟨⟨x, t, mode⟩, param, here⟩ := hole
  dsimp only at here
  split at here
  · rename_i reached
    obtain ⟨isRef, inRow⟩ := Bool.and_eq_true_iff.mp reached
    obtain rfl : mode = .ref := beq_iff_eq.mp isRef
    have own : (BindMode.ref == BindMode.own) = false := by decide
    have entry := List.all_eq_true.mp fit (x, t, .ref) param
    simp only [own, inRow, Bool.not_true, Bool.false_or] at entry
    have roots := (d.comparisonAt d.finalBoundary).2 x
    rw [roots] at entry
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp param
    have lt := (List.getElem?_eq_some_iff.mp hk).1
    have ty := List.all_eq_true.mp typed k (List.mem_range.mpr lt)
    simp only [hk, inRow, Bool.not_true, Bool.false_or, Bool.and_eq_true] at ty
    unfold heldTargets at here
    cases hr : d.m.store.root? (.binding d.f.act (entryName x)) with
    | none => simp [hr] at here
    | some held =>
      cases held with
      | owned _ => simp [hr, Held.targets] at here
      | ref p =>
        simp only [hr, Option.bind_some, Held.targets, Option.getD_some, List.mem_singleton] at here
        subst here
        have selE : rootSel d.m.store d.f.act (.refParam x) = some (.one E) := by
          simp only [rootSel, hr]
        obtain ⟨held', root', sel'⟩ := rootSel_ref_held (roots.trans selE)
        obtain ⟨ks, rfl⟩ : ∃ ks, held' = .ref E ks := by
          cases held' with
          | owned => simp [Held.sel?] at sel'
          | ref q ks => exact ⟨ks, by simpa [Held.sel?] using sel'⟩
          | range => simp [Held.sel?] at sel'
        rw [selE] at entry
        simp only [selFitsExcept] at entry
        simp only [bindingTyped, root'] at ty
        exact ⟨t, ty.1, entry⟩
      | range base es =>
        simp only [hr, Option.bind_some, Held.targets, Option.getD_some] at here
        have selE : rootSel d.m.store d.f.act (.refParam x) = some (.elems base es) := by
          simp only [rootSel, hr]
        obtain ⟨held', root', sel'⟩ := rootSel_ref_held (roots.trans selE)
        obtain ⟨ks, rfl⟩ : ∃ ks, held' = .range base es ks := by
          cases held' with
          | owned => simp [Held.sel?] at sel'
          | ref => simp [Held.sel?] at sel'
          | range b' es' ks => exact ⟨ks, by simpa [Held.sel?] using sel'⟩
        rw [selE] at entry
        simp only [selFitsExcept] at entry
        cases he : d.R.tc.rangeElem? t with
        | none => simp [he] at entry
        | some a =>
          simp only [he, List.all_eq_true] at entry
          simp only [bindingTyped, root', rangeElem_eq he, List.all_eq_true] at ty
          exact ⟨a, ty.1 E here, entry E here⟩
  · cases here

/-- A reached entry target outside the activation holds a value of the
shape its parameter's type gives, typed so, in any store that keeps its
root as the row leaves it, where the pending destinations of the step lie
in the activation. -/
private theorem RowContext.entryTarget (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
    (row : RowEventsAgreeShared) (dests : ∀ t ∈ d.ctl.pendingDest, outsideAct d.f.act t = false)
    {E : Place} (hole : E ∈ rowHoles d.m.store d.b d.f.act []) (outside : outsideAct d.f.act E = true)
    {s : Store} (same : d.store.root? E.root = s.root? E.root) :
    ∃ t, typedAt d.R.tc s (d.R.rootTy d.st.frames s) t E = true ∧
      holdsFitExcept d.R.tc s t E [] = true := by
  obtain ⟨t, typed, fit⟩ := d.entryTargetAt row hole
  have apart : ∀ H ∈ d.ctl.pendingDest, H.root ≠ E.root := fun H hH eq => by
    have inside := dests H hH
    rw [outsideAct_of_root eq, outside] at inside
    cases inside
  have noDest : holdsFitExcept d.R.tc d.store t E d.ctl.pendingDest = holdsFitExcept d.R.tc d.store t E [] :=
    holdsFitExcept_congr (by rw [exempt_apart apart]; rfl)
  rw [Realized.rootTy_store seq d.st.frames s d.store]
  exact ⟨t, (CallFill.typed_root same.symm).trans typed,
    (holdsFitExcept_root same.symm).trans (noDest.symm.trans fit)⟩

/-- A place strictly inside the place a take cleared has no typed
position after the take: the walk to it reads the cleared value. -/
private theorem taken_untyped {tc : TypeCells Ty} {rt : Root → Option Ty} {s t : Store} {dest E : Place}
    {act : ActId} {name : String} {ty u : Ty}
    (root : dest.root = .binding act name) (take : s.put dest none = some t)
    (there : typedAt tc t rt ty dest = true) (under : dest.covers E = true) (ne : E ≠ dest)
    (typed : typedAt tc t rt u E = true) : False := by
  obtain ⟨same, l, path⟩ := ov_covers_iff.mp under
  obtain ⟨a, decl, walkD⟩ := RowKept.typed_binding root there
  obtain ⟨a', decl', walkE⟩ := RowKept.typed_binding (same.trans root) typed
  rw [same, decl] at decl'
  cases decl'
  rw [same, ← path, RowKept.walk_suffix l dest.path walkD] at walkE
  have self : Place.below ⟨dest.root, []⟩ dest.path = dest := by cases dest; rfl
  rw [self] at walkE
  cases l with
  | nil =>
    apply ne
    obtain ⟨r, x⟩ := E
    obtain ⟨r', y⟩ := dest
    simp only [Place.mk.injEq]
    exact ⟨same, by simpa using path.symm⟩
  | cons i rest =>
    have gone : t.get? dest = none := StateProof.get?_put_self take
    simp [RowKept.walk, gone] at walkE

/-- What the holders a call passes give at the boundary before its event
(`PassedReady`), from their selection and occupancy there
(`RowBoundarySelected`). A place in the activation exists and is filled.
A place under a reached entry target fits as that target does there
(`entries`). A place under none fits but at the reached entry targets and
the saved results strictly inside it, each of which holds a fitting value
in its position: a reached entry target is among its storage's filled
slots by `RowBoundarySelected`'s inner clause, and a saved result outside
the activation lies under a reached entry target (`dests`). A named
constant needs only its read. -/
private theorem RowContext.passedReady (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
    (selected : RowBoundarySelected) {e : Ev Ty} {G : TargetMap}
    {before : Store} {prior : List RowEvent} (cut : d.boundary d.node.evs.dropLast before prior)
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    (entries : ∀ E ∈ rowHoles d.m.store d.b d.f.act [], outsideAct d.f.act E = true →
      ∃ t, typedAt d.R.tc before (d.R.rootTy d.st.frames before) t E = true ∧
        holdsFitExcept d.R.tc before t E [] = true)
    (dests : ∀ H ∈ d.ctl.pendingDest, outsideAct d.f.act H = true →
      (∃ E ∈ rowHoles d.m.store d.b d.f.act [], E.covers H = true) ∧
      ∃ t w, pendingPosition d.R.tc before (d.R.rootTy d.st.frames before) t H = true ∧
        before.get? H = some (.owned w) ∧ fitsTy d.R.tc t w = true) :
    PassedReady d e before G := by
  unfold PassedReady
  intro g _ _ mem valid _ _ _ x lookup _ q target u addr
  have mem' : g ∈ (d.captures d.node.evs.dropLast).input.holders := by
    rw [(d.toRowRun.capturePositions _).2.2.1]
    exact mem
  obtain ⟨w, sel, occ, nested, _⟩ := (selected C P Ty d _ _ _ cut).2 g mem' valid
  rw [sel.root, Option.bind_some] at lookup
  have places : w.targets = x.places := by
    have hp := sel.places
    cases hw : w.held with
    | owned _ => simp [hw, Held.sel?] at lookup
    | ref p =>
      simp only [hw, Held.sel?, Option.some.injEq] at lookup
      simp only [hw, Held.targets, Option.some.injEq] at hp
      rw [← hp, ← lookup]
      rfl
    | range b es =>
      simp only [hw, Held.sel?, Option.some.injEq] at lookup
      simp only [hw, Held.targets, Option.some.injEq] at hp
      rw [← hp, ← lookup]
      rfl
  have qw : q ∈ w.targets := by
    rw [places]
    exact target
  have present := List.all_eq_true.mp sel.existsAt q qw
  have law := facts.cells
  obtain ⟨_, path, _⟩ := cut.2.2
  have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
  cases hout : outsideAct d.f.act q with
  | false =>
    rw [if_neg (by simp [hout])]
    exact ⟨present, .inr (occ q qw (.inl hout))⟩
  | true =>
    have allOut : (w.targets.all (outsideAct d.f.act) && w.held.base.all (outsideAct d.f.act)) = true := by
      have hp := sel.places
      have root := sel.root
      cases hw : w.held with
      | owned _ => simp [hw, Held.targets] at hp
      | ref p =>
        simp only [hw, Held.targets, Option.some.injEq] at hp
        rw [← hp] at qw ⊢
        have qp : q = p := List.mem_singleton.mp qw
        subst qp
        simp [Held.base, hout]
      | range b es =>
        simp only [hw, Held.targets, Option.some.injEq] at hp
        rw [hw] at root
        rw [← hp] at qw ⊢
        obtain ⟨slots, _⟩ := ov_root_range facts.ranges root
        have rootOf (p : Place) (hp : p ∈ es) : p.root = b.root := by
          obtain ⟨k, rfl⟩ := slots p hp
          rfl
        have outOf (p : Place) (hp : p.root = b.root) : outsideAct d.f.act p = true := by
          rw [outsideAct_of_root (hp.trans (rootOf q qw).symm), hout]
        simp only [Held.base, Option.all_some, Bool.and_eq_true, List.all_eq_true]
        exact ⟨fun p hp => outOf p (rootOf p hp), outOf b rfl⟩
    have fits := sel.fits allOut
    have qual := sel.2.1
    unfold heldFits at fits
    unfold Held.qualified at qual
    cases hd : d.b.decl? g.name with
    | none => simp [hd] at fits
    | some pair =>
      obtain ⟨t, mode⟩ := pair
      cases mode with
      | own => simp [hd] at fits
      | ref =>
        simp only [hd, lookup] at fits qual
        obtain ⟨a, addrq, fitq⟩ := selFits_member (Bool.and_eq_true_iff.mp fits).1 qual target
        obtain rfl : u = a := Option.some.inj (addr.symm.trans addrq)
        have holeOf (H : Place) (hH : H ∈ selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl g.name) :
            (H ∈ d.ctl.pendingDest ∨ ∃ o, H.root = .state o) ∨ H ∈ rowHoles d.m.store d.b d.f.act [] := by
          rcases selectionHoles_state hH with hH | hs
          · simp only [rowHoles, List.mem_append, List.nil_append] at hH ⊢
            rcases hH with hd | he
            · exact .inl (.inl hd)
            · exact .inr he
          · exact .inl (.inr hs)
        have stateApart (H : Place) (ho : ∃ o, H.root = .state o) : H.root ≠ q.root := fun eq => by
          obtain ⟨o, ho⟩ := ho
          rw [ho] at eq
          simp [RowEdit.addressTy, ← eq, RowKept.state_untyped seq] at addr
        have destOut (H : Place) (eq : H.root = q.root) : outsideAct d.f.act H = true :=
          (outsideAct_of_root eq).trans hout
        by_cases cov : ∃ E ∈ rowHoles d.m.store d.b d.f.act [], E.covers q = true
        · obtain ⟨E, hole, cover⟩ := cov
          have rootE : q.root = E.root := (ov_covers_iff.mp cover).1
          have outE : outsideAct d.f.act E = true := (outsideAct_of_root rootE).symm.trans hout
          obtain ⟨tE, typedE, fitE⟩ := entries E hole outE
          have heldE := holds_of_holdsFitExcept_nil fitE
          have last : before.holds q = true ∨
              slotFilled d.R.tc before (d.R.rootTy d.st.frames before) q = true := by
            by_cases eq : E = q
            · subst eq
              exact .inl heldE
            · exact .inr (occ q qw (.inr ⟨E, by unfold rowEntryTargets; exact List.mem_append_left _ hole,
                cover, eq⟩))
          cases hr : q.root with
          | binding act' y =>
            rw [if_pos (by simp [Root.isConstant])]
            have addrE := CallFill.address_prefix
              (fun _ eq => nomatch (rootE.symm.trans hr).symm.trans eq) typedE cover addr
            have full := TargetAt.of_fit bound addrE fitE
            exact (full.follow law addrE cover addr (slotsReady_of_exists present last)).1.fits
          | constant _ =>
            rw [if_neg (by simp [Root.isConstant])]
            exact ⟨present, last⟩
          | state o => simp [RowEdit.addressTy, hr, RowKept.state_untyped seq] at addr
          | frozen _ | word _ => simp [RowEdit.addressTy, hr, Realized.rootTy, stackRootTy] at addr
        · have apartAll (H : Place) (hH : H ∈ selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl g.name) :
              H.covers q = false := by
            rcases holeOf H hH with (hd | hs) | he
            · refine Bool.eq_false_iff.mpr fun c => ?_
              obtain ⟨⟨E, hE, cE⟩, _⟩ := dests H hd (destOut H (ov_covers_iff.mp c).1.symm)
              exact cov ⟨E, hE, ov_covers_trans cE c⟩
            · exact Bool.eq_false_iff.mpr fun c => stateApart H hs (ov_covers_iff.mp c).1.symm
            · exact Bool.eq_false_iff.mpr fun c => cov ⟨H, he, c⟩
          obtain ⟨v, get⟩ := read_of_free fitq (exempt_free apartAll)
          cases hr : q.root with
          | binding act' y =>
            rw [if_pos (by simp [Root.isConstant])]
            have here := EntriesTyped.typed_of_address addr ⟨_, get⟩
            refine fillNested hr here addr _ apartAll ?_ fitq
            intro H hH inner
            have rootH : H.root = q.root := (ov_covers_iff.mp inner).1
            rcases holeOf H hH with (hd | hs) | hole
            · exact (dests H hd (destOut H rootH)).2
            · exact absurd rootH (stateApart H hs)
            have outH : outsideAct d.f.act H = true := (outsideAct_of_root rootH).trans hout
            obtain ⟨tH, typedH, fitH⟩ := entries H hole outH
            obtain ⟨wH, getH, fitsH⟩ := read_fit fitH
            have ne : H ≠ q := fun eq => by
              have apart := apartAll H hH
              rw [eq, ov_covers_refl] at apart
              cases apart
            have filled := nested q qw hout H
              (by unfold rowEntryTargets; exact List.mem_append_left _ hole) inner ne
            exact ⟨tH, wH, by simp [pendingPosition, typedH, filled], getH, fitsH⟩
          | constant _ =>
            rw [if_neg (by simp [Root.isConstant])]
            exact ⟨present, .inl (by simp [Store.holds, get])⟩
          | state o => simp [RowEdit.addressTy, hr, RowKept.state_untyped seq] at addr
          | frozen _ | word _ => simp [RowEdit.addressTy, hr, Realized.rootTy, stackRootTy] at addr

/-- A place a `writes` entry selects below its parameter's entry target
covers a reached entry target only where the target also covers it: two
parameters' entries are apart where one writes (`rowsApartHeld`), and the
slots of one range are distinct places of the same depth. -/
private theorem RowContext.writeCoversEntry (d : RowContext C P Ty) {e : RowEntry}
    (he : e ∈ d.b.row) (hw : e.cat = .writes) {z : Place}
    (hz : z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))))
    {E : Place} (hole : E ∈ rowHoles d.m.store d.b d.f.act []) (cover : z.covers E = true) :
    E.covers z = true := by
  have ag := d.agrees
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at ag
  have apart := ag.1.2.1.1
  have ranges := ag.1.2.2.2
  have back (len : z.path.length = E.path.length) : E.covers z = true := by
    obtain ⟨same, tail, eq⟩ := ov_covers_iff.mp cover
    have l := congrArg List.length eq
    simp only [List.length_append] at l
    have nil : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst nil
    exact ov_covers_iff.mpr ⟨same.symm, [], by simpa using eq.symm⟩
  simp only [rowHoles, List.nil_append, List.mem_flatMap] at hole
  obtain ⟨⟨x, t, mode⟩, _, here⟩ := hole
  dsimp only at here
  have found : (mode == .ref && d.b.inRow x) = true ∧
      E ∈ heldTargets d.m.store (.binding d.f.act (entryName x)) := by
    split at here
    · rename_i reached
      exact ⟨reached, here⟩
    · cases here
  obtain ⟨reached, here⟩ := found
  obtain ⟨_, inRow⟩ := Bool.and_eq_true_iff.mp reached
  unfold heldTargets at here
  cases hr : d.m.store.root? (.binding d.f.act (entryName x)) with
  | none => simp [hr] at here
  | some v =>
    rw [hr] at here
    simp only [Option.bind_some] at here
    by_cases same : x = e.path.param
    · rw [← same, hr] at hz
      cases v with
      | owned => simp [Held.targets] at here
      | ref q =>
        simp only [Held.targets, Option.getD_some, List.mem_singleton] at here
        subst here
        rw [heldRowPlaces_ref, List.mem_singleton] at hz
        subst hz
        exact ov_covers_below _ _
      | range b es =>
        simp only [Held.targets, Option.getD_some] at here
        rw [heldRowPlaces_range] at hz
        have hz' : z ∈ es := by
          split at hz
          · exact hz
          · cases hz
        obtain ⟨slots, _⟩ := ov_root_range ranges hr
        obtain ⟨k, rfl⟩ := slots z hz'
        obtain ⟨k', rfl⟩ := slots E here
        exact back (by simp [Place.below])
    · obtain ⟨e', he', px⟩ := List.any_eq_true.mp inRow
      have px' : e'.path.param = x := beq_iff_eq.mp px
      simp only [rowsApartHeld] at apart
      have h1 := List.all_eq_true.mp apart e he
      simp only [hw, bne_self_eq_false, Bool.false_or] at h1
      have h2 := List.all_eq_true.mp h1 e' he'
      have ne : (e'.path.param == e.path.param) = false := by
        rw [px']
        exact beq_false_of_ne same
      simp only [ne, Bool.false_or, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h2
      have h3 := List.all_eq_true.mp h2.1 z hz
      rw [px', hr] at h3
      cases v with
      | owned => simp [Held.targets] at here
      | ref q ks =>
        simp only [Held.targets, Option.getD_some, List.mem_singleton] at here
        subst here
        have ok : rowApartFrom z (some (.ref E ks)) e'.path =
            (heldRowPlaces e'.path (some (.ref E ks))).all fun w => !z.overlaps w := by
          unfold rowApartFrom
          cases e'.path.steps <;> rfl
        rw [ok, heldRowPlaces_ref] at h3
        have h4 := List.all_eq_true.mp h3 _ List.mem_cons_self
        rw [overlaps_of_covers (ov_covers_trans cover (ov_covers_below _ _)) (ov_covers_refl _)] at h4
        simp at h4
      | range b es ks =>
        simp only [Held.targets, Option.getD_some] at here
        cases hs : e'.path.steps with
        | nil =>
          have ok : rowApartFrom z (some (.range b es ks)) e'.path = es.all fun w => !z.overlaps w := by
            unfold rowApartFrom
            simp [hs, heldRowPlaces_range]
          rw [ok] at h3
          have h4 := List.all_eq_true.mp h3 E here
          rw [overlaps_of_covers cover (ov_covers_refl _)] at h4
          simp at h4
        | cons step steps =>
          have ok : rowApartFrom z (some (.range b es ks)) e'.path =
              es.all fun w => !machineRel.properPrefix z w := by
            unfold rowApartFrom
            rw [hs]
          rw [ok] at h3
          have h4 := List.all_eq_true.mp h3 E here
          by_cases len : z.path.length = E.path.length
          · exact back len
          · obtain ⟨rootEq, tail, eq⟩ := ov_covers_iff.mp cover
            have l := congrArg List.length eq
            simp only [List.length_append] at l
            have lt : z.path.length < E.path.length := by
              cases tail with
              | nil => simp at l; omega
              | cons _ _ => simp at l; omega
            have pp : machineRel.properPrefix z E = true := by
              simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                List.isPrefixOf_iff_prefix]
              exact ⟨⟨rootEq.symm, lt⟩, ⟨tail, eq⟩⟩
            rw [pp] at h4
            simp at h4

/-- At an update, a reached entry target outside the activation fits in
the store before the update's event. The row leaves it fitting but at the
saved destination. A destination that does not contain it is filled back
with the old value the update read. One that contains it is the target
itself, since a written place covers no other reached entry target
(`writeCoversEntry`), and the old value fits there. -/
private theorem RowContext.entryTargetUpdate (d : RowContext C P Ty) (seq : d.R.prog.sequential = true)
    (row : RowEventsAgreeShared) {dest : Place} {ty : Ty} {old : Owned} {mid before : Store}
    {take : Bool} {act : ActId} {name : String}
    (pending : d.ctl.pendingDest = [dest])
    (read : UpdateRead d.R.tc (d.R.rootTy d.st.frames before) before mid d.store dest ty old take)
    (sameT : ∀ r, (∀ y, r ≠ .binding d.f.act y) → d.store.root? r = mid.root? r)
    (fit : fitsTy d.R.tc ty old = true)
    (posT : pendingPosition d.R.tc mid (d.R.rootTy d.st.frames before) ty dest = true)
    (posB : pendingPosition d.R.tc before (d.R.rootTy d.st.frames before) ty dest = true)
    (root : dest.root = .binding act name)
    (written : OutsideActivation d.f.act dest → ∃ e ∈ d.b.row, e.cat = .writes ∧
      ∃ z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        z.covers dest = true)
    {E : Place} (hole : E ∈ rowHoles d.m.store d.b d.f.act []) (outside : outsideAct d.f.act E = true) :
    ∃ tE, typedAt d.R.tc before (d.R.rootTy d.st.frames before) tE E = true ∧
      holdsFitExcept d.R.tc before tE E [] = true := by
  obtain ⟨tE, typedD, fitD⟩ := d.entryTargetAt row hole
  rw [Realized.rootTy_store seq d.st.frames d.store before] at typedD
  rw [pending] at fitD
  have rootsE := sameT E.root (outside_root outside)
  have typedT : typedAt d.R.tc mid (d.R.rootTy d.st.frames before) tE E = true :=
    (CallFill.typed_root rootsE).symm.trans typedD
  have fitT : holdsFitExcept d.R.tc mid tE E [dest] = true :=
    (holdsFitExcept_root rootsE).symm.trans fitD
  have typedDest := (Bool.and_eq_true_iff.mp posT).1
  by_cases under : dest.covers E = true
  · by_cases eq : E = dest
    · rw [eq] at typedT ⊢
      have same := (CallFill.typed_address root typedDest).symm.trans (CallFill.typed_address root typedT)
      obtain rfl : ty = tE := Option.some.inj same
      refine ⟨ty, (Bool.and_eq_true_iff.mp posB).1, ?_⟩
      simpa [holdsFitExcept, exemptUnder, read.read, fitsTy, fitsTyExcept] using fit
    · exfalso
      rcases read.first with ⟨_, put, _⟩ | ⟨_, rfl⟩
      · exact taken_untyped root put typedDest under eq typedT
      · have rootED : E.root = dest.root := (ov_covers_iff.mp under).1
        have outD : OutsideActivation d.f.act dest :=
          ⟨act, name, root, fun same => by simp [outsideAct, rootED, root, same] at outside⟩
        obtain ⟨e, he, hw, z, hz, cz⟩ := written outD
        have back := d.writeCoversEntry he hw hz hole (ov_covers_trans cz under)
        exact eq (covers_antisymm (ov_covers_trans back cz) under)
  · obtain ⟨u, edit, roots⟩ : ∃ u, RowKept.Edit mid u dest ∧ ∀ r, u.root? r = before.root? r := by
      rcases read.first with ⟨_, put, _⟩ | ⟨_, rfl⟩
      · obtain ⟨u, hu, _, reads⟩ := CallReplay.restoreTake read.read put
        exact ⟨u, .inr ⟨_, hu⟩, fun r => reads ⟨r, []⟩⟩
      · exact ⟨mid, .inl rfl, fun _ => rfl⟩
    have value : u.get? dest = some (.owned old) :=
      (StateProof.get?_of_same_root dest (roots dest.root)).trans read.read
    have filled := CallFill.fill (holes := []) edit root posT value fit typedT
      (fun cover _ => CallFill.typed_address ((ov_covers_iff.mp cover).1.symm.trans root) typedT)
      (fun c => absurd c under) fitT
    have typedU := edit.typed (RowKept.protect (fun c => absurd c under)) typedT
    exact ⟨tE, (CallFill.typed_root (roots E.root)).symm.trans typedU,
      (holdsFitExcept_root (roots E.root)).symm.trans filled⟩

/-- Both sides of the callee's comparison use the same map at the
last event boundary. The additional parameter-root equalities let a
projected range use the covering entry even when its length has no
address. The written argument snapshots need not coincide. -/
private theorem CheckedCall.entryApart {d : RowContext C P Ty} {cb : Body Ty}
    {fa : Nat} {ws : List (RPlace Ty)} {e : Ev Ty} {fresh : ActId}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (boundaries : RowBoundaryWitnesses)
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb)
    (sub : e.calledRow d.R.prog = some (substRow cb (callActuals e) (callOffset e), ws))
    (bind : EntryBindings cb d.store fresh args) :
    rowsApartHeld (bindArgs d.store fresh args) cb fresh = true := by
  obtain ⟨_, _, prior, _, cut, good, shared, facts, roots⟩ := d.sharedBeforeLast boundaries last
  obtain ⟨params, comp⟩ := d.reached.comparedRows d.body d.atNode d.state last body sub
  exact h.rowsApart bind params comp good shared facts roots d.grounded (StatesApart.at_boundary d cut)
    (h.rowBefore (d := d) last callee body cut)

/-- The waiting frame's protection at a call, from `rowCallApart` on the
row the step ran: what a structural entry of the callee's row may write
through a selected actual is a proper prefix of no selection of a holder that
survives the call. -/
private theorem Realized.StepFrom.callProtect (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j fa : Nat} {b cb : Body Ty} {node : Node Ty} {a : AState Ty} {e : Ev Ty}
    {ws : List (RPlace Ty)}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (ho : R.outAt fn j = some (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) e).1)
    (he : node.evs.getLast? = some e) (hc : e.callee = some (fa, ws))
    (hcb : R.prog[fa]? = some cb) :
    ∀ d ∈ cb.row, d.cat = .writes → ∀ i p v l,
      CallRowSelection (ctxAt R.tc (R.pr fn) b j) (R.val m f) m.store store f.act
        (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) cb (callActuals e) (callOffset e)
        d i p v l →
      args[i + callOffset e]? = some (d.path.param, v) →
      ∀ g ∈ (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs).holders,
      g ∈ (evStep (ctxAt R.tc (R.pr fn) b j)
        (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) e).1.holders →
      g.invalid = none → ∀ w, store.root? (.binding f.act g.name) = some w →
      ((b.placeTy R.tc (d.path.subst p)).map R.tc.primitive).getD false = false →
      (∀ l' ∈ resolve (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) p, ∀ t ∈ g.targets,
        mayProperPrefix R.tc (ctxAt R.tc (R.pr fn) b j).proves
          (l'.extend (d.path.steps.map RowStep.toStepR)) t = false) →
      ∀ q ∈ heldRowPlaces d.path (some v),
        (∀ y ∈ w.targets.getD [], machineRel.properPrefix q y = false) ∧
        ∀ y ∈ w.base, q.covers y = false := by
  intro r hd cat i p v _ sel bound g prev hgo hv w hw structural tests
  let ctx := h.callContext hp hm hs hr hfn hb hn ha ho he hc
  have shape := callee_shape hc (args := callActuals e) (off := callOffset e) rfl rfl
  exact rowCallApart C P Ty ctx e fa (callOffset e) i cb (callActuals e) ws entry args dests resume r p v g w rfl
    he hc hcb shape sel.actual bound hd cat (sel.toRowActual.substituted hd) prev hgo hv hw
    structural tests

/-- Use the validity test at the event and the actual holder before
the edge. At a loop head the successor's own location list may have
lost the suffix that justified the test. -/
private theorem Realized.StepFrom.waitsForCall {fn j k fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a u : AState Ty} {e : Ev Ty} {ws : List (RPlace Ty)}
    {written : List (Arg Ty)} {off : Nat} {fresh : ActId}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (hed : k ∈ node.succ ∨ node.back = some k) (hu : R.stateAt fn k = some u)
    (he : node.evs.getLast? = some e) (hc : e.callee = some (fa, ws))
    (hcb : R.prog[fa]? = some cb) (hlt : f.act.2 < fresh.2)
    (hen : R.nodeOf entry = some (fa, 0))
    (updates : ∀ u : UpdatePush R,
      (writeEntryPlaces u.after.store u.body u.callee.act).all (apartFromDest [u.dest]) = true)
    (bound : m'.store = bindArgs store fresh args)
    (pushed : ∃ x, m'.strand? s = some x ∧ x.frames =
      { point := entry, act := fresh, dests, origin := f.origin } :: { f with point := resume } :: fs)
    (actuals : written = callActuals e)
    (hrow : e.calledRow R.prog = some (substRow cb written off, ws))
    (bind : EntryBindings cb store fresh args)
    (params : ∀ d ∈ cb.row, ∃ t, (d.path.param, t, BindMode.ref) ∈ cb.params) :
    let c := ctxAt R.tc (R.pr fn) b j
    let before := stateBeforeLast c a node.evs
    let out := (evStep c before e).1
    let selected := CallRowSelection c (R.val m f) m.store store f.act before cb written off
    CheckedCall c (R.val m f) m.store store f.act before cb args written off →
    Joins.Transfer k (out.atHeader k (reboundAt b k)) u →
    frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace (R.rootTy st.frames store)
      b f.act dests [] out = true →
    (∀ d ∈ cb.row, d.cat = .writes → ∀ i p v l, selected d i p v l →
      args[i + off]? = some (d.path.param, v) →
      ∀ g ∈ before.holders, g ∈ out.holders → g.invalid = none →
      ∀ w, store.root? (.binding f.act g.name) = some w →
      ((b.placeTy R.tc (d.path.subst p)).map R.tc.primitive).getD false = false →
      (∀ l' ∈ resolve before p, ∀ t ∈ g.targets,
        mayProperPrefix R.tc c.proves (l'.extend (d.path.steps.map RowStep.toStepR)) t = false) →
      ∀ q ∈ heldRowPlaces d.path (some v),
        (∀ y ∈ w.targets.getD [], machineRel.properPrefix q y = false) ∧
        ∀ y ∈ w.base, q.covers y = false) →
    (∀ g ∈ before.holders, g.invalid = none → ∀ r ∈ g.targets,
      ∀ name, r.root = .binding name → name ∈ before.live) →
    waitsHeld R.tc R.prog R.pr (bindArgs store fresh args) fn k f.act fa fresh dests = true := by
  intro c before out selected call tr agree protect live
  have attr := h.1.attributedWrites hb hn ha he hrow
  -- Both the selected actual and the caller's waiting row read the
  -- store left by the call. No comparison of two stores is needed.
  have cover : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      OutsideActivation f.act q ∨ (∃ c, q.root = .constant c) →
        ∃ z ∈ writeEntryPlaces store b f.act, z.covers q = true := by
    intro q hq outside
    obtain ⟨d, i, p, v, l, _, _, sel, hx, _, under, _⟩ := call.writeActual bind params attr hq
    obtain ⟨w, hw, cat, z, hz, covers⟩ := attributedCover sel.holds hx under outside
    exact ⟨z, entryWrite hw cat hz, covers⟩
  -- A structural entry of the callee substitutes to a structural path,
  -- which a structural entry of the caller covers.
  have structuralWrite : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
      ∃ d i p v l, d ∈ cb.row ∧ d.cat = .writes ∧ selected d i p v l ∧
        q ∈ heldRowPlaces d.path (some v) ∧ d.path.subst p ∈ ws ∧
        args[i + off]? = some (d.path.param, v) ∧ b.structural R.tc (d.path.subst p) = true := by
    intro q hq
    obtain ⟨d, i, p, v, l, hd, cat, sel, hx, mem, _, bound⟩ :=
      call.writeActualIn (part := cb.structuralRow R.tc) rfl (fun _ h => (List.mem_filter.mp h).1)
        bind params attr hq
    obtain ⟨hd, parts⟩ := List.mem_filter.mp hd
    exact ⟨d, i, p, v, l, hd, cat, sel, hx, mem, bound, sel.toRowActual.structural bind.distinct hx parts⟩
  have attrStructural := h.1.attributedStructural hb hn ha he hrow
  have coverStructural : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
      OutsideActivation f.act q ∨ (∃ c, q.root = .constant c) →
        ∃ z ∈ writeEntryPlaces store (b.structuralRow R.tc) f.act, z.covers q = true := by
    intro q hq outside
    obtain ⟨d, i, p, v, l, hd, cat, sel, hx, _, _, structural⟩ := structuralWrite q hq
    have entry := sel.toRowActual.substituted hd
    rw [cat] at entry
    have under := attrStructural i _ entry structural (l.extend (d.path.steps.map RowStep.toStepR))
      (by rw [RowComparison.resolve_row_subst]; exact List.mem_map_of_mem sel.resolved)
    obtain ⟨w, hw, cat, z, hz, covers⟩ := attributedCover sel.holds hx under outside
    exact ⟨z, entryWrite hw cat hz, covers⟩
  obtain ⟨node', hn', formed, ctrl, leaves⟩ := h.realizedNode hp hm hs hr hfn hb ha
  have nodeEq := Option.some.inj (hn'.symm.trans hn)
  subst node'
  have ready : noPreparedRefs store f.act = true := by
    have h := (stepLeaves_parts leaves).noPreparedRefs
    rwa [call_no_tail formed he hc, Bool.false_or] at h
  have localLive : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      ∀ name, q.root = .binding f.act name → name ∈ before.live ∧ name ∈ u.live := by
    intro q hq name root
    obtain ⟨d, i, p, v, l, _, _, sel, hx, _, under, _⟩ :=
      call.writeActual bind params attr hq
    have agreeIn := agree
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at agreeIn
    obtain ⟨x, target, rfl⟩ := heldRowPlaces_target hx
    have localName := localWriteRoot (d := d.path) sel.holds target under agreeIn.1.2.2.1 root
    obtain ⟨_, _, typed⟩ := sel.param
    have src := call.origin sel.actual typed sel.selection
    have initial := src.live sel.resolved localName (fun g hg hv r mem => live g hg hv r mem name)
    have pass : Arg.ref p ∈ callActuals e := actuals ▸ List.mem_of_getElem? sel.actual
    exact ⟨initial, (tr.live name).mp (localArgumentLive formed (h.1.comparedArguments hb hn ha)
      he hc pass sel.resolved localName initial)⟩
  have sep := h.callDestination hp hm hs hr hfn hb hn ha he hc hcb hen ctrl updates bound pushed
    (fun q hq name root => (localLive q hq name root).1)
  refine waitsAtCall (R := R) hb hn hed hu he hc hcb hlt ready sep cover coverStructural ?_
    (fun q hq name root => (localLive q hq name root).2)
  · intro q hq z hz valid w hw
    obtain ⟨d, i, p, v, l, hd, cat, sel, hx, mem, bound, structural⟩ := structuralWrite q hq
    obtain ⟨g', hg', name, hv, _⟩ := tr.refs z hz valid
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rw [Holder.atHeader_name] at name
    rw [Holder.atHeader_invalid] at hv
    have atNode : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) := by
      simp [nodeAt?, hb, Realized.ins_of_stateAt hb ha, hn, c, ctxAt]
    have ok := accepted_last_event h.1.1.1 atNode he
    obtain ⟨prev, tests⟩ := survivesEvent hc ok hg hv
    rw [← name] at hw
    simp only [Body.structural, Bool.not_eq_true'] at structural
    have kept := protect d hd cat i p v l sel bound g prev hg hv w hw structural (fun l' hl' t ht =>
      tests _ mem structural _ (by rw [RowComparison.resolve_row_subst]; exact List.mem_map_of_mem hl') t ht) q hx
    exact ⟨kept.1, fun y hy => kept.2 y hy⟩

/-- The call saving this edge supplies the checks for each actual and
both copies of every reference. The activation bound for a range base
does not depend on finding an element of the range. -/
private theorem Realized.StepFrom.checkedEntry (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j fa : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e) (hc : e.callee = some (fa, ws))
    (hnames : args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [])
    (hargs : callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a
      node.evs evs (.call entry args dests resume) = true) :
    let act : ActId := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts)
    let c := ctxAt R.tc (R.pr fn) b j
    ∃ cb, R.prog[fa]? = some cb ∧
      e.calledRow R.prog = some (substRow cb (callActuals e) (callOffset e), ws) ∧
      EntryBindings cb store act args ∧ BasesOutside cb act args ∧
      CheckedCall c (R.val m f) m.store store f.act (stateBeforeLast c a node.evs) cb args
        (callActuals e) (callOffset e) := by
  let act : ActId := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts)
  let c := ctxAt R.tc (R.pr fn) b j
  have hat : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) := by
    simp [nodeAt?, hb, Realized.ins_of_stateAt hb ha, hn, c, ctxAt]
  obtain ⟨hacc, _, _, htyped, _, _, _, _, hnamesOk, hmeas, _⟩ := h.1.1
  have kept : argsKeepMeasures (stateBeforeLast c a node.evs) (callActuals e) = true := by
    unfold measuresKept at hmeas
    have ok := atLastEvent (R := R) hmeas hb hn ha he
    cases e with
    | call => exact ok
    | update => exact (Bool.and_eq_true_iff.mp ok).2
    | _ => rfl
  have ht := typed_last_event htyped hb hn he
  obtain ⟨cb, hcb⟩ := typed_callee ht hc
  obtain ⟨hcopy, hrow, hchecked⟩ :=
    checked_call (c := c) he hc hcb ht kept (accepted_last_event hacc hat he) hargs
  have hmem := List.mem_of_getElem? hcb
  have hbind : EntryBindings cb store act args := by
    simp only [hcb, Option.map_some, Option.getD_some] at hnames
    exact ⟨(h.callFresh hseq hp hm hs hr).2.2.1, boundNames_nodup hnamesOk hmem,
      hnames, hcopy, bound_not_arg hnamesOk hmem⟩
  have hpost := h.rowBound hseq hp hm hs hr
  refine ⟨cb, hcb, hrow, hbind, ?_, hchecked⟩
  exact hchecked.basesOutside hbind hpost.1.refs (hpost.2 f (by rw [hs]; exact List.mem_cons_self))

end

/-! ## Installing the new stack and changing the valuation -/

private def Installed (m : Machine P) (frames : List (Frame P)) : Prop :=
  m.record = true ∧ ∃ x, m.strands = [x] ∧ x.pending = [] ∧ x.frames = frames

private theorem installed_step {m : Machine P} {st : Strand P} (frames : List (Frame P))
    (eff : List Effect) (hs : m.strands = [st]) (hp : st.pending = []) (hr : m.record = true) :
    Installed (commit (m.setStrand { st with steps := st.steps + 1, frames }) eff) frames := by
  exact ⟨hr, { st with steps := st.steps + 1, frames }, by simp [commit, Machine.setStrand, hs], hp, rfl⟩

private theorem emit_trace_store (m : Machine P) (store : Store) (s : StrandId) (ks : List EvKind) :
    (({ m with store } : Machine P).emit s ks).trace = (m.emit s ks).trace := by
  simp only [Machine.emit]
  split <;> rfl

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

omit [Code C P] in
private theorem Installed.agree {frames : List (Frame P)} (hi : Installed m' frames)
    (ha : R.StackAgrees m' [] frames) : R.AllAgree m' := by
  obtain ⟨hr, x, hstr, hp, hx⟩ := hi
  refine ⟨hr, fun _ t y hy => ?_⟩
  rw [RunShape.strand_eq hstr hy, hp, hx]
  exact ha

omit [Code C P] in
/-- The places a waiting frame keeps ready read only bindings of that
frame and of the frames below it. -/
private theorem BelowView.pendingHeld {x y : Machine P} {n : Nat} (view : BelowView n x.store y.store)
    {g above : Frame P} {rest : List (Frame P)} {holes : List Place}
    (hs : ∀ w ∈ g :: rest, w.act.2 < n)
    (old : R.PendingHeld x g rest holes above) : R.PendingHeld y g rest holes above := by
  obtain ⟨⟨fn, j, b, a, hn, hb, hu, apart⟩, typed⟩ := old
  refine ⟨⟨fn, j, b, a, hn, hb, hu, fun w hw hvalid q hq => ?_⟩, fun d hd => ?_⟩
  · rw [view.root _ (show RootBelow n (.binding g.act w.name) from hs g List.mem_cons_self)] at hq
    exact apart w hw hvalid q hq
  · obtain ⟨fa, ja, b', t, h1, h2, h3, h4⟩ := typed d hd
    exact ⟨fa, ja, b', t, h1, h2, h3, (view.pendingPosition_frames (R := R) hs d t).trans h4⟩

omit [Code C P] in
/-- A changed point on the frame above a waiting stack preserves its
call link when it stays in the same function. The link reads only its entry writes.
A local result can leave the list of pending sites at the same time. -/
private theorem BelowView.suspended {x y : Machine P} {n : Nat}
    {before after : List (Frame P)} (view : BelowView n x.store y.store)
    (hr : EarlierRefs n x.store) (hk : KeysBelow n x.store)
    (ht : ∀ r, RootBelow n r → R.rootTy after y.store r = R.rootTy before x.store r)
    (hv : KeepsHeldValid n x.store x.trace y.trace)
    (hw : rangesWellFormed y.store = true)
    {above next : Frame P} {holes : List Place}
    {extra : List Place} (outside : BelowView.Outside n extra)
    (writes : ∀ b : Body Ty, writeEntryPlaces y.store b above.act = writeEntryPlaces x.store b above.act)
    (hs : ∀ z ∈ fs, z.act.2 < n)
    (hact : next.act = above.act) (hd : next.dests = above.dests)
    (hfn : (R.nodeOf next.point).map Prod.fst = (R.nodeOf above.point).map Prod.fst)
    (old : (R.valuedAt m).SuspendedAgree x before (extra ++ holes) above fs) :
    (R.valuedAt m).SuspendedAgree y after holes next fs := by
  induction fs generalizing above next holes with
  | nil => trivial
  | cons z zs ih =>
    rw [Realized.SuspendedAgree] at old ⊢
    rw [hd]
    rw [List.append_assoc] at old
    obtain ⟨⟨fn, j, b, a, hn, hb, hu, hf⟩, ⟨fg, k, fa, ja, hg, hab, hwait⟩,
      ⟨⟨fn', j', b', a', hn', hb', hu', apart⟩, typed⟩, tail⟩ := old
    have hz := hs z List.mem_cons_self
    refine ⟨⟨fn, j, b, a, hn, hb, hu, ?_⟩, ?_, ⟨⟨fn', j', b', a', hn', hb', hu', ?_⟩, ?_⟩, ?_⟩
    · exact view.frame hz hr ht hk outside hv hw hf
    · change R.nodeOf above.point = some (fa, ja) at hab
      rw [hab, Option.map_some] at hfn
      obtain ⟨⟨fa', ja'⟩, hn', eq⟩ := Option.map_eq_some_iff.mp hfn
      change fa' = fa at eq
      subst fa'
      refine ⟨fg, k, fa, ja', hg, hn', ?_⟩
      rw [hact, hd]
      exact view.waits hz writes hwait
    · intro w hw hvalid q hq
      rw [view.root _ (show RootBelow n (.binding z.act w.name) from hz)] at hq
      have c := apart w hw hvalid q hq
      simp only [List.all_append, Bool.and_eq_true] at c ⊢
      exact c.2
    · intro d hdm
      rw [hd] at hdm
      obtain ⟨fa2, ja2, b2, t2, h1, h2, h3, h4⟩ := typed d hdm
      change R.nodeOf above.point = some (fa2, ja2) at h1
      rw [h1, Option.map_some] at hfn
      obtain ⟨⟨fa', ja'⟩, hn2, eq⟩ := Option.map_eq_some_iff.mp hfn
      change fa' = fa2 at eq
      subst fa'
      refine ⟨fa2, ja', b2, t2, hn2, h2, h3, ?_⟩
      exact (view.pendingPosition_frames (R := R) (frames := z :: zs) hs d t2).trans h4
    · exact ih (view.writes hz) (fun w hw => hs w (List.mem_cons_of_mem _ hw)) rfl rfl rfl tail

/-- A call's new head has a node even if its first row gets stuck.
Realization at the reached machine supplies it before judging that row. -/
private theorem Realized.StepFrom.entryNode {fn : Nat} {b : Body Ty}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hi : Installed m' (f :: fs)) (hend : m'.ended = none)
    (hn : R.nodeOf f.point = some (fn, 0)) (hb : R.prog[fn]? = some b) :
    0 < b.nodes.length := by
  obtain ⟨_, x, hx, hp, hf⟩ := hi
  have hr := h.1.2.2.1.tail (s := .strand s) h.2.2.2.1
  obtain ⟨y, hy, hyMode, _⟩ := reached_shape hseq h.1.1 hr
  have hs : m'.strand? x.id = some x := by simp [Machine.strand?, hx]
  have hm : x.mode = .run := by rw [RunShape.strand_eq hy hs]; exact hyMode
  have run : RunningFrame R.code R.env m' x.id x f := ⟨hr, hend, hs, hp, hm, fs, hf⟩
  obtain ⟨i, j, he, hstep⟩ := realizes_at h.1.1 run
  have eq := Option.some.inj (he.symm.trans hn)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  unfold stepRealizes stepRealizesAt at hstep
  split at hstep
  · cases hstep
  · rename_i c a node hat
    obtain ⟨b', hb', _, hnode, _⟩ := nodeAt?_some hat
    have eq := Option.some.inj (hb'.symm.trans hb)
    subst b'
    exact (List.getElem?_eq_some_iff.mp hnode).1

/-- An activation that waits before and after the step keeps its entire
valuation. -/
private theorem Realized.StepFrom.waitingVal (h : R.StepFrom m s st m') {x0 : Frame P}
    {rest : List (Frame P)} (hs0 : st.frames = x0 :: rest)
    (hi : Installed m' (f :: fs)) {x y : Frame P} (hx : x ∈ rest)
    (hy : y ∈ fs) (ha : y.act = x.act) : R.val m' y = R.val m x := by
  obtain ⟨_, t, ht, _, hf⟩ := hi
  have hs : m'.strand? t.id = some t := by simp [Machine.strand?, ht]
  exact (capturesKept_of_realizes h.1.1 m m' s s t.id st t x y h.1.2.2.1 h.2.2.2.1
    h.2.2.1 (by rw [hs0]; exact List.mem_cons_of_mem _ hx) hs ha).2.2 x0 rest f fs hs0 hx hf hy

/-- A call leaves its caller waiting at the resume node, whose valuation
carries the captured symbols the caller's valid references at that node
name, from the calling frame's valuation before the step. -/
private theorem Realized.StepFrom.resumeCarried (h : R.StepFrom m s st m')
    (hs : st.frames = f :: fs) {callee g : Frame P} (hi : Installed m' (callee :: g :: fs))
    (ha : g.act = f.act) {fn k : Nat} {b : Body Ty} {u : AState Ty}
    (hk : R.nodeOf g.point = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hu : R.stateAt fn k = some u) :
    CapturesCarried R.tc (reboundAt b k) u (R.val m f) (R.val m' g) m'.store g.act := by
  obtain ⟨_, t, ht, _, hf⟩ := hi
  have hst : m'.strand? t.id = some t := by simp [Machine.strand?, ht]
  exact ((capturesKept_of_realizes h.1.1 m m' s s t.id st t f g h.1.2.2.1 h.2.2.2.1
    h.2.2.1 (by rw [hs]; exact List.mem_cons_self) hst ha).2.1 fs callee (g :: fs) hs hf
    List.mem_cons_self fn k b u hk hb (Realized.ins_of_stateAt hb hu)).1

/-- At return only symbols still captured at the resume node are
needed for the new head. Every older frame continues to wait. -/
private theorem Realized.StepFrom.resumeVal (h : R.StepFrom m s st m')
    (hs : st.frames = f :: g :: fs) (hi : Installed m' (g :: fs))
    (ha : (R.valuedAt m).FrameAgreesAt m' (g :: fs) g [] [])
    (hw : (R.valuedAt m).SuspendedAgree m' (g :: fs) [] g fs) : R.AllAgree m' := by
  apply hi.agree
  constructor
  · obtain ⟨_, t, ht, _, hf⟩ := hi
    have hst : m'.strand? t.id = some t := by simp [Machine.strand?, ht]
    obtain ⟨fn, j, b, a, hn, hb, hu, hg⟩ := ha
    refine ⟨fn, j, b, a, hn, hb, hu, ?_⟩
    have hm : g ∈ st.frames := by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [frameAgrees_of_capturesKept (R := R) h.1.1 h.1.2.2.1 h.2.2.2.1 h.2.2.1 hm hst hf
      rfl hn hb hu]
    exact hg
  · have hv : ∀ x ∈ fs, R.val m' x = R.val m x := by
      intro x hx
      exact h.waitingVal hs hi (List.mem_cons_of_mem _ hx) hx rfl
    exact (Realized.suspendedAgree_valuedAt (R := R) (x := m') (y := m') rfl rfl [] g fs hv).mp hw

private theorem Realized.StepFrom.oneStrand (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) :
    m.strands = [st] := by
  obtain ⟨x, hx, _, _⟩ := reached_shape hseq h.1.1 h.1.2.2.1
  rw [RunShape.strand_eq hx h.2.2.1, hx]

/-- The call installs its callee above the caller at the saved resume
point. Its only changes to the row's store and trace are argument binding
and the reference binding events. -/
private theorem Realized.StepFrom.callControl {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    let callee : Frame P := { point := entry, act, dests, origin := f.origin }
    let frames := callee :: { f with point := resume } :: fs
    Installed m' frames ∧ m'.store = bindArgs store act args ∧
      m'.trace = (row.emit st.id (bindEvents act args)).trace ∧
      ∃ x, m'.strand? s = some x ∧ x.frames = frames := by
  have sid := h.strandId
  have hrec := afterRow_record h.2.1.1 st.id store evs
  obtain ⟨hst, _, hstr⟩ := afterRow_state m st.id store evs
  have hone := hstr.trans (h.oneStrand hseq)
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  simp only [applyControl] at hc
  cases hc
  refine ⟨installed_step _ _ ?_ hp ?_, ?_, ?_, ?_⟩
  · simp only [Machine.setCounts, Machine.emit_strands, hone]
  · simp only [Machine.setCounts, Machine.emit, hrec, ↓reduceIte]
  · simp only [commit, Machine.setStrand, Machine.setCounts, Machine.emit, hrec, ↓reduceIte, hst]
  · exact emit_trace_store _ _ _ _
  · rw [← sid]
    simp [Machine.strand?, commit, Machine.setStrand, Machine.setCounts, Machine.emit_strands, hone]

/-- Recover the checked argument list, independently of the location
that happened to satisfy the control's existential check. -/
private theorem UpdatePush.checkedArgs (u : UpdatePush R) :
    u.args.map Prod.fst = ((R.prog[u.fa]?).map Body.boundNames).getD [] ∧
    callArgsMatch u.ctx R.prog (R.val u.before u.caller) u.store u.caller.act
      u.input u.node.evs u.events (.call u.callee.point u.args [u.dest] u.resume) = true := by
  obtain ⟨c, a, node, here, acts, leaves⟩ := stepRealizes_ok
    (u.step.realizesRow u.pending u.mode u.frames u.result u.point)
  simp only [u.lookup, Option.some.injEq, Prod.mk.injEq] at here
  obtain ⟨rfl, rfl, rfl⟩ := here
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  unfold controlMatches at ctrl
  generalize nodeReleases u.ctx u.input u.node.evs = z at ctrl
  obtain ⟨rels, ends⟩ := z
  simp only [u.last, Bool.and_eq_true] at ctrl
  exact ⟨beq_iff_eq.mp ctrl.2.1.1.2, (stepLeaves_parts leaves).callArgsMatch⟩

/-- The first parameter, saved result and written target have the same
type. The fitting value of parameter zero is the one recorded by the
marked consumption, or the one still present after a copying update. -/
private theorem UpdatePush.oldValue (u : UpdatePush R) :
    ∃ t name old, u.ctx.body.placeTy u.ctx.tc u.target = some t ∧
      argumentLayoutTyped u.ctx.tc u.ctx.body u.target = true ∧ u.body.result = some t ∧
      (u.body.params[0]?).map (·.2.1) = some t ∧ u.args[0]? = some (name, Held.owned old) ∧
      fitsTy u.ctx.tc t old = true ∧
      updateMatches u.ctx (R.val u.before u.caller) u.store u.caller.act u.input
        (stateBeforeLast u.ctx u.input u.node.evs) u.node.evs u.events u.target [u.dest] old = true := by
  have matched := u.checkedArgs.2
  simp only [callArgsMatch, u.last, paramTys, u.declared, Option.map_some, Option.getD_some,
    List.length_map, Bool.and_eq_true] at matched
  obtain ⟨t, name, old, param, arg, fit, same⟩ :=
    (checked_update (c := u.ctx) (val := R.val u.before u.caller) (store := u.store)
      (act := u.caller.act) (sa := stateBeforeLast u.ctx u.input u.node.evs) (written := u.actuals)
      (updateMatches u.ctx (R.val u.before u.caller) u.store u.caller.act u.input
        (stateBeforeLast u.ctx u.input u.node.evs) u.node.evs u.events u.target [u.dest])
      (u.body.params.map (fun x : String × Ty × BindMode => x.2.1)) (u.args.take u.body.params.length) matched.1.1).2.2
  have positive := (List.getElem?_eq_some_iff.mp param).1
  rw [List.length_map] at positive
  rw [List.getElem?_take_of_lt positive] at arg
  rw [List.getElem?_map] at param
  have types : u.ctx.body.placeTy u.ctx.tc u.target = some t ∧
      argumentLayoutTyped u.ctx.tc u.ctx.body u.target = true ∧ u.body.result = some t := by
    obtain ⟨b, hb, _, hn, ctx⟩ := nodeAt?_some u.lookup
    have h := typed_last_event u.step.1.1.2.2.2.1 hb hn u.last
    rw [ctx]
    change b.placeTy R.tc u.target = some t ∧ argumentLayoutTyped R.tc b u.target = true ∧ _
    cases hp : b.placeTy R.tc u.target with
    | none => simp [evTyped, u.declared, hp] at h
    | some v =>
      simp only [evTyped, u.declared, hp, param, Bool.and_eq_true] at h
      obtain rfl := Option.some.inj (beq_iff_eq.mp h.1.2)
      exact ⟨rfl, h.1.1.1, beq_iff_eq.mp h.1.1.2⟩
  exact ⟨t, name, old, types.1, types.2.1, types.2.2, param, arg, fit, same⟩

/-- The target and each reference argument are compared at the same
boundary, with the same interpretation of covers. Taking a value compares
the whole argument. Copying compares only the storage its write selects. -/
private theorem UpdatePush.matchWrites (u : UpdatePush R) (hseq : R.prog.sequential = true)
    (boundaries : RowBoundaryWitnesses)
    (selected : resolvePlace u.ctx.tc u.ctx.body (R.val u.before u.caller) u.store u.caller.act u.target =
      some (.one u.dest)) :
    u.writeSelections := by
  obtain ⟨names, matched⟩ := u.checkedArgs
  obtain ⟨b, hb, hin, hn, ctx⟩ := nodeAt?_some u.lookup
  let c := ctxAt R.tc (R.pr u.fn) b u.j
  change u.ctx = c at ctx
  have ha := Realized.stateAt_of (R := R) hb hin
  rw [ctx] at matched
  obtain ⟨cb, hcb, sub, bind, _, call⟩ := u.step.checkedEntry hseq u.pending u.mode u.frames u.result
    hb hn ha u.last (fa := u.fa) (ws := u.written) rfl names matched
  have eq := Option.some.inj (hcb.symm.trans u.declared)
  subst cb
  have params := (u.step.1.comparedRows hb hn ha u.last u.declared sub).1
  have attr := u.step.1.attributedWrites hb hn ha u.last sub
  obtain ⟨_, store, _, x, sx, fx⟩ := u.step.callControl hseq u.pending u.mode u.frames u.result
  obtain ⟨y, sy, fy⟩ := u.pushed
  have eq := Option.some.inj (sy.symm.trans sx)
  subst y
  have act := congrArg Frame.act (List.cons.inj (fy.symm.trans fx)).1
  dsimp only [UpdatePush.writeSelections]
  rw [ctx] at selected ⊢
  obtain ⟨node, hn', _, ctrl, _⟩ :=
    u.step.realizedNode u.pending u.mode u.frames u.result u.point hb ha
  have eq := Option.some.inj (hn'.symm.trans hn)
  subst node
  obtain ⟨k, _, _, _, _, edge, _⟩ := callEdge (R := R) (m := u.before) (f := u.caller) hn ctrl
  obtain ⟨_, out, _⟩ := u.step.1.edgeStates hb hn ha u.last edge
  let row := u.step.callContext u.pending u.mode u.frames u.result u.point hb hn ha out
    u.last (fa := u.fa) (ws := u.written) rfl
  obtain ⟨G, now, prior, _, cut, good, shared, facts, _⟩ := row.sharedBeforeLast boundaries u.last
  have ready := updateReady (accepted_last_event u.step.1.1.1 u.lookup u.last)
  rw [ctx] at ready
  obtain ⟨_, _, old, _, _, _, _, _, _, valid⟩ := u.oldValue
  rw [ctx] at valid
  obtain ⟨l, hl, target, includes, left⟩ := CallAccess.selectedTarget (d := row) (old := old)
    (split_last u.last) cut good shared ready rfl selected valid
  have formed := call.rowBefore (d := row) (e := .update u.target u.fa u.actuals u.written)
    u.last (fa := u.fa) (ws := u.written) rfl u.declared cut
  intro w hw
  rw [store, act] at hw
  obtain ⟨d, i, p, v, _, hd, cat, sel, hwritten, _⟩ :=
    call.writeActual bind params attr hw
  have a := sel.toRowActual
  have entry := a.substituted hd
  rw [cat] at entry
  refine ⟨i, d.path.subst p, l, entry, hl, ?_⟩
  split
  · obtain ⟨q, hq, rfl⟩ := heldRowPlaces_target hwritten
    obtain ⟨r, hr, x, hx, right⟩ := a.baseOperand call good shared (formed _ _ _ _ a)
    have targets : v.targets = some x.places := by
      cases v <;> simp [Held.sel?] at hx <;> subst x <;> rfl
    rw [targets, Option.getD_some] at hq
    refine ⟨p, r, q, a.actual, hr, ov_covers_below q _, ?_⟩
    intro sep
    exact ((RowComparison.compare facts left right).2.2 sep).1 u.dest includes q hq
  · obtain ⟨r, hr, x, hw', right⟩ := a.operand call good shared (formed _ _ _ _ a) hwritten
    refine ⟨r.extend (d.path.steps.map RowStep.toStepR), ?_, ?_⟩
    · rw [RowComparison.resolve_row_subst]
      exact List.mem_map_of_mem hr
    · intro sep
      exact ((RowComparison.compare facts left right).2.2 sep).1 u.dest includes w hw'

/-- Both sides of the call-site comparison are interpreted at the
boundary before the update. Sharing at later boundaries alone would
lose a holder invalidated by this very event. -/
theorem updateEntryApart_of_sequential (boundaries : RowBoundaryWitnesses)
    (hseq : R.prog.sequential = true) (u : UpdatePush R) :
    (writeEntryPlaces u.after.store u.body u.callee.act).all (apartFromDest [u.dest]) = true :=
  updateEntryApart_of_push u (u.matchWrites hseq boundaries)

omit [Code C P] [DecidableEq Ty] in
/-- The same lookup equality applies when pushing a frame and when
dropping it. Roots of the top activation are the only exception. -/
private theorem topRootTy (hseq : R.prog.sequential = true) (g : Frame P) (fs : List (Frame P))
    (st : Store) (r : Root) (ho : ∀ x, r ≠ .binding g.act x) :
    R.rootTy (g :: fs) st r = R.rootTy fs st r := by
  cases r with
  | binding a x =>
    have hne : g.act ≠ a := by
      intro he
      exact ho x (by rw [he])
    simp [Realized.rootTy, stackRootTy, hne]
  | state o => rw [RowKept.state_untyped hseq, RowKept.state_untyped hseq]
  | _ => rfl

omit [Code C P] [DecidableEq Ty] in
/-- Changing a frame's point within its function keeps all declarations. -/
private theorem callRootTy {resume : P} {fn j k : Nat} (hseq : R.prog.sequential = true)
    (hfn : R.nodeOf f.point = some (fn, j)) (hk : R.nodeOf resume = some (fn, k))
    (g : Frame P) (fs : List (Frame P)) (st : Store) (r : Root) (ho : ∀ x, r ≠ .binding g.act x) :
    R.rootTy (g :: { f with point := resume } :: fs) st r = R.rootTy (f :: fs) st r := by
  rw [topRootTy (R := R) hseq g _ st r ho]
  exact congrFun (congrFun (stackRootTy_point (prog := R.prog) hfn hk) st) r

/-- Install the actuals and their entry copies in the fresh frame. The
resume edge supplies the range invariant on the store left by the row.
The callee's first node may also be a loop header. -/
private theorem Realized.StepFrom.calleeFrame {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hend : m'.ended = none)
    {fn j k fa : Nat} {b cb : Body Ty} {u : AState Ty}
    (hfn : R.nodeOf f.point = some (fn, j))
    (hk : R.nodeOf resume = some (fn, k)) (hen : R.nodeOf entry = some (fa, 0))
    (hcb : R.prog[fa]? = some cb)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] u = true)
    (hv : ArgumentValues R.tc store (R.rootTy st.frames store) cb args) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    let g : Frame P := { point := entry, act, dests, origin := f.origin }
    EntryBindings cb store act args → BasesOutside cb act args →
    rowsApartHeld (bindArgs store act args) cb act = true →
    R.FrameAgreesAt m' (g :: { f with point := resume } :: fs) g [] [] := by
  intro row act g hbind hout hap
  obtain ⟨hi, hst, htr, _⟩ := h.callControl hseq hp hm hs hr
  have hnode := h.entryNode hseq hi hend hen hcb
  apply h.1.atEntry (f := g) hen hcb hnode
  have ha := (h.callFresh hseq hp hm hs hr).1
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hag
  have hw : rangesWellFormed store = true := hag.1.2.2.2
  rw [hst, htr]
  refine hbind.agree ha hv hout hw ?_ hap row st.id (afterRow_record h.2.1.1 _ _ _) _
  rw [Realized.rootTy_store hseq _ (bindArgs store act args) store, hs]
  exact callRootTy (R := R) hseq hfn hk g fs store

/-- The first waiting frame has changed its point, and agrees at its
resume node in the valuation it has after the step. All the older frames
keep their points as well as their valuations. -/
private theorem Realized.StepFrom.callVal (h : R.StepFrom m s st m')
    (hs : st.frames = f :: fs) {fn k : Nat} {b : Body Ty} {a : AState Ty}
    (hk : R.nodeOf g.point = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hu : R.stateAt fn k = some a) (callee : Frame P)
    (hi : Installed m' (callee :: g :: fs))
    (head : R.FrameAgreesAt m' (callee :: g :: fs) callee [] [])
    (caller : frameAgrees R.tc (R.val m' g) m'.store m'.trace (R.rootTy (callee :: g :: fs) m'.store)
      b g.act callee.dests [] a = true)
    (waits : R.WaitsHeldAt m' g callee) (pending : R.PendingHeld m' g fs callee.dests callee)
    (older : (R.valuedAt m).SuspendedAgree m' (callee :: g :: fs) callee.dests g fs) :
    R.AllAgree m' := by
  have hrest : ∀ x ∈ fs, R.val m' x = R.val m x := by
    intro x hx
    exact h.waitingVal hs hi hx (List.mem_cons_of_mem _ hx) rfl
  apply hi.agree
  refine ⟨head, ⟨fn, k, b, a, hk, hb, hu, caller⟩, waits, pending, ?_⟩
  exact (Realized.suspendedAgree_valuedAt (R := R) (m := m) (x := m') (y := m')
    (frames := callee :: g :: fs) rfl rfl callee.dests g fs hrest).mp older

/-- Once the callee and its link to the caller are established, the
argument fold preserves agreement all the way down the old stack.
Only the caller's point changes. Its result and every older pending
result remain exempt at exactly the same places as after the row. -/
private theorem Realized.StepFrom.callBelow {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hw : SuspendedFramesAgree)
    (hedge : EdgeKeepsAgreement)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {b : Body Ty} {node : Node Ty} {o u : AState Ty}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hed : k ∈ node.succ ∨ node.back = some k)
    (ho : R.outAt fn j = some o)
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (hen : R.nodeOf entry = some (fa, 0))
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] o = true) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    let callee : Frame P := { point := entry, act, dests, origin := f.origin }
    R.FrameAgreesAt m' (callee :: { f with point := resume } :: fs) callee [] [] →
    waitsHeld R.tc R.prog R.pr (bindArgs store act args) fn k f.act fa act dests = true →
    R.PendingHeld m' { f with point := resume } fs dests callee →
    R.AllAgree m' := by
  intro row act callee head waits pending
  let caller := { f with point := resume }
  let frames := callee :: caller :: fs
  obtain ⟨hi, hst, htr, _⟩ := h.callControl hseq hp hm hs hr
  obtain ⟨hpost, hlt⟩ := h.rowBound hseq hp hm hs hr
  have hrow : row.store = store := (afterRow_state m st.id store evs).1
  have view : BelowView act.2 row.store m'.store := by
    rw [hrow, hst]
    exact BelowView.bind store act args
  have href : EarlierRefs act.2 row.store := by rw [hrow]; exact hpost.refs.earlier
  have keys : KeysBelow act.2 row.store := by
    rw [hrow]
    exact keysAfterRow h.1 (h.running hp hm hs) hr _
  have ht : ∀ r, RootBelow act.2 r → R.rootTy frames m'.store r = R.rootTy st.frames row.store r := by
    rw [Realized.rootTy_store hseq frames m'.store row.store, hs]
    exact fun r hroot => callRootTy (R := R) hseq hfn hk callee fs row.store r (RootBelow.outside hroot)
  have hv : KeepsHeldValid act.2 row.store row.trace m'.trace := by
    rw [htr]
    exact fun r _ _ _ _ _ hv => bindEvents_valid row st.id act args r
      (afterRow_record h.2.1.1 _ _ _) (.inl hv)
  have ranges : rangesWellFormed m'.store = true := by
    obtain ⟨_, _, _, _, _, _, _, hf⟩ := head
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hf
    exact hf.1.2.2.2
  have hfa : f.act.2 < act.2 := hlt f (by rw [hs]; exact List.mem_cons_self)
  have hfs : ∀ z ∈ fs, z.act.2 < act.2 := by
    intro z hz
    exact hlt z (by rw [hs]; exact List.mem_cons_of_mem _ hz)
  have carried := h.resumeCarried (g := caller) hs hi rfl hk hb hu
  apply h.callVal (g := caller) hs hk hb hu callee hi head
  · apply hedge C P Ty R fn j k b node o u (R.val m f) (R.val m' caller) m'.store m'.trace
      (R.rootTy frames m'.store) f.act dests [] h.1.1.1 h.1.1.2.1 hb hn hed ho hu carried
    apply view.frame hfa href ht keys (BelowView.noChange _) hv ranges
    rw [hrow]
    exact hag
  · refine ⟨fn, k, fa, 0, hk, hen, ?_⟩
    rw [hst]
    exact waits
  · exact pending
  · refine view.suspended (R := R) href keys ht hv ranges (above := f) (BelowView.noChange _)
      (view.writes hfa) hfs rfl rfl ?_
      (h.waitingAfterRow hw hp hm hs hr)
    change (R.nodeOf resume).map Prod.fst = (R.nodeOf f.point).map Prod.fst
    rw [hk, hfn]
    rfl

/-- Pop the callee before writing a result. The caller and its callers
still allow exactly the same pending destinations as before the pop. -/
private theorem Realized.StepFrom.afterDrop {r : List Owned} {y : Machine P}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hw : SuspendedFramesAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret r))
    (hstore : y.store = store.dropActivation f.act)
    (htrace : y.trace = ((m.afterRow st.id store evs).emit st.id
      (activationEnd (m.afterRow st.id store evs) f.act)).trace) :
    (∃ o, Creation.Tracked o y.store y.trace) ∧
    (R.valuedAt m).FrameAgreesAt y (g :: fs) g f.dests [] ∧
    (R.valuedAt m).PendingHeld y g fs f.dests f ∧
    (R.valuedAt m).SuspendedAgree y (g :: fs) f.dests g fs := by
  let row := m.afterRow st.id store evs
  have hrow : row.store = store := (afterRow_state m st.id store evs).1
  have safe : Creation.Safe row := by
    have origins := Creation.origins_at (R := R) hseq h.1.1
    have before := Creation.safe_reached hseq h.1.1 origins h.1.2.2.1
    have writes := (before.strands st (List.mem_of_find?_eq_some h.2.2.1)).1
    exact (before.row (origins m before) (h.running hp hm hs) writes hr).1
  constructor
  · have track := trackedStore (safe.drop st.id f.act)
    have hes : (row.emit st.id (activationEnd row f.act)).store = store := by
      simp only [Machine.emit, safe.record, ↓reduceIte, hrow]
    rw [hstore, htrace]
    change ∃ o, Creation.Tracked o (store.dropActivation f.act)
      (row.emit st.id (activationEnd row f.act)).trace
    rw [Machine.dropActivation_store, hes] at track
    exact track
  have closed : EarlierRefs f.act.2 row.store := by
    rw [hrow]
    exact (h.rowBound hseq hp hm hs hr).1.earlier _ (by rw [hs]; exact List.mem_cons_self)
  have keys : KeysBelow f.act.2 row.store := by
    rw [hrow]
    exact keysAfterRow h.1 (h.running hp hm hs) hr _
  have valid : KeepsHeldValid f.act.2 row.store row.trace y.trace := by
    rw [htrace]
    exact closed.endValid (act := f.act) keys safe st.id
  have view : BelowView f.act.2 row.store y.store := by
    rw [hrow, hstore]
    exact BelowView.drop store f.act
  have ty : ∀ q, RootBelow f.act.2 q → R.rootTy (g :: fs) y.store q = R.rootTy st.frames row.store q := by
    rw [Realized.rootTy_store hseq (g :: fs) y.store row.store, hs]
    exact fun q hq => (topRootTy (R := R) hseq f _ row.store q (RootBelow.outside hq)).symm
  obtain ⟨_, _, _, stack⟩ := h.1.stack hseq h.2.2.1
  rw [hs, StackBelow] at stack
  have older := StackBelow.lt stack.2.2.2
  have middle := older g List.mem_cons_self
  have old := h.waitingAfterRow hw hp hm hs hr
  rw [Realized.SuspendedAgree] at old
  obtain ⟨⟨fn, j, b, a, hn, hb, hu, hf⟩, _, pending, tail⟩ := old
  have ranges : rangesWellFormed y.store = true := by
    have before : rangesWellFormed row.store = true := by
      simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hf
      exact hf.1.2.2.2
    rw [hstore, ← hrow]
    exact BelowView.dropRanges f.act before
  refine ⟨⟨fn, j, b, a, hn, hb, hu, view.frame middle closed ty keys (BelowView.noChange _) valid ranges hf⟩,
    view.pendingHeld (R := R.valuedAt m) older pending, ?_⟩
  exact view.suspended (R := R) (above := g) (next := g) closed keys ty valid ranges
    (BelowView.noChange _) (view.writes middle)
    (fun z hz => older z (List.mem_cons_of_mem _ hz)) rfl rfl rfl tail

/-- A lifecycle write of an owned result changes the store by a single
put. It emits the write access and no reference binding. -/
private theorem resultWrite {n u : Machine P} {d : Place} {v : Owned} {holding : List ObjId}
    (hr : n.record = true) (hw : lifecycleWrite n s holding d (.owned v) = .ok u) :
    u.record = true ∧ n.store.put d (some (.owned v)) = some u.store ∧
    u.trace = (n.emit s [.access { kind := .write, place := d }]).trace := by
  have he : EvKind.ofWrite { kind := .write, place := d } d (.owned v) =
      [.access { kind := .write, place := d }] := by
    cases hd : d.path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, hd, Held.targets, RowEvent.toEvKind]
  simp only [lifecycleWrite, he] at hw
  split at hw
  · cases hw
    refine ⟨?_, ?_, ?_⟩
    · simp [Machine.emit, hr]
    · simp only [Machine.emit, hr, ↓reduceIte]
      assumption
    · exact emit_trace_store _ _ _ _
  · cases hw

/-- Dropping an activation keeps the record and the strands an emitted
event reads, so it leaves the trace an emission makes. -/
private theorem emit_trace_drop (m : Machine P) (act : ActId) (s : StrandId) (ks : List EvKind) :
    ((m.dropActivation act).emit s ks).trace = (m.emit s ks).trace := by
  unfold Machine.emit
  by_cases hr : m.record = true
  · have hd : (m.dropActivation act).record = true := hr
    simp only [hd, hr, ↓reduceIte] <;> rfl
  · have hd : ¬(m.dropActivation act).record = true := hr
    simp only [hd, hr] <;> rfl

/-- Writing one result is one lifecycle write. -/
private theorem writePairs_one (n : Machine P) (s : StrandId) (holding : List ObjId) (d : Place)
    (v : Held) : writePairs n s holding [(d, v)] = lifecycleWrite n s holding d v := by
  cases hw : lifecycleWrite n s holding d v <;> simp [writePairs, hw]

/-- A return to an older frame that steps drops the returning activation,
writes its results to the frame's destinations and goes on with the
caller on top. -/
private theorem applyControl_ret_cons {env : Env} {n n' : Machine P} {x : Strand P} {f g : Frame P}
    {rest : List (Frame P)} {results : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env n x f (g :: rest) (.ret results) accs eff = .next n' e) :
    ∃ y, writePairs ((n.emit x.id (activationEnd n f.act)).dropActivation f.act) x.id x.writes
        (if !f.dests.isEmpty then (f.dests.map x.reached).zip (results.map Held.owned) else []) = .ok y ∧
      n' = y.setStrand { x with frames := g :: rest } ∧ e = eff := by
  simp only [applyControl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · first | cases h | simp at h
  split at h
  · rename_i y hw
    cases h
    exact ⟨y, hw, rfl, rfl⟩
  · cases h

/-- A return to an older frame first drops the returning activation.
Only a recorded destination causes a write, to precisely that place. -/
private theorem Realized.StepFrom.returnControl {r : List Owned} (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret r)) :
    let row := m.afterRow st.id store evs
    let ended := row.emit st.id (activationEnd row f.act)
    let dropped := store.dropActivation f.act
    Installed m' (g :: fs) ∧
      ((f.dests = [] ∧ m'.store = dropped ∧ m'.trace = ended.trace) ∨
       ∃ d v, f.dests = [d] ∧ r = [v] ∧ dropped.put d (some (.owned v)) = some m'.store ∧
         m'.trace = (ended.emit st.id [.access { kind := .write, place := d }]).trace ∧
         ∃ fn j t, R.nodeOf f.point = some (fn, j) ∧ fitsTy R.tc t v = true ∧
           R.ResultSite g fn d t) := by
  let row := m.afterRow st.id store evs
  let ended := row.emit st.id (activationEnd row f.act)
  let dropped := store.dropActivation f.act
  let before := ended.dropActivation f.act
  have hrec : row.record = true := afterRow_record h.2.1.1 st.id store evs
  have hstore : row.store = store := (afterRow_state m st.id store evs).1
  have hend : ended.store = store := by simp [ended, Machine.emit, hrec, hstore]
  have hdrop : before.store = dropped := by
    change ended.store.dropActivation f.act = dropped
    rw [hend]
  have hpre : before.record = true := by
    simp [before, ended, Machine.dropActivation, Machine.dropActivations, Machine.emit, hrec]
  have hstr : before.strands = [st] := by
    change (row.emit st.id (activationEnd row f.act)).strands = [st]
    rw [Machine.emit_strands]
    exact (afterRow_state m st.id store evs).2.2.trans (h.oneStrand hseq)
  have hreach := (h.returnSite hseq hs).1
  have shape := savedDests h hseq hs
  obtain ⟨n, eff, hc, rfl⟩ := h.control hp hm hs hr
  obtain ⟨x, hw, rfl, rfl⟩ := applyControl_ret_cons hc
  rcases shape with hd | ⟨d, hd⟩
  · rw [hd] at hw
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, writePairs] at hw
    cases hw
    exact ⟨installed_step _ _ hstr hp hpre, .inl ⟨hd, hdrop, rfl⟩⟩
  · obtain ⟨fn, j, cb, a, hn, hb, _⟩ := (h.beforeRow hp hm hs).1
    obtain ⟨t, v, _, rfl, hfit, hsite⟩ := h.received hseq hp hm hs hr hn hb hd
    rw [hd] at hw
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, writePairs_one,
      show ({ st with steps := st.steps + 1 } : Strand P).reached d = d from hreach d] at hw
    obtain ⟨hu, hput, ht⟩ := resultWrite hpre hw
    rw [hdrop] at hput
    refine ⟨installed_step _ _ ((lifecycleWrite_strands hw).trans hstr) hp hu,
      .inr ⟨d, v, hd, rfl, hput, ?_, fn, j, t, hn, hfit, hsite⟩⟩
    exact ht.trans (emit_trace_drop ended f.act st.id _)

omit [Code C P] [DecidableEq Ty] in
/-- The result and the argument temporaries have different names.
Consequently a local commit preserves both sources of entry writes. -/
private theorem localWrites (u : Store) (act : ActId) (name : String) (v : Owned)
    (user : machineName name = false) (b : Body Ty) :
    writeEntryPlaces (u.setRoot (.binding act name) (some (.owned v))) b act =
      writeEntryPlaces u b act := by
  have same (x : String) (hx : machineName x = true) :
      (u.setRoot (.binding act name) (some (.owned v))).root? (.binding act x) =
        u.root? (.binding act x) := by
    apply Store.root?_setRoot_other
    intro eq
    cases eq
    simp [user] at hx
  have entry (x : String) := same _ (Creation.entry_machine x)
  have arg (i : Nat) := same _ (Creation.argument_machine i)
  unfold writeEntryPlaces
  apply congrArg (fun k : RowEntry → List Place => b.row.flatMap k)
  funext e
  cases b.params.findIdx? (·.1 == e.path.param) with
  | none => simp [entry]
  | some i => simp [entry, arg]

/-- A return writes an owned value. Even for a nested target, the
binding that changes therefore holds an owned value afterwards. -/
private theorem resultRoot {u v : Store} {d : Place} {w : Owned}
    (put : u.put d (some (.owned w)) = some v) :
    ∃ z, v = u.setRoot d.root (some (.owned z)) := by
  simp only [Store.put] at put
  split at put
  · exact ⟨w, (Option.some.inj put).symm⟩
  · split at put
    all_goals first
      | (cases put; done)
      | (obtain ⟨z, _, eq⟩ := Option.map_eq_some_iff.mp put; exact ⟨z, eq.symm⟩)

omit [Code C P] [DecidableEq Ty] in
private theorem EarlierRefs.writeValid {n : Nat} {u : Store} {tr : History} {d : Place}
    (hr : EarlierRefs n u) (hk : KeysBelow n u) (hd : ¬RootBelow n d.root)
    (view : BelowView n u m'.store)
    (recorded : ∀ r w ts, m'.store.root? r = some w → w.targets = some ts →
      ∃ i, lastBind m'.trace r = some (i, ts, w.support))
    (s a : StrandId) (ht : m'.trace = tr.push ⟨s, Creation.written d, a, false⟩) :
    KeepsHeldValid n u tr m'.trace := by
  intro r below w ts hw targets valid
  obtain ⟨i, last⟩ := recorded r w ts ((view.root r below).trans hw) targets
  rw [ht] at last ⊢
  simp only [Creation.last_push, Creation.written] at last
  have bound := (selection_targets targets).mp (hr _ (ov_root?_mem hw) below)
  have other (q : Place) (hq : RootBelow n q.root) : q.root ≠ d.root := by
    intro eq
    exact hd (eq ▸ hq)
  exact Creation.write_valid last valid (fun q hq => .inl (other q (bound.1 q hq)))
    (fun q hq => other q (bound.2 q hq)) (fun q hq => other q (hk r w below hw q hq)) s a

omit [Code C P] [DecidableEq Ty] in
private theorem resultTrace {ended : Machine P} {d : Place}
    (recOn : ended.record = true)
    (trace : m'.trace = (ended.emit s [.access { kind := .write, place := d }]).trace) :
    m'.trace = ended.trace.push ⟨s, Creation.written d, ended.originOf s, false⟩ := by
  rw [trace]
  change (ended.emit s [Creation.written d]).trace = _
  simp only [Machine.emit, recOn, ↓reduceIte, List.map_cons, List.map_nil, history_cons]
  simp

omit [Code C P] in
/-- An owned value written to a declared binding of the frame `above`
discharges the pending place `d` under that binding for every older frame.
None of them can refer into `above`, even through a range base or a key set, so the
exemption at `d` covers nothing they read. A return to a local binding and
the handle a creation writes both end this way. -/
theorem localWriteBelow {x y : Machine P} {frames : List (Frame P)} {above : Frame P}
    {name : String} {v : Owned} {d : Place} {a : StrandId}
    (root : d.root = .binding above.act name) (user : machineName name = false)
    (stored : y.store = x.store.setRoot (.binding above.act name) (some (.owned v)))
    (trace : y.trace = x.trace.push ⟨s, Creation.written d, a, false⟩)
    (earlier : EarlierRefs above.act.2 x.store) (keys : KeysBelow above.act.2 x.store)
    (recorded : ∀ r w ts, y.store.root? r = some w → w.targets = some ts →
      ∃ i, lastBind y.trace r = some (i, ts, w.support))
    (ranges : rangesWellFormed x.store = true)
    (types : R.rootTy frames y.store = R.rootTy frames x.store)
    (older : ∀ z ∈ fs, z.act.2 < above.act.2)
    (old : (R.valuedAt m).SuspendedAgree x frames [d] above fs) :
    (R.valuedAt m).SuspendedAgree y frames [] above fs := by
  have view : BelowView above.act.2 x.store y.store := by
    rw [stored]
    exact BelowView.commit _ _ _ _
  have away : ¬RootBelow above.act.2 d.root := by
    rw [root]
    exact Nat.lt_irrefl _
  have valid : KeepsHeldValid above.act.2 x.store x.trace y.trace :=
    earlier.writeValid keys away view recorded s a trace
  have outside : BelowView.Outside above.act.2 [d] := by
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact away
  have formed : rangesWellFormed y.store = true := by
    rw [stored]
    apply List.all_eq_true.mpr
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact List.all_eq_true.mp ranges z (List.mem_filter.mp hz).1
  refine view.suspended (R := R) (above := above) (next := above) (extra := [d]) (holes := [])
    earlier keys (fun r _ => congrFun types r) valid formed outside ?_ older rfl rfl rfl old
  rw [stored]
  exact localWrites _ _ _ _ user

/-- A return to a binding of the caller, or to a part of that binding,
discharges the pending destination throughout the older stack. Earlier
activations cannot refer into the caller, even through a range base. -/
private theorem Realized.StepFrom.localReturnBelow {r : List Owned} {d : Place} {name : String}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hw : SuspendedFramesAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret r)) (hd : f.dests = [d])
    (root : d.root = .binding g.act name) (user : machineName name = false) :
    (R.valuedAt m).SuspendedAgree m' (g :: fs) [] g fs := by
  obtain ⟨_, control⟩ := h.returnControl hseq hp hm hs hr
  rcases control with ⟨discard, _⟩ | ⟨q, v, hq, _, put, trace, _⟩
  · rw [hd] at discard
    cases discard
  have eq := (List.cons.inj (hq.symm.trans hd)).1
  subst q
  let ended := (m.afterRow st.id store evs).emit st.id
    (activationEnd (m.afterRow st.id store evs) f.act)
  let x := { ended with store := store.dropActivation f.act }
  obtain ⟨_, head, _, tail⟩ := h.afterDrop hseq (y := x) hw hp hm hs hr rfl rfl
  rw [hd] at tail
  obtain ⟨z, commit⟩ := resultRoot put
  rw [root] at commit
  have ranges : rangesWellFormed x.store = true := by
    obtain ⟨_, _, _, _, _, _, _, hf⟩ := head
    simp only [frameAgrees, Bool.and_eq_true] at hf
    exact (Bool.and_eq_true_iff.mp hf.1.2.2).2
  have earlier : EarlierRefs g.act.2 x.store := by
    have cut := (h.rowBound hseq hp hm hs hr).1.earlier g.act.2
      (by rw [hs]; simp [frameCuts])
    exact fun p mem => cut p (List.mem_filter.mp mem).1
  have keys : KeysBelow g.act.2 x.store := by
    intro r w below found
    have dropped := Store.root?_of_dropActivation found
    exact keysAfterRow h.1 (h.running hp hm hs) hr _ r w below dropped
  have safe := Creation.safe_reached hseq h.1.1 (Creation.origins_at (R := R) hseq h.1.1)
    (h.1.2.2.1.tail (s := .strand s) h.2.2.2.1)
  have recOn : ended.record = true := by
    simp [ended, Machine.emit, afterRow_record h.2.1.1]
  obtain ⟨_, _, _, stack⟩ := h.1.stack hseq h.2.2.1
  simp only [hs, StackBelow] at stack
  exact localWriteBelow (R := R) (x := x) root user commit
    (resultTrace (ended := ended) (m' := m') (s := st.id) (d := d) recOn trace) earlier keys
    (fun _ _ _ hw ht => recordedHolder safe hw ht) ranges
    (Realized.rootTy_store (R := R) hseq (g :: fs) m'.store x.store)
    (StackBelow.lt stack.2.2.2.2.2.2) tail

/-! ## Receiving a result at a whole binding -/

omit [Code C P] in
private theorem resultOutput {c : Ctx Ty} {input : AState Ty} {events : List (Ev Ty)}
    {fn : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {name : String}
    (he : events.getLast? = some (.call fn args ws (some name) false)) :
    ∃ u, (passEvents c input events).1 = (writeEffect c u (wholeOf name)).bind name := by
  have binds (a : AState Ty) :
      ∃ u, (callStep c a args ws (some name)).1 = (writeEffect c u (wholeOf name)).bind name := by
    unfold callStep
    generalize args.foldl _ (a, ([] : List OwnRejection)) = z
    cases z
    exact ⟨_, rfl⟩
  rw [split_last he]
  unfold passEvents
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact binds _

/-- Read the destination at the actual successor, including a backedge.
The call binds the name last, and the settled pass preserves its liveness. -/
private theorem Realized.Reached.receiver {fi j k fn : Nat} {node : Node Ty} {b : Body Ty}
    {a : AState Ty} {name : String} {t : Ty} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (h : R.Reached m) (hseq : R.prog.sequential = true) (point : R.nodeOf g.point = some (fi, k))
    (hb : R.prog[fi]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fn args ws (some name) false))
    (hd : b.decl? name = some (t, .own)) (ha : R.stateAt fi k = some a) {rs : Store} :
    Creation.Receiver (R.rootTy (g :: fs) rs) b a g.act name t ∧ Joins.Good Creation.OffState a ∧
    ∃ o, R.outAt fi j = some o ∧ Joins.Carries k (o.atHeader k (reboundAt b k)).holders a.holders ∧
      (R.tc.primitive t = false → ∀ z ∈ o.holders, z.invalid = none → ∀ l ∈ z.targets,
        Joins.Resolved l → l.known.root = .binding name → l = .path (wholeOf name)) := by
  have real := h.1
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have hk := edge_lt real.2.1 hb hn hed
  have input := Realized.ins_of_stateAt hb ha
  obtain ⟨extra, pass⟩ := Joins.final_pass real.1 real.2.1 hb
  have output := (pass.atNode hj).after
  let o := (Joins.output R.tc (R.pr fi) b extra (analyzeBody R.tc (R.pr fi) b).pass j).1
  have ho : ((analyzeBody R.tc (R.pr fi) b).pass.outs[j]?).bind id = some o := by
    rw [output]
    rfl
  have tr := Joins.edge_transfer pass real.2.1 hb hn hed ho input
  obtain ⟨u, hu⟩ : ∃ u, o = (writeEffect (ctxAt R.tc (R.pr fi) b j) u (wholeOf name)).bind name := by
    simp only [o, Joins.output, hn, Option.getD_some]
    exact resultOutput he
  refine ⟨⟨hd, ?_, Creation.declared_name real.2.2.2.2.2.2.2.2.1 hb hd, ?_⟩,
    Creation.typed_input hseq real.1 real.2.1 real.2.2.2.1 hb input hk,
    o, Realized.outAt_of (R := R) hb output, tr.refs, ?_⟩
  · simp [Realized.rootTy, stackRootTy, point, hb, hd]
  · apply (tr.live name).mp
    show name ∈ o.live
    rw [hu]
    simp only [AState.bind]
    split
    · rename_i yes
      simpa using yes
    · simp
  · intro np z hz valid l hl resolved root
    rw [hu] at hz
    apply Creation.survives (c := ctxAt R.tc (R.pr fi) b j) resolved root
    exact Creation.valid_after_write (c := ctxAt R.tc (R.pr fi) b j) (st := u) hd np hz valid hl

/-! ## The result binding a call keeps ready -/

/-- The analysis's state after a node of a reached run's function keeps
every location of a reference variable resolved and off the state of an
atomic statement. -/
private theorem Realized.Reached.goodOut {fn j : Nat} {b : Body Ty} {node : Node Ty} {o : AState Ty}
    (h : R.Reached m) (hseq : R.prog.sequential = true) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ho : R.outAt fn j = some o) : Joins.Good Creation.OffState o := by
  have real := h.1
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨_, pass⟩ := Joins.final_pass_for real.1 real.2.1 hb (by simp [Creation.OffState])
    (Creation.formation_roots hseq real.2.2.2.1 hb)
  have out := Realized.outAt_of (R := R) hb (pass.atNode hj).after
  rw [ho] at out
  rw [Option.some.inj out]
  exact (pass.goodAt hj).2

/-- Every destination of an ordinary call is the declared result binding,
of the callee's result type [FN-3]. A discarded result has no destination. -/
private theorem Realized.StepFrom.callResultTyped {fn j fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a : AState Ty} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)}
    {name : Option String} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : R.StepFrom m s st m') (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (he : node.evs.getLast? = some (.call fa actuals writes name false))
    (hcb : R.prog[fa]? = some cb)
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true) :
    ∀ d ∈ dests, ∃ y t, name = some y ∧ d = Place.binding f.act y ∧
      b.decl? y = some (t, .own) ∧ cb.result = some t := by
  intro d hd
  unfold controlMatches at ctrl
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = z at ctrl
  obtain ⟨rels, ends⟩ := z
  simp only [he, Bool.and_eq_true] at ctrl
  have hdd := beq_iff_eq.mp ctrl.2.1.2
  cases name with
  | none =>
    simp only [Option.map_none, Option.toList_none] at hdd
    subst hdd
    cases hd
  | some y =>
    simp only [Option.map_some, Option.toList_some] at hdd
    subst hdd
    obtain rfl := List.mem_singleton.mp hd
    have typed := typed_last_event h.1.1.2.2.2.1 hb hn he
    cases de : b.decl? y with
    | none => simp [evTyped, hcb, de] at typed
    | some pair =>
      obtain ⟨ty, mode⟩ := pair
      cases mode with
      | ref => simp [evTyped, hcb, de] at typed
      | own =>
        cases hres : cb.result with
        | none => simp [evTyped, hcb, de, hres] at typed
        | some t =>
          have eq : ty = t := by
            simp only [evTyped, hcb, de, hres, Bool.and_eq_true, beq_iff_eq] at typed
            exact typed.2.1
          subst eq
          exact ⟨y, ty, rfl, rfl, de, rfl⟩

/-- The last boundary is the store returned by the row, including
the records of the final access. Its surviving holders therefore have
the physical types of their declarations in that store. -/
private theorem RowContext.qualifiedAfter (d : RowContext C P Ty) (boundaries : RowBoundaryWitnesses) :
    ∀ y ∈ d.output.holders, y.invalid = none →
      ∀ v, d.store.root? (.binding d.f.act y.name) = some v →
        v.qualified d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b y.name = true := by
  obtain ⟨G, shared⟩ := d.shares
  have witnesses := boundaries C P Ty d G shared
  have cut := d.finalBoundary
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have atJ := pass.atNode (List.getElem?_eq_some_iff.mp d.atNode).1
  have eq := Option.some.inj (Option.some.inj
    (atJ.before.symm.trans (Realized.ins_of_stateAt d.body d.state)))
  have out := Option.some.inj (d.out.symm.trans (Realized.outAt_of (R := d.R) d.body atJ.after))
  have final : d.output = (d.captures d.node.evs).input := by
    rw [out, (d.toRowRun.capturePositions d.node.evs).2.2.1]
    simp only [Joins.output, eq, d.atNode, Option.getD_some, Joins.passEvents_fst, RowRun.context]
  intro y hy hv v hv'
  rw [final] at hy
  obtain ⟨w, hw⟩ := witnesses _ _ _ cut y hy hv
  have same := Option.some.inj (hv'.symm.trans hw.1.1)
  rw [same]
  exact hw.1.2.2.2.2.1

omit [Code C P] in
/-- A primitive has no field or slot. Checking the base of a range here
matters even when the range has no elements. -/
private theorem primitiveClear {tc : TypeCells Ty} {rt : Root → Option Ty}
    {b : Body Ty} {dest : Place} {holder : String} {t : Ty} {x : Held}
    (addr : RowEdit.addressTy tc store rt dest = some t) (prim : tc.primitive t = true)
    (qualified : x.qualified tc store rt b holder = true) :
    x.selectsInside dest = false := by
  have leaf (q : Place) (a : Ty) (physical : RowEdit.addressTy tc store rt q = some a)
      (under : dest.covers q = true) : q = dest := by
    obtain ⟨r, path⟩ := dest
    obtain ⟨r', path'⟩ := q
    obtain ⟨same, tail, eq⟩ := ov_covers_iff.mp under
    change r' = r at same
    change path ++ tail = path' at eq
    subst r' path'
    cases root : rt r with
    | none => simp [RowEdit.addressTy, root] at addr
    | some u =>
      simp only [RowEdit.addressTy, root, Option.bind_some] at addr physical
      have nil := RowEdit.primitive_leaf prim (RowEdit.route_cut addr physical)
      simp [nil]
  cases hd : b.decl? holder with
  | none => simp [Held.qualified, hd] at qualified
  | some pair =>
    obtain ⟨u, mode⟩ := pair
    cases mode with
    | own => simp [Held.qualified, hd] at qualified
    | ref =>
      cases x with
      | owned => rfl
      | ref q =>
        simp only [Held.qualified, hd, Held.sel?, RowEdit.selectionTyped, beq_iff_eq] at qualified
        cases under : dest.covers q with
        | false => simp [Held.selectsInside, under]
        | true => simp [Held.selectsInside, leaf q u qualified under]
      | range q es =>
        cases base : RowEdit.storageAt tc store rt q with
        | none => simp [Held.qualified, hd, Held.sel?, RowEdit.selectionTyped, base] at qualified
        | some a =>
          obtain ⟨physical, nonprim, _⟩ := RowEdit.storage_facts base
          change dest.covers q = false
          cases under : dest.covers q with
          | false => rfl
          | true =>
            obtain rfl := leaf q a physical under
            obtain rfl := Option.some.inj (physical.symm.trans addr)
            simp [prim] at nonprim

private theorem clearOfComparison {x : Held} {left right : Sel} {dest : Place}
    (mem : dest ∈ left.places) (held : x.sel? = some right)
    (no : RowComparison.NoProper left right) : x.selectsInside dest = false := by
  cases x with
  | owned => rfl
  | range b es =>
    change some (Sel.elems b es) = some right at held
    cases held
    exact no.2 dest mem b rfl
  | ref q =>
    change some (Sel.one q) = some right at held
    cases held
    cases cover : dest.covers q with
    | false => simp [Held.selectsInside, cover]
    | true =>
      have test := no.1 dest mem q (by simp [Sel.places])
      obtain ⟨root, pre⟩ := ov_covers_iff.mp cover
      have len : q.path.length ≤ dest.path.length := by
        apply Nat.le_of_not_lt
        intro lt
        simp [machineRel, root, lt, List.isPrefixOf_iff_prefix.mpr pre] at test
      obtain ⟨tail, path⟩ := pre
      rw [← path, List.length_append] at len
      have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
      have eq : q = dest := by
        cases q
        cases dest
        simp only [empty, List.append_nil] at path
        simp only [Place.mk.injEq]
        exact ⟨root, path.symm⟩
      simp [Held.selectsInside, eq]

/-- A holder surviving an update still holds the selection used for
its comparison before the event. The accesses between these two
stores read or clear places and cannot install a different reference. -/
private theorem RowContext.updateClear (d : RowContext C P Ty) (boundaries : RowBoundaryWitnesses)
    {p : RPlace Ty} {fa : Nat} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)}
    {dest : Place} {old : Owned} {t : Ty}
    (last : d.node.evs.getLast? = some (.update p fa actuals writes))
    (out : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals writes)).1)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals writes)).2 = [])
    (ty : d.b.placeTy d.R.tc p = some t)
    (addr : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest = some t)
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true) :
    ∀ z ∈ d.output.holders, z.invalid = none → ∀ x, d.store.root? (.binding d.f.act z.name) = some x →
      x.selectsInside dest = false := by
  intro z hz hv x found
  cases prim : d.R.tc.primitive t with
  | true => exact primitiveClear addr prim (d.qualifiedAfter boundaries z hz hv x found)
  | false =>
    rw [out] at hz
    obtain ⟨live, passed⟩ := survivesUpdate ok hz hv
    obtain ⟨G, s, prior, _, cut, good, shared, facts, _⟩ := d.sharedBeforeLast boundaries last
    obtain ⟨l, hl, left, mem, chosen⟩ := CallAccess.selectedTarget (d := d)
      (split_last last) cut good shared (updateReady ok) pending selected matched
    obtain ⟨r, hr, right, held, other⟩ := RowComparison.holder good shared live hv
    have test := (RowComparison.compare facts chosen other).1 (passed (by
      change ((d.b.placeTy d.R.tc p).map d.R.tc.primitive).getD false = false
      simp [ty, prim]) l hl r hr)
    have callee : (Ev.update p fa actuals writes).callee = some (fa, writes) := rfl
    cases sel : x.sel? with
    | none => cases x <;> simp [Held.sel?, Held.selectsInside] at sel ⊢
    | some y =>
      have after : (d.store.root? (.binding d.f.act z.name)).bind Held.sel? = some y := by
        rw [found]; exact sel
      have before := RowContext.holderBefore (d := d) last callee cut after
      exact clearOfComparison mem (sel.trans (before.symm.trans held)) test

/-- No reference the caller holds valid at its resume node selects
strictly inside the result binding. For a primitive the physical route
rules this out. For any other result the call's write of the whole
binding invalidates proper descendants. The edge carries each valid
reference from one of the same name holding the same selection. -/
private theorem Realized.StepFrom.callResultClear {fn j k fa : Nat} {b : Body Ty}
    {node : Node Ty} {o u : AState Ty} {name : String} {t : Ty} {actuals : List (Arg Ty)}
    {writes : List (RPlace Ty)} {fresh : ActId} {entry resume : P} {args : List (String × Held)}
    {dests : List Place}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fa actuals writes (some name) false))
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (ho : R.outAt fn j = some o)
    (decl : b.decl? name = some (t, .own)) (point : R.nodeOf f.point = some (fn, j))
    (qualified : R.tc.primitive t = true → ∀ y ∈ o.holders, y.invalid = none →
      ∀ v, store.root? (.binding f.act y.name) = some v →
        v.qualified R.tc store (R.rootTy st.frames store) b y.name = true)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] o = true)
    (bound : m'.store = bindArgs store fresh args) (hlt : f.act.2 < fresh.2) :
    ∀ z ∈ u.holders, z.invalid = none → ∀ x, m'.store.root? (.binding f.act z.name) = some x →
      x.selectsInside (Place.binding f.act name) = false := by
  intro z hz hv x hx
  obtain ⟨recv, _, o', ho', carries, whole⟩ :=
    h.1.receiver (g := { f with point := resume }) (fs := fs) (rs := store) hseq hk hb hn hed he decl hu
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨y', hy', ny, vy, _⟩ := carries z hz hv
  have hy'' : y' ∈ o.holders.map (Holder.atHeader k (reboundAt b k)) := hy'
  obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy''
  rw [Holder.atHeader_name] at ny
  rw [Holder.atHeader_invalid] at vy
  have hx0 : store.root? (.binding f.act y0.name) = some x := by
    rw [ny, ← hx, bound]
    exact ((BelowView.bind store fresh args).root (.binding f.act z.name) hlt).symm
  cases np : R.tc.primitive t
  case true =>
    have root : R.rootTy st.frames store (.binding f.act name) = some t := by
      simp [Realized.rootTy, stackRootTy, hs, point, hb, decl]
    refine primitiveClear ?_ np (qualified np y0 hy0 vy x hx0)
    simp [RowEdit.addressTy, Place.binding, root, RowEdit.route]
  obtain ⟨x', ts, hx', ht, locs, _, _, _⟩ := holder_of_frameAgrees hag hy0 vy
  obtain rfl := Option.some.inj (hx0.symm.trans hx')
  obtain ⟨l, hl, sel⟩ := List.any_eq_true.mp locs
  obtain ⟨resolved, off⟩ := (h.1.goodOut hseq hb hn ho).holders.paths y0 hy0 l hl
  have whole' : l.known.root = .binding name → ts = [Place.binding f.act name] ∧ x.base = none := by
    intro root
    have eq := whole np y0 hy0 vy l hl resolved root
    rw [eq] at sel
    exact Creation.selected_whole sel
  have safe : Creation.Safe (m.afterRow st.id store evs) := by
    have origins := Creation.origins_at (R := R) hseq h.1.1
    have before := Creation.safe_reached hseq h.1.1 origins h.1.2.2.1
    have writes := (before.strands st (List.mem_of_find?_eq_some h.2.2.1)).1
    exact (before.row (origins m before) (h.running hp hm hs) writes hr).1
  obtain ⟨o0, track⟩ := trackedStore safe
  rw [(afterRow_state m st.id store evs).1] at track
  have outside : passedRefsOutside store f.act = true := by
    have hw := hag
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hw
    exact hw.1.2.2.1
  have inst : Creation.Installed o0 f.act name store
      (store.setRoot (.binding f.act name) (some (.owned .unit))) (m.afterRow st.id store evs).trace .unit :=
    ⟨.inl rfl, track, outside, recv.user⟩
  have off' : Creation.OffState l.known.root := by
    rw [Joins.known_root]
    exact off
  obtain ⟨_, prot⟩ := inst.location resolved off' whole' sel
  cases x with
  | owned => cases ht
  | ref q =>
    have eq : [q] = ts := Option.some.inj ht
    subst eq
    rcases prot with ⟨ap, _⟩ | ⟨eq, _⟩
    · have ne := (ap q List.mem_cons_self).2
      simp [Held.selectsInside, Place.covers, Place.binding, ne]
    · obtain rfl := (List.cons.inj eq).1
      simp [Held.selectsInside]
  | range q es =>
    have eq : es = ts := Option.some.inj ht
    subst eq
    rcases prot with ⟨_, ap⟩ | ⟨_, hb'⟩
    · have ne := (ap q rfl).2
      simp [Held.selectsInside, Place.covers, Place.binding, ne]
    · simp [Held.base] at hb'

/-- The new waiting link for an ordinary call. At the resume node the
binding still has its declared type, even before its first value arrives.
Both obligations quantify over the destinations saved by this call. -/
private theorem Realized.StepFrom.pendingCall {fn j k fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a o u : AState Ty} {name : Option String} {actuals : List (Arg Ty)}
    {writes : List (RPlace Ty)} {entry resume : P} {args : List (String × Held)}
    {dests : List Place}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (point : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fa actuals writes name false))
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (ho : R.outAt fn j = some o) (hcb : R.prog[fa]? = some cb)
    (hen : R.nodeOf entry = some (fa, 0))
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true)
    (qualified : ∀ y ∈ o.holders, y.invalid = none → ∀ v, store.root? (.binding f.act y.name) = some v →
      v.qualified R.tc store (R.rootTy st.frames store) b y.name = true)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] o = true) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    R.PendingHeld m' { f with point := resume } fs dests
      { point := entry, act, dests, origin := f.origin } := by
  intro row act
  have site := h.callResultTyped hb hn he hcb ctrl
  refine ⟨⟨fn, k, b, u, hk, hb, hu, ?_⟩, ?_⟩
  · intro z hz valid x hx
    refine List.all_eq_true.mpr fun d hd => ?_
    obtain ⟨y, t, rfl, rfl, decl, _⟩ := site d hd
    have bound := (h.callControl hseq hp hm hs hr).2.1
    have lt : f.act.2 < act.2 := (h.rowBound hseq hp hm hs hr).2 f (by rw [hs]; exact List.mem_cons_self)
    have clear := h.callResultClear hseq hp hm hs hr hb hn hed he hk hu ho decl point
      (fun _ => qualified) hag bound lt z hz valid x hx
    simp only [clear, Bool.not_false]
  · intro d hd
    obtain ⟨y, t, _, rfl, decl, result⟩ := site d hd
    refine ⟨fa, 0, cb, t, hen, hcb, result, ?_⟩
    simp [pendingPosition, slotFilled, typedAt, typeUnder, Place.binding, Realized.rootTy,
      stackRootTy, hk, hb, decl, ov_covers_refl]

/-- The saved position is checked in the calling store. Binding
arguments changes only the fresh activation, and a resume point
has the same declarations as the calling point. -/
private theorem Realized.StepFrom.pendingUpdate {fn j k fa : Nat} {b cb : Body Ty}
    {o u : AState Ty} {entry resume : P} {args : List (String × Held)} {dest : Place} {t : Ty}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args [dest] resume))
    (point : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (tr : Joins.Transfer k (o.atHeader k (reboundAt b k)) u)
    (hcb : R.prog[fa]? = some cb) (hen : R.nodeOf entry = some (fa, 0))
    (result : cb.result = some t)
    (clear : ∀ y ∈ o.holders, y.invalid = none → ∀ v, store.root? (.binding f.act y.name) = some v →
      v.selectsInside dest = false)
    (position : pendingPosition R.tc store (R.rootTy st.frames store) t dest = true) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    R.PendingHeld m' { f with point := resume } fs [dest]
      { point := entry, act, dests := [dest], origin := f.origin } := by
  intro row act
  have view : BelowView act.2 store m'.store := by
    rw [(h.callControl hseq hp hm hs hr).2.1]
    exact BelowView.bind store act args
  have older := (h.rowBound hseq hp hm hs hr).2
  rw [hs] at older position
  refine ⟨⟨fn, k, b, u, hk, hb, hu, ?_⟩, ?_⟩
  · intro z hz valid x hx
    obtain ⟨g', hg', name, hv, _⟩ := tr.refs z hz valid
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rw [Holder.atHeader_name] at name
    rw [Holder.atHeader_invalid] at hv
    have lookup : store.root? (.binding f.act g.name) = some x := by
      rw [name, ← hx]
      exact (view.root (.binding f.act z.name) (older f List.mem_cons_self)).symm
    simp [clear g hg hv x lookup]
  · intro d hd
    have eq : d = dest := List.mem_singleton.mp hd
    subst d
    refine ⟨fa, 0, cb, t, hen, hcb, result, ?_⟩
    change pendingPosition R.tc m'.store
      (stackRootTy R.prog R.nodeOf ({ f with point := resume } :: fs) m'.store) t dest = true
    rw [stackRootTy_point (prog := R.prog) point hk]
    exact (view.pendingPosition_frames (R := R) older dest t).trans position

/-- A single-place holder can keep naming the binding. A range with
that base would lose its selection, including when the range is empty. -/
private def SelectsInside (r : Root) : Held → Prop
  | .owned _ => False
  | .ref q _ => q.root = r ∧ q.path ≠ []
  | .range q _ _ => q.root = r

/-- What would leave a reference selecting the old contents of a binding
is what a waiting frame keeps clear of its pending destinations. -/
private theorem SelectsInside.selectsInside {act : ActId} {name : String} {x : Held}
    (sel : SelectsInside (.binding act name) x) : x.selectsInside (Place.binding act name) = true := by
  cases x with
  | owned => exact sel.elim
  | ref q =>
    obtain ⟨r, path⟩ := q
    obtain ⟨hr, hp⟩ := sel
    change r = _ at hr
    subst hr
    simpa [Held.selectsInside, Place.covers, Place.binding] using hp
  | range q es =>
    obtain ⟨r, path⟩ := q
    change r = _ at sel
    subst sel
    simp [Held.selectsInside, Place.covers, Place.binding]

omit [Code C P] in
private theorem wholeTargets_of_no_inner {a : AState Ty} {act : ActId} {name : String}
    {tc : TypeCells Ty} {val : Valuation} {u : Store}
    (hg : Joins.Good Creation.OffState a)
    (hn : ∀ z ∈ a.holders, z.invalid = none → ∀ x, u.root? (.binding act z.name) = some x →
      ¬ SelectsInside (.binding act name) x) :
    Creation.WholeTargets tc val u act a name := by
  intro z hz hv l hl
  obtain ⟨nd, root⟩ := hg.holders.paths z hz l hl
  refine ⟨nd, by rw [Joins.known_root]; exact root, ?_⟩
  intro same x ts hx ht hit
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp hit).1
  have start := Joins.enclose_prefix (tc := tc) (v := val) (st := u) l.known.steps
    (rootSel u act l.known.root) nd encl
  rw [same] at start
  have roots : Creation.RootsAt (· = Root.binding act name) (rootSel u act (.binding name)) :=
    Creation.RootsAt.one (p := Place.binding act name) rfl
  have avoid := hn z hz hv x hx
  cases x with
  | owned => cases ht
  | range q es => exact (avoid (roots q (start.2 q rfl))).elim
  | ref q =>
    have eq : [q] = ts := Option.some.inj ht
    subst ts
    have hr := roots q (.inl (start.1 q List.mem_cons_self))
    have hp : q.path = [] := Classical.byContradiction fun ne => avoid ⟨hr, ne⟩
    obtain ⟨r, path⟩ := q
    change r = Root.binding act name at hr
    change path = [] at hp
    subst r path
    exact ⟨rfl, rfl⟩

/-- At a whole binding the possible interference is a valid reference to
the old contents. The caller keeps its destination clear of every
reference it holds valid at the resume node (`Realized.PendingHeld`), so
none selects inside the binding. -/
private theorem Realized.StepFrom.bindingReturn {fi j k fn : Nat} {node : Node Ty} {b : Body Ty}
    {name : String} {t : Ty} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {v : Owned}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hw : SuspendedFramesAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret [v]))
    (hd : f.dests = [Place.binding g.act name])
    (point : R.nodeOf g.point = some (fi, k)) (hb : R.prog[fi]? = some b)
    (hn : b.nodes[j]? = some node) (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fn args ws (some name) false))
    (decl : b.decl? name = some (t, .own)) (fit : fitsTy R.tc t v = true) :
    R.AllAgree m' := by
  obtain ⟨hi, control⟩ := h.returnControl hseq hp hm hs hr
  rcases control with ⟨discard, _⟩ | ⟨q, w, hq, hv, put, trace, _⟩
  · rw [hd] at discard
    cases discard
  have eq := (List.cons.inj (hq.symm.trans hd)).1
  have eqv := (List.cons.inj hv).1
  subst q w
  let ended := (m.afterRow st.id store evs).emit st.id
    (activationEnd (m.afterRow st.id store evs) f.act)
  let y := { ended with store := store.dropActivation f.act }
  obtain ⟨⟨o, track⟩, head, pending, _⟩ := h.afterDrop hseq (y := y) hw hp hm hs hr rfl rfl
  rw [hd] at head pending
  obtain ⟨fi', k', b', a, hpoint, hbody, state, before⟩ := head
  change R.nodeOf g.point = some (fi', k') at hpoint
  obtain ⟨ef, ek⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans hpoint))
  subst fi' k'
  change R.prog[fi]? = some b' at hbody
  have eb := Option.some.inj (hb.symm.trans hbody)
  subst b'
  change R.stateAt fi k = some a at state
  change frameAgrees R.tc (R.val m g) y.store y.trace (R.rootTy (g :: fs) y.store) b g.act
    [Place.binding g.act name] [] a = true at before
  rw [Realized.rootTy_store hseq (g :: fs) y.store m'.store] at before
  obtain ⟨recv, good, _⟩ :=
    h.1.receiver (g := g) (fs := fs) (rs := m'.store) hseq point hb hn hed he decl state
  have outside : passedRefsOutside y.store g.act = true := by
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at before
    exact before.1.2.2.1
  rw [Place.binding, Store.put_root] at put
  have install : Creation.Installed o g.act name y.store m'.store y.trace v :=
    ⟨.inl (Option.some.inj put).symm, track, outside, recv.user⟩
  have inner : ¬ ∃ (z : Holder Ty) (x : Held), z ∈ a.holders ∧ z.invalid = none ∧
      y.store.root? (.binding g.act z.name) = some x ∧ SelectsInside (.binding g.act name) x := by
    rintro ⟨z, x, hz, valid, hx, sel⟩
    obtain ⟨⟨fi', k', b', a', hpoint', _, state', apart⟩, _⟩ := pending
    change R.nodeOf g.point = some (fi', k') at hpoint'
    obtain ⟨ef', ek'⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans hpoint'))
    subst fi' k'
    change R.stateAt fi k = some a' at state'
    obtain rfl := Option.some.inj (state.symm.trans state')
    have c := apart z hz valid x hx
    simp [sel.selectsInside] at c
  have recOn : ended.record = true := by
    simp [ended, Machine.emit, afterRow_record h.2.1.1]
  have written := resultTrace (m' := m') (s := st.id) (d := Place.binding g.act name) recOn trace
  refine h.resumeVal hs hi ⟨fi, k, b, a, point, hb, state, ?_⟩
    (h.localReturnBelow hseq hw hp hm hs hr hd rfl recv.user)
  exact install.agrees recv fit
    (wholeTargets_of_no_inner good (fun z hz valid x hx sel => inner ⟨z, x, hz, valid, hx, sel⟩))
    before st.id (ended.originOf st.id) (.inr written)

omit [Code C P] [DecidableEq Ty] in
/-- An event that pushes a frame is an ordinary call or an update. -/
private theorem callee_cases {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
    (h : e.callee = some (fa, ws)) :
    (∃ actuals name, e = .call fa actuals ws name false) ∨ ∃ p actuals, e = .update p fa actuals ws := by
  cases e with
  | call i actuals writes name tail =>
    cases tail with
    | true => cases h
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inl ⟨actuals, name, rfl⟩
  | update p i actuals writes =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨p, actuals, rfl⟩
  | _ => cases h

/-- An ordinary call saves exactly its declared result binding, if any. -/
private theorem callDests {fn j fa : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    {actuals : List (Arg Ty)} {writes : List (RPlace Ty)} {name : Option String}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {val : Valuation} {act : ActId}
    (he : node.evs.getLast? = some (.call fa actuals writes name false))
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf val a
      node.evs store act (.call entry args dests resume) = true) :
    dests = (name.map (Place.binding act)).toList := by
  unfold controlMatches at ctrl
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = z at ctrl
  obtain ⟨rels, ends⟩ := z
  simp only [he, Bool.and_eq_true] at ctrl
  exact beq_iff_eq.mp ctrl.2.1.2

/-- Block F, part 3, at an ordinary call: the callee's frame agrees on
entry, the caller waits on it and every older frame keeps agreeing. The
passed holders' selections come from `RowBoundarySelected` at the
boundary before the call's event. -/
private theorem Realized.StepFrom.ordinaryCall (row : RowEventsAgreeShared) (hw : SuspendedFramesAgree)
    (boundaries : RowBoundaryWitnesses) (selected : RowBoundarySelected)
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {b : Body Ty} {node : Node Ty} {a u : AState Ty} {actuals : List (Arg Ty)}
    {ws : List (RPlace Ty)} {name : Option String}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) (hk : R.nodeOf resume = some (fn, k))
    (hed : k ∈ node.succ ∨ node.back = some k) (hu : R.stateAt fn k = some u)
    (hen : R.nodeOf entry = some (fa, 0))
    (he : node.evs.getLast? = some (.call fa actuals ws name false))
    (hnames : args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [])
    (hargs : callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a
      node.evs evs (.call entry args dests resume) = true)
    (ho : R.outAt fn j = some (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.call fa actuals ws name false)).1)
    (tr : Joins.Transfer k ((evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs)
        (.call fa actuals ws name false)).1.atHeader k (reboundAt b k)) u)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] (evStep (ctxAt R.tc (R.pr fn) b j)
        (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.call fa actuals ws name false)).1 = true) :
    R.AllAgree m' := by
  have hc : (Ev.call (Ty := Ty) fa actuals ws name false).callee = some (fa, ws) := rfl
  obtain ⟨node', hn', _, ctrl, _⟩ := h.realizedNode hp hm hs hr hfn hb ha
  have nodeEq := Option.some.inj (hn'.symm.trans hn)
  subst node'
  obtain ⟨cb, hcb, sub, bind, outside, call⟩ :=
    h.checkedEntry hseq hp hm hs hr hb hn ha he hc hnames hargs
  let ctx := h.callContext hp hm hs hr hfn hb hn ha ho he hc
  obtain ⟨G, before, prior, _, cut, good, shared, facts, _⟩ := ctx.sharedBeforeLast boundaries he
  have pend : ctx.ctl.pendingDest = (name.map (Place.binding ctx.f.act)).toList := callDests (R := R) he ctrl
  have initial : FirstOperand ctx before (.call fa actuals ws name false) := .call pend
  have dests : ∀ t ∈ ctx.ctl.pendingDest, outsideAct ctx.f.act t = false := by
    intro t ht
    rw [pend] at ht
    have inAct : ∃ y, t = Place.binding ctx.f.act y := by
      cases hn : name with
      | none => simp [hn] at ht
      | some y =>
        simp only [hn, Option.map_some, Option.toList_some, List.mem_singleton] at ht
        exact ⟨y, ht⟩
    obtain ⟨y, rfl⟩ := inAct
    simp [outsideAct, Place.binding]
  have same : ∀ r, (∀ y, r ≠ .binding ctx.f.act y) → ctx.store.root? r = before.root? r :=
    fun r hr => call.writtenRoot (d := ctx) he hc (ctx.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1 r
      (fun y _ _ => hr y)
  have passed : PassedReady ctx (.call fa actuals ws name false) before G :=
    ctx.passedReady hseq selected cut facts
      (fun E hole out => ctx.entryTarget hseq row dests hole out (same E.root (outside_root out)))
      (fun H hH out => by rw [dests H hH] at out; cases out)
  have roots := CheckedCall.argumentRoots (d := ctx) call he hc cut initial rfl row good
    (h.targetsBeforeLast hb hn ha) facts shared passed
  have values := CheckedCall.valuesAtCall (d := ctx) call boundaries selected hseq he hc hcb cut good shared facts bind roots
  have head := h.calleeFrame hseq hp hm hs hr (h.callEnded hp hm hs hr) hfn hk hen hcb hag values
    bind outside (CheckedCall.entryApart (d := ctx) call boundaries he hc hcb sub bind)
  obtain ⟨_, hst, _, pushed⟩ := h.callControl hseq hp hm hs hr
  obtain ⟨_, hlt⟩ := h.rowBound hseq hp hm hs hr
  have params := (h.1.comparedRows hb hn ha he hcb sub).1
  have waits := h.waitsForCall hp hm hs hr hfn hb hn ha hed hu he hc hcb
    (hlt f (by rw [hs]; exact List.mem_cons_self)) hen
    (fun u => updateEntryApart_of_sequential boundaries hseq u) hst pushed rfl sub bind params call tr hag
    (h.callProtect hp hm hs hr hfn hb hn ha ho he hc hcb) (h.liveBeforeLast hb hn ha)
  have pending := h.pendingCall hseq hp hm hs hr hfn hb hn hed he hk hu ho hcb hen ctrl
    (ctx.qualifiedAfter boundaries) hag
  exact h.callBelow hseq hw edgeKeepsAgreement hp hm hs hr hfn hb hn hed ho hk hu hen hag head waits pending

/-- Block F, part 3, at an atomic update: the callee's frame agrees on
entry, the caller waits on it with the saved destination ready for the
result, and every older frame keeps agreeing. The first operand's take or
read and its old value come from the update's access record, the passed
holders' selections from `RowBoundarySelected` at the boundary before the
update's event. -/
private theorem Realized.StepFrom.updateCall (row : RowEventsAgreeShared) (hw : SuspendedFramesAgree)
    (boundaries : RowBoundaryWitnesses) (selected : RowBoundarySelected)
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {b : Body Ty} {node : Node Ty} {a u : AState Ty} {p : RPlace Ty}
    {actuals : List (Arg Ty)} {ws : List (RPlace Ty)}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) (hk : R.nodeOf resume = some (fn, k))
    (hed : k ∈ node.succ ∨ node.back = some k) (hu : R.stateAt fn k = some u)
    (hen : R.nodeOf entry = some (fa, 0))
    (he : node.evs.getLast? = some (.update p fa actuals ws))
    (hnames : args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [])
    (hargs : callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a
      node.evs evs (.call entry args dests resume) = true)
    (ho : R.outAt fn j = some (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.update p fa actuals ws)).1)
    (tr : Joins.Transfer k ((evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs)
        (.update p fa actuals ws)).1.atHeader k (reboundAt b k)) u)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] (evStep (ctxAt R.tc (R.pr fn) b j)
        (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.update p fa actuals ws)).1 = true) :
    R.AllAgree m' := by
  have hc : (Ev.update p fa actuals ws).callee = some (fa, ws) := rfl
  obtain ⟨node', hn', _, ctrl, _⟩ := h.realizedNode hp hm hs hr hfn hb ha
  have nodeEq := Option.some.inj (hn'.symm.trans hn)
  subst node'
  obtain ⟨tags, dest, rfl, sel⟩ := callArgsMatch_update he hargs
  obtain ⟨cb, hcb, sub, bind, outside, call⟩ :=
    h.checkedEntry hseq hp hm hs hr hb hn ha he hc hnames hargs
  let ctx := h.callContext hp hm hs hr hfn hb hn ha ho he hc
  obtain ⟨G, before, prior, _, cut, good, shared, facts, _⟩ := ctx.sharedBeforeLast boundaries he
  have lookup : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) := by
    simp [nodeAt?, hb, Realized.ins_of_stateAt hb ha, hn, ctxAt]
  obtain ⟨_, hst, _, pushed⟩ := h.callControl hseq hp hm hs hr
  let push : UpdatePush R :=
    ⟨m, m', s, st, f, fs, store, evs,
      { point := entry, act := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts),
        dests := [dest], origin := f.origin },
      args, dest, resume, fn, j, fa, ctxAt R.tc (R.pr fn) b j, a, node, cb, p,
      actuals, ws, h, hp, hm, hs, hfn, lookup, he, hr, hen, hcb, pushed, rfl⟩
  obtain ⟨t, _, old, type, layout, result, _, _, fit, matched⟩ := push.oldValue
  have ok : (evStep ctx.context (stateBeforeLast ctx.context ctx.input ctx.node.evs)
      (.update p fa actuals ws)).2 = [] :=
    accepted_last_event h.1.1.1 lookup he
  have pend : ctx.ctl.pendingDest = [dest] := rfl
  have all : R.AllAgree m := h.2.1
  obtain ⟨initial, position, mid, snapshot, read, posT, slotB⟩ := CheckedCall.firstUpdate (d := ctx) call
    hseq row he cut good shared facts.held ok type layout tags pend sel matched fit
    (ctx.entryUpdateSlot hseq all selected he cut good shared ok pend sel matched)
    (ctx.holderUpdateSlot hseq all selected he cut good shared ok pend sel matched)
  obtain ⟨dact, dname, droot⟩ : ∃ act name, dest.root = .binding act name := by
    have typed := (Bool.and_eq_true_iff.mp position).1
    cases hroot : dest.root with
    | binding act name => exact ⟨act, name, rfl⟩
    | constant c =>
      exact (ctx.updateNotConstant hseq all he cut good shared ok pend sel matched hroot).elim
    | state o => simp [typedAt, hroot, RowKept.state_untyped (R := ctx.R) hseq] at typed
    | frozen o => simp [typedAt, hroot, Realized.rootTy, stackRootTy] at typed
    | word o => simp [typedAt, hroot, Realized.rootTy, stackRootTy] at typed
  have posB : pendingPosition R.tc before (ctx.R.rootTy ctx.st.frames before) t dest = true := by
    rcases read.first with ⟨_, put, addrB⟩ | ⟨_, rfl⟩
    · exact Bool.and_eq_true_iff.mpr ⟨EntriesTyped.typed_of_address addrB ⟨_, read.read⟩, slotB⟩
    · exact posT
  have sameT : ∀ r, (∀ y, r ≠ .binding ctx.f.act y) → ctx.store.root? r = mid.root? r :=
    fun r hr => call.writtenRoot (d := ctx) he hc snapshot r (fun y _ _ => hr y)
  have written (outside : OutsideActivation ctx.f.act dest) : ∃ e ∈ ctx.b.row, e.cat = .writes ∧
      ∃ z ∈ heldRowPlaces e.path (ctx.m.store.root? (.binding ctx.f.act (entryName e.path.param))),
        z.covers dest = true := by
    obtain ⟨e, mem, hw, _, z, hz, cz⟩ := ctx.updateWrite he cut good shared ok pend sel matched outside
    exact ⟨e, mem, hw, z, hz, cz⟩
  have rows : rowsOnRefParams ctx.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ctx.reached.1.2.1).2).1
  have passed : PassedReady ctx (.update p fa actuals ws) before G := by
    refine ctx.passedReady hseq selected cut facts
      (fun E hole out => ctx.entryTargetUpdate hseq row pend read sameT fit posT posB droot written hole out) ?_
    intro H hH out
    rw [pend, List.mem_singleton] at hH
    rw [hH] at out ⊢
    refine ⟨?_, t, old, posB, read.read, fit⟩
    have outside : OutsideActivation ctx.f.act dest :=
      ⟨dact, dname, droot, fun same => by simp [outsideAct, droot, same] at out⟩
    obtain ⟨e, mem, hw, z, hz, cz⟩ := written outside
    cases hr : ctx.m.store.root? (.binding ctx.f.act (entryName e.path.param)) with
    | none => simp [hr, heldRowPlaces, rowSels_none] at hz
    | some v =>
      rw [hr] at hz
      obtain ⟨y, hy, rfl⟩ := heldRowPlaces_target hz
      refine ⟨y, ?_, ov_covers_trans (ov_covers_below _ _) cz⟩
      obtain ⟨u, decl⟩ := rowParameter rows (List.mem_of_getElem? ctx.body) mem
      have inRow : ctx.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, mem, by simp⟩
      simp only [rowHoles, List.nil_append, List.mem_flatMap]
      exact ⟨(e.path.param, u, .ref), decl, by simpa [inRow, heldTargets, hr] using hy⟩
  have roots := CheckedCall.argumentRoots (d := ctx) call he hc cut initial rfl row good
    (h.targetsBeforeLast hb hn ha) facts shared passed
  have values := CheckedCall.valuesAtCall (d := ctx) call boundaries selected hseq he hc hcb cut good shared facts bind roots
  have head := h.calleeFrame hseq hp hm hs hr (h.callEnded hp hm hs hr) hfn hk hen hcb hag values
    bind outside (CheckedCall.entryApart (d := ctx) call boundaries he hc hcb sub bind)
  obtain ⟨_, hlt⟩ := h.rowBound hseq hp hm hs hr
  have params := (h.1.comparedRows hb hn ha he hcb sub).1
  have waits := h.waitsForCall hp hm hs hr hfn hb hn ha hed hu he hc hcb
    (hlt f (by rw [hs]; exact List.mem_cons_self)) hen
    (fun u => updateEntryApart_of_sequential boundaries hseq u) hst pushed rfl sub bind params call tr hag
    (h.callProtect hp hm hs hr hfn hb hn ha ho he hc hcb) (h.liveBeforeLast hb hn ha)
  have addr : RowEdit.addressTy R.tc store (R.rootTy st.frames store) dest = some t :=
    CallFill.typed_address droot (Bool.and_eq_true_iff.mp position).1
  have clear := ctx.updateClear boundaries he rfl ok type addr pend sel matched
  have pending := h.pendingUpdate hseq hp hm hs hr hfn hb hk hu tr hcb hen result clear position
  exact h.callBelow hseq hw edgeKeepsAgreement hp hm hs hr hfn hb hn hed ho hk hu hen hag head waits pending

/-- A call without a destination resumes immediately after the pop,
whether the returned value is absent or discarded. -/
theorem returnAgrees_discard {r : List Owned} (hw : SuspendedFramesAgree)
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: g :: fs) (hr : R.result m st f = .ok store evs (.ret r))
    (hd : f.dests = []) : R.AllAgree m' := by
  obtain ⟨hi, hctl⟩ := h.returnControl hseq hp hm hs hr
  rcases hctl with ⟨_, hstore, htrace⟩ | ⟨d, v, eq, _⟩
  · have after := h.afterDrop hseq (y := m') hw hp hm hs hr hstore htrace
    rw [hd] at after
    exact h.resumeVal hs hi after.2.1 after.2.2.2
  · rw [hd] at eq
    cases eq

end

/-- Block F, part 3, at a return of a sequential program: the last frame
ends the strand, a caller without a destination resumes, and a caller
with one resumes with the result written to its binding or to the place
its update saved. -/
theorem returnAgrees_of_obligations (hw : SuspendedFramesAgree) (hu : UpdateReturnAgrees) [Code C P]
    [DecidableEq Ty] (R : Realized C P Ty) (hseq : R.prog.sequential = true) :
    ∀ (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store)
      (evs : List RowEvent) (r : List Owned),
      R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
      R.result m st f = .ok store evs (.ret r) → R.AllAgree m' := by
  intro m m' s st f callers store evs r h hp hm hs hr
  cases callers with
  | nil => exact returnAgrees_last h hseq hp hm hs hr
  | cons g fs =>
    obtain ⟨_, control⟩ := h.returnControl hseq hp hm hs hr
    rcases control with ⟨hd, _, _⟩ | ⟨d, v, hd, hv, _, _, fn, j, t, hfn, fit, site⟩
    · exact returnAgrees_discard hw h hseq hp hm hs hr hd
    subst hv
    obtain ⟨fi, k, next, b, node, prev, sid, caller, site, post, events, entry, args, hpt, hed, hb, hn,
      hrun, hsp, hact, hres, kind⟩ := site
    rcases kind with ⟨as, ws, name, he, decl, rfl⟩ | ⟨p, as, ws, he, ty, lay, var, sel⟩
    · exact h.bindingReturn hseq hw hp hm hs hr hd hpt hb hn hed he decl fit
    · exact hu C P Ty R m m' s st f g fs store evs v d fn j fi k next t b node prev sid caller site post events
        entry args p as ws h hp hm hs hr hd hfn fit hpt hed hb hn hrun hsp hact hres he ty lay var sel

/-- Block F, part 3, at a call of a sequential program: the node's last
event is an ordinary call (`Realized.StepFrom.ordinaryCall`) or an atomic
update (`Realized.StepFrom.updateCall`). -/
theorem callEntryAgrees_of_obligations (row : RowEventsAgreeShared) (hw : SuspendedFramesAgree)
    (boundaries : RowBoundaryWitnesses) (selected : RowBoundarySelected)
    [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (hseq : R.prog.sequential = true) :
    ∀ (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
      (store : Store) (evs : List RowEvent) (entry : P) (args : List (String × Held)) (dests : List Place)
      (resume : P),
      R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
      R.result m st f = .ok store evs (.call entry args dests resume) → R.AllAgree m' := by
  intro m m' s st f callers store evs entry args dests resume h hp hm hs hr
  obtain ⟨fn, j, b, node, a, k, u, fa, e, ws, hfn, hb, hn, ha, hk, hed, hu, hen, he, hc, hnames, hargs,
    ho, tr, hag⟩ := h.callResume row hp hm hs hr
  rcases callee_cases hc with ⟨actuals, name, rfl⟩ | ⟨p, actuals, rfl⟩
  · exact h.ordinaryCall row hw boundaries selected hseq hp hm hs hr hfn hb hn ha hk hed hu hen he
      hnames hargs ho tr hag
  · exact h.updateCall row hw boundaries selected hseq hp hm hs hr hfn hb hn ha hk hed hu hen he
      hnames hargs ho tr hag

end Kernel
