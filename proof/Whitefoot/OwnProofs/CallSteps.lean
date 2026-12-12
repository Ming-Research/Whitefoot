import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 3 (#930): a call and a return keep the frame invariant

A call saves the caller at its resume edge, where the result is still
pending. A return uses the destination saved by that call. The proof
tracks the call site through the intervening steps, including transfers.
The caller's resume edge and a loop head at the callee's entry both use
the settled pass of block E.
-/

namespace Kernel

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
  obtain ⟨⟨hreal, hprov, hreach, _⟩, hagree, hst, hstep⟩ := h
  obtain ⟨_, _, hnext⟩ := stepBy_next hstep
  have hend := (stepStrand_next_shape hnext).1
  have hrun : RunningFrame R.code R.env m s st f := ⟨hreach, hend, hst, hp, hm, rest, hs⟩
  have hstack := hagree.2 hend s st hst
  rw [hs] at hstack
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := hstack.1
  simp only [frameAgrees, Bool.and_eq_true] at hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcells⟩ := hreal
  exact ov_disjoint hcells (hprov m s st f fn j hrun hn) hf.1.2.2 p q hj hbp hbq hsp hsq

/-! ## The names and values bound on entry -/

private theorem entryName_eq (x : String) : entryName x = "$in" ++ x := by
  first | rfl | simp [entryName]

private theorem entryName_inj {x y : String} (h : entryName x = entryName y) : x = y := by
  rw [entryName_eq, entryName_eq, ← String.toList_inj, String.toList_append, String.toList_append] at h
  exact String.toList_inj.mp (List.append_cancel_left h)

private theorem machineName_entry (x : String) : machineName (entryName x) = true := by
  rw [machineName, Bool.or_eq_true]
  left
  rw [entryName_eq, String.startsWith_string_iff, String.toList_append]
  exact ⟨['i', 'n'] ++ x.toList, rfl⟩

/-- Each parameter and each entry copy has its own binding. Entry names
start with the reserved prefix, and only reference parameters get copies. -/
theorem boundNames_nodup [DecidableEq Ty] {prog : Program Ty} {b : Body Ty}
    (h : namesFormed prog = true) (hb : b ∈ prog) : b.boundNames.Nodup := by
  unfold namesFormed at h
  have hbody := List.all_eq_true.mp h b hb
  rw [Bool.and_eq_true] at hbody
  obtain ⟨hd, hn⟩ := hbody
  have hnames : (b.params.map (·.1)).Nodup := of_decide_eq_true hd
  apply List.nodup_append.mpr
  refine ⟨hnames, ?_, ?_⟩
  · have href : ((b.params.filter (·.2.2 == .ref)).map (·.1)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) hnames
    simpa only [List.map_map, Function.comp_def] using
      ov_nodup_map_on entryName _ (fun _ _ _ _ e => entryName_inj e) href
  · intro x hx y hy he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
    rw [List.map_append] at hn
    have hres := List.all_eq_true.mp hn x
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
    simp [he, machineName_entry] at hres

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
  cases v <;> cases w <;> simp [Held.sameRef, Held.targets, Held.base] at h ⊢ <;> grind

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

private theorem history_push_lt (h : History) (e : Event) {i : Nat} (hi : i < h.size) :
    (h.push e)[i]? = h[i]? := by
  have hi' : i < (h.push e).size := by simpa using Nat.lt_succ_of_lt hi
  rw [Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hi, Array.getElem_push_lt hi]

/-- Only the new event can change the last binding. The part of the
fold over the old indices sees exactly the events it saw before. -/
private theorem lastBind_push (h : History) (e : Event) (r : Root) :
    lastBind (h.push e) r =
      match e.kind with
      | .refBind x ts b => if x == r then some (h.size, ts, b) else lastBind h r
      | _ => lastBind h r := by
  let step := fun (tr : History) (acc : Option (Nat × List Place × Option Place)) (i : Nat) =>
    match tr[i]? with
    | some a =>
      match a.kind with
      | .refBind x ts b => if x == r then some (i, ts, b) else acc
      | _ => acc
    | none => acc
  have same : ∀ ids : List Nat, (∀ i ∈ ids, i < h.size) → ∀ acc,
      ids.foldl (step (h.push e)) acc = ids.foldl (step h) acc := by
    intro ids
    induction ids with
    | nil => intros; rfl
    | cons i ids ih =>
      intro hi acc
      have eq : step (h.push e) acc i = step h acc i := by
        simp only [step, history_push_lt h e (hi i List.mem_cons_self)]
      rw [List.foldl_cons, List.foldl_cons, eq]
      exact ih (fun k hk => hi k (List.mem_cons_of_mem _ hk)) _
  change (List.range (h.push e).size).foldl (step (h.push e)) none = _
  rw [Array.size_push, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    same _ (fun _ hi => List.mem_range.mp hi)]
  have he : (h.push e)[h.size]? = some e := by simp
  simp only [step, he]
  cases e.kind <;> rfl

/-- For an unchanged last binding it suffices to check just the
appended event against the recorded targets, range base and holder. -/
private theorem refValid_extend {h : History} {r : Root} {e : Event}
    (hv : refValid h r = true) (hb : lastBind (h.push e) r = lastBind h r)
    (hs : ∀ i ts base, lastBind h r = some (i, ts, base) →
      ∀ ev, invEvOf (fun _ => none) e = some ev →
        (!(ts.any (invalidates machineRel ev)) && !(base.any (rangePathEnds ev)) &&
          !(match ev with | .scopeEnd rs => rs.contains r | _ => false)) = true) :
    refValid (h.push e) r = true := by
  unfold refValid refValidWith at hv ⊢
  rw [hb]
  cases hl : lastBind h r with
  | none => simp [hl] at hv
  | some v =>
    obtain ⟨i, ts, base⟩ := v
    rw [hl] at hv
    simp only [List.all_eq_true] at hv ⊢
    intro k hk
    obtain ⟨hk, hi⟩ := List.mem_filter.mp hk
    have hlt := List.mem_range.mp hk
    rw [Array.size_push] at hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt | rfl
    · rw [history_push_lt h e hlt]
      exact hv k (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hi⟩)
    · simp only [show (h.push e)[h.size]? = some e by simp]
      cases he : invEvOf (fun _ => none) e with
      | none => rfl
      | some ev => exact hs i ts base hl ev he

private theorem refValid_bind (h : History) (s o : StrandId) (r x : Root)
    (ts : List Place) (base : Option Place) (hv : refValid h r = true ∨ x = r) :
    refValid (h.push ⟨s, .refBind x ts base, o⟩) r = true := by
  by_cases hx : x = r
  · subst x
    simp only [refValid, refValidWith, lastBind_push, beq_self_eq_true, ↓reduceIte,
      Array.size_push, List.all_eq_true]
    intro k hk
    obtain ⟨hk, hi⟩ := List.mem_filter.mp hk
    have hlt := List.mem_range.mp hk
    have hgt := of_decide_eq_true hi
    omega
  · refine refValid_extend (hv.resolve_right hx) ?_ ?_
    · simp [lastBind_push, hx]
    · intro _ _ _ _ ev he
      cases he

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
          .refBind (.binding act x) qs v.base :: bindEvents act args := by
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
      simp [locHolds, locSelects, concretize, rootSel, hcopy, Held.base,
        Loc.boundedAt, Loc.known, boundedIn]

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

private theorem mem_last_event {ev : Ev Ty} {es : List (Ev Ty)} (h : es.getLast? = some ev) :
    ev ∈ es := by
  induction es with
  | nil => simp at h
  | cons a es ih =>
    cases es with
    | nil => simpa using h.symm
    | cons b bs =>
      rw [List.getLast?_cons_cons] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem typed_last_event [DecidableEq Ty] {tc : TypeCells Ty} {prog : Program Ty}
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {ev : Ev Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (he : node.evs.getLast? = some ev) :
    evTyped tc prog fn b ev = true := by
  unfold callsTyped at ht
  have hf := List.all_eq_true.mp ht fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb] at hf
  have hnode := List.all_eq_true.mp hf node (List.mem_of_getElem? hn)
  exact List.all_eq_true.mp hnode ev (mem_last_event he)

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent}

private theorem Realized.StepFrom.running {rest : List (Frame P)}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) : RunningFrame R.code R.env m s st f := by
  obtain ⟨_, _, hnext⟩ := stepBy_next h.2.2.2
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
    (R.valuedAt m).SuspendedAgree (m.afterRow st.id store evs) st.frames ctl.pendingDest.toList f rest := by
  obtain ⟨ha, hb⟩ := h.beforeRow hp hm hs
  rw [h.strandId]
  exact hw C P Ty R m s st f rest store evs ctl h.1 (h.running hp hm hs) hs ha hb hr

/-- Realization at the actual running frame of this step needs only the
reached machine and the step, including when no race premise is available. -/
theorem Realized.StepFrom.realizesRow {rest : List (Frame P)} {ctl : Control P} {fn j : Nat}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs ctl)
    (hnode : R.nodeOf f.point = some (fn, j)) :
    stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act (.ok store evs ctl) = true := by
  obtain ⟨_, _, hn, hreal⟩ := realizes_at h.1.1 (h.running hp hm hs)
  rw [hnode] at hn
  simp only [Option.some.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, rfl⟩ := hn
  unfold Realized.result at hr
  rw [hr] at hreal
  exact hreal

/-- A declared result is present by the typing of the return event and
the control match. Its value then has the shape checked by `retFits`. -/
theorem Realized.StepFrom.returnValue {rest : List (Frame P)} {r : Option Owned}
    {fn j : Nat} {b : Body Ty} {t : Ty}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs (.ret r))
    (hnode : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hresult : b.result = some t) :
    ∃ v, r = some v ∧ fitsTy R.tc t v = true := by
  obtain ⟨c, a, node, hat, ha, hl⟩ := stepRealizes_ok (h.realizesRow hp hm hs hr hnode)
  obtain ⟨b', hb', _, hn, hc⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases hb'
  cases r with
  | some v =>
    have hfit := (stepLeaves_parts hl).2.2.2.2.2.2
    exact ⟨v, rfl, by simpa [retFits, hc, hresult] using hfit⟩
  | none =>
    simp only [stepActs, Bool.and_eq_true] at ha
    have hctl := ha.2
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
  obtain ⟨_, _, hst, hstep⟩ := h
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
theorem returnAgrees_last {r : Option Owned} (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = [f])
    (hr : R.result m st f = .ok store evs (.ret r)) : R.AllAgree m' := by
  obtain ⟨x, hxs, _, _⟩ := reached_shape h.1.1 h.1.2.2.1
  have hsingle : m.strands = [st] := by rw [RunShape.strand_eq hxs h.2.2.1, hxs]
  have hstr : (m.afterRow st.id store evs).strands = [st] := by
    simp only [Machine.afterRow, Machine.noteClaims_strands, Machine.emit_strands, hsingle]
  have hrec := afterRow_record h.2.1.1 st.id store evs
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  simp only [applyControl] at hc
  repeat' split at hc
  all_goals cases hc
  · simp [Realized.AllAgree, commit, Machine.emit, hrec]
  all_goals
    refine ⟨hrec, fun _ t u hu => ?_⟩
    unfold Machine.strand? at hu
    have hu' := List.mem_of_find?_eq_some hu
    simp [commit, Machine.setStrand, hstr] at hu'
    subst u
    exact True.intro

end

/-! ## Activation numbers

Each successful row access can write a binding only in an existing
activation. The activation counter thus bounds both the active numbers
and every binding in the store, including entries not read by a lookup.
A call increases the bound before adding any of the new bindings. -/

private def RootBelow (n : Nat) : Root → Prop
  | .binding a _ => a.2 < n
  | _ => True

private structure StoreBelow (n : Nat) (s : Store) : Prop where
  active : ∀ a ∈ s.acts, a.2 < n
  bindings : ∀ z ∈ s.roots, RootBelow n z.1

namespace StoreBelow

variable {n : Nat} {s t : Store}

private theorem empty (h : StoreBelow n s) (a : ActId) (ha : n ≤ a.2) (x : String) :
    s.root? (.binding a x) = none := by
  cases he : s.root? (.binding a x) with
  | none => rfl
  | some v => exact False.elim (Nat.not_lt_of_le ha (h.bindings _ (ov_root?_mem he)))

private theorem existsRoot (h : StoreBelow n s) {p : Place} (he : s.placeExists p = true) :
    RootBelow n p.root := by
  simp only [Store.placeExists, Bool.and_eq_true] at he
  have hr := he.1.1
  cases hp : p.root with
  | binding a x =>
    rw [hp] at hr
    exact h.active a (List.contains_iff_mem.mp hr)
  | _ => trivial

private theorem heldRoot (h : StoreBelow n s) {p : Place} {v : Held} (hg : s.get? p = some v) :
    RootBelow n p.root := by
  cases hr : s.root? p.root with
  | none =>
    cases hp : p.path <;> simp [Store.get?, hp, hr] at hg
  | some w => exact h.bindings _ (ov_root?_mem hr)

private theorem set (h : StoreBelow n s) {r : Root} (hr : RootBelow n r) (v : Option Held) :
    StoreBelow n (s.setRoot r v) := by
  cases v with
  | none =>
    exact ⟨h.active, fun z hz => h.bindings z (List.mem_filter.mp hz).1⟩
  | some v =>
    refine ⟨h.active, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hr
    · exact h.bindings z (List.mem_filter.mp hz).1

private theorem put (h : StoreBelow n s) {p : Place} {v : Option Held}
    (hr : RootBelow n p.root) (hp : s.put p v = some t) : StoreBelow n t := by
  simp only [Store.put] at hp
  split at hp
  · cases hp
    exact h.set hr _
  · split at hp
    all_goals first
      | (cases hp; done)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; exact h.set hr _)

private theorem accessPut (h : StoreBelow n s) {a : Access} {holding : List ObjId} {v : Option Held}
    (ha : a.defined s holding = true) (hp : s.put a.place v = some t) : StoreBelow n t := by
  simp only [Access.defined, Bool.and_eq_true] at ha
  exact h.put (h.existsRoot ha.1.1) hp

private theorem row (r : StrandReach) (code : Row P) :
    ∀ {s : Store} {acc : List RowEvent} {t : Store} {evs : List RowEvent} {ctl : Control P},
      StoreBelow n s → execRow r code s acc = .ok t evs ctl → StoreBelow n t := by
  induction code with
  | outside why => simp [execRow]
  | finish c =>
    intro s acc t evs ctl h he
    simp only [execRow, RowResult.ok.injEq] at he
    exact he.1 ▸ h
  | read p k ih =>
    intro s acc t evs ctl h he
    simp only [execRow] at he
    split at he <;> first | exact ih _ h he | cases he
  | consume p k ih =>
    intro s acc t evs ctl h he
    simp only [execRow] at he
    split at he
    · exact ih _ (h.accessPut (by assumption) (by assumption)) he
    · cases he
  | write p v next ih =>
    intro s acc t evs ctl h he
    simp only [execRow] at he
    split at he
    · exact ih (h.accessPut (by assumption) (by assumption)) he
    · cases he
  | claim p u k ih =>
    intro s acc t evs ctl h he
    simp only [execRow] at he
    repeat' split at he
    all_goals first
      | exact ih _ h he
      | exact ih _ (h.accessPut (by assumption) (by assumption)) he
      | cases he

private theorem drop (h : StoreBelow n s) (a : ActId) : StoreBelow n (s.dropActivation a) :=
  ⟨fun b hb => h.active b (List.mem_filter.mp hb).1,
   fun z hz => h.bindings z (List.mem_filter.mp hz).1⟩

private theorem bind (h : StoreBelow n s) (o : StrandId) (args : List (String × Held)) :
    StoreBelow (n + 1) (bindArgs s (o, n) args) := by
  have hb : StoreBelow (n + 1) (s.beginActivation (o, n)) := by
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.lt_succ_self n
      · exact Nat.lt_succ_of_lt (h.active _ ha)
    · intro z hz
      have hr := h.bindings z hz
      cases he : z.1 <;> rw [he] at hr
      case binding => exact Nat.lt_succ_of_lt hr
      all_goals trivial
  unfold bindArgs
  generalize s.beginActivation (o, n) = t at hb ⊢
  induction args generalizing t with
  | nil => exact hb
  | cons a args ih =>
    rw [List.foldl_cons]
    apply ih
    exact hb.set (r := .binding (o, n) a.1) (Nat.lt_succ_self n) _

end StoreBelow

/-! ## Operations between rows

Releases and lifecycle writes can change the contents of old bindings.
They cannot allocate a new frame or give its bindings values. -/

private structure KeepsBound (m m' : Machine P) : Prop where
  strands : m'.strands = m.strands
  count : (m'.counts []).acts = (m.counts []).acts
  store : ∀ {n}, StoreBelow n m.store → StoreBelow n m'.store

namespace KeepsBound

variable {m m' m'' : Machine P} {s : StrandId} {pend : List Pending}

private theorem refl (m : Machine P) : KeepsBound m m := ⟨rfl, rfl, id⟩

private theorem trans (h : KeepsBound m m') (h' : KeepsBound m' m'') : KeepsBound m m'' :=
  ⟨h'.strands.trans h.strands, h'.count.trans h.count, fun hb => h'.store (h.store hb)⟩

private theorem emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    KeepsBound m (m.emit s ks) := by
  unfold Machine.emit
  split <;> exact ⟨rfl, rfl, id⟩

private theorem write {holding : List ObjId} {p : Place} {v : Held}
    (hw : lifecycleWrite m s holding p v = .ok m') : KeepsBound m m' := by
  simp only [lifecycleWrite] at hw
  split at hw
  · cases hw
    refine trans ?_ (emit _ _ _)
    exact ⟨rfl, rfl, fun hb => hb.accessPut (by assumption) (by assumption)⟩
  · cases hw

private theorem creation {holding : List ObjId} {o : ObjId} {walk : Owned → List ObjId}
    {v : Owned} {p : Place} (hc : create m s holding o .shared walk v p = .ok m') :
    KeepsBound m m' := by
  simp only [create] at hc
  refine trans ?_ (write hc)
  refine trans ?_ (emit _ _ _)
  exact ⟨rfl, rfl, fun hb => hb.set (r := ObjKind.shared.root o) trivial (some (.owned v))⟩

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
        ⟨rfl, rfl, fun hb => hb.put (hb.heldRoot hg) hp⟩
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
        intro n hb
        exact (hb.set (hroot n) none).put (hb.existsRoot hp) (by assumption)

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

private theorem continuesIn [DecidableEq Ty] {tc : TypeCells Ty} {prog : Program Ty}
    {pr : Nat → Nat → Query Ty → Bool} {nodeOf : P → Option (Nat × Nat)} {fn j : Nat}
    {c : Ctx Ty} {a : AState Ty} {node : Node Ty} {val : Valuation} {store : Store}
    {act : ActId} {ctl : Control P}
    (ht : callsTyped tc prog = true) (hat : nodeAt? tc prog pr fn j = some (c, a, node))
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
  have hgo := controlMatches_goesOn hc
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
    · exact nextFn p hh
  case scopeExit es rs p =>
    simp only [Bool.and_eq_true] at hc
    exact nextFn p hc.2
  case call entry args dest p =>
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
come from one execution of the caller's row. -/
private def SavedBy (R : Realized C P Ty) (fn : Option Nat) (dest : Option Place) :
    List (Frame P) → Prop
  | [] => dest = none
  | g :: _ =>
    ∃ m s st f store evs entry args,
      RunningFrame R.code R.env m s st f ∧ f.act = g.act ∧
      R.result m st f = .ok store evs (.call entry args dest g.point) ∧
      (R.nodeOf entry).map Prod.fst = fn

/-- Each frame belongs to the one origin and is newer than every caller. -/
private def StackBelow (R : Realized C P Ty) : Nat → List (Frame P) → Prop
  | _, [] => True
  | n, f :: fs => f.origin = [] ∧ f.act.2 < n ∧
    SavedBy R ((R.nodeOf f.point).map Prod.fst) f.dest fs ∧ StackBelow R f.act.2 fs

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

private def CallStack (R : Realized C P Ty) (m : Machine P) : Prop :=
  StoreBelow (m.counts []).acts m.store ∧
    ∃ st, m.strands = [st] ∧ st.id = [] ∧ st.redirect = [] ∧ st.mode = .run ∧
      StackBelow R (m.counts []).acts st.frames

private theorem CallStack.set {m : Machine P} {st x : Strand P}
    (hb : StoreBelow (m.counts []).acts m.store) (hs : m.strands = [x]) (hx : x.id = [])
    (hi : st.id = []) (hd : st.redirect = []) (hm : st.mode = .run)
    (hf : StackBelow R (m.counts []).acts st.frames) : CallStack R (m.setStrand st) :=
  ⟨hb, st, by simp [Machine.setStrand, hs, hx, hi], hi, hd, hm, hf⟩

private theorem CallStack.pending {m u : Machine P} {st x : Strand P} {p : Pending} {e : List Effect}
    (hb : StoreBelow (m.counts []).acts m.store) (hs : m.strands = [x]) (hx : x.id = [])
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

private theorem KeepsBound.remove (m : Machine P) (s : StrandId) (a : ActId) :
    let v := m.emit s (activationEnd m.store a)
    KeepsBound m { v with store := v.store.dropActivation a } := by
  exact (KeepsBound.emit m s (activationEnd m.store a)).trans ⟨rfl, rfl, fun hb => hb.drop a⟩

section
variable [Code C P] {R : Realized C P Ty}

/-- The control starts a new activation only on a call. On a return the
caller resumes with its original activation and its own saved call. -/
private theorem CallStack.control {m u : Machine P} {st x : Strand P} {f : Frame P}
    {fs : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    {before : Machine P} {sid : StrandId} {store : Store} {evs : List RowEvent} {fn j : Nat}
    (hb : StoreBelow (m.counts []).acts m.store) (hs : m.strands = [x])
    (hx : x.id = []) (hd : x.redirect = []) (hm : x.mode = .run) (hfs : x.frames = f :: fs)
    (hi : st.id = []) (hdr : st.redirect = []) (hmode : st.mode = .run)
    (hf : StackBelow R (m.counts []).acts (f :: fs))
    (hrun : RunningFrame R.code R.env before sid x f)
    (hr : R.result before x f = .ok store evs ctl) (hn : R.nodeOf f.point = some (fn, j))
    (hgo : ContinuesIn R.nodeOf fn ctl)
    (h : applyControl R.env m st f fs ctl accs eff = .next u e) : CallStack R u := by
  have ho : f.origin = [] := by rw [StackBelow] at hf; exact hf.1
  have advance (p : P) (hp : (R.nodeOf p).map Prod.fst = some fn) :
      StackBelow R (m.counts []).acts ({ f with point := p } :: fs) :=
    hf.advance (by rw [hn]; exact hp)
  have install (v : Machine P) (y : Strand P) (hk : KeepsBound m v) (hy : y.id = [])
      (hyd : y.redirect = []) (hym : y.mode = .run)
      (hyf : StackBelow R (m.counts []).acts y.frames) : CallStack R (v.setStrand y) := by
    refine CallStack.set ?_ (hk.strands.trans hs) hx hy hyd hym ?_
    · rw [hk.count]
      exact hk.store hb
    · rw [hk.count]
      exact hyf
  have same (v : Machine P) (hk : KeepsBound m v) : CallStack R v := by
    refine ⟨?_, x, hk.strands.trans hs, hx, hd, hm, ?_⟩
    · rw [hk.count]
      exact hk.store hb
    · rw [hk.count, hfs]
      exact hf
  cases ctl
  case goto p =>
    simp only [applyControl] at h
    cases h
    exact install _ _ (.refl m) hi hdr hmode (advance p hgo)
  case call entry args dest resume =>
    simp only [applyControl, ho] at h
    cases h
    refine CallStack.set (x := x) ?_ ?_ hx hi hdr hmode ?_
    · let act : ActId := ([], (m.counts []).acts)
      let v := { m with store := bindArgs m.store act args }
      exact (KeepsBound.emit v st.id (bindEvents act args)).store (hb.bind [] args)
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
        | exact install _ _ (.refl m) hi hdr hmode True.intro
    | cons g rest =>
      have hk := KeepsBound.remove m st.id f.act
      simp only [applyControl] at h
      repeat' split at h
      all_goals cases h
      all_goals first
        | exact install _ _ (hk.trans (KeepsBound.write (by assumption))) hi hdr hmode hf.pop
        | exact install _ _ hk hi hdr hmode hf.pop
        | (apply same; refine KeepsBound.trans ?_ (KeepsBound.emit _ _ _); exact ⟨rfl, rfl, id⟩)
  case scopeExit ends rel p =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine install _ _ ?_ hi hdr hmode (advance p hgo)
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
        refine install _ _ ?_ hi hdr hmode ?_
        · exact ⟨hk.strands, rfl, hk.store⟩
        · simpa only [ho] using advance p hgo
      · cases h
    all_goals exact False.elim hgo
  all_goals exact False.elim hgo

variable [DecidableEq Ty]

private theorem reached_callStack {m : Machine P}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hr : Reaches R.code R.env (Machine.start R.code) m) : CallStack R m := by
  refine reaches_invariant (CallStack R) ?_ ?_ hr
  · refine ⟨⟨?_, ?_⟩, _, rfl, rfl, rfl, rfl, ?_⟩
    · intro a ha
      simp only [Machine.start, List.mem_singleton] at ha
      subst a
      exact Nat.zero_lt_one
    · intro z hz
      cases hz
    · exact ⟨rfl, Nat.zero_lt_one, rfl, True.intro⟩
  · intro m m' s hrm inv hstep
    obtain ⟨hb, st, hsts, hid, hd, hm, hf⟩ := inv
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
          obtain ⟨c, a, node, hat, ha, _⟩ := stepRealizes_ok hz
          simp only [stepActs, Bool.and_eq_true] at ha
          have hgo := continuesIn hreal.2.2.2.1 hat ha.2
          simp only [hfs, hex] at hss
          have hpost := StoreBelow.row _ _ hb hex
          obtain ⟨hst, hor, hstr⟩ := afterRow_state m st.id store evs
          have hc : (m.afterRow st.id store evs).counts [] = m.counts [] := by
            simp only [Machine.counts, hor]
          refine CallStack.control (m := m.afterRow st.id store evs)
            (st := { st with frames := f :: fs, steps := st.steps + 1 })
            ?_ (hstr.trans hsts) hid hd hm hfs hid hd hm ?_ hrun hex hn hgo hss
          · rw [hc, hst]
            exact hpost
          · rw [hc, ← hfs]
            exact hf

end

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

private theorem Realized.Reached.stack (h : R.Reached m) (hs : m.strand? s = some st) :
    StoreBelow (m.counts []).acts m.store ∧ st.id = [] ∧ st.redirect = [] ∧
      StackBelow R (m.counts []).acts st.frames := by
  obtain ⟨hb, x, hx, hi, hd, _, hf⟩ := reached_callStack (R := R) h.1 h.2.2.1
  rw [RunShape.strand_eq hx hs]
  exact ⟨hb, hi, hd, hf⟩

/-- The number used by the call is fresh even after the row has run.
No current frame has it and no old binding can survive under it. -/
theorem Realized.StepFrom.callFresh {entry resume : P} {args : List (String × Held)} {dest : Option Place}
    (h : R.StepFrom m s st m') (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dest resume)) :
    let a : ActId := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts)
    a ∉ store.acts ∧ (∀ x, store.root? (.binding a x) = none) ∧
      (∀ x v, (.binding a x, v) ∉ store.roots) ∧ (∀ g ∈ st.frames, g.act ≠ a) := by
  obtain ⟨hb, _, _, hf⟩ := h.1.stack h.2.2.1
  have hlt := hf.lt
  rw [hs, StackBelow] at hf
  unfold Realized.result at hr
  have hpost := StoreBelow.row _ _ hb hr
  have ho := (afterRow_state m st.id store evs).2.1
  have hc : (m.afterRow st.id store evs).counts [] = m.counts [] := by
    simp only [Machine.counts, ho]
  rw [hf.1, hc]
  let a : ActId := ([], (m.counts []).acts)
  have hn := Nat.lt_irrefl (m.counts []).acts
  refine ⟨fun ha => hn (hpost.active a ha), hpost.empty a (Nat.le_refl _), ?_, ?_⟩
  · intro x v hv
    exact hn (hpost.bindings _ hv)
  · intro g hg he
    have hlt' := hlt g hg
    rw [he] at hlt'
    exact hn hlt'

/-- The saved destination is the one passed by a real call of this
function, with this resume point. A return cannot redirect that place. -/
theorem Realized.StepFrom.returnSite (h : R.StepFrom m s st m') (hs : st.frames = f :: g :: fs) :
    (∀ p, st.reached p = p) ∧ (∀ u ∈ g :: fs, u.act ≠ f.act) ∧
    ∃ prev sid caller site post events entry args,
      RunningFrame R.code R.env prev sid caller site ∧ site.act = g.act ∧
      R.result prev caller site = .ok post events (.call entry args f.dest g.point) ∧
      (R.nodeOf entry).map Prod.fst = (R.nodeOf f.point).map Prod.fst := by
  obtain ⟨_, _, hd, hf⟩ := h.1.stack h.2.2.1
  rw [hs, StackBelow] at hf
  refine ⟨?_, ?_, hf.2.2.1⟩
  · intro p
    unfold Strand.reached Strand.reach
    split <;> simp [hd, Place.redirectBy]
  · intro u hu he
    have hlt := hf.2.2.2.lt u hu
    rw [he] at hlt
    exact Nat.lt_irrefl _ hlt

/-- A saved destination requires a declared result. An ordinary call
matches the receiving binding's type and an update matches the type of
the place being rebuilt. -/
private theorem savedResult {fn j : Nat} {cb : Body Ty} {d : Place}
    (h : R.StepFrom m s st m') (hs : st.frames = f :: g :: fs)
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some cb)
    (hd : f.dest = some d) : ∃ t, cb.result = some t := by
  obtain ⟨_, _, prev, sid, caller, site, post, events, entry, args, hrun, _, hr, heq⟩ :=
    h.returnSite hs
  obtain ⟨fi, k, _, hz⟩ := realizes_at h.1.1 hrun
  unfold Realized.result at hr
  rw [hr] at hz
  obtain ⟨c, a, node, hat, ha, _⟩ := stepRealizes_ok hz
  obtain ⟨b, hbody, _, hnode, _⟩ := nodeAt?_some hat
  have ht := h.1.1.2.2.2.1
  have callee (i : Nat) (hi : (R.nodeOf entry == some (i, 0)) = true) : i = fn := by
    rw [beq_iff_eq.mp hi, hn] at heq
    exact Option.some.inj heq
  simp only [stepActs, Bool.and_eq_true] at ha
  have hc := ha.2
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
      cases hv : cb.result with
      | some t => exact ⟨t, rfl⟩
      | none =>
        cases hdecl : b.decl? name <;> simp [evTyped, hi, hb, hdecl, hv] at hty
  · rename_i p i eargs writes he
    simp only [Bool.and_eq_true] at hh
    have hi := callee i hh.1.1.1
    have hty := typed_last_event ht hbody hnode he
    cases hp : b.placeTy R.tc p with
    | none => simp [evTyped, hi, hb, hp] at hty
    | some t =>
      simp only [evTyped, hi, hb, hp, Bool.and_eq_true] at hty
      exact ⟨t, beq_iff_eq.mp hty.1.1⟩
  · cases hh

/-- A successful return to a destination has a value to write, of the
type promised at the call. -/
theorem Realized.StepFrom.received {fn j : Nat} {cb : Body Ty} {d : Place} {r : Option Owned}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: g :: fs) (hr : R.result m st f = .ok store evs (.ret r))
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some cb) (hd : f.dest = some d) :
    ∃ t v, cb.result = some t ∧ r = some v ∧ fitsTy R.tc t v = true := by
  obtain ⟨t, ht⟩ := savedResult h hs hn hb hd
  obtain ⟨v, hv, hfit⟩ := h.returnValue hp hm hs hr hn hb ht
  exact ⟨t, v, ht, hv, hfit⟩

end

/-! ## The caller's resume edge -/

private theorem splitLastEvent {es : List (Ev Ty)} {e : Ev Ty} (he : es.getLast? = some e) :
    es = es.dropLast ++ [e] := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    cases xs with
    | nil => simp at he; subst e; rfl
    | cons y ys =>
      rw [List.getLast?_cons_cons] at he
      exact congrArg (List.cons x) (ih he)

private theorem call_not_transfer [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
    (hf : nodeFormed c a node.evs = true) (he : node.evs.getLast? = some e)
    (hcall : e.callee = some (fa, ws)) : node.transfers = false := by
  simp only [nodeFormed, Bool.and_eq_true] at hf
  cases ht : node.transfers with
  | false => rfl
  | true =>
    unfold Node.transfers at ht
    obtain ⟨ev, hm, hv⟩ := List.any_eq_true.mp ht
    rw [splitLastEvent he] at hm
    rcases List.mem_append.mp hm with h | h
    · have hh := List.all_eq_true.mp hf.1.1.1.1.1 ev h
      cases ev <;> simp [Ev.endsStep] at hv hh
    · have heq := List.mem_singleton.mp h
      subst ev
      cases e <;> simp [Ev.callee] at hv hcall

private theorem edge_lt [DecidableEq Ty] {tc : TypeCells Ty} {prog : Program Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j k : Nat} {b : Body Ty} {node : Node Ty}
    (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hedge : k ∈ node.succ ∨ node.back = some k) :
    k < b.nodes.length := by
  simp only [programFormed, Bool.and_eq_true] at hf
  have he := List.all_eq_true.mp hf.1.1.2 b (List.mem_of_getElem? hb)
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
  {args : List (String × Held)} {dest : Option Place}

omit [Code C P] in
/-- Both ordinary calls and atomic updates end a node, save a successor
of that node and enter the function named by its last event. -/
private theorem callEdge {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hn : b.nodes[j]? = some node)
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dest resume) = true) :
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

private theorem Realized.Reached.edgeStates {fn j k : Nat} {b : Body Ty} {node : Node Ty}
    (h : R.Reached m) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k) :
    ∃ o u, R.outAt fn j = some o ∧ R.stateAt fn k = some u := by
  obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have hk := edge_lt h.1.2.1 hb hn hed
  exact ⟨_, _, Realized.outAt_of (R := R) hb (pass.atNode hj).after,
    Realized.stateAt_of (R := R) hb (pass.atNode hk).before⟩

/-- A callee's first node can itself be a loop head. Its summary keeps
each valid holder's entering target, with unchanged binding liveness. -/
private theorem Realized.Reached.atEntry {fn : Nat} {b : Body Ty} {frames : List (Frame P)}
    (h : R.Reached m) (hn : R.nodeOf f.point = some (fn, 0)) (hb : R.prog[fn]? = some b)
    (hj : 0 < b.nodes.length)
    (hf : frameAgrees R.tc (R.val m' f) m'.store m'.trace (R.rootTy frames) b f.act
      [] [] (entryState b) = true) : R.FrameAgreesAt m' frames f [] [] := by
  obtain ⟨extra, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
  have ha := Realized.stateAt_of (R := R) hb (pass.atNode hj).before
  have ht : Joins.Transfer (entryState b)
      (Joins.input R.tc (R.pr fn) b extra (analyzeBody R.tc (R.pr fn) b).pass 0).1 := by
    change Joins.Transfer (entryState b) { entryState b with
      holders := enterHolders 0 (entryState b).holders (summaryAt extra 0) }
    refine ⟨fun _ => Iff.rfl, ?_⟩
    intro x hx hv
    exact (Joins.from_entry (j := 0) (xs := (entryState b).holders)
      (ys := summaryAt extra 0) hx hv).1
  exact ⟨fn, 0, b, _, hn, hb, ha, ht.agrees (Joins.entry_good b) hf⟩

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
      stepLeaves (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) m.store f.act a
        node store evs ctl = true := by
  obtain ⟨c, a', node, hat, hacts, hleaves⟩ := stepRealizes_ok (h.realizesRow hp hm hs hr hfn)
  obtain ⟨b', hb', hin, hn, rfl⟩ := nodeAt?_some hat
  have heq := Option.some.inj (hb'.symm.trans hb)
  subst b'
  have heq := Option.some.inj (Option.some.inj (hin.symm.trans (Realized.ins_of_stateAt hb ha)))
  subst a'
  simp only [stepActs, Bool.and_eq_true] at hacts
  exact ⟨node, hn, nodeFormed_of_programFormed h.1.1.2.1 hat, hacts.2, hleaves⟩

/-- The row and the resume edge preserve the same exception for the
pending result. Neither needs the value of the analysis's event fold. -/
private theorem Realized.StepFrom.resumeAlong {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} (h : R.StepFrom m s st m')
    (hrow : RowEventsAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dest resume))
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hnt : node.transfers = false)
    (ha : R.stateAt fn j = some a)
    (hag : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames)
      b f.act [] [] a = true) (hed : k ∈ node.succ ∨ node.back = some k) :
    ∃ u, R.stateAt fn k = some u ∧
      frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace (R.rootTy st.frames)
        b f.act dest.toList [] u = true := by
  obtain ⟨o, u, ho, hu⟩ := h.1.edgeStates hb hn hed
  have row := hrow C P Ty R m s st f fn j b node a o store evs (.call entry args dest resume)
    h.1 (h.running hp hm hs) hfn hb hn hnt ha ho hag hr
  simp only [Control.pendingDest, Control.releasedPlaces] at row
  refine ⟨u, hu, ?_⟩
  rw [h.strandId]
  exact edgeKeepsAgreement C P Ty R fn j k b node o u (R.val m f) store (m.afterRow s store evs).trace
    (R.rootTy st.frames) f.act dest.toList [] h.1.1.1 h.1.1.2.1 hb hn hed ho hu row

/-- At the resume point, before installing the arguments, the caller
already agrees except at the result destination. The valuation is that
of the calling frame before the step. -/
theorem Realized.StepFrom.callResume (h : R.StepFrom m s st m')
    (hrow : RowEventsAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dest resume)) :
    ∃ fn j b node a k u fa e ws,
      R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      R.stateAt fn j = some a ∧ R.nodeOf resume = some (fn, k) ∧
      (k ∈ node.succ ∨ node.back = some k) ∧ R.stateAt fn k = some u ∧
      R.nodeOf entry = some (fa, 0) ∧ node.evs.getLast? = some e ∧ e.callee = some (fa, ws) ∧
      args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [] ∧
      callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) m.store store f.act a
        node.evs (.call entry args dest resume) = true ∧
      frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace (R.rootTy st.frames)
        b f.act dest.toList [] u = true := by
  obtain ⟨fn, j, b, a, hfn, hb, ha, hag⟩ := (h.beforeRow hp hm hs).1
  obtain ⟨node, hn, hformed, hc, hl⟩ := h.realizedNode hp hm hs hr hfn hb ha
  obtain ⟨k, fa, e, ws, hk, hed, hentry, he, hcall, hnames⟩ :=
    callEdge (R := R) (m := m) (f := f) hn hc
  have hnt := call_not_transfer hformed he hcall
  obtain ⟨u, hu, hresume⟩ := h.resumeAlong hrow hp hm hs hr hfn hb hn hnt ha hag hed
  exact ⟨fn, j, b, node, a, k, u, fa, e, ws, hfn, hb, hn, ha, hk, hed, hu,
    hentry, he, hcall, hnames, (stepLeaves_parts hl).2.2.1, hresume⟩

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

/-- A call's new head has a node even if its first row gets stuck.
Realization at the reached machine supplies it before judging that row. -/
private theorem Realized.StepFrom.entryNode {fn : Nat} {b : Body Ty}
    (h : R.StepFrom m s st m') (hi : Installed m' (f :: fs)) (hend : m'.ended = none)
    (hn : R.nodeOf f.point = some (fn, 0)) (hb : R.prog[fn]? = some b) :
    0 < b.nodes.length := by
  obtain ⟨_, x, hx, hp, hf⟩ := hi
  have hr := h.1.2.2.1.tail h.2.2.2
  obtain ⟨y, hy, hyMode, _⟩ := reached_shape h.1.1 hr
  have hs : m'.strand? x.id = some x := by simp [Machine.strand?, hx]
  have hm : x.mode = .run := by rw [RunShape.strand_eq hy hs]; exact hyMode
  have run : RunningFrame R.code R.env m' x.id x f := ⟨hr, hend, hs, hp, hm, fs, hf⟩
  obtain ⟨i, j, he, hstep⟩ := realizes_at h.1.1 run
  have eq := Option.some.inj (he.symm.trans hn)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  unfold stepRealizes at hstep
  split at hstep
  · cases hstep
  · rename_i c a node hat
    obtain ⟨b', hb', _, hnode, _⟩ := nodeAt?_some hat
    have eq := Option.some.inj (hb'.symm.trans hb)
    subst b'
    exact (List.getElem?_eq_some_iff.mp hnode).1

/-- An activation waiting across the step keeps its entire valuation,
including when its point changes to the resume node. -/
private theorem Realized.StepFrom.waitingVal (h : R.StepFrom m s st m')
    (hi : Installed m' (f :: fs)) {x y : Frame P} (hx : x ∈ st.frames)
    (hy : y ∈ fs) (ha : y.act = x.act) : R.val m' y = R.val m x := by
  obtain ⟨_, t, ht, _, hf⟩ := hi
  have hs : m'.strand? t.id = some t := by simp [Machine.strand?, ht]
  exact (capturesKept_of_realizes h.1.1 m m' s s t.id st t x y h.1.2.2.1 h.2.2.2
    h.2.2.1 hx hs ha).2 f fs hf hy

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
    rw [frameAgrees_of_capturesKept (R := R) h.1.1 h.1.2.2.1 h.2.2.2 h.2.2.1 hm hst hf
      rfl hn hb hu]
    exact hg
  · have hv : ∀ x ∈ fs, R.val m' x = R.val m x := by
      intro x hx
      refine h.waitingVal hi ?_ hx rfl
      rw [hs]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    exact (Realized.suspendedAgree_valuedAt (R := R) (x := m') (y := m') rfl rfl [] g fs hv).mp hw

private theorem Realized.StepFrom.oneStrand (h : R.StepFrom m s st m') :
    m.strands = [st] := by
  obtain ⟨x, hx, _, _⟩ := reached_shape h.1.1 h.1.2.2.1
  rw [RunShape.strand_eq hx h.2.2.1, hx]

/-- The call installs its callee above the caller at the saved resume
point. Its only changes to the row's store and trace are argument binding
and the reference binding events. -/
private theorem Realized.StepFrom.callControl {entry resume : P} {args : List (String × Held)}
    {dest : Option Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dest resume)) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    Installed m' ({ point := entry, act, dest, origin := f.origin } :: { f with point := resume } :: fs) ∧
      m'.store = bindArgs store act args ∧ m'.trace = (row.emit st.id (bindEvents act args)).trace := by
  have hrec := afterRow_record h.2.1.1 st.id store evs
  obtain ⟨hst, _, hstr⟩ := afterRow_state m st.id store evs
  have hone := hstr.trans h.oneStrand
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  simp only [applyControl] at hc
  cases hc
  refine ⟨installed_step _ _ ?_ hp ?_, ?_, ?_⟩
  · simp only [Machine.setCounts, Machine.emit_strands, hone]
  · simp only [Machine.setCounts, Machine.emit, hrec, ↓reduceIte]
  · simp only [commit, Machine.setStrand, Machine.setCounts, Machine.emit, hrec, ↓reduceIte, hst]
  · exact emit_trace_store _ _ _ _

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

/-- A return to an older frame first drops the returning activation.
Only a recorded destination causes a write, to precisely that place. -/
private theorem Realized.StepFrom.returnControl {r : Option Owned} (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret r)) :
    let row := m.afterRow st.id store evs
    let ended := row.emit st.id (activationEnd store f.act)
    let dropped := store.dropActivation f.act
    Installed m' (g :: fs) ∧
      ((f.dest = none ∧ m'.store = dropped ∧ m'.trace = ended.trace) ∨
       ∃ d v, f.dest = some d ∧ r = some v ∧ dropped.put d (some (.owned v)) = some m'.store ∧
         m'.trace = (ended.emit st.id [.access { kind := .write, place := d }]).trace) := by
  let row := m.afterRow st.id store evs
  let ended := row.emit st.id (activationEnd store f.act)
  let dropped := store.dropActivation f.act
  let before := { ended with store := dropped }
  have hrec : row.record = true := afterRow_record h.2.1.1 st.id store evs
  have hstore : row.store = store := (afterRow_state m st.id store evs).1
  have hend : ended.store = store := by simp [ended, Machine.emit, hrec, hstore]
  have hpre : before.record = true := by simp [before, ended, Machine.emit, hrec]
  have hstr : before.strands = [st] := by
    change (row.emit st.id (activationEnd store f.act)).strands = [st]
    rw [Machine.emit_strands]
    exact (afterRow_state m st.id store evs).2.2.trans h.oneStrand
  have hreach := (h.returnSite hs).1
  obtain ⟨n, eff, hc, rfl⟩ := h.control hp hm hs hr
  simp only [applyControl] at hc
  split at hc
  · cases hc
  split at hc
  · rename_i hempty
    simp at hempty
  split at hc
  · cases hc
  split at hc
  · cases hc
  rw [hstore, hend] at hc
  cases hd : f.dest with
  | none =>
    rw [hd] at hc
    cases hc
    exact ⟨installed_step _ _ hstr hp hpre, .inl ⟨rfl, rfl, rfl⟩⟩
  | some d =>
    obtain ⟨fn, j, cb, a, hn, hb, _⟩ := (h.beforeRow hp hm hs).1
    obtain ⟨_, v, _, rfl, _⟩ := h.received hp hm hs hr hn hb hd
    simp only [hd, show ({ st with steps := st.steps + 1 } : Strand P).reached d = d from hreach d] at hc
    split at hc
    · rename_i u hw
      cases hc
      obtain ⟨hu, hput, ht⟩ := resultWrite hpre hw
      refine ⟨installed_step _ _ ((lifecycleWrite_strands hw).trans hstr) hp hu,
        .inr ⟨d, v, rfl, rfl, hput, ?_⟩⟩
      exact ht.trans (emit_trace_store ended dropped st.id _)
    · cases hc

end

end Kernel
