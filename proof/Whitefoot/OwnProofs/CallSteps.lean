import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 3 (#930): a call and a return keep the frame invariant

The proofs of `CallEntryAgrees` and `ReturnAgrees`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. Each may take block D's
`RowEventsAgree`, block E's `EdgeKeepsAgreement`, part 4's
`SuspendedFramesAgree`, block B's `OverlapSound` and the soundness of the
judgment that a write may be a proper prefix of a reference's place for a
call's written paths as premises.
`research/investigations/spec-redesign/LEAN-L4.md`, "Block F's parts", gives
the argument and the corrections of other blocks this part waits for.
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

/-- Realization at the actual running frame of this step needs only the
reached machine and the step, including when no race premise is available. -/
theorem Realized.StepFrom.realizesRow {rest : List (Frame P)} {ctl : Control P} {fn j : Nat}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs ctl)
    (hnode : R.nodeOf f.point = some (fn, j)) :
    stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act (.ok store evs ctl) = true := by
  obtain ⟨_, _, hnext⟩ := stepBy_next h.2.2.2
  have hrun : RunningFrame R.code R.env m s st f :=
    ⟨h.1.2.2.1, (stepStrand_next_shape hnext).1, h.2.2.1, hp, hm, rest, hs⟩
  obtain ⟨_, _, hn, hreal⟩ := realizes_at h.1.1 hrun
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

end Kernel
