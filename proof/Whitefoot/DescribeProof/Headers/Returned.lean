import Whitefoot.DescribeProof.Headers.Passed
import Whitefoot.StateProof.CallWrites

/-!
# Presence through a call on a loop's continuing path (part L8, #2265)

A listed version allows a whole-root effect only for a table operation that
gives a window in that root. Otherwise every written path descends at least
one step, and the return keeps the ancestors above those writes.
-/

namespace Kernel.DescribeProof.Headers

open StateProof StateProof.Growing StateProof.HeaderPlaces StateProof.CallWrites
open StateProof.Extend StateProof.Writes StateProof.CallReads

variable {σ : StateSetting} {st F : State σ} {info : CallInfo σ} {u : SValuation}
  {a b : ArrivalAt σ} {r o old : String} {cs : List ChangedPlace} {pj : Option String}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- The selected table operand supplies a value below the capture, even
when its effect row alone would allow the entire root to disappear. -/
theorem window_present {k : Nat} {t : TableTarget} {c : Held} (K : Captured st u a b t.src.root c)
    {op : String} (hop : σ.rowOp info.callee = some op)
    (hran : rowExecuted σ info.callee params result a.store b.store = true)
    (hrow : rowAgrees σ st info u a b params = true) (hx : (k, t) ∈ (tableCall st info op).windows)
    (active : t.target.selected u (evalAll σ u st) = true) (less : σ.changesLess info.callee = true) :
    ∃ p, captureContents b.store c = some p := by
  have ok := hrow
  unfold rowAgrees at ok
  rw [hop, Option.all_some] at ok
  dsimp only at ok
  have lacks : (tableCall st info op).lacks σ u (evalAll σ u st) st.tyOf k t = false :=
    by simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 ok).1 (k, t) hx
  unfold TableCall.lacks at lacks
  rw [active, Bool.true_and] at lacks
  have has := (Bool.or_eq_false_iff.1 lacks).2
  rw [show (tableCall st info op).callee = info.callee from rfl, less, Bool.true_and, Bool.not_eq_false'] at has
  obtain ⟨somePlace, window⟩ := Bool.and_eq_true_iff.1 has
  obtain ⟨⟨z, q⟩, hp⟩ := Option.isSome_iff_exists.1 somePlace
  obtain ⟨⟨ws, value⟩, gives, h⟩ := CallWrites.any_some window
  obtain ⟨w, out⟩ := Option.isSome_iff_exists.1 (show (ws[k]?).isSome = true from h)
  obtain ⟨path, wk, after, _⟩ := window_stored K hop hran hrow hx gives hp out
  rw [← content_placeOf b.store path] at after
  obtain ⟨p, present, _⟩ := Option.bind_eq_some_iff.1 after
  exact ⟨p, present⟩

/-- With no whole write, a written descendant keeps its root present. -/
theorem descendant_present {c : Held} (K : Captured st u a b r c) (R : Returned st info u a b)
    (no : ¬ PathAt st info u a.store r []) {x : Path} (hx : PathAt st info u a.store r x) :
    ∃ p, captureContents b.store c = some p := by
  obtain ⟨e, he, t, ps, one, places, root, z, hz, path⟩ := hx
  have atZ := K.path e.1 z x path
  have mem : (r, z) ∈ callPlaces σ st info u a.store := mem_callPlaces.2
    ⟨e, he, t, by rw [one]; exact List.mem_cons_self, root, by rw [places]; exact hz⟩
  cases c with
  | owned => cases atZ
  | range => exact ⟨_, rfl⟩
  | ref p ks =>
    have base : placeOf (.ref p ks) [] = some p := by simp [placeOf]
    have above : ∀ y, (r, y) ∈ callPlaces σ st info u a.store → y.covers p = false := by
      intro y hy
      obtain ⟨ref, q, hq, found⟩ := places_path R.one hy
      cases cov : y.covers p with
      | false => rfl
      | true =>
        have nil := List.prefix_nil.1 (placeOf_order K.apart (K.path ref y q found) base cov)
        exact absurd (nil ▸ hq) no
    have ne : p ≠ z := by
      intro eq
      have h := above z mem
      rw [← eq] at h
      exact Bool.false_ne_true (h.symm.trans (placeOf_mono base base (List.prefix_refl _)))
    rcases R.own r z mem p (placeOf_mono base atZ List.nil_prefix) ne above with
      ⟨_, _, _, _, _, after, _⟩ | ⟨_, _, _, after, _⟩ <;> exact ⟨_, after⟩

/-- The list of writes rules out a whole-root path unless a table row
gives the selected window. -/
theorem written_present (laws : StateLaws σ) (wf : WF st) (formed : info.formedIn st = true)
    (parts : PartsOnly cs) (hold : st.has old = true) (ho : st.rootVer r = some o)
    (kept : NodesKept (callValued σ st info) F) {n : String} (at_ : (callValued σ st info).rootVer r = some n)
    (L : Lists F r pj cs old n .listed) (R : Returned st info u a b)
    (hran : rowExecuted σ info.callee params result a.store b.store = true)
    (hrow : rowAgrees σ st info u a b params = true) {c : Held} (K : Captured st u a b r c)
    {x : Path} (hx : PathAt st info u a.store r x) : ∃ p, captureContents b.store c = some p := by
  by_cases whole : PathAt st info u a.store r []
  · obtain ⟨e, he, t, ps, one, places, rfl, z, hz, path⟩ := whole
    have mem : t ∈ chosenTargets st u e := by rw [one]; exact List.mem_cons_self
    obtain ⟨target, active⟩ := List.mem_filter.1 mem
    obtain ⟨locs, listed⟩ := (call_lists laws wf (callFormed_of formed) hold ho kept at_ L).2 e he t target rfl
    rcases listed with listed | ⟨op, hop, less, ⟨k, y⟩, hy, root, cond, choice⟩
    · obtain ⟨ds, changes, ok⟩ := CallWrites.any_some listed
      exact absurd rfl (row_inside laws wf places locs changes (parts.no_root ok) hz path)
    · dsimp only at root cond choice
      have sel : y.target.selected u (evalAll σ u st) = true := by
        unfold RefTarget.selected
        rw [cond, choice]
        exact active
      exact window_present (t := y) (by rw [root]; exact K) hop hran hrow hy sel less
  · exact descendant_present K R whole hx

variable {plain : Prop}

/-- The formal's observations use the indices frozen at entry. -/
def Visible (st : State σ) (a : ArrivalAt σ) (r : String) (plain : Prop) : Prop :=
  ∀ d, st.formal? r = some d → ¬ plain ∧ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false ≠ []

/-- When no entry writes this root, separation protects what it observes. -/
theorem unwritten_stay (laws : StateLaws σ) (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true)
    (R : Returned st info u a b) (hm : (r, o) ∈ st.roots) (visible : Visible st a r plain)
    (no : ¬ ∃ x, PathAt st info u a.store r x) :
    Stay plain (contentIn (evalAll σ u st) o) (rootContent st b r) := by
  obtain ⟨p, hp, agree⟩ := hc.2.2.2.1 (r, o) hm
  have atP : a.place r = some p := hp
  have keep := reads_kept laws hc hr R.changed R.same R.kept (r := r) (ver := o)
    (fun y hy => by obtain ⟨_, q, hq, _⟩ := places_path R.one hy; exact no ⟨q, hq⟩) hm
    (fun q hq => by
      rcases written_split r hq with ⟨e, he, x, h, _⟩ | h
      · exact absurd ⟨x, e, he, h⟩ no
      · obtain ⟨root, ne, _, sep⟩ := R.others r q h
        exact ⟨root, ne, PhysicalApart.of_place sep⟩) atP
  change RootAgreement st (evalAll σ u st) a.entry a.store r o p at agree
  unfold RootAgreement at agree
  unfold rootContent
  cases hf : st.formal? r with
  | none =>
    rw [hf] at agree keep
    rw [R.same.2.1, atP, Option.bind_some]
    exact .of_eq (keep.trans agree.1).symm
  | some d =>
    rw [hf] at agree keep
    dsimp only at agree keep ⊢
    obtain ⟨c, ty, H⟩ := Iterations.formalParts_of laws agree
    obtain ⟨cap, idx⟩ := formal_frame hc hr hm hf H
    have cap' : b.capture d = some c := by
      unfold ArrivalAt.capture at cap ⊢
      rw [R.same.1, R.same.2.1]
      exact cap
    obtain ⟨notPlain, sees⟩ := visible d hf
    rw [idx] at sees
    refine ⟨?_, fun h => absurd h notPlain⟩
    rw [cap', Option.bind_some, ← contentValue_eq]
    by_cases range : ∃ base es ks, c = .range base es ks
    · obtain ⟨base, es, ks, eq⟩ := range
      obtain ⟨_, h, _⟩ := H.count base es ks eq
      rw [h, eq]
      rfl
    · have nr : ∀ base es ks, c ≠ .range base es ks := fun x y z eq => range ⟨x, y, z, eq⟩
      rw [(H.plain nr (observed_some sees)).1, ← ((keep c ty H.capture H.entryTy).2 nr (observed_some sees)).1]
      cases captureContents b.store c <;> rfl

theorem Stay.holds {x N : Option Held} (stay : Stay plain x (rootContent st b r))
    (holds : HoldsAfter st a b u r o N) : Stay plain x N := by
  rcases holds with ⟨_, eq⟩ | ⟨_, _, p, m, _⟩
  · exact stay.trans (.of_eq eq.symm)
  · exact stay.trans (.owned (owned_of_some p) m)

/-- Every valuation admitted on return keeps presence for listed versions.
The valuation need not be the particular extension chosen by coverage. -/
theorem call_good (laws : StateLaws σ) (wf : WF st) (formed : info.formedIn st = true)
    (parts : PartsOnly cs) (hold : st.has old = true) (visible : Visible st a r plain)
    {prior : SValuation → Prop}
    (returned : ∀ v, prior v → CoversUnder σ st a v → CallReturned σ st info v a b params result)
    (good : Good r pj cs old plain st a prior) :
    Good r pj cs old plain (callContinuation σ st info) b (FromCall st info a b result.held prior) := by
  have cf := callFormed_of formed
  have V := callValued_inv laws wf cf
  have quiet := callContinuation_quiet laws wf formed
  refine grown_good V.wf quiet.2 (V.rooted.adds.kept.has hold) quiet.1.adds.nodes
    (fun n h => (quiet.1.rootVer r).symm.trans h)
    (a := b) (before := FromCall st info a b result.held prior)
    (fun w h ht hp => ⟨w, h, ht, hp, fun _ _ => rfl⟩) ?_
  intro w from_ took place G kept n at_ L
  obtain ⟨⟨v, priorV, covers, keeps⟩, _, inputs⟩ := from_
  have ret := returned v priorV covers
  have he := FollowsProof.evalAll_kept wf keeps
  have hp := place.trans (ret.1.2.1.trans covers.2.1.symm)
  have ht := took.trans (ret.1.2.2.1.trans covers.1.symm)
  have hc := FollowsProof.coversUnder_same he ht hp covers
  have R := returned_of he hp ht ret
  obtain ⟨_, S⟩ := call_storing laws wf.wellFormed formed hc ret he hp ht inputs
  obtain ⟨o, ho, _, after⟩ := S.ver r n at_
  have before := good v priorV covers.1 covers.2.1 G
    (fun x m h => kept x m (V.rooted.adds.kept x m h)) o ho
    (call_lists laws wf cf hold ho kept at_ L).1
  have C := Same.of_kept wf.wellFormed V.wf.wellFormed V.rooted.adds.nodes w
  rw [C.content _ hold, he]
  refine before.trans ?_
  rw [← he]
  rcases after with ⟨_, eq⟩ | holds
  · exact .of_eq (eq.trans (C.content _ (RootKeys.version_has wf ho))).symm
  refine Stay.holds ?_ holds
  have hr := call_rooted formed
  by_cases written : ∃ x, PathAt st info w a.store r x
  · obtain ⟨x, hx⟩ := written
    obtain ⟨c, K, _⟩ := root_capture laws hc hr R.same (mem_of_lookup _ ho)
    have hrow : rowAgrees σ st info w a b params = true := by
      rw [rowAgrees_same he hp ht]
      exact ret.2.2.2.2.2.2.2.2.2.2
    obtain ⟨p, value⟩ := written_present laws wf formed parts hold ho kept at_ L R
      ret.2.2.2.2.2.2.2.2.2.1 hrow K hx
    obtain ⟨_, _, t, _, _, places, root, _⟩ := hx
    obtain ⟨_, _, _, _, _, _, _, initial, _⟩ := rowPlaces_spec places
    rw [root, ho, Option.bind_some, contentValue_eq] at initial
    exact .owned (owned_of_some initial) (owned_of_some (K.after.trans value))
  · exact unwritten_stay laws hc hr R (mem_of_lookup _ ho) visible written

end Kernel.DescribeProof.Headers
