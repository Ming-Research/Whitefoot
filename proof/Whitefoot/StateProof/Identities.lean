import Whitefoot.HeaderIdentities
import Whitefoot.CoverCheck
import Whitefoot.StateProof.Extend
import Whitefoot.StateProof.Selections

/-!
# The identities of loop heads: proofs (REF-1, parts L4, L8 and L9)

`HeadIdentitiesKept` follows one step of a run at a time: each act, join,
call and invariant hands on a valuation that keeps the values before it
(`KeepsInputs`). `HeadDescriptionSelects` takes the one target a covered
head's summary selects (`summaryAgreement`), whose place and selector were
checked in the store, and walks the location that describes it to the same
place.
-/

namespace Kernel.StateProof.Identities

variable {σ : StateSetting} {T : Type}

/-! ## Values kept along a run -/

theorem keeps_refl (st : State σ) (v : SValuation) : KeepsInputs st v v := fun _ _ => rfl

theorem keeps_trans {st : State σ} {u v w : SValuation} (h : KeepsInputs st u v) (h' : KeepsInputs st v w) :
    KeepsInputs st u w := fun n hn => (h n hn).trans (h' n hn)

/-- Values kept in a larger state are kept in a smaller one. -/
theorem keeps_down {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {v w : SValuation} (h : KeepsInputs st' v w) :
    KeepsInputs st v w := fun n hn =>
  (content_sub v hw hw' hsub n hn).symm.trans ((h n (hsub n hn)).trans (content_sub w hw hw' hsub n hn))

theorem perform_ok (hl : StateLaws σ) {st : State σ} {act : Act σ} (hw : st.WellFormed = true)
    (hf : act.formedIn st = true) :
    (∀ n ∈ st.nodes, n ∈ (st.perform act).nodes) ∧ (st.perform act).WellFormed = true := by
  have h := (transfersExtend σ (fun _ _ => false) hl).2.1 st act hw hf
  exact ⟨h.1.1.1, h.2⟩

theorem acts_ok (hl : StateLaws σ) : ∀ (acts : List (Act σ)) (st : State σ), st.WellFormed = true →
    st.actsFormed acts = true → (∀ n ∈ st.nodes, n ∈ (st.applyAll acts).nodes) ∧ (st.applyAll acts).WellFormed = true
  | [], _, hw, _ => ⟨fun _ h => h, hw⟩
  | act :: acts, st, hw, hf => by
    simp only [State.actsFormed, Bool.and_eq_true] at hf
    obtain ⟨hs, hw'⟩ := perform_ok hl hw hf.1
    obtain ⟨hs2, hw2⟩ := acts_ok hl acts (st.perform act) hw' hf.2
    exact ⟨fun n hn => hs2 n (hs n hn), hw2⟩

/-- A valuation the acts of an edge leave came from one that has the same
values in the state before them. -/
theorem acts_keep (hl : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a a' : ArrivalAt σ}
    {prior out : SValuation → Prop} (h : ActsTaken σ st acts a a' prior out) :
    st.WellFormed = true → st.actsFormed acts = true → ∀ w, out w → ∃ v, prior v ∧ KeepsInputs st v w := by
  induction h with
  | nil st a prior => exact fun _ _ w hw => ⟨w, hw, keeps_refl st w⟩
  | cons st act acts a a' a'' prior out _ _ ih =>
    intro hw hf w ho
    simp only [State.actsFormed, Bool.and_eq_true] at hf
    obtain ⟨hs, hw'⟩ := perform_ok hl hw hf.1
    obtain ⟨u, ⟨v, batch, hv, _, hfresh, _, hout⟩, hk⟩ := ih hw' hf.2 w ho
    refine ⟨v, hv, fun n hn => ?_⟩
    have h1 := hout.1 n hn
    rw [evalAll_supply v st batch hfresh] at h1
    exact h1.trans (keeps_down hw hw' hs hk n hn)

theorem keeps_atJoin {st : State σ} {j : String} (hj : st.namesJoin j = false) (v : SValuation) (a : ArrivalAt σ)
    (i : Nat) : KeepsInputs st v (v.atJoin st a j i) := by
  intro n _
  have h1 : evalAll σ (v.atJoin st a j i) st = evalAll σ v st :=
    (foldMemo_retook (v.prepareConstants st a) j (some i) st.tyOf st.nodes (namesJoin_parts hj).2.2).trans
      (evalAll_prepareConstants v st a)
  rw [h1]

/-! ## Reading an identity -/

theorem identityIn_isVal {heads : Nat → Option String} {st : State σ} {i : Sym} {x : String}
    (h : identityIn heads st i = some x) : st.isVal x = true := by
  rcases i with n | ⟨l, g, root, path, e⟩
  · cases h
  · simp only [identityIn] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · next hv =>
            cases h
            exact hv
          · cases h
        · cases h

theorem identityVal_of {heads : Nat → Option String} {st : State σ} {i : Sym} {x : String}
    (h : identityIn heads st i = some x) (v : SValuation) (rest : Valuation) {z : Int}
    (hz : contentIndex (evalAll σ v st) x = some z) : identityVal heads st v rest i = z.toNat := by
  unfold identityVal
  rw [h, Option.bind_some, hz]

theorem identityVal_keeps {s : State σ} {v w : SValuation} (h : KeepsInputs s v w) (heads : Nat → Option String)
    (rest : Valuation) : identityVal heads s w rest = identityVal heads s v rest := by
  funext i
  unfold identityVal
  cases hx : identityIn heads s i with
  | none => rfl
  | some x =>
    obtain ⟨n, hn, rfl, _⟩ := isVal_mem (identityIn_isVal hx)
    have he : contentIndex (evalAll σ w s) n.name = contentIndex (evalAll σ v s) n.name := by
      unfold contentIndex contentValue
      rw [h n hn]
    rw [Option.bind_some, Option.bind_some, he]

theorem headIdentitiesKept : HeadIdentitiesKept := by
  intro C P σ _ _ c derives q a inputs hl hf covered hrun
  have pack : ∀ {p : P} {b : ArrivalAt σ} {prior : SValuation → Prop} {s : State σ} {v w : SValuation},
      SymRun σ c derives p b prior → prior v → ComesFrom σ c derives q p s → KeepsInputs s v w →
      ∃ p b prior s v, SymRun σ c derives p b prior ∧ prior v ∧ ComesFrom σ c derives q p s ∧
        KeepsInputs s v w ∧ ∀ heads rest, identityVal heads s w rest = identityVal heads s v rest :=
    fun h1 h2 h3 h4 => ⟨_, _, _, _, _, h1, h2, h3, h4, identityVal_keeps h4⟩
  have formed : ∀ {p : P} {b : ArrivalAt σ} {prior : SValuation → Prop} {st : State σ},
      SymRun σ c derives p b prior → stateAt c derives p = some st → st.WellFormed = true := by
    intro p b prior st h hst
    obtain ⟨st', hs, hw⟩ := hf.state p b prior h
    rw [hst] at hs
    cases hs
    exact hw
  cases hrun with
  | entry _ sig _ hinto _ => exact Or.inl ⟨sig, hinto⟩
  | step p _ acts st b _ prior _ hinto hst hr hacts =>
    refine Or.inr fun w hw => ?_
    obtain ⟨v, hv, hk⟩ := acts_keep hl hacts (formed hr hst) (hf.step _ _ _ _ hinto hst) w hw
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_singleton.2 rfl) hst) hk
  | join _ j fork ins i p acts st b b' prior out hinto hi hst hr hacts =>
    refine Or.inr fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    have hm := List.mem_of_getElem? hi
    obtain ⟨h1, h2⟩ := hf.join _ _ _ _ _ _ _ hinto hm hst
    obtain ⟨hs, hw'⟩ := acts_ok hl acts st (formed hr hst) h1
    obtain ⟨v, hv, hk⟩ := acts_keep hl hacts (formed hr hst) h1 u hu
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_map_of_mem (f := Prod.fst) hm) hst)
      (keeps_trans hk (keeps_down (formed hr hst) hw' hs (keeps_atJoin h2 u b' i)))
  | headerEnter _ p acts h st b _ prior out hinto hst hr hacts =>
    refine Or.inr fun w hw => ?_
    obtain ⟨u, hu, _, hk', _⟩ := hw
    have h1 := hf.header _ _ _ _ _ hinto hst
    obtain ⟨hs, hw'⟩ := acts_ok hl acts st (formed hr hst) h1
    obtain ⟨v, hv, hk⟩ := acts_keep hl hacts (formed hr hst) h1 u hu
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_singleton.2 rfl) hst)
      (keeps_trans hk (keeps_down (formed hr hst) hw' hs hk'))
  | headerNext _ p e acts eacts h st est prev b _ last prior out hinto _ hest _ hprev _ _ _ _ _ _ _ hsum =>
    refine Or.inr fun w hw => ?_
    obtain ⟨v, hv, hcov, hk, _⟩ := hw
    obtain ⟨u, hu, hcu⟩ := covered _ _ _ _ _ _ _ hinto hest hprev
    exact pack hprev hu (.again e eacts h est hinto hest) (keeps_trans ((hsum v hv hcov).2 u hu hcu) hk)
  | continuation _ p before after info st b a1 a2 _ prior args out params result hinto hst hr hb _ _ _ _ hafter =>
    refine Or.inr fun w hw => ?_
    obtain ⟨h1, h2, h3⟩ := hf.call _ _ _ _ _ _ hinto hst
    obtain ⟨hs, hw'⟩ := acts_ok hl before st (formed hr hst) h1
    have hc := (transfersExtend σ (fun _ _ => false) hl).2.2.2.2.1 (st.applyAll before) info hw' h2
    obtain ⟨w1, ⟨⟨v1, hv1, _, hk1⟩, _, _⟩, hk2⟩ := acts_keep hl hafter hc.2 h3 w hw
    obtain ⟨v, hv, hk⟩ := acts_keep hl hb (formed hr hst) h1 v1 hv1
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_singleton.2 rfl) hst)
      (keeps_trans hk (keeps_down (formed hr hst) hw' hs (keeps_trans hk1 (keeps_down hw' hc.2 hc.1.1.1 hk2))))
  | invariant _ p acts inv site st b _ prior out hinto hst hr hacts =>
    refine Or.inr fun w hw => ?_
    obtain ⟨u, hu, _, hk'⟩ := hw
    have h1 := hf.invariant _ _ _ _ _ _ hinto hst
    obtain ⟨hs, hw'⟩ := acts_ok hl acts st (formed hr hst) h1
    obtain ⟨v, hv, hk⟩ := acts_keep hl hacts (formed hr hst) h1 u hu
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_singleton.2 rfl) hst)
      (keeps_trans hk (keeps_down (formed hr hst) hw' hs hk'))
  | others _ b _ _ hr =>
    refine Or.inr fun w hw => ?_
    obtain ⟨st, hst, _⟩ := hf.state _ _ _ hr
    exact pack hr hw (.other st hst) (keeps_refl st w)

/-! ## A larger state -/

theorem summaryOf_sub {st st' : State σ} (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {name : String} (h : st.summaryOf name ≠ []) :
    st'.summaryOf name = st.summaryOf name := by
  unfold State.summaryOf at h ⊢
  cases hn : st.node? name with
  | none =>
    rw [hn] at h
    exact absurd rfl h
  | some n =>
    have hm : n ∈ st.nodes := List.mem_of_find?_eq_some hn
    have he : n.name = name := by simpa using List.find?_some hn
    rw [← he, node?_of_mem (wf_parts hw').1 (hsub n hm)]

theorem headIdentitiesReadAlike : HeadIdentitiesReadAlike := by
  intro σ st st' v heads rest i hw hw' hsub hknown hsome
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  have hval := identityIn_isVal hx
  obtain ⟨n, hn, hname, sv, hk⟩ := isVal_mem hval
  have hval' : st'.isVal x = true := by
    rw [← hname]
    exact isVal_of_node (wf_parts hw').1 (hsub n hn) hk
  have hsame : identityIn heads st' i = some x := by
    rcases i with k | ⟨l, g, root, path, e⟩
    · cases hx
    · have hroot : ∀ y, root.isRootOf st' y = root.isRootOf st y := by
        intro y
        cases root <;> simp only [SRoot.isRootOf, hknown]
      simp only [identityIn] at hx ⊢
      split at hx
      · cases hx
      · next hkey =>
        rw [ite_eq_right hkey]
        split at hx
        · cases hx
        · next h hh =>
          have hne : st.summaryOf (headSummary h g) ≠ [] := by
            intro he
            rw [he] at hx
            simp at hx
          rw [summaryOf_sub hw' hsub hne]
          simp only [hroot]
          split at hx
          · next y hy =>
            split at hx
            · cases hx
              simp only [hval', ite_true]
            · cases hx
          · cases hx
  refine ⟨hsame.trans hx.symm, ?_⟩
  unfold identityVal
  rw [hsame, hx, Option.bind_some, Option.bind_some]
  have he : contentIndex (evalAll σ v st') x = contentIndex (evalAll σ v st) x := by
    unfold contentIndex contentValue
    rw [← hname, content_sub v hw hw' hsub n hn]
  rw [he]

/-! ## Walking a description -/

section Walk

variable {tc : TypeCells T} {val : Valuation} {s : Store} {act : ActId} {root : SRoot}
  {pre : List (StepR T)} {x : StepR T} {q : Place}

theorem concretize_snoc : concretize tc val s act ⟨root, pre ++ [x]⟩ =
    (concretize tc val s act ⟨root, pre⟩).bind fun sel => selStep tc val s sel x := by
  unfold concretize
  dsimp only
  rw [List.foldl_append]
  rfl

theorem take_snoc_lt {n : Nat} (h : n < pre.length) :
    RPlace.take ⟨root, pre ++ [x]⟩ n = RPlace.take ⟨root, pre⟩ n := by
  unfold RPlace.take
  dsimp only
  rw [List.take_append_of_le_length (Nat.le_of_lt h)]

theorem take_snoc_last : RPlace.take ⟨root, pre ++ [x]⟩ pre.length = ⟨root, pre⟩ := by
  unfold RPlace.take
  dsimp only
  rw [List.take_left]

theorem bounded_snoc (hc : concretize tc val s act ⟨root, pre⟩ = some (.one q))
    (h : boundedIn (fun k => k.holds tc val s act) ⟨root, pre⟩ = true)
    (hx : (Sel.one q).stepBound tc val s x = true) :
    boundedIn (fun k => k.holds tc val s act) ⟨root, pre ++ [x]⟩ = true := by
  unfold boundedIn at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro n hn
  have hn' : n < pre.length + 1 := by simpa using hn
  dsimp only at h ⊢
  by_cases hlt : n < pre.length
  · have h1 := h n (List.mem_range.2 hlt)
    rw [List.getElem?_append_left hlt, take_snoc_lt hlt]
    exact h1
  · obtain rfl : n = pre.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, take_snoc_last]
    cases x with
    | index t i =>
      simp only [Sel.stepBound, Sel.len?] at hx
      simp only [List.getElem?_cons_zero, Query.holds, lenOf, hc]
      cases hw : wordAt s q Layout.len with
      | none => simp [hw] at hx
      | some k => simpa [hw] using hx
    | segment t i =>
      simp only [Sel.stepBound, Sel.len?] at hx
      simp only [List.getElem?_cons_zero, Query.holds, lenOf, hc]
      cases hw : wordAt s q Layout.len with
      | none => simp [hw] at hx
      | some k => simpa [hw] using hx
    | range t lo hi =>
      simp only [Sel.stepBound, Sel.len?] at hx
      simp only [List.getElem?_cons_zero, Query.holds, lenOf, hc]
      cases hw : wordAt s q Layout.len with
      | none => simp [hw] at hx
      | some k => simpa [hw] using hx
    | page t i =>
      simp only [Sel.stepBound] at hx
      simp only [List.getElem?_cons_zero, Query.holds, hc, Option.any_some, hx]
    | _ => rfl

theorem shaped_snoc (hc : concretize tc val s act ⟨root, pre⟩ = some (.one q))
    (h : shapedAlong tc val s act ⟨root, pre⟩ = true) (hx : (Sel.one q).stepShaped tc val s x = true) :
    shapedAlong tc val s act ⟨root, pre ++ [x]⟩ = true := by
  unfold shapedAlong at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro n hn
  have hn' : n < pre.length + 1 := by simpa using hn
  dsimp only at h ⊢
  by_cases hlt : n < pre.length
  · have h1 := h n (List.mem_range.2 hlt)
    rw [List.getElem?_append_left hlt, take_snoc_lt hlt]
    exact h1
  · obtain rfl : n = pre.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, take_snoc_last]
    simp only [List.getElem?_cons_zero, hc, Option.all_some, hx]

/-- A location whose storage is one place, and whose last step selects there
within its bounds, holds what the step selects. -/
theorem holds_snoc (hc : concretize tc val s act ⟨root, pre⟩ = some (.one q))
    (hb : (Loc.path ⟨root, pre⟩ : Loc T).boundedAt tc val s act = true) {walk : Sel}
    (hs : selStep tc val s (.one q) x = some walk) (h1 : (Sel.one q).stepBound tc val s x = true)
    (h2 : (Sel.one q).stepShaped tc val s x = true) {ts : List Place} {base : Option Place}
    (hm : walk.matchesCapture (pre ++ [x]) ts base = true) :
    locHolds tc val s act (.path ⟨root, pre ++ [x]⟩) ts base = true := by
  unfold Loc.boundedAt at hb
  rw [Bool.and_eq_true] at hb
  unfold locHolds locSelects Loc.boundedAt
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨?_, bounded_snoc hc hb.1 h1, shaped_snoc hc hb.2 h2⟩
  dsimp only
  rw [concretize_snoc, hc, Option.bind_some, hs]
  exact hm

end Walk

theorem descriptor_len {s : Store} {b : Place} {n hd c : Nat} (h : descriptor s b = some (n, hd, c)) :
    wordAt s b Layout.len = some n := by
  unfold descriptor at h
  cases h1 : wordAt s b Layout.len <;> cases h2 : wordAt s b Layout.head <;>
    cases h3 : wordAt s b Layout.cap <;> simp_all

theorem slotPlaces_prefix (sub : Subscript) (q : Place) (head cap lo : Nat) {hi hi' : Nat} (h : hi ≤ hi') :
    slotPlaces sub q head cap (offsets lo hi) <+: slotPlaces sub q head cap (offsets lo hi') := by
  obtain ⟨d, hd⟩ := Nat.le.dest (show hi - lo ≤ hi' - lo by omega)
  unfold slotPlaces offsets
  rw [← hd, List.range_add, List.map_append, List.map_append]
  exact List.prefix_append _ _

/-! ## What a selector was checked to select -/

section Selector

variable {U : Type} {tc : TypeCells U} {s : Store} {b : Place} {ty : U} {get : String → Option Held} {held : Held}

theorem sym_one : ((1 : Sym) = 0) = False := eq_false (by decide)

theorem guard_true [Decidable True] : (guard True : Option Unit) = some () := ite_eq_left trivial

theorem guard_false [Decidable False] : (guard False : Option Unit) = none := ite_eq_right id

/-- What an operand of a selector gives, as `selectionAt` reads it. -/
theorem offset_some {x : String} {k : Nat} (h : (match get x with
      | some (.owned (.int _ _ z)) => (guard (0 ≤ z) : Option Unit).bind fun _ => some z.toNat
      | _ => none) = some k) : ∃ b1 s1 z, get x = some (.owned (.int b1 s1 z)) ∧ k = z.toNat := by
  split at h
  · next b1 s1 z hx =>
    refine ⟨b1, s1, z, hx, ?_⟩
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h
    exact (Option.some.inj h2).symm
  · cases h

theorem guard_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

theorem selectionAt_interval {mode : RangeMode} {lo hi : String}
    (h : selectionAt tc s b ty get (.interval mode lo hi none) = some held) :
    ∃ b1 s1 z1 b2 s2 z2 n hd c, get lo = some (.owned (.int b1 s1 z1)) ∧ get hi = some (.owned (.int b2 s2 z2)) ∧
      descriptor s b = some (n, hd, c) ∧ z1.toNat ≤ z2.toNat ∧ z2.toNat ≤ n ∧
      held = .range b (slotPlaces (tc.subscript ty) b hd c (offsets z1.toNat z2.toNat)) [] := by
  unfold selectionAt at h
  dsimp only [bind, pure] at h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨n, hd, c⟩, hdesc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, he, h⟩ := Option.bind_eq_some_iff.1 h
  cases he
  dsimp only at h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := guard_some hg
  obtain ⟨sel, hsel, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b1, s1, z1, hz1, rfl⟩ := offset_some hl
  obtain ⟨b2, s2, z2, hz2, rfl⟩ := offset_some hk
  simp only [selStep, hdesc, Option.map_some] at hsel
  obtain rfl := Option.some.inj hsel
  refine ⟨b1, s1, z1, b2, s2, z2, n, hd, c, hz1, hz2, hdesc, h1, h2, ?_⟩
  exact (Option.some.inj h).symm

theorem selectionAt_segment {k : String} (h : selectionAt tc s b ty get (.segment k) = some held) :
    ∃ b1 s1 z es, get k = some (.owned (.int b1 s1 z)) ∧
      selStep tc (fun _ => z.toNat) s (.one b) (.segment ty 0) = some (.elems b es) ∧ held = .range b es [] := by
  unfold selectionAt at h
  dsimp only [bind, pure] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨sel, hsel, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b1, s1, z, hz, rfl⟩ := offset_some hi
  have hform : ∃ es, sel = .elems b es := by
    have hs := hsel
    simp only [selStep] at hs
    split at hs
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hs
      exact ⟨_, rfl⟩
    · cases hs
  obtain ⟨es, rfl⟩ := hform
  exact ⟨b1, s1, z, es, hz, hsel, (Option.some.inj h).symm⟩

theorem selectionAt_all (h : selectionAt tc s b ty get .all = some held) :
    ∃ n hd c, descriptor s b = some (n, hd, c) ∧
      held = .range b (slotPlaces (tc.subscript ty) b hd c (offsets 0 c)) [] := by
  unfold selectionAt at h
  dsimp only at h
  by_cases hg : tc.segmented ty = true
  · rcases hd : descriptor s b with _ | ⟨n, hd', c⟩
    · simp [guard_true, hg, hd, selStep] at h
    · simp [guard_true, hg, hd, selStep] at h
      exact ⟨n, hd', c, rfl, h.symm⟩
  · simp [guard_false, hg] at h

theorem savedPage_parts {index : Option Int} (h : savedPage tc ty s b index held = true) :
    ∃ z es ks n hd c, index = some z ∧ held = .range b es ks ∧ descriptor s b = some (n, hd, c) ∧
      0 < es.length ∧ es.length ≤ tc.pageSize ty ∧ z.toNat * tc.pageSize ty + es.length ≤ n ∧ n ≤ c ∧
      es = slotPlaces (tc.subscript ty) b hd c
        (offsets (z.toNat * tc.pageSize ty) (z.toNat * tc.pageSize ty + es.length)) := by
  unfold savedPage at h
  dsimp only [Id.run, pure, bind] at h
  cases index with
  | none => simp at h
  | some z =>
    cases held with
    | owned w => simp at h
    | ref p ks => simp at h
    | range b' es ks =>
      rcases hd : descriptor s b with _ | ⟨n, hd', c⟩
      · simp [hd] at h
      · simp only [hd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, _, h1, h2, h3, h4⟩, h5⟩ := h
        exact ⟨z, es, ks, n, hd', c, rfl, rfl, rfl, h1, h2, h3, h4, h5⟩

end Selector

/-! ## The target a head's summary selects -/

theorem summary_target {st : State σ} {h : HeaderInfo} {w : SValuation} {a : ArrivalAt σ}
    (hs : SummaryHolds σ st h w a) {r : String} {ts : List RefTarget} (hp : (r, ts) ∈ h.summaries) {p : Place}
    (hpl : a.place r = some p) (hlive : σ.refValid a.history p.root = true) :
    ∃ x t ty, a.store.get? p = some x ∧
      t ∈ (headerSummaries st h).targetsOf (headerSummaries st h).nodes.length (h.summaryName r) ∧
      targetAt σ (headerSummaries st h) w a.store t x ty = true ∧
      (t.capture.isRun = true → summaryRange σ (headerSummaries st h) w a t x = true) := by
  unfold SummaryHolds summaryAgreement at hs
  have h1 := List.all_eq_true.1 hs (r, ts) hp
  dsimp only [Id.run, pure, bind] at h1
  cases hst : a.store.get? p with
  | none => simp [hpl, hst] at h1
  | some x =>
  cases hty : (headerSummaries st h).tyOf (h.summaryName r) with
  | none => simp [hpl, hst, hty] at h1
  | some refTy =>
  cases hrf : σ.referent refTy with
  | none => simp [hpl, hst, hty, hrf] at h1
  | some ty =>
  cases hsame : sameHeld (some x) (contentIn (evalAll σ w (headerSummaries st h)) (h.summaryName r)) with
  | false => simp [hpl, hst, hty, hrf, hsame] at h1
  | true =>
  have hmem : ∀ t ∈ ((headerSummaries st h).targetsOf (headerSummaries st h).nodes.length
      (h.summaryName r)).filter (RefTarget.selected w (evalAll σ w (headerSummaries st h))),
      t ∈ (headerSummaries st h).targetsOf (headerSummaries st h).nodes.length (h.summaryName r) :=
    fun t ht => (List.mem_filter.1 ht).1
  generalize ((headerSummaries st h).targetsOf (headerSummaries st h).nodes.length
      (h.summaryName r)).filter (RefTarget.selected w (evalAll σ w (headerSummaries st h))) = sel at h1 hmem
  rcases sel with _ | ⟨t, _ | ⟨t', rest⟩⟩
  · simp [hpl, hst, hty, hrf, hsame, hlive] at h1
  · cases hch : t.choice with
    | none => simp [hpl, hst, hty, hrf, hsame, hlive, hch] at h1
    | some key =>
    cases hsv : contentIn (evalAll σ w (headerSummaries st h)) key with
    | none => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv] at h1
    | some saved =>
    cases hen : h.enabled st w r ts key with
    | false => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hen] at h1
    | true =>
    cases hsx : saved.same x with
    | false => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hen, hsx] at h1
    | true =>
    obtain rfl := Held.same_eq hsx
    refine ⟨saved, t, ty, rfl, hmem t List.mem_cons_self, ?_, ?_⟩
    · cases hat : targetAt σ (headerSummaries st h) w a.store t saved ty with
      | true => rfl
      | false =>
        simp only [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hen, hsx, hat, Bool.not_true, Bool.not_false,
          Bool.or_false, Bool.false_eq_true, ite_false, ite_true] at h1
        split at h1 <;> cases h1
    · intro hcap
      cases hat : targetAt σ (headerSummaries st h) w a.store t saved ty with
      | false =>
        simp only [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hen, hsx, hat, Bool.not_true, Bool.not_false,
          Bool.or_false, Bool.false_eq_true, ite_false, ite_true] at h1
        split at h1 <;> cases h1
      | true =>
        simp only [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hen, hsx, hat, hcap, Bool.not_true,
          Bool.or_false, Bool.false_eq_true, ite_false, ite_true] at h1
        split at h1
        · cases h1
        · exact h1
  · simp [hpl, hst, hty, hrf, hsame, hlive] at h1

theorem summaryRange_parts {st : State σ} {v : SValuation} {a : ArrivalAt σ} {t : RefTarget} {saved : Held}
    {tc' : TypeCells σ.Ty} (htc : σ.rangeCells = some tc') (h : summaryRange σ st v a t saved = true)
    (hc : ∀ m, t.capture ≠ .formal m) :
    ∃ ty b, st.versionType t.root t.path = some ty ∧
      ((∃ k, t.capture = .page k ∧ savedPage tc' ty a.store b (contentIndex (evalAll σ v st) k) saved = true) ∨
        (∀ k, t.capture ≠ .page k) ∧
          selectionAt tc' a.store b ty (contentIn (evalAll σ v st)) t.capture = some saved) := by
  unfold summaryRange at h
  dsimp only [Id.run, pure, bind] at h
  rw [htc] at h
  generalize (if t.path.isEmpty = true then v.place t.root else placeAtPath σ st v t.root t.path) = base at h
  cases hty : st.versionType t.root t.path with
  | none =>
    rw [hty] at h
    cases hcap : t.capture <;> first | exact absurd hcap (hc _) | (rw [hcap] at h; simp at h)
  | some ty =>
    rw [hty] at h
    cases base with
    | none => cases hcap : t.capture <;> first | exact absurd hcap (hc _) | (rw [hcap] at h; simp at h)
    | some b =>
      refine ⟨ty, b, rfl, ?_⟩
      cases hcap : t.capture with
      | formal m => exact absurd hcap (hc m)
      | page k =>
        rw [hcap] at h
        exact Or.inl ⟨k, rfl, h⟩
      | _ =>
        rw [hcap] at h
        exact Or.inr ⟨fun k hk => (nomatch hk), sameHeld_eq h⟩

/-- The location that describes the selected target holds what the variable
holds. -/
theorem target_held [DecidableEq T] {tc' : TypeCells σ.Ty} {tc : TypeCells T} {heads : Nat → Option String}
    {st : State σ} {v : SValuation} {a : ArrivalAt σ} {act : ActId} {t : RefTarget} {l : Loc T} {x : Held}
    {ty : σ.Ty} (rest : Valuation) (htc : σ.rangeCells = some tc')
    (hd : DescribesTarget tc' tc heads st v a.store act t l) (hat : targetAt σ st v a.store t x ty = true)
    (hr : t.capture.isRun = true → summaryRange σ st v a t x = true) :
    ∃ ts, x.targets = some ts ∧ locHolds tc (identityVal heads st v rest) a.store act l ts x.base = true := by
  obtain ⟨p, ver, baseTy, hp, hver, hv, hty, hsrc⟩ :=
    sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st) hat (fun _ _ => rfl)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  obtain ⟨root, pre, last, rfl, hform, helem, hpre, hbase, hlast⟩ := hd
  have hfollow : Kernel.Follows (evalAll σ v st) (identityVal heads st v rest)
      ((pre.flatMap StepR.syms).zip t.path.subscripts) := fun e he z hz => identityVal_of (hpre e he) v rest hz
  have parentEq : ∀ {parent}, parentIn (evalAll σ v st) (st.projectionOf t.root) p = some parent →
      (match st.projectionOf t.root with
        | none => some (.ref p)
        | some c => contentIn (evalAll σ v st) c) = some parent := by
    intro parent h
    unfold parentIn at h
    cases hj : st.projectionOf t.root with
    | none =>
      rw [hj] at h
      exact h
    | some c =>
      rw [hj] at h
      exact h
  cases x with
  | owned w => exact hsrc.elim
  | ref q ks =>
    rcases hsrc with ⟨hcap, ⟨ty', hpt, _⟩, parent, hpar, hsel⟩ | ⟨par, below, _, _, _, _, hcap, _⟩
    case inr => exact absurd hcap (helem par below)
    have hs : t.StoredAt st v a.store q := ⟨p, ver, baseTy, parent, hp, hver, hty, parentEq hpar, Or.inr hsel⟩
    obtain ⟨hc, hb⟩ := hbase _ hfollow q hs
    have hvt : st.versionType t.root t.path = some ty' := by
      unfold State.versionType
      rw [hver, Option.bind_some]
      unfold State.isVer at hv
      unfold State.tyOf at hty
      cases hnode : st.node? ver with
      | none => simp [hnode] at hty
      | some n =>
        obtain ⟨name, kind, nty⟩ := n
        cases kind with
        | val _ => simp [hnode] at hv
        | ver _ =>
          have he : nty = baseTy := by simpa [hnode] using hty
          rw [he]
          exact hpt
    have hl := hlast q ty' hs hvt
    rw [hcap] at hl
    have hl' : last = [] := hl
    subst hl'
    rw [List.append_nil]
    refine ⟨[q], rfl, ?_⟩
    unfold locHolds locSelects
    dsimp only
    rw [hc, hb]
    simp [Sel.matchesCapture, Held.base]
  | range b es ks =>
    obtain ⟨hcap, _, _, parent, hpar, hor, _⟩ := hsrc
    have hs : t.StoredAt st v a.store b := by
      refine ⟨p, ver, baseTy, parent, hp, hver, hty, parentEq hpar, ?_⟩
      rcases hor with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h2
    obtain ⟨hc, hb⟩ := hbase _ hfollow b hs
    refine ⟨es, rfl, ?_⟩
    obtain ⟨ty', b1, hvt, hkind⟩ := summaryRange_parts htc (hr hcap) hform
    have hl := hlast b ty' hs hvt
    have hid : ∀ {i : Sym} {k : String} {z : Int}, identityIn heads st i = some k →
        contentIndex (evalAll σ v st) k = some z → identityVal heads st v rest i = z.toNat :=
      fun h hz => identityVal_of h v rest hz
    have hint : ∀ {k : String} {bits : Nat} {sg : Bool} {z : Int},
        contentIn (evalAll σ v st) k = some (.owned (.int bits sg z)) →
        contentIndex (evalAll σ v st) k = some z := by
      intro k bits sg z h
      unfold contentIndex contentValue
      rw [h]
    rcases hkind with ⟨k, hk, hpage⟩ | ⟨hnp, hsel⟩
    · rw [hk] at hl
      obtain ⟨b', i, rfl, hi, hsub, hsize, hshape⟩ := hl
      obtain ⟨z, es', ks', n, hd, c, hz, he, hdesc, h1, h2, h3, h4, h5⟩ := savedPage_parts hpage
      cases he
      have hv := hid hi hz
      have hlen := descriptor_len hdesc
      have hpos : 0 < tc'.pageSize ty' := Nat.lt_of_lt_of_le h1 h2
      refine holds_snoc hc hb (walk := .elems b (slotPlaces (tc.subscript b') b hd c
        (offsets (z.toNat * tc.pageSize b') (min ((z.toNat + 1) * tc.pageSize b') n)))) ?_ ?_ ?_ ?_
      · simp only [selStep, hdesc, Option.map_some, hv]
      · simp only [Sel.stepBound, Sel.pageBound, hlen, hsize, hv, Option.any_some, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨hpos, ?_⟩
        unfold pageCount
        have hle : z.toNat + 1 ≤ (n + tc'.pageSize ty' - 1) / tc'.pageSize ty' := by
          rw [Nat.le_div_iff_mul_le hpos, Nat.add_mul, Nat.one_mul]
          omega
        exact hle
      · simp only [Sel.stepShaped, hshape, hsize, hpos, decide_true, Bool.and_self]
      · have hmin : z.toNat * tc'.pageSize ty' + es.length ≤ min ((z.toNat + 1) * tc'.pageSize ty') n := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have hpre := slotPlaces_prefix (tc'.subscript ty') b hd c (z.toNat * tc'.pageSize ty') hmin
        rw [← h5] at hpre
        have hne : es.isEmpty = false := by
          cases es with
          | nil => exact absurd h1 (Nat.lt_irrefl 0)
          | cons _ _ => rfl
        have hpre' : es.isPrefixOf (slotPlaces (tc'.subscript ty') b hd c (offsets (z.toNat * tc'.pageSize ty')
            (min ((z.toNat + 1) * tc'.pageSize ty') n))) = true := List.isPrefixOf_iff_prefix.2 hpre
        simp only [Sel.matchesCapture, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.any_some, StepR.isPage, ite_true, Held.base, hsub, hsize, hpre', hne, Bool.not_false,
          Bool.true_and, beq_self_eq_true]
    · cases hcap' : t.capture with
      | plain =>
        rw [hcap'] at hcap
        cases hcap
      | element par below => exact absurd hcap' (helem par below)
      | formal m => exact absurd hcap' (hform m)
      | page k => exact absurd hcap' (hnp k)
      | interval mode lo hi parent =>
        rw [hcap'] at hl hsel
        cases parent with
        | some x => exact hl.elim
        | none =>
        obtain ⟨b', i, j, rfl, hi1, hj1, hsub, hshape⟩ := hl
        obtain ⟨_, _, z1, _, _, z2, n, hd, c, hg1, hg2, hdesc, h1, h2, he⟩ := selectionAt_interval hsel
        cases he
        have hv1 := hid hi1 (hint hg1)
        have hv2 := hid hj1 (hint hg2)
        have hlen := descriptor_len hdesc
        refine holds_snoc hc hb (walk := .elems b (slotPlaces (tc.subscript b') b hd c
          (offsets z1.toNat z2.toNat))) ?_ ?_ ?_ ?_
        · simp only [selStep, hdesc, Option.map_some, hv1, hv2]
        · simp only [Sel.stepBound, Sel.len?, hlen, hv2, Option.any_some, h2, decide_true]
        · simp only [Sel.stepShaped, hshape, hv1, hv2, h1, decide_true, Bool.and_self]
        · simp only [Sel.matchesCapture, List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.any_some, StepR.isPage, Bool.false_eq_true, ite_false, Held.base, hsub, beq_self_eq_true,
            Bool.and_self]
      | segment k =>
        rw [hcap'] at hl hsel
        obtain ⟨b', i, rfl, hi1, hsub, hext, hok⟩ := hl
        obtain ⟨_, _, z, es', hg, hstep, he⟩ := selectionAt_segment hsel
        cases he
        have hv := hid hi1 (hint hg)
        have hf : Kernel.Follows (evalAll σ v st) (identityVal heads st v rest) [(i, k)] := by
          intro e he z hz
          rw [List.mem_singleton] at he
          subst he
          exact hid hi1 hz
        obtain ⟨hb1, hb2⟩ := hok _ hf
        refine holds_snoc hc hb (walk := .elems b es) ?_ hb1 hb2 ?_
        · rw [← hstep]
          simp only [selStep, hv, hsub, hext]
        · simp only [Sel.matchesCapture, List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.any_some, StepR.isPage, Bool.false_eq_true, ite_false, Held.base, beq_self_eq_true,
            Bool.and_self]
      | all =>
        rw [hcap'] at hl hsel
        obtain ⟨b', rfl, hsub, hseg⟩ := hl
        obtain ⟨n, hd, c, hdesc, he⟩ := selectionAt_all hsel
        cases he
        refine holds_snoc hc hb (walk := .elems b (slotPlaces (tc.subscript b') b hd c (offsets 0 c))) ?_ rfl ?_ ?_
        · simp only [selStep, hdesc, Option.map_some]
        · simp only [Sel.stepShaped, hseg]
        · simp only [Sel.matchesCapture, List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.any_some, StepR.isPage, Bool.false_eq_true, ite_false, Held.base, hsub, beq_self_eq_true,
            Bool.and_self]

/-- What a valid variable holds is described by a location of the variable
that describes the target its summary selects. -/
theorem headDescriptionSelects : HeadDescriptionSelects := by
  intro σ T _ tc' tc heads entering input h a prior w rest act ts g htc hfrom hts hpl hlive hsame
  obtain ⟨v, _, _, _, hsum, _⟩ := hfrom
  obtain ⟨x, t, ty, hx, ht, hat, hrange⟩ := summary_target hsum.1 hts hpl hlive
  obtain ⟨l, hl, hd⟩ := hsame t ht
  obtain ⟨ds, hds, hh⟩ := target_held (tc := tc) rest htc hd hat hrange
  have hroot : a.store.root? (.binding act g.name) = some x := by
    unfold Store.get? Place.binding at hx
    dsimp only at hx
    cases hr : a.store.root? (.binding act g.name) with
    | none => simp [hr] at hx
    | some y => simpa [hr] using hx
  refine ⟨?_, fun rt hty => ?_⟩
  · unfold holderSelected
    rw [hroot]
    dsimp only
    rw [hds]
    exact List.any_eq_true.2 ⟨l, hl, hh⟩
  · unfold holderLocated
    rw [hroot]
    dsimp only
    rw [hds]
    exact List.any_eq_true.2 ⟨l, hl, by rw [hh, hty l hl]; rfl⟩

end Kernel.StateProof.Identities
