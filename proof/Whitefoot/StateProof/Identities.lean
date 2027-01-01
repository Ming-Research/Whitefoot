module

public import Whitefoot.HeaderIdentities
public import Whitefoot.CoverCheck
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Selections

/-!
# The identities of loop heads: proofs (REF-1, parts L4, L8 and L9)

`HeadIdentitiesKept` follows one step of a run at a time: each act, join,
call and invariant hands on a valuation that keeps the values before it
(`KeepsInputs`). `HeadDescriptionSelects` takes the one target a covered
head's summary selects (`summaryAgreement`), whose place was checked in the
store, and gives the location that describes it the same place.
-/

@[expose] public section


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

private theorem cut_keep (hl : StateLaws σ) {a b : ExchangeOrigin.Cut σ} {acts : List (Act σ)}
    (run : ActsTaken.At a acts b) :
    a.st.WellFormed = true → a.st.actsFormed acts = true →
    ∀ w, b.admits w → ∃ v, a.admits v ∧ KeepsInputs a.st v w := by
  induction acts generalizing a with
  | nil =>
    cases run.empty
    exact fun _ _ w hw => ⟨w, hw, keeps_refl _ w⟩
  | cons act acts ih =>
    intro hw hf w ho
    obtain ⟨op, mid, rfl, step, tail⟩ := run.uncons
    obtain ⟨_, advance, empty⟩ := step.head
    cases empty
    simp only [State.actsFormed, Bool.and_eq_true] at hf
    obtain ⟨hs, hw'⟩ := perform_ok hl hw hf.1
    obtain ⟨u, hu, hk⟩ := ih tail (by rw [advance.state]; exact hw') (by rw [advance.state]; exact hf.2) w ho
    rw [advance.state] at hk
    obtain ⟨v, batch, hv, _, hfresh, _, hout⟩ := step.from_one hu
    refine ⟨v, hv, fun n hn => ?_⟩
    have h1 := hout.1 n hn
    rw [evalAll_supply v a.st batch hfresh] at h1
    exact h1.trans (keeps_down hw hw' hs hk n hn)

theorem edge_keep (hl : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a a' : ArrivalAt σ}
    {prior out : SValuation → Prop} (h : ActsTaken.Edge σ st acts a a' prior out) :
    st.WellFormed = true → st.actsFormed acts = true → ∀ w, out w → ∃ v, prior v ∧ KeepsInputs st v w :=
  cut_keep hl h

/-- A valuation the acts of an edge leave came from one that has the same
values in the state before them. -/
theorem acts_keep (hl : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a a' : ArrivalAt σ}
    {prior out : SValuation → Prop} (h : ActsTaken σ st acts a a' prior out) :
    st.WellFormed = true → st.actsFormed acts = true → ∀ w, out w → ∃ v, prior v ∧ KeepsInputs st v w := by
  exact edge_keep hl h.edge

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
  intro C P σ _ _ c derives good q a inputs hl hf hrun
  have pack : ∀ {p : P} {b : ArrivalAt σ} {prior : SValuation → Prop} {s : State σ} {v w : SValuation},
      SymRun σ c derives good p b prior → prior v → ComesFrom σ c derives q p s → KeepsInputs s v w →
      ∃ p b prior s v, SymRun σ c derives good p b prior ∧ prior v ∧ ComesFrom σ c derives q p s ∧
        KeepsInputs s v w ∧ ∀ heads rest, identityVal heads s w rest = identityVal heads s v rest :=
    fun h1 h2 h3 h4 => ⟨_, _, _, _, _, h1, h2, h3, h4, identityVal_keeps h4⟩
  have formed : ∀ {p : P} {b : ArrivalAt σ} {prior : SValuation → Prop} {st : State σ},
      SymRun σ c derives good p b prior → stateAt c derives p = some st → st.WellFormed = true := by
    intro p b prior st h hst
    obtain ⟨st', hs, hw⟩ := hf.state p b prior h
    rw [hst] at hs
    cases hs
    exact hw
  cases hrun with
  | entry _ sig _ hinto => exact Or.inl ⟨sig, hinto⟩
  | step p _ acts st b _ prior _ hinto hst hr hacts =>
    refine Or.inr fun w hw => ?_
    obtain ⟨v, hv, hk⟩ := edge_keep hl hacts (formed hr hst) (hf.step _ _ _ _ hinto hst) w hw
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_singleton.2 rfl) hst) hk
  | join _ j fork ins i p acts st b b' prior out hinto hi hst hr hacts =>
    refine Or.inr fun w hw => ?_
    obtain ⟨u, hu, _, rfl⟩ := hw
    have hm := List.mem_of_getElem? hi
    obtain ⟨h1, h2⟩ := hf.join _ _ _ _ _ _ _ hinto hm hst
    obtain ⟨hs, hw'⟩ := acts_ok hl acts st (formed hr hst) h1
    obtain ⟨v, hv, hk⟩ := edge_keep hl hacts (formed hr hst) h1 u hu
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_map_of_mem (f := Prod.fst) hm) hst)
      (keeps_trans hk (keeps_down (formed hr hst) hw' hs (keeps_atJoin h2 u b' i)))
  | headerEnter _ p acts h st b _ prior out hinto hst hr hacts =>
    refine Or.inr fun w hw => ?_
    obtain ⟨u, hu, _, hk', _⟩ := hw
    have h1 := hf.header _ _ _ _ _ hinto hst
    obtain ⟨hs, hw'⟩ := acts_ok hl acts st (formed hr hst) h1
    obtain ⟨v, hv, hk⟩ := edge_keep hl hacts (formed hr hst) h1 u hu
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_singleton.2 rfl) hst)
      (keeps_trans hk (keeps_down (formed hr hst) hw' hs hk'))
  | headerNext _ p e acts eacts h st est prev b _ last prior out hinto _ hest _ hprev _ _ _ _ _ _ _ hsum =>
    refine Or.inr fun w hw => ?_
    obtain ⟨v, hv, hcov, hk, _⟩ := hw
    obtain ⟨_, u, hu, _, hkeep⟩ := hsum v hv hcov
    exact pack hprev hu (.again e eacts h est hinto hest) (keeps_trans hkeep hk)
  | continuation _ p before after info st b a1 a2 _ prior args out params result hinto hst hr hb _ _ _ _ hafter =>
    refine Or.inr fun w hw => ?_
    obtain ⟨h1, h2, h3⟩ := hf.call _ _ _ _ _ _ hinto hst
    obtain ⟨hs, hw'⟩ := acts_ok hl before st (formed hr hst) h1
    have hc := (transfersExtend σ (fun _ _ => false) hl).2.2.2.2.1 (st.applyAll before) info hw' h2
    obtain ⟨w1, ⟨⟨v1, hv1, _, hk1⟩, _, _⟩, hk2⟩ := edge_keep hl hafter hc.2 h3 w hw
    obtain ⟨v, hv, hk⟩ := edge_keep hl hb (formed hr hst) h1 v1 hv1
    exact pack hr hv (.edge p st (by rw [hinto]; exact List.mem_singleton.2 rfl) hst)
      (keeps_trans hk (keeps_down (formed hr hst) hw' hs (keeps_trans hk1 (keeps_down hw' hc.2 hc.1.1.1 hk2))))
  | invariant _ p acts inv site st b _ prior out hinto hst hr hacts =>
    refine Or.inr fun w hw => ?_
    obtain ⟨u, hu, _, hk'⟩ := hw
    have h1 := hf.invariant _ _ _ _ _ _ hinto hst
    obtain ⟨hs, hw'⟩ := acts_ok hl acts st (formed hr hst) h1
    obtain ⟨v, hv, hk⟩ := edge_keep hl hacts (formed hr hst) h1 u hu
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

/-! ## The target a head's summary selects -/

theorem selected_target {st : State σ} {h : HeaderInfo} {w : SValuation} {a : ArrivalAt σ}
    (hs : SummaryHolds σ st h w a) {r : String} {ls : List HeaderLoc} (hp : (r, ls) ∈ h.summaries) {p : Place}
    (hpl : a.place r = some p) (hlive : σ.refValid a.history p.root = true) :
    ∃ x t ty, a.store.get? p = some x ∧
      t ∈ (headerSummaries st h).targetsOf (headerSummaries st h).nodes.length (h.summaryName r) ∧
      targetAt σ (headerSummaries st h) w a.store t x ty = true ∧
      ((headerSummaries st h).targetsOf (headerSummaries st h).nodes.length (h.summaryName r)).filter
        (RefTarget.selected w (evalAll σ w (headerSummaries st h))) = [t] ∧
      (∃ key, t.choice = some key ∧ contentIn (evalAll σ w (headerSummaries st h)) key = some x) ∧
      (t.path.subscripts.all fun y =>
        match contentIn (evalAll σ w (headerSummaries st h)) y with
        | some (.owned (.int 64 false z)) => typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false)
        | _ => false) = true ∧
      ∃ refTy, (headerSummaries st h).tyOf (h.summaryName r) = some refTy ∧ σ.referent refTy = some ty ∧
        (t.capture = .plain → sameHeld (some x)
          (nodeContent σ w (evalAll σ w (headerSummaries st h)) (headerSummaries st h).tyOf
            ⟨h.summaryName r, .val (.ref [t]), refTy⟩) = true) := by
  unfold SummaryHolds summaryAgreement at hs
  have h1 := List.all_eq_true.1 hs (r, ls) hp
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
      (h.summaryName r)).filter (RefTarget.selected w (evalAll σ w (headerSummaries st h))) = sel at h1 hmem ⊢
  rcases sel with _ | ⟨t, _ | ⟨t', rest⟩⟩
  · simp [hpl, hst, hty, hrf, hsame, hlive] at h1
  · cases hch : t.choice with
    | none => simp [hpl, hst, hty, hrf, hsame, hlive, hch] at h1
    | some key =>
    cases hsv : contentIn (evalAll σ w (headerSummaries st h)) key with
    | none => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv] at h1
    | some saved =>
    cases hsx : saved.same x with
    | false => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hsx] at h1
    | true =>
    obtain rfl := Held.same_eq hsx
    refine ⟨saved, t, ty, rfl, hmem t List.mem_cons_self, ?_, rfl, ⟨key, hch, hsv⟩, ?_,
      refTy, rfl, hrf, ?_⟩ <;>
      simp only [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hsx, Bool.not_true,
        Bool.false_eq_true, ite_false] at h1
    · split at h1
      · contradiction
      · split at h1
        · contradiction
        · next ok => simpa only [Bool.not_eq_true, Bool.not_eq_false'] using! ok
    · split at h1
      · contradiction
      · next ok => simpa only [Bool.not_eq_true, Bool.not_eq_false'] using! ok
    · intro plain
      simp only [plain, bne_self_eq_false, Bool.false_eq_true, ite_false] at h1
      split at h1
      · contradiction
      · split at h1
        · contradiction
        · exact h1
  · simp [hpl, hst, hty, hrf, hsame, hlive] at h1

theorem summary_target {st : State σ} {h : HeaderInfo} {w : SValuation} {a : ArrivalAt σ}
    (hs : SummaryHolds σ st h w a) {r : String} {ls : List HeaderLoc} (hp : (r, ls) ∈ h.summaries) {p : Place}
    (hpl : a.place r = some p) (hlive : σ.refValid a.history p.root = true) :
    ∃ x t ty, a.store.get? p = some x ∧
      t ∈ (headerSummaries st h).targetsOf (headerSummaries st h).nodes.length (h.summaryName r) ∧
      targetAt σ (headerSummaries st h) w a.store t x ty = true := by
  obtain ⟨x, t, ty, hx, ht, hat, _⟩ := selected_target hs hp hpl hlive
  exact ⟨x, t, ty, hx, ht, hat⟩

/-- The location that describes the selected target holds what the variable
holds. -/
theorem target_held [DecidableEq T] {tc : TypeCells T} {heads : Nat → Option String}
    {st : State σ} {v : SValuation} {a : ArrivalAt σ} {act : ActId} {t : RefTarget} {l : Loc T} {x : Held}
    {ty : σ.Ty} (rest : Valuation)
    (hd : DescribesTarget tc heads st v a.store act t l) (hat : targetAt σ st v a.store t x ty = true) :
    ∃ ts, x.targets = some ts ∧ locHolds tc (identityVal heads st v rest) a.store act l ts x.base = true := by
  obtain ⟨p, ver, baseTy, hp, hver, _, hty, hsrc⟩ :=
    sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st) hat (fun _ _ => rfl)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  obtain ⟨rp, rfl, hplain, hpre, hbase⟩ := hd
  have hfollow : Kernel.Follows (evalAll σ v st) (identityVal heads st v rest)
      ((rp.steps.flatMap StepR.syms).zip t.path.subscripts) := fun e he z hz => identityVal_of (hpre e he) v rest hz
  cases x with
  | owned w => exact hsrc.elim
  | ref q ks =>
    rcases hsrc with ⟨_, _, parent, hpar, hsel⟩ | ⟨hsaved, _⟩ | ⟨_, hn, _⟩ | ⟨par, below, _, _, hcap, _⟩
    · have hparent : (match st.projectionOf t.root with
          | none => some (.ref p)
          | some c => contentIn (evalAll σ v st) c) = some parent := by
        unfold parentIn at hpar
        cases hj : st.projectionOf t.root with
        | none =>
          rw [hj] at hpar
          exact hpar
        | some c =>
          rw [hj] at hpar
          exact hpar
      obtain ⟨hc, hb⟩ := hbase _ hfollow q ⟨p, ver, baseTy, parent, hp, hver, hty, hparent, Or.inr hsel⟩
      refine ⟨[q], rfl, ?_⟩
      unfold locHolds locSelects
      dsimp only
      rw [hc, hb]
      simp [Sel.matchesCapture, Held.base]
    · rw [hplain] at hsaved
      cases hsaved
    · exact absurd hplain hn
    · rw [hplain] at hcap
      cases hcap
  | range b es ks =>
    obtain ⟨hrun, _⟩ := hsrc
    rw [hplain] at hrun
    cases hrun

/-- What a valid variable holds is described by a location of the variable
that describes the target its summary selects. -/
theorem headDescriptionSelects : HeadDescriptionSelects := by
  intro σ T _ tc heads entering input h a prior w rest act ls g hfrom hls hpl hlive hsame
  obtain ⟨v, _, _, _, hsum, _⟩ := hfrom
  obtain ⟨x, t, ty, hx, ht, hat⟩ := summary_target hsum.1 hls hpl hlive
  obtain ⟨l, hl, hd⟩ := hsame t ht
  obtain ⟨ds, hds, hh⟩ := target_held (tc := tc) rest hd hat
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
