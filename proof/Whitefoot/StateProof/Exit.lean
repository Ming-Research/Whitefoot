module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.StateProof.ExitView
public import Whitefoot.StateProof.OwedDefined

/-!
# Piece 10 of part L8's proofs: the postconditions at an exit (#903)

`ExitDerivedGivesReturn`, with no premise: where a sound derivation derives
each obligation an exit owes in the state `exitState` gives it, every
written postcondition holds in the frame of the return, and so does each
obligation.

A clause may read the count of a range argument whose elements are no longer
there [REF-4]. Its goal is read in the frame of the return under a history that
has such arguments valid (`CountHistory`), where the derivation is sound
(`DerivesCountedSound`): the count is the argument's, and every other read has
the source it has at the return (`sources_counted`). There the clause means what
it means at the return with its counts in place (`ReadMapProof.contract_holds`).

An unrouted postcondition is derived in the exit's view, which describes the
frame of the return (`ExitView.lean`), so it holds there. A routed one the
exit selects is derived in the view on its route, which describes the frame
of the route's fields wherever the returned value holds the variant; it
holds there, and so in the frame of the return with each field binder read
as its payload field of the result (`RelSubst.holds_subst` of part L7's
`RelSubstitution.lean`), which is the clause `Ensures.atResult` gives. A
routed one the exit does not select holds because the returned value holds
another variant. A clause that holds has each read it owes defined
(`ClauseRoots.clause_defined`), the range prefix of a count included.
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what this piece proves.
-/

@[expose] public section


namespace Kernel
namespace ExitProof

open StateProof

/-! ## What an exit owes -/

theorem owed_go_mem (ex : ExitInfo) (variantOf : Route → Option Nat) :
    ∀ (es : List Ensures) (j k : Nat) (e : Ensures), es[k]? = some e →
      (e.route = none → Obligation.holds .postcondition (j + k) e.body none ∈
          owedAtExit.go (ex := ex) (variantOf := variantOf) j es) ∧
      (∀ rt n, e.route = some rt → variantOf rt = some n → ex.selects (some n) = true →
          Obligation.routed (j + k) n e.body ∈ owedAtExit.go (ex := ex) (variantOf := variantOf) j es)
  | [], j, k, e, h => by simp at h
  | e' :: rest, j, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨fun hr => ?_, fun rt n hr hv hs => ?_⟩
    · simp only [owedAtExit.go, List.mem_append]
      exact Or.inl (by simp [hr])
    · simp only [owedAtExit.go, List.mem_append]
      exact Or.inl (by simp [hr, hv, hs])
  | e' :: rest, j, k + 1, e, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := owed_go_mem ex variantOf rest (j + 1) k e h
    have hjk : j + 1 + k = j + (k + 1) := by omega
    rw [hjk] at h1 h2
    refine ⟨fun hr => ?_, fun rt n hr hv hs => ?_⟩
    · simp only [owedAtExit.go, List.mem_append]
      exact Or.inr (h1 hr)
    · simp only [owedAtExit.go, List.mem_append]
      exact Or.inr (h2 rt n hr hv hs)

theorem owed_holds {c : Contract} {ex : ExitInfo} {variantOf : Route → Option Nat} {i : Nat} {e : Ensures}
    (hi : c.ensures[i]? = some e) (hr : e.route = none) :
    Obligation.holds .postcondition i e.body none ∈ owedAtExit c ex false variantOf := by
  have h := (owed_go_mem ex variantOf c.ensures 0 i e hi).1 hr
  simpa [owedAtExit] using h

theorem owed_routed {c : Contract} {ex : ExitInfo} {variantOf : Route → Option Nat} {i n : Nat} {e : Ensures}
    {rt : Route} (hi : c.ensures[i]? = some e) (hr : e.route = some rt) (hv : variantOf rt = some n)
    (hs : ex.selects (some n) = true) :
    Obligation.routed i n e.body ∈ owedAtExit c ex false variantOf := by
  have h := (owed_go_mem ex variantOf c.ensures 0 i e hi).2 rt n hr hv hs
  simpa [owedAtExit] using h

/-! ## A routed postcondition read through its route's payload -/

theorem payloadFrame_stores {σ : StateSetting} {f g : RelFrame σ.toRelSetting} {res : String} {rt : Route}
    (hg : payloadFrame σ f res rt = some g) : g.entry = f.entry ∧ g.now = f.now := by
  obtain ⟨_, _, _, _, rfl, _⟩ := payloadFrame_spec hg
  exact ⟨rfl, rfl⟩

/-- A clause that holds in the frame of a route's fields holds in the frame
of the return with each field binder read as its payload field of the
result. -/
theorem routed_transfer {σ : StateSetting} {f g : RelFrame σ.toRelSetting} {res : String} {rt : Route}
    {s : Stated} (hfb : f.bound = []) (hg : payloadFrame σ f res rt = some g)
    (hh : Holds σ.toRelSetting g s) :
    Holds σ.toRelSetting f (s.substMany (rt.binds.map fun b => (b.bound, Term.payload (.name res) rt.variant b.field))) := by
  obtain ⟨e, fields, he, hnd, rfl, hall, hfields⟩ := payloadFrame_spec hg
  have hlookup : ∀ y, (∀ fe ∈ fields, fe.name ≠ y) →
      ({ f with roots := fields ++ f.roots } : RelFrame σ.toRelSetting).lookup y = f.lookup y := by
    intro y hy
    show (fields ++ f.roots).find? (·.name == y) = f.roots.find? (·.name == y)
    exact find?_append_none fields f.roots _ (fun fe hfe => by
      show (fe.name == y) = false
      cases hb : fe.name == y
      · rfl
      · exact absurd (beq_iff_eq.1 hb) (hy fe hfe))
  have hsame : RelSubst.Same ({ f with roots := fields ++ f.roots } : RelFrame σ.toRelSetting) f := ⟨rfl, rfl, rfl⟩
  refine RelSubst.holds_subst hsame _ (fun y => ?_) s hh
  cases hl : List.lookup y (rt.binds.map fun b => (b.bound, Term.payload (.name res) rt.variant b.field)) with
  | none =>
    rw [RelSubst.img_none hl]
    refine RelSubst.nrt_same hsame rfl (hlookup y (fun fe hfe hfy => ?_))
    obtain ⟨b, hb, hfo⟩ := hfields fe hfe
    have hk : (y, Term.payload (.name res) rt.variant b.field) ∈
        rt.binds.map fun b => (b.bound, Term.payload (.name res) rt.variant b.field) :=
      List.mem_map.2 ⟨b, hb, by rw [← hfy, hfo.1]⟩
    have := lookup_isSome_of_mem hk
    rw [hl] at this
    cases this
  | some u =>
    rw [RelSubst.img_some hl]
    obtain ⟨b, hb, hbe⟩ := List.mem_map.1 (mem_of_lookup _ hl)
    simp only [Prod.mk.injEq] at hbe
    obtain ⟨hby, rfl⟩ := hbe
    obtain ⟨fe, hfe, hfo⟩ := hall b hb
    obtain ⟨hfn, _, c, w, hsp, hcv, hfh, _, _, _⟩ := hfo
    have hgl : ({ f with roots := fields ++ f.roots } : RelFrame σ.toRelSetting).lookup y = some fe := by
      show (fields ++ f.roots).find? (·.name == y) = some fe
      rw [List.find?_append]
      cases hf : fields.find? (·.name == y) with
      | none =>
        have := List.find?_eq_none.1 hf fe hfe
        rw [hfn, hby] at this
        simp at this
      | some fe' =>
        have h1 := List.mem_of_find?_eq_some hf
        have h2 : fe'.name = y := by simpa using List.find?_some hf
        have : fe' = fe := eq_of_name (·.name) hnd h1 hfe (by rw [h2, hfn, hby])
        rw [this]
        rfl
    have hfe_eq : fe = ⟨y, fe.root, .owned w, fe.ty⟩ := by
      obtain ⟨n0, r0, h0, t0⟩ := fe
      simp only at hfn hfh
      rw [hfn, hfh, hby]
    rw [hfe_eq] at hgl
    exact RelSubst.nrt_payload (by simp [hfb]) hgl (by simp [hfb]) he hsp hcv

/-! ## The return with the counted arguments valid -/

section History

variable {σ : StateSetting}

/-- An arrival is covered with any history: a state's facts read no referent. -/
theorem covers_history {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hw : st.WellFormed = true)
    (hc : CoversUnder σ st a v) (history : σ.History) :
    CoversUnder σ st { a with history } v :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, factsHold_of_agreement hw (fun _ _ => rfl) (fun _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hc.2.2.2.2⟩

theorem payloadFrame_history {f g : RelFrame σ.toRelSetting} {res : String} {rt : Route} {h : σ.History}
    (made : payloadFrame σ f res rt = some g) :
    payloadFrame σ { f with history := h } res rt = some { g with history := h } := by
  unfold payloadFrame at made ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at made ⊢
  obtain ⟨e, he, fields, hm, u, hg, hfin⟩ := made
  refine ⟨e, he, fields, hm, u, hg, ?_⟩
  simp only [Option.pure_def, Option.some.injEq] at hfin ⊢
  subst hfin
  rfl

/-- Which variant the result holds does not depend on the history. -/
theorem isV_history {f : RelFrame σ.toRelSetting} (h : σ.History) (x v : String) :
    evalRel σ.toRelSetting { f with history := h } (.isV (.name x) false v) =
      evalRel σ.toRelSetting f (.isV (.name x) false v) := by
  rw [RelSubst.evalRel_isV { f with history := h } (.name x) false v rfl, RelSubst.evalRel_isV f (.name x) false v rfl,
    ← ReadMapProof.name_history (f := f) (h := h) false x]

/-- The fields of a route hold no range, so a contract counts the same
arguments in the frame that adds them. -/
theorem countHistory_routed {c : Contract} {f g : RelFrame σ.toRelSetting} {res : String} {rt : Route}
    {h : σ.History} (revalidated : CountHistory σ c f h) (made : payloadFrame σ f res rt = some g) :
    CountHistory σ c g h := by
  obtain ⟨_, fields, _, _, rfl, _, each⟩ := payloadFrame_spec made
  refine ⟨revalidated.1, fun x e n look count => ?_⟩
  obtain ⟨_, e', _, _, _, _, look', _, _, held, _⟩ := contractCount_spec count
  obtain rfl : e = e' := Option.some.inj (look.symm.trans look')
  have outside : f.lookup x = some e := by
    have found : (fields ++ f.roots).find? (·.name == x) = some e := look
    rw [List.find?_append] at found
    cases here : fields.find? (·.name == x) with
    | none =>
      rw [here, Option.none_or] at found
      exact found
    | some field =>
      rw [here, Option.some_or] at found
      obtain rfl := Option.some.inj found
      obtain ⟨_, _, _, _, _, _, _, _, owned, _⟩ := each _ (List.mem_of_find?_eq_some here)
      rw [held] at owned
      cases owned
  refine revalidated.2 x e n outside (Eq.trans ?_ count)
  simp only [contractCount, RelFrame.retainedLength, look, outside]

/-- The sources an exit's clause has at the return, under a history that has the
counted arguments valid. -/
theorem sources_counted (laws : StateLaws σ) {c : Contract} {st : State σ} {v : SValuation}
    {f : RelFrame σ.toRelSetting} {us : List ReadUse} {h : σ.History} (revalidated : CountHistory σ c f h)
    (sources : ExitFrameSources σ c st v f us) : CountedSources σ st v { f with history := h } us := by
  refine ⟨sources.1, fun u hu => ?_⟩
  obtain ⟨read, selected⟩ := sources.2 u hu
  refine ⟨?_, fun early sel r ver named version target => ?_⟩
  · rcases read with ⟨available, _⟩ | ⟨param, free, _, count, _⟩
    · exact .inl (available_revalidated laws available fun e _ live => revalidated.1 _ live)
    · obtain ⟨n, value⟩ := count.contract param free
      exact .inr ⟨count, fun e look => revalidated.2 _ e n look value⟩
  · obtain ⟨e, ty, look, ref, here⟩ := selected early sel r ver named version target
    exact ⟨e, ty, look, ref, here _⟩

end History

/-- The route of a formed postcondition is formed. -/
theorem route_formed_of {σ : StateSetting} {ctx : PlaceCtx σ.toRelSetting} {e : Ensures}
    (formed : e.formedForMap σ.toRelSetting ctx = true) :
    ∀ rt, e.route = some rt → routeFailure σ.toRelSetting ctx rt = none := by
  intro rt route
  simp only [Ensures.formedForMap, route, Bool.and_eq_true, Option.isNone_iff_eq_none] at formed
  exact formed.1

end ExitProof

open ExitProof StateProof

/-! ## The theorem -/

/-- What an obligation of a postcondition says, where the postcondition holds. -/
private theorem owed_of_body {τ : RelSetting} {g : RelFrame τ} {e : Ensures} {i : Nat} {o : Obligation}
    (body : Holds τ g e.body)
    (form : (∃ r ∈ e.body.owedSelections, o = r.obligation .postcondition i) ∨
      (o = .holds .postcondition i e.body none ∧ e.route = none) ∨ ∃ n, o = .routed i n e.body) :
    ObligationHolds τ g o := by
  rcases form with ⟨r, hr, rfl⟩ | ⟨rfl, _⟩ | ⟨n, rfl⟩
  · exact ClauseRoots.clause_defined e.body body r hr
  · exact body
  · exact body

theorem exitDerivedGivesReturn : ExitDerivedGivesReturn := by
  intro σ derives sig info ex variantOf st r a v params result hsound hl hw hrv hinfo hformed hcp hnd hder
    hgoal hclause hfold hcov hkept hret hvar hidx hmay
  have hnd' : (sig.contract.result :: sig.params.map (·.1)).Nodup := by
    rw [← hcp]
    exact hnd
  have hform : ∀ e ∈ sig.contract.ensures, e.formedForMap σ.toRelSetting info.returnCtx = true := by
    simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at hformed
    rw [← hinfo]
    exact hformed.1
  obtain ⟨V0, R0, hshape⟩ := exitView_shape sig st r hret.2.2.2.2.2.1 hnd'
  have hmod := exitView_modelsUnder hl hw hrv hcov hkept hret hshape
  have hkeep := view_keepsExit hw (view_inv hl hw hrv hshape "") v
  -- Each postcondition holds in its frame under a history that has the counted arguments valid.
  have unrouted : ∀ h, CountHistory σ sig.contract (returnFrame σ params result a.entry a.store a.history) h →
      ∀ (i : Nat) (e : Ensures), sig.contract.ensures[i]? = some e → e.route = none →
        Holds σ.toRelSetting { returnFrame σ params result a.entry a.store a.history with history := h } e.body := by
    intro h revalidated i e hi hr
    have ho := owed_holds (ex := ex) (variantOf := variantOf) hi hr
    have hd := hder.ordinary (List.mem_append_left _ ho) (fun _ => rfl)
    have hs := (hgoal _ ho rfl).2
    have hes : exitState sig st r (.holds .postcondition i e.body none) = exitView sig st r := rfl
    unfold ExitSources at hs
    rw [hes] at hd hs
    have sources := hs _ _ hkeep.1 hkeep.2.1 hkeep.2.2 hmod (Or.inl ⟨rfl, rfl⟩)
    exact hsound _ _ _ _ hd
      (exitView_modelsUnder (a := { a with history := h }) hl hw hrv (covers_history hw hcov h) hkept hret hshape)
      (sources_counted hl revalidated sources) (constantsInStore_stores hfold rfl rfl)
  have routed : ∀ h, CountHistory σ sig.contract (returnFrame σ params result a.entry a.store a.history) h →
      ∀ (i : Nat) (e : Ensures) (rt : Route), sig.contract.ensures[i]? = some e → e.route = some rt →
        evalRel σ.toRelSetting (returnFrame σ params result a.entry a.store a.history)
          (.isV (.name sig.contract.result) false rt.variant) = some true →
        ∃ g, payloadFrame σ { returnFrame σ params result a.entry a.store a.history with history := h }
          sig.contract.result rt = some g ∧ Holds σ.toRelSetting g e.body := by
    intro h revalidated i e rt hi hr hisv
    have he := List.mem_of_getElem? hi
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hvar e he rt hr)
    have hx : ∀ k, exitRoute sig.contract (.routed i k e.body) = some (i, rt) := by
      intro k
      simp [exitRoute, hi, hr]
    have hs : ex.selects (some n) = true := by
      cases hm : ex.mayHold with
      | none => simp [ExitInfo.selects, hm]
      | some ns =>
        obtain ⟨w, m, hw', htag, hmn⟩ := hmay ns hm
        obtain ⟨vs, hvs, hix⟩ := hidx rt n hn
        obtain ⟨hp, ps, rfl⟩ : ∃ hp ps, w = .agg hp m ps := by
          cases w with
          | agg hp t ps =>
            simp only [Owned.tag?, Option.some.injEq] at htag
            exact ⟨hp, ps, by rw [htag]⟩
          | _ => simp [Owned.tag?] at htag
        have hres : (returnFrame σ params result a.entry a.store a.history).lookup sig.contract.result =
            some result := by
          show (result :: params).find? (·.name == sig.contract.result) = some result
          simp [hret.2.2.2.1]
        have hev := StateProof.evalRel_isV (f := returnFrame σ params result a.entry a.store a.history)
          (x := sig.contract.result) (by rfl) hres hvs hw' hix
        rw [hev] at hisv
        simp only [Option.some.injEq, beq_iff_eq] at hisv
        rw [← hisv]
        simp [ExitInfo.selects, hm, hmn]
    have ho := owed_routed (ex := ex) hi hr hn hs
    have hd := hder.ordinary (List.mem_append_left _ ho) (fun _ => rfl)
    obtain ⟨hrd, hso⟩ := hgoal _ ho rfl
    have hes : exitState sig st r (.routed i n e.body) =
        (exitView sig st r).onRoute r rt.variant rt.binds s!"exit route {i}" := by
      simp only [exitState, hx]
    unfold ExitSources at hso
    rw [hes] at hd hso
    simp only [exitReads, ExitOccurrence.readsHeld, exitCheck, hx, hisv] at hrd
    cases hg : payloadFrame σ (returnFrame σ params result a.entry a.store a.history) sig.contract.result rt with
    | none =>
      rw [hg] at hrd
      cases hrd
    | some g =>
      have hroute := route_formed_of (hform e he) rt hr
      obtain ⟨hk, hm⟩ := onRoute_models hl hw hrv hnd' hcov hkept hret hroute hisv hg (exitName_route i)
      obtain ⟨_, hm'⟩ := onRoute_models (a := { a with history := h }) hl hw hrv hnd' (covers_history hw hcov h)
        hkept hret hroute ((isV_history h _ _).trans hisv) (payloadFrame_history hg) (exitName_route i)
      have hg' := payloadFrame_stores hg
      have sources := hso _ g hk.1 hk.2.1 hk.2.2 hm (Or.inr ⟨i, rt, hx n, hg⟩)
      exact ⟨_, payloadFrame_history hg, hsound _ _ _ _ hd hm'
        (sources_counted hl (countHistory_routed revalidated hg) sources)
        (constantsInStore_stores hfold hg'.1 hg'.2)⟩
  refine ⟨fun e he => ?_, fun h revalidated o ho => ?_⟩
  · rw [hinfo] at he ⊢
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨h, revalidated⟩ := countHistory_exists hl sig.contract
      (returnFrame σ params result a.entry a.store a.history)
    have shaped := ReadMapProof.shaped_atResult hl sig.contract.result (hform e he)
    have sources := hclause e he
    cases hr : e.route with
    | none =>
      have at_ : e.atResult sig.contract.result = (e.body, none) := by simp only [Ensures.atResult, hr]
      rw [at_] at shaped sources ⊢
      exact (ReadMapProof.contract_holds hl shaped revalidated fun u hu => ⟨_, _, sources u hu⟩).2
        (unrouted h revalidated i e hi hr)
    | some rt =>
      have at_ : e.atResult sig.contract.result = (e.body.substMany
          (rt.binds.map fun b => (b.bound, Term.payload (.name sig.contract.result) rt.variant b.field)),
            some rt.variant) := by
        simp only [Ensures.atResult, hr]
      rw [at_] at shaped sources ⊢
      intro hisv
      obtain ⟨g, made, holds⟩ := routed h revalidated i e rt hi hr hisv
      exact (ReadMapProof.contract_holds hl shaped revalidated fun u hu => ⟨_, _, sources u hu⟩).2
        (routed_transfer rfl made holds)
  · simp only [owedAtExit, Bool.false_eq_true, ite_false] at ho
    obtain ⟨i, e, hi, form⟩ := ClauseRoots.owed_from _ _ ho
    rw [Nat.zero_add] at form
    unfold ExitObligationHolds
    cases hr : e.route with
    | none =>
      have none_ : exitRoute sig.contract o = none := by
        rcases form with ⟨⟨binders, term⟩, _, rfl⟩ | ⟨rfl, _⟩ | ⟨n, rfl⟩
        · cases binders <;> simp [ScopedRead.obligation, exitRoute, hi, hr]
        · rfl
        · simp [exitRoute, hi, hr]
      rw [none_]
      exact owed_of_body (unrouted h revalidated i e hi hr) form
    | some rt =>
      have some_ : exitRoute sig.contract o = some (i, rt) := by
        rcases form with ⟨⟨binders, term⟩, _, rfl⟩ | ⟨_, unrouted⟩ | ⟨n, rfl⟩
        · cases binders <;> simp [ScopedRead.obligation, exitRoute, hi, hr]
        · rw [hr] at unrouted
          cases unrouted
        · simp [exitRoute, hi, hr]
      rw [some_]
      intro hisv
      obtain ⟨g, made, holds⟩ := routed h revalidated i e rt hi hr hisv
      exact ⟨g, made, owed_of_body holds form⟩

end Kernel
