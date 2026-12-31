module

public import Whitefoot.StateProof.ExitView

/-!
# Piece 10 of part L8's proofs: the postconditions at an exit (#903)

`ExitDerivedGivesReturn`, with no premise: where a sound derivation derives
each obligation an exit owes in the state `exitState` gives it, every
written postcondition holds in the frame of the return.

An unrouted postcondition is derived in the exit's view, which describes the
frame of the return (`ExitView.lean`), so it holds there. A routed one the
exit selects is derived in the view on its route, which describes the frame
of the route's fields wherever the returned value holds the variant; it
holds there, and so in the frame of the return with each field binder read
as its payload field of the result (`RelSubst.holds_subst` of part L7's
`RelSubstitution.lean`), which is the clause `Ensures.atResult` gives. A
routed one the exit does not select holds because the returned value holds
another variant.
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what this piece proves.
-/

@[expose] public section


namespace Kernel
namespace ExitProof

open StateProof

/-! ## What an exit owes -/

/-- The endpoint part of owedSelections, at any position in an exit
batch. In particular the lower endpoint and the earlier binders may
have contributed arbitrary checks before this upper endpoint. -/
theorem count_endpoint (before rest : List Obligation) (bs : List Binder)
    (i : Nat) (x : String) (early : Bool) :
    let t := Term.deref (if early then .entry (.name x) else .name x)
    let checks := ((Term.measure t "len").formedReads.filter Term.hasStep).map
      fun u => ScopedRead.obligation .postcondition i ⟨bs, u⟩
    let preCheck := ScopedRead.obligation .postcondition i ⟨bs, t⟩
    let upper := ScopedRead.obligation .postcondition i ⟨bs, .measure t "len"⟩
    (ExitOccurrence.ofList (before ++ (checks ++ rest))).drop before.length =
      ⟨preCheck, some (x, early)⟩ :: ExitOccurrence.ofList (upper :: rest) := by
  dsimp only
  rw [ExitOccurrence.drop_before]
  cases early
  · exact ExitOccurrence.count_pair term_beq_refl bs i (.deref (.name x)) (x, false) rfl rest
  · exact ExitOccurrence.count_pair term_beq_refl bs i (.deref (.entry (.name x))) (x, true) rfl rest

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

end ExitProof

open ExitProof StateProof

/-! ## The theorem -/

theorem exitDerivedGivesReturn : ExitDerivedGivesReturn := by
  intro σ derives sig info ex variantOf st r a v params result hsound hl hw hrv hinfo hcp hnd hroute hder
    hreads hsrc hfold hcov hkept hret hvar hidx hmay
  intro e he
  rw [hinfo] at he ⊢
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
  have hnd' : (sig.contract.result :: sig.params.map (·.1)).Nodup := by
    rw [← hcp]
    exact hnd
  obtain ⟨V0, R0, hshape⟩ := exitView_shape sig st r hret.2.2.2.2.2.1 hnd'
  have hmod := exitView_modelsUnder hl hw hrv hcov hkept hret hshape
  have hkeep := view_keepsExit hw (view_inv hl hw hrv hshape "") v
  cases hr : e.route with
  | none =>
    have ho := owed_holds (ex := ex) (variantOf := variantOf) hi hr
    have hd := hder.ordinary (List.mem_append_left _ ho) (fun _ => rfl)
    have hrd := hreads _ ho
    have hes : exitState sig st r (.holds .postcondition i e.body none) = exitView sig st r := rfl
    have hs := hsrc _ ho
    unfold ExitSources at hs
    rw [hes] at hd hs
    have hr0 : exitRoute sig.contract (.holds .postcondition i e.body none) = none := rfl
    have hh := hsound _ _ _ _ hd hmod hrd
      (hs _ _ hkeep.1 hkeep.2.1 hkeep.2.2 hmod (Or.inl ⟨hr0, rfl⟩))
      (constantsInStore_stores hfold rfl rfl)
    show ExitHolds σ.toRelSetting _ _ (e.atResult sig.contract.result)
    simp only [Ensures.atResult, hr]
    exact hh
  | some rt =>
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hvar e he rt hr)
    show ExitHolds σ.toRelSetting _ _ (e.atResult sig.contract.result)
    simp only [Ensures.atResult, hr]
    intro hisv
    have hx : ∀ k, exitRoute sig.contract (.routed i k e.body) = some (i, rt) := by
      intro k
      simp [exitRoute, hi, hr]
    by_cases hs : ex.selects (some n) = true
    · have ho := owed_routed (ex := ex) hi hr hn hs
      have hd := hder.ordinary (List.mem_append_left _ ho) (fun _ => rfl)
      have hrd := hreads _ ho
      have hes : exitState sig st r (.routed i n e.body) =
          (exitView sig st r).onRoute r rt.variant rt.binds s!"exit route {i}" := by
        simp only [exitState, hx]
      have hso := hsrc _ ho
      unfold ExitSources at hso
      rw [hes] at hd hso
      simp only [exitReads, ExitOccurrence.readsHeld, exitCheck, hx, hisv] at hrd
      cases hg : payloadFrame σ (returnFrame σ params result a.entry a.store a.history) sig.contract.result rt with
      | none =>
        rw [hg] at hrd
        cases hrd
      | some g =>
        rw [hg] at hrd
        obtain ⟨w, hk, hm⟩ := onRoute_models hl hw hrv hnd' hcov hkept hret ((hroute e he rt hr).1) hisv hg (exitName_route i)
        have hg' := payloadFrame_stores hg
        have hh : Holds σ.toRelSetting g e.body := hsound _ _ g w hd hm hrd
          (hso w g hk.1 hk.2.1 hk.2.2 hm (Or.inr ⟨i, rt, hx n, hg⟩))
          (constantsInStore_stores hfold hg'.1 hg'.2)
        exact routed_transfer rfl hg hh
    · exfalso
      cases hm : ex.mayHold with
      | none =>
        apply hs
        simp [ExitInfo.selects, hm]
      | some ns =>
        have hnn : n ∉ ns := by
          intro hmem
          apply hs
          simp [ExitInfo.selects, hm, hmem]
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
        exact hnn (hisv ▸ hmn)

end Kernel
