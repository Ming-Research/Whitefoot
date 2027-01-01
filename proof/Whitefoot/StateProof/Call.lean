module

public import Whitefoot.StateProof.Basics
public import Whitefoot.StateProof.ReadMap

/-!
# Piece 9 of part L8's proofs: a call's return (#902)

The folds here transport the return clauses under the valuation of
the mapped reads. MeasureInputs assembles `provedCallContinuationCovered`
from the stronger return batch, including the selected contents.

## The facts a continuation adds

The continuation's last two folds add facts only: each written
postcondition and each type invariant REL-3 gives as a postcondition, read
over the state's values (`State.addMapped`). A fact changes neither the
nodes, the roots nor the joins of a state, so the frame of the state's
values is the same before and after it (`evalAll_of_nodes`), and a state
that covers an arrival still covers it where the new fact holds in that
frame whenever its condition and route hold (`coversUnder_addMapped`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-- Mapping the written PRE-1 relation uses the two window names at
their own times. This also covers aliases chosen by the read map. -/
theorem back_length_mapped (d : BackExit) (p : String) (m : ReadMap)
    (ordinary : m.length p = none) (initial : m.entryDeref p = some d.entryName)
    (current : m.deref p = some d.exitName) :
    (d.writtenLength p).toValues m = d.lengthClause := by
  cases h : d.placed <;>
    simp [BackExit.writtenLength, BackExit.lengthClause, BackExit.lengthEquation, h,
      Stated.toValues, Rel.toValues, Term.norm, Term.normAt, Term.toValues, ordinary, initial, current]

private theorem back_increment {R : RelSetting} {f : RelFrame R} {t : Term} {n : Nat}
    (read : evalVal R f t = some (.int n)) :
    evalVal R f (.add t (.lit 64 false 1)) = some (.int ((n : Int) + 1)) := by
  simp [evalVal, read, Val.asInt]

private theorem back_equal {R : RelSetting} {f : RelFrame R} {x y : Term} {a b : Int}
    (left : evalVal R f x = some (.int a)) (right : evalVal R f y = some (.int b))
    (holds : Holds R f (.rel (.cmp .eq x y))) : a = b := by
  rw [Holds, evalRel, left, right] at holds
  exact of_decide_eq_true (Option.some.inj holds)

/-- The written equation alone supplies the domain of a take. For an
append the bound must refer to the original capacity, so the caller
must first establish capacity preservation. -/
theorem back_domain {R : RelSetting} {f : RelFrame R} {d : BackExit} {x y : Term} {n m : Nat}
    (initial : evalVal R f (.measure x "len") = some (.int n))
    (current : evalVal R f (.measure y "len") = some (.int m))
    (holds : Holds R f (d.lengthEquation x y)) :
    match d.placed with
    | none => 0 < n
    | some _ => ∀ c : Nat, m ≤ c → n < c := by
  dsimp only [BackExit.lengthEquation] at holds
  cases h : d.placed with
  | none =>
    rw [h] at holds
    have eq := back_equal (back_increment current) initial holds
    omega
  | some value =>
    rw [h] at holds
    have eq := back_equal current (back_increment initial) holds
    intro c bound
    omega

/-! ## The facts of a continuation -/

/-- What a route selects of a frame, as `Fact.Selected` reads a fact's
route: everything where there is none, and where there is one the frames
whose result holds the route's variant. -/
def RouteSelected (route : Option (String × String)) (f : RelFrame σ.toRelSetting) : Prop :=
  Fact.Selected ({ id := "", cond := [], stated := .rel (.unchanged (.name "")), source := .call, route } : Fact) f

/-- A fact a call adds to a state with the nodes of `s0` holds where its
clause holds in the frame of `s0`'s values whenever its route does. -/
theorem newFactHolds_call {s s0 : State σ} {a : ArrivalAt σ} {w : SValuation} (hn : s.nodes = s0.nodes)
    {id : String} {c : Cond} {body : Stated} {route : Option (String × String)}
    (h : RouteSelected route (frameOf σ s0 (evalAll σ w s0) a.entry a.store a.history) →
      Holds σ.toRelSetting (frameOf σ s0 (evalAll σ w s0) a.entry a.store a.history) body) :
    NewFactHolds σ s a w { id, cond := c, stated := body, source := .call, route } := by
  intro _
  rw [frameOf_of_nodes w hn a.entry a.store a.history]
  exact ⟨h, (fun hsrc => by cases hsrc), rfl⟩

/-- Carry a successful reading from the returned batch through the
written-clause fold. Earlier clauses add no nodes and change no types. -/
theorem newFactHolds_back {s s0 : State σ} {a : ArrivalAt σ} {w : SValuation}
    (hn : s.nodes = s0.nodes) {d : BackExit} {z : Int}
    (read : d.read σ (contentIn (evalAll σ w s0)) s0.tyOf = some z)
    (holds : Holds σ.toRelSetting (frameOf σ s0 (evalAll σ w s0) a.entry a.store a.history)
      d.lengthClause) (id : String) :
    NewFactHolds σ s a w (d.fact id []) := by
  intro _
  refine ⟨fun _ => ?_, (fun h => by cases h), ?_⟩
  · rw [frameOf_of_nodes w hn a.entry a.store a.history]
    exact holds
  · have types : s.tyOf = s0.tyOf := by
      funext x
      unfold State.tyOf State.node?
      rw [hn]
    change (d.read σ (contentIn (evalAll σ w s)) s.tyOf).isSome = true
    rw [evalAll_of_nodes w hn, types, read]
    rfl

/-- At the original returned frame a selected written equation retains
its mapped reading. The invariant fold has no protected occurrences. -/
def CheckedReturns (st batch : State σ) (info : CallInfo σ) (m : ReadMap)
    (a : ArrivalAt σ) (w : SValuation) : Prop :=
  ∀ body, (body, none) ∈ info.returnClauses → ∀ mapped d,
    BackExit.atReturn st batch info m body mapped = some d →
    Holds σ.toRelSetting (frameOf σ batch (evalAll σ w batch) a.entry a.store a.history) mapped →
    mapped = d.lengthClause ∧ ∃ z, d.read σ (contentIn (evalAll σ w batch)) batch.tyOf = some z

/-- The continuation covers an arrival the state of its reads covers,
where each postcondition it adds, read over that state's values, holds in
the frame of those values whenever its route does, and so does each type
invariant REL-3 gives as a postcondition. -/
theorem coversUnder_callContinuation {st : State σ} {info : CallInfo σ} {a : ArrivalAt σ}
    {w : SValuation} (hc : CoversUnder σ (callReadMap σ st info).1 a w)
    (checks : CheckedReturns st (callReadMap σ st info).1 info (callReadMap σ st info).2 a w)
    (hpost : ∀ e ∈ info.contract.ensures, ∀ body,
      (e.atResult info.contract.result).1.checkedValues σ (callReadMap σ st info).2
          (((e.atResult info.contract.result).2.map fun v => (info.result, v)).toList.map Prod.fst) =
        some body →
      RouteSelected ((e.atResult info.contract.result).2.map fun v => (info.result, v))
          (frameOf σ (callReadMap σ st info).1 (evalAll σ w (callReadMap σ st info).1)
            a.entry a.store a.history) →
        Holds σ.toRelSetting (frameOf σ (callReadMap σ st info).1 (evalAll σ w (callReadMap σ st info).1)
          a.entry a.store a.history) body)
    (hinv : ∀ s ∈ info.carriedPosts, ∀ body,
      s.checkedValues σ (callReadMap σ st info).2 ([] : List String) = some body →
      Holds σ.toRelSetting (frameOf σ (callReadMap σ st info).1 (evalAll σ w (callReadMap σ st info).1)
        a.entry a.store a.history) body) :
    (callContinuation σ st info).nodes = (callReadMap σ st info).1.nodes ∧
      CoversUnder σ (callContinuation σ st info) a w := by
  unfold callContinuation
  cases hrm : callReadMap σ st info with
  | mk s0 m =>
    rw [hrm] at hc checks hpost hinv
    dsimp only at hc checks hpost hinv ⊢
    refine coversUnder_foldl s0 _ _ ?_ _ (coversUnder_foldl s0 _ _ ?_ s0 ⟨rfl, hc⟩)
    · intro s x hx h
      obtain ⟨hn, hcs⟩ := h
      obtain ⟨s', k⟩ := x
      exact ⟨(addMapped_nodes_eq _ _ _ _ _ _).trans hn,
        coversUnder_addMapped hcs fun b hb =>
          newFactHolds_call hn fun _ => hinv s' (mem_of_mem_zipIdx hx) b hb⟩
    · intro s x hx h
      obtain ⟨hn, hcs⟩ := h
      obtain ⟨e, k⟩ := x
      have hp := hpost e (mem_of_mem_zipIdx hx)
      dsimp only
      cases hat : e.atResult info.contract.result with
      | mk body tag =>
        rw [hat] at hp
        dsimp only at hp
        refine ⟨(addWritten_nodes _ _ _ _ _ _ _ _).trans hn, ?_⟩
        unfold State.addWritten
        split
        · next d found =>
          obtain ⟨rfl, ⟨mapped, checked, link⟩, _⟩ := checkedExit_some found
          have mem : (body, none) ∈ info.returnClauses := by
            rw [← hat]
            exact List.mem_append_left _ (List.mem_map_of_mem (mem_of_mem_zipIdx hx))
          have holds := hp mapped checked (by trivial)
          obtain ⟨eq, z, read⟩ := checks body mem mapped d link holds
          rw [eq] at holds
          exact coversUnder_publishFact hcs (newFactHolds_back hn read holds _)
        · exact coversUnder_addMapped hcs fun b hb => newFactHolds_call hn (hp b hb)

/-! ## The assembly

`CallContinuationCovered` from the two statements of pieces 9a and 9b and
piece 4a's `ReadMapMeans`. The writes give a valuation covering the state
after them (`CallWritesCovered`); the reads give one covering the state of
the continuation's reads, under which each clause the continuation adds
reads what it reads in the frame of the return (`CallReadMapAgrees`); a
clause the return frame holds then holds over the state's values
(`ReadMapMeans`), so the facts the continuation adds hold
(`coversUnder_callContinuation`). -/

theorem value?_held (r r' : Root) (h : Held) : Cursor.value? (.held r h) = Cursor.value? (.held r' h) := by
  cases h <;> rfl

/-- Two frames with no bound variable that hold one value of one type at two
names give the same variant test of those names. -/
theorem isV_name_same {τ : RelSetting} {f g : RelFrame τ} {x y : String} {e e' : RootEntry τ}
    (hfb : f.bound = []) (hgb : g.bound = []) (hf : f.lookup x = some e) (hg : g.lookup y = some e')
    (hh : e'.held = e.held) (ht : e'.ty = e.ty) (neg : Bool) (vr : String) :
    evalRel τ f (.isV (.name x) neg vr) = evalRel τ g (.isV (.name y) neg vr) := by
  have hrf : readAt τ f false (.name x) = some (.held e.root e.held, e.ty, false) := by
    simp only [readAt, hfb, List.lookup, hf]
  have hrg : readAt τ g false (.name y) = some (.held e'.root e'.held, e'.ty, false) := by
    simp only [readAt, hgb, List.lookup, hg]
  rw [RelSubst.evalRel_isV f (.name x) neg vr rfl, RelSubst.evalRel_isV g (.name y) neg vr rfl, hrf, hrg]
  show RelSubst.isVOf τ neg vr (.held e.root e.held, e.ty, false) =
    RelSubst.isVOf τ neg vr (.held e'.root e'.held, e'.ty, false)
  unfold RelSubst.isVOf
  rw [hh, ht, value?_held e'.root e.root e.held]

theorem returnFrame_lookup_result (σ : StateSetting) (params : List (RootEntry σ.toRelSetting))
    (result : RootEntry σ.toRelSetting) (before after : Store) (history : σ.History) :
    (returnFrame σ params result before after history).lookup result.name = some result := by
  show (result :: params).find? (·.name == result.name) = some result
  simp

/-- Each type invariant the continuation adds comes from a clause formed
where its type declares it. -/
theorem mapSource_of_mem_carriedPosts {info : CallInfo σ} (hf : info.clausesFormed = true) {s : Stated}
    (h : s ∈ info.carriedPosts) : MapSource σ.toRelSetting info.returnCtx .postcondition s := by
  simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at hf
  unfold CallInfo.carriedPosts at h
  obtain ⟨⟨x, c, k⟩, hm, rfl⟩ := List.mem_map.1 h
  obtain ⟨hm, hk⟩ := List.mem_filter.1 hm
  have hk' : k = .postcondition := beq_iff_eq.1 hk
  subst hk'
  have hx : (PlaceKind.postcondition != PlaceKind.postcondition ||
      (if x == info.contract.result then some info.resultTy
        else (info.returnCtx.params.lookup x).bind σ.referent).any
        fun bt => carriedFormed σ info.returnCtx bt c) = true := hf.2 (x, c, .postcondition) hm
  have hpk : (PlaceKind.postcondition != PlaceKind.postcondition) = false := rfl
  rw [hpk, Bool.false_or] at hx
  refine Or.inr (Or.inr ?_)
  dsimp only
  cases hr : x == info.contract.result with
  | true =>
    rw [hr] at hx
    have hform : carriedFormed σ info.returnCtx info.resultTy c = true := hx
    exact ⟨(σ.carriedClause c).1, info.resultTy, (σ.carriedClause c).2, .name x,
      Option.isNone_iff_eq_none.mp hform,
      Or.inl ⟨x, rfl, Or.inr (congrArg (fun y => [(y, info.resultTy)]) (beq_iff_eq.1 hr).symm)⟩, rfl⟩
  | false =>
    rw [hr] at hx
    have hx' : ((info.returnCtx.params.lookup x).bind σ.referent).any
        (fun bt => carriedFormed σ info.returnCtx bt c) = true := hx
    cases hp : info.returnCtx.params.lookup x with
    | none =>
      rw [hp] at hx'
      cases hx'
    | some rty =>
      rw [hp] at hx'
      have hx'' : (σ.referent rty).any (fun bt => carriedFormed σ info.returnCtx bt c) = true := hx'
      cases ht : σ.referent rty with
      | none =>
        rw [ht] at hx''
        cases hx''
      | some ty =>
        rw [ht] at hx''
        have hform : carriedFormed σ info.returnCtx ty c = true := hx''
        exact ⟨(σ.carriedClause c).1, ty, (σ.carriedClause c).2, .deref (.name x),
          Option.isNone_iff_eq_none.mp hform, Or.inr ⟨x, rty, rfl, hp, ht⟩, rfl⟩

/-- The values a table row gives keep the nodes of the call's writes. -/
theorem callValued_nodes (st : State σ) (info : CallInfo σ) :
    ∀ n ∈ (callWritten σ st info).nodes, n ∈ (callValued σ st info).nodes := by
  unfold callValued
  split
  · have fold : ∀ (l : List (Nat × TableTarget)) (c : TableCall) (t : State σ),
        ∀ n ∈ t.nodes, n ∈ (l.foldl (storedStep info.site c) t).nodes := by
      intro l c
      induction l with
      | nil => exact fun _ _ hn => hn
      | cons x l ih =>
        intro t n hn
        refine ih _ n ?_
        unfold storedStep
        split
        · split
          · exact addNode_keeps _ _ _ _ n hn
          · exact hn
        · exact hn
    exact fold _ _ _
  · exact fun _ h => h

/-- A clause the continuation adds holds in the frame of the state's values
where its counted form holds at the return. -/
theorem contract_clause (hmap : ReadMapMeans) (hl : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind}
    {c : Contract} {s body : Stated} {m : ReadMap} {avoid : List String} {f g : RelFrame σ.toRelSetting}
    (source : MapSource σ.toRelSetting ctx k s) (rewritten : s.checkedValues σ m avoid = some body)
    (reads : ∀ u ∈ s.readUses, ∃ physical selected, u.ContractSource σ c f physical selected)
    (agrees : ∀ h, CountHistory σ c f h → ReadMapAgrees σ m s { f with history := h } g)
    (holds : Holds σ.toRelSetting f (s.withCounts (contractCount σ c f))) : Holds σ.toRelSetting g body := by
  obtain ⟨h, revalidated⟩ := countHistory_exists hl c f
  exact (hmap σ ctx k m s body avoid _ g hl source rewritten (agrees h revalidated)).1
    ((ReadMapProof.contract_holds hl (ReadMapProof.shaped_source hl source) revalidated reads).1 holds)

/-- Adding the selected clauses changes no value of the state that
read them. Keep the supplied valuation visible to the caller. -/
theorem continuation_at (hmap : ReadMapMeans) {st : State σ} {info : CallInfo σ}
    {a a' : ArrivalAt σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {w' : SValuation} (hl : StateLaws σ) (hf : info.formedIn st = true)
    (hres : ResultEntry σ info result)
    (hsrc : CallReadSources σ st info v (returnFrame σ params result a.store a'.store a'.history))
    (hpost : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (hinv : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (hc' : CoversUnder σ (callReadMap σ st info).1 a' w')
    (checks : CheckedReturns st (callReadMap σ st info).1 info (callReadMap σ st info).2 a' w')
    (lookup : let s := (callReadMap σ st info).1
              let g := frameOf σ s (evalAll σ w' s) a'.entry a'.store a'.history
              ∃ e, g.lookup info.result = some e ∧ e.held = result.held ∧ e.ty = result.ty)
    (hag : ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ (callReadMap σ st info).2
      (returnFrame σ params result a.store a'.store a'.history)
      (frameOf σ (callReadMap σ st info).1 (evalAll σ w' (callReadMap σ st info).1)
        a'.entry a'.store a'.history) info.contract c) :
    (callContinuation σ st info).nodes = (callReadMap σ st info).1.nodes ∧
      CoversUnder σ (callContinuation σ st info) a' w' := by
  obtain ⟨er, her, herh, hert⟩ := lookup
  have hrn : result.name = info.contract.result := hres.1
  have hfl : (returnFrame σ params result a.store a'.store a'.history).lookup info.contract.result =
      some result := by
    rw [← hrn]
    exact returnFrame_lookup_result σ params result a.store a'.store a'.history
  have hformed : info.clausesFormed = true := by
    simp only [CallInfo.formedIn, Bool.and_eq_true] at hf
    exact hf.2.1
  have hclauses := hformed
  simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at hformed
  have hP : ∀ e ∈ info.contract.ensures, ∀ body,
      (e.atResult info.contract.result).1.checkedValues σ (callReadMap σ st info).2
          (((e.atResult info.contract.result).2.map fun v => (info.result, v)).toList.map Prod.fst) =
        some body →
      RouteSelected ((e.atResult info.contract.result).2.map fun v => (info.result, v))
          (frameOf σ (callReadMap σ st info).1 (evalAll σ w' (callReadMap σ st info).1)
            a'.entry a'.store a'.history) →
        Holds σ.toRelSetting (frameOf σ (callReadMap σ st info).1 (evalAll σ w' (callReadMap σ st info).1)
          a'.entry a'.store a'.history) body := by
    intro e he body hb hsel
    have hexit := hpost e he
    have hcm := List.mem_append_left (info.carriedPosts.map fun s => ((s, none) : Stated × Option String))
      (List.mem_map_of_mem (f := fun e : Ensures => e.atResult info.contract.result) he)
    have hag := hag _ hcm
    have hreads := hsrc (e.atResult info.contract.result).1 (e.atResult info.contract.result).2 hcm
    have hfe := hformed.1 e he
    revert hb hsel hexit hag hreads
    cases hat : e.atResult info.contract.result with
    | mk s tag =>
      intro hb hsel hexit hag hreads
      have hms : MapSource σ.toRelSetting info.returnCtx .postcondition s :=
        Or.inr (Or.inl ⟨rfl, e, info.contract.result, info.resultTy, rfl, hfe, by rw [hat]⟩)
      cases tag with
      | none =>
        exact contract_clause hmap hl hms hb (fun u hu => ⟨_, _, hreads u hu⟩)
          (hag (fun _ hv => by cases hv) _ body hb) hexit
      | some vr =>
        have hsg : evalRel σ.toRelSetting
            (frameOf σ (callReadMap σ st info).1 (evalAll σ w' (callReadMap σ st info).1)
              a'.entry a'.store a'.history) (.isV (.name info.result) false vr) = some true := hsel
        have hsf : evalRel σ.toRelSetting (returnFrame σ params result a.store a'.store a'.history)
            (.isV (.name info.contract.result) false vr) = some true := by
          rw [isV_name_same rfl rfl hfl her herh hert]
          exact hsg
        exact contract_clause hmap hl hms hb (fun u hu => ⟨_, _, hreads u hu⟩)
          (hag (fun x hx => by cases hx; exact hsf) _ body hb) (hexit hsf)
  have hI : ∀ s ∈ info.carriedPosts, ∀ body,
      s.checkedValues σ (callReadMap σ st info).2 ([] : List String) = some body →
      Holds σ.toRelSetting (frameOf σ (callReadMap σ st info).1 (evalAll σ w' (callReadMap σ st info).1)
        a'.entry a'.store a'.history) body := by
    intro s hs body hb
    have hcm := List.mem_append_right (info.contract.ensures.map fun e => e.atResult info.contract.result)
      (List.mem_map_of_mem (f := fun s : Stated => ((s, none) : Stated × Option String)) hs)
    exact contract_clause hmap hl (mapSource_of_mem_carriedPosts hclauses hs) hb
      (fun u hu => ⟨_, _, hsrc s none hcm u hu⟩) (hag _ hcm (fun _ hv => by cases hv) _ body hb) (hinv s hs)
  exact coversUnder_callContinuation hc' checks hP hI

end StateProof
end Kernel
