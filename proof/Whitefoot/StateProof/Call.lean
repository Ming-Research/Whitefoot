module

public import Whitefoot.StateProof.Basics
public import Whitefoot.StateProof.ReadMap

/-!
# Piece 9 of part L8's proofs: a call's return (#902)

`return_facts_hold` proves from piece 4's `ReadMapMeans` that every clause a
call's continuation takes up holds in the frame of the return's reads
(`ReturnFactsHold`). `StateProof/MeasureInputs.lean` joins it with the writes
(`CallWritesCovered`), the reads (`CallReadMapAgrees`) and the private operands
of the returned measures, and proves `CallContinuationCovered`
(`callContinuationCovered`).
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what each piece proves and what it may take.
-/

@[expose] public section


namespace Kernel
namespace StateProof

variable {σ : StateSetting}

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
    NewFactHolds σ s a w id c body .call route := by
  intro _
  rw [frameOf_of_nodes w hn a.entry a.store a.history]
  exact ⟨h, fun hsrc => by cases hsrc⟩

/-! ## The clauses at the return

A clause the return frame holds then holds over the state's values
(`ReadMapMeans`), where each clause reads what it reads in the frame of the
return (`CallReadMapAgrees`). -/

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

/-- The clauses required of the frame used to install return facts.
The result tag is tested in that same frame. -/
def ReturnFactsHold (info : CallInfo σ) (m : ReadMap) (g : RelFrame σ.toRelSetting) : Prop :=
  (∀ e ∈ info.contract.ensures, ∀ body,
      (e.atResult info.contract.result).1.checkedValues σ m
          (((e.atResult info.contract.result).2.map fun v => (info.result, v)).toList.map Prod.fst) =
        some body →
      RouteSelected ((e.atResult info.contract.result).2.map fun v => (info.result, v))
          g →
        Holds σ.toRelSetting g body) ∧
  (∀ s ∈ info.carriedPosts, ∀ body,
      s.checkedValues σ m ([] : List String) = some body →
      Holds σ.toRelSetting g body)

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

theorem return_facts_hold (hmap : ReadMapMeans) {st : State σ} {info : CallInfo σ}
    {a a' : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {v w' : SValuation} {t : State σ} {m : ReadMap} (hl : StateLaws σ) (hf : info.formedIn st = true)
    (hres : ResultEntry σ info result)
    (hsrc : CallReadSources σ st info v (returnFrame σ params result a.store a'.store a'.history))
    (hpost : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (hinv : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (lookup : let s := t
              let g := frameOf σ s (evalAll σ w' s) a'.entry a'.store a'.history
              ∃ e, g.lookup info.result = some e ∧ e.held = result.held ∧ e.ty = result.ty)
    (hag : ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m
      (returnFrame σ params result a.store a'.store a'.history)
      (frameOf σ t (evalAll σ w' t)
        a'.entry a'.store a'.history) info.contract c) :
    ReturnFactsHold info m (frameOf σ t (evalAll σ w' t) a'.entry a'.store a'.history) := by
  let g := frameOf σ t (evalAll σ w' t) a'.entry a'.store a'.history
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
      (e.atResult info.contract.result).1.checkedValues σ m
          (((e.atResult info.contract.result).2.map fun v => (info.result, v)).toList.map Prod.fst) =
        some body →
      RouteSelected ((e.atResult info.contract.result).2.map fun v => (info.result, v))
          g →
        Holds σ.toRelSetting g body := by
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
            g (.isV (.name info.result) false vr) = some true := hsel
        have hsf : evalRel σ.toRelSetting (returnFrame σ params result a.store a'.store a'.history)
            (.isV (.name info.contract.result) false vr) = some true := by
          rw [isV_name_same rfl rfl hfl her herh hert]
          exact hsg
        exact contract_clause hmap hl hms hb (fun u hu => ⟨_, _, hreads u hu⟩)
          (hag (fun x hx => by cases hx; exact hsf) _ body hb) (hexit hsf)
  have hI : ∀ s ∈ info.carriedPosts, ∀ body,
      s.checkedValues σ m ([] : List String) = some body →
      Holds σ.toRelSetting g body := by
    intro s hs body hb
    have hcm := List.mem_append_right (info.contract.ensures.map fun e => e.atResult info.contract.result)
      (List.mem_map_of_mem (f := fun s : Stated => ((s, none) : Stated × Option String)) hs)
    exact contract_clause hmap hl (mapSource_of_mem_carriedPosts hclauses hs) hb
      (fun u hu => ⟨_, _, hsrc s none hcm u hu⟩) (hag _ hcm (fun _ hv => by cases hv) _ body hb) (hinv s hs)
  exact ⟨hP, hI⟩

end StateProof
end Kernel
