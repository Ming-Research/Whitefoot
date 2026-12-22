import Whitefoot.StateProof.Basics

/-!
# Piece 9 of part L8's proofs: a call's return (#902)

`callContinuationCovered_of` proves `CallContinuationCovered` from piece
4's `ReadMapMeans` and the statements of pieces 9a and 9b,
`CallWritesCovered` and `CallReadMapAgrees`, each the premise of an
implication. It reads the lemmas of `StateProof/Basics.lean` directly.
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what each piece proves and what it may take.

## The facts a continuation adds

The continuation's last two folds add facts only: each written
postcondition and each type invariant REL-3 gives as a postcondition, read
over the state's values (`State.addMapped`). A fact changes neither the
nodes, the roots nor the joins of a state, so the frame of the state's
values is the same before and after it (`evalAll_of_nodes`), and a state
that covers an arrival still covers it where the new fact holds in that
frame whenever its condition and route hold (`coversUnder_addMapped`).
-/

namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## States with the same nodes -/

/-- Two states with the same nodes have the same contents under a
valuation: a node's content reads only the nodes and their types. -/
theorem evalAll_of_nodes (v : SValuation) {st st' : State σ} (h : st.nodes = st'.nodes) :
    evalAll σ v st = evalAll σ v st' := by
  have ht : st.tyOf = st'.tyOf := by
    funext x
    unfold State.tyOf State.node?
    rw [h]
  unfold evalAll
  rw [h, ht]

/-- Two states with the same nodes have the same frame of values. -/
theorem frameOf_of_nodes (v : SValuation) {st st' : State σ} (h : st.nodes = st'.nodes)
    (entry now : Store) (history : σ.History) :
    frameOf σ st (evalAll σ v st) entry now history = frameOf σ st' (evalAll σ v st') entry now history := by
  unfold frameOf
  rw [evalAll_of_nodes v h, h]

/-! ## Adding a fact -/

theorem addFact_nodes_eq (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : (st.addFact id c s src route).nodes = st.nodes := by
  unfold State.addFact
  split <;> rfl

theorem addRead_nodes_eq (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : (st.addRead id c s src route).nodes = st.nodes := by
  unfold State.addRead
  split
  · exact addFact_nodes_eq st id c s src route
  · rfl

theorem addMapped_nodes_eq (st : State σ) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) : (st.addMapped id s m src route).nodes = st.nodes := by
  unfold State.addMapped
  cases s.checkedValues σ m (route.toList.map Prod.fst) with
  | none => rfl
  | some body => exact addRead_nodes_eq st id [] body src route

/-- What a new fact must give a covering valuation: where its condition
holds, its clause holds in the frame of the state's values wherever its
route test does, and a fact of a value's type names values with contents. -/
def NewFactHolds (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (id : String) (c : Cond) (s : Stated) (src : FactSource) (route : Option (String × String)) : Prop :=
  v.holds c = true →
    (({ id, cond := c, stated := s, source := src, route } : Fact).Selected
        (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
      Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) s) ∧
    (src = .type → ∀ x ∈ s.names, st.isVal x = true → (contentIn (evalAll σ v st) x).isSome = true)

theorem coversUnder_addFact {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {c : Cond} {s : Stated} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v) (hnew : NewFactHolds σ st a v id c s src route) :
    CoversUnder σ (st.addFact id c s src route) a v := by
  unfold State.addFact
  split
  · exact hc
  · obtain ⟨ht, hp, hch, hr, hf⟩ := hc
    refine ⟨ht, hp, hch, hr, ?_⟩
    intro fact hm ha
    rcases List.mem_append.1 hm with hm | hm
    · exact hf fact hm ha
    · rw [List.mem_singleton] at hm
      subst hm
      exact hnew ha

theorem coversUnder_addRead {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {c : Cond} {s : Stated} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v) (hnew : NewFactHolds σ st a v id c s src route) :
    CoversUnder σ (st.addRead id c s src route) a v := by
  unfold State.addRead
  split
  · exact coversUnder_addFact hc hnew
  · exact hc

/-- A mapped clause added as a fact keeps a covered arrival covered where
the clause over the state's values holds whenever its route test does. -/
theorem coversUnder_addMapped {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {s : Stated} {m : ReadMap} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v)
    (hnew : ∀ body, s.checkedValues σ m (route.toList.map Prod.fst) = some body →
      NewFactHolds σ st a v id [] body src route) :
    CoversUnder σ (st.addMapped id s m src route) a v := by
  unfold State.addMapped
  cases hb : s.checkedValues σ m (route.toList.map Prod.fst) with
  | none => exact hc
  | some body => exact coversUnder_addRead hc (hnew body hb)

/-- A fold that keeps a state's nodes and keeps a covered arrival covered,
at each step of its list from a state with the first state's nodes, keeps
it covered. -/
theorem coversUnder_foldl {α : Type} {a : ArrivalAt σ} {v : SValuation} (st0 : State σ)
    (g : State σ → α → State σ) :
    ∀ (l : List α), (∀ s x, x ∈ l → s.nodes = st0.nodes ∧ CoversUnder σ s a v →
      (g s x).nodes = st0.nodes ∧ CoversUnder σ (g s x) a v) →
    ∀ (s : State σ), s.nodes = st0.nodes ∧ CoversUnder σ s a v →
      (l.foldl g s).nodes = st0.nodes ∧ CoversUnder σ (l.foldl g s) a v
  | [], _, _, h => h
  | x :: l, hg, s, h => by
    rw [List.foldl_cons]
    exact coversUnder_foldl st0 g l (fun s y hy => hg s y (List.mem_cons_of_mem _ hy)) (g s x)
      (hg s x List.mem_cons_self h)

theorem mem_of_mem_zipIdx {α : Type} {x : α} {k : Nat} :
    ∀ {l : List α} {n : Nat}, (x, k) ∈ l.zipIdx n → x ∈ l
  | [], _, h => by simp at h
  | y :: l, n, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx h)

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

/-- The continuation covers an arrival the state of its reads covers,
where each postcondition it adds, read over that state's values, holds in
the frame of those values whenever its route does, and so does each type
invariant REL-3 gives as a postcondition. -/
theorem coversUnder_callContinuation {st : State σ} {info : CallInfo σ} {a : ArrivalAt σ}
    {w : SValuation} (hc : CoversUnder σ (callReadMap σ st info).1 a w)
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
    rw [hrm] at hc hpost hinv
    dsimp only at hc hpost hinv ⊢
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
        exact ⟨(addMapped_nodes_eq _ _ _ _ _ _).trans hn,
          coversUnder_addMapped hcs fun b hb => newFactHolds_call hn (hp b hb)⟩

/-! ## The assembly

`CallContinuationCovered` from the two statements of pieces 9a and 9b and
piece 4's `ReadMapMeans`. The writes give a valuation covering the state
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
  rw [RelSubst.evalRel_isV, RelSubst.evalRel_isV, hrf, hrg]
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

theorem callContinuationCovered_of (hmap : ReadMapMeans) (hwrites : CallWritesCovered)
    (hreads : CallReadMapAgrees) : CallContinuationCovered := by
  intro σ st info a a' v params result hl hwf hf hc hret hargs hres hpost hinv
  obtain ⟨w, hcw, hkw, hnw⟩ := hwrites σ st info a a' v params result hl hwf hf hc hret
  obtain ⟨w', hc', hk', hcontent, ⟨er, her, herh, hert⟩, hag⟩ :=
    hreads σ st info a a' v w params result hl hwf hf hc hret hargs hres hcw hkw hnw
  have hrn : result.name = info.contract.result := hres.1
  have hfl : (returnFrame σ params result a.store a'.store a'.history).lookup info.contract.result =
      some result := by
    rw [← hrn]
    exact returnFrame_lookup_result σ params result a.store a'.store a'.history
  have hformed : info.clausesFormed = true := by
    simp only [CallInfo.formedIn, Bool.and_eq_true] at hf
    exact hf.2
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
    have hag := hag _ (List.mem_append_left _ (List.mem_map_of_mem he))
    have hfe := hformed.1 e he
    revert hb hsel hexit hag
    cases hat : e.atResult info.contract.result with
    | mk s tag =>
      intro hb hsel hexit hag
      have hms : MapSource σ.toRelSetting info.returnCtx .postcondition s :=
        Or.inr (Or.inl ⟨rfl, e, info.contract.result, info.resultTy, rfl, hfe, by rw [hat]⟩)
      cases tag with
      | none =>
        exact (hmap σ info.returnCtx .postcondition _ s body _ _ _ hl hms hb
          (hag (fun _ hv => by cases hv) _ body hb)).1 hexit
      | some vr =>
        have hsg : evalRel σ.toRelSetting
            (frameOf σ (callReadMap σ st info).1 (evalAll σ w' (callReadMap σ st info).1)
              a'.entry a'.store a'.history) (.isV (.name info.result) false vr) = some true := hsel
        have hsf : evalRel σ.toRelSetting (returnFrame σ params result a.store a'.store a'.history)
            (.isV (.name info.contract.result) false vr) = some true := by
          rw [isV_name_same rfl rfl hfl her herh hert]
          exact hsg
        exact (hmap σ info.returnCtx .postcondition _ s body _ _ _ hl hms hb
          (hag (fun x hx => by cases hx; exact hsf) _ body hb)).1 (hexit hsf)
  have hI : ∀ s ∈ info.carriedPosts, ∀ body,
      s.checkedValues σ (callReadMap σ st info).2 ([] : List String) = some body →
      Holds σ.toRelSetting (frameOf σ (callReadMap σ st info).1 (evalAll σ w' (callReadMap σ st info).1)
        a'.entry a'.store a'.history) body := by
    intro s hs body hb
    exact (hmap σ info.returnCtx .postcondition _ s body _ _ _ hl (mapSource_of_mem_carriedPosts hclauses hs) hb
      (hag _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun s => (s, none)) hs))
        (fun _ hv => by cases hv) _ body hb)).1 (hinv s hs)
  obtain ⟨hcont, hcov⟩ := coversUnder_callContinuation hc' hP hI
  refine ⟨w', hcov, fun n hn => (hkw n hn).trans (hk' n hn), ?_⟩
  rw [evalAll_of_nodes w' hcont]
  exact hcontent

end StateProof
end Kernel
