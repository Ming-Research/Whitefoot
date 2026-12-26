import Whitefoot.DescribeProof.Forms.Carrying
import Whitefoot.DescribeProof.Forms.EdgeEnd
import Whitefoot.DescribeProof.Forms.Opening
import Whitefoot.DescribeProof.Forms.RootNames
import Whitefoot.DescribeProof.StartedCalls

/-!
# The roots at the end of an edge (part L8, #2025)

`Closes` asks of the roots an edge's acts leave where they stand and which of
them the state at the next point has. An act gives the state only roots that are
bindings of their own, but at an atomic statement's first row (`closed_roots`).
So each root is at its own binding, or was a root at the row (`end_places`). The
state at the point the edge goes to has none but those the edge leaves
(`edge_next`), by the way of the code along the edge (`legs_narrows`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof

/-! ## Which roots acts give -/

section Acts

variable {σ : StateSetting}

/-- A counted loop's test leaves the roots. -/
theorem binder_roots (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) (x upper : String) (inside : Bool)
    (site : String) : (st.binderEdge x upper inside site).roots = st.roots := by
  have values := Extend.valuesFor_inv laws (Extend.wellFormed_iff.1 wf) [x, upper] (fun _ => none) (some [])
  unfold State.binderEdge
  generalize st.valuesFor [x, upper] (fun _ => none) (some []) = r at values ⊢
  obtain ⟨T, m⟩ := r
  dsimp only
  split
  · rw [addFact_roots]
    exact values.quiet.roots
  · exact values.quiet.roots

/-- After acts that open no other place's root, each root is a binding of its own
or has the name of one that was there. -/
theorem closed_roots (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, Opening.Closed acts →
    st.WellFormed = true → st.actsFormed acts = true →
    ∀ r ∈ (st.applyAll acts).roots, referentBinding r.1 = none ∨ ∃ r' ∈ st.roots, r'.1 = r.1
  | [], _, _, _, _, r, mem => .inr ⟨r, mem, rfl⟩
  | act :: acts, st, closed, wf, formed, r, mem => by
    have formed' := formed
    simp only [State.actsFormed, Bool.and_eq_true] at formed'
    have whole : (st.perform act).WellFormed = true := acts_wellFormed (acts := [act]) laws wf (by
      simp only [State.actsFormed, formed'.1, Bool.and_self])
    rcases closed_roots laws (fun x mem => closed x (List.mem_cons_of_mem _ mem)) whole formed'.2 r mem with
      own | ⟨r', mem', eq⟩
    · exact .inl own
    rw [← eq]
    have shut := closed act List.mem_cons_self
    by_cases rootless : rooting act = false
    · exact .inr (act_roots rootless st r' mem')
    cases act with
    | declare x root v ver =>
      rcases declare_roots st x root v ver r' mem' with same | old
      · rw [same]
        refine .inl ?_
        simpa [Opening.opening] using shut
      · exact .inr ⟨r', old, rfl⟩
    | atomic => cases shut
    | constant => cases shut
    | leave root => exact .inr ⟨r', (List.mem_filter.1 (show r' ∈ st.roots.filter (·.1 != root) from mem')).1, rfl⟩
    | binder x upper inside site =>
      refine .inr ⟨r', ?_, rfl⟩
      rw [← binder_roots laws wf x upper inside site]
      exact mem'
    | _ => exact absurd rfl rootless

end Acts

section Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs out : SValuation → Prop} {e : SymEdge (R.setting src)}
  {made : List (Act (R.setting src))} {roots : List String} {a : ArrivalAt (R.setting src)}

/-- The state at the point an edge goes to has none but the roots the edge
leaves. -/
theorem edge_next (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e.call = none)
    (noExit : e.exit = none) (acts : e.acts = made ++ roots.map Act.leave)
    (early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos) :
    ∃ T, R.stateAt src (SPt.of e.dst) = some T ∧ ∀ x ∈ T.roots, ∃ y ∈ (st0.applyAll e.acts).roots, y.1 = x.1 := by
  obtain ⟨hf, source, live⟩ := edge_live accepts reads h.caller h.state h.fn_ edge_ noExit
  have route := edge_route accepts reads hf live noCall
  rw [source] at route
  obtain ⟨gone, perm, legs⟩ := route_legs route made _ acts early
  have all : AllLeave gone := fun x mem => by
    obtain ⟨root, _, eq⟩ := List.mem_map.1 (perm.mem_iff.1 mem)
    exact ⟨root, eq.symm⟩
  obtain ⟨T, state, narrow⟩ := legs_narrows laws formed (accepted_wellFormed R src accepts reads laws)
    (stated_or_stays accepts reads) legs h.state all
  refine ⟨T, state, fun x mem => ?_⟩
  obtain ⟨ver, there⟩ := narrow.roots x mem
  refine ⟨(x.1, ver), ?_, rfl⟩
  rw [acts, State.applyAll_append, ← leaves_perm perm all]
  exact there

/-- The acts an edge begins with open no other place's root, but at an atomic
statement's first row. -/
theorem made_closed (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (away : prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0) {rest : List (Act (R.setting src))}
    (acts : e.acts = made ++ rest) : Opening.Closed made := fun x mem =>
  Opening.symEdges_shut _ _ _ away e edge_ x (by rw [acts]; exact List.mem_append_left _ mem)

/-- Each root the acts leave is at its own binding, or outside the activation. -/
theorem end_places (h : Here R src m prior s f strand fn s0 st0 inputs) (kept : OthersKeep R src env m prior)
    (laws : StateLaws (R.setting src)) (closed : Opening.Closed made) (formed : st0.actsFormed made = true)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r) :
    OwnPlaces f.readAct (st0.applyAll made) a := by
  intro r mem p at_ x root
  rw [places] at at_
  rcases closed_roots laws closed h.wellFormed formed r mem with own | ⟨r', mem', eq⟩
  · rw [reading_place own] at at_
    obtain rfl := Option.some.inj at_
    exact (Root.binding.inj root).2
  · rw [← eq] at at_ ⊢
    have is := kept.placed s f h.ready st0 h.state r' mem' p at_ (.inl ⟨x, root⟩)
    rw [is] at root
    exact (Root.binding.inj root).2

end Edge

end FormsProof

end Kernel
