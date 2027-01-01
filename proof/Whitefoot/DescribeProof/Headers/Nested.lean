module

public import Whitefoot.DescribeProof.Headers.Carry

/-!
# Induction through nested loop visits (part L8, #2265)

At a point of an inner loop, remember a stretch from its header with the
induction hypothesis at that visit. This gives the hypothesis needed at an
inner back edge, without assuming anything about later iterations.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof FormsProof _root_.Kernel.DescribeProof.Formed RootsLive

variable {R : Reader} {src : SourceProgram} {s : StrandId} {act : ActId}
  {q p e : SPt} {eacts : List (Act (R.setting src))} {i : HeaderInfo}
  {visited ms : List (Machine SourcePt)} {previous a : ArrivalAt (R.setting src)}
  {earlier inputs : SValuation → Prop}

/-- Each enclosing loop strictly inside q has already had a visit in
this stretch, with P at the most recent one. -/
def Nested (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) (q : SPt)
    (P : SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop)
    (ms : List (Machine SourcePt)) (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  ∀ {r e acts h}, SymCode.into (R.symbolic src) r = .header e acts h → InBody R src q r → InBody R src r p →
    ∃ seen b before, R.Since src s act (· ≠ r) r seen b before ms p a inputs ∧ P r b before

theorem nested_induction (reads : R.Reads src) (into : SymCode.into (R.symbolic src) q = .header e eacts i)
    (P : SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop)
    (start : P q previous earlier)
    (step : ∀ {ms p r a b before after}, p = q ∨ InBody R src q p → InBody R src q r →
      SymStep (R.symbolic src) (R.derives src) p a before r b after → R.Run src r b after →
      P p a before → Nested R src s act q P ms p a before → P r b after)
    (returned : ∀ {p r a a1 a2 b before args after}, p = q ∨ InBody R src q p → InBody R src q r →
      SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 r b after → R.Run src r b after →
      P p a before → P r b after)
    (settles : ∀ {p} {a b : ArrivalAt (R.setting src)} {inputs}, b.entry = a.entry → b.place = a.place → b.took = a.took →
      P p a inputs → P p b inputs)
    (since : R.Since src s act (InBody R src q) q visited previous earlier ms p a inputs) :
    P p a inputs ∧ Nested R src s act q P ms p a inputs := by
  induction since with
  | visit traced =>
    refine ⟨start, ?_⟩
    intro r e' acts h inner within back
    obtain ⟨f, _, pos, rfl, _⟩ := loop_header reads into
    obtain ⟨g, _, pos', rfl, _⟩ := loop_header reads inner
    have eq : pos = pos' := within.1.2.1.eq_of_length (Nat.le_antisymm within.1.2.1.length_le back.1.2.1.length_le)
    have name : g.name = f.name := within.1.1
    exfalso
    apply within.ne
    simp [headerPt, name, eq]
  | along ms p r a b before after past edge run within ih =>
    refine ⟨step (since_ends past) within edge run ih.1 ih.2, ?_⟩
    intro y e' acts h inner inside here
    rcases body_edge reads inner (edge_of_step edge) here with rfl | there
    · exact ⟨ms, a, before, .along ms _ r a b before after (.visit (since_traced past)) edge run here.ne, ih.1⟩
    · obtain ⟨seen, z, prior, stretch, ok⟩ := ih.2 inner inside there
      exact ⟨seen, z, prior, .along ms p r a b before after stretch edge run here.ne, ok⟩
  | returned ms p r a b before after a1 args a2 past edge ended within ih =>
    have run := return_run (traced_run (since_traced past)) edge
    refine ⟨returned (since_ends past) within edge run ih.1, ?_⟩
    intro y e' acts h inner inside here
    obtain ⟨pre, info, post, at_⟩ := return_into edge
    rcases body_edge reads inner (p := p) (.inl (by rw [at_]; exact List.mem_singleton.2 rfl)) here with rfl | there
    · exact ⟨ms, a, before, .returned ms _ r a b before after a1 args a2 (.visit (since_traced past)) edge ended
        here.ne, ih.1⟩
    · obtain ⟨seen, z, prior, stretch, ok⟩ := ih.2 inner inside there
      exact ⟨seen, z, prior, .returned ms p r a b before after a1 args a2 stretch edge ended here.ne, ok⟩
  | later m ms p a inputs _ ih =>
    refine ⟨ih.1, ?_⟩
    intro y e' acts h inner inside here
    obtain ⟨seen, z, prior, stretch, ok⟩ := ih.2 inner inside here
    exact ⟨seen, z, prior, .later m ms p a inputs stretch, ok⟩
  | settles m prior f a inputs _ ready same settled valid took ih =>
    refine ⟨settles settled.1 settled.2.1 took ih.1, ?_⟩
    intro y e' acts h inner inside here
    obtain ⟨seen, z, before, stretch, ok⟩ := ih.2 inner inside here
    exact ⟨seen, z, before, .settles m prior f a inputs stretch ready same settled valid took, ok⟩

end Kernel.DescribeProof.Headers
