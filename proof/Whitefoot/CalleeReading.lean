module

public import Whitefoot.CalleeWaiting

/-! # A call made in a member on behalf of an enclosing function

The physical caller and the body being read have different slots.
Use the body's table throughout, including at the time of issue. -/

@[expose] public section


namespace Kernel.CalleeRows

open DescribeProof.MemberStacks

variable {c : Started SiteCode} {E : Env → Prop} {s y : StrandId} {a d owner : ActId}
  {x X : Strand SourcePt} {v : Option Kernel.Begun} {ty : SourceTyping}

theorem line_origin {m : Machine SourcePt} (shape : FrameReach.Struct m)
    {fuel : Nat} {g : Frame SourcePt} (mem : g ∈ m.frameLine fuel s) : g.act.1 = g.origin := by
  induction fuel generalizing s with
  | zero => simp [Machine.frameLine] at mem
  | succ k ih =>
    cases look : m.strand? s with
    | none => simp [Machine.frameLine, look] at mem
    | some st =>
      simp only [Machine.frameLine, look] at mem
      rcases List.mem_append.mp mem with here | more
      · exact shape.org st (List.mem_of_find?_eq_some look) g here
      · split at more
        · exact ih more
        · cases more

/-- Follow member readings down the complete line, including the waiting
starter. A plain frame reads its own activation and ends the search. -/
private theorem pass {f : Frame SourcePt} {fs : Frames} (ch : Chain c (f :: fs))
    (org : ∀ g ∈ f :: fs, g.act.1 = g.origin) (inside : y <+: a.1) (read : f.readAct = a)
    (present : ∃ g ∈ (f :: fs).filter (fun g => y.isPrefixOf g.origin), g.act = a) :
    (((f :: fs).filter fun g => y.isPrefixOf g.origin).takeWhile
      (·.act != a)).all (·.point.memberRole) = true := by
  induction fs generalizing f with
  | nil =>
    obtain ⟨g, mem, eq⟩ := present
    obtain ⟨here, pre⟩ := List.mem_filter.mp mem
    obtain rfl := List.mem_singleton.mp here
    simp [pre, eq]
  | cons next rest ih =>
    by_cases same : f.act = a
    · have pre := List.isPrefixOf_iff_prefix.mpr (show y <+: f.origin by
        rw [← org f List.mem_cons_self, same]; exact inside)
      simp [pre, same]
    have role : f.point.memberOf ≠ none :=
      fun plain => same ((readAct_of_none plain).symm.trans read)
    have tail : ∃ g ∈ (next :: rest).filter (fun g => y.isPrefixOf g.origin), g.act = a := by
      obtain ⟨g, mem, eq⟩ := present
      obtain ⟨here, pre⟩ := List.mem_filter.mp mem
      exact ⟨g, List.mem_filter.mpr ⟨(List.mem_cons.mp here).resolve_left
        (fun e => same (e ▸ eq)), pre⟩, eq⟩
    have ok := ih ch.rest (fun g h => org g (List.mem_cons_of_mem _ h))
      ((ch.2.2.1 role next rest rfl).symm.trans read) tail
    rw [List.filter_cons]
    split
    · simp only [List.takeWhile_cons, bne_iff_ne.mpr same, ↓reduceIte,
        List.all_cons, Bool.and_eq_true]
      exact ⟨role_iff.mpr role, ok⟩
    · exact ok

/-- The reading activation is on the member line at issue. This also
allows it to be on another strand, reached through one or more starters. -/
theorem reading_selected {m n : Machine SourcePt} {env : Env} {h : Frame SourcePt}
    (shape : FrameReach.Struct m) (ok : Aligned m.members c m)
    (step : stepBy c env m s = some n) (head : rowFrame? m (.strand s) = some h)
    (read : h.readAct = a) (inside : y <+: h.origin)
    (present : ∃ g ∈ m.memberLine y s, g.act = a) :
    m.rowOf y s a h = true := by
  have pre : y <+: a.1 := by
    obtain ⟨g, mem, eq⟩ := present
    obtain ⟨here, sel⟩ := List.mem_filter.mp mem
    rw [← eq, line_origin shape here]
    exact List.isPrefixOf_iff_prefix.mp sel
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨_, ⟨st, look, live⟩, _⟩ := stepStrand_next_shape raw
  have chain := ok.line (m.strands.length + 1) look live
  have org : ∀ g ∈ m.frameLine (m.strands.length + 1) s, g.act.1 = g.origin :=
    fun _ mem => line_origin shape mem
  simp only [rowFrame?, look, Option.bind_some] at head
  split at head <;> try contradiction
  cases frames : st.frames with
  | nil => simp [frames] at head
  | cons f fs =>
    simp only [frames, List.head?_cons, Option.some.injEq] at head
    subst f
    unfold Machine.rowOf
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    refine ⟨⟨List.isPrefixOf_iff_prefix.mpr inside, present⟩, ?_⟩
    simp only [Machine.memberLine, Machine.frameLine, look, frames, List.cons_append]
      at present chain org ⊢
    exact pass chain org pre read present

theorem Issued.reading (i : Issued c E y a s v X) (inputs : Inputs c ty)
    (read : i.head.readAct = a) (inside : y <+: i.head.origin)
    (present : ∃ g ∈ i.before.memberLine y s, g.act = a) :
    v = some ⟨i.head.point, i.before, s⟩ :=
  i.recorded (reading_selected i.shape (i.ready inputs) i.step i.headAt read inside present)

/-- The issue witness refers to the reading activation's slot at the
end of the history. Neither table lookup is a premise. -/
theorem Trail.readingCall (history : Trail c E y a s x v) (inputs : Inputs c ty)
    (shorter : a.1.length < owner.1.length) (inside : y <+: owner.1)
    (edge : Edge owner d (actsOf x.frames)) (same : d.1 = owner.1) :
    ∃ X, ∃ i : Issued c E y a s v X, i.head.act = owner ∧
      (∃ p args ds q, i.ctl = .call p args ds q) ∧
      (i.head.readAct = a → (∃ g ∈ i.before.memberLine y s, g.act = a) →
        v = some ⟨i.head.point, i.before, s⟩) := by
  obtain ⟨_, X, i, physical, ctl⟩ := history.callHeld inputs (.inr shorter) inside edge same
  have home := i.shape.org i.st (List.mem_of_find?_eq_some i.look) i.head
    (by rw [i.ran.frames]; exact List.mem_cons_self)
  refine ⟨X, i, physical, ctl, fun read => i.reading inputs read ?_⟩
  rw [← home, physical]
  exact inside

#print axioms Trail.readingCall

end Kernel.CalleeRows
