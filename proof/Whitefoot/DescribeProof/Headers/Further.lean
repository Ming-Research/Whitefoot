import Whitefoot.DescribeProof.ClauseReads.RootsLive
import Whitefoot.DescribeProof.Headers.Placing
import Whitefoot.DescribeProof.Headers.Records

/-!
# What a further iteration keeps but for contents (part L8, #2183)

The acts of a further iteration's edge leave each root of the header where the
stretch since its last visit left it (`next_places`). So the counter's root, which
is also the root of its next value, is at one place at both (`next_binder`).
-/

namespace Kernel.DescribeProof.Headers

open StateProof FormsProof _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {act : ActId} {q e p : SPt}
  {acts eacts : List (Act (R.setting src))} {i : HeaderInfo} {est st : State (R.setting src)}
  {visited ms : List (Machine SourcePt)} {previous a a' : ArrivalAt (R.setting src)}
  {earlier inputs out : SValuation → Prop}

/-- Each root of the header has a place at the last visit, and the same one at the
end of a further iteration's edge. -/
theorem next_places (covered : StepStaysCovered) (h : DescribePremises w permits src env start received)
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (since : R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs) {r : String}
    (has : i.hasRoot (est.applyAll eacts) r) : ∃ z, previous.place r = some z ∧ a'.place r = some z := by
  have within := next_edge h.reads into next
  have inside := since_inside h.reads into since (.inr within)
  obtain ⟨_, _, _, some_⟩ := next_keeps covered h into stateE next state taken since
  obtain ⟨Q, u, stateQ, _, covers⟩ := run_valued covered h (traced_run (since_visit since))
  obtain ⟨nexts, _, wf, formed, _⟩ := RootsLive.header_formed h into stateE
  have made := header_state h into stateE stateQ
  obtain ⟨kept, binder⟩ := RootsLive.header_keeps h.laws (R.derives src) wf formed
  have root : (Q.rootVer r).isSome = true := by
    rw [made]
    rcases has with ⟨ver, mem⟩ | ⟨b, counted, rfl⟩
    · exact kept.roots r (Option.isSome_iff_ne_none.2 (lookup_ne_none _ mem))
    · exact (binder b counted).2
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 root
  obtain ⟨z, at_, _⟩ := covers.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ found)
  have there := since_places covered h into stateQ inside root at_
  exact ⟨z, at_, acts_place taken some_
    (body_shuts h.accepts h.reads h.laws into stateQ root (.inl (.inr (.inr (.inr (.inr next))))) (.inr within) rfl)
    there⟩

/-- The counter's next value is at the counter's own root. -/
theorem next_binder (covered : StepStaysCovered) (h : DescribePremises w permits src env start received)
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (since : R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs) :
    BinderHolds (R.setting src) i (est.applyAll eacts) a' true := by
  intro b hb
  have hb : i.counted = some b := hb
  obtain ⟨z, _, now⟩ := next_places covered h into stateE next state taken since (.inr ⟨b, hb, rfl⟩)
  have own := RootsLive.counter_next h.reads (RootsLive.into_listed h.reads into fun eq => by cases eq) b hb
  refine ⟨z, z, now, ?_, rfl⟩
  show a'.place b.next = some z
  rw [own]
  exact now

/-- The counter's root holds a value at the last visit. -/
theorem visit_counter (covered : StepStaysCovered) (h : DescribePremises w permits src env start received)
    (into : SymCode.into (R.symbolic src) q = .header e eacts i)
    (since : R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs) {b : Counted}
    (counted : i.counted = some b) :
    ∃ z v, previous.place b.root = some z ∧ previous.store.get? z = some (.owned v) :=
  RootsLive.counter_runs h covered into counted (traced_run (since_visit since)) .header

end Kernel.DescribeProof.Headers
