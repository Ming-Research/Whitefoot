import Whitefoot.DescribeProof.ClauseReads.Invariants
import Whitefoot.DescribeProof.Headers.Apart
import Whitefoot.DescribeProof.Headers.Chain
import Whitefoot.DescribeProof.SavedPlaces.Further

/-!
# Both edges of a loop header [STATE-5, REF-1]

The input carries the places of live references. For an ordinary
root on a further iteration the preceding visit supplies the comparison
with the first arrival, including for the counter. The new header need
not yet cover the arrival.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Iterations Headers _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- At the end of a transfer the incoming references name their
places in the input version and the store. -/
def NamedInputs (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p st acts a b inputs out,
    (p, stateAt (R.symbolic src) (R.derives src) p, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    R.stateAt src p = some st → R.Traced src s act (m :: prior) p a inputs →
    ActsTaken (R.setting src) st acts a b inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v → PlacesNamed (st.applyAll acts) v b

/-- The same capacity comparison is needed at the current visit and
when the execution passes through an earlier covered header. -/
def GrowthInputs (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act q p e acts eacts i st est a b inputs out,
      SymCode.into (R.symbolic src) q = .header e eacts i → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
      R.stateAt src e = some est → R.stateAt src p = some st →
      R.Traced src s act ms p a inputs → ActsTaken (R.setting src) st acts a b inputs out →
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v →
        GrowthAt (est.applyAll eacts) (st.applyAll acts) i b v

theorem visits {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (inputsNamed : NamedInputs R src m prior)
    (growth : GrowthInputs R src (m :: prior)) :
    HeaderVisits R src (HeaderPlaced (R.setting src)) (FurtherPlaced R src) m prior := by
  refine ⟨?_, ?_⟩
  · intro s f _ _ q p acts i st a b inputs out into state taken way v hv cover
    have listed := RootsLive.into_listed h.reads into fun e => by cases e
    have empty := (RootsLive.header_shape h.reads listed).2
    obtain ⟨_, _, wf, formed, _⟩ := RootsLive.header_formed h into state
    have transfer := transfer_into (derives := R.derives src) listed (Or.inl ⟨i, rfl⟩)
    exact entering_placed h.laws wf formed empty (header_judged h into state).2.1 cover
      (inputsNamed s f.readAct p st acts a b inputs out transfer state way.1 taken v hv cover)
  · intro s f _ _ q p e acts eacts i st est a b inputs out into next stateE state taken way v hv cover
      previous earlier run unwritten keeps
    have listed := RootsLive.into_listed h.reads into fun e => by cases e
    have empty := (RootsLive.header_shape h.reads listed).2
    have code := acceptedCodeFormed R src h.accepts h.reads
    obtain ⟨nexts, member, actsE, formed, _, _, _, kept⟩ :=
      header_formed (fun _ => RootsLive.listed_order h.accepts h.reads) code into stateE
    have wf := applyAll_wellFormed (transfersExtend (R.setting src) (R.derives src) h.laws).2.1 eacts est
      (accepted_wellFormed R src h.accepts h.reads h.laws e est stateE) actsE
    have transfer := transfer_next (derives := R.derives src) next
    have n := inputsNamed s f.readAct p st acts a b inputs out transfer state way.1 taken v hv cover
    have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
    rw [state'] at transfer
    have wi := (transfer_covers (post := []) covered R src h.accepts h.reads h.laws h.sound
      (by rw [List.append_nil]; exact transfer) state (traced_run way.1) taken).1
    obtain ⟨u, a0, v0, admits, coversU, F⟩ := run_from_first covered h into stateE wf formed run
    have parts := headerParts_of h.laws formed
    have rooted : ∀ x ∈ (est.applyAll eacts).known, ∀ y ∈ x.2.parameter :: x.2.params,
        ∃ ver, (y, ver) ∈ (est.applyAll eacts).roots := fun x hx y hy => (parts.params x hx y hy).1
    exact further_placed h.laws wf wi formed kept (member p acts st next state) empty
      ((header_judged h into stateE).2.2 p acts st next state) cover
      (F.next rooted (keeps u admits coversU) unwritten) n
      (growth s f.readAct q p e acts eacts i st est a b inputs out into next stateE state way.1 taken v hv cover)

end Kernel.DescribeProof.SavedPlaces
