import Whitefoot.DescribeProof.AlikeOverlay
import Whitefoot.DescribeProof.VersionsKept
import Whitefoot.StateProof.Header.Listed

/-!
# A partially written referent at a loop's header (part L8, #2128)

The effect row gives presence of content through formal agreement.
Agreement on the entire content outside other writing parameters comes
from the input version and the comparison with the entering version.
-/

namespace Kernel
namespace FormsProof

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces StateProof.FollowsProof

variable {σ : StateSetting} {r : String} {d : FormalReads} {a : ArrivalAt σ}

/-- A referent with an effect entry has a version with content precisely
when the capture does. The range itself always has a content, even where
some elements have none. -/
theorem covered_presence (laws : StateLaws σ) {S : State σ} {v : SValuation}
    (cover : CoversUnder σ S a v) (formal : S.formal? r = some d) (rows : d.rows ≠ [])
    {ver : String} (root : (r, ver) ∈ S.roots) {c : Held} (cap : contentIn (evalAll σ v S) d.capture = some c) :
    (contentValue (evalAll σ v S) ver).isSome = (captureContents a.store c).isSome := by
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, ver) root
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨h, ty, F⟩ := formalParts_of laws agree
  have same := Option.some.inj (F.capture.symm.trans cap)
  subst h
  by_cases run : ∃ b es ks, c = .range b es ks
  · obtain ⟨b, es, ks, eq⟩ := run
    obtain ⟨w, value, _⟩ := F.count b es ks eq
    rw [value, eq]
    rfl
  · exact (F.plain (fun b es ks eq => run ⟨b, es, ks, eq⟩) (by
      simp [observedEach, FormalReads.regions, rows])).1

theorem partial_list {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (formed : h.formedIn entering nexts = true) (formal : entering.formal? r = some d)
    (written : r ∈ h.overlayRoots) (inPart : ∀ c ∈ h.writes, c.1 = r → c.2.whole = false) :
    h.takesPart r = true ∧ (h.placesOf r).isEmpty = false ∧ ¬ (h.placesOf r).any (·.whole) = true := by
  have unsummarized : h.summaries.any (·.1 == r) = false := by
    simpa using (List.mem_filter.1 written).2
  have uncounted : h.counted.map (·.root) ≠ some r := by
    intro eq
    obtain ⟨b, hb, same⟩ := Option.map_eq_some_iff.1 eq
    exact (Extend.headerOk_of formed).binder b hb (r, d) (known_of_formal formal) same.symm
  refine ⟨?_, ?_, ?_⟩
  · unfold HeaderInfo.takesPart
    rw [unsummarized, bne_iff_ne.2 uncounted]
    simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
    intro c mem whole
    obtain ⟨eq, all⟩ := Bool.and_eq_true_iff.1 whole
    rw [inPart c mem (beq_iff_eq.1 eq)] at all
    cases all
  · obtain ⟨x, hx, eq⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 written).1)
    have mem : x.2 ∈ h.placesOf r := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, beq_iff_eq.2 eq⟩, rfl⟩
    apply Bool.eq_false_iff.2
    intro nil
    rw [List.isEmpty_iff.1 nil] at mem
    cases mem
  · intro whole
    obtain ⟨c, mem, all⟩ := List.any_eq_true.1 whole
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    obtain ⟨hx, eq⟩ := List.mem_filter.1 hx
    rw [inPart x hx (beq_iff_eq.1 eq)] at all
    cases all

/-- The overlay takes the listed places from the store and has room for
the slots of a grown window. Elsewhere the input already agrees. -/
theorem partial_overlay (laws : StateLaws σ) {cs : List ChangedPlace} {pj : Bool} {ty : σ.Ty}
    {o y x : Owned} {free : Path → Bool} (ok : cs.any ChangedPlace.everyValue = false)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y)
    (follows : ownedAlike free y x = true) :
    ownedAlike free (headerOverlay σ pj o x ty cs) x = true := by
  obtain ⟨takes, room⟩ := overlay_takes laws ok pj o x ty
  exact alike_taken ends (overlay_differs pj o x ty cs) takes room
    (headerOverlay_mix pj o x ty cs o (.left o x)) follows

end FormsProof
end Kernel
