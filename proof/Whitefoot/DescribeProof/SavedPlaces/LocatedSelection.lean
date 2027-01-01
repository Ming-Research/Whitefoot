module

public import Whitefoot.DescribeProof.SavedPlaces.ChosenSelection

/-! # The captured entry range at a saved holder and at a call [STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.HeaderSummary StateProof.SavedInput

variable {σ : StateSetting} {E S : State σ} {v w : SValuation} {a : ArrivalAt σ}
  {h : HeaderInfo} {nexts : List (State σ)} {ls : List HeaderLoc}
  {x r ver : String} {t : RefTarget} {holder : Place} {g : Held}

/-- Only the holder, the range it reads and the current map are needed
at a call. The original key-set operand need no longer be in scope. -/
def LocatedSelection (S : State σ) (v : SValuation) (a : ArrivalAt σ)
    (x : String) (t : RefTarget) (g : Held) : Prop :=
  contentIn (evalAll σ v S) x = some g ∧
  ∃ (p : Place) (keys : Prelude.KeySet) (selectors : List Place) (el view : σ.Ty),
    g = (Sel.entries p keys).capture selectors ∧
    (S.tyOf x).bind σ.referent = some view ∧ σ.entryElement view = some el ∧
    σ.element view = some el ∧ SelectionAt S v a x t p el

theorem LocatedSelection.argument (n : LocatedSelection S v a (S.canon r) t g)
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (version : S.rootVer t.root = some ver) :
    Returns.ArgumentLocation S v r t ver := by
  obtain ⟨read, p, keys, selectors, el, view, rfl, ref, entry, elem, at_⟩ := n
  exact at_.argument (keys := keys) (selectors := selectors) laws cover version read ref entry elem

/-- The store gives both the read at the incoming holder and the value
of the summary. Use the valuation of this visit for the map and the
unique choice, including when the range has no entries. -/
theorem SelectedNames.locatedAtVisit (named : SelectedNames S v a x t g)
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : S.WellFormed = true)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    (from_ : SummaryFrom σ E S h v w a) (kept : h.keptByNexts E nexts = true)
    (input : S = E ∨ S ∈ nexts) (cover : CoversUnder σ S a v)
    (formal : ∀ p el ev, SelectionOrigin S v a x t p el ev →
      ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d)
    (uncounted : h.counted.map (·.root) ≠ some t.root) (ordinary : t.entriesLength = false)
    (describes : h.describesInput S = true) (empty : NoSuffix h)
    (hr : (r, ls) ∈ h.summaries) (hv : S.rootVer r = some x)
    (pos : a.place r = some holder) (valid : σ.refValid a.history holder.root = true)
    (stored : a.store.get? holder = some g)
    (one : (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t]) :
    let T := headerSummaries E h
    ∃ target, (T.targetsOf T.nodes.length (h.summaryName r)).filter
      (RefTarget.selected w (evalAll σ w T)) = [target] ∧
      LocatedSelection T w a (h.summaryName r) target g := by
  have ok := headerFormed_of formed
  obtain ⟨ty, typed, done⟩ := (summariesShape ok).done r ls hr
  obtain ⟨old, first, before⟩ := version_of_type typed
  have current : S.tyOf x = some ty ∧ S.known = E.known := by
    rcases input with eq | next
    · subst S
      rw [Option.some.inj (hv.symm.trans first)]
      exact ⟨before, rfl⟩
    · obtain ⟨_, _, _, last, prior, actual, same⟩ :=
        ok.incoming S next r old (mem_of_lookup _ first)
      rw [Option.some.inj (last.symm.trans hv), ← laws.same_ty _ _ same] at actual
      exact ⟨actual.trans (prior.symm.trans before), (Iterations.headerParts_of laws formed).known S next⟩
  have plain := formal_none (Extend.wellFormed_iff.1 wf) current.2 (ok.typed r ls hr).2
  obtain ⟨q, place, agree⟩ := cover.2.2.2.1 (r, x) (mem_of_lookup _ hv)
  dsimp only at place agree
  have samePlace := Option.some.inj (place.symm.trans pos)
  subst q
  simp only [RootAgreement, plain] at agree
  have read := agree.1.symm.trans stored
  have range := inTypeRange_of_typedHeld (agree.2.1 g ty stored current.1)
  obtain ⟨q', other, at_, value, summary⟩ := summary_stored from_.1 hr
  have sameHolder := Option.some.inj (at_.symm.trans pos)
  subst q'
  have sameValue := Option.some.inj (value.symm.trans stored)
  subst other
  obtain ⟨p, keys, selectors, el, view, ev, eq, ref, entry, elem, _, origin⟩ := named
  subst g
  obtain ⟨l, _, loc, _, selected⟩ := origin.chosenAtVisit (keys := keys) (selectors := selectors)
    laws wf wi formed inputs from_ kept input cover (formal p el ev origin) uncounted ordinary describes empty
    hr hv pos valid read typed range one
  refine ⟨_, selected, summary, p, keys, selectors, el, view, rfl, ?_, entry, elem, loc⟩
  rw [Extend.tyOf_of_node? done.value]
  rw [current.1] at ref
  exact ref

end Kernel.DescribeProof.SavedPlaces
