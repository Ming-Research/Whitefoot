import Whitefoot.StateProof.Header.NamedPlaces
import Whitefoot.StateProof.Header.SummaryInputs

/-!
# Following a loop header's choice back to its input [REF-1, STATE-5]

Selection alone gives the validity of the incoming binding and the root
of its one selected target. This works before the header's own state is
known to cover the arrival, even on a back edge. The location test then
applies to every path of that root, including a path through a run whose
original binding has since ended.
-/

namespace Kernel.StateProof.SavedInput

open HeaderSummary HeaderArrived NamedPlaces

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {r : String} {ls : List HeaderLoc} {l : HeaderLoc} {v : SValuation} {a : ArrivalAt σ}

/-- Inverting the selection needs neither an entering valuation nor a
comparison with the preceding iteration. It applies to plain paths too. -/
theorem selected_input (laws : StateLaws σ) (wf : E.WellFormed = true)
    (formed : h.formedIn E nexts = true) (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls)
    (sel : let w := h.atArrival E I a v (h.indexValues I v)
           (h.target (headerBases E h) r l).selected w (evalAll σ w (headerSummaries E h)) = true) :
    ∃ p t, a.place r = some p ∧ σ.refValid a.history p.root = true ∧
      incomingTargets I v r = [t] ∧ t.root = l.root := by
  have ok := headerFormed_of formed
  obtain ⟨ty, hty⟩ := (ok.typed r ls hr).1
  have key : h.choiceName r l.root ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  have node := (summariesShape ok).choices r ls hr _ key ty hty
  have hw := (headerExtends σ (fun _ _ => false) laws E h nexts wf formed).2.1
  dsimp only at sel
  rw [Arrived.target_selected, own_content hw _ node,
    atArrival_kept ok (List.mem_append_left _ (capture_mem hr key)), withSummaries_choice ok.apart hr hl] at sel
  by_cases live : ((a.place r).any fun p => σ.refValid a.history p.root) = true
  · rw [if_pos live] at sel
    obtain ⟨p, hp, valid⟩ := (Option.any_eq_true _ _).1 live
    by_cases one : ((incomingTargets I v r).map (·.root) == [l.root]) = true
    · have roots := beq_iff_eq.1 one
      cases ht : incomingTargets I v r with
      | nil => rw [ht] at roots; cases roots
      | cons t ts =>
        rw [ht, List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at roots
        exact ⟨p, t, hp, valid, by rw [roots.2], roots.1⟩
    · rw [if_neg one] at sel
      cases sel
  · rw [if_neg live] at sel
    cases sel

/-- The cover judgment of the input and uniqueness by root together pick
the very location selected at the header. -/
theorem takes_location (ok : HeaderFormed h E nexts) (describes : h.describesInput I = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) {ver : String} (hv : I.rootVer r = some ver)
    {d : HeaderLoc} (hd : d ∈ I.locations ver) (root : d.root = l.root) :
    l.takesIn d = true := by
  have check := List.all_eq_true.1 describes (r, ls) hr
  dsimp only at check
  rw [hv, Option.any_some, Bool.and_eq_true] at check
  obtain ⟨other, mem, takes⟩ := List.any_eq_true.1 (List.all_eq_true.1 check.2 d hd)
  have same : other.root = d.root := beq_iff_eq.1 (Bool.and_eq_true.1 (Bool.and_eq_true.1 takes).1).1
  rw [← SavedPaths.one_location ok hr mem hl (same.trans root)]
  exact takes

/-- Once a path is named in the header version, the incoming location
can be widened to the header's location without enumerating its parents. -/
theorem placed_of_named (laws : StateLaws σ) (ok : HeaderFormed h E nexts)
    (describes : h.describesInput I = true) (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls)
    {ver : String} (hv : I.rootVer r = some ver) {d : HeaderLoc} (hd : d ∈ I.locations ver)
    (root : d.root = l.root) {t : RefTarget} {base : Option Place} {parent : Option Held}
    {p : Place} {q : Path} {w : Owned} {ty el : σ.Ty} {tail_ : SPath}
    (path : RangeSource.versionPath ⟨t.root, "", t.projection⟩ base parent p = some q)
    (named : Named σ d t.projection.isSome w ty tail_ el q) :
    t.placed σ l base parent (some ty) (some w) (some el) p = true := by
  unfold RefTarget.placed
  rw [path]
  exact named.names laws (takes_location ok describes hr hl hv hd root) (laws.same_ty_refl el)

end Kernel.StateProof.SavedInput
