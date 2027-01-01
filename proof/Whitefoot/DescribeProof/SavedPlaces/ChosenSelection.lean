module

public import Whitefoot.DescribeProof.SavedPlaces.SelectionAt
public import Whitefoot.StateProof.Header.SummaryChoices

/-! # The live holder selects the saved map at the arrival [STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.HeaderSummary StateProof.SavedInput StateProof.SavedPaths
open StateProof.HeaderArrived StateProof.HeaderArrived.Arrived

variable {σ : StateSetting} {E S : State σ} {v w : SValuation} {a : ArrivalAt σ}
  {h : HeaderInfo} {nexts : List (State σ)} {ls : List HeaderLoc}
  {x r ev : String} {t : RefTarget} {p holder : Place} {el ty : σ.Ty}

/-- The location naming the map also supplies the unique selected
target. Its choice contains the original keys in order, including the
empty list, and the selectors on which the reference depends. -/
theorem SelectionOrigin.chosenAtVisit (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : S.WellFormed = true)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    (from_ : SummaryFrom σ E S h v w a) (kept : h.keptByNexts E nexts = true)
    (input : S = E ∨ S ∈ nexts) (cover : CoversUnder σ S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d)
    (uncounted : h.counted.map (·.root) ≠ some t.root) (ordinary : t.entriesLength = false)
    (describes : h.describesInput S = true) (empty : NoSuffix h)
    (hr : (r, ls) ∈ h.summaries) (hv : S.rootVer r = some x)
    (pos : a.place r = some holder) (valid : σ.refValid a.history holder.root = true)
    {keys : Prelude.KeySet} {selectors : List Place}
    (read : contentIn (evalAll σ v S) x = some ((Sel.entries p keys).capture selectors))
    (typed : E.versionType r [] = some ty)
    (range : inTypeRange σ ((Sel.entries p keys).capture selectors) ty = true)
    (one : (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t]) :
    let T := headerSummaries E h
    let memo := evalAll σ w T
    ∃ l ∈ ls, SelectionAt T w a (h.summaryName r) (h.target (headerBases E h) r l) p el ∧
      contentIn memo (h.choiceName r l.root l.numbered) = some ((Sel.entries p keys).capture selectors) ∧
      (T.targetsOf T.nodes.length (h.summaryName r)).filter (RefTarget.selected w memo) =
        [h.target (headerBases E h) r l] := by
  obtain ⟨l, hl, desc, single, named⟩ :=
    origin.atVisit laws wf wi formed inputs kept input cover formal uncounted ordinary describes empty hr hv
  unfold HeaderLoc.describes at desc
  have root : l.root = t.root := beq_iff_eq.1 (Bool.and_eq_true_iff.1 desc).1
  have number : l.numbered = t.numbered := single.trans (target_numbered_none ordinary).symm
  let T := headerSummaries E h
  have ok := headerFormed_of formed
  have ws := (headerExtends σ (fun _ _ => false) laws E h nexts wf formed).2.1
  have live : ((a.place r).any fun q => σ.refValid a.history q.root) = true := by
    rw [pos]
    exact valid
  have choices := from_.2
  have value : ∀ d ∈ ls, contentIn (evalAll σ w T) (h.choiceName r d.root d.numbered) =
      if t.root = d.root ∧ t.numbered = d.numbered then some ((Sel.entries p keys).capture selectors) else none := by
    intro d hd
    have key : h.choiceName r d.root d.numbered ∈ h.choiceNames r ls := List.mem_map.2 ⟨d, hd, rfl⟩
    have node := (summariesShape ok).choices r ls hr _ key ty typed
    unfold T
    rw [own_content ws _ node, choices r ls hr _ key, withSummaries_choice ok.apart hr hd,
      choice_taken (incoming_one hv one) live, hv, Option.bind_some, read]
    by_cases same : t.root = d.root ∧ t.numbered = d.numbered
    · rw [ite_eq_left same]
      exact kept_some range
    · rw [ite_eq_right same]
      rfl
  have chosen := (value l hl).trans (ite_eq_left ⟨root.symm, number.symm⟩)
  refine ⟨l, hl, named, chosen, ?_⟩
  obtain ⟨_, _, done⟩ := (summariesShape ok).done r ls hr
  have targets : T.targetsOf T.nodes.length (h.summaryName r) = ls.map (h.target (headerBases E h) r) :=
    ReadKey.targetsOf_node ws (node?_mem done.value).1
  have captures : (Extend.captureNames h).Nodup := (List.nodup_append.1 (List.nodup_append.1 ok.nodup).1).2.1
  have unique : (h.choiceNames r ls).Nodup := flatMap_nodup captures (r, ls) hr
  have nodup := nodup_of_map (f := fun d : HeaderLoc => h.choiceName r d.root d.numbered) (l := ls) unique
  rw [targets]
  refine filter_choice nodup hl chosen ?_
  intro d hd ne
  rw [value d hd]
  exact ite_eq_right fun eq => ne (one_location ok hr hd hl (eq.1.symm.trans root.symm)
    (eq.2.symm.trans number.symm))

end Kernel.DescribeProof.SavedPlaces
