module

public import Whitefoot.DescribeProof.HeldReferences.NumberHeader

/-! # Projected lengths at the first arrival and the back edge

The capture at entry and its current projection have the same number
of slots. Mixing the two therefore preserves precisely the size needed
for the saved location. This proof precedes coverage of the header.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.HeaderArrived StateProof.Iterations
open StateProof.HeaderSummary

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a0 a : ArrivalAt σ} {v0 v w : SValuation} {root ev bv c : String}
  {m : Place} {es ks : List Place} {ty : σ.Ty}

theorem projection_unsummarized (A : Arrived E I h nexts a0 a v0 v w)
    (proj : E.projectionOf root = some c) :
    h.summaries.any (·.1 == root) = false := by
  obtain ⟨d, formal, _⟩ := projection_formal proj
  apply List.any_eq_false.mpr
  rintro ⟨r, ls⟩ mem eq
  obtain rfl : r = root := eq_of_beq eq
  cases formal.symm.trans (A.ok.typed r ls mem).2

theorem projected_overlay (A : Arrived E I h nexts a0 a v0 v w)
    (summed : h.summaries.any (·.1 == root) = false → (headerSummaries E h).rootVer root = some bv)
    (proj : E.projectionOf root = some c)
    (parent : contentIn (evalAll σ w (headerSummaries E h)) c = some (.range ⟨m, none⟩ es ks)) :
    ∃ z, contentValue (evalAll σ w (headerSummaries E h)) bv = some z ∧ z.partCount = es.length := by
  have alone := projection_unsummarized A proj
  obtain ⟨d, formal, _, rfl⟩ := projection_formal proj
  obtain ⟨p, _, agree⟩ := kept_from A.laws A.wf A.formed A.listed A.source A.shares A.covers A.first
    A.inputs.1 A.inputs.2.2.2 (r := (root, bv)) (mem_of_lookup _ (summed alone)) alone
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal_known A.wf A.wfS A.knownS, formal] at agree
  obtain ⟨g, _, F⟩ := formalParts_of A.laws agree
  exact F.count _ _ _ (Option.some.inj (F.capture.symm.trans parent))

/-- An incoming scalar supplies both the location and the unique target
of the new summary. Only the formal's version uses the overlay proof. -/
theorem projected_arrival (A : Arrived E I h nexts a0 a v0 v w)
    {r ver : String} {ls : List HeaderLoc} {l : HeaderLoc} {tg : RefTarget}
    {p : Place} {word : EntriesWord} {rt : σ.Ty}
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (nonplain : l.plain = false)
    (hty : E.versionType r [] = some rt) (ref : σ.referent rt = some (σ.int 64 false))
    (hv : I.rootVer r = some ver) (hp : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    (content : contentIn (evalAll σ v I) ver = some word.held) (range : inTypeRange σ word.held rt = true)
    (one : incomingTargets I v r = [tg]) (root : tg.root = l.root)
    (number : tg.numbered = l.numbered)
    (mark : tg.entriesLength = true) (other : tg.capture ≠ .plain) (nil : tg.path = [])
    (proj : I.projectionOf tg.root = some c)
    (outside : ∀ g, contentIn (evalAll σ v I) c = some g → ∀ y ∈ heldPlaces g, y.covers word.map = false)
    (hit : targetAt σ I v a.store tg word.held (σ.int 64 false) = true) :
    let S := headerSummaries E h
    let memo := evalAll σ w S
    let t := h.target (headerBases E h) r l
    SelectsLength S w a.store (h.summaryName r) word.place word.keys (σ.int 64 false) ∧
      ReferentThere σ a.store (σ.int 64 false) word.held ∧
      t.placed σ l (w.place t.root) (t.projection.bind (contentIn memo)) (S.tyOf t.ver)
        (contentValue memo t.ver) ((t.choice.bind S.tyOf).bind σ.referent) word.place = true := by
  obtain ⟨exact_, empty⟩ := projected_exact A.formed A.describes hr hl nonplain hv one root number mark nil
    (by rw [proj]; rfl)
  obtain ⟨k, u, g, place, hv', _, ht, cap, view, table, apart⟩ := projected_view proj nil mark other outside hit
  obtain ⟨_, selected⟩ := A.one_chosen hr hl hty hv hp valid content range one root.symm number.symm
  rw [root] at place hv' proj
  obtain ⟨ev, first⟩ := A.ok.located r ls hr l hl
  obtain ⟨ty, typed⟩ := HeaderInvariants.root_typed (Extend.wellFormed_iff.mp A.wf) first
  obtain ⟨k', ver', type⟩ := A.roots _ _ _ first typed
  obtain rfl := Option.some.inj (ver'.symm.trans hv')
  obtain rfl := Option.some.inj (type.symm.trans ht)
  obtain ⟨bv, base, bt, summed⟩ := A.base_version first typed
  have pe := (projection_known A.wf A.shares.wf A.shares.known l.root).symm.trans proj
  have atRoot : a.place l.root = some word.map := by rw [← A.covers.2.1]; exact place
  obtain ⟨par, _, incoming, current⟩ := A.parent_at first atRoot
  rw [pe] at incoming current
  have now : contentIn (evalAll σ w (headerSummaries E h)) c = some g :=
    current.trans ((show contentIn (evalAll σ v I) c = some par from incoming).symm.trans cap)
  obtain ⟨xs, rfl, size, _, _⟩ := view_count view
  obtain ⟨z, stored, count⟩ := projected_overlay A summed pe now
  let t := h.target (headerBases E h) r l
  have path : t.path = [] := by change h.indexPath r l.root l.path = []; rw [empty]; rfl
  have saved : t.capture = .saved l := by simp [t, HeaderInfo.target, nonplain]
  have mode : l.mode = none := by
    simp only [HeaderLoc.entriesLength, Bool.and_eq_true, Option.isNone_iff_eq_none] at exact_
    exact exact_.1.1.2
  have version := summed (projection_unsummarized A pe)
  have addr : w.place t.root = some word.map := (congrFun A.inputs.2.2.1 l.root).trans atRoot
  have currentHit := projected_saved A.laws view table addr version
    (wf_rootVer A.wfS _ (mem_of_lookup _ version)) bt
    ((projection_known A.wf A.wfS A.knownS _).trans pe) now (tg := t) exact_ path saved mode apart
  refine ⟨⟨t, selected, exact_, by rw [saved]; nofun, currentHit⟩, length_typed A.laws mark other hit, ?_⟩
  have made := Extend.headerBases_made (Extend.wellFormed_iff.mp A.wf) (Extend.headerOk_of A.formed)
  have projection : t.projection = some c :=
    (projection_known A.wf made.wf.wellFormed made.rooted.known _).trans pe
  have key : h.choiceName r l.root l.numbered ∈ h.choiceNames r ls := List.mem_map.mpr ⟨l, hl, rfl⟩
  have choice : t.choice.bind (headerSummaries E h).tyOf = some rt :=
    Extend.tyOf_of_node? ((summariesShape A.ok).choices r ls hr _ key rt hty)
  have name : t.ver = bv := by change ((headerBases E h).rootVer l.root).getD "" = _; rw [base]; rfl
  rw [addr, projection, Option.bind_some, now, name, bt, stored, choice, Option.bind_some, ref]
  exact projected_placed A.laws view (count.trans size.symm) rfl projection exact_ exact_ path empty apart

/-- The input judgment suffices for a projected length. This is the
scalar branch of HeaderPlaced, including the case where this iteration
bound the holder to a different parameter. -/
theorem projected_input (A : Arrived E I h nexts a0 a v0 v w) (input : InputSelects I a v)
    {r : String} {ls : List HeaderLoc} {l : HeaderLoc} {tg : RefTarget}
    {p q : Place} {keys : List Place}
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (nonplain : l.plain = false)
    (hp : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    (stored : a.store.get? p = some (.ref q keys))
    (one : incomingTargets I v r = [tg]) (root : tg.root = l.root)
    (number : tg.numbered = l.numbered)
    (mark : tg.entriesLength = true) (other : tg.capture ≠ .plain) (nil : tg.path = [])
    (proj : I.projectionOf tg.root = some c)
    (outside : ∀ g, contentIn (evalAll σ v I) c = some g →
      ∀ word : EntriesWord, word.held = .ref q keys → ∀ y ∈ heldPlaces g, y.covers word.map = false) :
    let S := headerSummaries E h
    let memo := evalAll σ w S
    let t := h.target (headerBases E h) r l
    HeaderArrived.Selects S a w (h.summaryName r) (.ref q keys) (σ.int 64 false) ∧
      t.placed σ l (w.place t.root) (t.projection.bind (contentIn memo)) (S.tyOf t.ver)
        (contentValue memo t.ver) ((t.choice.bind S.tyOf).bind σ.referent) q = true := by
  obtain ⟨⟨rt, hty⟩, formal⟩ := A.ok.typed r ls hr
  obtain ⟨ev, first, typed⟩ := version_of_type hty
  obtain ⟨ver, hv, ht⟩ := A.roots r ev rt first typed
  have ordinary := (formal_known A.wf A.shares.wf A.shares.known r).trans formal
  obtain ⟨p', hp', eq, types⟩ := HeaderBinder.plain_agrees A.covers ordinary hv
  obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
  have content := eq.symm.trans stored
  have range := inTypeRange_of_typedHeld (types _ _ stored ht)
  have someTy := A.ok.referent r ls hr
  rw [hty, Option.bind_some] at someTy
  obtain ⟨u, ref⟩ := Option.isSome_iff_exists.mp someTy
  obtain ⟨known, reads, _⟩ := A.described hr hv
  obtain ⟨t, selected, hit⟩ := (input.live r ver _ _ rt u hv hp valid content ht ref known reads).source
  obtain rfl : t = tg := List.singleton_inj.mp ((incoming_one hv selected).symm.trans one)
  obtain ⟨typeEq, word, same, _⟩ := length_word A.laws mark other hit
  subst u
  obtain ⟨addr, selectors⟩ := Held.ref.inj same
  subst q keys
  obtain ⟨sel, there, placed⟩ := projected_arrival A hr hl nonplain hty ref hv hp valid
    (word := word) content range one root number mark other nil proj
    (fun g cap => outside g cap word same) hit
  obtain ⟨_, empty⟩ := projected_exact A.formed A.describes hr hl nonplain hv one root number mark nil (by rw [proj]; rfl)
  refine ⟨⟨(sel.facts A.laws).1, (by intro _ _ _ h; cases h), ?_, there⟩, placed⟩
  intro z mem _ x hx
  have chosen := (A.one_chosen hr hl hty hv hp valid content range one root.symm number.symm).2
  rw [chosen] at mem
  rw [List.mem_singleton.mp mem] at hx
  change x ∈ (h.indexPath r l.root l.path).subscripts at hx
  rw [empty] at hx
  cases hx

end Kernel.DescribeProof.HeldReferences
