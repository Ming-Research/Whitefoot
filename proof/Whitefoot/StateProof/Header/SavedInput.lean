module

public import Whitefoot.StateProof.Header.JoinedLocations
public import Whitefoot.StateProof.Header.NamedPlaces
public import Whitefoot.StateProof.Header.SummaryInputs

/-!
# Following a loop header's choice back to its input [REF-1, STATE-5]

Selection alone gives the validity of the incoming binding and the root
of its one selected target. This works before the header's own state is
known to cover the arrival, even on a back edge. The location test then
applies to every path of that root, including a path through a run whose
original binding has since ended.
-/

@[expose] public section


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
  · rw [ite_eq_left live] at sel
    obtain ⟨p, hp, valid⟩ := (Option.any_eq_true _ _).1 live
    by_cases one : ((incomingTargets I v r).map (·.root) == [l.root]) = true
    · have roots := beq_iff_eq.1 one
      cases ht : incomingTargets I v r with
      | nil => rw [ht] at roots; cases roots
      | cons t ts =>
        rw [ht, List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at roots
        exact ⟨p, t, hp, valid, by rw [roots.2], roots.1⟩
    · rw [ite_eq_right one] at sel
      cases sel
  · rw [ite_eq_right live] at sel
    cases sel

/-- The cover judgment of the input and uniqueness by root together pick
the very location selected at the header. -/
theorem takes_location (ok : HeaderFormed h E nexts) (describes : h.describesInput I = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) {ver : String} (hv : I.rootVer r = some ver)
    {d : HeaderLoc} (hd : d ∈ I.allLocations ver) (root : d.root = l.root) :
    l.takesIn d = true := by
  have check := List.all_eq_true.1 describes (r, ls) hr
  dsimp only at check
  rw [hv, Option.any_some, Bool.and_eq_true] at check
  obtain ⟨other, mem, takes⟩ := List.any_eq_true.1 (List.all_eq_true.1 check.2 d hd)
  have same : other.root = d.root := by
    unfold HeaderLoc.takesIn at takes
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at takes
    exact takes.1.1
  rw [← SavedPaths.one_location ok hr mem hl (same.trans root)]
  exact takes

/-- Once a path is named in the header version, the incoming location
can be widened to the header's location without enumerating its parents. -/
theorem placed_of_named (laws : StateLaws σ) (ok : HeaderFormed h E nexts)
    (describes : h.describesInput I = true) (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls)
    {ver : String} (hv : I.rootVer r = some ver) {d : HeaderLoc} (hd : d ∈ I.allLocations ver)
    (root : d.root = l.root) {t : RefTarget} {base : Option Place} {parent : Option Held}
    {p : Place} {q : Path} {w : Owned} {ty el : σ.Ty} {tail_ : SPath}
    (path : RangeSource.versionPath ⟨t.root, "", t.projection, []⟩ base parent p = some q)
    (empty : l.suffix = []) (noLength : t.entriesLength = false) (named : Named σ d t.projection.isSome w ty tail_ el q) :
    t.placed σ l base parent (some ty) (some w) (some el) p = true := by
  unfold RefTarget.placed RangeSource.placed
  rw [noLength, ite_eq_right Bool.false_ne_true]
  dsimp only
  rw [Bool.or_eq_true, Bool.or_eq_true]
  refine .inl (.inl ?_)
  rw [path]
  exact named.names laws (takes_location ok describes hr hl hv hd root) empty

/-- The type at a held place is the element type for a run and the
referent type for a single place. -/
def placeType (σ : StateSetting) (refTy : Option σ.Ty) (g : Held) : Option σ.Ty :=
  match g with
  | .range .. => (refTy.bind σ.referent).bind σ.element
  | _ => refTy.bind σ.referent

/-- Each place held has one location, one path and one sequence of steps
below a prefix in all the given contents, which have the same tags above
the place. A projected root uses the slots
of its entry capture. No intermediate reference has to be live here. -/
def NamesHeld (σ : StateSetting) (locs : List HeaderLoc) (root : String) (projection : Option String)
    (base : Option Place) (parent : Option Held) (ty refTy : Option σ.Ty) (g : Held)
    (contents : List (Option Owned)) : Prop :=
  ∀ p ∈ heldPlaces g, ∃ d ∈ locs, d.root = root ∧
    d.mode.isSome = (match g with | .range .. => true | _ => false) ∧
    ∃ q T t el, RangeSource.versionPath ⟨root, "", projection, []⟩ base parent p = some q ∧
      ty = some t ∧ placeType σ refTy g = some el ∧ TagsAgree contents q ∧
      ∀ c ∈ contents, ∃ w, c = some w ∧ Named σ d projection.isSome w t T el q

variable {locs : List HeaderLoc} {root : String} {projection : Option String} {base : Option Place}
  {parent : Option Held} {ty refTy : Option σ.Ty} {g : Held} {cs : List (Option Owned)}

/-- A write looks only at locations of its own root. Its source may
have other alternatives, including ones from a join. -/
theorem NamesHeld.within (laws : StateLaws σ) (ref : String) {c : Option Owned}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs) (hc : c ∈ cs) :
    (⟨root, ref, projection, locs.filter (·.root == root)⟩ : RangeSource).within σ base parent
      (some g) refTy ty c = true := by
  let src : RangeSource := ⟨root, ref, projection, locs.filter (·.root == root)⟩
  have plain_suffices {run plain extra : Bool} (ok : plain = true) :
      (if run then plain || extra else plain) = true := by simp [ok]
  unfold RangeSource.within
  rw [Bool.or_eq_true]
  right
  rw [Option.any_some]
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨d, hd, dr, mode, q, T, t, el, path, ht, he, _, all⟩ := n p hp
  obtain ⟨w, hw, named⟩ := all c hc
  have addr : src.versionPath base parent p = some q := path
  apply plain_suffices
  refine Bool.and_eq_true_iff.2 ⟨List.any_eq_true.2 ⟨d, List.mem_filter.2 ⟨hd, beq_iff_eq.2 dr⟩,
    Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 mode, ?_⟩⟩, ?_⟩
  · change src.placed σ d base parent ty c (placeType σ refTy g) p = true
    unfold RangeSource.placed
    rw [addr, ht, hw, he]
    exact named.names_self laws
  · change (src.versionPath base parent p).all (fun r => c.all (·.unmapped r)) = true
    rw [addr, hw, Option.all_some, Option.all_some]
    refine unmapped_iff.2 fun x r eq ne m hm => ?_
    cases r with
    | nil => exact ne rfl
    | cons i rest =>
      obtain ⟨_, _, _, e, _⟩ := named.stands x i rest eq
      rw [Option.bind_some, hm] at e
      cases e

/-- Copies and joins may add alternatives, and only some of the contents
may still be needed. Both operations preserve the witnesses. -/
theorem NamesHeld.weaken {more : List HeaderLoc} {ds : List (Option Owned)}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (inc : locs ⊆ more) (sub : ds ⊆ cs) :
    NamesHeld σ more root projection base parent ty refTy g ds := by
  intro p hp
  obtain ⟨d, hd, e, mode, q, T, t, el, path, ht, he, tags, all⟩ := n p hp
  exact ⟨d, inc hd, e, mode, q, T, t, el, path, ht, he, tags.mono sub, fun c hc => all c (sub hc)⟩

/-- The same location names the held places after combining two contents.
Keep the originals for use at a later write or another header. -/
theorem NamesHeld.mixed {x y z : Option Owned}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (hx : x ∈ cs) (hy : y ∈ cs) (mix : OMix x y z) :
    NamesHeld σ locs root projection base parent ty refTy g (z :: cs) := by
  intro p hp
  obtain ⟨d, hd, e, mode, q, T, t, el, path, ht, he, tags, all⟩ := n p hp
  refine ⟨d, hd, e, mode, q, T, t, el, path, ht, he,
    tags.cons hx ((tags_mixed mix q).agree (.refl _ _) (tags x hx y hy)), fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | old
  · rcases mix with rfl | rfl | ⟨a, b, w, rfl, rfl, rfl, m⟩
    · exact all _ hx
    · exact all _ hy
    · obtain ⟨_, eq, ha⟩ := all _ hx
      cases eq
      obtain ⟨_, eq, hb⟩ := all _ hy
      cases eq
      exact ⟨w, rfl, Named.mixed m ha hb⟩
  · exact all _ old

/-- What the run induction has to supply after the header's root versions
are computed. Its locations still belong to the input, before summarizing
the holder. It speaks only of valid bindings with a selected target. The header's location
for the target's root names no length of selected entries, which has no path from the root. -/
def NamesAtHeader (E I : State σ) (h : HeaderInfo) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  let B := headerBases E h
  let S := headerSummaries E h
  let w := h.atArrival E I a v (h.indexValues I v)
  let memo := evalAll σ w S
  ∀ r ls, (r, ls) ∈ h.summaries → ∀ p, a.place r = some p → σ.refValid a.history p.root = true →
    ∀ t, incomingTargets I v r = [t] → (∃ old, E.rootVer t.root = some old) → ∀ ver, I.rootVer r = some ver →
    ∀ g, a.store.get? p = some g →
    let x := (B.rootVer t.root).getD ""
    let proj := B.projectionOf t.root
    (∀ l ∈ ls, l.root = t.root → l.entriesLength = false) ∧ NamesHeld σ (I.allLocations ver) t.root proj (w.place t.root) (proj.bind (contentIn memo))
      (S.tyOf x) (E.versionType r []) g [contentValue memo x]

/-- Both kinds of arrival use the same reduction to the live incoming
reference. In particular, the typing of a choice is obtained from formation
alone, without assuming that the header already covers this arrival. -/
theorem headerPlaced (laws : StateLaws σ) (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (empty : NoSuffix h) (describes : h.describesInput I = true) (n : NamesAtHeader E I h v a) :
    HeaderPlaced σ E I h v a := by
  intro r ls hr l hl _
  let w := h.atArrival E I a v (h.indexValues I v)
  let S := headerSummaries E h
  let memo := evalAll σ w S
  let t := h.target (headerBases E h) r l
  show t.selected w memo = true → _
  intro sel g hg p hp
  have ok := headerFormed_of formed
  obtain ⟨b, u, hb, live, one, root⟩ := selected_input (I := I) (a := a) (v := v) laws wf formed hr hl sel
  rw [hb, Option.bind_some] at hg
  have check := List.all_eq_true.1 describes (r, ls) hr
  dsimp only at check
  obtain ⟨ver, hv, _⟩ := (Option.any_eq_true _ _).1 check
  obtain ⟨short, at_⟩ := n r ls hr b hb live u one (by rw [root]; exact ok.located r ls hr l hl) ver hv g hg
  rw [root] at at_
  obtain ⟨d, hd, dr, _, q, T, bt, el, path, hbt, type, _, ns⟩ := at_ p hp
  obtain ⟨c, hc, named⟩ := ns _ (List.mem_singleton_self _)
  obtain ⟨rt, hrt⟩ := (ok.typed r ls hr).1
  have key : h.choiceName r l.root ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  have choice : t.choice.bind S.tyOf = E.versionType r [] := by
    rw [hrt]
    exact Extend.tyOf_of_node? ((summariesShape ok).choices r ls hr _ key rt hrt)
  change t.placed σ l (w.place t.root) (t.projection.bind (contentIn memo)) (S.tyOf t.ver)
    (contentValue memo t.ver) (placeType σ (t.choice.bind S.tyOf) g) p = true
  have hbt' : S.tyOf t.ver = some bt := hbt
  have hc' : contentValue memo t.ver = some c := hc
  rw [choice, type, hbt', hc']
  exact placed_of_named (t := t) laws ok describes hr hl hv hd dr path (empty r ls hr l hl)
    (short l hl root.symm) named

end Kernel.StateProof.SavedInput
