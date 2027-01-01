module

public import Whitefoot.DescribeProof.HeldReferences.ProjectedNumbers
public import Whitefoot.StateProof.Header.SavedInput

/-! # Ordinary paths and projected lengths at the same header -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.HeaderSummary StateProof.HeaderArrived StateProof.SavedInput

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {v : SValuation} {a : ArrivalAt σ}

/-- A cover loses the explicit mark. For an owned map, or a map
inside a projected element, the saved address still has a version path.
The number check supplies the type independently of that path. -/
theorem covered_number (laws : StateLaws σ) (cover : CoversUnder σ I a v)
    {tg : RefTarget} {p m q : Place} {ver name : String} {base : σ.Ty} {parent : Held} {keys : List Place}
    (one : (I.targetsOf I.nodes.length name).filter (RefTarget.selected v (evalAll σ v I)) = [tg])
    (saved : tg.capture.isSaved = true) (single : tg.capture.isRun = false) (mark : tg.entriesLength = false)
    (place : v.place tg.root = some p) (root : I.rootVer tg.root = some ver)
    (version : I.isVer ver = true) (typed : I.tyOf ver = some base)
    (cap : parentIn (evalAll σ v I) (I.projectionOf tg.root) p = some parent)
    (path : pathPlace σ I v a.store tg p base parent = some m)
    (inside : tg.path.isEmpty = true → I.projectionOf tg.root = none)
    (physical : numberAt σ a.store (I.projectionOf tg.root).isSome tg.path.isEmpty parent
      (pathTy σ base tg.path) (.ref q keys) q m = true) :
    SelectedSource σ I v a.store name (.ref q keys) (σ.int 64 false) ∧
      ReferentThere σ a.store (σ.int 64 false) (.ref q keys) := by
  obtain ⟨word, eq, bound, table⟩ := number_word physical
  have over : m.covers q = true := (Bool.and_eq_true_iff.mp physical).1
  refine ⟨⟨tg, one, (targetAt_iff place root version typed cap mark).mpr
    (.inr (.inl ⟨saved, single, ⟨m, path, over⟩, ?_⟩))⟩, by rw [← eq]; exact word_typed laws bound table⟩
  apply (inside_iff (stand_of cover place root typed cap)).mpr
  unfold pathPlace at path
  split at path
  · next nil =>
    cases Option.some.inj path
    rw [inside nil] at cap
    cases Option.some.inj cap
    exact ⟨_, List.mem_cons_self, over⟩
  · obtain ⟨y, hy, above⟩ := source_covers path
    exact ⟨_, places_held hy, covers_through above over⟩

/-- The one location a header has for a root describes the target an input selects there. -/
theorem incoming_fits (formed : h.formedIn E nexts = true) (describes : h.describesInput I = true)
    {r ver : String} {ls : List HeaderLoc} {l : HeaderLoc} {tg : RefTarget}
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : I.rootVer r = some ver)
    (one : incomingTargets I v r = [tg]) (root : tg.root = l.root) :
    l.describes tg = true ∧
      (!l.cover || !tg.entriesLength || (I.projectionOf tg.root).isNone || !tg.path.isEmpty) = true := by
  unfold incomingTargets at one
  rw [hv, show (some ver).toList.flatMap (I.targetsVia v.holds I.nodes.length) =
    I.targetsVia v.holds I.nodes.length ver from List.append_nil _, via_selected] at one
  have mem : tg ∈ I.targetsOf I.nodes.length ver := (List.mem_filter.mp
    (show tg ∈ (I.targetsOf I.nodes.length ver).filter (RefTarget.selected v (evalAll σ v I)) by
      exact one.symm ▸ List.mem_cons_self)).1
  have check := List.all_eq_true.mp describes (r, ls) hr
  dsimp only at check
  rw [hv, Option.any_some] at check
  simp only [Bool.and_eq_true] at check
  obtain ⟨d, hd, tests⟩ := List.any_eq_true.mp (List.all_eq_true.mp check.1.2 tg mem)
  obtain ⟨fits, allowed⟩ := Bool.and_eq_true_iff.mp tests
  have here := fits
  unfold HeaderLoc.describes at here
  have same := (eq_of_beq (Bool.and_eq_true_iff.mp here).1).trans root
  obtain rfl := SavedPaths.one_location (headerFormed_of formed) hr hd hl same
  exact ⟨fits, allowed⟩

/-- The input check excludes precisely the problematic widening of
a projected root length. The location test alone allows that widening. -/
theorem projected_exact (formed : h.formedIn E nexts = true) (describes : h.describesInput I = true)
    {r ver : String} {ls : List HeaderLoc} {l : HeaderLoc} {tg : RefTarget}
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (nonplain : l.plain = false)
    (hv : I.rootVer r = some ver) (one : incomingTargets I v r = [tg]) (root : tg.root = l.root)
    (mark : tg.entriesLength = true) (nil : tg.path = []) (proj : (I.projectionOf tg.root).isSome = true) :
    l.entriesLength = true ∧ l.path = [] := by
  obtain ⟨fits, allowed⟩ := incoming_fits formed describes hr hl hv one root
  unfold HeaderLoc.describes at fits
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp proj
  have narrow : l.cover = false := by simpa [mark, nil, hc] using allowed
  simp [nonplain, narrow, mark, nil] at fits
  exact ⟨fits.2.2.1.1, fits.2.2.1.2.2⟩

theorem numberPlace_word (laws : StateLaws σ) {src : RangeSource} {base : Option Place} {parent : Option Held}
    {word : EntriesWord} (bound : word.count < 2 ^ 64) (inside : (src.versionPath base parent word.place).isSome = true) :
    src.numberPlace σ base parent (some (σ.int 64 false)) word.place = true := by
  have path : word.place.path.reverse = word.count :: Layout.lengths :: word.map.path.reverse := by
    simp [EntriesWord.place, Place.below]
  unfold RangeSource.numberPlace
  rw [inside, path, Option.any_some, laws.same_ty_refl]
  simpa using bound

/-- A location that describes a target no write goes through gives one no write goes through. -/
theorem describes_unwritable {B : State σ} {r : String} {l : HeaderLoc} {tg : RefTarget}
    (fits : l.describes tg = true) (unwritten : tg.writable = false) (other : tg.capture ≠ .plain) :
    (h.target B r l).writable = false ∧ (h.target B r l).capture ≠ .plain := by
  have plain : l.plain = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    unfold HeaderLoc.describes at fits
    rw [yes, ite_eq_left rfl] at fits
    exact other (eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).2).1)
  unfold HeaderLoc.describes at fits
  rw [plain, ite_eq_right Bool.false_ne_true] at fits
  obtain ⟨_, kind⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).2
  refine ⟨?_, by simp [HeaderInfo.target, plain]⟩
  change (!l.entriesLength && !l.lengths) = false
  cases cover : l.cover with
  | true =>
    rw [cover, ite_eq_left rfl, unwritten, Bool.or_false] at kind
    simp [kind]
  | false =>
    rw [cover, ite_eq_right Bool.false_ne_true] at kind
    obtain ⟨kind, short⟩ := Bool.and_eq_true_iff.mp kind
    have same := eq_of_beq (Bool.and_eq_true_iff.mp kind).1
    have unwritten : (!tg.entriesLength && !tg.lengths) = false := unwritten
    rw [short, Bool.and_true] at unwritten
    simp [same, unwritten]

/-- A length whose map is none of a range parameter's own run is named by its place alone,
exactly or below a cover that says it has lengths. -/
theorem local_placed (laws : StateLaws σ) {B : State σ} {r : String} {l : HeaderLoc} {tg : RefTarget}
    {base : Option Place} {parent : Option Held} {ty : Option σ.Ty} {value : Option Owned} {word : EntriesWord}
    (fits : l.describes tg = true) (nonplain : l.plain = false) (empty : l.suffix = [])
    (unwritten : tg.writable = false) (single : tg.capture.mode? = none)
    (outside : tg.entriesLength = true → tg.path = [] → B.projectionOf l.root = none) (bound : word.count < 2 ^ 64)
    (inside : (RangeSource.versionPath ⟨l.root, "", B.projectionOf l.root, []⟩ base parent word.place).isSome = true) :
    (h.target B r l).placed σ l base parent ty value (some (σ.int 64 false)) word.place = true := by
  have number := numberPlace_word laws bound inside
  have shape := SavedPaths.indexPath_shape h r l.root l.path
  unfold HeaderLoc.describes at fits
  obtain ⟨_, fits⟩ := Bool.and_eq_true_iff.mp fits
  rw [nonplain, ite_eq_right Bool.false_ne_true] at fits
  obtain ⟨first, kind⟩ := Bool.and_eq_true_iff.mp fits
  have mode : l.mode = none := (eq_of_beq (Bool.and_eq_true_iff.mp first).1).symm.trans single
  unfold RefTarget.placed
  by_cases cover : l.cover = true
  · rw [cover, ite_eq_left rfl, unwritten, Bool.or_false] at kind
    have inexact : l.entriesLength = false := by simp [HeaderLoc.entriesLength, cover]
    change (if l.entriesLength = true then _ else _) = true
    rw [inexact, ite_eq_right Bool.false_ne_true]
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    change (l.lengths && l.root == l.root && l.cover && l.mode.isNone && l.suffix.isEmpty &&
      (h.indexPath r l.root l.path).shape == l.path.shape &&
      RangeSource.numberPlace ⟨l.root, "", B.projectionOf l.root, []⟩ σ base parent (some (σ.int 64 false)) word.place) = true
    rw [kind, cover, mode, empty, shape]
    simpa using number
  · have cover := Bool.eq_false_iff.mpr cover
    rw [cover, ite_eq_right Bool.false_ne_true] at kind
    obtain ⟨kind, short⟩ := Bool.and_eq_true_iff.mp kind
    obtain ⟨same, size⟩ := Bool.and_eq_true_iff.mp kind
    have mark : tg.entriesLength = true := by
      have unwritten : (!tg.entriesLength && !tg.lengths) = false := unwritten
      rw [short, Bool.and_true] at unwritten
      simpa using unwritten
    have exact_ : l.entriesLength = true := (eq_of_beq same).trans mark
    have size : l.path.length = tg.path.length := by
      rw [mark] at size
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at size
      exact eq_of_beq size.2
    have own : ((h.indexPath r l.root l.path).isEmpty && (B.projectionOf l.root).isSome) = false := by
      refine Bool.eq_false_iff.mpr fun both => ?_
      obtain ⟨nil, some_⟩ := Bool.and_eq_true_iff.mp both
      have none_ : l.path.length = 0 := by
        have len := congrArg List.length shape
        rw [List.isEmpty_iff.mp nil] at len
        simpa [SPath.shape] using len.symm
      rw [outside mark (List.length_eq_zero_iff.mp (size.symm.trans none_))] at some_
      cases some_
    change (if l.entriesLength = true then _ else _) = true
    rw [exact_, ite_eq_left rfl]
    change (l.root == l.root && l.entriesLength && (h.indexPath r l.root l.path).shape == l.path.shape &&
      if ((h.indexPath r l.root l.path).isEmpty && (B.projectionOf l.root).isSome) = true then _
      else RangeSource.numberPlace ⟨l.root, "", B.projectionOf l.root, []⟩ σ base parent (some (σ.int 64 false)) word.place) = true
    rw [own, ite_eq_right Bool.false_ne_true, exact_, shape]
    simpa using number

/-- Each input supplies either the ordinary path witnesses or a projected
view and the size of the overlaid version, or the place of a length whose map is none
of a range parameter's own run. An empty projection still has a size. Selection and the type of the choice follow from formation alone. -/
theorem headerPlaced_with_numbers (laws : StateLaws σ) (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (empty : NoSuffix h) (describes : h.describesInput I = true) (n :
    let B := headerBases E h
    let S := headerSummaries E h
    let w := h.atArrival E I a v (h.indexValues I v)
    let memo := evalAll σ w S
    ∀ r ls, (r, ls) ∈ h.summaries → ∀ p, a.place r = some p → σ.refValid a.history p.root = true →
      ∀ t, incomingTargets I v r = [t] → (∃ old, E.rootVer t.root = some old) → ∀ ver, I.rootVer r = some ver →
      ∀ g, a.store.get? p = some g → ∀ l ∈ ls, l.root = t.root →
      let x := (B.rootVer t.root).getD ""
      let proj := B.projectionOf t.root
      (l.entriesLength = false ∧ NamesHeld σ (I.allLocations ver) t.root proj (w.place t.root)
        (proj.bind (contentIn memo)) (S.tyOf x) (E.versionType r []) g [contentValue memo x]) ∨
      (t.entriesLength = true ∧ t.path = [] ∧ (I.projectionOf t.root).isSome = true ∧ ∃ c ty parent word a',
        proj = some c ∧ w.place t.root = some (EntriesWord.map word) ∧
        contentIn memo c = some parent ∧ S.tyOf x = some ty ∧
        EntriesWord.ofView σ ty parent [.field "len"] = some word ∧ g = word.held ∧
        placeType σ (E.versionType r []) g = some (σ.int 64 false) ∧
        contentValue memo x = some a' ∧ a'.partCount = word.count ∧ parent.holds word.place = false) ∨
      (t.writable = false ∧ t.capture.mode? = none ∧ (t.entriesLength = true → t.path = [] → proj = none) ∧ ∃ word : EntriesWord,
        g = word.held ∧ word.count < 2 ^ 64 ∧ placeType σ (E.versionType r []) g = some (σ.int 64 false) ∧
        (RangeSource.versionPath ⟨t.root, "", proj, []⟩ (w.place t.root) (proj.bind (contentIn memo))
          word.place).isSome = true)) :
    HeaderPlaced σ E I h v a := by
  intro r ls hr l hl nonplain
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
  have alt := n r ls hr b hb live u one (by rw [root]; exact ok.located r ls hr l hl) ver hv g hg l hl root.symm
  dsimp only at alt
  rw [root] at alt
  obtain ⟨rt, hrt⟩ := (ok.typed r ls hr).1
  have key : h.choiceName r l.root ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  have choice : t.choice.bind S.tyOf = E.versionType r [] := by
    rw [hrt]
    exact Extend.tyOf_of_node? ((summariesShape ok).choices r ls hr _ key rt hrt)
  change t.placed σ l (w.place t.root) (t.projection.bind (contentIn memo)) (S.tyOf t.ver)
    (contentValue memo t.ver) (placeType σ (t.choice.bind S.tyOf) g) p = true
  rw [choice]
  rcases alt with ⟨short, at_⟩ |
    ⟨mark, path, projected, c, ty, parent, word, value, proj, place, cap, ht, view, same, type, hc, size, apart⟩ |
    ⟨unwritten, single, outside, word, same, bound, type, inside⟩
  · obtain ⟨d, hd, dr, _, q, T, bt, el, path, hbt, type, _, ns⟩ := at_ p hp
    obtain ⟨z, hz, named⟩ := ns _ (List.mem_singleton_self _)
    have hbt' : S.tyOf t.ver = some bt := hbt
    have hc' : contentValue memo t.ver = some z := hz
    rw [type, hbt', hc']
    exact placed_of_named (t := t) laws ok describes hr hl hv hd dr path (empty r ls hr l hl) short named
  · rw [← root] at projected
    obtain ⟨exact_, nil⟩ := projected_exact formed describes hr hl nonplain hv one root mark path projected
    have loc : p = word.place := List.mem_singleton.mp (by rw [same] at hp; exact hp)
    have projection : t.projection = some c := proj
    have address : w.place t.root = some word.map := place
    have base : S.tyOf t.ver = some ty := ht
    have count : contentValue memo t.ver = some value := hc
    rw [loc, address, projection, Option.bind_some, cap, base, count, type]
    exact projected_placed laws view size rfl projection exact_ exact_
      (by change h.indexPath r l.root l.path = []; rw [nil]; rfl) nil apart
  · rw [type]
    have loc : p = word.place := List.mem_singleton.mp (by rw [same] at hp; exact hp)
    rw [loc]
    exact local_placed laws (incoming_fits formed describes hr hl hv one root).1 nonplain (empty r ls hr l hl)
      unwritten single outside bound inside

end Kernel.DescribeProof.HeldReferences
