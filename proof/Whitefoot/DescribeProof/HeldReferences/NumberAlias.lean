module

public import Whitefoot.DescribeProof.HeldReferences.NumberActs

/-! # Reborrowing a scalar from the fixed table -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
  {tg : RefTarget} {name ref : String} {ty : σ.Ty} {word : EntriesWord} {path : SPath}

theorem word_empty {idx : String → Option Int} {p : Place} {s : Store}
    (table : (ownedAt s word.map).any word.inMap = true)
    (read : selectedReadPlace σ s idx ty word.held path = some p) : path = [] ∧ p = word.place := by
  have view : EntriesWord.ofView σ ty word.held path = none := by
    simp [EntriesWord.ofView, EntriesWord.held, guard]
  simp only [selectedReadPlace, view] at read
  simp only [EntriesWord.held, selectedPlace, FormsProof.number_stored table] at read
  cases path with
  | nil => exact ⟨rfl, (Option.some.inj read).symm⟩
  | cons head tail =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at read
    obtain ⟨_, e, read⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj e
    obtain ⟨_, walk, _⟩ := Option.bind_eq_some_iff.mp read
    cases head <;> simp only [walkPath, EntriesWord.value] at walk
    · split at walk <;> simp [Owned.at?, Owned.partCount] at walk
    · split at walk <;> simp [Owned.tag?] at walk
    · split at walk
      case h_2 => cases walk
      split at walk
      case h_2 => cases walk
      cases e : σ.slotsPath ty <;>
        simp [RelSetting.slotPath, e, Owned.at?, Owned.partCount] at walk

theorem number_shape (laws : StateLaws σ) {src : RangeSource} {base : Option Place}
    {parent capture : Option Held} {rt t : Option σ.Ty} {version : Option Owned} {pre : SPath}
    (hit : src.number σ base parent capture t rt version path pre = some word) :
    (∃ z, version = some z) ∧
      ((path = [] ∧ capture = some word.held ∧ t.bind σ.referent = some (σ.int 64 false)) ∨
       (path = [.field "len"] ∧ ∃ es u, capture = some (.range ⟨word.map, none⟩ es word.keys) ∧
         t.bind σ.referent = some u ∧ σ.entriesLength u path = true)) := by
  obtain ⟨source, base, par, root, ver, present, h⟩ := number_at_map hit
  unfold RangeSource.numberAtMap at h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨present ⟨z, hz⟩, ?_⟩
  dsimp only at h
  split at h
  · next nil =>
    obtain ⟨_, same, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, saved, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj e
    cases base with
    | none => cases saved
    | some p =>
      have eq := (Kernel.WaysKept.MapPaths.saved_at saved).2.1
      exact .inl ⟨List.isEmpty_iff.mp nil, by rw [hg, eq], by rw [hu, laws.same_ty _ _ (of_guard_some same)]⟩
  · obtain ⟨w', view, hw⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
    cases par <;> simp [Option.bind_eq_some_iff] at hw <;> obtain rfl : w' = word := by grind
    all_goals
      obtain ⟨es, eq, _, _, check⟩ := view_count view
      exact .inr ⟨(entries_path check).1, es, u, hg.trans (congrArg some eq), hu, check⟩

/-- A path with no step below a reference to a place has the address of the place. -/
theorem address_empty {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent : Option Held}
    {p : Place} {ks : List Place} {t : Option σ.Ty} {version : Option Owned} {way : SPath} {r : Place × Path}
    (nil : way = []) (at_ : src.address σ idx base parent (some (.ref p ks)) t version way = some r) :
    r.1 = p ∧ src.versionPath base parent p = some r.2 := by
  subst nil
  simp only [RangeSource.address, RangeSource.placeAddress] at at_
  obtain ⟨k, hk, at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.mp at_
  simp only [List.isEmpty_nil, ↓reduceIte] at at_
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp at_
  cases Option.some.inj eq
  exact ⟨rfl, hk⟩

/-- Borrowing a length again reads the number the length is, where the path its version
gives its place, if any, leads to the number there. -/
theorem taken_alias_read (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref path ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (held : contentIn (evalAll σ v st) (st.canon ref) = some word.held)
    (mark : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (table : (ownedAt a.store word.map).any word.inMap = true)
    (lead : ∀ (ver : String) (k : Path) (src : RangeSource) (capture : Option Held) (t rt : Option σ.Ty) (way : SPath),
      src.projection = st.projectionOf tg.root →
      src.number σ (v.place tg.root) ((st.projectionOf tg.root).bind (contentIn (evalAll σ v st))) capture t rt
        (contentValue (evalAll σ v st) ver) way tg.path = some word → way = [] →
      src.versionPath (v.place tg.root) ((st.projectionOf tg.root).bind (contentIn (evalAll σ v st))) word.place = some k →
      (contentValue (evalAll σ v st) ver).bind (·.at? k) = some word.value) :
    path = [] ∧ ∃ ver, NumberAt st v a.store ref tg [] ver word := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨_, read⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have canon := canon_of_has wf (has_of_isVal read)
  obtain ⟨_, _, _, t, p, selected, place, _⟩ := taken
  obtain rfl : t = tg := List.singleton_inj.mp (selected.symm.trans one)
  have immune := FormsProof.scalar_immutable (s := a.store) (st := st) (v := v) (ref := ref) (path := path) mark other
  unfold throughReadPlace at place
  rcases orElse_cases place with bad | found
  · cases immune.symm.trans bad
  dsimp only at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨h, hc, found⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := Option.some.inj (hc.symm.trans held)
  obtain ⟨u, hu, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨q, physical, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨empty, rfl⟩ := word_empty table physical
  obtain rfl : path = [] := List.map_eq_nil_iff.mp empty
  obtain ⟨ver, hv, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨z, number, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, check, _⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨addr, keys⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (of_guard_some check)).1
  have eq : z = word := Kernel.WaysKept.MapPaths.held_inj (by unfold EntriesWord.held; rw [eq_of_beq addr, eq_of_beq keys]; rfl)
  subst z
  obtain ⟨present, shape⟩ := number_shape laws number
  refine ⟨rfl, ver, .inr (by simp [RefTarget.writable, mark]), canon, hv, present,
    ⟨_, _, held, hu, physical, rfl⟩, table, immune, ?_, number⟩
  intro r address
  rcases shape with ⟨nil, value, _⟩ | ⟨eq, es, _, value, _⟩
  · rw [value] at address
    obtain ⟨at_, leads⟩ := address_empty nil address
    exact ⟨at_, lead _ _ _ _ _ _ _ rfl number nil leads⟩
  · rw [value, eq] at address
    cases address

theorem taken_alias_at (laws : StateLaws σ) (wf : st.WellFormed = true)
    (cover : CoversUnder σ st a v)
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref path ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (held : contentIn (evalAll σ v st) (st.canon ref) = some word.held)
    (root : NumberRoot st v tg word.place)
    (mark : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (hit : targetAt σ st v a.store tg word.held (σ.int 64 false) = true) :
    path = [] ∧ ∃ ver, NumberAt st v a.store ref tg [] ver word := by
  have outside := fun {c} (h : st.projectionOf tg.root = some c) => root.outside h
  obtain ⟨nil, _, c, g, proj, cap, apart⟩ := root
  obtain ⟨k, base, par, hp, hr, _, ht, hb, _, table, _⟩ := projected_view proj nil mark other (outside proj) hit
  obtain rfl := Option.some.inj (cap.symm.trans hb)
  refine taken_alias_read laws wf formed taken one held mark other table ?_
  intro _ k src _ _ _ _ same _ _ leads
  exfalso
  have parent : parentIn (evalAll σ v st) (st.projectionOf tg.root) word.map = some g := by rw [proj]; exact cap
  have inside : Inside st tg word.map g word.place := by
    rw [hp, proj, Option.bind_some, cap] at leads
    unfold RangeSource.versionPath at leads
    rw [same, proj] at leads
    unfold Inside State.rangeSource
    rw [proj]
    exact Option.isSome_iff_exists.mpr ⟨k, leads⟩
  obtain ⟨y, mem, over⟩ := (inside_iff (stand_of cover hp hr ht parent)).mp inside
  exact absurd (Bool.or_eq_true_iff.mpr (.inl over)) (Bool.eq_false_iff.mp (apart y mem))

theorem alias_type (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [] ty : Act σ).formedIn st = true)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (other : tg.capture ≠ .plain) {ver : String}
    (found : NumberAt st v a.store ref tg [] ver word) :
    let next := st.perform (.refPart name ref [] ty)
    ∀ t u, next.tyOf (next.canon name) = some t → σ.referent t = some u → σ.int 64 false = u := by
  dsimp only
  intro t u typed refers
  obtain ⟨_, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  let next := st.perform (.refPart name ref [] ty)
  let ts := (st.targetsOf st.nodes.length ref).filterMap (st.partTarget (st.canon ref) [])
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨fresh, _⟩, _⟩, _⟩, _⟩, each⟩ := formed
  have node : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ next.nodes := by
    change _ ∈ (st.addValue name (.ref ts) ty).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  rw [canon_of_has well.wellFormed (has_of_mem node)] at typed
  obtain rfl := Option.some.inj ((tyOf_of_mem (wf_parts well.wellFormed).1 node).symm.trans typed)
  have mem := (List.mem_filter.mp (show tg ∈ (st.targetsOf st.nodes.length ref).filter
    (RefTarget.selected v (evalAll σ v st)) by rw [one]; exact List.mem_cons_self)).1
  obtain ⟨part, made, ok⟩ := (Option.any_eq_true _ _).mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each tg mem)).2
  let src := tg.capture.source (st.canon ref)
  have canon : st.canon src = src := by
    unfold src
    cases cap : tg.capture <;> try exact found.canonical
    next parent below =>
      apply canon_of_has wf
      exact (targetsOf_ok (wellFormed_iff.mp wf) _ _ tg mem).operands parent (by
        unfold RefTarget.operands
        rw [cap]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))
  have cap : part.capture = .element src tg.capture.below := by
    unfold State.partTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    unfold src
    cases e : tg.capture <;> try rfl
    · exact absurd e other
    · simp [Capture.source, Capture.below]
  unfold State.placeFormed at ok
  rw [cap] at ok
  have eq := any_typed laws (Bool.and_eq_true_iff.mp ok).2 refers
  have shape := (number_shape laws found.source.2).2
  simp only [State.rangeSource, show tg.capture.source (st.canon ref) = src from rfl, canon,
    show SPath.canonical [] st.canon = [] from rfl, List.append_nil] at shape
  rcases shape with ⟨empty, _, type⟩ | ⟨_, _, _, _, type, length⟩
  · simpa [State.placeTy, cap, type, empty, StateSetting.entriesLength, pathTy] using eq
  · simpa [State.placeTy, cap, type, length] using eq

/-- What is borrowed from holds a reference of a known referent type. -/
theorem alias_source (taken : ActTaken σ st v a b (.refPart name ref path ty)) :
    ∃ h tr u, contentIn (evalAll σ v st) (st.canon ref) = some h ∧ st.tyOf (st.canon ref) = some tr ∧
      σ.referent tr = some u := by
  obtain ⟨t, p, chosen, place, _⟩ := taken.2.2.2
  unfold throughReadPlace at place
  rcases orElse_cases place with through | physical
  · obtain ⟨_, tr, u, hc, ht, hr, _⟩ := through_parts through
    exact ⟨_, _, _, hc, ht, hr⟩
  · obtain ⟨_, _, physical⟩ := Option.bind_eq_some_iff.mp physical
    obtain ⟨_, _, physical⟩ := Option.bind_eq_some_iff.mp physical
    obtain ⟨_, hc, physical⟩ := Option.bind_eq_some_iff.mp physical
    obtain ⟨u, type, _⟩ := Option.bind_eq_some_iff.mp physical
    obtain ⟨tr, ht, hr⟩ := Option.bind_eq_some_iff.mp type
    exact ⟨_, _, _, hc, ht, hr⟩

theorem taken_alias_tracks (laws : StateLaws σ) (wf : st.WellFormed = true)
    (cover : CoversUnder σ st a v)
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref path ty))
    {A : Place → σ.Ty → Prop} (track : TracksNumber st v a.store A (st.canon ref)) :
    let next := st.perform (.refPart name ref path ty)
    TracksNumber next v b.store A (next.canon name) := by
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨_, read⟩, _⟩, _⟩, known⟩, _⟩ := parts
  have canon := canon_of_has wf (has_of_isVal read)
  have known' : st.placesKnown (st.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon st _ canon]
    exact known
  obtain ⟨q, ks, content, number⟩ := track
  obtain ⟨_, tr, u, _, ht, hr⟩ := alias_source taken
  obtain ⟨⟨tg, one, mark, other, hit⟩, info⟩ := number tr u ht hr known'
  obtain ⟨root, beside⟩ := info tg (by rw [one]; exact List.mem_cons_self)
  rw [targetsOf_canon _ canon] at one
  obtain ⟨rfl, word, eq, _⟩ := length_word laws mark other hit
  have held := content.trans (congrArg some eq.symm)
  rw [← eq] at hit
  have addr := (Held.ref.inj eq).1
  rw [← addr] at root
  obtain ⟨rfl, ver, at_⟩ := taken_alias_at laws wf cover formed taken one held root mark other hit
  have outside := fun {c} (h : st.projectionOf tg.root = some c) => root.outside h
  obtain ⟨nil, recorded, c, g, proj, parent, apart⟩ := root
  obtain ⟨_, value, sel, empty⟩ := projected_alias_at laws wf formed one taken.2.2.1 other (fun _ _ => recorded)
    at_ (by rw [ht, Option.bind_some, hr]) proj nil mark (outside proj) hit
  obtain ⟨quiet, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  have has : st.has c = true := by
    cases e : st.has c with
    | true => rfl
    | false => rw [contentIn_of_not_has e] at parent; cases parent
  rw [taken.1]
  refine ⟨_, _, value, fun x y hx hy _ => ?_⟩
  rw [← alias_type laws wf formed one other at_ x y hx hy]
  refine ⟨sel, fun z mem => ⟨?_, fun w e => beside w (e.trans eq)⟩⟩
  obtain ⟨path, r, pr⟩ := empty z mem
  refine ⟨path, ?_, c, _, ?_, (content_kept wf well.wellFormed quiet.adds.nodes (fun _ _ => rfl) has).trans parent, apart⟩
  all_goals unfold State.projectionOf; rw [quiet.formal?, r]
  · exact pr
  · exact proj

end Kernel.DescribeProof.HeldReferences
