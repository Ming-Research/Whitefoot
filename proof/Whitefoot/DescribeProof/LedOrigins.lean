module

public import Whitefoot.DescribeProof.LedSupplied
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.ReferencesSelect.JoinNames

/-!
# Where a direct root of an evaluated place comes from (#2191)

A binding in scope, including a held move or a guard binder, cannot
be the referent of a parameter. A guard's own reference also has a
different root. This leaves the source's fixed reference lookup.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof DescribeProof.RootTypes DescribeProof.KnownReferents FormsProof

variable {σ : StateSetting} {f : SourceFn} {rd : ActReads σ}

structure DirectSource (f : SourceFn) (rd : ActReads σ) : Prop where
  names : ∀ x r, rd.base x = some r → ∀ y, r ≠ referentName y
  refers : ∀ r y, y ∈ f.params → rd.referent r = some (referentName y) → Points f r (referentName y)

theorem DirectSource.place (src : DirectSource f rd) {p : Tree} {name : String} {fuel : Nat}
    {acts : List (Act σ)} {q : PlaceAt} (made : placeActs rd name fuel p = some (acts, q))
    {y : String} (param : y ∈ f.params) (root : q.root = some (referentName y)) :
    ∃ x, Points f x (referentName y) := by
  cases fuel with
  | zero => unfold placeActs at made; cases made
  | succ fuel =>
    unfold placeActs at made
    split at made
    · next x steps _ =>
      obtain ⟨r, named, made⟩ := Option.bind_eq_some_iff.1 made
      have no := src.names _ _ named y
      dsimp only at made
      split at made
      · obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
        obtain ⟨⟨_, _⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
        obtain ⟨⟨_, _⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
        cases made
        cases root
      · cases steps with
        | nil =>
          cases made
          exact False.elim (no (Option.some.inj root))
        | cons s rest =>
          dsimp only at made
          split at made
          · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 made
            cases eq
            exact ⟨r, src.refers r y param root⟩
          · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 made
            cases eq
            exact False.elim (no (Option.some.inj root))
    · cases made

theorem local_names {names extra : List (String × String)}
    (plain : ∀ x r, names.lookup x = some r → ∀ y, r ≠ referentName y)
    (local_ : ∀ p ∈ extra, ∃ x pos, p.2 = binderName x pos) (same : rd.names = extra ++ names) :
    ∀ x r, rd.base x = some r → ∀ y, r ≠ referentName y := by
  intro x r base y
  rcases ActReads.base_cases base with hit | ⟨_, _, rfl⟩
  rotate_left
  · intro is
    have off := constantOfRoot_referentName y
    rw [← is, constantOfRoot_name] at off
    cases off
  rw [same] at hit
  rw [RootTypes.lookup_append] at hit
  cases found : extra.lookup x with
  | none =>
    rw [found] at hit
    exact plain x r hit y
  | some z =>
    rw [found] at hit
    have eq : z = r := Option.some.inj hit
    obtain ⟨a, pos, name⟩ := local_ (x, z) (StateProof.mem_of_lookup _ found)
    exact fun e => binder_no_referent a y pos (name.symm.trans (eq.trans e))

theorem direct_row {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound}
    (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    {tree : Tree} {fuel : Nat} {pos : SPos} {w : Tree → Tree} {pt : SourcePt}
    (mem : (tree, rd, fuel, pos, w) ∈ rowReads prm sp src f pt) : DirectSource f rd := by
  unfold rowReads at mem
  split at mem
  · cases mem
  · next s hs =>
    dsimp only at mem
    have plain : ∀ x r, (scopeAt f pt.pos).lookup x = some r → ∀ y, r ≠ referentName y :=
      fun _ _ hit => binding_no_referent reads hf (scope_root (mem_bodyPositions hs) hit)
    rcases List.mem_cons.1 mem with mem | mem
    · cases mem
      exact ⟨local_names (extra := []) plain (fun _ mem => nomatch mem) rfl, fun _ _ _ hit => ⟨pt.pos, hit⟩⟩
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨m, _, eq⟩ := List.mem_map.1 mem
      cases eq
      refine ⟨local_names (extra := m.names pt.pos) plain ?_ rfl, fun _ _ _ hit => ⟨pt.pos, hit⟩⟩
      intro p h
      obtain ⟨⟨x, _⟩, _, rfl⟩ := List.mem_map.1 h
      exact ⟨x, pt.pos, rfl⟩
    split at mem
    case isFalse => cases mem
    cases List.mem_singleton.1 mem
    let locals := boundIn s.stmt 0 (pt.pos ++ [0])
    have local_ : ∀ p ∈ locals, ∃ x q, p.2 = binderName x q := by
      intro p h
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
      exact ⟨x, _, rfl⟩
    refine ⟨local_names plain local_ rfl, ?_⟩
    intro r y param hit
    change (if locals.any (·.2 == r) then some (referentName r) else referentAt f pt.pos r) =
      some (referentName y) at hit
    split at hit
    · next inside =>
      obtain ⟨p, mem, is⟩ := List.any_eq_true.1 inside
      obtain ⟨x, q, name⟩ := local_ p mem
      have eq := congrArg referentBinding (Option.some.inj hit)
      rw [referentBinding_referentName, referentBinding_referentName] at eq
      exact False.elim (param_binder reads hf param x q
        ((Option.some.inj eq).symm.trans ((eq_of_beq is).symm.trans name)))
    · exact ⟨pt.pos, hit⟩

/-- A source offset ends in a decimal digit and a through-write's
stem ends in the word "written". -/
theorem OffsetName.not_written {i : String} (offset : OffsetName i) : ¬ WrittenStem i := by
  obtain ⟨stem, j, rfl⟩ := offset
  rintro ⟨pre, eq⟩
  have chars := congrArg (fun x : String => x.toList.reverse) eq
  simp only [String.toList_append, List.reverse_append] at chars
  cases rev : (toString j).toList.reverse with
  | nil =>
    have empty := congrArg List.reverse rev
    rw [List.reverse_reverse] at empty
    exact DescribeProof.ReferencesSelect.number_text j empty
  | cons c cs =>
    have digit := L3.digits_toList j c (List.mem_reverse.1 (by rw [rev]; exact List.mem_cons_self))
    rw [rev] at chars
    have last := congrArg List.head? chars
    change some c = some 'n' at last
    rw [Option.some.inj last] at digit
    exact absurd digit (by decide)

theorem no_offset_write {F : KnownReferents.Fixes} {acts : List (Act σ)} (walk : KnownReferents.Walks F acts)
    {i : String} (offset : OffsetName i) : ∀ x ∈ acts, ∀ ref q what, x ≠ .through ref q what i := by
  induction walk with
  | nil => exact fun _ h => by cases h
  | calm c _ ih =>
    rintro _ mem ref q what rfl
    rcases List.mem_cons.1 mem with eq | h
    · cases eq
      exact offset.not_written (show _ ∧ _ from c).1
    · exact ih _ h ref q what rfl
  | pair c pair _ ih =>
    rintro _ mem ref q what rfl
    rcases List.mem_cons.1 mem with eq | h
    · cases eq
      exact offset.not_written (show _ ∧ _ from c).1
    rcases List.mem_cons.1 h with eq | h
    · obtain ⟨_, _, _, _, rfl, _⟩ := pair
      cases eq
    · exact ih _ h ref q what rfl

/-- Recover the static inputs of the single-place comparison from
the row and the place the walker evaluated. -/
theorem place_inputs {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {frame : Frame SourcePt} {st : State (R.setting src)}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    {walked uses : List (Act (R.setting src))}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (fn : (R.source src).fn? frame.point.fn = some f)
    {rd : ActReads (R.setting src)} {tree : Tree} {fuel : Nat} {pos : SPos} {w : Tree → Tree}
    (row : (tree, rd, fuel, pos, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) f frame.point)
    {name : String} {fuel' : Nat} {p : Tree} {q : PlaceAt} (made : placeActs rd name fuel' p = some (walked, q))
    (edge : OnEdge R src m prior s frame (walked ++ uses) st a inputs)
    {r : String} {d : FormalReads} (root : q.root = some r) (formal : (st.applyAll walked).formal? r = some d) :
    (∃ x, Points f x r) ∧ (∀ i ∈ q.path.subscripts, OffsetMade st walked i) ∧
      ∀ i ∈ q.path.subscripts, ∀ x ∈ uses, ∀ ref path what, x ≠ .through ref path what i := by
  obtain ⟨initial, _, done, rest, _, transfer, rfl, _, _⟩ := edge
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some fn
  have nameEq : (SPt.of frame.point).fn = f.name := (RootTypes.named_fn fn).symm
  have along := walked_along (G := sourceFixes (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf (SPt.of frame.point) initial
    (done ++ (walked ++ uses) ++ rest)
  obtain ⟨⟨wf, _⟩, walk⟩ := along done ((walked ++ uses) ++ rest) transfer nameEq (List.append_assoc _ _ _)
  obtain ⟨⟨after, good⟩, _⟩ := along (done ++ walked) (uses ++ rest) transfer nameEq (by simp only [List.append_assoc])
  rw [← State.applyAll_append, formal_known after, good.known] at formal
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  obtain ⟨param, eq⟩ := known_param reads hf entry (RootTypes.entry_formed placed entry) (r, d)
    (StateProof.mem_of_lookup _ formal)
  change r = referentName d.parameter at eq
  have ready := transfers_formed R src accepts reads _ initial _ transfer
  rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at ready
  have restFormed := ready.1.2
  rw [actsFormed_append, Bool.and_eq_true] at restFormed
  refine ⟨?_, OffsetMade.of_place made laws (StateProof.Extend.wellFormed_iff.2 wf) restFormed.1, ?_⟩
  · rw [eq] at root ⊢
    exact (direct_row reads hf row).place made param root
  intro i inside x mem
  exact no_offset_write walk (supplied_place made i inside).2 x
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ mem)))

end Kernel.LedAlike
