module

public import Whitefoot.DescribeProof.HeldReferences.NumberRuns
public import Whitefoot.DescribeProof.HeldReferences.NumberEdge
public import Whitefoot.DescribeProof.HeldReferences.NumberWrites

/-! # Acts with no update to existing places -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.ValueActs StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads

variable {σ : StateSetting} {S : State σ} {act : Act σ} {a b : ArrivalAt σ} {u w : SValuation}
  {A : Place → σ.Ty → Prop} {x : String}

/-- An interval requires the descriptor at the selected place. No
descriptor can be read below the integer stored in the number table. -/
theorem number_no_slice {tc : TypeCells σ.Ty} {s : Store} {ty : Option σ.Ty} {mode : RangeMode}
    {get : String → Option Held} {parent lo hi : String} {g : Held} {z : EntriesWord}
    (run : runPartOf tc s ty mode get parent lo hi = some g) (ref : get parent = some z.held)
    (table : (ownedAt s z.map).any z.inMap = true) : False := by
  unfold runPartOf at run
  obtain ⟨c, hc, run⟩ := Option.bind_eq_some_iff.mp run
  obtain rfl := Option.some.inj (ref.symm.trans hc)
  dsimp only [EntriesWord.held] at run
  obtain ⟨t, _, run⟩ := Option.bind_eq_some_iff.mp run
  split at run
  case h_2 => cases run
  next sel =>
    unfold selectionAt at sel
    split at sel
    case h_2 => cases sel
    next b es test =>
      simp only [selectorPlaces] at test
      obtain ⟨_, _, test⟩ := Option.bind_eq_some_iff.mp test
      obtain ⟨_, _, test⟩ := Option.bind_eq_some_iff.mp test
      obtain ⟨_, source, _⟩ := Option.bind_eq_some_iff.mp test
      simp only [intervalSource] at source
      obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.mp source
      obtain ⟨_, words, _⟩ := Option.bind_eq_some_iff.mp source
      unfold descriptor at words
      split at words
      case h_2 => cases words
      next len _ _ =>
        unfold wordAt at len
        split at len
        case h_2 => cases len
        next eq =>
          have missing : ownedAt s (z.place.below [Layout.len]) = none := by
            unfold Place.below
            rw [ownedAt_suffix, FormsProof.number_stored table]
            rfl
          simp [ownedAt, eq] at missing

theorem number_slice (laws : StateLaws σ) {ref name lo hi : String} {mode : RangeMode}
    {t : σ.Ty} {e : Term} (sliced : sliceAt σ S u a name ref mode lo hi t e = true)
    (track : TracksEither S u a.store A (S.canon ref)) : Tracked σ S u a.store A (S.canon ref) := by
  rcases track with ⟨ordinary, _⟩ | number
  · exact ordinary
  intro h tr ty content typed refers known
  obtain ⟨q, ks, tg, value, mark, other, hit⟩ : ∃ q ks tg, contentIn (evalAll σ u S) (S.canon ref) = some (.ref q ks) ∧
      tg.entriesLength = true ∧ tg.capture ≠ .plain ∧ targetAt σ S u a.store tg (.ref q ks) ty = true := by
    rcases number with ⟨q, ks, value, number⟩ | here
    · obtain ⟨⟨tg, _, mark, other, hit⟩, _⟩ := number tr ty typed refers known
      exact ⟨q, ks, tg, value, mark, other, hit⟩
    · obtain ⟨tg, _, was⟩ := here h tr ty content typed refers known
      obtain ⟨q, ks, rfl⟩ := was.ref
      exact ⟨q, ks, tg, content, was.mark, was.other, was.hit⟩
  obtain ⟨_, z, eq, _, table⟩ := length_word laws mark other hit
  unfold sliceAt at sliced
  dsimp only at sliced
  split at sliced
  · next _ _ _ _ _ run =>
      obtain ⟨tc, _, run⟩ := Option.bind_eq_some_iff.mp run
      exact (number_no_slice run (value.trans (congrArg some eq.symm)) table).elim
  · cases sliced

/-- A reference to a map is to no length. -/
theorem number_map (laws : StateLaws σ) {tr ty0 el : σ.Ty} (typed : S.tyOf x = some tr) (refers : σ.referent tr = some ty0)
    (entry : σ.entry ty0 = some el) (track : TracksEither S u a.store A x) : Tracked σ S u a.store A x := by
  rcases track with ⟨ordinary, _⟩ | number
  · exact ordinary
  intro h t ty content typed' refers' known
  obtain ⟨q, ks, tg, mark, other, hit⟩ : ∃ q ks tg, tg.entriesLength = true ∧ tg.capture ≠ .plain ∧
      targetAt σ S u a.store tg (.ref q ks) ty = true := by
    rcases number with ⟨q, ks, _, number⟩ | here
    · obtain ⟨⟨tg, _, mark, other, hit⟩, _⟩ := number t ty typed' refers' known
      exact ⟨q, ks, tg, mark, other, hit⟩
    · obtain ⟨tg, _, was⟩ := here h t ty content typed' refers' known
      obtain ⟨q, ks, rfl⟩ := was.ref
      exact ⟨q, ks, tg, was.mark, was.other, was.hit⟩
  obtain rfl := Option.some.inj (typed.symm.trans typed')
  obtain rfl := Option.some.inj (refers.symm.trans refers')
  rw [(length_word laws mark other hit).1, laws.int_no_entry] at entry
  cases entry

theorem number_quiet (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (cover : CoversUnder σ S a u) (al : AliveNumbers S u a A)
    (taken : ActTaken σ S u a b act) (output : ActOutput S act u w)
    (after : CoversUnder σ (S.perform act) b w) :
    AfterWith TracksEither S u a A act w b (Reached σ b.store A) := by
  obtain ⟨next, move⟩ := numbers_quiet laws wf formed quiet cover al taken output after
  exact ⟨aliveWith_reached laws next (fun _ h => TracksEither.reached h laws),
    fun x has _ was => (move x has was).reached laws⟩

theorem number_declare (laws : StateLaws σ) {name root y ver : String} :
    NumberAct S (.declare name root y ver) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  obtain ⟨B, next⟩ := (aliveWith_declare (opening_numbers laws) laws wf formed cover al taken output after
    (fun t typed refers => tracked _ (kept.binds y rfl (by rw [typed]; exact refers)))
    (fun t typed refers => there _ (kept.binds y rfl (by rw [typed]; exact refers)) t typed refers) coded).1
  exact ⟨B, next, fun _ eq => nomatch eq⟩

theorem number_read (laws : StateLaws σ) {name root : String} {path : SPath} :
    NumberAct S (.read name root path) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  refine ⟨_, number_quiet laws wf formed rfl cover al taken output after, fun y eq => ?_⟩
  obtain rfl : name = y := Option.some.inj eq
  obtain ⟨has, was⟩ := numbers_read laws wf formed cover al taken output after
  exact ⟨has, was.reached laws⟩

theorem number_made (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (cover : CoversUnder σ S a u) (al : AliveNumbers S u a A)
    (taken : ActTaken σ S u a b act) (output : ActOutput S act u w)
    (after : CoversUnder σ (S.perform act) b w) {name : String} (makes : act.makesReference? = some name)
    (follows : Follows σ (S.perform act) w a.store (Reached σ a.store A) ((S.perform act).canon name))
    (runs : Follows σ (S.perform act) w a.store (Reached σ a.store A) ((S.perform act).canon name) →
      TracksRun (S.perform act) w a.store (Reached σ a.store A) ((S.perform act).canon name)) :
    ∃ B, AfterWith TracksEither S u a A act w b B ∧ ∀ y, act.makesReference? = some y →
      NumberFollows (S.perform act) w b.store B ((S.perform act).canon y) := by
  refine ⟨_, number_quiet laws wf formed quiet cover al taken output after, fun y eq => ?_⟩
  obtain rfl := Option.some.inj (makes.symm.trans eq)
  rw [quiet_same quiet taken]
  exact ⟨follows.1, .inl ⟨follows.2, runs follows⟩⟩

theorem number_form (laws : StateLaws σ) {name root : String} {path : SPath} {t : σ.Ty} {ext : Option Term} :
    NumberAct S (.form name root path t ext) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  exact number_made laws wf formed rfl cover al taken output after (name := name) rfl
    (named_form laws wf formed cover al taken output after).1 (by
      intro follows
      have parts := formed
      simp only [Act.formedIn, Bool.and_eq_true] at parts
      obtain ⟨⟨fresh, pathOk⟩, reads, _⟩ := parts
      obtain ⟨sub, ver, _, _, _, _, _, hr, _⟩ := referencePath_spec pathOk
      have well := wellFormed_iff.mp wf
      have added := formRef_added laws well (fresh_name fresh) pathOk (extent := ext) (fun e eq => by
        subst eq
        exact termReads_ok reads) hr
      have node := added.2.1.adds.nodes _ (by
        rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
        exact List.mem_cons_self : (⟨name, .val (.ref [⟨[], root, ver, path.canonical S.canon, .plain, S.projectionOf root, none, false, false, false⟩]),
          t⟩ : SNode σ) ∈ _)
      refine made_runs laws wf formed rfl cover taken output after node ?_ follows ?_
      · intro x hx
        rw [List.mem_singleton.mp hx]
        exact rootTarget_ok (selector := .plain) well hr sub rfl
      · intro tg mem _ run
        rw [List.mem_singleton.mp mem] at run
        cases run)

theorem number_slice_act (laws : StateLaws σ) {name len ref lo hi : String} {mode : RangeMode}
    {t : σ.Ty} {e : Term} : NumberAct S (.slice name len ref mode lo hi t e) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  have old := numbers_divided laws wf kept cover al tracked (ref := ref) List.mem_cons_self
    (fun held => referenceValid_held (sliceAt_valid taken.2.2.1) held)
  exact number_made laws wf formed rfl cover al taken output after (name := name) rfl
    (named_slice laws wf formed cover taken output after (number_slice laws taken.2.2.1 old))
    (slice_runs laws wf formed cover taken output after old)

theorem number_entries (laws : StateLaws σ) {name len map set : String} {t : σ.Ty} {e : Term} :
    NumberAct S (.entries name len map set t e) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  obtain ⟨_, _, _, _, _, _, _, _, _, _, valid, _⟩ := mapEntriesAt_parts taken.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, typed, refers, _, entry, _⟩ := entries_parts laws formed taken
  have old := number_map laws typed refers entry (numbers_divided laws wf kept cover al tracked (ref := map)
    List.mem_cons_self (fun held => referenceValid_held valid held))
  exact number_made laws wf formed rfl cover al taken output after (name := name) rfl
    (named_entries laws wf formed cover taken output after old)
    (entries_runs laws wf formed cover al.aligned taken output after old)

theorem number_range (laws : StateLaws σ) {name len root : String} {path : SPath} {t : σ.Ty}
    {sel : Capture} {e : Term} : NumberAct S (.formRange name len root path t sel e) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  refine number_made laws wf formed rfl cover al taken output after (name := name) rfl
    (named_formRange laws wf formed cover al taken output after fun mode lo hi ref eq => ?_) ?_
  case refine_2 =>
    intro follows
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, rangeOk⟩, ops⟩, _⟩, _, _⟩ := parts
    obtain ⟨tc, ver, _, _, _, _, _, _, hr, _, _, _, _, selection, own, _⟩ := rangeAt_parts taken.2.2.1
    have node : (S.perform (.formRange name len root path t sel e)).node? name = some ⟨name, .val (.ref
        [⟨[], root, ver, path.canonical S.canon, sel.canonical S.canon, S.projectionOf root, none, false, false, (S.formal? root).isNone⟩]), t⟩ := by
      show (S.formRange name len root path t sel (S.canonTerm e)).node? name = _
      unfold State.formRange
      rw [hr]
      exact RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
    refine made_runs laws wf formed rfl cover taken output after (node?_mem node).1 ?_ follows ?_
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact rootTarget_ok (wellFormed_iff.mp wf) hr (Bool.and_eq_true_iff.mp rangeOk).1 ops
    · intro tg mem _ run m es ks ty given _
      obtain rfl := given_run run own given
      cases selection_unkeyed selection
  subst eq
  have same : S.canon (S.canon ref) = S.canon ref := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have has : S.readsVal ref = true := List.all_eq_true.1 formed.1.1.2 ref (List.mem_append_right _ List.mem_cons_self)
    exact canon_of_has wf (has_of_isVal has)
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨_, _, ⟨⟨_, known⟩, sameTy⟩, _⟩ := parts
  have known' : S.placesKnown (S.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon S _ same]
    exact known
  obtain ⟨_, _, _, _, _, _, _, cells, _, _, _, _, _, selection, _, _, _, refers, _⟩ := rangeAt_parts taken.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, content, _⟩ :=
    selectionAt_run (memo := evalAll σ u S) laws cells (fun none_ => by cases none_) selection
  rcases numbers_divided laws wf kept cover al tracked (ref := ref) List.mem_cons_self
    (rangeAt_parent taken.2.2.1 rfl same) with ⟨ordinary, _⟩ | ⟨q, ks, value, _⟩ | here
  · exact ordinary
  · cases Option.some.inj (value.symm.trans content)
  · obtain ⟨_, _, was⟩ := here _ _ _ content (sameTy_some laws sameTy) refers known'
    obtain ⟨_, _, bad⟩ := was.ref
    cases bad

theorem number_atomic (laws : StateLaws σ) {root ver site : String} {ty : σ.Ty} :
    NumberAct S (.atomic root ver ty site) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  obtain ⟨B, next⟩ := (aliveWith_atomic (opening_numbers laws) laws wf formed cover al taken output after).1
  exact ⟨B, next, fun _ eq => nomatch eq⟩

theorem leave_numbers : LeaveMove (σ := σ) TracksEither := by
  intro S T u w s A B x wf well sub formals keeps took places has roots smaller changeSet old
  have now : TracksEither S u s B x := by
    rcases old with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
    · refine .inl ⟨fun h t ty content typed ref known => ?_, runs.change fun _ _ _ _ _ _ _ _ _ safe => safe.sub smaller⟩
      obtain ⟨tg, one, settled⟩ := ordinary h t ty content typed ref known
      exact ⟨tg, one, changeSet tg h ty content settled⟩
    rotate_left
    · exact .inr (.inr (here.map fun tg h ty content was => was.within smaller fun l =>
        changeSet (underLengths tg l) h ty content))
    refine .inr (.inl ⟨q, ks, value, fun t ty ht hr hk => ?_⟩)
    obtain ⟨sel, info⟩ := number t ty ht hr hk
    refine ⟨sel, fun tg mem => ⟨(info tg mem).1, fun z eq => ?_⟩⟩
    rintro y ty ⟨p, tp, here, way⟩
    exact (info tg mem).2 z eq y ty ⟨p, tp, smaller _ _ here, way⟩
  exact now.extend wf well sub formals keeps took (fun r _ => congrFun places r) has roots

theorem number_leave (laws : StateLaws σ) {root : String} : NumberAct S (.leave root) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  obtain ⟨B, next⟩ := aliveWith_leave Inactive.either leave_numbers wf formed coded cover al taken output after
    (perform_addsWF laws (wellFormed_iff.mp wf) _ formed).2.wellFormed
  exact ⟨B, next, fun _ eq => nomatch eq⟩


theorem write_numbers (laws : StateLaws σ) : WriteRules (σ := σ) TracksEither := by
  have rules := opening_numbers laws
  refine ⟨rules.ordinary, rules.copy, rules.source, ?_⟩
  intro S T u w a b A p tp y k wf well sub formal keeps took place cover _ types al led put gone x has spare was
  have next : TracksEither S u b.store (Spared p A) x := by
    rcases spare with kept | away
    · exact was.put laws al led put gone kept
    · exact was.put_outside laws cover al led put away
  exact next.extend wf well sub formal keeps took (fun r _ => congrFun place r) has
    (fun tg _ _ _ _ => types tg.root)

theorem number_write (laws : StateLaws σ) {root ver : String} {path : SPath} {wk : WriteKind} :
    NumberAct S (.write root path wk ver) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  suffices next : ∃ B, AfterWith TracksEither S u a A (.write root path wk ver) w b B by
    obtain ⟨B, next⟩ := next
    exact ⟨B, next, fun _ eq => nomatch eq⟩
  refine aliveWith_write (write_numbers laws) laws wf formed coded.1 cover al taken output after ?_
  intro x t eq typed refers
  subst wk
  have isRef : ((S.tyOf (S.canon x)).bind σ.referent).isSome = true := by rw [typed]; exact refers
  have whole : (((S.tyOf (S.canon x)).bind σ.referent).isNone ||
      path.isEmpty && ((S.formal? root).isNone && (referentBinding root).isNone) &&
        (S.targetsOf S.nodes.length x).all (·.root != root)) = true := kept.whole
  have whole := (Bool.or_eq_true_iff.mp whole).resolve_left fun no => by
    rw [Option.isNone_iff_eq_none.mp no] at isRef
    cases isRef
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at whole
  exact ⟨List.isEmpty_iff.mp whole.1.1, Option.isNone_iff_eq_none.mp whole.1.2.1,
    Option.isNone_iff_eq_none.mp whole.1.2.2,
    fun t mem => bne_iff_ne.mp (List.all_eq_true.mp whole.2 t mem), tracked _ (kept.binds x rfl isRef)⟩

end Kernel.DescribeProof.HeldReferences
