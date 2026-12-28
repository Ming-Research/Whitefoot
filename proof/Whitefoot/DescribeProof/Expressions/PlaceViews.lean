import Whitefoot.DescribeProof.Expressions.FoundReads
import Whitefoot.DescribeProof.Expressions.PayloadVariants
import Whitefoot.DescribeProof.Expressions.RunStops

/-!
# What is judged of the value at a place (part L8, #2200)

Acceptance judges the steps of a place in a view of the state that reads the value
before the step (`State.bindPlace`): a payload step asks the value's variant and a
subscript its length. At an arrival the state covers, that value is the one the store
has there (`PlaceBased`, from `based_root` and `based_through`), so what is derived in
the view holds of it:

- a payload step's variant is the value's (`PlaceBased.variant`);
- a comparison of an operand with the length holds of the operand's value and the
  value's measure `len` (`PlaceBased.bound`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

/-! ## The view that reads a place -/

/-- The name the base of a judged step is read by is new to the state. -/
theorem base_fresh (laws : StateLaws σ) (st : State σ) : st.fresh (st.unused "the base read") = true := by
  have new := versionName_unused laws st (base := "the base read") [] ⟨by decide, by decide⟩
  obtain ⟨s, starts⟩ := unused_begins st "the base read" []
  have starts : (st.unused "the base read").toList = "the base read".toList ++ s := starts
  rw [show "the base read".toList = 't' :: ['h', 'e', ' ', 'b', 'a', 's', 'e', ' ', 'r', 'e', 'a', 'd'] by decide,
    List.cons_append] at starts
  unfold State.fresh State.madeByTransfer
  rw [new.new, new.free, new.noConst,
    startsWith_apart starts (show "entry ".toList = 'e' :: ['n', 't', 'r', 'y', ' '] by decide) (by decide),
    startsWith_apart starts (show "v ".toList = 'v' :: [' '] by decide) (by decide),
    startsWith_apart starts (show "&".toList = '&' :: [] by decide) (by decide),
    startsWith_apart starts (show "K ".toList = 'K' :: [' '] by decide) (by decide),
    startsWith_apart starts (show "exit ".toList = 'e' :: ['x', 'i', 't', ' '] by decide) (by decide),
    startsWith_apart starts
      (show (State.alternateReadName "v ").toList = 'r' :: ['e', 'a', 'd', ' ', 'v', ' '] by decide) (by decide)]
  rfl

/-- The judgments of a place's steps read there the value `U` of the type `ty`, in a
state that covers the arrival and has the operands' values. -/
def PlaceBased (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : ActPath) (U : Owned)
    (ty : σ.Ty) : Prop :=
  ∃ (S : State σ) (w : SValuation) (name : String), S.WellFormed = true ∧ CoversUnder σ S a w ∧
    contentIn (evalAll σ w S) (S.canon name) = some (.owned U) ∧ S.tyOf (S.canon name) = some ty ∧
      (∀ x h, OperandHolds σ st v x h → OperandHolds σ S w x h) ∧
        st.bindPlace p = some ((S.bindOperand "the base" "the base's version" name).1,
          (S.bindOperand "the base" "the base's version" name).2, ty)

/-- A place read under a new name has there what the store holds, and the operands keep
their values. -/
theorem read_named (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {q : PlaceAt} {name : String} {act : Act σ}
    (fresh : st.fresh name = true) (reading : q.reading name = some act) (formed : act.formedIn st = true) {p : Place}
    {U : Owned} (got : a.store.get? p = some (.owned U)) (names : q.Names st a v p) (reads : ReadsAt st a v q p U) :
    (st.perform act).WellFormed = true ∧ ∃ w, CoversUnder σ (st.perform act) a w ∧
      contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some (.owned U) ∧
        ∀ x h, OperandHolds σ st v x h → OperandHolds σ (st.perform act) w x h := by
  have quiet : DescribeProof.Formed.rooting act = false ∧ ReadSpec st name (st.perform act) := by
    cases root : q.root with
    | some r =>
      simp only [PlaceAt.reading, root, Option.some.injEq] at reading
      subst reading
      exact ⟨rfl, (readPlace_named laws (readable_of_wf well) (fresh_parts fresh).1 (fresh_alias fresh)
        (fresh_ne_entry fresh) r q.path).spec⟩
    | none =>
      cases through : q.through with
      | none => simp [PlaceAt.reading, root, through] at reading
      | some ref =>
        simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
        subst reading
        exact ⟨rfl, (readThrough_named laws (readable_of_wf well) (fresh_parts fresh).1 (fresh_alias fresh)
          (fresh_ne_entry fresh) ref q.path).spec⟩
  have next : (st.perform act).WellFormed = true :=
    wellFormed_iff.2 (perform_addsWF laws (wellFormed_iff.1 well) _ formed).2
  obtain ⟨last, taken, named⟩ := place_read laws well runs (prior := fun u => u = v) reading formed got
    (fun u is_ _ => by
      subst is_
      exact ⟨names, reads⟩)
  have whole := taken
  cases taken with
  | cons _ _ _ _ _ _ _ _ first rest =>
    cases rest with
    | nil =>
      obtain ⟨batch, new, step⟩ := first v rfl covers
      have out : FromAct st act a a (fun u => u = v) (v.supply batch) :=
        ⟨v, batch, rfl, covers, new, step, fun _ _ => rfl, fun _ _ => rfl⟩
      have content := named _ out
      have covers' := readSpec_covers laws well next quiet.2 (by rw [content]; rfl) (coversUnder_supply batch new covers)
      refine ⟨next, _, covers', content, fun x h holds => ?_⟩
      obtain ⟨here, t, type, typed⟩ := holds
      exact operand_held laws whole well (by simp [State.actsFormed, formed])
        (fun b mem => by rw [List.mem_singleton.1 mem]; exact quiet.1) type
        (fun u is_ _ => by
          subst is_
          exact ⟨here, typed⟩) _ out covers'

/-- The judgments of a place below a root read there what the store has. -/
theorem based_root (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {q : PlaceAt} {root : String}
    (atRoot : q.root = some root)
    (formed : ∀ name, st.fresh name = true → (Act.read name root q.path : Act σ).formedIn st = true) {p : Place}
    {U : Owned} (got : a.store.get? p = some (.owned U)) (names : q.Names st a v p) (reads : ReadsAt st a v q p U)
    {ty : σ.Ty} (type : st.versionType root q.path = some ty) : PlaceBased σ st a v ⟨.root root, q.path⟩ U ty := by
  obtain ⟨name, called⟩ : ∃ name, st.unused "the base read" = name := ⟨_, rfl⟩
  have fresh := base_fresh laws st
  rw [called] at fresh
  obtain ⟨next, w, covers', content, keeps⟩ := read_named laws well runs covers fresh
    (act := .read name root q.path) (by simp only [PlaceAt.reading, atRoot]) (formed name fresh) got names reads
  obtain ⟨ver, at_, typeVer⟩ : ∃ ver, st.rootVer root = some ver ∧ (st.tyOf ver).bind (fun t => pathTy σ t q.path) = some ty := by
    unfold State.versionType at type
    cases at_ : st.rootVer root with
    | none => rw [at_] at type; simp at type
    | some ver =>
      rw [at_, Option.bind_some] at type
      cases node : st.node? ver with
      | none => rw [node] at type; simp at type
      | some n =>
        obtain ⟨_, kind, base⟩ := n
        rw [node] at type
        cases kind with
        | val _ => simp at type
        | ver _ =>
          refine ⟨ver, rfl, ?_⟩
          unfold State.tyOf
          rw [node]
          exact type
  obtain ⟨m, mem, is_, ofType, _⟩ := readPlace_found laws (readable_of_wf well) (fresh_parts fresh).1 (fresh_alias fresh)
    at_ typeVer
  have next : (st.readPlace name root q.path).WellFormed = true := next
  have typeName : (st.readPlace name root q.path).tyOf ((st.readPlace name root q.path).canon name) = some ty := by
    rw [← is_, ← ofType]
    exact tyOf_of_mem (wf_parts next).1 mem
  refine ⟨st.readPlace name root q.path, w, name, next, covers', content, typeName, keeps, ?_⟩
  unfold State.bindPlace
  rw [called]
  show ((st.readPlace name root q.path).tyOf ((st.readPlace name root q.path).canon name)).map _ = _
  rw [typeName]
  rfl

/-- The judgments of a place whose root the code does not know read there what the store
has where the reference leads. -/
theorem based_through (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {q : PlaceAt} {ref : String}
    (unknown : q.root = none) (through : q.through = some ref)
    (formed : ∀ name, st.fresh name = true → (Act.readThrough name ref q.path : Act σ).formedIn st = true) {p : Place}
    {U : Owned} (got : a.store.get? p = some (.owned U)) (names : q.Names st a v p) (reads : ReadsAt st a v q p U)
    {ty : σ.Ty} (type : ((st.tyOf (st.canon ref)).bind σ.referent).bind (fun t => pathTy σ t q.path) = some ty) :
    PlaceBased σ st a v ⟨.through ref, q.path⟩ U ty := by
  obtain ⟨name, called⟩ : ∃ name, st.unused "the base read" = name := ⟨_, rfl⟩
  have fresh := base_fresh laws st
  rw [called] at fresh
  have formed := formed name fresh
  obtain ⟨next, w, covers', content, keeps⟩ := read_named laws well runs covers fresh
    (act := .readThrough name ref q.path) (by simp only [PlaceAt.reading, unknown, through, Option.map_some]) formed got
    names reads
  obtain ⟨u, leads, valued⟩ := RootTypes.value_readThrough laws (wellFormed_iff.1 well) formed
  have same : u = ty := Option.some.inj (leads.symm.trans type)
  subst same
  have typeName : (st.readThrough name ref q.path).tyOf ((st.readThrough name ref q.path).canon name) = some u := valued
  refine ⟨st.readThrough name ref q.path, w, name, next, covers', content, typeName, keeps, ?_⟩
  unfold State.bindPlace
  rw [called]
  show ((st.readThrough name ref q.path).tyOf ((st.readThrough name ref q.path).canon name)).map _ = _
  rw [typeName]
  rfl

/-- The value at a place has the variant that is derived of it. -/
theorem PlaceBased.variant (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} {a : ArrivalAt σ} (folds : StoresFold a) {v : SValuation} {p : ActPath} {U : Owned} {ty : σ.Ty}
    (based : PlaceBased σ st a v p U ty) (typed : σ.typed U ty = true) {variant f : String} {idx : String → Option Int}
    {view : State σ} {enum : Term} {t : σ.Ty} (bound : st.bindPlace p = some (view, enum, t))
    (asked : askRel derives view (.isV enum false variant) = []) : StepHolds σ idx U ty (.payload variant f) := by
  obtain ⟨S, w, name, well, covers, content, type, _, is_⟩ := based
  rw [is_] at bound
  cases bound
  exact asked_variant laws sound well covers folds content type typed asked

/-! ## The length of a value -/

/-- The literal a type fixes for `len`, by whatever name the value is read, is the length
of each value of it. -/
theorem fixedLen_named (laws : StateLaws σ) {ty : σ.Ty} {base : String} (apart : base ≠ lenProbe) {l : Term}
    (h : fixedLen σ ty (.name base) = some l) {w : Owned} {n : Int} (measure : σ.measure ty "len" w = some n)
    (f : RelFrame σ.toRelSetting) : ∃ b s, l = .lit b s n := by
  unfold fixedLen at h
  obtain ⟨rel, listed, found⟩ := List.exists_of_findSome?_eq_some h
  let g : RelFrame σ.toRelSetting :=
    { f with roots := [⟨base, .constant "", .owned w, ty⟩], bound := [(lenProbe, n)] }
  have true_ : evalRel σ.toRelSetting g rel = some true := by
    have other : (base == lenProbe) = false := by simpa using apart
    refine laws.measures ty "len" (.name base) (.name lenProbe) g w n ?_ measure ?_ rel listed
    · simp [evalVal, g, RelFrame.lookup, List.lookup, other]
    · simp [evalVal, g]
  split at found
  · next y b s z =>
    split at found
    · next is_ =>
      cases found
      have is_ : y = lenProbe := by simpa using is_
      subst is_
      have same : n = z := by simpa [evalRel, evalVal, g, Cmp.eval] using true_
      subst same
      exact ⟨b, s, rfl⟩
    · cases found
  · cases found

/-- A comparison of an operand with the length of a value, asked in a view of both, holds
of the operand's value and the value's measure `len`. -/
theorem asked_bound (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {op : Cmp} {y x root ver : String} {U : Owned} {ty : σ.Ty} {b : Nat} {g : Bool} {z n : Int}
    (content : contentIn (evalAll σ v st) (st.canon y) = some (.owned U)) (type : st.tyOf (st.canon y) = some ty)
    (typed : σ.typed U ty = true) (noInt : ∀ b s z, U ≠ .int b s z) (holds : OperandHolds σ st v x (.owned (.int b g z)))
    (measure : σ.measure ty "len" U = some n) (made : MadeName root) (made' : MadeName ver) {len : Term}
    (is_ : fixedLen σ ty (st.bindOperand "the base" "the base's version" y).2 = some len ∨
      len = .measure (st.bindOperand "the base" "the base's version" y).2 "len")
    (asked : askRel derives ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1
      (.cmp op ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).2 len) = []) :
    op.eval z n = true := by
  have fits : typedHeld σ (.owned U) ty = true := by
    unfold typedHeld
    rw [Bool.and_eq_true]
    exact ⟨inTypeRange_of_typed laws typed, typed⟩
  have base : OperandHolds σ st v y (.owned U) := ⟨content, ty, type, fits⟩
  have V0 := OperandView.refl (σ := σ) well
  obtain ⟨_, hasBase, _⟩ := holds_in_view well V0 base
  obtain ⟨_, hasOffset, _⟩ := holds_in_view well V0 holds
  obtain ⟨bs1, V1, grown1, reads1⟩ := bindOperandViews σ st st [] "the base" "the base's version" y V0
    (madeName_of (by decide)) (madeName_of (by decide)) hasBase
  obtain ⟨bs2, V2, grown2, reads2⟩ := bindOperandViews σ st _ bs1 root ver x V1 made made'
    (by rw [V1.canon]; exact V1.has hasOffset)
  obtain ⟨baseIs, _, tyB, typeB, stB, _⟩ := holds_in_view well V2 base
  rw [type] at stB
  cases stB
  obtain ⟨offsetIs, _, tyO, typeO, _, typedO⟩ := holds_in_view well V2 holds
  have bound : BoundTyped σ st ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v bs2 := by
    intro e inside c t held isType
    have which : e.2 = st.canon y ∨ e.2 = st.canon x := by
      rcases grown2.only e inside with old | new
      · rcases grown1.only e old with none_ | new
        · cases none_
        · exact .inl (by simpa using new)
      · exact .inr (by simpa using new)
    rcases which with which | which
    · rw [which] at held isType
      rw [baseIs] at held
      rw [typeB] at isType
      cases held
      cases isType
      exact fits
    · rw [which] at held isType
      rw [offsetIs] at held
      rw [typeO] at isType
      cases held
      cases isType
      exact typedO
  have described := view_models laws well covers folds V2 bound boundRoot
  have offset := reads2.holds V2 (a := a) (root := boundRoot) offsetIs typeO
  have offsetVal : evalVal σ.toRelSetting (viewFrame σ st
      ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)
      ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).2 = some (.int z) := offset.value
  have close : evalVal σ.toRelSetting (viewFrame σ st
      ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2) len = some (.int n) →
      (∀ t ∈ len.reads, readHolds σ.toRelSetting (viewFrame σ st
        ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2) t = true) →
      (∀ u ∈ len.readUses [], u.selection = none ∧ u.available σ (viewFrame σ st
        ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)) →
      op.eval z n = true := by
    intro value reads uses
    have true_ := derived_holds sound described (askRel_nil asked) (by
      intro t inside
      rcases List.mem_append.1 (show t ∈ Term.reads _ ++ len.reads from inside) with here | here
      · exact offset.reads _ here
      · exact reads _ here) (by
      intro u inside
      rcases List.mem_append.1 (show u ∈ Term.readUses [] _ ++ len.readUses [] from inside) with here | here
      · exact offset.uses _ here
      · exact uses _ here)
    simpa [evalRel, offsetVal, value] using true_
  rcases reads1.mono grown2 with ⟨r, name_, listed⟩ | ⟨b', s', z', u, lit, node⟩
  · have apart : r ≠ lenProbe := by
      intro same
      obtain ⟨c, t, chars, _, space⟩ := V2.made _ listed
      rw [show (r, st.canon y).1 = "%len" from same, show "%len".toList = ['%', 'l', 'e', 'n'] by decide] at chars
      cases chars
      exact absurd space (by decide)
    rw [name_] at is_
    rcases is_ with fixed | rfl
    · obtain ⟨b', s', rfl⟩ := fixedLen_named laws apart fixed measure (viewFrame σ st
        ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)
      refine close (by simp only [evalVal]) (fun t inside => ?_) (fun u inside => ?_)
      · simp [Term.reads, Term.norm, Term.normAt, Term.formedReads] at inside
      · simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn] at inside
    · have looked := V2.lookup_bound (a := a) (root := boundRoot) listed baseIs typeB
      have free : (viewFrame σ st ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot
        bs2).bound = [] := rfl
      have there : readAt σ.toRelSetting (viewFrame σ st
          ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)
          false (.name r) = some (.held (boundRoot r) (.owned U), ty, false) := by
        simp [readAt, free, looked]
      have value : evalVal σ.toRelSetting (viewFrame σ st
          ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)
          (.measure (.name r) "len") = some (.int n) := by
        rw [rel_evalVal_measure, there]
        show ((Cursor.measure σ.toRelSetting (.held (boundRoot r) (.owned U)) ty "len").map Val.int) = _
        rw [show Cursor.measure σ.toRelSetting (.held (boundRoot r) (.owned U)) ty "len" = some n from measure]
        rfl
      refine close value (fun t inside => ?_) (fun u inside => ?_)
      · have which : t = .name r ∨ t = .measure (.name r) "len" := by
          simpa [Term.reads, Term.norm, Term.normAt, Term.formedReads] using inside
        rcases which with rfl | rfl
        · unfold readHolds
          rw [there]
        · unfold readHolds
          rw [rel_readAt_measure, value]
          rfl
      · have which : u = ⟨[], r, .measure (.name r) "len", none⟩ := by
          simpa [Term.readUses, Term.norm, Term.normAt, Term.usesIn] using inside
        subst which
        refine ⟨rfl, ?_, fun e found _ => ?_⟩
        · unfold readHolds
          dsimp only
          rw [there]
        · dsimp only at found
          rw [looked] at found
          cases found
          exact ⟨U, rfl⟩
  · have same := lit_content V2 node baseIs
    cases same
    exact absurd rfl (noInt _ _ _)

/-- The length of a base no run starts in is that of the value there. -/
theorem lengthAt_whole {st : State σ} {base : PathBase} {path : SPath} {r : State σ × Term}
    (h : st.lengthAt ⟨base, path⟩ = some r) (whole : path ≠ [] ∨ st.startsInRun base = false) :
    ∃ t ty, st.bindPlace ⟨base, path⟩ = some (r.1, t, ty) ∧ (fixedLen σ ty t = some r.2 ∨ r.2 = .measure t "len") := by
  have go : ((st.bindPlace ⟨base, path⟩).bind fun (view, t, ty) =>
      match fixedLen σ ty t with
      | some n => some (view, n)
      | none => if σ.hasMeasure ty "len" then some (view, .measure t "len") else none) = some r →
      ∃ t ty, st.bindPlace ⟨base, path⟩ = some (r.1, t, ty) ∧ (fixedLen σ ty t = some r.2 ∨ r.2 = .measure t "len") := by
    intro is_
    obtain ⟨⟨view, t, ty⟩, bound, is_⟩ := Option.bind_eq_some_iff.1 is_
    dsimp only at is_
    split at is_
    · next fixed =>
      cases is_
      exact ⟨t, ty, bound, .inl fixed⟩
    · split at is_
      · cases is_
        exact ⟨t, ty, bound, .inr rfl⟩
      · cases is_
  have quiet : ∀ ts : List RefTarget, ts.any (·.capture.isRun) = false → ts.isEmpty = false →
      ts.all (·.capture.isRun) = false ∧ ts.all (!·.capture.isRun) = true := by
    intro ts none_ some_
    rw [List.any_eq_false] at none_
    refine ⟨?_, List.all_eq_true.2 fun t inside => by simpa using none_ t inside⟩
    cases ts with
    | nil => cases some_
    | cons t ts =>
      rw [List.all_cons, Bool.eq_false_iff.2 (none_ t List.mem_cons_self), Bool.false_and]
  cases path with
  | cons s rest => exact go h
  | nil =>
    have whole : st.startsInRun base = false := whole.resolve_left fun no => no rfl
    cases base with
    | through ref =>
      have none_ : (st.targetsOf st.nodes.length ref).any (·.capture.isRun) = false := whole
      unfold State.lengthAt at h
      dsimp only at h
      cases some_ : (st.targetsOf st.nodes.length ref).isEmpty with
      | true => rw [some_] at h; cases h
      | false =>
        obtain ⟨one, two⟩ := quiet _ none_ some_
        rw [some_, one, two] at h
        exact go h
    | root x =>
      unfold State.lengthAt at h
      dsimp only at h
      cases projected : st.projectionOf x with
      | none =>
        rw [projected] at h
        exact go h
      | some ref =>
        have none_ : (st.targetsOf st.nodes.length ref).any (·.capture.isRun) = false := by
          unfold State.startsInRun at whole
          dsimp only at whole
          rw [projected] at whole
          exact whole
        rw [projected] at h
        dsimp only at h
        cases some_ : (st.targetsOf st.nodes.length ref).isEmpty with
        | true => rw [some_] at h; cases h
        | false =>
          obtain ⟨one, two⟩ := quiet _ none_ some_
          rw [some_, one, two] at h
          exact go h

/-- A comparison of an operand with the length of the value at a place holds of the
operand's value and the value's measure `len`. -/
theorem PlaceBased.bound (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} {a : ArrivalAt σ} (folds : StoresFold a) {v : SValuation} {base : PathBase} {path : SPath} {U : Owned}
    {ty : σ.Ty} (based : PlaceBased σ st a v ⟨base, path⟩ U ty) (typed : σ.typed U ty = true)
    (noInt : ∀ b s z, U ≠ .int b s z) (whole : path ≠ [] ∨ st.startsInRun base = false) {op : Cmp} {x root ver : String}
    {b : Nat} {g : Bool} {z n : Int} (holds : OperandHolds σ st v x (.owned (.int b g z)))
    (measure : σ.measure ty "len" U = some n) (made : MadeName root) (made' : MadeName ver) {r : State σ × Term}
    (len : st.lengthAt ⟨base, path⟩ = some r)
    (asked : askRel derives (r.1.bindOperand root ver x).1 (.cmp op (r.1.bindOperand root ver x).2 r.2) = []) :
    op.eval z n = true := by
  obtain ⟨S, w, name, well, covers, content, type, keeps, is_⟩ := based
  obtain ⟨t, ty', bound, term⟩ := lengthAt_whole len whole
  rw [is_] at bound
  obtain ⟨view, len⟩ := r
  cases bound
  exact asked_bound laws sound well covers folds content type typed noInt (keeps x _ holds) measure made made' term asked

/-! ## Where a subscript's bound is asked -/

/-- Each subscript of an act's place is judged in the value before it. -/
theorem subscript_at {c : SrcCode σ} {derives : State σ → Obligation → Bool} (accepted : subscriptRejections c derives = [])
    {p : SPt} {st : State σ} {pre post : List (Act σ)} {act : Act σ}
    (transfer : (p, some st, pre ++ act :: post) ∈ c.transfers derives) {base : PathBase} {i : String} {front tail : SPath}
    (place : act.place? = some ⟨base, front ++ .index i :: tail⟩) :
    ∃ r, (st.applyAll (evaluating ((⟨base, front ++ .index i :: tail⟩ : ActPath).namesTo (front.length + 1)) pre)).lengthAt
        ⟨base, front⟩ = some r ∧
      askRel derives (r.1.bindOperand "the offset" "the offset's version" i).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = [] := by
  unfold subscriptRejections at accepted
  have one := List.flatMap_eq_nil_iff.1 accepted _ transfer
  dsimp only at one
  have at_ : (act, pre.length) ∈ (pre ++ act :: post).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have here := DescribeProof.refusedAt_nil (List.flatMap_eq_nil_iff.1 one _ at_)
  dsimp only at here
  rw [place, List.take_left] at here
  have judged : judgeSubscripts derives st pre ⟨base, front ++ .index i :: tail⟩ = [] := by
    simpa only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] using here
  unfold judgeSubscripts at judged
  have atStep : (SStep.index i, front.length) ∈ (front ++ .index i :: tail).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have step := List.flatMap_eq_nil_iff.1 judged _ atStep
  dsimp only at step
  rw [List.take_left] at step
  cases bound : (st.applyAll (evaluating ((⟨base, front ++ .index i :: tail⟩ : ActPath).namesTo (front.length + 1)) pre)).lengthAt
      ⟨base, front⟩ with
  | none => rw [bound] at step; cases step
  | some r =>
    rw [bound] at step
    exact ⟨r, rfl, step⟩

end FormsProof

end Kernel
