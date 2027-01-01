module

public import Whitefoot.DescribeProof.BodyWrites
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.MovedRead
public import Whitefoot.DescribeProof.Forms.Unreferred

/-!
# A result list taken apart (part L8, #2187)

The machine writes each result to its own binding. The acts bind the whole
list to a name only they use, then read and declare each field. Every step
keeps what the next one needs of the state and the arrival (`Stands`). The
whole name brings no event of the machine, and no reference selects it.
-/

@[expose] public section


namespace Kernel.DescribeProof.TupleResult

open StateProof StateProof.Extend FormsProof StrandLocal OtherSteps

variable {σ : StateSetting} {hist : History → σ.History} {act : ActId}

/-- A later state with the same parameters still has the roots their
references are read by. -/
theorem rooted_more {S T : State σ} (hS : S.WellFormed = true) (hT : T.WellFormed = true) (kept : NodesKept S T)
    (known : T.known = S.known) (rooted : S.formalsRooted = true)
    (old : ∀ r ∈ T.roots, T.formal? r.1 = none ∨ ∃ r' ∈ S.roots, r'.1 = r.1)
    (still : ∀ r ∈ S.roots, ∃ r' ∈ T.roots, r'.1 = r.1) : T.formalsRooted = true := by
  have formal := JoinCovered.formal_same hS hT known
  simp only [State.formalsRooted, List.all_eq_true, Option.all_eq_true, Bool.and_eq_true] at rooted ⊢
  rintro ⟨r, ver⟩ mem d hd x hx
  rcases old _ mem with none_ | ⟨⟨r', v⟩, mem', eq⟩
  · rw [show T.formal? r = none from none_] at hd
    cases hd
  · have eq : r' = r := eq
    rw [eq] at mem'
    obtain ⟨⟨present, own⟩, entry⟩ := rooted (r, v) mem' d ((formal r).symm.trans hd) x hx
    obtain ⟨ver', at_⟩ := Option.isSome_iff_exists.1 present
    obtain ⟨⟨x', v'⟩, there, eq'⟩ := still (x, ver') (StateProof.mem_of_lookup S.roots at_)
    have eq' : x' = x := eq'
    rw [eq'] at there
    exact ⟨⟨ExitProof.lookup_isSome_of_mem there, by rw [formal x]; exact own⟩, kept.has entry⟩

/-- What the acts that take a result need of a state and an arrival whose
history is the trace `t`. -/
structure Stands (hist : History → σ.History) (act : ActId) (T : State σ) (b : ArrivalAt σ) (t : History)
    (prior : SValuation → Prop) : Prop where
  wf : T.WellFormed = true
  rooted : T.formalsRooted = true
  named : FormalsNamed T
  own : ∀ x, referentBinding x = none → b.place x = some (Place.binding act x)
  mine : ∀ r ∈ T.roots, ∀ p, b.place r.1 = some p → (∃ y, p.root = .binding act y) → p = Place.binding act r.1
  history : b.history = hist t
  last : RefsLast T act t b
  follow : ∀ v, prior v → CoversUnder σ T b v → versionsFollow σ T v b = true

variable {T : State σ} {b : ArrivalAt σ} {t : History} {prior : SValuation → Prop}

private theorem set_other {s : Store} {r : Root} {h : Option Held} {q : Place} (ne : q.root ≠ r) :
    (s.setRoot r h).get? q = s.get? q := by
  unfold Store.get?
  rw [Store.root?_setRoot_other s h ne]

/-- An owned declaration needs only the placement, the value and the
change in validity. A symbolic binding can use the unchanged history. -/
theorem owned_declaration (laws : StateLaws σ) (wf : T.WellFormed = true)
    (rooted : T.formalsRooted = true) {x root val ver : String} {u : Owned}
    (decl : (Act.declare x root val ver : Act σ).formedIn T = true)
    (place : b.place root = some (Place.binding act root))
    (fresh : FreshPlacement T b (Place.binding act root))
    (value : ∀ v, prior v → CoversUnder σ T b v →
      contentIn (evalAll σ v T) (T.canon val) = some (.owned u) ∧ ValueTyped T v val)
    (past : σ.History) :
    let b' : ArrivalAt σ :=
      { b with store := b.store.setRoot (.binding act root) (some (.owned u)), history := past, saved := none }
    let d : Act σ := .declare x root val ver
    historyAfter T b b' (Place.binding act root) (some (.owned u)) (.write (Place.binding act root)) = true →
    ActsTaken σ T [d] b b' prior (FromAct T d b b' prior) := by
  intro b' d changed
  have put : b.store.put (Place.binding act root) (some (.owned u)) = some b'.store := rfl
  refine taken_here fun v hv cover => ?_
  obtain ⟨content, stands⟩ := value v hv cover
  have stored := OwnWriteTyped.declare_typed (a1 := b') laws wf decl cover rooted place content.symm stands put
    rfl rfl fresh
  exact ⟨Place.binding act root, place, (congrArg (b.store.put (Place.binding act root)) content).trans put, rfl, rfl,
    fun _ _ => rfl, OwnWriteTaken.kept_constants put rfl, fresh, stored, by rw [content]; exact changed, rfl,
    fun _ loc => Option.some.inj (place.symm.trans loc), rfl⟩

/-- A binding takes an owned value. `t'` is the trace after, which has the
write and may have events that concern none of the references. -/
theorem Stands.declare (laws : StateLaws σ) (trace : ReadsTrace σ hist) (S : Stands hist act T b t prior)
    {x root val ver : String} {u : Owned} (decl : (Act.declare x root val ver : Act σ).formedIn T = true)
    (own : referentBinding root = none)
    (value : ∀ v, prior v → CoversUnder σ T b v →
      contentIn (evalAll σ v T) (T.canon val) = some (.owned u) ∧ ValueTyped T v val)
    {t' : History}
    (change : ∀ r ∈ T.roots, b.place r.1 = some (Place.binding act r.1) → ∀ h,
      b.store.get? (Place.binding act r.1) = some h → h.targets.isNone = false →
        refValid t' (.binding act r.1) =
          (refValid t (.binding act r.1) && !h.endedBy (.write (Place.binding act root))))
    (binds : ∀ r ∈ T.roots, b.place r.1 = some (Place.binding act r.1) → ∀ h,
      b.store.get? (Place.binding act r.1) = some h → h.targets.isNone = false →
        refValid t (.binding act r.1) = true → ∀ i ts base, lastBind t (.binding act r.1) = some (i, ts, base) →
          lastBind t' (.binding act r.1) = some (i, ts, base)) :
    let b' : ArrivalAt σ :=
      { b with store := b.store.setRoot (.binding act root) (some (.owned u)), history := hist t', saved := none }
    let d : Act σ := .declare x root val ver
    ActsTaken σ T [d] b b' prior (FromAct T d b b' prior) ∧
      Stands hist act (T.perform d) b' t' (FromAct T d b b' prior) := by
  intro b' d
  have w := wellFormed_iff.1 S.wf
  have place := S.own root own
  have new := OwnWriteTaken.declared_new decl
  have far : ∀ r ∈ T.roots, ∀ q, b.place r.1 = some q → q.root ≠ .binding act root := by
    intro r mem q loc eq
    rw [S.mine r mem q loc ⟨root, eq⟩] at eq
    exact new r mem (Root.binding.inj eq).2
  have fresh : FreshPlacement T b (Place.binding act root) :=
    fun r mem q loc => ov_overlaps_of_root (far r mem q loc)
  have put : b.store.put (Place.binding act root) (some (.owned u)) = some b'.store := rfl
  have after : b'.history = hist t' := rfl
  have changed : historyAfter T b b' (Place.binding act root) (some (.owned u))
      (.write (Place.binding act root)) = true := by
    rw [historyAfter, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨?_, .inr rfl⟩
    simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro r mem q at_
    right
    intro held there
    cases refers : held.targets.isNone with
    | true => exact .inl rfl
    | false =>
      obtain ⟨eq, _⟩ := S.last r mem q at_ held there refers
      rw [eq] at at_ there ⊢
      right
      rw [S.history, after, (trace t _).1, (trace t' _).1]
      exact change r mem at_ held there refers
  have out := perform_addsWF laws w _ decl
  obtain ⟨_, _, _, roots, _, _, known, _⟩ := declare_state decl
  have parts : ∀ r ∈ (T.perform d).roots, r = (root, ver) ∨ r ∈ T.roots := by
    intro r mem
    rw [show (T.perform d).roots = _ from roots] at mem
    exact (List.mem_cons.1 mem).imp_right fun h => (List.mem_filter.1 h).1
  refine ⟨owned_declaration laws S.wf S.rooted decl place fresh value (hist t') changed, ?_⟩
  · refine {
      wf := out.2.wellFormed
      rooted := rooted_more S.wf out.2.wellFormed out.1.kept known S.rooted (fun r mem => ?_) (fun r mem => ?_)
      named := S.named.same known
      own := S.own
      mine := fun r mem q loc at_ => ?_
      history := rfl
      last := fun r mem q loc h there refers => ?_
      follow := fun w from_ cover => ?_ }
    · rcases parts r mem with rfl | old
      · exact .inl ((S.named.same known).own own)
      · exact .inr ⟨r, old, rfl⟩
    · refine ⟨r, ?_, rfl⟩
      rw [show (T.perform d).roots = _ from roots]
      exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem, by simpa using new r mem⟩)
    · rcases parts r mem with rfl | old
      · exact (Option.some.inj (place.symm.trans loc)).symm
      · exact S.mine r old q loc at_
    · rcases parts r mem with rfl | old
      · have eq : q = Place.binding act root := (Option.some.inj (place.symm.trans loc)).symm
        rw [eq, get?_put_self put] at there
        cases there
        cases refers
      · have here : b.store.get? q = some h := (set_other (far r old q loc)).symm.trans there
        obtain ⟨eq, was⟩ := S.last r old q loc h here refers
        rw [eq] at here
        have loc : b.place r.1 = some (Place.binding act r.1) := (show b.place r.1 = some q from loc).trans (by rw [eq])
        refine ⟨eq, fun ok => ?_⟩
        have before := change r old loc h here refers
        rw [ok] at before
        have before := (Bool.and_eq_true_iff.1 before.symm).1
        obtain ⟨i, at_⟩ := was before
        exact ⟨i, binds r old loc h here refers before _ _ _ at_⟩
    · obtain ⟨v, batch, hv, cov, off, done, keeps, _⟩ := from_
      exact FollowsProof.follows_declare laws S.wf (coversUnder_supply batch off cov) decl done keeps cover
        (FollowsProof.versionsFollow_val (evalAll_supply v _ batch off) (S.follow v hv cov))

variable {tmp : String} {ty el : σ.Ty} {ps : Parts}

/-- A field of the list, which stands whole at the binding `tmp`, is read. -/
theorem Stands.read (laws : StateLaws σ) (S : Stands hist act T b t prior) (plain : referentBinding tmp = none)
    (typed : T.rootTyOf tmp = some ty)
    (packs : b.store.get? (Place.binding act tmp) = some (.owned (.agg false 0 ps))) {val r : String}
    (form : (Act.read val tmp [.field r] : Act σ).formedIn T = true) {k : Nat} (field : σ.field ty r = some (k, el))
    {u : Owned} (part : ps.get? k = some (some u)) :
    let d : Act σ := .read val tmp [.field r]
    ActsTaken σ T [d] b b prior (FromAct T d b b prior) ∧ Stands hist act (T.perform d) b t (FromAct T d b b prior) ∧
      ∀ w, FromAct T d b b prior w → CoversUnder σ (T.perform d) b w →
        contentIn (evalAll σ w (T.perform d)) ((T.perform d).canon val) = some (.owned u) ∧
          ValueTyped (T.perform d) w val := by
  intro d
  obtain ⟨ver, at_, has⟩ := RootTypes.rootTyOf_ver typed
  have none_ := S.named.own plain
  have inside : (Owned.agg false 0 ps).at? [k] = some u := by simp only [Owned.at?, part]
  have got : b.store.get? ⟨.binding act tmp, [k]⟩ = some (.owned u) := rel_get?_of_root packs inside
  have leads : pathTy σ ty [.field r] = some el := by simp only [pathTy, field, Option.bind_some]
  have walk : ∀ idx, walkPath σ idx (.agg false 0 ps) ty (SPath.canonical [.field r] T.canon) = some ([k], el) := by
    intro idx
    show walkPath σ idx (.agg false 0 ps) ty [.field r] = _
    simp only [walkPath, field, inside, Option.map_some]
  have places : ∀ v, CoversUnder σ T b v → placeUnder σ T v tmp [.field r] = some ⟨.binding act tmp, [k]⟩ := by
    intro v cover
    obtain ⟨p, loc, agree⟩ := cover.2.2.2.1 (tmp, ver) (StateProof.mem_of_lookup _ at_)
    dsimp only at loc agree
    obtain rfl := Option.some.inj ((S.own tmp plain).symm.trans loc)
    unfold RootAgreement at agree
    rw [none_] at agree
    have content : contentIn (evalAll σ v T) ver = some (.owned (.agg false 0 ps)) := agree.1.symm.trans packs
    have projection : T.projectionOf tmp = none := by
      unfold State.projectionOf
      rw [none_]
      rfl
    have off : ¬ (SPath.canonical [.field r] T.canon).isEmpty = true := Bool.false_ne_true
    have reach : (Owned.agg false 0 ps).partAt [k] = true := rfl
    rw [ValueActs.placeUnder_eq, cover.2.1, S.own tmp plain, at_]
    dsimp only
    rw [projection]
    dsimp only
    rw [ite_eq_right off, content, has]
    dsimp only
    rw [walk, Option.bind_some]
    dsimp only
    rw [ite_eq_left reach]
    exact rfl
  have took := fun v (cover : CoversUnder σ T b v) => read_taken laws S.wf form cover none_ (places v cover) got
  have quiet := perform_quiet laws (wellFormed_iff.1 S.wf) _ form rfl
  have old : ∀ r ∈ (T.perform d).roots, r ∈ T.roots := fun r mem => Eq.mp (congrArg (r ∈ ·) quiet.1.roots) mem
  refine ⟨taken_here fun v _ cover => (took v cover).1, {
      wf := quiet.2.wellFormed
      rooted := rooted_more S.wf quiet.2.wellFormed quiet.1.adds.kept quiet.1.known S.rooted
        (fun r mem => .inr ⟨r, old r mem, rfl⟩)
        (fun r mem => ⟨r, Eq.mpr (congrArg (r ∈ ·) quiet.1.roots) mem, rfl⟩)
      named := S.named.same quiet.1.known
      own := S.own
      mine := fun r mem => S.mine r (old r mem)
      history := S.history
      last := fun r mem => S.last r (old r mem)
      follow := fun w from_ cover => ?_ }, fun w from_ _ => ?_⟩
  · obtain ⟨v, batch, hv, cov, off, _, keeps, _⟩ := from_
    exact follows_same S.wf quiet.2.wellFormed quiet.1.adds.nodes quiet.1.roots quiet.1.known keeps
      (FollowsProof.versionsFollow_val (evalAll_supply v _ batch off) (S.follow v hv cov)) cover
  · obtain ⟨v, batch, _, cov, off, _, _, gives⟩ := from_
    have cov := coversUnder_supply batch off cov
    obtain ⟨_, content, value, _⟩ := took _ cov
    have content := (gives _ value).symm.trans content
    refine ⟨content, fun h g hg ht => ?_⟩
    obtain ⟨t0, u0, top, way, made⟩ := RootTypes.value_read laws (wellFormed_iff.1 S.wf) form
    rw [Option.some.inj (top.symm.trans typed), leads] at way
    have is : g = el := (Option.some.inj (ht.symm.trans made)).trans (Option.some.inj way).symm
    rw [Option.some.inj (hg.symm.trans content), is]
    exact typedHeld_of_typed laws (version_holds laws cov none_ at_ has
      (show pathTy σ ty (SPath.canonical [.field r] T.canon) = some el from leads) (places _ cov) got).2.1

/-- The acts that bind one field of the list at `tmp`. -/
def fieldActs (tmp : String) (val new root : String → String) : String × String → List (Act σ) := fun (r, x) =>
  [.read (val x) tmp [.field r], .declare x (root x) (val x) (new x)]

/-- The write of a result to its binding. -/
def writes (act : ActId) (root : String) : EvKind := .access { kind := .write, place := Place.binding act root }

variable {val new root : String → String}

private theorem same_trans {a b c : ArrivalAt σ} (h : a.sameBut b) (h' : b.sameBut c) : a.sameBut c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1,
    fun x ty k at_ => (h.2.2.2 x ty k at_).trans (h'.2.2.2 x ty k at_)⟩

/-- Binding an owned value changes nothing the comparison leaves out. -/
private theorem same_bound {b : ArrivalAt σ} {x : String} {h : Option Held} {past : σ.History} :
    b.sameBut { b with store := b.store.setRoot (.binding act x) h, history := past, saved := none } :=
  ⟨rfl, rfl, rfl, OwnWriteTaken.kept_constants (p := Place.binding act x) (h := h) rfl rfl⟩

/-- Every field in turn: the arrival ends with the results at their bindings,
and its trace with the machine's writes of them. -/
theorem Stands.fields (laws : StateLaws σ) (trace : ReadsTrace σ hist) (plain : referentBinding tmp = none)
    (own : ∀ x, referentBinding (root x) = none) : ∀ (zs : List ((String × String) × Owned)) {T : State σ}
    {b : ArrivalAt σ} {t : History} {prior : SValuation → Prop} (_ : Stands hist act T b t prior)
    (_ : T.rootTyOf tmp = some ty) (_ : b.store.get? (Place.binding act tmp) = some (.owned (.agg false 0 ps)))
    (_ : T.actsFormed ((zs.map Prod.fst).flatMap (fieldActs tmp val new root)) = true)
    (_ : ∀ z ∈ zs, ∃ k el, σ.field ty z.1.1 = some (k, el) ∧ ps.get? k = some (some z.2))
    (es : List Event) (_ : es.map (·.kind) = zs.map fun z => writes act (root z.1.2)),
    let acts := (zs.map Prod.fst).flatMap (fieldActs tmp val new root)
    ∃ b' out, ActsTaken σ T acts b b' prior out ∧ Stands hist act (T.applyAll acts) b' (t ++ es.toArray) out ∧
      b.sameBut b' ∧
      b'.store = putBindings b.store (zs.map fun z => Place.binding act (root z.1.2)) (zs.map Prod.snd) ∧
      ∀ r ∈ (T.applyAll acts).roots, (∃ r' ∈ T.roots, r'.1 = r.1) ∨ ∃ x, r.1 = root x
  | [], T, b, t, prior, S, _, _, _, _, es, kinds => by
    cases es with
    | cons _ _ => exact nomatch kinds
    | nil =>
      refine ⟨b, prior, .nil _ _ _, ?_, ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, rfl, fun r mem => .inl ⟨r, mem, rfl⟩⟩
      rw [show t ++ ([] : List Event).toArray = t by simp]
      exact S
  | ((r, x), u) :: zs, T, b, t, prior, S, typed, packs, form, each, es, kinds => by
    cases es with
    | nil => exact nomatch kinds
    | cons e es =>
      obtain ⟨kind, kinds⟩ := List.cons.inj kinds
      have kind : e.kind = .access { kind := .write, place := Place.binding act (root x) } := kind
      have split : ((((r, x), u) :: zs).map Prod.fst).flatMap (fieldActs (σ := σ) tmp val new root) =
          fieldActs tmp val new root (r, x) ++ (zs.map Prod.fst).flatMap (fieldActs tmp val new root) := by
        rw [List.map_cons, List.flatMap_cons]
      intro acts
      have eq : acts = _ := split
      rw [split] at form
      obtain ⟨one, rest⟩ := RootTypes.formed_append form
      obtain ⟨first, second⟩ := RootTypes.formed_cons one
      have second := RootTypes.formed_one second
      obtain ⟨k, el, field, part⟩ := each _ List.mem_cons_self
      obtain ⟨took1, S1, value⟩ := S.read laws plain typed packs first field part
      have w := wellFormed_iff.1 S.wf
      have quiet := perform_quiet laws w _ first rfl
      have typed1 := (RootTypes.rootTyOf_quiet w quiet.1 tmp).trans typed
      have ne : tmp ≠ root x := by
        obtain ⟨ver, at_, _⟩ := RootTypes.rootTyOf_ver typed1
        exact OwnWriteTaken.declared_new second (tmp, ver) (StateProof.mem_of_lookup _ at_)
      have unbinding : Unbinding e := fun _ _ _ is => by
        rw [kind] at is
        cases is
      have event : ∀ binding, invEvOf (fun _ => none) e binding = some (.write (Place.binding act (root x))) :=
        fun _ => by simp [invEvOf, kind]
      obtain ⟨took2, S2⟩ := S1.declare (t' := t.push e) laws trace second (own x) value
        (fun r mem loc h there refers =>
          valid_after_change (S1.last r mem _ loc h there refers).2 (event _) unbinding rfl)
        (fun _ _ _ _ _ _ _ _ _ _ at_ => (last_unbinding unbinding).trans at_)
      have typed2 : (T.applyAll (fieldActs tmp val new root (r, x))).rootTyOf tmp = some ty := by
        have parts := second
        simp only [Act.formedIn, Bool.and_eq_true] at parts
        have now := RootTypes.rootTyOf_declare (x := x) (root := root x) quiet.2 (fresh_name parts.1.1).new parts.2 tmp
        rw [ite_eq_right ne] at now
        exact now.trans typed1
      obtain ⟨b', out, took, S', alike, stored, roots⟩ := Stands.fields laws trace plain own zs S2 typed2
        ((set_other (q := Place.binding act tmp) fun is => ne (Root.binding.inj is).2).trans packs) rest
        (fun z mem => each z (List.mem_cons_of_mem _ mem)) es kinds
      rw [eq, State.applyAll_append, ConsumeKeeps.append_cons_toArray]
      refine ⟨b', out, (took1.append took2).append took, S',
        same_trans same_bound alike, stored, fun y mem => ?_⟩
      rcases roots y mem with ⟨y', mem', is⟩ | named
      · obtain ⟨_, _, _, now, _⟩ := declare_state second
        have mem' : y' ∈ (root x, new x) :: (T.perform (.read (val x) tmp [.field r])).roots.filter (·.1 != root x) :=
          Eq.mp (congrArg (y' ∈ ·) now) mem'
        rcases List.mem_cons.1 mem' with eq' | mem'
        · exact .inr ⟨x, by rw [← is, eq']⟩
        · exact .inl ⟨y', Eq.mp (congrArg (y' ∈ ·) quiet.1.roots) (List.mem_filter.1 mem').1, is⟩
      · exact .inr named

/-- Each name the fields are bound to is new to the state before them. -/
theorem fields_new (laws : StateLaws σ) : ∀ (l : List (String × String)) {T : State σ} (_ : WF T)
    (_ : T.actsFormed (l.flatMap (fieldActs tmp val new root)) = true), ∀ z ∈ l, ∀ r ∈ T.roots, r.1 ≠ root z.2
  | [], _, _, _, z, mem => nomatch mem
  | (r, x) :: l, T, w, form, z, mem => by
    rw [List.flatMap_cons] at form
    obtain ⟨one, rest⟩ := RootTypes.formed_append form
    obtain ⟨first, second⟩ := RootTypes.formed_cons one
    have second := RootTypes.formed_one second
    have quiet := perform_quiet laws w _ first rfl
    have fresh : ∀ y ∈ T.roots, y.1 ≠ root x := fun y hy =>
      OwnWriteTaken.declared_new second y (Eq.mpr (congrArg (y ∈ ·) quiet.1.roots) hy)
    rcases List.mem_cons.1 mem with rfl | mem
    · exact fresh
    · intro y hy
      obtain ⟨_, _, _, now, _⟩ := declare_state second
      refine fields_new laws l (RootTypes.applyAll_wf laws w one) rest z mem y ?_
      have kept : y ∈ (root x, new x) :: (T.perform (.read (val x) tmp [.field r])).roots.filter (·.1 != root x) :=
        List.mem_cons_of_mem _ (List.mem_filter.2
          ⟨Eq.mpr (congrArg (y ∈ ·) quiet.1.roots) hy, bne_iff_ne.2 (fresh y hy)⟩)
      exact Eq.mpr (congrArg (y ∈ ·) now) kept

/-- The whole list bound to `tmp`, and then each field to its name. The trace
first ends the callee's scope (`ends`), then has the machine's writes. -/
theorem tuple_taken (laws : StateLaws σ) (trace : ReadsTrace σ hist) {st : State σ} {info : CallInfo σ}
    (wf : st.WellFormed = true) (formed : info.formedIn st = true) {a1 a : ArrivalAt σ} {args : SValuation → Prop}
    {result : RootEntry σ.toRelSetting} {rs : List Owned} (typed : ResultEntry σ info result)
    (held : result.held = .owned (.agg false 0 (Parts.ofList (rs.map some)))) {whole : String}
    (plain : referentBinding tmp = none) (own : ∀ x, referentBinding (root x) = none) {l : List (String × String)}
    (size : rs.length = l.length)
    (fields : ∀ j r x, l[j]? = some (r, x) → ∃ el, σ.field info.resultTy r = some (j, el))
    (acted : (callContinuation σ st info).actsFormed
      (.declare tmp tmp info.result whole :: l.flatMap (fieldActs tmp val new root)) = true)
    (S : Stands hist act (callContinuation σ st info) a t (FromCall st info a1 a result.held args))
    {Z : Root → Prop} (mine : ∀ y, Z (.binding act y)) {ends es : List Event} (away : ∀ e ∈ ends, EvApart Z e)
    (within : ∀ r ∈ (callContinuation σ st info).roots, a.place r.1 = some (Place.binding act r.1) → ∀ h,
      a.store.get? (Place.binding act r.1) = some h → refValid t (.binding act r.1) = true →
        ∀ q ∈ h.places, Z q.root ∧ q.root ≠ .binding act tmp)
    (kinds : es.map (·.kind) = l.map fun z => writes act (root z.2)) :
    let S := callContinuation σ st info
    let acts : List (Act σ) := .declare tmp tmp info.result whole :: l.flatMap (fieldActs tmp val new root)
    ∃ b out, ActsTaken σ S acts a b (FromCall st info a1 a result.held args) out ∧
      Stands hist act (S.applyAll acts) b (t ++ ends.toArray ++ es.toArray) out ∧ a.sameBut b ∧
      b.store = putBindings
        (a.store.setRoot (.binding act tmp) (some (.owned (.agg false 0 (Parts.ofList (rs.map some))))))
        (l.map fun z => Place.binding act (root z.2)) rs ∧
      ∀ r ∈ (S.applyAll acts).roots, (∃ r' ∈ S.roots, r'.1 = r.1) ∨ r.1 = tmp ∨ ∃ x, r.1 = root x := by
  intro S0 acts
  obtain ⟨decl, rest⟩ := RootTypes.formed_cons acted
  have w := wellFormed_iff.1 S.wf
  have spared : ∀ {h : Held}, (∀ q ∈ h.places, q.root ≠ .binding act tmp) →
      h.endedBy (.write (Place.binding act tmp)) = false := by
    intro h off
    refine Bool.or_eq_false_iff.2 ⟨any_eq_false_of fun q mem => ?_,
      show h.support.places.any (rangePathEnds (.write (Place.binding act tmp))) = false from
        any_eq_false_of fun q mem => ?_⟩
    · exact (write_apart (Ne.symm (off q (List.mem_append_left _ mem)))).1
    · exact (write_apart (Ne.symm (off q (List.mem_append_right _ mem)))).2
  have quiet : ∀ r ∈ S0.roots, a.place r.1 = some (Place.binding act r.1) → ∀ h,
      a.store.get? (Place.binding act r.1) = some h → h.targets.isNone = false →
        refValid t (.binding act r.1) = true → ∃ i,
          lastBind t (.binding act r.1) = some (i, h.targets.getD [], h.support) ∧
          lastBind (t ++ ends.toArray) (.binding act r.1) = some (i, h.targets.getD [], h.support) ∧
          refValid (t ++ ends.toArray) (.binding act r.1) = true := by
    intro r mem loc h there refers valid
    obtain ⟨i, at_⟩ := (S.last r mem _ loc h there refers).2 valid
    have near := within r mem loc h there valid
    exact ⟨i, at_, valid_extend (fun q hq => (near q (List.mem_append_left _ hq)).1)
      (fun q hq => (near q (List.mem_append_right _ hq)).1) (mine _) ends at_ valid away⟩
  obtain ⟨took, S1⟩ := S.declare (t' := t ++ ends.toArray) laws trace decl plain
    (fun v from_ _ => by
      have found := ResultDeclaration.result_value laws wf formed typed from_
      rw [held] at found
      exact found)
    (fun r mem loc h there refers => by
      by_cases valid : refValid t (.binding act r.1) = true
      · obtain ⟨_, _, _, after⟩ := quiet r mem loc h there refers valid
        rw [valid, after, spared fun q hq => (within r mem loc h there valid q hq).2]
        rfl
      · rw [Bool.eq_false_iff.2 valid, Bool.false_and]
        refine Bool.eq_false_iff.2 fun ok => valid (valid_since ends t (fun e he q ts base is eq => ?_) ok).1
        exact (away e he).1 q ts base is (by rw [eq]; exact mine _))
    (fun r mem loc h there refers valid i ts base at_ => by
      obtain ⟨_, was, now, _⟩ := quiet r mem loc h there refers valid
      exact now.trans (was.symm.trans at_))
  have typed1 : (S0.perform (.declare tmp tmp info.result whole)).rootTyOf tmp = some info.resultTy := by
    have parts := decl
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    have now := RootTypes.rootTyOf_declare (x := tmp) (root := tmp) w (fresh_name parts.1.1).new parts.2 tmp
    obtain ⟨canon, is⟩ := ResultDeclaration.result_type laws wf formed
    rw [ite_eq_left rfl, canon, is] at now
    exact now
  have firsts : (l.zip rs).map Prod.fst = l := List.map_fst_zip (Nat.le_of_eq size.symm)
  have seconds : (l.zip rs).map Prod.snd = rs := List.map_snd_zip (Nat.le_of_eq size)
  have targets : (l.zip rs).map (fun z => Place.binding act (root z.1.2)) =
      l.map fun z => Place.binding act (root z.2) := by
    have over : (l.zip rs).map (fun z => Place.binding act (root z.1.2)) =
        ((l.zip rs).map Prod.fst).map fun z => Place.binding act (root z.2) := by
      rw [List.map_map]
      rfl
    rw [over, firsts]
  have events : es.map (·.kind) = (l.zip rs).map fun z => writes act (root z.1.2) := by
    have over : (l.zip rs).map (fun z => writes act (root z.1.2)) =
        ((l.zip rs).map Prod.fst).map fun z => writes act (root z.2) := by
      rw [List.map_map]
      rfl
    rw [over, firsts]
    exact kinds
  obtain ⟨b, out, took', S', alike, stored, roots⟩ := Stands.fields laws trace plain own (l.zip rs) S1 typed1
    (get?_put_self (s := a.store) (p := Place.binding act tmp) rfl) (by rw [firsts]; exact rest)
    (fun z mem => by
      obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
      obtain ⟨left, right⟩ := List.getElem?_zip_eq_some.1 at_
      obtain ⟨el, field⟩ := fields j z.1.1 z.1.2 left
      refine ⟨j, el, field, ?_⟩
      rw [get?_ofList, List.getElem?_map, right]
      rfl) es events
  rw [firsts] at took' S' roots
  rw [targets, seconds] at stored
  refine ⟨b, out, took.append (xs := [_]) took', S',
    same_trans same_bound alike, stored, fun y mem => ?_⟩
  rcases roots y mem with ⟨y', mem', is⟩ | named
  · obtain ⟨_, _, _, now, _⟩ := declare_state decl
    have mem' : y' ∈ (tmp, whole) :: S0.roots.filter (·.1 != tmp) := Eq.mp (congrArg (y' ∈ ·) now) mem'
    rcases List.mem_cons.1 mem' with eq' | mem'
    · exact .inr (.inl (by rw [← is, eq']))
    · exact .inl ⟨y', (List.mem_filter.1 mem').1, is⟩
  · exact .inr (.inr named)

end Kernel.DescribeProof.TupleResult
