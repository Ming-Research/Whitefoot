module

public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.DescribeProof.Expressions.ObservedMeasures
public import Whitefoot.DescribeProof.Expressions.ReadRoutes

/-!
# Measures below a contract's selected reference

The argument path and the path inside the clause compose in the store.
Only the actual observation needs to be typed. The other operand contributes
the number visible through the version for this particular moment.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.ReferencesSelect

open StateProof StateProof.Writes

variable {σ : StateSetting}

/-! ## A walk by its first step -/

/-- Whether the value above a path's last step has the part it names, which may
hold no value. -/
def room (w : Owned) (t : Path) : Bool :=
  (w.at? t.dropLast).any fun c => decide (t.getLast?.getD 0 < c.partCount)

theorem room_one (w : Owned) (i : Nat) : room w [i] = decide (i < w.partCount) := by
  show (w.at? []).any _ = _
  rw [at_nil]
  rfl

theorem room_slot (w : Owned) (ty : σ.Ty) (k : Nat) :
    room w (σ.toRelSetting.slotPath ty k) = (w.at? (σ.slotsPath ty)).any fun a => decide (k < a.partCount) := by
  unfold room RelSetting.slotPath
  rw [List.dropLast_concat, List.getLast?_concat]
  rfl

/-- A walk goes to the first step's part, and on from the value there. -/
theorem walk_cons (idx : String → Option Int) (w : Owned) (ty : σ.Ty) (s : SStep) (rest : SPath) :
    walkPath σ idx w ty (s :: rest) =
      ((Writes.stepAt idx s).bind fun o => ObservationStep.part σ w ty o).bind fun e =>
        match w.at? e.1 with
        | some c => (walkPath σ idx c e.2 rest).map fun x => (e.1 ++ x.1, x.2)
        | none => if rest.isEmpty && room w e.1 then some e else none := by
  cases s with
  | field f =>
    have hr : ((Writes.stepAt idx (.field f)).bind fun o => ObservationStep.part σ w ty o) =
      (σ.field ty f).map fun e => ([e.1], e.2) := rfl
    rw [hr]
    simp only [walkPath]
    cases σ.field ty f with
    | none => rfl
    | some e =>
      obtain ⟨i, el⟩ := e
      simp only [Option.map_some, Option.bind_some, room_one]
      cases w.at? [i] <;> rfl
  | payload vn f =>
    have hr : ((Writes.stepAt idx (.payload vn f)).bind fun o => ObservationStep.part σ w ty o) =
      ObservationStep.part σ w ty (.payload vn f) := rfl
    rw [hr]
    simp only [walkPath, ObservationStep.part]
    cases σ.variants ty with
    | none => rfl
    | some vs =>
      cases σ.payloadField ty vn f with
      | none => rfl
      | some e =>
        obtain ⟨i, el⟩ := e
        dsimp only
        by_cases hc : (w.tag?.isSome && indexIn vn vs == w.tag?) = true
        · simp only [hc, ↓reduceIte, Option.bind_some, room_one]
          cases w.at? [i] <;> rfl
        · rw [ite_eq_right hc, ite_eq_right hc]
          rfl
  | index x =>
    rw [part_index]
    simp only [walkPath]
    cases σ.element ty with
    | none => rfl
    | some el =>
      cases idx x with
      | none => rfl
      | some z =>
        dsimp only [Option.bind_some]
        cases σ.slot ty w z with
        | none => rfl
        | some k =>
          simp only [Option.map_some, Option.bind_some, room_slot]
          cases w.at? (σ.toRelSetting.slotPath ty k) <;> rfl

end DescribeProof.ReferencesSelect

namespace FormsProof

open StateProof StateProof.Growing

variable {σ : StateSetting}

/-! ## A path after a path -/

/-- A walk along one path and then another from the value found there is a walk
along both. -/
theorem walk_join {idx : String → Option Int} : ∀ {a : SPath} {w c : Owned} {ty t1 t2 : σ.Ty} {q1 q2 : Path} {b : SPath},
    walkPath σ idx w ty a = some (q1, t1) → w.at? q1 = some c → walkPath σ idx c t1 b = some (q2, t2) →
      walkPath σ idx w ty (a ++ b) = some (q1 ++ q2, t2)
  | [], w, c, ty, t1, t2, q1, q2, b, first, found, second => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at first
    obtain ⟨rfl, rfl⟩ := first
    simp only [Owned.at?, Option.some.injEq] at found
    subst found
    exact second
  | s :: a, w, c, ty, t1, t2, q1, q2, b, first, found, second => by
    rw [DescribeProof.ReferencesSelect.walk_cons] at first
    rw [List.cons_append, DescribeProof.ReferencesSelect.walk_cons]
    obtain ⟨⟨p, el⟩, step, first⟩ := Option.bind_eq_some_iff.1 first
    rw [step, Option.bind_some]
    dsimp only at first ⊢
    cases part : w.at? p with
    | none =>
      rw [part] at first
      dsimp only at first
      split at first
      · cases first
        rw [part] at found
        cases found
      · cases first
    | some w1 =>
      rw [part] at first
      obtain ⟨⟨r, t⟩, walk, same⟩ := Option.map_eq_some_iff.1 first
      cases same
      rw [rel_at?_append, part] at found
      dsimp only
      rw [walk_join walk found second, Option.map_some, List.append_assoc]

/-- A walk in what the store holds at a place selects the place it ends at. -/
theorem selected_of_walk {S : Store} {idx : String → Option Int} {ty t : σ.Ty} {p : Place} {ks : List Place}
    {path : SPath} {W : Owned} {r : Path} (held : ownedAt S p = some W) (walk : walkPath σ idx W ty path = some (r, t)) :
    selectedPlace σ S idx ty (.ref p ks) path = some ⟨p.root, p.path ++ r⟩ := by
  unfold selectedPlace
  cases path with
  | nil =>
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    obtain ⟨rfl, _⟩ := walk
    simp
  | cons s rest => simp [held, walk]

/-- What a path selects from the place another path selected, both together
select. -/
theorem selected_join {S : Store} {idx : String → Option Int} {base ty : σ.Ty} {h : Held} {a b : SPath} {p q : Place}
    {ks : List Place} {u : Owned} (first : selectedPlace σ S idx base h a = some p) (leads : pathTy σ base a = some ty)
    (second : selectedPlace σ S idx ty (.ref p ks) b = some q) (held : ownedAt S q = some u) :
    selectedPlace σ S idx base h (a ++ b) = some q := by
  obtain ⟨W, r, t, whole, rfl, walk, part⟩ := selected_ref second held
  cases h with
  | owned _ => simp [selectedPlace] at first
  | ref p0 ks0 =>
    obtain ⟨W0, r0, t0, whole0, rfl, walk0, part0⟩ := selected_ref first whole
    have same := Writes.walk_type walk0
    rw [leads] at same
    cases same
    have both := selected_of_walk (ks := ks0) whole0 (walk_join walk0 part0 walk)
    rw [both]
    simp only [List.append_assoc]
  | range b0 es ks0 =>
    obtain ⟨x, rest, z, el, q0, c, r0, t0, rfl, index, low, element, at_, whole0, walk0, part0, rfl⟩ :=
      selected_range first whole
    have same := Writes.walk_type walk0
    have inner : pathTy σ el rest = some ty := by
      have := leads
      simp only [pathTy, element, Option.bind_some] at this
      exact this
    rw [inner] at same
    cases same
    have both := selected_of_walk (ks := []) whole0 (walk_join walk0 part0 walk)
    have under : ∀ (tail : SPath) (e : Place), selectedPlace σ S idx el (.ref q0 []) tail = some e →
        selectedPlace σ S idx base (.range b0 es ks0) (.index x :: tail) = some e := by
      intro tail e eq
      simpa [selectedPlace, index, low, guard, element, derefStep, at_] using eq
    rw [List.cons_append, under _ _ both]
    simp only [List.append_assoc]

end FormsProof

namespace StateProof

open Growing

variable {σ : StateSetting}

/-- At a type without a frame default, the numerical witness from the
version passes the value filter even when the rest of it is untyped. -/
theorem checked_operand_range {ty : σ.Ty} (absent : defaultHeld σ ty = none) (x : Owned) :
    inTypeRange σ (.owned x) ty = true := by
  unfold defaultHeld at absent
  unfold inTypeRange
  cases r : σ.range ty with
  | some pair => cases pair; rw [r] at absent; cases absent
  | none =>
    cases vs : σ.variants ty with
    | none => rfl
    | some names =>
      cases names with
      | nil => rfl
      | cons _ _ => rw [r, vs] at absent; cases absent

/-- A defined measure of the actual part is preserved once the selected
node gives the same number. The type evidence stays with the actual part. -/
theorem checked_part_keeps (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} {k x y m : String} {ty : σ.Ty} {sv : SVal} {u b : Owned} {z : Int}
    (checked : ⟨k, .val (.checkedMeasure x y m), ty⟩ ∈ st.nodes)
    (operand : ⟨y, .val sv, ty⟩ ∈ st.nodes) (absent : defaultHeld σ ty = none)
    (actual : contentValue (evalAll σ v st) x = some u) (fits : σ.typed u ty = true)
    (value : σ.measure ty m u = some z)
    (selected : nodeContent σ v (evalAll σ v st) st.tyOf ⟨y, .val sv, ty⟩ = some (.owned b))
    (same : σ.measure ty m b = some z) :
    contentIn (evalAll σ v st) k = some (.owned u) := by
  have content := node_content well v operand
  rw [evalNode_val rfl, selected] at content
  have got : contentIn (evalAll σ v st) y = some (.owned b) :=
    content.trans (filter_some_of (checked_operand_range absent b))
  exact checkedMeasure_keeps well v checked actual (contentValue_of got)
    (tyOf_of_mem (wf_parts well).1 operand) value same (inTypeRange_of_typed laws fits)

/-- The version follows both paths. A whole read recovers the actual part,
while a measure observation recovers only its number. -/
theorem plain_measure_number {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} {entry S : Store} {root ver m : String} {p q e : Place} {ks : List Place}
    {prefixPath suffix : SPath} {base target ty : σ.Ty} {u : Owned} {z : Int} {whole : Bool}
    (holds : VersionOf st (evalAll σ v st) entry S root ver p whole)
    (typed : st.tyOf ver = some base) (plain : st.projectionOf root = none)
    (known : st.versionRead root (prefixPath ++ suffix) = true ∨
      st.measureKnown root (prefixPath ++ suffix) m = true)
    (fixed : ∀ y ∈ (prefixPath ++ suffix).subscripts, st.canon y = y)
    (first : selectedPlace σ S (contentIndex (evalAll σ v st)) base (.ref p) prefixPath = some q)
    (leads : pathTy σ base prefixPath = some target)
    (second : selectedPlace σ S (contentIndex (evalAll σ v st)) target (.ref q ks) suffix = some e)
    (owned : ownedAt S e = some u) (pathType : pathTy σ base (prefixPath ++ suffix) = some ty)
    (value : σ.measure ty m u = some z) :
    ∃ b, readContent σ (evalAll σ v st) st.tyOf ver (prefixPath ++ suffix) = some (.owned b) ∧
      σ.measure ty m b = some z := by
  have selected := FormsProof.selected_join first leads second owned
  by_cases direct : whole = true ∨ st.versionRead root (prefixPath ++ suffix) = true
  · obtain ⟨V, r, _, there, _, walk, part⟩ := version_at (t := st) well holds typed plain rfl direct
      (fun y hy => ⟨fixed y hy, rfl⟩) selected owned
    exact ⟨u, readContent_of there typed walk part, value⟩
  have partialRead := known.resolve_left (fun h => direct (.inr h))
  have isFalse : whole = false := Bool.eq_false_iff.2 (fun h => direct (.inl h))
  subst whole
  obtain ⟨V, r, b, there, walk, part, same⟩ :=
    measure_number_at well holds typed plain partialRead fixed selected owned pathType value
  exact ⟨b, readContent_of there typed walk part, same⟩

/-- A projected version is addressed by the captured reference. The
whole and partial cases use the same address. Only the former identifies
the value found there with the actual part. -/
theorem projected_measure_number {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} {entry S : Store} {root ver m : String} {p q e : Place} {ks : List Place}
    {prefixPath suffix : SPath} {base target ty : σ.Ty} {u : Owned} {z : Int} {whole : Bool}
    {d : FormalReads} {parent : Held}
    (holds : VersionOf st (evalAll σ v st) entry S root ver p whole)
    (typed : st.tyOf ver = some base) (formal : st.formal? root = some d) (mode : d.mode.isSome = true)
    (known : st.versionRead root (prefixPath ++ suffix) = true ∨
      st.measureKnown root (prefixPath ++ suffix) m = true)
    (fixed : ∀ y ∈ (prefixPath ++ suffix).subscripts, st.canon y = y)
    (captured : contentIn (evalAll σ v st) d.capture = some parent)
    (refers : (st.tyOf d.capture).bind σ.referent = some base)
    (first : selectedPlace σ S (contentIndex (evalAll σ v st)) base parent prefixPath = some q)
    (leads : pathTy σ base prefixPath = some target)
    (second : selectedPlace σ S (contentIndex (evalAll σ v st)) target (.ref q ks) suffix = some e)
    (owned : ownedAt S e = some u) (pathType : pathTy σ base (prefixPath ++ suffix) = some ty)
    (value : σ.measure ty m u = some z) :
    ∃ V r b, contentValue (evalAll σ v st) ver = some V ∧
      (⟨root, d.capture, some d.capture, []⟩ : RangeSource).address σ (contentIndex (evalAll σ v st))
        (v.place root) (some parent) (some parent) (st.tyOf d.capture) (some V)
        (prefixPath ++ suffix) = some (e, r) ∧ V.at? r = some b ∧ σ.measure ty m b = some z := by
  have selected := FormsProof.selected_join first leads second owned
  by_cases direct : whole = true ∨ st.versionRead root (prefixPath ++ suffix) = true
  · obtain ⟨V, r, there, address, part⟩ :=
      version_slot (t := st) (ref := d.capture) (base := v.place root) well holds typed formal mode
        rfl direct (fun y hy => ⟨fixed y hy, rfl⟩) captured refers selected owned
    exact ⟨V, r, u, there, address, part, value⟩
  have partialRead := known.resolve_left (fun h => direct (.inr h))
  have isFalse : whole = false := Bool.eq_false_iff.2 (fun h => direct (.inl h))
  subst whole
  obtain ⟨V, r, b, there, address, part, same, _⟩ :=
    measure_number_slot (at0 := v.place root) well holds typed formal mode partialRead fixed
      captured refers selected owned pathType value
  exact ⟨V, r, b, there, address, part, same⟩

/-- Both contract maps may supply the version for their own moment. The
selected target determines which version is used, including at a join. -/
theorem plain_measure_source (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} (chooses : v.choosesIn st) {entry S : Store} {ref m : String}
    {versions : String → Option String} {t : RefTarget} {sv : SVal} {suffix : SPath}
    {p q e : Place} {ks : List Place} {base target ty : σ.Ty} {u : Owned} {z : Int} {whole : Bool}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (source : st.measureSource versions ref suffix m = some (ty, sv))
    (holds : ∀ ver, versions t.root = some ver →
      VersionOf st (evalAll σ v st) entry S t.root ver p whole ∧ st.tyOf ver = some base)
    (capture : t.capture = .plain)
    (view : ∀ c, st.projectionOf t.root = some c →
      (st.tyOf c).bind σ.referent = some base)
    {parent : Held} (held : parentIn (evalAll σ v st) (st.projectionOf t.root) p = some parent)
    (first : selectedPlace σ S (contentIndex (evalAll σ v st)) base parent t.path = some q)
    (leads : pathTy σ base t.path = some target)
    (second : selectedPlace σ S (contentIndex (evalAll σ v st)) target (.ref q ks)
      (suffix.canonical st.canon) = some e)
    (owned : ownedAt S e = some u) (value : σ.measure ty m u = some z)
    (n : SNode σ) (kind : n.kind = .val sv) :
    ∃ b, nodeContent σ v (evalAll σ v st) st.tyOf n = some (.owned b) ∧ σ.measure ty m b = some z := by
  obtain ⟨c, ver, origin, r, _, version, read, layout, content⟩ :=
    FormsProof.measureSource_chosen well chooses one source
  obtain ⟨agreement, typed⟩ := holds ver version
  rw [content n kind]
  unfold State.refReadVersion at read
  split at read
  · obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨_, checks, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨last, lastType, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨_, sameLast, read⟩ := Option.bind_eq_some_iff.1 read
    cases Option.some.inj read
    have pathType : pathTy σ base (t.path ++ suffix.canonical st.canon) = some ty := by
      rw [typed, Option.bind_some] at lastType
      rw [← laws.same_ty _ _ (of_guard_some sameLast)]
      exact lastType
    have checks := of_guard_some checks
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at checks
    obtain ⟨⟨_, values⟩, known⟩ := checks
    have fixed : ∀ y ∈ (t.path ++ suffix.canonical st.canon).subscripts, st.canon y = y :=
      fun y hy => canon_of_has well (has_of_isVal (values y hy))
    cases projection : st.projectionOf t.root with
    | none =>
      rw [projection] at held
      cases Option.some.inj held
      have noSource : st.plainSource t.root ver = none := by simp [State.plainSource, projection]
      simp only [RefRead.content, noSource]
      exact plain_measure_number well agreement typed projection known fixed first leads second owned pathType value
    | some c =>
      obtain ⟨d, formal, mode, rfl⟩ := projection_formal projection
      have refers := view _ projection
      rw [projection] at held
      have captured : contentIn (evalAll σ v st) d.capture = some parent := held
      obtain ⟨V, k, b, there, address, part, same⟩ :=
        projected_measure_number well agreement typed formal mode known fixed captured
          refers first leads second owned pathType value
      refine ⟨b, ?_, same⟩
      cases entries : σ.entryElement base with
      | some el =>
        obtain ⟨node, mem, name⟩ := node_of_content captured
        have canon : st.canon d.capture = d.capture := by
          rw [← name]
          exact canon_of_has well (has_of_mem mem)
        have src : st.plainSource t.root ver = some ⟨t.root, d.capture, some d.capture, []⟩ := by
          simp [State.plainSource, projection, typed, entries, guard, State.rangeSource, canon]
        simp only [RefRead.content, src]
        unfold RangeSource.read
        simp only [there, captured, Option.bind_eq_bind, Option.bind_some, address, part, Option.map_some]
      | none =>
        have src : st.plainSource t.root ver = none := by
          simp [State.plainSource, projection, typed, entries, guard]
        have certified : (σ.listedLayout base).isSome = true := by
          simpa [State.measureLayout, projection, src, typed] using layout
        obtain ⟨proof, _⟩ := Option.isSome_iff_exists.1 certified
        obtain ⟨_, es, _, el, V', cap, _, element, value', agree⟩ :=
          versionOf_projected agreement formal mode typed
        rw [there] at value'
        cases value'
        rw [cap] at captured
        cases captured
        obtain ⟨x, rest, i, _, _, r, t', isPath, index, low, inRun, firstPart, walk, inner, _⟩ :=
          address_slot (src := ⟨t.root, d.capture, some d.capture, []⟩) rfl
            (versionOf_apart agreement formal cap) refers element address part
        have count : V.partCount = es.length := by
          rcases agree with sameV | ⟨partialVersion, _⟩
          · rw [sameV, projectRange_count]
          · unfold VersionOf at agreement
            rw [formal] at agreement
            obtain ⟨_, _, found, _, _, counted⟩ := agreement
            rw [cap] at found
            cases found
            rw [partialVersion, ite_eq_right Bool.false_ne_true] at counted
            obtain ⟨_, contentV, size⟩ := counted.2.2.1 _ _ _ rfl
            rw [there] at contentV
            cases contentV
            exact size
        have room : i.toNat < V.partCount := by
          rw [count]
          exact (List.getElem?_eq_some_iff.1 inRun).1
        have slot := proof.down (Option.isSome_iff_exists.2 ⟨el, element⟩) V i low room
        obtain ⟨_, found, location⟩ := Option.map_eq_some_iff.1 slot
        have path : walkPath σ (contentIndex (evalAll σ v st)) V base (t.path ++ suffix.canonical st.canon) =
            some ([i.toNat] ++ r, t') := by
          rw [isPath]
          simp only [walkPath, element, index, found, location, firstPart, walk, Option.map_some]
        simp only [RefRead.content, src]
        refine readContent_of there typed path ?_
        rw [rel_at?_append, firstPart]
        exact inner
  · next other => simp [capture] at other

/-- For a saved place or an element, the capture supplies the address in
the version. Continue from that address with the clause's own path. -/
theorem captured_measure_source (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} (chooses : v.choosesIn st) {entry S : Store} {ref m : String}
    {versions : String → Option String} {t : RefTarget} {sv : SVal} {suffix : SPath}
    {p q e : Place} {ks : List Place} {base target ty : σ.Ty} {u : Owned} {z : Int} {whole : Bool}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (source : st.measureSource versions ref suffix m = some (ty, sv))
    (holds : ∀ ver, versions t.root = some ver →
      VersionOf st (evalAll σ v st) entry S t.root ver p whole ∧ st.tyOf ver = some base)
    (other : t.capture ≠ .plain)
    (view : ∀ c, st.projectionOf t.root = some c → (st.tyOf c).bind σ.referent = some base)
    (place : v.place t.root = some p)
    (operands : ∀ y ∈ t.path.subscripts ++ t.operands, st.has y = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.ref q ks))
    (refTy : (st.tyOf (st.canon ref)).bind σ.referent = some target)
    (physical : SourceAt (evalAll σ v st) st.tyOf S (st.projectionOf t.root) p base target t (.ref q ks))
    (partType : pathTy σ target (suffix.canonical st.canon) = some ty)
    (declared : σ.hasMeasure ty m = true)
    (second : selectedPlace σ S (contentIndex (evalAll σ v st)) target (.ref q ks)
      (suffix.canonical st.canon) = some e)
    (owned : ownedAt S e = some u) (value : σ.measure ty m u = some z)
    (n : SNode σ) (kind : n.kind = .val sv) :
    ∃ b, nodeContent σ v (evalAll σ v st) st.tyOf n = some (.owned b) ∧ σ.measure ty m b = some z := by
  obtain ⟨c, ver, origin, r, _, version, read, _, content⟩ :=
    FormsProof.measureSource_chosen well chooses one source
  obtain ⟨agreement, typed⟩ := holds ver version
  rw [content n kind]
  unfold State.refReadVersion at read
  split at read
  · next plain => exact absurd (by simpa using plain) other
  · obtain ⟨_, checks, read⟩ := Option.bind_eq_some_iff.1 read
    cases Option.some.inj read
    have checks := of_guard_some checks
    simp only [Bool.and_eq_true] at checks
    have known : st.versionRead t.root t.path = true := by simpa using checks.2
    have fixed : ∀ y ∈ t.path.subscripts, st.canon y = y ∧ st.node? y = st.node? y :=
      fun y hy => ⟨canon_of_has well (operands y (List.mem_append_left _ hy)), rfl⟩
    refine ⟨u, ?_, value⟩
    show (st.rangeSource t.root (t.capture.source ref)).read σ v (evalAll σ v st) st.tyOf ver
      (t.capture.below ++ suffix.canonical st.canon) t.path = some (.owned u)
    rcases physical with ⟨hp, _⟩ | ⟨hsv, _, _, parent, hpar, ⟨q0, hk0, hcov⟩, hin⟩ |
        ⟨_, _, _, number, _⟩ | ⟨par, below, g, srcTy, hcap, _, hheld, hsrcTy, ⟨_, leads, same⟩, hsel, hdisj⟩
    · exact absurd hp other
    · obtain ⟨W, tail, _, hW, rfl, walk, atPart⟩ := selected_ref second owned
      obtain ⟨V, k, hV, hk, hat⟩ := saved_place (t := st) (ref := st.canon ref)
        well agreement typed rfl (.inr known) fixed view hpar hk0 hcov (hin _) hW
      have hsb : t.capture.source ref = ref ∧ t.capture.below = [] := by
        cases hc : t.capture with
        | saved _ => exact ⟨rfl, rfl⟩
        | _ => rw [hc] at hsv; cases hsv
      have hkr : V.at? (k ++ tail) = some u := by
        rw [rel_at?_append, hat]
        exact atPart
      rw [hsb.1, hsb.2, List.nil_append]
      simp only [State.rangeSource, RangeSource.read, hV, place, Option.bind_eq_bind, Option.bind_some, held,
        RangeSource.address, placeAddress_of hk refTy hat walk, hkr, Option.map_some]
    · rw [laws.same_ty _ _ number] at partType
      cases path : suffix.canonical st.canon with
      | nil =>
        rw [path] at partType
        have eq : σ.int 64 false = ty := Option.some.inj partType
        subst ty
        have typedZero := laws.count_words.whole 0 (by decide)
        obtain ⟨_, got, _⟩ := laws.measure_present _ m _ typedZero declared
        rw [laws.count_words.unmeasured _ _ _ _ m typedZero] at got
        contradiction
      | cons step rest =>
        rw [path] at partType
        cases step with
        | field _ => simp [pathTy, laws.int_no_field] at partType
        | payload _ _ => simp [pathTy, laws.int_no_payload] at partType
        | index _ => simp [pathTy, laws.int_no_element] at partType
    · have self : st.canon par = par := canon_of_has well (operands par (List.mem_append_right _ (by
        unfold RefTarget.operands Capture.operands
        rw [hcap]
        simp [Capture.parent?])))
      have src : st.rangeSource t.root (t.capture.source ref) = ⟨t.root, par, st.projectionOf t.root, []⟩ := by
        rw [hcap]
        show (⟨t.root, st.canon par, st.projectionOf t.root, []⟩ : RangeSource) = _
        rw [self]
      have inner : t.capture.below = below := by rw [hcap]; rfl
      rw [src, inner]
      have joined := FormsProof.selected_join hsel (show pathTy σ srcTy below = some target by
        rw [laws.same_ty _ _ same]; exact leads) second owned
      rcases hdisj with ⟨b, es, ks', rfl, hrun, hne⟩ | ⟨q', ks', rfl, parent, hpar, ⟨q0, hk0, hcov⟩, hin⟩
      · obtain ⟨V, hV, each⟩ := run_held (t := st) well agreement typed rfl (.inr known) fixed view hrun par
        have ne : b.toPlace ≠ e := by
          obtain ⟨_, tail, _, hW, endEq, _⟩ := selected_ref second owned
          obtain ⟨_, _, _, _, q0, _, r0, _, _, _, _, _, at0, _, _, _, startEq⟩ := selected_range hsel hW
          obtain ⟨_, _, _, _, _, _, all⟩ := hrun
          have above := ov_covers_trans (all q0 (List.mem_of_getElem? at0)).1 (covers_append q0 r0)
          rw [← startEq] at above
          intro bad
          apply hne
          apply Kernel.covers_antisymm above
          rw [bad, endEq]
          exact covers_append q tail
        obtain ⟨k, addr, hat⟩ := element_slot (src := ⟨t.root, par, st.projectionOf t.root, []⟩)
          (refTy := st.tyOf par) hsrcTy joined ne owned each
        simp only [RangeSource.read, hV, place, Option.bind_eq_bind, Option.bind_some, hheld, addr, hat, Option.map_some]
      · obtain ⟨W, tail, _, hW, _, walk, atPart⟩ := selected_ref joined owned
        obtain ⟨V, k, hV, hk, hat⟩ := saved_place (t := st) (ref := par)
          well agreement typed rfl (.inr known) fixed view hpar hk0 hcov (hin _) hW
        have hkr : V.at? (k ++ tail) = some u := by
          rw [rel_at?_append, hat]
          exact atPart
        simp only [RangeSource.read, hV, place, Option.bind_eq_bind, Option.bind_some, hheld,
          RangeSource.address, placeAddress_of hk hsrcTy hat walk, hkr, Option.map_some]

end StateProof
end Kernel
