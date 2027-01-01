module

public import Whitefoot.DescribeProof.Expressions.ExchangeClear
public import Whitefoot.DescribeProof.Expressions.ExchangeRange
public import Whitefoot.DescribeProof.HeldReferences.Resolved
public import Whitefoot.DescribeProof.HeldReferences.Kept
public import Whitefoot.DescribeProof.HeldReferences.Spots
public import Whitefoot.DescribeProof.SavedPlaces.CaptureType
public import Whitefoot.StateProof.Lands

/-!
# The second operand's path after the first write [REF-2, OP-11]

The value that a reference's path starts from is a known place of the store, with its
type, and so is the destination of the first write. Where the second lies below the
first, steps lead from one to the other. The path reaches the second operand in the
store and in the version alike, so the write leaves it its place in both.
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Writes StateProof.SavedInput StateProof.Growing ReferencesSelect HeldReferences

variable {σ : StateSetting} {S T : State σ} {a : ArrivalAt σ} {v z : SValuation}
  {A : Place → σ.Ty → Prop} {base p q : Place} {path k : Path} {root : String} {tp : σ.Ty}

/-- The place where a path through what a reference holds starts. -/
def ExchangeStarts (idx : String → Option Int) (steps : SPath) (c : Held) (e : Place) : Prop :=
  (∃ ks, c = .ref e ks) ∨
    ∃ b es ks x n rest, c = .range b es ks ∧ steps = .index x :: rest ∧ idx x = some n ∧ es[n.toNat]? = some e

/-- A path that goes on from a place starts where the first part of it did. -/
theorem exchange_starts_cover {s : Store} {idx : String → Option Int} {ty : σ.Ty} {way rest : SPath} {c : Held}
    {e q0 : Place} (sel : selectedPlace σ s idx ty c way = some q0) (start : ExchangeStarts idx (way ++ rest) c e) :
    e.covers q0 = true := by
  rcases start with ⟨ks, rfl⟩ | ⟨b, es, ks, x, n, tail, rfl, steps, index, at_⟩
  · exact HeldReferences.selected_covers sel
  obtain ⟨y, r, m, el, e', rfl, hy, _, _, he, sel⟩ := HeldReferences.selected_run.1 sel
  rw [List.cons_append] at steps
  obtain ⟨one, _⟩ := List.cons.inj steps
  cases one
  cases hy.symm.trans index
  cases he.symm.trans at_
  exact HeldReferences.selected_covers sel

/-- A place that steps lead to lies below no word. -/
theorem exchange_anchor {s : Store} (led : HeldReferences.Reached σ s A p tp) {y : Place × σ.Ty}
    (placed : HeldReferences.Placed σ s A y) (over : y.1.covers p = true) : A y.1 y.2 := by
  rcases placed with one | word
  · exact one
  · exact (Bool.eq_false_iff.1 (word.beside _ _ led) over).elim

/-- The child of the version that the path starts in is the value at a known
place of the store, so a write below it takes no step its way. -/
theorem exchange_child_clear (laws : StateLaws σ) (al : Aligned σ a.store A)
    (led : HeldReferences.Reached σ a.store A p tp)
    {name : String} {V : Owned} {steps : SPath} {c : Held} {u : Owned} {sty : σ.Ty}
    (loc : z.place root = some base) (lands : Lands S (evalAll σ z S) base root p path)
    (found : rangeAddress σ S z (S.rangeSource root name) steps = some (q, k))
    (content : contentIn (evalAll σ z S) name = some c) (type : (S.tyOf name).bind σ.referent = some sty)
    (sel : selectedPlace σ a.store (contentIndex (evalAll σ z S)) sty c steps = some q)
    (got : ownedAt a.store q = some u)
    (placed : ∀ y ∈ c.typedPlaces sty, y.1.covers p = true →
      ExchangeStarts (contentIndex (evalAll σ z S)) steps c y.1 → A y.1 y.2)
    (safe : path <+: k → path = k) :
    ExchangeChildTypes σ V path k (contentIndex (evalAll σ z S)) steps (S.tyOf name) (S.rangeSource root name)
      (z.place root) ((S.projectionOf root).bind (contentIn (evalAll σ z S))) (contentIn (evalAll σ z S) name) := by
  rintro b tail child el rest t d rfl rfl at_ ⟨e, ver, from_⟩ walk ne
  have here : LandsFrom (S.projectionOf root) (z.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ z S))) e b := versionPath_lands ver
  have first := landsFrom_of lands
  have second := landsFrom_of (rangeAddress_lands loc found)
  rw [← loc] at first second
  have pe : p = ⟨e.root, e.path ++ d⟩ := lands_unique first (here.append d)
  have qe : q = ⟨e.root, e.path ++ tail⟩ := lands_unique second (here.append tail)
  have over : e.covers p = true := by
    rw [pe]
    exact covers_iff.2 ⟨rfl, List.prefix_append ..⟩
  obtain ⟨X, t', atX, walkX, known⟩ : ∃ X t', ownedAt a.store e = some X ∧
      walkPath σ (contentIndex (evalAll σ z S)) X el rest = some (tail, t') ∧ A e el := by
    rcases from_ with ⟨⟨ks, cap⟩, rfl, refers⟩ | ⟨x, n, h, rfl, index, cap, deref, refers⟩
    · cases content.symm.trans cap
      cases type.symm.trans refers
      obtain ⟨X, r, t', atX, eq, walkX, _⟩ := selected_ref sel got
      have same : r = tail := List.append_cancel_left (congrArg Place.path (eq.symm.trans qe))
      exact ⟨X, t', atX, same ▸ walkX, placed (e, _) (List.mem_singleton_self _) over (.inl ⟨ks, rfl⟩)⟩
    cases content.symm.trans cap
    rw [type, Option.bind_some] at refers
    cases c with
    | owned _ => cases deref
    | ref _ _ => cases deref
    | range rb es ks =>
      obtain ⟨e', at', eq⟩ := Option.map_eq_some_iff.1 (show (es[n.toNat]?).map Sum.inl = some (.inl e) from deref)
      cases eq
      obtain ⟨x', rest', n', el', e0, X, r, t', steps, index', _, elem, at0, atX, walkX, _, eq⟩ :=
        selected_range sel got
      obtain ⟨one, two⟩ := List.cons.inj steps
      cases one
      cases two
      cases index.symm.trans index'
      cases at'.symm.trans at0
      cases refers.symm.trans elem
      have same : r = tail := List.append_cancel_left (congrArg Place.path (eq.symm.trans qe))
      refine ⟨X, t', atX, same ▸ walkX, placed (e, _) ?_ over
        (.inr ⟨rb, es, ks, x, n, rest, rfl, rfl, index, at'⟩)⟩
      exact List.mem_flatMap.2 ⟨_, by rw [refers]; exact List.mem_singleton.2 rfl,
        List.mem_map.2 ⟨e, List.mem_of_getElem? at', rfl⟩⟩
  obtain ⟨d', eq, way⟩ := aligned_leads laws al known led over
  have same : d' = d := List.append_cancel_left (congrArg Place.path (eq.symm.trans pe))
  rw [same, tagsAt_owned atX] at way
  exact clear_beside laws rest child X el tp t t' d tail way walk walkX fun pre =>
    List.append_cancel_left (safe ((List.prefix_append_right_inj b).2 pre))

variable {t : RefTarget} {g : Held} {rty ty : σ.Ty} {old : String} {y u : Owned} {rest : SPath}

/-- What a range's or an element's capture holds is known with the target, so the
path through it keeps its way in the version. -/
theorem exchange_capture_types (laws : StateLaws σ) (al : Aligned σ a.store A)
    (led : HeldReferences.Reached σ a.store A p tp)
    (memo : evalAll σ z S = evalAll σ v S) (settled : HeldReferences.Settled σ S v a.store A t g rty)
    (other : t.capture ≠ .plain) {name : String}
    (content : contentIn (evalAll σ v S) name = some g) (type : (S.tyOf name).bind σ.referent = some rty)
    (sel : selectedPlace σ a.store (contentIndex (evalAll σ v S)) rty g rest = some q)
    (got : ownedAt a.store q = some u) (loc : z.place root = some base)
    (lands : Lands S (evalAll σ z S) base root p path)
    (found : rangeAddress σ S z (S.rangeSource root (t.capture.source name)) (t.capture.below ++ rest) = some (q, k))
    (safe : path <+: k → path = k) {V : Owned} :
    ExchangeChildTypes σ V path k (contentIndex (evalAll σ z S)) (t.capture.below ++ rest)
      (S.tyOf (t.capture.source name)) (S.rangeSource root (t.capture.source name)) (z.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ z S)))
      (contentIn (evalAll σ z S) (t.capture.source name)) := by
  by_cases taken : ∃ par way, t.capture = .element par way
  · obtain ⟨par, way, capture⟩ := taken
    obtain ⟨_, _, _, _, _, _, _, _, _, form⟩ := targetAt_open settled.at_ settled.fixed.noLength
    have parts : ∃ q0 ks sty c, g = .ref q0 ks ∧ (S.tyOf par).bind σ.referent = some sty ∧
        contentIn (evalAll σ v S) par = some c ∧ (pathTy σ sty way).any (σ.sameTy rty) = true ∧
        selectedPlace σ a.store (contentIndex (evalAll σ v S)) sty c way = some q0 := by
      cases g with
      | owned _ => exact form.elim
      | range _ _ _ =>
        have run := form.1
        rw [capture] at run
        simp [Capture.isRun, Capture.mode?] at run
      | ref q0 ks =>
        rcases form with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨par', way', sty, c, eq, refers, held, leads, first, _⟩
        · exact (other bad).elim
        · rw [capture] at bad
          simp [Capture.isSaved] at bad
        · rw [capture] at eq
          cases eq
          exact ⟨q0, ks, sty, c, rfl, refers, held, leads, first⟩
    obtain ⟨q0, ks, sty, c, rfl, refers, held, leads, first⟩ := parts
    obtain ⟨rty', typed, same⟩ := (Option.any_eq_true _ _).1 leads
    rw [← laws.same_ty _ _ same] at typed
    have source : t.capture.source name = par := by rw [capture]; rfl
    have below : t.capture.below = way := by rw [capture]; rfl
    rw [source, below] at found ⊢
    refine exchange_child_clear laws al led loc lands found (by rw [memo]; exact held) refers
      (by rw [memo]; exact FormsProof.selected_join first typed sel got) got ?_ safe
    intro y mem over start
    rw [memo] at start
    exact exchange_anchor led (settled.source par way sty c capture refers held y mem
      ⟨q0, List.mem_singleton_self _, exchange_starts_cover first start⟩) over
  have source : t.capture.source name = name := by
    cases capture : t.capture <;> first | rfl | exact (taken ⟨_, _, capture⟩).elim
  have below : t.capture.below = [] := by
    cases capture : t.capture <;> first | rfl | exact (taken ⟨_, _, capture⟩).elim
  rw [source, below] at found ⊢
  rw [List.nil_append] at found ⊢
  exact exchange_child_clear laws al led loc lands found (by rw [memo]; exact content) type (by rw [memo]; exact sel)
    got (fun y mem over _ => exchange_anchor led (settled.places y mem) over) safe

/-- The path of a plain target keeps its place. Its root may be a parameter's
referent, and the version of it may hold other values than the store. -/
theorem exchange_plain_address (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    (write : Wrote S T a z root old ty base p path (some (.owned y)))
    (memo : evalAll σ z S = evalAll σ v S) (places : z.place = v.place)
    (al : Aligned σ a.store A) (led : HeldReferences.Reached σ a.store A p tp) (safe : p.covers q = true → p = q)
    (settled : HeldReferences.Settled σ S v a.store A t g rty) (plain : t.capture = .plain) (here : t.root = root)
    (sel : selectedPlace σ a.store (contentIndex (evalAll σ v S)) rty g rest = some q)
    (got : ownedAt a.store q = some u) (indices : ∀ x ∈ SPath.subscripts (t.path ++ rest), S.has x = true)
    (was : placeAtPath σ S v root (t.path ++ rest) = some q) :
    placeAtPath σ T z root (t.path ++ rest) = some q := by
  subst here
  obtain ⟨p0, ver, baseTy, parent, hp, hr, _, ht, hb, form⟩ := targetAt_open settled.at_ settled.fixed.noLength
  have place : v.place t.root = some base := by rw [cover.2.1, write.place]
  have loc : z.place t.root = some base := by rw [places, place]
  have eqv := Option.some.inj (hr.symm.trans write.rootVer)
  rw [eqv] at hr ht
  have eqt := Option.some.inj (ht.symm.trans write.oldTy)
  rw [eqt] at ht form
  have eqp := Option.some.inj (hp.symm.trans place)
  rw [eqp] at hp hb form
  have parts : ∃ q0 ks, g = .ref q0 ks ∧ (pathTy σ ty t.path).any (σ.sameTy rty) = true ∧
      selectedPlace σ a.store (contentIndex (evalAll σ v S)) ty parent t.path = some q0 := by
    cases g with
    | owned _ => exact form.elim
    | range _ _ _ =>
      have run := form.1
      rw [plain] at run
      simp [Capture.isRun, Capture.mode?] at run
    | ref q0 ks =>
      rcases form with ⟨_, leads, first⟩ | ⟨bad, _⟩ | ⟨_, _, _, _, bad, _⟩
      · exact ⟨q0, ks, rfl, leads, first⟩
      · rw [plain] at bad
        simp [Capture.isSaved] at bad
      · rw [plain] at bad
        cases bad
  obtain ⟨q0, ks, rfl, leads, first⟩ := parts
  obtain ⟨rty', typed, same⟩ := (Option.any_eq_true _ _).1 leads
  rw [← laws.same_ty _ _ same] at typed
  have whole := FormsProof.selected_join first typed sel got
  have known : ∀ y ∈ parent.typedPlaces ty, y.1.covers p = true →
      ExchangeStarts (contentIndex (evalAll σ v S)) (t.path ++ rest) parent y.1 → A y.1 y.2 := by
    intro y mem over start
    by_cases empty : t.path = []
    · rw [empty] at first typed
      have eqt : ty = rty := Option.some.inj typed
      cases parent with
      | owned _ => cases mem
      | range _ _ _ => simp [selectedPlace] at first
      | ref e ks' =>
        have eqe : e = q0 := Option.some.inj first
        rw [eqt, eqe] at mem
        exact exchange_anchor led (settled.places y mem) over
    · exact exchange_anchor led (settled.base empty base old ty parent hp hr ht hb y mem
        ⟨q0, List.mem_singleton_self _, exchange_starts_cover first start⟩) over
  rw [← placeAtPath_val places memo] at was
  cases proj : S.projectionOf t.root with
  | none =>
    rw [proj] at hb
    have eqp : Held.ref base [] = parent := Option.some.inj hb
    rw [← eqp] at known whole
    have lands := write.lands
    unfold Lands at lands
    rw [proj] at lands
    have over : base.covers p = true := by
      rw [lands]
      exact covers_iff.2 ⟨rfl, List.prefix_append ..⟩
    obtain ⟨d, eq, way⟩ := aligned_leads laws al
      (known (base, ty) (List.mem_singleton_self _) over (.inl ⟨_, rfl⟩)) led over
    have same : d = path := List.append_cancel_left (congrArg Place.path (eq.symm.trans lands))
    obtain ⟨X, r', t', atX, eq', walkX, _⟩ := selected_ref whole got
    rw [same, tagsAt_owned atX] at way
    refine exchange_path_clear laws write proj loc safe indices ?_ was
    intro V r t'' _ at_ walk off
    have one : r' = r := List.append_cancel_left (congrArg Place.path (eq'.symm.trans at_))
    rw [memo] at walk ⊢
    exact clear_beside laws _ V X ty tp t'' t' path r way walk (one ▸ walkX) off
  | some c =>
    obtain ⟨_, type⟩ := SavedPlaces.capture_type laws wf cover proj hr
    rw [ht] at type
    rw [proj] at hb
    obtain ⟨new, now⟩ := Option.isSome_iff_exists.1 (write.keeps t.root (by rw [write.rootVer]; rfl))
    unfold placeAtPath at was ⊢
    rw [loc, write.rootVer, proj] at was
    rw [loc, now, write.rooted.projectionOf, proj]
    dsimp only at was ⊢
    obtain ⟨⟨q', k⟩, found, eq⟩ := Option.map_eq_some_iff.1 was
    have eq : q' = q := eq
    rw [eq] at found
    have has_ : S.has c = true := by
      obtain ⟨_, typed, _⟩ := Option.bind_eq_some_iff.1 type
      exact has_of_tyOf typed
    have off : path <+: k → path = k := exchange_lands write.lands (rangeAddress_lands loc found) safe
    rw [exchange_range_same laws wf write loc safe has_ indices found (fun V _ =>
      exchange_child_clear laws al led loc write.lands found (by rw [memo]; exact hb) type
        (by rw [memo]; exact whole) got (by rw [memo]; exact known) off) ?_]
    · rfl
    intro empty
    have lands := write.lands
    unfold Lands at lands
    rw [proj] at lands
    obtain ⟨_, _, _, _, _, _, _, _, bad, _⟩ := lands
    cases empty.symm.trans bad


/-- Remaining facts about the captured root. A whole-root edit needs
a replacement aggregate. A nonempty set of header locations must
still contain the capture after the edit. -/
def ExchangeRangeFacts (S T : State σ) (z : SValuation) (root ref : String)
    (path : Path) (y : Owned) (t : RefTarget) (steps : SPath) (q : Place) : Prop :=
  t.capture ≠ .plain →
  heldWithin σ S z t (t.capture.source (S.canon ref)) = true →
  ∀ k, rangeAddress σ S z (S.rangeSource root (t.capture.source (S.canon ref)))
      (t.capture.below ++ steps.canonical S.canon) = some (q,k) →
    (path = [] → y.partAt [] = true) ∧
    ((T.writeSource (T.locationsOf t) t.root (t.capture.source (T.canon ref))).locs ≠ [] →
      heldWithin σ T z t (t.capture.source (T.canon ref)) = true)

open StateProof.Extend FormsProof in
/-- Resolve a target sharing the first write's root from the original
selection, without consulting holder liveness in the new store. -/
theorem exchange_same_version (laws : StateLaws σ) (wf : S.WellFormed = true)
    {ref : String} {steps : SPath} {store : Store} {tr : σ.Ty}
    (cover : CoversUnder σ S a v)
    (write : Wrote S T a z root old ty base p path (some (.owned y)))
    (memo : evalAll σ z S = evalAll σ v S) (places : z.place = v.place) (took : z.took = v.took)
    (al : Aligned σ a.store A) (led : HeldReferences.Reached σ a.store A p tp)
    (put : a.store.put p (some (.owned y)) = some store) (safe : p.covers q = true → p = q)
    (same : t.root = root) (mem : t ∈ S.targetsOf S.nodes.length ref)
    (place : throughPlace σ S v a.store ref t steps = some q)
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr) (refer : σ.referent tr = some rty)
    (sel : selectedPlace σ a.store (contentIndex (evalAll σ v S)) rty g (steps.canonical S.canon) = some q)
    (got : ownedAt a.store q = some u) (settled : HeldReferences.Settled σ S v a.store A t g rty)
    (facts : ExchangeRangeFacts S T z root ref path y t steps q) :
    ExchangeVersion T z store ref t steps q := by
  have ok := targetsOf_ok (wellFormed_iff.1 wf) _ _ _ mem
  have loc : z.place root = some base := by rw [places,cover.2.1,write.place]
  have indices := (known_subscripts (selectedPlace_indexed sel)).2
  rcases Writes.throughPlace_at place with ⟨plain,was⟩ | ⟨other,_⟩
  · refine .inl ⟨plain,?_⟩
    rw [write.rooted.canon,same]
    rw [same] at was
    refine exchange_plain_address laws wf cover write memo places al led safe settled
      (by simpa using plain) same sel got (fun x hx => ?_) was
    rw [subscripts_append] at hx
    exact (List.mem_append.1 hx).elim (ok.path x) (indices x)
  have ne : t.capture ≠ .plain := by simpa using other
  have holds : z.holds = v.holds := by funext x; unfold SValuation.holds; rw [took]
  have prior := (Writes.throughPlace_val places holds memo a.store ref t steps).trans place
  rcases Writes.throughPlace_backed prior with ⟨bad,_⟩ | ⟨_,inside,k,addr,backed⟩
  · exact (ne (by simpa using bad)).elim
  have source : S.has (t.capture.source (S.canon ref)) = true := by
    cases capture : t.capture with
    | element parent below =>
      exact ok.operands parent (List.mem_append_left _ (List.mem_append_left _ (by
        rw [capture]
        exact List.mem_append_right _ List.mem_cons_self)))
    | _ => exact has_of_tyOf typed
  have subs : ∀ x ∈ SPath.subscripts (t.capture.below ++ steps.canonical S.canon), S.has x = true := by
    intro x hx
    rw [subscripts_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · cases capture : t.capture with
      | element parent below =>
        rw [capture] at hx
        exact ok.operands x (List.mem_append_left _ (List.mem_append_left _ (by
          rw [capture]
          exact List.mem_append_left _ hx)))
      | _ => rw [capture] at hx; cases hx
    · exact indices x hx
  rw [same] at addr backed
  have off := exchange_lands write.lands (rangeAddress_lands loc addr) safe
  obtain ⟨whole,within⟩ := facts ne inside k addr
  exact exchange_range_version (ref := ref) (steps := steps) laws wf write loc safe put same other inside
    source subs addr backed (fun _ _ => exchange_capture_types laws al led memo settled ne content
      (by rw [typed]; exact refer) sel got loc write.lands addr off) whole within

end Kernel.DescribeProof
