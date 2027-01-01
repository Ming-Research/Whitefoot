module

public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.EntryWay
public import Whitefoot.DescribeProof.OwnWriteTaken
public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
public import Whitefoot.DescribeProof.WritesFollow
public import Whitefoot.StateProof.PlacesSeen
public import Whitefoot.StateProof.WholeTyped
public import Whitefoot.WriteBackStatements
public import Whitefoot.RowActsStatements.WriteComposition

/-!
# What a state observes after a row's own write is typed (part L8, #2010)

A write leaves a value of its place's type (`WriteStands`, `Act.WritesTyped`), and steps
of types lead to that place from the root its target names (`WritesLed`), so what the
root holds is a value of the root's type still (`put_typed`). A binding is that value;
a parameter's referent is observed by the regions of its row and its contract, which
show typed parts of values of the type (`WholeTyped.lean`). The other roots observe
what they did, since the write is apart from what they read (`write_apart`).

`writesTakeActs` puts the parts of #2010 together.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.OwnWriteTyped

open StateProof StateProof.Writes StateProof.WholeTyped FormalsApart OwnWriteApart OwnWriteTaken ReferencesSelect

section Stores

variable {σ : StateSetting}

/-! ## A part of a value is replaced -/

/-- A value of its type at a place is one of it still where a part that steps of the type
lead to is replaced by a value of the part's type. -/
theorem put_typed (laws : StateLaws σ) {s t : Store} {u : Place} {q : Path} {h : Held} {w : Owned} {tu tq : σ.Ty}
    (put : s.put (u.below q) (some h) = some t) (old : ownedAt s u = some w) (typed : σ.typed w tu = true)
    (there : (ownedAt s (u.below q)).isSome = true) (way : TypeLeads σ (tagsAt s u) tu q tq)
    (part : typedHeld σ h tq = true) (owned : ∃ x, h = .owned x) :
    ∃ w', t.get? u = some (.owned w') ∧ σ.typed w' tu = true := by
  obtain ⟨x, rfl⟩ := owned
  have typedX : σ.typed x tq = true := (Bool.and_eq_true_iff.1 part).2
  rw [tagsAt_owned old] at way
  have there : (ownedAt s ⟨u.root, u.path ++ q⟩).isSome = true := there
  rw [ownedAt_suffix, old, Option.bind_some] at there
  rcases store_written (s := s) (t := t) (r := u.root) (path := u.path) (q := q) put with
    ⟨rfl, new⟩ | ⟨v, v', ne, gv, gv', set⟩
  · rcases leads_first way with ⟨_, rfl⟩ | ⟨t', u', mid, eq, step, _⟩
    · exact ⟨x, new, typedX⟩
    · exact absurd (List.append_eq_nil_iff.1 eq.symm).1 (typeStep_ne_nil step)
  · have eq : ownedAt s u = some v := by
      rw [ownedAt_eq]
      exact congrArg ownedOf gv
    obtain rfl := Option.some.inj (old.symm.trans eq)
    exact ⟨v', gv', laws.part_replaced w x v' tu tq q typed way there typedX set⟩

theorem below_covers (u : Place) (q : Path) : u.covers (u.below q) = true :=
  covers_iff.2 ⟨rfl, List.prefix_append _ _⟩

/-! ## The place a write names -/

/-- A path walked from a place that holds a value of its type goes by steps of types. -/
theorem under_led (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {z p : Place} {el : σ.Ty} {tail : SPath}
    (sel : (if tail.isEmpty then some z else (ownedAt s z).bind fun w => (walkPath σ idx w el tail).bind fun x =>
      some (⟨z.root, z.path ++ x.1⟩ : Place)) = some p)
    (there : ∃ w, ownedAt s z = some w ∧ σ.typed w el = true) :
    ∃ q tq, p = z.below q ∧ TypeLeads σ (tagsAt s z) el q tq ∧ pathTy σ el tail = some tq ∧
      (∃ x, ownedAt s p = some x ∧ typedHeld σ (.owned x) tq = true) := by
  obtain ⟨w, at_, typed⟩ := there
  cases he : tail.isEmpty with
  | true =>
    rw [he, ite_eq_left rfl] at sel
    obtain rfl := Option.some.inj sel
    obtain rfl := List.isEmpty_iff.1 he
    exact ⟨[], el, (PlacesSeen.below_nil z).symm, .nil _ _, rfl, w, at_, typedHeld_of_typed laws typed⟩
  | false =>
    rw [he, ite_eq_right Bool.false_ne_true, at_, Option.bind_some] at sel
    obtain ⟨⟨q, tq⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 sel
    obtain rfl := Option.some.inj eq
    refine ⟨q, tq, rfl, by rw [tagsAt_owned at_]; exact leads_of_walk tail w el tq q walk, walk_type walk, ?_⟩
    rw [ownedAt_suffix, at_]
    obtain ⟨x, there⟩ := Option.isSome_iff_exists.1 (walk_present laws tail w el tq q typed walk)
    exact ⟨x, there, typedHeld_of_typed laws (laws.parts idx w el tail q tq x typed walk there)⟩

/-- The place a path selects through a reference to values of its type lies below one of
the places the reference holds, by steps of types. -/
theorem selected_led (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {rty : σ.Ty} {h : Held} {path : SPath}
    {p : Place} (sel : selectedPlace σ s idx rty h path = some p) (there : ReferentThere σ s rty h) :
    ∃ z ∈ h.typedPlaces rty, ∃ q tq, p = z.1.below q ∧ TypeLeads σ (tagsAt s z.1) z.2 q tq ∧
      pathTy σ rty path = some tq ∧ (∃ x, ownedAt s p = some x ∧ typedHeld σ (.owned x) tq = true) := by
  obtain ⟨w, cap, there⟩ := there
  cases h with
  | owned x => exact nomatch (show (none : Option Owned) = some w from cap)
  | ref z ks =>
    have at_ : ownedAt s z = some w := cap
    obtain ⟨q, tq, rest⟩ := under_led laws (tail := path) (z := z) (p := p) sel
      ⟨w, at_, (Bool.and_eq_true_iff.1 there).2⟩
    exact ⟨(z, rty), List.mem_singleton.2 rfl, q, tq, rest⟩
  | range b es ks =>
    obtain ⟨_, _, el, he, each⟩ := there
    cases path with
    | nil => exact nomatch (show (none : Option Place) = some p from sel)
    | cons st rest =>
      cases st with
      | field f => exact nomatch (show (none : Option Place) = some p from sel)
      | payload v f => exact nomatch (show (none : Option Place) = some p from sel)
      | index i =>
        obtain ⟨z, _, sel⟩ := Option.bind_eq_some_iff.1 (show (idx i).bind _ = some p from sel)
        obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
        obtain ⟨el', he', sel⟩ := Option.bind_eq_some_iff.1 sel
        obtain rfl := Option.some.inj (he.symm.trans he')
        cases hd : es[z.toNat]? with
        | none =>
          simp only [derefStep, hd, Option.map_none] at sel
          cases sel
        | some e =>
          simp only [derefStep, hd, Option.map_some] at sel
          obtain ⟨c, at_, typed⟩ := each e (List.mem_of_getElem? hd)
          obtain ⟨q, tq, eq, led, ty, present⟩ := under_led laws (tail := rest) (z := e) (p := p) sel
            ⟨c, at_, (Bool.and_eq_true_iff.1 typed).2⟩
          refine ⟨(e, el), List.mem_flatMap.2 ⟨el, by rw [he]; exact List.mem_singleton.2 rfl,
            List.mem_map.2 ⟨e, List.mem_of_getElem? hd, rfl⟩⟩, q, tq, eq, led, ?_, present⟩
          show (σ.element rty).bind _ = some tq
          rw [he]
          exact ty

/-- The parts of a write's place through a reference. -/
theorem through_parts {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath} {p : Place}
    (h : throughPlace σ st v s ref t path = some p) :
    ∃ c rty, contentIn (evalAll σ v st) (st.canon ref) = some c ∧ (st.tyOf (st.canon ref)).bind σ.referent = some rty ∧
      selectedPlace σ s (contentIndex (evalAll σ v st)) rty c (path.canonical st.canon) = some p := by
  unfold throughPlace at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rty, hty, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p1, hp, h⟩ := Option.bind_eq_some_iff.1 h
  have same : p1 = p := by
    split at h
    all_goals
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.some.inj h
  subst same
  exact ⟨c, rty, hc, hty, hp⟩

/-- A write at an ordinary root goes by steps of types from the root's place. -/
theorem write_led (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation} (cover : CoversUnder σ st a v)
    {root old : String} {path : SPath} {p p0 : Place} {ty : σ.Ty} (none_ : st.formal? root = none)
    (mem : (root, old) ∈ st.roots) (hold : st.rootVer root = some old) (hty : st.tyOf old = some ty)
    (hp0 : a.place root = some p0) (goes : placeUnder σ st v root path = some p) :
    ∃ q tq, p = p0.below q ∧ TypeLeads σ (tagsAt a.store p0) ty q tq ∧ pathTy σ ty path = some tq ∧
      (q ≠ [] → (ownedAt a.store p).isSome = true) ∧ (path = [] → q = []) := by
  have hv : v.place root = some p0 := by
    rw [cover.2.1]
    exact hp0
  have proj : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [none_]
    rfl
  obtain ⟨q', hq', agree⟩ := cover.2.2.2.1 (root, old) mem
  obtain rfl := Option.some.inj (hp0.symm.trans hq')
  dsimp only at agree
  unfold RootAgreement at agree
  rw [none_] at agree
  obtain ⟨same, typed, _⟩ := agree
  unfold placeUnder placeAtPath at goes
  simp only [hv, hold, proj] at goes
  cases he : (path.canonical st.canon).isEmpty with
  | true =>
    simp only [he, ↓reduceIte, Option.some.injEq] at goes
    subst goes
    refine ⟨[], ty, (PlacesSeen.below_nil _).symm, .nil _ _, ?_, fun ne => absurd rfl ne, fun _ => rfl⟩
    exact (ValueActs.pathTy_canonical st.canon path ty).symm.trans
      ((congrArg (pathTy σ ty) (List.isEmpty_iff.1 he)).trans rfl)
  | false =>
    simp only [he, Bool.false_eq_true, ↓reduceIte, hty] at goes
    have some_ : ∃ w, contentIn (evalAll σ v st) old = some (.owned w) := by
      cases hc : contentIn (evalAll σ v st) old with
      | none => simp only [hc, reduceCtorEq] at goes
      | some c =>
        cases c with
        | owned w => exact ⟨w, rfl⟩
        | _ => simp only [hc, reduceCtorEq] at goes
    obtain ⟨w, hc⟩ := some_
    simp only [hc] at goes
    obtain ⟨⟨q, tq⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 goes
    dsimp only at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      have at_ : ownedAt a.store p0 = some w := by
        simp only [ownedAt, same, hc]
      have typedW : σ.typed w ty = true := (Bool.and_eq_true_iff.1 (typed _ ty (same.trans hc) hty)).2
      refine ⟨q, tq, rfl, by rw [tagsAt_owned at_]; exact leads_of_walk _ w ty tq q walk,
        (ValueActs.pathTy_canonical st.canon path ty).symm.trans (walk_type walk), fun _ => ?_, fun e => ?_⟩
      · rw [ownedAt_suffix, at_]
        exact walk_present laws _ w ty tq q typedW walk
      · rw [e] at he
        exact nomatch (show true = false from he)
    · cases eq

/-- The type of a path in a root's version is that of the path in the version's type. -/
theorem versionType_of {st : State σ} (wf : st.WellFormed = true) {root old : String} {ty : σ.Ty}
    (mem : (root, old) ∈ st.roots) (hold : st.rootVer root = some old) (hty : st.tyOf old = some ty) (path : SPath) :
    st.versionType root path = pathTy σ ty path := by
  obtain ⟨n', v', hn, kind⟩ := Extend.isVer_iff.1 (Growing.wf_rootVer wf _ mem)
  have ty' : n'.ty = ty := Option.some.inj ((Extend.tyOf_of_node? hn).symm.trans hty)
  unfold State.versionType
  rw [hold, Option.bind_some, show st.node? old = some n' from hn]
  obtain ⟨name, k, t⟩ := n'
  have kind : k = .ver v' := kind
  subst kind
  have ty' : t = ty := ty'
  subst ty'
  rfl

/-! ## What a root observes is typed -/

/-- What the state observes at the root `r`, whose version is `ver`, is typed: what
`StoreTyped` asks of the root. -/
def RootTyped (st : State σ) (a : ArrivalAt σ) (r ver : String) : Prop :=
  match st.formal? r with
  | none => ∀ p h ty, a.place r = some p → a.store.get? p = some h → st.tyOf ver = some ty → typedHeld σ h ty = true
  | some d => ∃ c ty, a.capture d = some c ∧ st.tyOf ver = some ty ∧
      ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store c), y.typed = true

theorem storeTyped_of {st : State σ} {a : ArrivalAt σ}
    (h : ∀ r ver, (r, ver) ∈ st.roots → st.isVer ver = true ∧ RootTyped st a r ver) : StoreTyped σ st a := by
  unfold StoreTyped storeTyped
  refine List.all_eq_true.2 fun ⟨r, ver⟩ mem => ?_
  obtain ⟨isVer, typed⟩ := h r ver mem
  dsimp only
  rw [isVer, Bool.true_and]
  unfold RootTyped at typed
  cases hd : st.formal? r with
  | none =>
    rw [hd] at typed
    dsimp only at typed ⊢
    obtain ⟨ty, hty⟩ := tyOf_of_has (has_of_isVer isVer)
    cases hp : a.place r with
    | none => rfl
    | some p =>
      rw [Option.bind_some]
      cases hg : a.store.get? p with
      | none => rfl
      | some c =>
        rw [Option.all_some, hty, Option.any_some]
        exact typed p c ty hp hg hty
  | some d =>
    rw [hd] at typed
    obtain ⟨c, ty, cap, hty, typed⟩ := typed
    dsimp only
    rw [cap, hty]
    exact List.all_eq_true.2 typed

/-- A root whose version agrees with the store observes typed parts. -/
theorem typed_agreement (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {memo : List (String × Option Held)}
    {r ver : String} {p : Place} (at_ : a.place r = some p) (agree : RootAgreement st memo a.entry a.store r ver p)
    (params : ∀ d, st.formal? r = some d → ∀ x ∈ d.parameter :: d.params,
      (a.place x).bind a.entry.get? = contentIn memo (entryVerName x)) : RootTyped st a r ver := by
  unfold RootTyped
  unfold RootAgreement at agree
  cases hd : st.formal? r with
  | none =>
    rw [hd] at agree
    dsimp only at agree ⊢
    intro q h ty hq hg hty
    obtain rfl := Option.some.inj (at_.symm.trans hq)
    exact agree.2.1 h ty hg hty
  | some d =>
    rw [hd] at agree
    dsimp only at agree ⊢
    obtain ⟨c, ty, F⟩ := Iterations.formalParts_of laws agree
    have held := params d hd
    have idx : frozenIndex st a.entry (a.inputs d) d = frozenIndex st a.entry memo d :=
      frozenIndex_eq (st := st) (st' := st) (d := d) a.entry fun x hx =>
        ⟨rfl, StateProof.inputs_content (fun y hy => held y (List.mem_cons_of_mem _ hy)) x hx⟩
    refine ⟨c, ty, (held d.parameter List.mem_cons_self).trans F.parameter, F.verTy, fun y hy => ?_⟩
    have same : observed st d (a.inputs d) a.entry ty (captureContents a.store c) =
        observed st d memo a.entry ty (captureContents a.store c) := by
      unfold observed observedEach
      rw [idx]
    rw [same] at hy
    obtain ⟨ps, hps, hy⟩ := List.mem_flatten.1 hy
    exact F.typed ps hps y hy

/-- What a root observes is typed in another state that has the root at a version of the
same type. -/
theorem typed_moved {S T : State σ} {a : ArrivalAt σ} {r o ver : String} (formal : T.formal? r = S.formal? r)
    (ty : T.tyOf ver = S.tyOf o)
    (params : ∀ d, S.formal? r = some d → ∀ x ∈ d.params, T.tyOf (entryVerName x) = S.tyOf (entryVerName x))
    (typed : RootTyped S a r o) : RootTyped T a r ver := by
  unfold RootTyped at typed ⊢
  rw [formal]
  cases hd : S.formal? r with
  | none =>
    rw [hd] at typed
    dsimp only at typed ⊢
    intro p h t hp hg ht
    exact typed p h t hp hg (ty.symm.trans ht)
  | some d =>
    rw [hd] at typed
    obtain ⟨c, t, cap, ht, typed⟩ := typed
    refine ⟨c, t, cap, ty.trans ht, fun y hy => typed y ?_⟩
    have idx : frozenIndex T a.entry (a.inputs d) d = frozenIndex S a.entry (a.inputs d) d :=
      frozenIndex_eq a.entry fun x hx => ⟨params d hd x hx, rfl⟩
    unfold observed observedEach at hy ⊢
    rw [idx] at hy
    exact hy

/-- What a root observes is typed after a change of the store that keeps what the state
reads of it. -/
theorem typed_kept (laws : StateLaws σ) {st : State σ} {a a1 : ArrivalAt σ} {v : SValuation}
    (cover : CoversUnder σ st a v) (rooted : st.formalsRooted = true) {except : String → Bool}
    (kept : ReadsKept st (evalAll σ v st) a a1 except) (entry : a1.entry = a.entry) (place : a1.place = a.place)
    {r o : String} (mem : (r, o) ∈ st.roots) (out : except r = false) : RootTyped st a1 r o := by
  obtain ⟨p, hp, agree⟩ := cover.2.2.2.1 (r, o) mem
  have agree := rootAgreement_store (kept (r, o) mem out p hp) agree
  refine typed_agreement laws (memo := evalAll σ v st) (p := p) ?_ ?_ fun d hd x hx => ?_
  · rw [place]
    exact hp
  · rw [entry]
    exact agree
  · rw [place, entry]
    exact (parameters_held cover rooted mem hd x hx).2

/-! ## What the written root observes is typed -/

/-- A binding holds a value of its type after a write at it, or of a part of it. -/
theorem own_written (laws : StateLaws σ) {st : State σ} {a a1 : ArrivalAt σ} {r ver : String} {p0 : Place} {q : Path}
    {h : Held} {ty tq : σ.Ty} (none_ : st.formal? r = none) (hp0 : a.place r = some p0) (hty : st.tyOf ver = some ty)
    (before : ∀ c, a.store.get? p0 = some c → typedHeld σ c ty = true)
    (put : a.store.put (p0.below q) (some h) = some a1.store) (place : a1.place = a.place)
    (way : TypeLeads σ (tagsAt a.store p0) ty q tq) (present : q ≠ [] → (ownedAt a.store (p0.below q)).isSome = true)
    (part : typedHeld σ h tq = true) : RootTyped st a1 r ver := by
  unfold RootTyped
  rw [none_]
  intro p c ty' hp hg hty'
  rw [place, hp0] at hp
  obtain rfl := Option.some.inj hp
  obtain rfl := Option.some.inj (hty.symm.trans hty')
  cases q with
  | nil =>
    rw [PlacesSeen.below_nil] at put
    rcases leads_first way with ⟨_, rfl⟩ | ⟨t', u', mid, eq, step, _⟩
    · obtain rfl := Option.some.inj ((get?_put_self put).symm.trans hg)
      exact part
    · exact absurd (List.append_eq_nil_iff.1 eq.symm).1 (typeStep_ne_nil step)
  | cons i q =>
    have there := present (List.cons_ne_nil _ _)
    have owned : ∃ x, h = .owned x := by
      have eq := put_owned put (by simp [Place.below])
      cases h with
      | owned x => exact ⟨x, rfl⟩
      | _ =>
        have eq : some _ = (none : Option Held) := eq
        cases eq
    have old : ∃ w, ownedAt a.store p0 = some w := by
      have there : (ownedAt a.store ⟨p0.root, p0.path ++ i :: q⟩).isSome = true := there
      rw [ownedAt_suffix] at there
      cases hw : ownedAt a.store p0 with
      | none =>
        rw [hw] at there
        exact nomatch (show false = true from there)
      | some w => exact ⟨w, rfl⟩
    obtain ⟨w, old⟩ := old
    have get : a.store.get? p0 = some (.owned w) := by
      rw [ownedAt_eq] at old
      cases hg : a.store.get? p0 with
      | none =>
        rw [hg] at old
        exact nomatch (show (none : Option Owned) = some w from old)
      | some c =>
        rw [hg] at old
        cases c with
        | owned x =>
          obtain rfl := Option.some.inj (show some x = some w from old)
          rfl
        | _ => exact nomatch (show (none : Option Owned) = some w from old)
    obtain ⟨w', get', typed⟩ := put_typed laws put old (Bool.and_eq_true_iff.1 (before _ get)).2 there way part owned
    obtain rfl := Option.some.inj (get'.symm.trans hg)
    exact typedHeld_of_typed laws typed

/-- A parameter's referent observes typed parts after a write below one of the places the
parameter refers to. -/
theorem formal_written (laws : StateLaws σ) {st : State σ} {a a1 : ArrivalAt σ} {r ver : String} {d : FormalReads}
    {c h : Held} {ty tq : σ.Ty} {u : Place × σ.Ty} {q : Path} (hd : st.formal? r = some d) (cap : a.capture d = some c)
    (hty : st.tyOf ver = some ty) (mode : isRange c = d.mode.isSome)
    (apart : ∀ b es ks, c = .range b es ks → placesApart es = true) (before : RootTyped st a r ver)
    (there : ReferentThere σ a.store ty c)
    (sel : ∀ o ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false,
      Selecting σ (fun x => frozenIndex st a.entry (a.inputs d) d (.name x)) o ty)
    (among : u ∈ c.typedPlaces ty) (put : a.store.put (u.1.below q) (some h) = some a1.store)
    (entry : a1.entry = a.entry) (place : a1.place = a.place) (way : TypeLeads σ (tagsAt a.store u.1) u.2 q tq)
    (present : (ownedAt a.store (u.1.below q)).isSome = true) (part : typedHeld σ h tq = true)
    (owned : ∃ x, h = .owned x) : RootTyped st a1 r ver := by
  have cap1 : a1.capture d = a.capture d := by
    unfold ArrivalAt.capture
    rw [place, entry]
  have inputs1 : a1.inputs d = a.inputs d := by
    unfold ArrivalAt.inputs
    rw [place, entry]
  unfold RootTyped at before ⊢
  rw [hd] at before ⊢
  dsimp only at before ⊢
  refine ⟨c, ty, cap1.trans cap, hty, fun y hy => ?_⟩
  rw [inputs1, entry] at hy
  obtain ⟨c', ty', capc, htyc, before⟩ := before
  obtain rfl := Option.some.inj (cap.symm.trans capc)
  obtain rfl := Option.some.inj (hty.symm.trans htyc)
  unfold observed observedEach at hy before
  obtain ⟨ps, hps, hy⟩ := List.mem_flatten.1 hy
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hps
  have before : ∀ x ∈ observePath σ (fun x => frozenIndex st a.entry (a.inputs d) d (.name x)) o [] ty
      (captureContents a.store c) d.mode.isSome, x.typed = true :=
    fun x hx => before x (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨o, ho, rfl⟩, hx⟩)
  rw [← mode] at hy before
  have sel := sel o ho
  obtain ⟨w, content, there⟩ := there
  cases c with
  | owned x => exact nomatch (show (none : Option Owned) = some w from content)
  | ref z ks =>
    obtain rfl : u = (z, ty) := List.mem_singleton.1 among
    obtain ⟨w', get, typed⟩ := put_typed laws put (show ownedAt a.store z = some w from content)
      (Bool.and_eq_true_iff.1 there).2 present way part owned
    have now : captureContents a1.store (.ref z ks) = some w' :=
      (ownedAt_eq a1.store z).trans (congrArg ownedOf get)
    rw [now] at hy
    exact whole_typed laws _ o [] ty (some w') sel (fun _ e => by cases e; exact typed) (fun e => nomatch e) y hy
  | range b es ks =>
    obtain ⟨_, _, el, he, each⟩ := there
    have among : u ∈ (σ.element ty).toList.flatMap fun el => es.map fun p => (p, el) := among
    rw [he] at among
    obtain ⟨el', hel, held⟩ := List.mem_flatMap.1 among
    obtain rfl := List.mem_singleton.1 hel
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 held
    have apart := apart b es ks rfl
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he'
    refine run_typed laws _ he (a := projectRange a.store es) (b := projectRange a1.store es) ?_ (fun i hi => ?_) sel
      before y hy
    · rw [projectRange_count, projectRange_count]
    · rw [projectRange_count] at hi
      have hi' : es[i]? = some es[i] := List.getElem?_eq_getElem hi
      rw [projectRange_get, hi', Option.bind_some]
      obtain ⟨x, at_, typed⟩ := each es[i] (List.getElem_mem hi)
      by_cases same : j = i
      · subst same
        obtain rfl := Option.some.inj (hi'.symm.trans hj)
        obtain ⟨w', get, typed'⟩ := put_typed laws put at_ (Bool.and_eq_true_iff.1 typed).2 present way part owned
        exact ⟨w', (ownedAt_eq a1.store _).trans (congrArg ownedOf get), typed'⟩
      · have off : (e.below q).overlaps es[i] = false := by
          rw [overlaps_comm]
          exact apart_of_covers (placesApart_get apart hj hi' same) (below_covers e q)
        exact ⟨x, (ownedAt_put put off).trans at_, (Bool.and_eq_true_iff.1 typed).2⟩

/-! ## A node added -/

theorem tyOf_older {S T : State σ} {n : SNode σ} (nodes : T.nodes = n :: S.nodes) {y : String} (ne : n.name ≠ y) :
    T.tyOf y = S.tyOf y := by
  have found : T.node? y = S.node? y := by
    unfold State.node?
    rw [nodes, List.find?_cons_of_neg (by simpa using ne)]
  unfold State.tyOf
  rw [found]

theorem tyOf_newest {S T : State σ} {n : SNode σ} (nodes : T.nodes = n :: S.nodes) : T.tyOf n.name = some n.ty := by
  have found : T.node? n.name = some n := by
    unfold State.node?
    rw [nodes]
    exact List.find?_cons_of_pos (by simp)
  exact (congrArg (Option.map SNode.ty) found).trans rfl

/-- The new binding holds a value of its type and its placement preserves
all earlier observations. This also applies to a returned value. -/
theorem declare_typed (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true)
    {y root x ver : String} (formed : (Act.declare y root x ver : Act σ).formedIn st = true)
    {a a1 : ArrivalAt σ} {v : SValuation} (cover : CoversUnder σ st a v) (rooted : st.formalsRooted = true)
    {p : Place} {h : Option Held} (at_p : a.place root = some p)
    (content : h = contentIn (evalAll σ v st) (st.canon x)) (stands : ValueTyped st v x)
    (put : a.store.put p h = some a1.store) (entry : a1.entry = a.entry) (place : a1.place = a.place)
    (apart : FreshPlacement st a p) : StoreTyped σ (st.perform (.declare y root x ver)) a1 := by
  have new := declared_new formed
  have fresh : st.fresh ver = true := by
    have fresh : (st.fresh ver && st.placementFresh root && st.readsVal x) = true := formed
    simp only [Bool.and_eq_true] at fresh
    exact fresh.1.1
  have unnamed : st.has ver = false := (Extend.fresh_name fresh).new
  obtain ⟨ty, hty, nodes, roots, _, _, hknown, names⟩ := declare_state formed
  have wf' := (Identities.perform_ok laws wf formed).2
  have older : ∀ z, st.has z = true → (st.perform (.declare y root x ver)).tyOf z = st.tyOf z := fun z hz =>
    tyOf_older nodes fun e => by
      have e : ver = z := e
      rw [← e, unnamed] at hz
      cases hz
  refine storeTyped_of fun r u mem => ⟨Growing.wf_rootVer wf' _ mem, ?_⟩
  rw [roots] at mem
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
    have none_ : (st.perform (.declare y root x ver)).formal? root = none := by
      rw [formal?_eq, names]
      simp
    unfold RootTyped
    rw [none_]
    intro p' g ty' hp hg ht
    rw [place, at_p] at hp
    obtain rfl := Option.some.inj hp
    rw [get?_put_self put] at hg
    obtain rfl := Option.some.inj ((tyOf_newest nodes).symm.trans ht)
    exact stands g ty (content.symm.trans hg) hty
  · obtain ⟨mem, _⟩ := List.mem_filter.1 mem
    have has := has_of_isVer (Growing.wf_rootVer wf _ mem)
    exact typed_moved (declared_formal? hknown names (new _ mem)) (older u has)
      (fun d hd x hx => older _ (parameters_held cover rooted mem hd x (List.mem_cons_of_mem _ hx)).1)
      (typed_kept laws cover rooted (except := fun _ => false)
        (readsKept_fresh cover apart put _) entry place mem rfl)

end Stores

/-! ## The row's write -/

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {i j : Nat}
  {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat} {o : OverlapAt R.BodyTy}
  {rt : Root → Option R.BodyTy} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}

/-- What a covered root holds before the write has the type of its version. -/
theorem held_typed {σ : StateSetting} {S : State σ} {a : ArrivalAt σ} {v : SValuation} (cover : CoversUnder σ S a v)
    {r ver : String} (mem : (r, ver) ∈ S.roots) (none_ : S.formal? r = none) {p : Place} (hp : a.place r = some p)
    {ty : σ.Ty} (hty : S.tyOf ver = some ty) : ∀ c, a.store.get? p = some c → typedHeld σ c ty = true := by
  obtain ⟨q, hq, agree⟩ := cover.2.2.2.1 (r, ver) mem
  obtain rfl := Option.some.inj (hp.symm.trans hq)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [none_] at agree
  exact fun c hc => agree.2.1 c ty hc hty

/-- A row and a return obtain separation differently. Once the target
is typed, the other roots keep their typed observations in either case. -/
theorem write_typed_of_apart {σ : StateSetting} {st : State σ} {a a1 : ArrivalAt σ}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (rooted : st.formalsRooted = true)
    {act : Act σ} (formed : act.formedIn st = true) {v : SValuation} (cover : CoversUnder σ st a v)
    {p : Place} {h : Option Held} (at_ : WrittenAt st v a p h act)
    {r0 : String} (into : WritesInto st v r0 act) (put : a.store.put p h = some a1.store)
    (apart : PlaceApart st a r0 p) (entry : a1.entry = a.entry) (place : a1.place = a.place)
    (target : ∀ old, (r0, old) ∈ st.roots → st.rootVer r0 = some old → RootTyped st a1 r0 old) :
    StoreTyped σ (st.perform act) a1 := by
  obtain ⟨u, old, ty, p0, q, _, _, _, W⟩ := written_wrote laws wf cover formed at_ into put
  have params : ∀ r u, (r, u) ∈ st.roots → ∀ d, st.formal? r = some d → ∀ x ∈ d.params,
      (st.perform act).tyOf (entryVerName x) = st.tyOf (entryVerName x) := fun r u mem d hd x hx =>
    W.same.types _ (parameters_held cover rooted mem hd x (List.mem_cons_of_mem _ hx)).1
  have formal := Growing.formal?_of_eq W.rooted.known W.rooted.names
  refine storeTyped_of fun r ver mem => ⟨W.wf.rootsVer _ mem, ?_⟩
  by_cases same : r = r0
  · subst same
    have mem0 := mem_of_lookup _ W.rootVer
    exact typed_moved (formal r) ((W.mine _ mem rfl).1.trans W.oldTy.symm) (params r old mem0) (target old mem0 W.rootVer)
  · obtain ⟨u', mem', _, ty'⟩ := W.others _ mem same
    exact typed_moved (formal r) (ty'.trans (W.same.types u' (has_of_isVer (Growing.wf_rootVer wf _ mem'))))
      (params r u' mem')
      (typed_kept laws cover rooted (readsKept_put laws cover (inputs_held cover rooted r0) put apart) entry place mem'
        (beq_eq_false_iff_ne.2 same))

/-- Type the target of a direct write using its path from an ordinary binding. -/
theorem direct_typed {σ : StateSetting} {st : State σ} {a a1 : ArrivalAt σ}
    (laws : StateLaws σ) (wf : st.WellFormed = true) {v : SValuation} (cover : CoversUnder σ st a v)
    {root ver : String} {path : SPath} {wk : WriteKind} {p : Place} {h : Option Held}
    (none_ : st.formal? root = none) (known : (Act.write root path wk ver : Act σ).WritesTyped st)
    (at_ : WrittenAt st v a p h (.write root path wk ver))
    (whole : wk = .consumed → path = []) (value : ∀ x, wk = .value x → ValueTyped st v x)
    (put : a.store.put p h = some a1.store) (place : a1.place = a.place)
    (old : String) (mem : (root, old) ∈ st.roots) (hold : st.rootVer root = some old) :
    RootTyped st a1 root old := by
  obtain ⟨goes, gives⟩ := at_
  obtain ⟨p0, hp0, _⟩ := cover.2.2.2.1 (root, old) mem
  obtain ⟨ty, hty⟩ := tyOf_of_has (has_of_isVer (Growing.wf_rootVer wf _ mem))
  obtain ⟨q, tq, rfl, way, pathed, present, bare⟩ := write_led laws cover none_ mem hold hty hp0 goes
  cases wk with
  | effect => exact False.elim known
  | consumed =>
    obtain rfl := bare (whole rfl)
    have gone : h = none := gives
    rw [gone, PlacesSeen.below_nil] at put
    unfold RootTyped
    rw [none_]
    intro p c _ hp hg _
    rw [place, show a.place root = some p0 from hp0] at hp
    obtain rfl := Option.some.inj hp
    rw [get?_put_self put] at hg
    cases hg
  | value x =>
    obtain ⟨content, some_⟩ := gives
    obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 some_
    have typed : st.versionType root path = some tq := by
      obtain ⟨n', v', hn, kind⟩ := Extend.isVer_iff.1 (Growing.wf_rootVer wf _ mem)
      have ty' : n'.ty = ty := Option.some.inj ((Extend.tyOf_of_node? hn).symm.trans hty)
      unfold State.versionType
      rw [hold, Option.bind_some, show st.node? old = some n' from hn]
      obtain ⟨name, k, t⟩ := n'
      have kind : k = .ver v' := kind
      subst kind
      have ty' : t = ty := ty'
      subst ty'
      exact pathed
    exact own_written laws none_ hp0 hty (held_typed cover mem none_ hp0 hty) put place way present
      (value x rfl c tq content.symm (known tq typed))

theorem through_typed {σ : StateSetting} {st : State σ} {a a1 : ArrivalAt σ}
    (laws : StateLaws σ) (wf : st.WellFormed = true) {v : SValuation} (cover : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) {ref x ver : String} {path : SPath} {p : Place} {g : Held} {t : RefTarget}
    (goes : throughPlace σ st v a.store ref t path = some p)
    (known : (Act.through ref path (.value x) ver : Act σ).WritesTyped st)
    (content : some g = contentIn (evalAll σ v st) (st.canon x)) (value : ValueTyped st v x)
    (owned : ∃ w, g = .owned w) (storage : TargetStorage st a v ref t.root) (regions : TargetRegions st a t.root)
    (put : a.store.put p (some g) = some a1.store) (entry : a1.entry = a.entry) (place : a1.place = a.place)
    (old : String) (mem : (t.root, old) ∈ st.roots) (hold : st.rootVer t.root = some old) :
    RootTyped st a1 t.root old := by
  obtain ⟨p0, hp0, agree⟩ := cover.2.2.2.1 (t.root, old) mem
  obtain ⟨ty, hty⟩ := tyOf_of_has (has_of_isVer (Growing.wf_rootVer wf _ mem))
  obtain ⟨c, rty, hc, hrty, sel⟩ := through_parts goes
  obtain ⟨there, leads, captured⟩ := storage c rty hc hrty
  obtain ⟨z, hz, q2, tq, eqp, way2, pathed, _, got, _⟩ := selected_led laws sel there
  have present : (ownedAt a.store p).isSome = true := by rw [got]; rfl
  obtain ⟨u, hu, q1, eqz, way1⟩ := leads z hz
  have eqp : p = u.1.below (q1 ++ q2) := by
    rw [eqp, eqz]
    simp only [Place.below, List.append_assoc]
  subst eqp
  have way : TypeLeads σ (tagsAt a.store u.1) u.2 (q1 ++ q2) tq := by
    refine leads_append way1 ?_
    rw [tagsAt_below, ← eqz]
    exact way2
  have part : typedHeld σ g tq = true :=
    value g tq content.symm (known tq (by
      rw [hrty, Option.bind_some]
      exact (ValueActs.pathTy_canonical st.canon path rty).symm.trans pathed))
  cases hd : st.formal? t.root with
  | none =>
    have roots : rootPlaces st a t.root = [(p0, ty)] := by
      simp only [rootPlaces, hold, Option.bind_some, hty, hd, show a.place t.root = some p0 from hp0, Option.map_some,
        Option.toList_some]
    rw [roots] at hu
    obtain rfl := List.mem_singleton.1 hu
    exact own_written laws hd hp0 hty (held_typed cover mem hd hp0 hty) put place way (fun _ => present) part
  | some d =>
    dsimp only at agree
    have agreed := agree
    unfold RootAgreement at agree
    rw [hd] at agree
    dsimp only at agree
    obtain ⟨cap, ty', F⟩ := Iterations.formalParts_of laws agree
    obtain rfl := Option.some.inj (hty.symm.trans F.verTy)
    have hcap := (CallWrites.formal_frame cover rooted mem hd F).1
    have roots : rootPlaces st a t.root = cap.typedPlaces ty := by
      simp only [rootPlaces, hold, Option.bind_some, hty, hd, hcap, Option.map_some, Option.getD_some]
    rw [roots] at hu
    refine formal_written laws hd hcap hty (capture_mode F.held) ?_
      (typed_agreement laws hp0 agreed fun d' hd' x hx => (parameters_held cover rooted mem hd' x hx).2)
      (captured d cap ty hd hcap (by rw [hold, Option.bind_some, hty]))
      (regions old mem d hd ty hty) hu put entry place way present part owned
    rintro base es ks rfl
    have held := F.held
    simp only [captureTyped, Bool.and_eq_true] at held
    exact held.1.1.2

/-- Once what the written root observes is typed, so is what the state after the write
observes. -/
theorem write_typed (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {act : Act (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f [act] st a held)
    (placed : RootsPlaced R src m prior s f a) {v : SValuation} (hv : held v)
    (cover : CoversUnder (R.setting src) st a v) (own : act.writes = true) {p : Place} {h : Option Held}
    (at_ : WrittenAt st v a p h act) {r0 : String} (into : WritesInto st v r0 act)
    {a1 : ArrivalAt (R.setting src)} (put : a.store.put p h = some a1.store)
    (attributed : attributedWrite st a r0 p true = true) (entry : a1.entry = a.entry) (place : a1.place = a.place)
    (target : ∀ old, (r0, old) ∈ st.roots → st.rootVer r0 = some old → RootTyped st a1 r0 old) :
    StoreTyped (R.setting src) (st.perform act) a1 := by
  have laws := K.premises.laws
  obtain ⟨wf, formed, _, _⟩ := trail_on K outside on ⟨v, hv⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  have rooted := formed_rooted formed own
  have apart := write_apart K outside on placed hv cover own at_ into put attributed
  exact write_typed_of_apart laws wf rooted formed cover at_ into put apart entry place target

/-- What a write of the function's own leaves is of the type of its place: the reading
gives the value and the place one type. -/
theorem change_leaves (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (led : WritesLed R src env start m prior) (ready : Ready m s f)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {act : Act (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f [act] st a held)
    (known : act.WritesTyped st) {v : SValuation} (hv : held v) (cover : CoversUnder (R.setting src) st a v) {p : Place}
    {h : Option Held} (at_ : WrittenAt st v a p h act) (stands : WriteStands st v a act) {store : Store}
    (put : a.store.put p h = some store) : act.Leaves st h := by
  have laws := K.premises.laws
  obtain ⟨wf, formed, sep, _⟩ := trail_on K outside on ⟨v, hv⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  cases act with
  | write root path wk ver =>
    obtain ⟨own, _, value⟩ := stands
    have none_ := unreferred wf sep own
    obtain ⟨_, old, _, _, _, _, _, _, W⟩ := written_wrote laws wf cover formed at_ (r := root) rfl put
    have mem := mem_of_lookup _ W.rootVer
    obtain ⟨goes, gives⟩ := at_
    obtain ⟨p0, hp0, _⟩ := cover.2.2.2.1 (root, old) mem
    obtain ⟨ty, hty⟩ := tyOf_of_has (has_of_isVer (Growing.wf_rootVer wf _ mem))
    obtain ⟨_, tq, _, _, pathed, _⟩ := write_led laws cover none_ mem W.rootVer hty hp0 goes
    intro g eq
    cases wk with
    | effect => exact False.elim known
    | consumed => exact nomatch eq.symm.trans (show h = none from gives)
    | value x =>
      have typed := (versionType_of wf mem W.rootVer hty path).trans pathed
      exact ⟨tq, typed, value x rfl g tq (gives.1.symm.trans eq) (known tq typed)⟩
  | through ref path wk ver =>
    obtain ⟨kind, valid, resolves, value⟩ := stands
    obtain ⟨⟨t, only, goes⟩, gives⟩ := at_
    obtain ⟨c, rty, hc, hrty, sel⟩ := through_parts goes
    obtain ⟨there, _⟩ := led s f ready ref path wk ver st a held on v hv cover valid resolves t only c rty hc hrty
    obtain ⟨_, _, _, tq, _, _, pathed, _⟩ := selected_led laws sel there
    intro g eq
    cases wk with
    | effect => exact False.elim known
    | consumed => exact absurd rfl kind
    | value x =>
      have typed : ((st.tyOf (st.canon ref)).bind (R.setting src).referent).bind (pathTy (R.setting src) · path) =
          some tq := by
        rw [hrty, Option.bind_some]
        exact (ValueActs.pathTy_canonical st.canon path rty).symm.trans pathed
      exact ⟨tq, typed, value x rfl g tq (gives.1.symm.trans eq) (known tq typed)⟩
  | _ => trivial

/-- An indirect edit uses the current type paths. Ordinary writes obtain
them from a live reference, an exchange from the resolved pending target. -/
private theorem through_change_typed
    (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {ref x ver : String} {path : SPath} {held : SValuation → Prop}
    (on : OnEdge R src m prior s f [.through ref path (.value x) ver] st a held)
    (placed : RootsPlaced R src m prior s f a)
    (known : (Act.through ref path (.value x) ver : Act (R.setting src)).WritesTyped st)
    {v : SValuation} (hv : held v) (cover : CoversUnder (R.setting src) st a v)
    {p : Place} {h : Option Held} (at_ : WrittenAt st v a p h (.through ref path (.value x) ver))
    (value : ValueTyped st v x)
    (storage : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
      TargetStorage st a v ref t.root)
    {a1 : ArrivalAt (R.setting src)} (put : a.store.put p h = some a1.store)
    (entry : a1.entry = a.entry) (place : a1.place = a.place) :
    StoreTyped (R.setting src) (st.perform (.through ref path (.value x) ver)) a1 := by
  letI := R.bodyTypes src
  have laws := K.premises.laws
  obtain ⟨wf, formed, _, _⟩ := trail_on K outside on ⟨v, hv⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  have at_' := at_
  obtain ⟨⟨t, only, goes⟩, gives⟩ := at_
  have into : WritesInto st v t.root (Act.through ref path (.value x) ver : Act (R.setting src)) := ⟨t, only, rfl⟩
  have rooted : st.formalsRooted = true := formed_rooted formed rfl
  refine write_typed K outside on placed hv cover rfl at_' into put
    (attributed_through K on hv cover wf formed at_' into put) entry place fun old mem hold => ?_
  obtain ⟨content, some_⟩ := gives
  obtain ⟨g, rfl⟩ := Option.isSome_iff_exists.1 some_
  have owned := K.reach.owned ref path (.value x) ver st a held on v hv cover _ g at_'
  refine through_typed laws wf cover rooted goes known content value owned
    (storage t only)
    ?_ put entry place old mem hold
  intro old' mem' d hd ty hty
  obtain ⟨ty2, _, _, _, _, hty2, G, _, _⟩ := formal_at K on cover rooted mem' hd (t := a.store) fun _ _ => rfl
  obtain rfl := Option.some.inj (hty.symm.trans hty2)
  obtain ⟨values, positioned⟩ := K.reach.evaluated _ st a held on _ d hd
  exact region_selecting G.listed.selects values positioned

/-- What a state observes after a write at a binding, through a reference, or by a
declaration, is typed. -/
theorem change_typed (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (led : WritesLed R src env start m prior) (ready : Ready m s f)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {act : Act (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f [act] st a held)
    (placed : RootsPlaced R src m prior s f a) (known : act.WritesTyped st) {v : SValuation} (hv : held v)
    (cover : CoversUnder (R.setting src) st a v) {p : Place} {h : Option Held} (at_ : WrittenAt st v a p h act)
    (stands : WriteStands st v a act) {a1 : ArrivalAt (R.setting src)}
    (put : a.store.put p h = some a1.store) (entry : a1.entry = a.entry) (place : a1.place = a.place) : StoreTyped (R.setting src) (st.perform act) a1 := by
  letI := R.bodyTypes src
  have laws := K.premises.laws
  obtain ⟨wf, formed, sep, _⟩ := trail_on K outside on ⟨v, hv⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  cases act with
  | write root path wk ver =>
    obtain ⟨own, whole, value⟩ := stands
    have none_ := unreferred wf sep own
    refine write_typed K outside on placed hv cover rfl at_ rfl put (by simp only [attributedWrite, none_]) entry place
      fun old mem hold => ?_
    exact direct_typed laws wf cover none_ known at_ whole value put place old mem hold
  | through ref path wk ver =>
    obtain ⟨kind, valid, resolves, value⟩ := stands
    cases wk with
    | effect => exact False.elim known
    | consumed => exact absurd rfl kind
    | value x =>
      exact through_change_typed K outside on placed known hv cover at_ (value x rfl)
        (led s f ready ref path (.value x) ver st a held on v hv cover valid resolves) put entry place
  | declare y root x ver =>
    obtain ⟨own, at_p, content, _⟩ := at_
    exact declare_typed laws wf formed cover (K.reach.rooted y root x ver st a held on)
      at_p content stands put entry place (declared_fresh K.reach outside placed own (declared_new formed) at_p)
  | _ => exact at_.elim

/-! ## The writes of a row -/

/-- The writes of a row are taken, and the versions of the parameters' referents follow
the store after each (part L8, #2010). -/
theorem _root_.Kernel.writesTakeActs : WritesTakeActs := by
  intro covered formed ways select _ frames reach led R w permits src env start received h free m prior so
  have ex := so.execution
  have led := led covered formed ways select R w permits src env start received h free m prior so
  have runs := h.runsAt free (newest_reached ex)
  have noTail := EntryRows.noTransfer_before runs.toLandsAt covered so
  have facts : ∀ s f, Ready m s f → ∃ i j body fn b n o rt,
      RowFacts R w permits src env start received m prior s f i j body fn b n o rt := by
    intro s f ready
    obtain ⟨i, j, body, fn, b, n, o, node⟩ := nodeRow_of runs (h.rowsApart free so.inOrder) ready
    obtain ⟨rt, reaches⟩ := reach frames R w permits src env start received h free m prior so s f ready i j node.node body fn b n o
      node.code node.view
    exact ⟨i, j, body, fn, b, n, o, rt, runs, (h.tries free).attempts, runsKnown covered formed h.static, node, reaches⟩
  refine ⟨fun s f strand ready found act st a held acc row known p g store written makes put => ?_,
    fun s f ready act changes =>
      writes_follow covered formed h.static (EntryRecords.reading_outside runs.toLandsAt noTail ex ready) changes, ?_⟩
  · have outside := EntryRecords.reading_outside runs.toLandsAt noTail ex ready
    obtain ⟨i, j, body, fn, b, n, o, rt, K⟩ := facts s f ready
    have leaves : ∀ v, held v → CoversUnder (R.setting src) st a v → act.Leaves st g := fun v hv cover =>
      change_leaves K led ready outside row.1 known hv cover (written v hv cover).1 (written v hv cover).2 put
    refine change_taken K ready found outside row known
      (fun v hv cover => ⟨(written v hv cover).1, (written v hv cover).2, leaves v hv cover⟩) makes put
      fun v hv cover a1 stored entry place => ?_
    obtain ⟨at_, stands⟩ := written v hv cover
    exact change_typed K led ready outside row.1 (row.2.2 v hv cover) known hv cover at_ stands (by rw [stored]; exact put)
      entry place
  · intro s f strand ready found site a held p acc row known target resolved saved t store made kept put
    have outside := EntryRecords.reading_outside runs.toLandsAt noTail ex ready
    obtain ⟨i, j, body, fn, b, n, o, rt, K⟩ := facts s f ready
    have typed : ∀ v, held v → CoversUnder (R.setting src) p.cut.st a v →
        ∀ a1 : ArrivalAt (R.setting src), a1.store = store → a1.entry = a.entry → a1.place = a.place →
          StoreTyped (R.setting src) (p.cut.st.perform site.last) a1 := by
      intro v hv cover a1 stored entry place
      obtain ⟨content, value⟩ := saved v hv cover
      have d := resolved v hv cover
      have written := d.written content
      exact through_change_typed (ref := site.ref) (path := site.right.path)
        (x := site.name ++ " operand 0") (ver := site.name ++ " second written")
        K outside row.1 (row.2.2 v hv cover) known hv cover written value d.storage
        (by rw [stored]; exact put) entry place
    obtain ⟨a1, out, run, stored, placed, valid⟩ := exchange_taken K ready found outside p row known target
      (fun v hv cover => (resolved v hv cover).destination) saved made kept put typed
    refine ⟨a1, out, run, stored, placed, valid, ?_⟩
    intro before u input cover
    obtain ⟨v, _, hv, cv, _⟩ := run.from_one input
    obtain ⟨wf, formed, sep, _⟩ := trail_on K outside row.1 ⟨v, hv⟩
    simp only [State.actsFormed, Bool.and_true] at formed
    exact FollowsProof.follows_finish p runs.laws wf formed
      (sep.beside runs.laws wf cv (formed_rooted formed rfl)) run before input cover

end DescribeProof.OwnWriteTyped
end Kernel
