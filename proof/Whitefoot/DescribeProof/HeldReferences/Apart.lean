module

public import Whitefoot.DescribeProof.HeldReferences.Alive
public import Whitefoot.DescribeProof.Others

/-!
# A change of the store in one root alone

A binding that comes to exist, an atomic statement's state and a root that leaves scope
change the store in one of its roots only, or leave it as it is. A reference that refers
to no place there keeps its target (`settled_off`). Every place a reference refers to
lies in the store root its target's root is placed in (`target_root`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing ReferencesSelect

variable {σ : StateSetting}

/-- Two stores hold the same at each place outside the store root `r`. -/
def AgreeOff (r : Root) (s t : Store) : Prop := ∀ q : Place, q.root ≠ r → t.get? q = s.get? q

theorem AgreeOff.symm {r : Root} {s t : Store} (h : AgreeOff r s t) : AgreeOff r t s :=
  fun q ne => (h q ne).symm

theorem AgreeOff.owned {r : Root} {s t : Store} (h : AgreeOff r s t) {q : Place} (ne : q.root ≠ r) :
    ownedAt t q = ownedAt s q := by
  unfold ownedAt
  rw [h q ne]

theorem AgreeOff.tag {r : Root} {s t : Store} (h : AgreeOff r s t) {q : Place} (ne : q.root ≠ r) :
    tagAt t q = tagAt s q := by
  unfold tagAt
  rw [h.owned ne]

theorem ledFrom_off {r : Root} {s t : Store} (h : AgreeOff r s t) {u x : Place} {tu tx : σ.Ty} (ne : u.root ≠ r)
    (way : LedFrom σ s u tu x tx) : LedFrom σ t u tu x tx := by
  obtain ⟨q, rfl, way⟩ := way
  exact ⟨q, rfl, leads_congr way fun d _ _ => h.tag (q := u.below d) ne⟩

theorem reached_off {r : Root} {s t : Store} (h : AgreeOff r s t) {A B : Place → σ.Ty → Prop}
    (sub : ∀ x tx, x.root ≠ r → A x tx → B x tx) {y : Place} {ty : σ.Ty} (ne : y.root ≠ r) (at_ : Reached σ s A y ty) :
    Reached σ t B y ty := by
  obtain ⟨u, tu, one, way⟩ := at_
  have root := (covers_iff.1 (ledFrom_covers way)).1
  have off : u.root ≠ r := fun e => ne (root.trans e)
  exact ⟨u, tu, sub u tu off one, ledFrom_off h off way⟩

theorem wordlike_off {r : Root} {s t : Store} (h : AgreeOff r s t) {A B : Place → σ.Ty → Prop}
    (sub : ∀ x tx, x.root ≠ r → B x tx → A x tx) {x : Place} (ne : x.root ≠ r) (word : Wordlike σ s A x) :
    Wordlike σ t B x := by
  intro y ty at_
  refine Bool.eq_false_iff.2 fun over => ?_
  have off : y.root ≠ r := fun e => ne ((covers_iff.1 over).1.symm.trans e)
  have := word y ty (reached_off h.symm sub off at_)
  rw [over] at this
  cases this

theorem aligned_off {r : Root} {s t : Store} (h : AgreeOff r s t) {A B : Place → σ.Ty → Prop} (al : Aligned σ s A)
    (sub : ∀ x tx, B x tx → x.root ≠ r ∧ A x tx) : Aligned σ t B := by
  intro u tu x tx hu hx over
  exact ledFrom_off h (sub u tu hu).1 (al u tu x tx (sub u tu hu).2 (sub x tx hx).2 over)

theorem selected_off {r : Root} {s t : Store} (agree : AgreeOff r s t) {idx : String → Option Int} {g : Held} {ty : σ.Ty}
    {path : SPath} {q : Place} (sel : selectedPlace σ s idx ty g path = some q) (ne : q.root ≠ r) :
    selectedPlace σ t idx ty g path = some q := by
  have one : ∀ (y : Place) (ks : List Place) (ty : σ.Ty) (path : SPath),
      selectedPlace σ s idx ty (.ref y ks) path = some q → selectedPlace σ t idx ty (.ref y ks) path = some q := by
    intro y ks ty path sel
    have root := (covers_iff.1 (selected_covers sel)).1
    have same : ownedAt t y = ownedAt s y := agree.owned fun e => ne (root.trans e)
    unfold selectedPlace at sel ⊢
    dsimp only at sel ⊢
    rw [same]
    exact sel
  cases g with
  | owned w => simp [selectedPlace] at sel
  | ref y ks => exact one y ks ty path sel
  | range b es ks =>
    obtain ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, sel⟩ := selected_run.1 sel
    exact selected_run.2 ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, one e [] el rest sel⟩

/-- A reference to no place in the store root that changes keeps its target. -/
theorem settled_off {r : Root} {s t : Store} (agree : AgreeOff r s t) {st : State σ} {v : SValuation}
    {A B : Place → σ.Ty → Prop} (same : ∀ x tx, x.root ≠ r → (B x tx ↔ A x tx)) {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (off : ∀ x, x ∈ anchors h ∨ x ∈ heldPlaces h → x.root ≠ r) (was : Settled σ st v s A tg h ty) :
    Settled σ st v t B tg h ty := by
  have placed : ∀ x : Place × σ.Ty, x.1.root ≠ r → Placed σ s A x → Placed σ t B x := by
    rintro x ne (one | one)
    · exact .inl ((same _ _ ne).2 one)
    · exact .inr (one.map fun z over => wordlike_off agree (fun y ty ne => (same y ty ne).1)
        fun e => ne ((covers_iff.1 over).1.trans e))
  have above : ∀ y : Place, (∃ x ∈ anchors h, y.covers x = true) → y.root ≠ r := by
    rintro y ⟨x, mem, over⟩ e
    exact off x (.inl mem) ((covers_iff.1 over).1.trans e)
  refine ⟨targetAt_moved ?_ ?_ ?_ was.fixed.noLength was.at_, fun x mem => placed x (off _ (.inr (places_held mem))) (was.places x mem),
    fun x mem one => was.word x mem (wordlike_off agree.symm (fun y ty ne => (same y ty ne).2)
      (off _ (.inr (places_held mem))) one), ?_, ?_, was.fixed⟩
  · intro p0 ver baseTy parent q0 x _ _ _ _ _ sel mem over
    exact selected_off agree sel (above q0 ⟨x, mem, over⟩)
  · intro par way sourceTy g q ks _ _ _ eq sel
    subst eq
    exact selected_off agree sel (off q (.inl List.mem_cons_self))
  · intro b over _ here
    rw [agree.owned (above b over)]
    exact here
  · rintro p ver baseTy parent hp hr hty hb y hy ⟨x, hx, over⟩
    exact placed y (fun e => off x hx ((covers_iff.1 over).1.trans e))
      (was.base p ver baseTy parent hp hr hty hb y hy ⟨x, hx, over⟩)
  · intro par way sourceTy g hc hrt hg y hy over
    exact placed y (above _ over) (was.source par way sourceTy g hc hrt hg y hy over)

/-! ## The store root a reference's places lie in -/

/-- What a covering state says of a referent root: it holds what its parameter does, a
reference captured at the root's place. -/
theorem formal_captured {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {r ver : String}
    {d : FormalReads} (mem : (r, ver) ∈ st.roots) (formal : st.formal? r = some d) : ∃ p h ty,
      a.place r = some p ∧ contentIn (evalAll σ v st) d.capture = some h ∧
        contentIn (evalAll σ v st) (entryVerName d.parameter) = some h ∧ captureTyped σ ty d.mode a.entry p h = true := by
  obtain ⟨p, place, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at place agree
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  unfold formalAgreement at agree
  dsimp only at agree
  cases capture : contentIn (evalAll σ v st) d.capture with
  | none => simp [capture] at agree
  | some h =>
    rw [capture] at agree
    cases t1 : st.tyOf (entryVerName r) with
    | none => simp [t1] at agree
    | some ty =>
      cases t2 : st.tyOf ver with
      | none => simp [t1, t2] at agree
      | some current =>
        simp only [t1, t2, Bool.and_eq_true] at agree
        exact ⟨p, h, ty, place, rfl, (sameHeld_eq agree.1.1.1.1.1.2).symm, agree.1.1.1.1.2⟩

/-- What an ordinary root's place holds is its version's content. -/
theorem ordinary_held {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {r ver : String}
    {p : Place} (mem : (r, ver) ∈ st.roots) (formal : st.formal? r = none) (at_ : a.place r = some p) :
    a.store.get? p = contentIn (evalAll σ v st) ver ∧ (st.has (entryVerName r) = true →
      a.entry.get? p = contentIn (evalAll σ v st) (entryVerName r)) := by
  obtain ⟨q, place, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at place agree
  obtain rfl := Option.some.inj (at_.symm.trans place)
  unfold RootAgreement at agree
  simp only [formal] at agree
  exact ⟨agree.1, fun has => (agree.2.2 has).1⟩

theorem selected_root {s : Store} {idx : String → Option Int} {g : Held} {ty : σ.Ty} {path : SPath} {q : Place} {r : Root}
    (sel : selectedPlace σ s idx ty g path = some q) (each : ∀ y ∈ heldPlaces g, y.root = r) : q.root = r := by
  obtain ⟨y, mem, over⟩ := source_covers sel
  exact (covers_iff.1 over).1.trans (each y.1 (places_held mem))

/-- The number of selected entries lies below the place the target's path names. -/
theorem number_covers {s : Store} {projected empty : Bool} {parent h : Held} {ty : Option σ.Ty} {q m : Place}
    (at_ : numberAt σ s projected empty parent ty h q m = true) : m.covers q = true :=
  (Bool.and_eq_true_iff.1 at_).1

theorem parent_roots {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v)
    {r ver : String} {p : Place} {parent : Held} (hr : st.rootVer r = some ver)
    (placeEq : a.place r = some p) (hb : parentIn (evalAll σ v st) (st.projectionOf r) p = some parent) :
    ∀ y ∈ heldPlaces parent, y.root = p.root := by
  unfold parentIn at hb
  cases proj : st.projectionOf r with
  | none =>
    rw [proj] at hb
    obtain rfl := Option.some.inj hb
    intro y mem
    rw [List.mem_singleton.1 mem]
  | some c =>
    rw [proj] at hb
    unfold State.projectionOf at proj
    cases formal : st.formal? r with
    | none => simp [formal] at proj
    | some d =>
      rw [formal] at proj
      obtain ⟨_, same, eq⟩ := Option.bind_eq_some_iff.1 proj
      obtain rfl := Option.some.inj same
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
      obtain rfl := Option.some.inj eq
      obtain ⟨p', h', ty, place, content, _, typed⟩ := formal_captured cover (mem_of_lookup _ hr) formal
      obtain rfl := Option.some.inj (placeEq.symm.trans place)
      dsimp only at hb
      obtain rfl := Option.some.inj (content.symm.trans hb)
      exact Others.captured_roots typed

/-- Each place a reference refers to or is taken from lies in the store root its target's
root is placed in. -/
theorem target_root {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {s : Store}
    {tg : RefTarget} {h : Held} {target : σ.Ty} (at_ : targetAt σ st v s tg h target = true) : ∃ p ver,
      a.place tg.root = some p ∧ st.rootVer tg.root = some ver ∧ ∀ x, x ∈ anchors h ∨ x ∈ heldPlaces h → x.root = p.root := by
  have whole := at_
  unfold targetAt at at_
  cases hp : v.place tg.root with
  | none => simp [hp] at at_
  | some p =>
  cases hr : st.rootVer tg.root with
  | none => simp [hp, hr] at at_
  | some ver =>
  cases hv : st.isVer ver with
  | false => simp [hp, hr, hv] at at_
  | true =>
  cases hty : st.tyOf ver with
  | none => simp [hp, hr, hv, hty] at at_
  | some baseTy =>
  cases hb : parentIn (evalAll σ v st) (st.projectionOf tg.root) p with
  | none => simp [hp, hr, hv, hty, hb] at at_
  | some parent =>
  have placeEq : a.place tg.root = some p := by rw [← cover.2.1]; exact hp
  refine ⟨p, ver, placeEq, rfl, ?_⟩
  have parents := parent_roots cover hr placeEq hb
  have known : ∀ (f : Place → Bool) (x : Place), (∀ q0, f q0 = true → q0.covers x = true) →
      (if tg.path.isEmpty then some p
        else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any f = true → x.root = p.root := by
    intro f x down found
    by_cases e : tg.path.isEmpty = true
    · rw [ite_eq_left e] at found
      exact (covers_iff.1 (down p found)).1
    · rw [ite_eq_right e] at found
      cases sel : selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path with
      | none => rw [sel] at found; cases found
      | some q0 =>
        rw [sel] at found
        exact (covers_iff.1 (down q0 found)).1.trans (selected_root sel parents)
  have runs : ∀ (b : Place) (es : List Place) (ty : σ.Ty),
      (decide es.Nodup && (σ.element ty).isSome &&
        (if tg.path.isEmpty then some p
          else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (tg.capture.leadsTo · b) &&
        ((tg.path.isEmpty && (st.projectionOf tg.root).isSome) || (ownedAt s b).isSome) &&
        es.all fun q => b.covers q &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) = true →
      b.root = p.root ∧ ∀ e ∈ es, e.root = p.root := by
    intro b es ty found
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at found
    have base := known _ b (fun _ to_ => leadsTo_covers to_) found.1.1.2
    refine ⟨base, fun e among => ?_⟩
    have inside := List.all_eq_true.1 found.2 e among
    rw [Bool.and_eq_true] at inside
    exact (covers_iff.1 inside.1).1.trans base
  cases h with
  | owned _ => simp [hp, hr, hv, hty, hb] at at_
  | ref q ks =>
    have only : ∀ x, x ∈ anchors (.ref q ks) ∨ x ∈ heldPlaces (.ref q ks) → x = q := by
      rintro x (mem | mem) <;> exact List.mem_singleton.1 mem
    suffices root : q.root = p.root from fun x mem => by rw [only x mem]; exact root
    cases num : tg.entriesLength with
    | true =>
      obtain ⟨p', ver', ty', place', root', _, typed', source⟩ := sourceAt_of_targetAt (v' := v)
        (memo := evalAll σ v st) (tyOf := st.tyOf) whole (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
      obtain rfl := Option.some.inj (hp.symm.trans place')
      obtain rfl := Option.some.inj (hr.symm.trans root')
      obtain rfl := Option.some.inj (hty.symm.trans typed')
      rcases source with ⟨_, _, _, from_, sel⟩ | ⟨_, _, no, _⟩ | ⟨_, _, _, _, _, from_, number⟩ | ⟨_, _, _, _, _, no, _⟩
      · obtain rfl := Option.some.inj (hb.symm.trans from_)
        exact selected_root sel parents
      · rw [num] at no
        cases no
      · obtain rfl := Option.some.inj (hb.symm.trans from_)
        exact known _ q (fun _ to_ => number_covers to_) number
      · rw [num] at no
        cases no
    | false =>
    by_cases hpl : tg.capture = .plain
    · have was : ((pathTy σ baseTy tg.path).any (σ.sameTy target) &&
          selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path == some q) = true := by
        simpa [hp, hr, hv, hty, hb, hpl] using at_
      rw [Bool.and_eq_true, beq_iff_eq] at was
      exact selected_root was.2 parents
    cases hsv : tg.capture.isSaved with
    | true =>
      have was : (!tg.capture.isRun &&
          (if tg.path.isEmpty then some p
            else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (·.covers q) &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) = true := by
        simpa [hp, hr, hv, hty, hb, hpl, hsv, num] using at_
      rw [Bool.and_eq_true, Bool.and_eq_true] at was
      exact known _ q (fun _ to_ => to_) was.1.2
    | false =>
      cases hc : tg.capture with
      | plain => exact absurd hc hpl
      | saved _ => rw [hc] at hsv; cases hsv
      | element par way =>
        cases hrt : (st.tyOf par).bind σ.referent with
        | none => simp [hp, hr, hv, hty, hb, hc, hrt, Capture.isSaved] at at_
        | some sourceTy =>
        cases hg : contentIn (evalAll σ v st) par with
        | none => simp [hp, hr, hv, hty, hb, hc, hg, hrt, Capture.isSaved] at at_
        | some g =>
        rw [hc] at runs
        cases g with
        | owned _ => simp [hp, hr, hv, hty, hb, hc, hg, hrt, num, Capture.isSaved] at at_
        | ref q' ks' =>
          have was : ((pathTy σ sourceTy way).any (σ.sameTy target) &&
              selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy (.ref q' ks') way == some q &&
              ((if tg.path.isEmpty then some p
                else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (·.covers q') &&
                ((st.rangeSource tg.root "").versionPath (some p) (some parent) q').isSome)) = true := by
            simpa [hp, hr, hv, hty, hb, hc, hg, hrt, num, Capture.isSaved] using at_
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at was
          exact selected_root was.1.2 fun y mem => by
            rw [List.mem_singleton.1 mem]
            exact known _ q' (fun _ to_ => to_) was.2.1
        | range b es ks' =>
          have was : ((pathTy σ sourceTy way).any (σ.sameTy target) &&
              selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy (.range b es ks') way == some q &&
              ((decide es.Nodup && (σ.element sourceTy).isSome &&
                (if tg.path.isEmpty then some p
                  else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any
                    ((Capture.element par way).leadsTo · b) &&
                ((tg.path.isEmpty && (st.projectionOf tg.root).isSome) || (ownedAt s b).isSome) &&
                es.all fun q => b.covers q &&
                  ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) &&
                b.toPlace != q)) = true := by
            simp [hp, hr, hv, hty, hb, hc, hg, hrt, num, Capture.isSaved] at at_ ⊢
            exact at_
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true (_ && _) (b.toPlace != q), beq_iff_eq] at was
          exact selected_root was.1.2 (runs b es sourceTy was.2.1).2
      | _ => simp [hp, hr, hv, hty, hb, hc, Capture.isSaved] at at_
  | range b es ks =>
    have was : (tg.capture.isRun && (decide es.Nodup && (σ.element target).isSome &&
        (if tg.path.isEmpty then some p
          else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (tg.capture.leadsTo · b) &&
        ((tg.path.isEmpty && (st.projectionOf tg.root).isSome) || (ownedAt s b).isSome) &&
        es.all fun q => b.covers q &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome)) = true := by
      simp [hp, hr, hv, hty, hb] at at_ ⊢
      exact at_
    obtain ⟨base, each⟩ := runs b es target (Bool.and_eq_true_iff.1 was).2
    rintro x (mem | mem)
    · rw [List.mem_singleton.1 mem]
      exact base
    · exact each x mem

/-- A target gives a reference. -/
theorem target_refers {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {w : Owned} {target : σ.Ty} :
    targetAt σ st v s tg (.owned w) target = false := by
  unfold targetAt
  cases hp : v.place tg.root with
  | none => simp
  | some p =>
  cases hr : st.rootVer tg.root with
  | none => simp
  | some ver =>
  cases hv : st.isVer ver with
  | false => simp [hv]
  | true =>
  cases hty : st.tyOf ver with
  | none => simp [hv, hty]
  | some baseTy =>
  cases hb : parentIn (evalAll σ v st) (st.projectionOf tg.root) p with
  | none => simp [hv, hty, hb]
  | some parent => simp [hv, hty, hb]

end HeldReferences
end DescribeProof
end Kernel
