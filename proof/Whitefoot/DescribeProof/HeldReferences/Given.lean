import Whitefoot.DescribeProof.HeldReferences.Made

/-!
# What a new reference's target gives

The value of a reference that an act makes of a target is what the target gives
(`RefTarget.given`): the place its path leads to (`given_place`, `given_part`), or the run
the valuation gives the name (`given_run`). A root's paths start from places the arrival
reads through (`root_spots`), so a target that names a path of it alone is settled
(`root_settled`).
-/

namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads

variable {σ : StateSetting}

/-! ## What a target gives -/

/-- A run's target gives the run the valuation gives the name. -/
theorem given_run {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {name : String} {g h : Held} (run : t.capture.isRun = true) (own : v.own name = some g)
    (given : t.given σ v memo tyOf name = some h) : h = g := by
  unfold RefTarget.given at given
  rw [ite_eq_left run, own] at given
  split at given
  · next b es ks e =>
    obtain rfl := Option.some.inj e
    split at given
    · exact (Option.some.inj given).symm
    · cases given
  · cases given

/-- The address of a path below a captured reference, as a target reads it. -/
theorem range_address {st : State σ} {v : SValuation} {root c ver : String} {path : SPath} {q : Place} {r : Path}
    (canon : st.canon c = c) (hr : st.rootVer root = some ver)
    (at_ : rangeAddress σ st v (st.rangeSource root c) path = some (q, r)) :
    RangeSource.address ⟨root, c, st.projectionOf root, []⟩ σ (contentIndex (evalAll σ v st)) (v.place root)
      ((st.projectionOf root).bind (contentIn (evalAll σ v st))) (contentIn (evalAll σ v st) c) (st.tyOf c)
      (contentValue (evalAll σ v st) ver) path = some (q, r) := by
  unfold rangeAddress State.rangeSource at at_
  dsimp only at at_
  rw [canon, hr, Option.bind_some] at at_
  obtain ⟨x, one, eq⟩ := Option.bind_eq_some_iff.1 at_
  split at eq
  · obtain rfl := Option.some.inj eq
    exact one
  · cases eq

theorem plain_isRun : Capture.plain.isRun = false := rfl

/-- A target of a path below a captured reference gives the place the path leads to. -/
theorem given_part {st : State σ} {v : SValuation} {t : RefTarget} {name par : String} {below : SPath} {q : Place}
    {r : Path} {h : Held} (cap : t.capture = .element par below) (own : t.projection = st.projectionOf t.root)
    (hr : st.rootVer t.root = some t.ver) (canon : st.canon par = par)
    (at_ : rangeAddress σ st v (st.rangeSource t.root par) below = some (q, r))
    (given : t.given σ v (evalAll σ v st) st.tyOf name = some h) : ∃ ks, h = .ref q ks := by
  have addr := range_address canon hr at_
  have hne : (Capture.element par below != .plain) = true := by simp
  have hrun : (Capture.element par below).isRun = false := rfl
  simp only [RefTarget.given, cap, hrun, hne, Capture.isSaved, Bool.false_eq_true, ↓reduceIte, Capture.source,
    Capture.below, own] at given
  obtain ⟨x, one, eq⟩ := Option.map_eq_some_iff.1 given
  obtain rfl := Option.some.inj (one.symm.trans addr)
  exact ⟨_, eq.symm⟩

/-- A target of a root's path alone gives the place the path leads to. -/
theorem given_place {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {t : RefTarget} {name : String} {q : Place}
    {h : Held} (plain : t.capture = .plain) (own : t.projection = st.projectionOf t.root)
    (hr : st.rootVer t.root = some t.ver) (at_ : placeAtPath σ st v t.root t.path = some q)
    (given : t.given σ v (evalAll σ v st) st.tyOf name = some h) : ∃ ks, h = .ref q ks := by
  have hpl : (Capture.plain != .plain) = false := rfl
  unfold placeAtPath at at_
  rw [hr] at at_
  cases hp : v.place t.root with
  | none => simp [hp] at at_
  | some p =>
  rw [hp] at at_
  dsimp only at at_
  cases proj : st.projectionOf t.root with
  | some c =>
    rw [proj] at at_
    dsimp only at at_
    obtain ⟨⟨q', r⟩, ranged, eq⟩ := Option.map_eq_some_iff.1 at_
    obtain rfl : q' = q := eq
    have addr := range_address (canon_of_has wf (has_of_isVal (projectionOf_isVal (wellFormed_iff.1 wf) proj))) hr ranged
    rw [proj] at own addr
    simp only [RefTarget.given, plain, plain_isRun, hpl, Capture.isSaved, Bool.false_eq_true, ↓reduceIte, own] at given
    obtain ⟨x, one, eq⟩ := Option.map_eq_some_iff.1 given
    obtain rfl := Option.some.inj (one.symm.trans addr)
    exact ⟨_, eq.symm⟩
  | none =>
    rw [proj] at at_ own
    dsimp only at at_
    simp only [RefTarget.given, plain, plain_isRun, hpl, Capture.isSaved, Bool.false_eq_true, ↓reduceIte, own, hp] at given
    cases hw : contentValue (evalAll σ v st) t.ver with
    | none => simp [hw] at given
    | some x =>
    cases ht : st.tyOf t.ver with
    | none => simp [hw, ht] at given
    | some ty =>
    rw [hw, ht] at given
    dsimp only at given
    obtain ⟨⟨r, t'⟩, walk, eq⟩ := Option.map_eq_some_iff.1 given
    dsimp only at eq
    by_cases e : t.path = []
    · rw [e] at walk at_
      have nil : (([] : Path), ty) = (r, t') := Option.some.inj walk
      obtain ⟨rfl, _⟩ := Prod.mk.inj nil
      have here : p = q := Option.some.inj at_
      rw [← here, ← eq]
      exact ⟨_, by rw [List.append_nil]⟩
    · rw [ite_eq_right fun h => e (List.isEmpty_iff.1 h), contentValue_some hw, ht] at at_
      dsimp only at at_
      obtain ⟨⟨r', t''⟩, walk', at_⟩ := Option.bind_eq_some_iff.1 at_
      rw [ValueActs.intIn_eq, walk] at walk'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj walk')
      dsimp only at at_
      split at at_
      · rw [← Option.some.inj at_, ← eq]
        exact ⟨_, rfl⟩
      · cases at_

/-- The target of a path of an ordinary root gives the place the path selects from the
root's place. -/
theorem given_ordinary {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {t : RefTarget}
    {name : String} {p : Place} {ty : σ.Ty} {h : Held} (plain : t.capture = .plain) (formal : st.formal? t.root = none)
    (own : t.projection = none) (hr : st.rootVer t.root = some t.ver) (at_ : a.place t.root = some p)
    (typed : st.tyOf t.ver = some ty) (given : t.given σ v (evalAll σ v st) st.tyOf name = some h) :
    ∃ q ks, h = .ref q ks ∧ (∃ x, a.store.get? p = some (.owned x)) ∧
      ∀ ks', selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty (.ref p ks') t.path = some q := by
  have hpl : (Capture.plain != .plain) = false := rfl
  have hp : v.place t.root = some p := by rw [cover.2.1]; exact at_
  simp only [RefTarget.given, plain, plain_isRun, hpl, Capture.isSaved, Bool.false_eq_true, ↓reduceIte, own, hp, typed]
    at given
  cases hw : contentValue (evalAll σ v st) t.ver with
  | none => simp [hw] at given
  | some x =>
  rw [hw] at given
  dsimp only at given
  obtain ⟨⟨r, t'⟩, walk, eq⟩ := Option.map_eq_some_iff.1 given
  have get := (ordinary_held cover (mem_of_lookup _ hr) formal at_).1.trans (contentValue_some hw)
  have held := ownedAt_some get
  refine ⟨_, _, eq.symm, ⟨x, get⟩, fun ks' => selected_one.2 ?_⟩
  by_cases e : t.path = []
  · rw [e] at walk
    have nil : (([] : Path), ty) = (r, t') := Option.some.inj walk
    obtain ⟨rfl, _⟩ := Prod.mk.inj nil
    exact .inl ⟨e, by rw [List.append_nil]⟩
  · exact .inr ⟨e, x, r, t', held, walk, rfl⟩

/-! ## The places a root's paths start from -/

theorem selected_ks {s : Store} {idx : String → Option Int} {ty : σ.Ty} {p : Place} (ks ks' : List Place) (path : SPath) :
    selectedPlace σ s idx ty (.ref p ks) path = selectedPlace σ s idx ty (.ref p ks') path := by
  cases path <;> rfl

theorem not_wordlike {s : Store} {A : Place → σ.Ty → Prop} {x : Place} {ty : σ.Ty} (at_ : A x ty) :
    ¬ Wordlike σ s A x := by
  intro word
  have none_ := word x ty (reached_mem at_)
  rw [covers_self] at none_
  cases none_

/-- The place of a root whose paths may be named, and what they start from: places the
arrival reads through, or words where nothing is written through the root. A path of a
referent root leads where one from what the parameter was passed does. -/
theorem root_spots {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v)
    {A : Place → σ.Ty → Prop} (al : Alive σ st v a A) {root ver : String} {baseTy : σ.Ty} (hr : st.rootVer root = some ver)
    (hty : st.tyOf ver = some baseTy) (valid : formalValid st a root = true) (kept : st.passedKept root = true) :
    ∃ p parent, Stand σ st v root p baseTy parent ∧ a.place root = some p ∧
      (∀ y ∈ parent.typedPlaces baseTy, Placed σ a.store A y ∧ (Wordlike σ a.store A y.1 → ReadOnly st root)) ∧
      ((st.formal? root).isSome = true → ∀ path, formalPlace σ st v a root path =
        selectedPlace σ a.store (contentIndex (evalAll σ v st)) baseTy parent (path.canonical st.canon)) := by
  have mem := mem_of_lookup _ hr
  obtain ⟨p, at_, _⟩ := cover.2.2.2.1 (root, ver) mem
  have at_ : a.place root = some p := at_
  have hp : v.place root = some p := by rw [cover.2.1]; exact at_
  cases formal : st.formal? root with
  | none =>
    have proj : st.projectionOf root = none := by
      unfold State.projectionOf
      rw [formal]
      rfl
    refine ⟨p, .ref p, stand_of cover hp hr hty (by rw [proj]; rfl), at_, fun y my => ?_, nofun⟩
    rw [List.mem_singleton.1 my]
    have spot := (al.root root ver p baseTy mem formal at_ hty).2
    exact ⟨.inl spot, fun word => absurd word (not_wordlike spot)⟩
  | some d =>
    obtain ⟨p', h, ty', at', content, entryContent, captured⟩ := formal_captured cover mem formal
    obtain rfl := Option.some.inj (at'.symm.trans at_)
    have entered : st.rootVer d.parameter = some (entryVerName d.parameter) := by
      unfold State.passedKept at kept
      rw [formal] at kept
      exact beq_iff_eq.1 kept
    obtain ⟨p0, at0, refValid⟩ : ∃ p0, a.place d.parameter = some p0 ∧ σ.refValid a.history p0.root = true := by
      unfold formalValid at valid
      rw [formal] at valid
      exact (Option.any_eq_true _ _).1 valid
    have memP := mem_of_lookup _ entered
    have capt : a.capture d = some h := by
      unfold ArrivalAt.capture
      rw [at0]
      exact ((ordinary_held cover memP (al.own root d formal).1 at0).2 (has_of_isVer (wf_rootVer wf _ memP))).trans entryContent
    have spots := al.passed root ver d p0 h baseTy mem formal entered at0 refValid capt hty
    have each : ∀ y ∈ h.typedPlaces baseTy,
        Placed σ a.store A y ∧ (Wordlike σ a.store A y.1 → ReadOnly st root) := fun y my =>
      ⟨(spots y my).1, fun word => ⟨d, formal, (spots y my).2 word⟩⟩
    have leads : ∀ path, formalPlace σ st v a root path =
        selectedPlace σ a.store (contentIndex (evalAll σ v st)) baseTy h (path.canonical st.canon) := by
      intro path
      simp [formalPlace, formal, hr, hty, capt]
    have proj := projection_of_formal formal
    cases mode : d.mode with
    | some m =>
      rw [mode] at proj
      exact ⟨p', h, stand_of cover hp hr hty (by rw [proj]; exact content), at_, each, fun _ => leads⟩
    | none =>
      rw [mode] at proj captured
      cases h with
      | owned _ => cases captured
      | range _ _ _ => simp [captureTyped] at captured
      | ref q ks =>
        simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
        obtain rfl := captured.1.2
        refine ⟨p', .ref p', stand_of cover hp hr hty (by rw [proj]; rfl), at_, fun y my => each y ?_, fun _ path =>
          (leads path).trans (selected_ks _ _ _)⟩
        rw [List.mem_singleton.1 my]
        exact List.mem_singleton.2 rfl

/-- A target of a root's path alone that leads to a place of the type stated is settled. -/
theorem root_settled (laws : StateLaws σ) {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop}
    {tg : RefTarget} {ver : String} {p q : Place} {baseTy ty : σ.Ty} {parent : Held} (ks : List Place)
    (stand : Stand σ st v tg.root p baseTy parent) (hr : st.rootVer tg.root = some ver) (hv : st.isVer ver = true)
    (hty : st.tyOf ver = some baseTy) (spots : ∀ y ∈ parent.typedPlaces baseTy,
      Placed σ s A y ∧ (Wordlike σ s A y.1 → ReadOnly st tg.root)) (plain : tg.capture = .plain)
    (own : tg.projection = st.projectionOf tg.root) (typed : pathTy σ baseTy tg.path = some ty)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path = some q) :
    Settled σ st v s (Reached σ s A) tg (.ref q ks) ty := by
  obtain ⟨y0, mem0, led⟩ := source_typed laws sel typed
  have placed := placed_led (spots y0 mem0).1 led
  have selfTy : (some ty : Option σ.Ty).any (σ.sameTy ty) = true := laws.same_ty_refl ty
  refine ⟨(targetAt_iff stand.place hr hv hty stand.from_).2 (.inl ⟨plain, by rw [typed]; exact selfTy, sel⟩), ?_, ?_, ?_, ?_,
    ⟨.inr own, nofun, nofun, ?_, nofun, ?_⟩⟩
  · intro x mem
    rw [List.mem_singleton.1 mem]
    exact placed.1
  · intro x mem word
    rw [List.mem_singleton.1 mem] at word
    exact (spots y0 mem0).2 (placed.2 word)
  · intro _ p' v' baseTy' parent' h1 h2 h3 h4 y mem _
    obtain rfl := Option.some.inj (h1.symm.trans stand.place)
    obtain rfl := Option.some.inj (h2.symm.trans hr)
    obtain rfl := Option.some.inj (h3.symm.trans hty)
    obtain rfl := Option.some.inj (h4.symm.trans stand.from_)
    exact placed_same (spots y mem).1
  · intro par way _ _ hc
    rw [plain] at hc
    cases hc
  · intro par way _ _ _ hc
    rw [plain] at hc
    cases hc
  · intro q' ks' eq el r here
    cases eq
    rcases past_known laws stand own (path_selected stand sel) with ⟨bt, typed', each⟩ | none_
    · have here' := each []
      rw [List.append_nil] at here'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (here'.symm.trans here))
      exact .inl ⟨rfl, Option.some.inj (typed'.symm.trans typed)⟩
    · rw [none_] at here
      cases here

/-! ## Selection among targets that an act changes -/

/-- Where a change of each target keeps whether it is selected, the selected ones after it
are the changed ones selected before. -/
theorem filter_changed {α : Type} {f : α → Option α} {g : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y, f x = some y → g y = g x) → (l.filterMap f).filter g = (l.filter g).filterMap f
  | [], _ => rfl
  | x :: l, h => by
    have ih := filter_changed fun y hy => h y (List.mem_cons_of_mem x hy)
    cases e : f x with
    | none =>
      rw [List.filterMap_cons_none e, ih]
      cases c : g x with
      | true => rw [List.filter_cons_of_pos c, List.filterMap_cons_none e]
      | false => rw [List.filter_cons_of_neg (Bool.eq_false_iff.1 c)]
    | some y =>
      have same := h x List.mem_cons_self y e
      rw [List.filterMap_cons_some e]
      cases c : g x with
      | true => rw [List.filter_cons_of_pos (same.trans c), List.filter_cons_of_pos c, List.filterMap_cons_some e, ih]
      | false =>
        rw [List.filter_cons_of_neg (Bool.eq_false_iff.1 (same.trans c)), List.filter_cons_of_neg (Bool.eq_false_iff.1 c), ih]

/-- What `throughPlace` says of the reference it goes through. -/
theorem through_parts {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath} {p : Place}
    (h : throughPlace σ st v s ref t path = some p) : ∃ g tr ty, contentIn (evalAll σ v st) (st.canon ref) = some g ∧
      st.tyOf (st.canon ref) = some tr ∧ σ.referent tr = some ty ∧
      selectedPlace σ s (contentIndex (evalAll σ v st)) ty g (path.canonical st.canon) = some p := by
  unfold throughPlace at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p1, sel, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨tr, ht, hr⟩ := Option.bind_eq_some_iff.1 hty
  have eq : p1 = p := by
    split at h
    all_goals
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.some.inj h
  rw [eq] at sel
  exact ⟨g, tr, ty, hg, ht, hr, sel⟩

end HeldReferences
end DescribeProof
end Kernel
