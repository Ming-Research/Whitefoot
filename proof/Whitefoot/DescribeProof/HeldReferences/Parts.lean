module

public import Whitefoot.DescribeProof.HeldReferences.Formed

/-!
# A part and a run taken of a settled reference are settled

- `extended_settled`: a longer path from the same place, or from the same element of a run.
- `part_settled`: a path from what a reference to a run, or one a loop's header saved, holds.
- `shorter_settled`: some of the elements of a run.
- `run_settled`: slots of the one place a reference refers to.

Each is of the places steps lead to from those the older reference resolves through
(`Reached`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Writes ReferencesSelect ClauseReads

variable {σ : StateSetting}

theorem below_self {b q : Place} (h : b.covers q = true) : ∀ {x : Place}, q.covers x = true → b = x → b = q := by
  intro x over eq
  subst eq
  exact covers_antisymm h over

theorem run_covers {b : Place} {es ks : List Place} {k : RunBase} {ty : σ.Ty}
    (each : ∀ q ∈ es, b.covers q = true) {y : Place × σ.Ty} (mem : y ∈ (Held.range k es ks).typedPlaces ty) :
    b.covers y.1 = true := each y.1 (places_held mem)

/-- A place that is a word beside the places steps lead to has no elements and no entries. -/
theorem wordType_elements {s : Store} {A : Place → σ.Ty → Prop} {x : Place} {ty el : σ.Ty}
    (at_ : Placed σ s A (x, ty)) (word : Wordlike σ s A x) (source : σ.element ty = some el ∨ σ.entry ty = some el) :
    False := by
  rcases at_ with one | one
  · have off := word x ty ⟨x, ty, one, ledFrom_self s _ _⟩
    rw [covers_self] at off
    cases off
  · exact source.elim (fun h => one.type.whole none _ _ (.slot 0 el h)) fun h => one.type.whole none _ _ (.entry 0 el h)

/-- A path that goes on from the one place a reference refers to, by the same path of the
root or below the same element, is settled. -/
theorem extended_settled (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {s : Store} {A : Place → σ.Ty → Prop} {tg tg' : RefTarget} {q0 q : Place}
    {ks0 : List Place} (ks : List Place) {ty0 ty : σ.Ty} {more : SPath}
    (was : Settled σ st v s A tg (.ref q0 ks0) ty0) (typed : pathTy σ ty0 more = some ty)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v st)) ty0 (.ref q0 ks0) more = some q) (root : tg'.root = tg.root)
    (proj : tg'.projection = tg.projection)
    (longer : (tg.capture = .plain ∧ tg'.capture = .plain ∧ tg'.path = tg.path ++ more) ∨
      ∃ par way, tg.capture = .element par way ∧ tg'.capture = .element par (way ++ more) ∧ tg'.path = tg.path)
    (counts : CountedPath σ st v more) (noLength : tg'.entriesLength = false)
    (lengths : tg'.lengths = tg.lengths) :
    Settled σ st v s (Reached σ s A) tg' (.ref q ks) ty := by
  obtain ⟨p, ver, baseTy, parent, hp, hr, hv, hty, hb, way⟩ := targetAt_open was.at_ was.fixed.noLength
  have stand := stand_of cover hp hr hty hb
  have hp' : v.place tg'.root = some p := by rw [root]; exact hp
  have hr' : st.rootVer tg'.root = some ver := by rw [root]; exact hr
  have hb' : parentIn (evalAll σ v st) (st.projectionOf tg'.root) p = some parent := by rw [root]; exact hb
  have stand' := stand_of cover hp' hr' hty hb'
  have over := selected_covers sel
  have led := ledFrom_walk sel typed laws
  have own : tg.projection = st.projectionOf tg.root := by
    rcases was.fixed.proj with ⟨⟨m, formal⟩, _⟩ | one
    · rcases longer with ⟨cap, _⟩ | ⟨_, _, cap, _⟩ <;> rw [formal] at cap <;> cases cap
    · exact one
  have own' : tg'.projection = st.projectionOf tg'.root := by rw [proj, root, own]
  have placed := placed_led (was.places (q0, ty0) List.mem_cons_self) led
  have words : ∀ x ∈ (Held.ref q ks).typedPlaces ty, Wordlike σ s (Reached σ s A) x.1 → WordTarget st tg' (.ref q ks) := by
    intro x mem word
    rw [List.mem_singleton.1 mem] at word
    refine (was.word (q0, ty0) List.mem_cons_self (placed.2 word)).part root lengths fun other => ?_
    rcases longer with ⟨cap, _⟩ | ⟨_, _, _, cap, _⟩
    · exact absurd cap other
    · rw [cap]
      nofun
  have places : ∀ x ∈ (Held.ref q ks).typedPlaces ty, Placed σ s (Reached σ s A) x := by
    intro x mem
    rw [List.mem_singleton.1 mem]
    exact placed.1
  have selfTy : (some ty : Option σ.Ty).any (σ.sameTy ty) = true := laws.same_ty_refl ty
  have same : ∀ {v' p' baseTy' parent'}, v.place tg'.root = some p' → st.rootVer tg'.root = some v' →
      st.tyOf v' = some baseTy' → parentIn (evalAll σ v st) (st.projectionOf tg'.root) p' = some parent' →
      p' = p ∧ v' = ver ∧ baseTy' = baseTy ∧ parent' = parent := by
    intro v' p' baseTy' parent' h1 h2 h3 h4
    obtain rfl := Option.some.inj (h1.symm.trans hp')
    obtain rfl := Option.some.inj (h2.symm.trans hr')
    obtain rfl := Option.some.inj (h3.symm.trans hty)
    exact ⟨rfl, rfl, rfl, Option.some.inj (h4.symm.trans hb')⟩
  rcases longer with ⟨plain, plain', path⟩ | ⟨par, below, cap, cap', path⟩
  · -- A longer path of the root.
    have way := way
    rcases way with ⟨_, typed0, sel0⟩ | ⟨saved, _⟩ | ⟨_, _, _, _, elem, _⟩
    rotate_left
    · rw [plain] at saved
      cases saved
    · rw [plain] at elem
      cases elem
    have typed0 := sameTy_some laws typed0
    have full : selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg'.path = some q := by
      rw [path]
      exact selected_append laws sel0 typed0 sel
    have fullTy : pathTy σ baseTy tg'.path = some ty := by
      rw [path, RootTypes.pathTy_append, typed0]
      exact typed
    refine ⟨(targetAt_iff hp' hr' hv hty hb' noLength).2 (.inl ⟨plain', by rw [fullTy]; exact selfTy, full⟩), places, words, ?_, ?_,
      ⟨.inr own', nofun, nofun, ?_, nofun, ?_, by rw [path]; exact was.fixed.counted.append counts, noLength⟩⟩
    · intro _ p' v' baseTy' parent' h1 h2 h3 h4 y mem above
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same h1 h2 h3 h4
      obtain ⟨x, one, above⟩ := above
      rw [List.mem_singleton.1 one] at above
      refine placed_same ?_
      by_cases e : tg.path = []
      · rw [e] at sel0 typed0
        rcases stand.kind with ⟨_, ks', rfl⟩ | ⟨_, b, es, ks', _, rfl, _⟩
        · have at0 : p' = q0 := Option.some.inj sel0
          have ty0' : baseTy' = ty0 := Option.some.inj typed0
          rw [List.mem_singleton.1 mem, at0, ty0']
          exact was.places (q0, ty0) List.mem_cons_self
        · simp [selectedPlace] at sel0
      · exact base_placed was stand hr e (path_selected stand sel0) List.mem_cons_self (covers_self _) over mem above
    · intro par way' _ _ hc
      rw [plain'] at hc
      cases hc
    · intro par way' _ _ _ hc
      rw [plain'] at hc
      cases hc
    · intro q' ks' eq el r here
      cases eq
      rcases past_known laws stand' own' (path_selected stand' full) with ⟨bt, typed', each⟩ | none_
      · have here' := each []
        rw [List.append_nil] at here'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (here'.symm.trans here))
        exact .inl ⟨rfl, Option.some.inj (typed'.symm.trans fullTy)⟩
      · rw [none_] at here
        cases here
  · -- A longer path below what the reference was taken of.
    obtain ⟨q1, known, above1⟩ := way_above stand way
    have above1 := above1 q0 List.mem_cons_self
    have known' : pathPlace σ st v s tg' p baseTy parent = some q1 := (pathPlace_alike path).trans known
    rcases way with ⟨plain, _⟩ | ⟨saved, _⟩ | ⟨par', way', sourceTy, g, elem, hrt, hg, typed0, sel0, rest⟩
    · rw [plain] at cap
      cases cap
    · rw [cap] at saved
      cases saved
    rw [cap] at elem
    obtain ⟨rfl, rfl⟩ := Capture.element.inj elem
    have typed0 := sameTy_some laws typed0
    have full := selected_append laws sel0 typed0 sel
    have fullTy : pathTy σ sourceTy (below ++ more) = some ty := by
      rw [RootTypes.pathTy_append, typed0]
      exact typed
    have apart : ∀ b es ks', g = .range b es ks' → placesApart es = true := by
      intro b es ks' eq
      subst eq
      exact was.fixed.source par below b es ks' cap hg
    refine ⟨(targetAt_iff hp' hr' hv hty hb' noLength).2 (.inr (.inr ⟨par, below ++ more, sourceTy, g, cap', hrt, hg,
      by rw [fullTy]; exact selfTy, full, ?_⟩)), places, words, ?_, ?_, ⟨.inr own', nofun, nofun, ?_, nofun, ?_, by rw [path]; exact was.fixed.counted, noLength⟩⟩
    · rcases rest with ⟨b, es, ks', eq, run, ne⟩ | ⟨q', ks', eq, ⟨q2, known2, over2⟩, inside⟩
      · refine .inl ⟨b, es, ks', eq, runThere_alike root path (fun x h => by rw [cap']; exact h) run, fun e => ne ?_⟩
        obtain ⟨y, mem, above⟩ := source_covers sel0
        subst eq
        exact below_self (covers_through (run_covers (fun x h => (run.each x h).1) mem) above) over e
      · exact .inr ⟨q', ks', eq, ⟨q2, (pathPlace_alike path).trans known2, over2⟩, (inside_alike root).2 inside⟩
    · intro ne p' v' baseTy' parent' h1 h2 h3 h4 y mem above
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same h1 h2 h3 h4
      obtain ⟨x, one, above⟩ := above
      rw [List.mem_singleton.1 one] at above
      rw [path] at ne
      exact placed_same (base_placed was stand hr ne known List.mem_cons_self above1 (covers_through above1 over) mem above)
    · intro par' way' sourceTy' g' hc hrt' hg' y mem above
      rw [cap'] at hc
      obtain ⟨rfl, rfl⟩ := Capture.element.inj hc
      obtain rfl := Option.some.inj (hrt'.symm.trans hrt)
      obtain rfl := Option.some.inj (hg'.symm.trans hg)
      obtain ⟨x, one, above⟩ := above
      rw [List.mem_singleton.1 one] at above
      exact placed_same (was.source par below sourceTy' g' cap hrt hg y mem
        ⟨q0, List.mem_cons_self, source_above sel0 over apart mem above⟩)
    · intro par' way' b es ks' hc hg'
      rw [cap'] at hc
      obtain ⟨rfl, rfl⟩ := Capture.element.inj hc
      exact was.fixed.source par below b es ks' cap hg'
    · intro q' ks' eq el r here
      cases eq
      exact past_led laws stand' own' known' above1
        (fun el r here => was.fixed.sunk q0 ks0 rfl el r ((past_alike root path proj q0).symm.trans here)) led el r here

/-- A path from what a reference to a run, or one a loop's header saved, holds is
settled, and is of an element of that run. -/
theorem part_settled (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {s : Store} {A : Place → σ.Ty → Prop} {tg tg' : RefTarget} {h : Held} {q : Place}
    (ks : List Place) {ty0 ty : σ.Ty} {more : SPath} {ref : String} (was : Settled σ st v s A tg h ty0)
    (typed : pathTy σ ty0 more = some ty)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v st)) ty0 h more = some q)
    (hrt : (st.tyOf ref).bind σ.referent = some ty0) (hg : contentIn (evalAll σ v st) ref = some h)
    (plain : tg.capture ≠ .plain) (elem : ∀ par way, tg.capture ≠ .element par way) (root : tg'.root = tg.root)
    (path : tg'.path = tg.path) (cap : tg'.capture = .element ref more)
    (proj : tg'.projection = st.projectionOf tg.root) (noLength : tg'.entriesLength = false)
    (lengths : tg'.lengths = tg.lengths) :
    Settled σ st v s (Reached σ s A) tg' (.ref q ks) ty := by
  obtain ⟨p, ver, baseTy, parent, hp, hr, hv, hty, hb, way⟩ := targetAt_open was.at_ was.fixed.noLength
  have stand := stand_of cover hp hr hty hb
  have hp' : v.place tg'.root = some p := by rw [root]; exact hp
  have hr' : st.rootVer tg'.root = some ver := by rw [root]; exact hr
  have hb' : parentIn (evalAll σ v st) (st.projectionOf tg'.root) p = some parent := by rw [root]; exact hb
  have stand' := stand_of cover hp' hr' hty hb'
  have own' : tg'.projection = st.projectionOf tg'.root := by rw [proj, root]
  have selfTy : (some ty : Option σ.Ty).any (σ.sameTy ty) = true := laws.same_ty_refl ty
  obtain ⟨y0, mem0, led⟩ := source_typed laws sel typed
  have placed := placed_led (was.places y0 mem0) led
  obtain ⟨q1, known, above1⟩ := way_above stand way
  have known' : pathPlace σ st v s tg' p baseTy parent = some q1 := (pathPlace_alike path).trans known
  -- What the reference holds is above the part.
  have anchor : ∃ z ∈ anchors h, z.covers q = true := by
    cases h with
    | owned _ => cases mem0
    | ref q0 ks0 => exact ⟨q0, List.mem_cons_self, selected_covers sel⟩
    | range b es ks0 =>
      exact ⟨b.toPlace, List.mem_cons_self,
        covers_through (run_covers (fun x h => (way.2.each x h).1) mem0) (ledFrom_covers led)⟩
  obtain ⟨z, isAnchor, overZ⟩ := anchor
  have over1 := above1 z isAnchor
  refine ⟨(targetAt_iff hp' hr' hv hty hb' noLength).2 (.inr (.inr ⟨ref, more, ty0, h, cap, hrt, hg, by rw [typed]; exact selfTy,
    sel, ?_⟩)), ?_, ?_, ?_, ?_, ⟨.inr own', nofun, nofun, ?_, nofun, ?_, by rw [path]; exact was.fixed.counted, noLength⟩⟩
  · cases h with
    | owned _ => exact way.elim
    | range b es ks0 =>
      refine .inl ⟨b, es, ks0, rfl, runThere_alike root path (fun x h => by rw [cap]; exact h) way.2, fun e => ?_⟩
      have over := run_covers (fun x h => (way.2.each x h).1) mem0
      exact was.fixed.proper b es ks0 rfl y0.1 (places_held mem0) (below_self over (ledFrom_covers led) e)
    | ref q0 ks0 =>
      rcases way with ⟨one, _⟩ | ⟨_, _, ⟨q2, known2, over2⟩, inside⟩ | ⟨_, _, _, _, one, _⟩
      · exact absurd one plain
      · exact .inr ⟨q0, ks0, rfl, ⟨q2, (pathPlace_alike path).trans known2, over2⟩, (inside_alike root).2 inside⟩
      · exact absurd one (elem _ _)
  · intro x mem
    rw [List.mem_singleton.1 mem]
    exact placed.1
  · intro x mem word
    rw [List.mem_singleton.1 mem] at word
    exact (was.word y0 mem0 (placed.2 word)).part root lengths fun _ => by rw [cap]; nofun
  · intro ne p' v' baseTy' parent' h1 h2 h3 h4 y mem above
    obtain rfl := Option.some.inj (h1.symm.trans hp')
    obtain rfl := Option.some.inj (h2.symm.trans hr')
    obtain rfl := Option.some.inj (h3.symm.trans hty)
    obtain rfl := Option.some.inj (h4.symm.trans hb')
    obtain ⟨x, one, above⟩ := above
    rw [List.mem_singleton.1 one] at above
    rw [path] at ne
    exact placed_same (base_placed was stand hr ne known isAnchor over1 (covers_through over1 overZ) mem above)
  · intro par' way' sourceTy' g' hc hrt' hg' y mem _
    rw [cap] at hc
    obtain ⟨rfl, rfl⟩ := Capture.element.inj hc
    obtain rfl := Option.some.inj (hrt'.symm.trans hrt)
    obtain rfl := Option.some.inj (hg'.symm.trans hg)
    exact placed_same (was.places y mem)
  · intro par' way' b es ks' hc hg'
    rw [cap] at hc
    obtain ⟨rfl, rfl⟩ := Capture.element.inj hc
    exact was.fixed.apart b es ks' (Option.some.inj (hg.symm.trans hg'))
  · intro q' ks' eq el r here
    cases eq
    rcases was.fixed.proj with ⟨_, empty, some_⟩ | own
    · -- The run a parameter was passed: no path from it itself names a place.
      rcases past_known laws stand' own' known' with ⟨bt, _, each⟩ | none_
      · exfalso
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 some_
        have := each []
        unfold pastAt RefTarget.past RefTarget.start at this
        rw [proj, hc, path, empty] at this
        cases content : (some c : Option String).bind (contentIn (evalAll σ v st)) with
        | none => rw [content] at this; cases this
        | some g => rw [content] at this; cases g <;> cases this
      · rw [none_] at here
        cases here
    · have alike := past_alike (σ := σ) (st := st) (v := v) root path (proj.trans own.symm)
      cases h with
      | owned _ => cases mem0
      | ref q0 ks0 =>
        rw [List.mem_singleton.1 mem0] at led
        exact past_led laws stand' own' known' (above1 q0 List.mem_cons_self)
          (fun el r here => was.fixed.sunk q0 ks0 rfl el r ((alike q0).symm.trans here)) led el r here
      | range b es ks0 =>
        have inB := (way.2.each y0.1 (places_held mem0)).1
        exact past_led laws stand' own' known' (covers_through (above1 b.toPlace List.mem_cons_self) inB)
          (fun el r here => .inr (was.fixed.slots b es ks0 rfl y0.1 (places_held mem0) el r ((alike y0.1).symm.trans here)))
          led el r here

/-- Some of the elements of a run are settled as the run is. -/
theorem shorter_settled {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {tg tg' : RefTarget} {b : RunBase}
    {es es' ks0 : List Place} (ks : List Place) {ty : σ.Ty} {mode : RangeMode} {lo hi ref : String}
    {child : RunBase} {offset : Nat} (baseEq : child = b.advance offset)
    (was : Settled σ st v s A tg (.range b es' ks0) ty) (some_ : es.Sublist es') (apart : placesApart es = true)
    (root : tg'.root = tg.root) (path : tg'.path = tg.path) (cap : tg'.capture = .interval mode lo hi (some ref))
    (proj : tg'.projection = st.projectionOf tg.root) (noLength : tg'.entriesLength = false) :
    Settled σ st v s (Reached σ s A) tg' (.range child es ks) ty := by
  subst child
  obtain ⟨p, ver, baseTy, parent, hp, hr, hv, hty, hb, way⟩ := targetAt_open was.at_ was.fixed.noLength
  have hp' : v.place tg'.root = some p := by rw [root]; exact hp
  have hr' : st.rootVer tg'.root = some ver := by rw [root]; exact hr
  have hb' : parentIn (evalAll σ v st) (st.projectionOf tg'.root) p = some parent := by rw [root]; exact hb
  have mem_ : ∀ x ∈ (Held.range (b.advance offset) es ks).typedPlaces ty, x ∈ (Held.range b es' ks0).typedPlaces ty := by
    intro x mem
    obtain ⟨el, one, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, among, eq⟩ := List.mem_map.1 mem
    exact List.mem_flatMap.2 ⟨el, one, List.mem_map.2 ⟨e, some_.subset among, eq⟩⟩
  have run := runThere_alike (t' := tg') root path (fun x h => by rw [cap]; exact h) way.2
  have more : ∀ x tx, A x tx → Reached σ s A x tx := fun _ _ one => reached_mem one
  refine ⟨(targetAt_iff hp' hr' hv hty hb' noLength).2 ⟨by rw [cap]; rfl, some_.nodup run.nodup, run.element, run.leads, run.array,
    fun x mem => run.each x (some_.subset mem)⟩, fun x mem => placed_same (was.places x (mem_ x mem)), ?_, ?_, ?_,
    ⟨.inr (by rw [proj, root]), ?_, ?_, ?_, ?_, nofun, by rw [path]; exact was.fixed.counted, noLength⟩⟩
  · intro x mem word
    rcases was.word x (mem_ x mem) ((placed_led (was.places x (mem_ x mem)) (ledFrom_self s x.1 x.2)).2 word) with
      only | ⟨_, _, _, _, one⟩
    · exact .inl (by rw [root]; exact only)
    · cases one
  · intro ne p' v' baseTy' parent' h1 h2 h3 h4 y mem above
    rw [path] at ne
    rw [root] at h1 h2 h4
    exact placed_same (was.base ne p' v' baseTy' parent' h1 h2 h3 h4 y mem above)
  · intro par' way' _ _ hc
    rw [cap] at hc
    cases hc
  · intro b' es0 ks' eq e mem
    cases eq
    exact was.fixed.proper b es' ks0 rfl e (some_.subset mem)
  · intro b' es0 ks' eq
    cases eq
    exact apart
  · intro par' way' _ _ _ hc
    rw [cap] at hc
    cases hc
  · intro b' es0 ks' eq e mem el r here
    cases eq
    rcases was.fixed.proj with ⟨_, empty, isSome⟩ | own
    · exfalso
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 isSome
      unfold pastAt RefTarget.past RefTarget.start at here
      rw [proj, hc, path, empty] at here
      cases content : (some c : Option String).bind (contentIn (evalAll σ v st)) with
      | none => rw [content] at here; cases here
      | some g => rw [content] at here; cases g <;> cases here
    · exact was.fixed.slots b es' ks0 rfl e (some_.subset mem) el r
        ((past_alike root path (proj.trans own.symm) e).symm.trans here)

/-- A run of slots or map entries of the one place a reference refers to is settled. -/
theorem slots_settled (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {s : Store} {A : Place → σ.Ty → Prop} {tg tg' : RefTarget} {b : RunBase}
    {es ks0 : List Place} (ks : List Place) {ty0 ty el : σ.Ty} (was : Settled σ st v s A tg (.ref b.toPlace ks0) ty0)
    (source : σ.element ty0 = some el ∨ σ.entry ty0 = some el) (elem : σ.element ty = some el)
    (slots : ∀ e ∈ es, ∃ k, e = b.toPlace.below (σ.toRelSetting.slotPath ty0 k)) (apart : placesApart es = true)
    (there : (ownedAt s b.toPlace).isSome = true) (root : tg'.root = tg.root) (path : tg'.path = tg.path)
    (isRun : tg'.capture.isRun = true) (notPart : ∀ par way, tg'.capture ≠ .element par way)
    (leads : (∀ q x, q.covers x = true → tg'.capture.leadsTo q x = true) ∨
      (tg.capture = .plain ∧ ∀ q, tg'.capture.leadsTo q q = true))
    (proj : tg'.projection = st.projectionOf tg.root) (noLength : tg'.entriesLength = false) :
    Settled σ st v s (Reached σ s A) tg' (.range b es ks) ty := by
  obtain ⟨p, ver, baseTy, parent, hp, hr, hv, hty, hb, way⟩ := targetAt_open was.at_ was.fixed.noLength
  have stand := stand_of cover hp hr hty hb
  have hp' : v.place tg'.root = some p := by rw [root]; exact hp
  have hr' : st.rootVer tg'.root = some ver := by rw [root]; exact hr
  have hb' : parentIn (evalAll σ v st) (st.projectionOf tg'.root) p = some parent := by rw [root]; exact hb
  have stand' := stand_of cover hp' hr' hty hb'
  have own' : tg'.projection = st.projectionOf tg'.root := by rw [proj, root]
  have over : ∀ e ∈ es, b.toPlace.covers e = true := by
    intro e mem
    obtain ⟨k, rfl⟩ := slots e mem
    exact covers_iff.2 ⟨rfl, List.prefix_append _ _⟩
  have led : ∀ e ∈ es, LedFrom σ s b.toPlace ty0 e el := by
    intro e mem
    obtain ⟨k, rfl⟩ := slots e mem
    refine ⟨_, rfl, ?_⟩
    have step : TypeStep σ (tagsAt s b.toPlace []) ty0 (σ.toRelSetting.slotPath ty0 k) el :=
      source.elim (.slot k el) (.entry k el)
    have one := TypeLeads.cons (tags := tagsAt s b.toPlace) (σ.toRelSetting.slotPath ty0 k) [] el el step
      (.nil _ _)
    rw [List.append_nil] at one
    exact one
  have first := was.places (b.toPlace, ty0) List.mem_cons_self
  have typedPlaces : ∀ x ∈ (Held.range b es ks).typedPlaces ty, x.1 ∈ es ∧ x.2 = el := by
    intro x mem
    obtain ⟨el', one, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, among, eq⟩ := List.mem_map.1 mem
    rw [elem] at one
    rw [← eq]
    exact ⟨among, List.mem_singleton.1 one⟩
  obtain ⟨q1, known, above1⟩ := way_above stand way
  have above1 := above1 b.toPlace List.mem_cons_self
  have known' : pathPlace σ st v s tg' p baseTy parent = some q1 := (pathPlace_alike path).trans known
  have run : RunThere σ st v s tg' p baseTy parent b.toPlace es ty := by
    refine ⟨placesApart_nodup apart, by rw [elem]; rfl, ?_, .inr there, fun e mem =>
      ⟨over e mem, (inside_alike root).2 (inside_below stand (way_inside stand way) (over e mem))⟩⟩
    rcases leads with one | ⟨plain, self⟩
    · exact ⟨q1, known', one q1 _ above1⟩
    · rcases way with ⟨_, _, sel⟩ | ⟨saved, _⟩ | ⟨_, _, _, _, one, _⟩
      · exact ⟨_, (pathPlace_alike path).trans (path_selected stand sel), self _⟩
      · rw [plain] at saved
        cases saved
      · rw [plain] at one
        cases one
  have own : tg.projection = st.projectionOf tg.root := by
    rcases was.fixed.proj with ⟨⟨m, formal⟩, _⟩ | one
    · rcases way with ⟨one, _⟩ | ⟨one, _⟩ | ⟨_, _, _, _, one, _⟩ <;> rw [formal] at one <;> cases one
    · exact one
  refine ⟨(targetAt_iff hp' hr' hv hty hb' noLength).2 ⟨isRun, run⟩, ?_, ?_, ?_, ?_, ⟨.inr own', ?_, ?_, ?_, ?_, nofun, by rw [path]; exact was.fixed.counted, noLength⟩⟩
  · intro x mem
    obtain ⟨among, eq⟩ := typedPlaces x mem
    have one := (placed_led first (led x.1 among)).1
    rw [← eq] at one
    exact one
  · intro x mem word
    have beside := (placed_led first (led x.1 (typedPlaces x mem).1)).2 word
    rcases was.word (b.toPlace, ty0) List.mem_cons_self beside with only | _
    · exact .inl (by rw [root]; exact only)
    · exact (wordType_elements first beside source).elim
  · intro ne p' v' baseTy' parent' h1 h2 h3 h4 y mem above
    rw [path] at ne
    rw [root] at h1 h2 h4
    exact placed_same (was.base ne p' v' baseTy' parent' h1 h2 h3 h4 y mem above)
  · intro par' way' _ _ hc
    exact absurd hc (notPart _ _)
  · intro b' es0 ks' eq e mem same
    cases eq
    obtain ⟨k, rfl⟩ := slots e mem
    have paths := congrArg Place.path same
    have nil : σ.toRelSetting.slotPath ty0 k = [] := by simpa [Place.below] using paths
    simp [RelSetting.slotPath] at nil
  · intro b' es0 ks' eq
    cases eq
    exact apart
  · intro par' way' _ _ _ hc
    exact absurd hc (notPart _ _)
  · intro b' es0 ks' eq e mem el' r here
    cases eq
    have sunk := past_led laws stand' own' known' above1 (fun el r here => was.fixed.sunk b.toPlace ks0 rfl el r
      ((past_alike root path (proj.trans own.symm) b.toPlace).symm.trans here)) (led e mem) el' r here
    rcases sunk with ⟨rfl, _⟩ | one
    · -- The slot is not the place the path names.
      exfalso
      rcases past_known laws stand' own' known' with ⟨bt, _, each⟩ | none_
      · obtain ⟨r0, eq0⟩ := covers_split above1
        obtain ⟨k, rfl⟩ := slots e mem
        have eq1 : b.toPlace.below (σ.toRelSetting.slotPath ty0 k) =
            ⟨q1.root, q1.path ++ (r0 ++ σ.toRelSetting.slotPath ty0 k)⟩ := by
          rw [eq0]
          simp [Place.below]
        rw [eq1, each] at here
        have nil := (Prod.mk.inj (Option.some.inj here)).2
        simp [RelSetting.slotPath] at nil
      · rw [none_] at here
        cases here
    · exact one

/-- A run of slots of the one place a reference refers to is settled. -/
theorem run_settled (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {s : Store} {A : Place → σ.Ty → Prop} {tg tg' : RefTarget} {b : RunBase}
    {es ks0 : List Place} (ks : List Place) {ty0 ty el : σ.Ty} (was : Settled σ st v s A tg (.ref b.toPlace ks0) ty0)
    (elem0 : σ.element ty0 = some el) (elem : σ.element ty = some el)
    (slots : ∀ e ∈ es, ∃ k, e = b.toPlace.below (σ.toRelSetting.slotPath ty0 k)) (apart : placesApart es = true)
    (there : (ownedAt s b.toPlace).isSome = true) (root : tg'.root = tg.root) (path : tg'.path = tg.path)
    (isRun : tg'.capture.isRun = true) (notPart : ∀ par way, tg'.capture ≠ .element par way)
    (leads : (∀ q x, q.covers x = true → tg'.capture.leadsTo q x = true) ∨
      (tg.capture = .plain ∧ ∀ q, tg'.capture.leadsTo q q = true))
    (proj : tg'.projection = st.projectionOf tg.root) (noLength : tg'.entriesLength = false) :
    Settled σ st v s (Reached σ s A) tg' (.range b es ks) ty :=
  slots_settled laws cover ks was (.inl elem0) elem slots apart there root path isRun notPart leads proj noLength

/-- The key set fixes both the order of the entry places and the
dependencies of the reference. This includes the empty selection. -/
theorem entries_settled (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} {tg : RefTarget}
    {p q : Place} {ms ss : List Place} {ty0 ty el : σ.Ty}
    (was : Settled σ st v a.store A tg (.ref p ms) ty0)
    (entry : σ.entry ty0 = some el) (elem : σ.element ty = some el)
    (layout : σ.slotsPath ty0 = [Layout.slots])
    (keys : Prelude.KeySet) (apart : placesApart (keys.keys.map p.entry) = true)
    (there : (ownedAt a.store p).isSome = true) (ver map set : String) :
    Settled σ st v a.store (Reached σ a.store A)
      { tg with ver, capture := .entries map set, projection := st.projectionOf tg.root }
      (.range p.keyedBase (keys.keys.map p.entry) (ms ++ ss ++ [q])) ty := by
  refine slots_settled laws cover _ was (.inr entry) elem ?_ apart there rfl rfl rfl
    (fun _ _ => nofun) (.inl fun _ _ h => h) rfl was.fixed.noLength
  intro e mem
  obtain ⟨key, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨Sparse.index key, by simp only [Place.keyedBase, Place.entry, RelSetting.slotPath, layout, List.cons_append,
    List.nil_append]⟩

end HeldReferences
end DescribeProof
end Kernel
