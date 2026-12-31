module

public import Whitefoot.DescribeProof.HeldReferences.Targets
public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
public import Whitefoot.OwnProofs.Overlap

/-!
# A path's steps in two values (#2136)

The steps of a path find one place in two values of a type where the values above
that place have the same tags and numbers of parts, and each slot above or at the
place is still the one its offset selects (`walk_same`). A call may write many
places, so the values before and after it differ in more than one write
(`ReferencesSelect.walk_put` compares the values around one).
-/

@[expose] public section


namespace Kernel
namespace WaysKept

open StateProof StateProof.Writes
open DescribeProof.ReferencesSelect (room walk_cons tagsIn_below typeStep_of_part)

variable {σ : StateSetting}

/-- The tag and the number of parts of the value at a path. -/
def headIn (a : Owned) (u : Path) : Option (Option Nat × Nat) := (a.at? u).map fun w => (w.tag?, w.partCount)

/-- Each value strictly above `r` has the same tag and number of parts in `b` as in `a`. -/
def HeadsAbove (a b : Owned) (r : Path) : Prop := ∀ u, u <+: r → u ≠ r → headIn b u = headIn a u

/-- At a step with an element type, an offset reaching a slot above or at `r` in `a` reaches the same slot in `b`. -/
def SlotsAbove (σ : StateSetting) (ty : σ.Ty) (a b : Owned) (r : Path) : Prop :=
  ∀ (u : Path) (el : σ.Ty) (c d : Owned) (z : Int) (k : Nat), TypeLeads σ (tagsIn a) ty u el → a.at? u = some c →
    b.at? u = some d → (σ.element el).isSome = true → σ.slot el c z = some k → (u ++ σ.toRelSetting.slotPath el k) <+: r → σ.slot el d z = some k

theorem headIn_some {a b : Owned} {u : Path} {c : Owned} (same : headIn b u = headIn a u) (here : a.at? u = some c) :
    ∃ d, b.at? u = some d ∧ d.tag? = c.tag? ∧ d.partCount = c.partCount := by
  unfold headIn at same
  rw [here, Option.map_some] at same
  obtain ⟨d, at_, eq⟩ := Option.map_eq_some_iff.1 same
  injection eq with tag count
  exact ⟨d, at_, tag, count⟩

theorem prefix_ne {t : Path} (ne : t ≠ []) : t.dropLast ≠ t := fun eq => by
  have len := congrArg List.length eq
  have pos : 0 < t.length := List.length_pos_iff.2 ne
  rw [List.length_dropLast] at len
  omega

theorem room_same {a b : Owned} {r : Path} (ne : r ≠ []) (heads : HeadsAbove a b r) (h : room a r = true) :
    room b r = true := by
  have same := heads _ (List.dropLast_prefix r) (prefix_ne ne)
  unfold room at h ⊢
  cases here : a.at? r.dropLast with
  | none => rw [here] at h; cases h
  | some c =>
    obtain ⟨d, there, _, count⟩ := headIn_some same here
    rw [here] at h
    rw [there]
    show decide _ = true
    rw [count]
    exact h

theorem room_below {a c : Owned} {t r : Path} (here : a.at? t = some c) (ne : r ≠ []) : room a (t ++ r) = room c r := by
  unfold room
  rw [List.dropLast_append_of_ne_nil ne, rel_at?_append, here, Option.bind_some, List.getLast?_append]
  cases last : r.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 last) ne
  | some x => rfl

theorem headIn_below {a c : Owned} {t : Path} (here : a.at? t = some c) (u : Path) : headIn a (t ++ u) = headIn c u := by
  unfold headIn
  rw [rel_at?_append, here, Option.bind_some]

theorem heads_below {a b c d : Owned} {t r : Path} (heads : HeadsAbove a b (t ++ r)) (here : a.at? t = some c)
    (there : b.at? t = some d) : HeadsAbove c d r := fun u pre ne => by
  rw [← headIn_below here, ← headIn_below there]
  exact heads (t ++ u) ((List.prefix_append_right_inj t).2 pre) fun eq => ne (List.append_cancel_left eq)

theorem slots_below {a b c d : Owned} {ty el : σ.Ty} {t r : Path} (slots : SlotsAbove σ ty a b (t ++ r))
    (step : TypeStep σ (tagsIn a []) ty t el) (here : a.at? t = some c) (there : b.at? t = some d) :
    SlotsAbove σ el c d r := fun u el' c' d' z k leads at1 at2 element slot pre => by
  refine slots (t ++ u) el' c' d' z k (.cons t u el el' step (by rw [tagsIn_below here]; exact leads)) ?_ ?_ element slot ?_
  · rw [rel_at?_append, here, Option.bind_some]
    exact at1
  · rw [rel_at?_append, there, Option.bind_some]
    exact at2
  · rw [List.append_assoc]
    exact (List.prefix_append_right_inj t).2 pre

/-- The steps of a path reach the same part of two values whose heads and selected
slots are the same above it, where the later value has room for that part. -/
theorem walk_same {idx : String → Option Int} : ∀ (p : SPath) (a b : Owned) (ty tp : σ.Ty) (r : Path),
    HeadsAbove a b r → SlotsAbove σ ty a b r → ((a.at? r).isSome = true → (b.at? r).isSome = true ∨ room a r = true) →
      walkPath σ idx a ty p = some (r, tp) → walkPath σ idx b ty p = some (r, tp)
  | [], _, _, _, _, _, _, _, _, h => by
    simp only [walkPath] at h ⊢
    exact h
  | s :: p, a, b, ty, tp, r, heads, slots, last, h => by
    have rne : r ≠ [] := walk_ne_nil (List.cons_ne_nil _ _) h
    obtain ⟨o, t, el, step, part, way⟩ := walk_uncons h
    have tne := part_ne_nil part
    have pre : t <+: r := by
      rcases way with ⟨_, v, _, _, rfl⟩ | ⟨_, rfl, _⟩
      · exact List.prefix_append t v
      · exact List.prefix_refl _
    obtain ⟨b0, hb0, tag, _⟩ := headIn_some (heads [] List.nil_prefix rne.symm) (at_nil a)
    obtain rfl : b = b0 := Option.some.inj ((at_nil b).symm.trans hb0)
    have part' : ObservationStep.part σ b ty o = some (t, el) := by
      rw [← part]
      cases o with
      | payload vn f => simp only [ObservationStep.part, tag]
      | index z =>
        cases he : σ.element ty with
        | none => simp only [ObservationStep.part, he]
        | some e =>
          cases hs : σ.slot ty a z with
          | none => simp [ObservationStep.part, he, hs] at part
          | some k =>
            have eq : σ.toRelSetting.slotPath ty k = t := by
              simp only [ObservationStep.part, he, hs, Option.some.injEq, Prod.mk.injEq] at part
              exact part.1
            have hs' := slots [] ty a b z k (.nil _ _) (at_nil a) (at_nil b)
              (by rw [he]; rfl) hs (by rw [List.nil_append, eq]; exact pre)
            simp only [ObservationStep.part, he, hs, hs']
      | _ => rfl
    rw [walk_cons, step, Option.bind_some, part, Option.bind_some] at h
    rw [walk_cons, step, Option.bind_some, part', Option.bind_some]
    dsimp only at h ⊢
    cases p with
    | nil =>
      have eq : r = t ∧ tp = el := by
        rcases way with ⟨c, v, _, walk, hr⟩ | ⟨_, hr, ht⟩
        · simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
          rw [← walk.1, List.append_nil] at hr
          exact ⟨hr, walk.2.symm⟩
        · exact ⟨hr, ht⟩
      obtain ⟨rfl, rfl⟩ := eq
      cases there : b.at? r with
      | some d => simp only [walkPath, Option.map_some, List.append_nil]
      | none =>
        have space : room a r = true := by
          cases here : a.at? r with
          | none =>
            rw [here] at h
            dsimp only at h
            split at h
            · next c => exact (Bool.and_eq_true_iff.1 c).2
            · cases h
          | some c =>
            rcases last (by rw [here]; rfl) with no | yes
            · rw [there] at no
              cases no
            · exact yes
        dsimp only
        have ok : (([] : SPath).isEmpty && room b r) = true := Bool.and_eq_true_iff.2 ⟨rfl, room_same rne heads space⟩
        rw [ite_eq_left ok]
    | cons s' p' =>
      rcases way with ⟨c, v, here, walk, rfl⟩ | ⟨no, _, _⟩
      · have vne : v ≠ [] := walk_ne_nil (List.cons_ne_nil _ _) walk
        obtain ⟨d, there, _, _⟩ := headIn_some (heads t pre fun eq => vne (by simpa using eq)) here
        have walk' := walk_same (s' :: p') c d el tp v (heads_below heads here there)
          (slots_below slots (typeStep_of_part part) here there) (fun held => by
            have := last (by rw [rel_at?_append, here, Option.bind_some]; exact held)
            rwa [rel_at?_append, there, Option.bind_some, room_below here vne] at this) walk
        rw [there]
        exact congrArg (Option.map fun x : Path × σ.Ty => (t ++ x.1, x.2)) walk'
      · cases no

/-! ## The place a path selects in two stores -/

/-- The point at which the walk starts. An index on a captured range
first selects a physical place in the capture and changes the type to
the element type. That index is no longer part of the walk. -/
inductive WalkStart (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty) :
    Held → SPath → Place → σ.Ty → SPath → Prop
  | ref (p : Place) (ks : List Place) (path : SPath) : WalkStart σ idx ty (.ref p ks) path p ty path
  | range (b : RunBase) (es ks : List Place) (i : String) (rest : SPath) (z : Int) (el : σ.Ty) (p : Place) :
      idx i = some z → 0 ≤ z → σ.element ty = some el → es[z.toNat]? = some p →
      WalkStart σ idx ty (.range b es ks) (.index i :: rest) p el rest

/-- A selection made by `targetAt` starts at the named root or at the
source of an element capture. The latter traverses only its suffix. -/
inductive SelectionSource (st : State σ) (v : SValuation) (tg : RefTarget) : σ.Ty → Held → SPath → Prop
  | root (p : Place) (ver : String) (ty : σ.Ty) (parent : Held) :
      v.place tg.root = some p → st.rootVer tg.root = some ver → st.isVer ver = true →
      st.tyOf ver = some ty → parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent →
      SelectionSource st v tg ty parent tg.path
  | element (source : String) (below : SPath) (ty : σ.Ty) (parent : Held) :
      tg.capture = .element source below → (st.tyOf source).bind σ.referent = some ty →
      contentIn (evalAll σ v st) source = some parent → SelectionSource st v tg ty parent below

/-- The starting place, type and remaining path belong to this very
target and valuation. -/
def WalkOrigin (st : State σ) (v : SValuation) (tg : RefTarget) (p : Place) (el : σ.Ty) (path : SPath) : Prop :=
  ∃ baseTy parent full, SelectionSource st v tg baseTy parent full ∧
    WalkStart σ (contentIndex (evalAll σ v st)) baseTy parent full p el path

/-- `selectedPlace` finds the same place in two stores where, in the value the path's
steps start in, they find the same part. -/
theorem selected_same_from {s t : Store} {idx : String → Option Int} {ty : σ.Ty} {h : Held} {path : SPath} {q : Place}
    (found : selectedPlace σ s idx ty h path = some q)
    (same : ∀ (p : Place) (el tp : σ.Ty) (tail : SPath) (w : Owned) (r : Path),
      WalkStart σ idx ty h path p el tail → ownedAt s p = some w →
      walkPath σ idx w el tail = some (r, tp) → q = p.below r → tail ≠ [] →
        ∃ w', ownedAt t p = some w' ∧ walkPath σ idx w' el tail = some (r, tp)) :
    selectedPlace σ t idx ty h path = some q := by
  have under : ∀ (p : Place) (el : σ.Ty) (tail : SPath), WalkStart σ idx ty h path p el tail →
      (if tail.isEmpty then some p else do
        let w ← ownedAt s p
        let (r, _) ← walkPath σ idx w el tail
        return (⟨p.root, p.path ++ r⟩ : Place)) = some q →
      (if tail.isEmpty then some p else do
        let w ← ownedAt t p
        let (r, _) ← walkPath σ idx w el tail
        return (⟨p.root, p.path ++ r⟩ : Place)) = some q := by
    intro p el tail start h
    cases tail with
    | nil => exact h
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨w, here, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨r, tp⟩, walk, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w', there, walk'⟩ := same p el tp (x :: xs) w r start here walk (Option.some.inj h).symm (List.cons_ne_nil _ _)
      simp only [there, walk', Option.bind_eq_bind, Option.bind_some]
      exact h
  unfold selectedPlace at found ⊢
  cases h with
  | owned _ => cases found
  | ref p ks => exact under _ _ _ (.ref p ks path) found
  | range b es ks =>
    cases path with
    | nil => cases found
    | cons x rest =>
      cases x with
      | field _ => cases found
      | payload _ _ => cases found
      | index i =>
        obtain ⟨z, hz, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨u, hu, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨el, he, found⟩ := Option.bind_eq_some_iff.1 found
        simp only [Option.bind_eq_bind, hz, hu, he, Option.bind_some]
        cases hd : derefStep (.range b es ks) (.index z.toNat) with
        | none =>
          rw [hd] at found
          cases found
        | some x =>
          rw [hd] at found
          cases x with
          | inl q' =>
            obtain ⟨e, at_, eq⟩ := Option.map_eq_some_iff.1 hd
            cases eq
            exact under _ _ _ (.range b es ks i rest z el q' hz (of_guard_some hu) he at_) found
          | inr _ => cases found

theorem selected_same {s t : Store} {idx : String → Option Int} {ty : σ.Ty} {h : Held} {path : SPath} {q : Place}
    (found : selectedPlace σ s idx ty h path = some q)
    (same : ∀ (p : Place) (el tp : σ.Ty) (tail : SPath) (w : Owned) (r : Path), ownedAt s p = some w →
      walkPath σ idx w el tail = some (r, tp) → q = p.below r → tail ≠ [] →
        ∃ w', ownedAt t p = some w' ∧ walkPath σ idx w' el tail = some (r, tp)) :
    selectedPlace σ t idx ty h path = some q := by
  exact selected_same_from found fun p el tp tail w r _ => same p el tp tail w r

/-! ## The target a held reference has in two stores -/

/-- The place is at or above one the reference refers to, or at or above the place its
run is taken of. -/
def LiesAlong (h : Held) (q : Place) : Prop :=
  (∃ z ∈ heldPlaces h, q.covers z = true) ∨ ∃ b es ks, h = .range b es ks ∧ q.covers b.toPlace = true

/-- A path through a reference selects a place at or below one it refers to. -/
theorem selected_under {s : Store} {idx : String → Option Int} {ty : σ.Ty} {g : Held} {path : SPath} {q : Place}
    (found : selectedPlace σ s idx ty g path = some q) : ∃ z ∈ heldPlaces g, z.covers q = true := by
  have under : ∀ (p : Place) (el : σ.Ty) (tail : SPath),
      (if tail.isEmpty then some p else do
        let w ← ownedAt s p
        let (r, _) ← walkPath σ idx w el tail
        return (⟨p.root, p.path ++ r⟩ : Place)) = some q → p.covers q = true := by
    intro p el tail h
    split at h
    · cases h
      exact ov_covers_refl _
    · obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨r, tp⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ov_covers_below p r
  unfold selectedPlace at found
  dsimp only at found
  split at found
  · exact ⟨_, List.mem_singleton.2 rfl, under _ _ _ found⟩
  · obtain ⟨z, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨u, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨el, _, found⟩ := Option.bind_eq_some_iff.1 found
    split at found
    · next q' hq =>
      obtain ⟨e, at_, eq⟩ := Option.map_eq_some_iff.1 hq
      cases eq
      exact ⟨_, List.mem_of_getElem? at_, under _ _ _ found⟩
    · cases found
  · cases found

/-- The walk of a range ends at or above the base, even if no
element of the range is held. -/
def AboveAnchor (h : Held) (q : Place) : Prop :=
  ∃ x ∈ DescribeProof.HeldReferences.anchors h, q.covers x = true

theorem AboveAnchor.along {h : Held} {q : Place} (over : AboveAnchor h q) : LiesAlong h q := by
  obtain ⟨x, hx, above⟩ := over
  cases h with
  | owned => cases hx
  | ref => exact .inl ⟨x, hx, above⟩
  | range b es ks =>
    obtain rfl := List.mem_singleton.mp hx
    exact .inr ⟨b, es, ks, rfl, above⟩

/-- A target a held reference has in a store it has in another where each path to a
place at or above those it refers to selects that place too, and where such a place
that holds a value holds one there. -/
theorem target_moves_from {st : State σ} {v : SValuation} {s t : Store} {r : RefTarget} {h : Held} {ty : σ.Ty}
    (selected : ∀ (ty' : σ.Ty) (g : Held) (path : SPath) (q : Place),
      SelectionSource st v r ty' g path → selectedPlace σ s (contentIndex (evalAll σ v st)) ty' g path = some q → AboveAnchor h q →
        selectedPlace σ t (contentIndex (evalAll σ v st)) ty' g path = some q)
    (owned : ∀ b : Place, AboveAnchor h b → (ownedAt s b).isSome = true → (ownedAt t b).isSome = true)
    (noLength : r.entriesLength = false) (at_ : targetAt σ st v s r h ty = true) : targetAt σ st v t r h ty = true := by
  cases hp : v.place r.root with
  | none => simp [targetAt, hp] at at_
  | some p =>
  cases hr : st.rootVer r.root with
  | none => simp [targetAt, hp, hr] at at_
  | some ver =>
  cases hv : st.isVer ver with
  | false => simp [targetAt, hp, hr, hv] at at_
  | true =>
  cases hty : st.tyOf ver with
  | none => simp [targetAt, hp, hr, hv, hty] at at_
  | some baseTy =>
  cases hb : parentIn (evalAll σ v st) (st.projectionOf r.root) p with
  | none => simp [targetAt, hp, hr, hv, hty, hb] at at_
  | some parent =>
  have origin := SelectionSource.root (st := st) (v := v) (tg := r) p ver baseTy parent hp hr hv hty hb
  let known : Store → Option Place := fun S =>
    if r.path.isEmpty then some p else selectedPlace σ S (contentIndex (evalAll σ v st)) baseTy parent r.path
  let versioned : Place → Bool := fun q =>
    ((st.rangeSource r.root "").versionPath (some p) (some parent) q).isSome
  let runAt : Store → Place → List Place → σ.Ty → Bool := fun S b es ty =>
    decide es.Nodup && (σ.element ty).isSome && (known S).any (r.capture.leadsTo · b) &&
      ((r.path.isEmpty && (st.projectionOf r.root).isSome) || (ownedAt S b).isSome) &&
      es.all fun q => b.covers q && versioned q
  have knows : ∀ q0, known s = some q0 → AboveAnchor h q0 → known t = some q0 := by
    intro q0 eq reach
    simp only [known] at eq ⊢
    split at eq
    · next c => rw [ite_eq_left c]; exact eq
    · next c => rw [ite_eq_right c]; exact selected _ _ _ _ origin eq reach
  have any : ∀ f : Place → Bool, (known s).any f = true → (∀ q0, f q0 = true → AboveAnchor h q0) →
      (known t).any f = true := by
    intro f holds reach
    obtain ⟨q0, eq, here⟩ := (Option.any_eq_true _ _).1 holds
    exact (Option.any_eq_true _ _).2 ⟨q0, knows q0 eq (reach q0 here), here⟩
  have runs : ∀ (b : Place) (es : List Place) (ty : σ.Ty), (∀ q0 : Place, q0.covers b = true → AboveAnchor h q0) →
      runAt s b es ty = true → runAt t b es ty = true := by
    intro b es ty reach holds
    simp only [runAt, Bool.and_eq_true] at holds ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := holds
    refine ⟨⟨⟨⟨h1, h2⟩, any _ h3 fun q0 leads => reach q0 (leadsTo_covers leads)⟩, ?_⟩, h5⟩
    rcases Bool.or_eq_true_iff.1 h4 with h6 | h6
    · exact Bool.or_eq_true_iff.2 (.inl h6)
    · exact Bool.or_eq_true_iff.2 (.inr (owned b (reach b (ov_covers_refl b)) h6))
  cases h with
  | owned _ => simp [targetAt, hp, hr, hv, hty, hb] at at_
  | range b es ks =>
    have eq : ∀ S, targetAt σ st v S r (.range b es ks) ty = (r.capture.isRun && runAt S b.toPlace es ty) := by
      intro S
      simp [targetAt, hp, hr, hv, hty, hb, runAt, known, versioned]
    rw [eq, Bool.and_eq_true] at at_ ⊢
    exact ⟨at_.1, runs _ _ _ (fun q0 cover => ⟨b.toPlace, List.mem_cons_self, cover⟩) at_.2⟩
  | ref q ks =>
    have reach : ∀ q0 : Place, q0.covers q = true → AboveAnchor (.ref q ks) q0 :=
      fun q0 cover => ⟨q, List.mem_singleton.2 rfl, cover⟩
    by_cases plain : r.capture = .plain
    · have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty = ((pathTy σ baseTy r.path).any (σ.sameTy ty) &&
          selectedPlace σ S (contentIndex (evalAll σ v st)) baseTy parent r.path == some q) := by
        intro S
        simp [targetAt, hp, hr, hv, hty, hb, plain]
      rw [eq, Bool.and_eq_true, beq_iff_eq] at at_ ⊢
      exact ⟨at_.1, selected _ _ _ _ origin at_.2 (reach q (ov_covers_refl q))⟩
    cases saved : r.capture.isSaved with
    | true =>
      have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty =
          (!r.capture.isRun && (known S).any (·.covers q) && versioned q) := by
        intro S
        simp [targetAt, hp, hr, hv, hty, hb, plain, saved, noLength, known, versioned]
      rw [eq, Bool.and_eq_true, Bool.and_eq_true] at at_ ⊢
      exact ⟨⟨at_.1.1, any _ at_.1.2 reach⟩, at_.2⟩
    | false =>
      cases taken : r.capture with
      | plain => exact absurd taken plain
      | saved _ => rw [taken] at saved; cases saved
      | element source below =>
        cases hs : (st.tyOf source).bind σ.referent with
        | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, Capture.isSaved] at at_
        | some sourceTy =>
        cases hg : contentIn (evalAll σ v st) source with
        | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, Capture.isSaved] at at_
        | some g =>
        cases g with
        | owned _ => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, noLength, Capture.isSaved] at at_
        | ref p' ks' =>
          have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty = ((pathTy σ sourceTy below).any (σ.sameTy ty) &&
              selectedPlace σ S (contentIndex (evalAll σ v st)) sourceTy (.ref p' ks') below == some q &&
              ((known S).any (·.covers p') && versioned p')) := by
            intro S
            simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, noLength, Capture.isSaved, known, versioned]
          rw [eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at at_ ⊢
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := at_
          obtain ⟨z, mem, cover⟩ := selected_under h2
          obtain rfl := List.mem_singleton.1 mem
          exact ⟨⟨h1, selected _ _ _ _ (.element source below sourceTy _ taken hs hg) h2
            (reach q (ov_covers_refl q))⟩,
            any _ h3 (fun q0 above => reach q0 (ov_covers_trans above cover)), h4⟩
        | range b es ks' =>
          have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty = ((pathTy σ sourceTy below).any (σ.sameTy ty) &&
              selectedPlace σ S (contentIndex (evalAll σ v st)) sourceTy (.range b es ks') below == some q &&
              (runAt S b.toPlace es sourceTy && b.toPlace != q)) := by
            intro S
            simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, noLength, Capture.isSaved, runAt, known, versioned]
          rw [eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at at_ ⊢
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := at_
          obtain ⟨z, mem, cover⟩ := selected_under h2
          have holds := h3
          simp only [runAt, Bool.and_eq_true] at holds
          have inside : b.toPlace.covers z = true := by
            have := List.all_eq_true.1 holds.2 z mem
            simp only [Bool.and_eq_true] at this
            exact this.1
          exact ⟨⟨h1, selected _ _ _ _ (.element source below sourceTy _ taken hs hg) h2
            (reach q (ov_covers_refl q))⟩,
            runs _ _ _ (fun q0 above => reach q0 (ov_covers_trans above (ov_covers_trans inside cover))) h3, h4⟩
      | _ => simp [targetAt, hp, hr, hv, hty, hb, taken, Capture.isSaved] at at_

theorem target_moves {st : State σ} {v : SValuation} {s t : Store} {r : RefTarget} {h : Held} {ty : σ.Ty}
    (selected : ∀ (ty' : σ.Ty) (g : Held) (path : SPath) (q : Place),
      selectedPlace σ s (contentIndex (evalAll σ v st)) ty' g path = some q → LiesAlong h q →
        selectedPlace σ t (contentIndex (evalAll σ v st)) ty' g path = some q)
    (owned : ∀ b : Place, LiesAlong h b → (ownedAt s b).isSome = true → (ownedAt t b).isSome = true)
    (noLength : r.entriesLength = false) (at_ : targetAt σ st v s r h ty = true) : targetAt σ st v t r h ty = true := by
  exact target_moves_from (fun baseTy parent path q _ found above =>
    selected baseTy parent path q found above.along) (fun b above => owned b above.along) noLength at_

/-- Whether a target is what a reference holds asks one thing of the type and another of
the store: a target of one type that is so in a second store with some type is so there
with its own. -/
theorem target_retyped {st : State σ} {v : SValuation} {s t : Store} {r : RefTarget} {h : Held} {ty ty' : σ.Ty}
    (at_ : targetAt σ st v s r h ty = true) (now : targetAt σ st v t r h ty' = true) :
    targetAt σ st v t r h ty = true := by
  cases hp : v.place r.root with
  | none => simp [targetAt, hp] at at_
  | some p =>
  cases hr : st.rootVer r.root with
  | none => simp [targetAt, hp, hr] at at_
  | some ver =>
  cases hv : st.isVer ver with
  | false => simp [targetAt, hp, hr, hv] at at_
  | true =>
  cases hty : st.tyOf ver with
  | none => simp [targetAt, hp, hr, hv, hty] at at_
  | some baseTy =>
  cases hb : parentIn (evalAll σ v st) (st.projectionOf r.root) p with
  | none => simp [targetAt, hp, hr, hv, hty, hb] at at_
  | some parent =>
  let known : Store → Option Place := fun S =>
    if r.path.isEmpty then some p else selectedPlace σ S (contentIndex (evalAll σ v st)) baseTy parent r.path
  let versioned : Place → Bool := fun q =>
    ((st.rangeSource r.root "").versionPath (some p) (some parent) q).isSome
  let runAt : Store → Place → List Place → σ.Ty → Bool := fun S b es ty =>
    decide es.Nodup && (σ.element ty).isSome && (known S).any (r.capture.leadsTo · b) &&
      ((r.path.isEmpty && (st.projectionOf r.root).isSome) || (ownedAt S b).isSome) &&
      es.all fun q => b.covers q && versioned q
  cases h with
  | owned _ => simp [targetAt, hp, hr, hv, hty, hb] at at_
  | range b es ks =>
    have eq : ∀ S u, targetAt σ st v S r (.range b es ks) u = (r.capture.isRun && runAt S b.toPlace es u) := by
      intro S u
      simp [targetAt, hp, hr, hv, hty, hb, runAt, known, versioned]
    rw [eq, Bool.and_eq_true] at at_ now ⊢
    refine ⟨now.1, ?_⟩
    obtain ⟨_, was⟩ := at_
    obtain ⟨_, here⟩ := now
    simp only [runAt, Bool.and_eq_true] at was here ⊢
    exact ⟨⟨⟨⟨here.1.1.1.1, was.1.1.1.2⟩, here.1.1.2⟩, here.1.2⟩, here.2⟩
  | ref q ks =>
    by_cases plain : r.capture = .plain
    · have eq : ∀ S u, targetAt σ st v S r (.ref q ks) u = ((pathTy σ baseTy r.path).any (σ.sameTy u) &&
          selectedPlace σ S (contentIndex (evalAll σ v st)) baseTy parent r.path == some q) := by
        intro S u
        simp [targetAt, hp, hr, hv, hty, hb, plain]
      rw [eq, Bool.and_eq_true] at at_ now ⊢
      exact ⟨at_.1, now.2⟩
    cases noLength : r.entriesLength with
    | true =>
      cases saved : r.capture.isSaved with
      | true =>
        simp [targetAt, hp, hr, hv, hty, hb, plain, saved, noLength] at at_ now ⊢
        exact ⟨⟨now.1.1, at_.1.2⟩, now.2⟩
      | false =>
        cases taken : r.capture with
        | plain => exact absurd taken plain
        | saved _ => rw [taken] at saved; cases saved
        | element source below =>
          cases hs : (st.tyOf source).bind σ.referent with
          | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, Capture.isSaved] at at_
          | some sourceTy =>
          cases hg : contentIn (evalAll σ v st) source with
          | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, Capture.isSaved] at at_
          | some g =>
            simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, noLength, Capture.isSaved] at at_ now ⊢
            exact ⟨⟨now.1.1, at_.1.2⟩, now.2⟩
        | _ => simp [targetAt, hp, hr, hv, hty, hb, taken, Capture.isSaved] at at_
    | false =>
    cases saved : r.capture.isSaved with
    | true =>
      have eq : ∀ S u, targetAt σ st v S r (.ref q ks) u =
          (!r.capture.isRun && (known S).any (·.covers q) && versioned q) := by
        intro S u
        simp [targetAt, hp, hr, hv, hty, hb, plain, saved, noLength, known, versioned]
      rw [eq] at now ⊢
      exact now
    | false =>
      cases taken : r.capture with
      | plain => exact absurd taken plain
      | saved _ => rw [taken] at saved; cases saved
      | element source below =>
        cases hs : (st.tyOf source).bind σ.referent with
        | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, Capture.isSaved] at at_
        | some sourceTy =>
        cases hg : contentIn (evalAll σ v st) source with
        | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, Capture.isSaved] at at_
        | some g =>
        cases g with
        | owned _ => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, noLength, Capture.isSaved] at at_
        | ref p' ks' =>
          have eq : ∀ S u, targetAt σ st v S r (.ref q ks) u = ((pathTy σ sourceTy below).any (σ.sameTy u) &&
              selectedPlace σ S (contentIndex (evalAll σ v st)) sourceTy (.ref p' ks') below == some q &&
              ((known S).any (·.covers p') && versioned p')) := by
            intro S u
            simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, noLength, Capture.isSaved, known, versioned]
          rw [eq, Bool.and_eq_true, Bool.and_eq_true] at at_ now ⊢
          exact ⟨⟨at_.1.1, now.1.2⟩, now.2⟩
        | range b es ks' =>
          have eq : ∀ S u, targetAt σ st v S r (.ref q ks) u = ((pathTy σ sourceTy below).any (σ.sameTy u) &&
              selectedPlace σ S (contentIndex (evalAll σ v st)) sourceTy (.range b es ks') below == some q &&
              (runAt S b.toPlace es sourceTy && b.toPlace != q)) := by
            intro S u
            simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, noLength, Capture.isSaved, runAt, known, versioned]
          rw [eq, Bool.and_eq_true, Bool.and_eq_true] at at_ now ⊢
          exact ⟨⟨at_.1.1, now.1.2⟩, now.2⟩
      | _ => simp [targetAt, hp, hr, hv, hty, hb, taken, Capture.isSaved] at at_

end WaysKept
end Kernel
