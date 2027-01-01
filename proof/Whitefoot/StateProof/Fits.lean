module

public import Whitefoot.CoverCheck
public import Whitefoot.StateProof.Selections

/-!
# What a formation captures lies where its target says

A run's formation captures elements of the store, and `RefTarget.fits` says
where the target puts them: along its path in the root's version, at the
offsets of the run's selector. This file proves that what `rangeAt`, `sliceAt`
and `targetAt` establish at an arrival fits, so a reference value keeps its
content at every arrival a state covers. A step of a path is walked in the
content it starts from (`walkPath`), and `RefTarget.past` reads no content: the
part a walk finds has the numbers `afterPath` asks for, a subscript's slot being
its offset in each type a range is formed of (`StateLaws.run_slots`).
-/

@[expose] public section


namespace Kernel.WaysKept.MapPaths

open StateProof

variable {σ : StateSetting} {h : Held} {w : EntriesWord} {p : Place} {parent : Option Held} {ty : Option σ.Ty}

/-- The suffix of a saved scalar fixes its map even without the original view. -/
theorem saved_at (found : EntriesWord.saved σ (some p) parent ty h = some w) :
    w.map = p ∧ w.held = h ∧ (∀ a, parent = some a → ∃ b es ks, a = .range b es ks) := by
  unfold EntriesWord.saved at found
  obtain ⟨_, he, found⟩ := Option.bind_eq_some_iff.1 found
  cases he
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  cases h with
  | owned _ | range _ _ _ => cases found
  | ref q ks =>
    cases parent with
    | some a =>
      obtain ⟨u, view, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
      cases Option.some.inj found
      have both := Bool.and_eq_true_iff.1 (of_guard_some same)
      have pair := Bool.and_eq_true_iff.1 both.1
      refine ⟨eq_of_beq pair.1, eq_of_beq pair.2, ?_⟩
      intro a' eq
      cases Option.some.inj eq
      cases a with
      | range b es keys => exact ⟨b, es, keys, rfl⟩
      | _ => simp [EntriesWord.ofView] at view
    | none =>
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      try dsimp only at found
      split at found
      · obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
        cases Option.some.inj found
        have eq := eq_of_beq (Bool.and_eq_true_iff.1 (of_guard_some same)).2
        exact ⟨rfl, congrArg (fun d => Held.ref d ks) eq.symm, by simp⟩
      · cases found

/-- A selection's own saved word is not at a place inside an entry of the selection. -/
theorem saved_apart {a : Held} (found : EntriesWord.saved σ (some p) (some a) ty h = some w) :
    a.holds w.place = false := by
  unfold EntriesWord.saved at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  cases h with
  | owned _ | range _ _ _ => cases found
  | ref q ks =>
    obtain ⟨u, view, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
    cases Option.some.inj found
    simpa using (Bool.and_eq_true_iff.1 (of_guard_some same)).2

/-- The number read off a place is the one a reference to the place refers to. -/
theorem ofHeld_at (found : EntriesWord.ofHeld h = some w) : w.held = h ∧ w.count < 2 ^ 64 := by
  cases h with
  | owned _ | range _ _ _ => cases found
  | ref q ks =>
    obtain ⟨root, path⟩ := q
    unfold EntriesWord.ofHeld at found
    dsimp only at found
    split at found
    · next n k up shape =>
      split at found
      · next ok =>
        cases Option.some.inj found
        obtain ⟨last, bound⟩ := Bool.and_eq_true_iff.1 ok
        obtain rfl := eq_of_beq last
        have eq : path = up.reverse ++ [Layout.lengths, n] := by
          rw [← List.reverse_reverse path, shape]
          simp
        subst eq
        exact ⟨rfl, of_decide_eq_true bound⟩
      · cases found
    · cases found

theorem ofHeld_held (bound : w.count < 2 ^ 64) : EntriesWord.ofHeld w.held = some w := by
  obtain ⟨⟨root, path⟩, n, ks⟩ := w
  have back : (path ++ [Layout.lengths, n]).reverse = n :: Layout.lengths :: path.reverse := by simp
  have bound : n < 2 ^ 64 := bound
  unfold EntriesWord.ofHeld
  dsimp only [EntriesWord.held, EntriesWord.place, Place.below]
  rw [back]
  dsimp only
  rw [ite_eq_left (by simpa using bound), List.reverse_reverse]

end Kernel.WaysKept.MapPaths

namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-- Where an element of a run has a map, it has the map's numbers. -/
theorem holds_word {parent : Held} {w : EntriesWord} {q : Place} {ks : List Place} (same : w.held = .ref q ks)
    (inside : parent.holds w.map = true) : parent.holds q = true := by
  obtain ⟨_, es, _, rfl, covered⟩ := Held.holds_range inside
  obtain ⟨e, mem, over⟩ := List.any_eq_true.1 covered
  refine List.any_eq_true.2 ⟨e, mem, ?_⟩
  obtain ⟨r, parts⟩ := covers_split over
  have below := covers_append e (r ++ [Layout.lengths, w.count])
  rw [← List.append_assoc] at below
  rw [← (Held.ref.inj same).1]
  unfold EntriesWord.place Place.below
  rw [parts]
  exact below

theorem numberAt_inside {s : Store} {parent : Held} {mapTy : Option σ.Ty} {q m : Place} {ks : List Place}
    (number : numberAt σ s true false parent mapTy (.ref q ks) q m = true) : parent.holds q = true := by
  unfold numberAt at number
  rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 number).2 with own | below
  · cases (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 own).1).2
  · obtain ⟨_, named, ok⟩ := (Option.any_eq_true _ _).1 below
    exact holds_word (WaysKept.MapPaths.ofHeld_at named).1 (Bool.and_eq_true_iff.1 ok).2

/-! ### The part a walk finds follows its path -/

theorem slotUnder_slot : ∀ (l : Path) (k : Nat) (s : Path), (l ++ k :: s)[l.length]? = some k
  | [], _, _ => rfl
  | _ :: l, k, s => slotUnder_slot l k s

theorem drop_slot : ∀ (l : Path) (k : Nat) (s : Path), (l ++ k :: s).drop (l.length + 1) = s
  | [], _, _ => rfl
  | _ :: l, k, s => drop_slot l k s

theorem slotUnder_of (ty : σ.Ty) (k : Nat) (s : Path) : slotUnder σ ty (σ.slotsPath ty ++ k :: s) = some k := by
  have h : (σ.slotsPath ty).isPrefixOf (σ.slotsPath ty ++ k :: s) = true := List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩
  unfold slotUnder
  rw [ite_eq_left h]
  exact slotUnder_slot _ k s

/-- A walked path leads to the type the path gives, and the part it finds
follows the path, whatever lies below. -/
theorem afterPath_walk (hl : StateLaws σ) {idx : String → Option Int} :
    ∀ (path : SPath) (w : Owned) (ty : σ.Ty) (p : Path) (t : σ.Ty), walkPath σ idx w ty path = some (p, t) →
      pathTy σ ty path = some t ∧ ∀ r, afterPath σ idx ty path (p ++ r) = some (t, r)
  | [], _, ty, p, t, h => by
    have h' : some (([] : Path), ty) = some (p, t) := h
    cases h'
    exact ⟨rfl, fun _ => rfl⟩
  | .field f :: rest, w, ty, _, _, h => by
    simp only [walkPath] at h
    cases hf : σ.field ty f with
    | none => rw [hf] at h; cases h
    | some e =>
      obtain ⟨i, el⟩ := e
      rw [hf] at h
      dsimp only at h
      have hty : ∀ s, afterPath σ idx ty (.field f :: rest) (i :: s) = afterPath σ idx el rest s := fun s => by
        simp only [afterPath, hf, ↓reduceIte]
      have hp : pathTy σ ty (.field f :: rest) = pathTy σ el rest := by
        simp only [pathTy, hf, Option.bind_some]
      rw [hp]
      cases ha : w.at? [i] with
      | none =>
        rw [ha] at h
        dsimp only at h
        split at h
        · next hr =>
          have hr' : rest = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 hr).1
          cases h
          rw [hr'] at hty ⊢
          exact ⟨rfl, fun r => hty r⟩
        · cases h
      | some w' =>
        rw [ha] at h
        obtain ⟨⟨q, u⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        cases h2
        obtain ⟨g1, g2⟩ := afterPath_walk hl rest w' el q u h1
        exact ⟨g1, fun r => (hty (q ++ r)).trans (g2 r)⟩
  | .payload vn f :: rest, w, ty, _, _, h => by
    simp only [walkPath] at h
    cases hv : σ.variants ty with
    | none => rw [hv] at h; cases h
    | some vs =>
      cases hf : σ.payloadField ty vn f with
      | none => rw [hv, hf] at h; cases h
      | some e =>
        obtain ⟨i, el⟩ := e
        rw [hv, hf] at h
        dsimp only at h
        have hty : ∀ s, afterPath σ idx ty (.payload vn f :: rest) (i :: s) = afterPath σ idx el rest s := fun s => by
          simp only [afterPath, hf, ↓reduceIte]
        have hp : pathTy σ ty (.payload vn f :: rest) = pathTy σ el rest := by
          simp only [pathTy, hf, Option.bind_some]
        rw [hp]
        split at h
        · cases ha : w.at? [i] with
          | none =>
            rw [ha] at h
            dsimp only at h
            split at h
            · next hr =>
              have hr' : rest = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 hr).1
              cases h
              rw [hr'] at hty ⊢
              exact ⟨rfl, fun r => hty r⟩
            · cases h
          | some w' =>
            rw [ha] at h
            obtain ⟨⟨q, u⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
            cases h2
            obtain ⟨g1, g2⟩ := afterPath_walk hl rest w' el q u h1
            exact ⟨g1, fun r => (hty (q ++ r)).trans (g2 r)⟩
        · cases h
  | .index x :: rest, w, ty, _, _, h => by
    simp only [walkPath] at h
    cases he : σ.element ty with
    | none => rw [he] at h; cases h
    | some el =>
      cases hz : idx x with
      | none => rw [he, hz] at h; cases h
      | some z =>
        rw [he, hz] at h
        dsimp only at h
        cases hk : σ.slot ty w z with
        | none => rw [hk] at h; cases h
        | some k =>
          rw [hk] at h
          dsimp only at h
          have hoff : slotIsOffset σ ty = true → idx x = some (Int.ofNat k) := fun ho => by
            unfold slotIsOffset at ho
            cases hc : σ.rangeCells with
            | none => rw [hc] at ho; cases ho
            | some tc =>
              rw [hc] at ho
              have hkind : tc.rangeKind ty ≠ none := fun hn => by
                have ho' : (tc.rangeKind ty).isSome = true := ho
                rw [hn] at ho'
                cases ho'
              rw [hz, ((hl.run_slots tc ty hc).2 hkind).1 w z k hk]
          have hty : ∀ s, afterPath σ idx ty (.index x :: rest) (σ.toRelSetting.slotPath ty k ++ s) =
              afterPath σ idx el rest s := fun s => by
            have hs : σ.toRelSetting.slotPath ty k ++ s = σ.slotsPath ty ++ k :: s := by
              unfold RelSetting.slotPath
              rw [List.append_assoc]
              rfl
            rw [hs]
            simp only [afterPath, he, slotUnder_of, drop_slot]
            exact ite_eq_left hoff
          have hp : pathTy σ ty (.index x :: rest) = pathTy σ el rest := by
            simp only [pathTy, he, Option.bind_some]
          rw [hp]
          cases ha : w.at? (σ.toRelSetting.slotPath ty k) with
          | none =>
            rw [ha] at h
            dsimp only at h
            split at h
            · next hr =>
              have hr' : rest = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 hr).1
              cases h
              rw [hr'] at hty ⊢
              exact ⟨rfl, fun r => hty r⟩
            · cases h
          | some w' =>
            rw [ha] at h
            obtain ⟨⟨q, u⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
            cases h2
            obtain ⟨g1, g2⟩ := afterPath_walk hl rest w' el q u h1
            exact ⟨g1, fun r => by rw [List.append_assoc]; exact (hty (q ++ r)).trans (g2 r)⟩

theorem past_of {t : RefTarget} {idx : String → Option Int} {base : Option Place} {parent : Option Held}
    {ty : Option σ.Ty} {b : Place} {el bt : σ.Ty} {path : SPath} {z : Path}
    (hs : t.start σ idx base parent ty = some (b, el, path))
    (ha : ∀ r, afterPath σ idx el path (z ++ r) = some (bt, r)) (r : Path) :
    t.past σ idx base parent ty ⟨b.root, (b.path ++ z) ++ r⟩ = some (bt, r) := by
  unfold RefTarget.past
  rw [hs]
  dsimp only
  rw [List.append_assoc, ite_eq_left (covers_append b (z ++ r)), List.drop_left]
  exact ha r

/-- What a target's path is selected through: the place of its root, or, for a
range formal, the run the formal's reference captured. -/
def SourceOf (t : RefTarget) (p : Place) (parent : Option Held) (source : Held) : Prop :=
  (t.projection = none ∧ ∃ ks, source = .ref p ks) ∨
    ∃ c b es ks, t.projection = some c ∧ parent = some (.range b es ks) ∧ source = .range b es ks

/-- The place a target's path selects has the type the path gives, and each
place below it follows the path. -/
theorem selected_past (hl : StateLaws σ) {S : Store} {idx : String → Option Int} {t : RefTarget} {p b : Place}
    {parent : Option Held} {source : Held} {ty : σ.Ty} (hsrc : SourceOf t p parent source)
    (h : selectedPlace σ S idx ty source t.path = some b) :
    ∃ bt, pathTy σ ty t.path = some bt ∧
      ∀ r, t.past σ idx (some p) parent (some ty) ⟨b.root, b.path ++ r⟩ = some (bt, r) := by
  rcases hsrc with ⟨hproj, ks, rfl⟩ | ⟨c, b0, es, ks, hproj, rfl, rfl⟩
  · have hs : t.start σ idx (some p) parent (some ty) = some (p, ty, t.path) := by
      simp only [RefTarget.start, hproj]
    unfold selectedPlace at h
    dsimp only at h
    split at h
    · next he =>
      have he' : t.path = [] := List.isEmpty_iff.1 he
      cases h
      refine ⟨ty, by rw [he']; rfl, fun r => ?_⟩
      have h1 := past_of (z := []) (bt := ty) hs (fun r => by rw [he']; rfl) r
      rw [List.append_nil] at h1
      exact h1
    · cases hW : ownedAt S p with
      | none => rw [hW] at h; cases h
      | some W =>
        rw [hW] at h
        cases hr : walkPath σ idx W ty t.path with
        | none =>
          simp only [Option.bind_eq_bind, Option.bind_some, hr, Option.bind_none] at h
          cases h
        | some r =>
          obtain ⟨z, bt⟩ := r
          simp only [Option.bind_eq_bind, Option.bind_some, hr] at h
          cases h
          obtain ⟨h1, h2⟩ := afterPath_walk hl t.path W ty z bt hr
          exact ⟨bt, h1, past_of hs h2⟩
  · cases hpath : t.path with
    | nil => rw [hpath] at h; simp [selectedPlace] at h
    | cons step rest =>
      rw [hpath] at h
      cases step with
      | field _ => simp [selectedPlace] at h
      | payload _ _ => simp [selectedPlace] at h
      | index x =>
        cases hz : idx x with
        | none => simp [selectedPlace, hz] at h
        | some z =>
          by_cases h0 : 0 ≤ z
          · cases hel : σ.element ty with
            | none => simp [selectedPlace, hz, hel, guard] at h
            | some el =>
              cases hq : es[z.toNat]? with
              | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq] at h
              | some q0 =>
                have hs : t.start σ idx (some p) (some (.range b0 es ks)) (some ty) = some (q0, el, rest) := by
                  simp only [RefTarget.start, hproj, hpath, Option.bind_some, hel, hz, h0, hq, ↓reduceIte,
                    Option.map_some]
                have hp : pathTy σ ty (.index x :: rest) = pathTy σ el rest := by
                  simp only [pathTy, hel, Option.bind_some]
                rw [hp]
                cases rest with
                | nil =>
                  have hb : q0 = b := by simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq] using h
                  subst hb
                  refine ⟨el, rfl, fun r => ?_⟩
                  have h1 := past_of (z := []) (bt := el) hs (fun r => rfl) r
                  rw [List.append_nil] at h1
                  exact h1
                | cons s rest =>
                  cases hc : ownedAt S q0 with
                  | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc] at h
                  | some u =>
                    cases hw : walkPath σ idx u el (s :: rest) with
                    | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc, hw] at h
                    | some r =>
                      obtain ⟨y, bt⟩ := r
                      have hb : (⟨q0.root, q0.path ++ y⟩ : Place) = b := by
                        simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc, hw] using h
                      subst hb
                      obtain ⟨h1, h2⟩ := afterPath_walk hl (s :: rest) u el y bt hw
                      exact ⟨bt, h1, past_of hs h2⟩
          · simp [selectedPlace, hz, h0, guard, option_failure] at h

/-! ### The elements a selector captures -/

theorem index_of {memo : List (String × Option Held)} {x : String} {b : Nat} {s : Bool} {z : Int}
    (h : contentIn memo x = some (.owned (.int b s z))) : contentIndex memo x = some z := by
  unfold contentIndex contentValue
  rw [h]

theorem offsetIn_index {memo : List (String × Option Held)} {x : String} {n : Nat}
    (h : offsetIn (contentIn memo) x = some n) : ∃ z, contentIndex memo x = some z ∧ 0 ≤ z ∧ z.toNat = n := by
  unfold offsetIn at h
  split at h
  · next z hx =>
    split at h
    · next h0 => exact ⟨z, index_of hx, h0, Option.some.inj h⟩
    · cases h
  · cases h

/-- The elements `es` a selector captures at the place `b`, whose type is `ty`,
with the run's own base `b'`. -/
def SelectedRun (σ : StateSetting) (memo : List (String × Option Held)) (b : Place) (ty : σ.Ty) :
    Capture → RunBase → List Place → Prop
  | .interval _ lo hi (some ref), b', es => ∃ es' ks l u, contentIn memo ref = some (.range b' es' ks) ∧
      contentIndex memo lo = some l ∧ contentIndex memo hi = some u ∧ 0 ≤ l ∧ l ≤ u ∧ u ≤ Int.ofNat es'.length ∧
      es = (es'.drop l.toNat).take (u.toNat - l.toNat)
  | .interval _ lo hi none, _, es => ∃ l u, contentIndex memo lo = some l ∧ contentIndex memo hi = some u ∧
      0 ≤ l ∧ l ≤ u ∧ σ.slotsPath ty = [Layout.slots] ∧
      es = (offsets l.toNat u.toNat).map fun j => b.below [Layout.slots, j]
  | .page _, _, es | .segment _, _, es | .all, _, es => σ.slotsPath ty = [Layout.slots] ∧
      ∀ p ∈ es, ∃ k, p = b.below [Layout.slots, k]
  | _, _, _ => False

/-- Each slot of a storage is below its slot sequence. -/
theorem slotPlaces_slots {sub : Subscript} {b : Place} {h c : Nat} {offs : List Nat} :
    ∀ p ∈ slotPlaces sub b h c offs, ∃ k, p = b.below [Layout.slots, k] := by
  intro p hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
  exact ⟨_, rfl⟩

/-- An interval of the storage at a place selects its slots from the lower
offset up to the upper one. -/
theorem interval_run (hl : StateLaws σ) {tc : TypeCells σ.Ty} (hcells : σ.rangeCells = some tc) {s : Store}
    {b : Place} {b' : RunBase} {ty : σ.Ty} {memo : List (String × Option Held)} {mode : RangeMode} {lo hi : String}
    {es : List Place}
    (hsel : selectorPlaces tc s b ty (contentIn memo) (.interval mode lo hi none) = some (.elems b' es)) :
    b' = b.run ∧ tc.rangeKind ty ≠ none ∧ ∃ l u, contentIndex memo lo = some l ∧ contentIndex memo hi = some u ∧
      0 ≤ l ∧ l ≤ u ∧ es = (offsets l.toNat u.toNat).map fun j => b.below [Layout.slots, j] := by
  have laws := hl.run_slots tc ty hcells
  simp only [selectorPlaces] at hsel
  obtain ⟨l, hlo, hsel⟩ := Option.bind_eq_some_iff.1 hsel
  obtain ⟨u, hhi, hsel⟩ := Option.bind_eq_some_iff.1 hsel
  obtain ⟨⟨src, n⟩, hsrc, hsel⟩ := Option.bind_eq_some_iff.1 hsel
  obtain ⟨_, hg, hsel⟩ := Option.bind_eq_some_iff.1 hsel
  obtain ⟨z1, hz1, h1, rfl⟩ := offsetIn_index hlo
  obtain ⟨z2, hz2, h2, rfl⟩ := offsetIn_index hhi
  have hle : z1.toNat ≤ z2.toNat ∧ z2.toNat ≤ n := of_guard_some hg
  simp only [intervalSource] at hsrc
  obtain ⟨_, hk, hsrc⟩ := Option.bind_eq_some_iff.1 hsrc
  obtain ⟨⟨n', hd, cp⟩, hdes, hsrc⟩ := Option.bind_eq_some_iff.1 hsrc
  have he : (Sel.one b, n') = (src, n) := Option.some.inj hsrc
  cases he
  have hkind : tc.rangeKind ty ≠ none := fun hn => by
    have h3 := beq_iff_eq.1 (of_guard_some hk)
    rw [hn] at h3
    cases h3
  have hsel' : (descriptor s b).map (fun (_, h, c) => Sel.elems b.run (slotPlaces (tc.subscript ty) b h c
      (offsets z1.toNat z2.toNat))) = some (.elems b' es) := hsel
  rw [hdes] at hsel'
  have he : Sel.elems b.run (slotPlaces (tc.subscript ty) b hd cp (offsets z1.toNat z2.toNat)) = .elems b' es :=
    Option.some.inj hsel'
  cases he
  exact ⟨rfl, hkind, z1, z2, hz1, hz2, h1, by omega, List.map_congr_left fun j _ =>
    congrArg (fun k => b.below (Layout.slotPath k)) ((laws.2 hkind).2 hd cp j)⟩

theorem selectionAt_run (hl : StateLaws σ) {tc : TypeCells σ.Ty} (hcells : σ.rangeCells = some tc) {s : Store}
    {b : Place} {ty : σ.Ty} {memo : List (String × Option Held)} {c : Capture} {g : Held} {keys : List Place}
    (hval : c.parent? = none → ∃ w, σ.typed w ty = true)
    (h : selectionAt tc s b ty (contentIn memo) c keys = some g) :
    ∃ b' es ks, g = .range b' es ks ∧ SelectedRun σ memo b ty c b' es := by
  have laws := hl.run_slots tc ty hcells
  unfold selectionAt at h
  split at h
  case h_2 => cases h
  next b' es hsel =>
  refine ⟨b', es, _, (Option.some.inj h).symm, ?_⟩
  clear h
  cases c with
  | interval mode lo hi parent =>
    cases parent with
    | none =>
      obtain ⟨_, hkind, l, u, h1, h2, h3, h4, h5⟩ := interval_run hl hcells hsel
      have hres : ∃ l u, contentIndex memo lo = some l ∧ contentIndex memo hi = some u ∧ 0 ≤ l ∧ l ≤ u ∧
          σ.slotsPath ty = [Layout.slots] ∧ es = (offsets l.toNat u.toNat).map fun j => b.below [Layout.slots, j] :=
        ⟨l, u, h1, h2, h3, h4, laws.1 (Or.inl hkind) (hval rfl), h5⟩
      exact hres
    | some ref =>
      simp only [selectorPlaces] at hsel
      obtain ⟨l, hlo, hsel⟩ := Option.bind_eq_some_iff.1 hsel
      obtain ⟨u, hhi, hsel⟩ := Option.bind_eq_some_iff.1 hsel
      obtain ⟨⟨src, n⟩, hsrc, hsel⟩ := Option.bind_eq_some_iff.1 hsel
      obtain ⟨_, hg, hsel⟩ := Option.bind_eq_some_iff.1 hsel
      obtain ⟨z1, hz1, h1, rfl⟩ := offsetIn_index hlo
      obtain ⟨z2, hz2, h2, rfl⟩ := offsetIn_index hhi
      have hle : z1.toNat ≤ z2.toNat ∧ z2.toNat ≤ n := of_guard_some hg
      simp only [intervalSource] at hsrc
      cases hr : contentIn memo ref with
      | none => rw [hr] at hsrc; cases hsrc
      | some g1 =>
        rw [hr] at hsrc
        cases g1 with
        | owned _ => cases hsrc
        | ref _ _ => cases hsrc
        | range b1 es1 ks1 =>
          dsimp only at hsrc
          split at hsrc
          case isFalse => cases hsrc
          have he : (Sel.elems b1 es1, es1.length) = (src, n) := Option.some.inj hsrc
          cases he
          have hsel' : (if b1.keyed then none else
              some (Sel.elems b1 ((es1.drop z1.toNat).take (z2.toNat - z1.toNat)))) = some (.elems b' es) := hsel
          split at hsel'
          case isTrue => cases hsel'
          have he := Option.some.inj hsel'
          cases he
          have hres : ∃ es' ks l u, contentIn memo ref = some (.range b' es' ks) ∧
              contentIndex memo lo = some l ∧ contentIndex memo hi = some u ∧ 0 ≤ l ∧ l ≤ u ∧
              u ≤ Int.ofNat es'.length ∧ (es1.drop z1.toNat).take (z2.toNat - z1.toNat) =
                (es'.drop l.toNat).take (u.toNat - l.toNat) :=
            ⟨es1, ks1, z1, z2, hr, hz1, hz2, h1, by omega, by
              have h4 : Int.ofNat es1.length = (es1.length : Int) := rfl
              rw [h4]
              omega, rfl⟩
          exact hres
  | page i =>
    simp only [selectorPlaces] at hsel
    obtain ⟨k, _, hsel⟩ := Option.bind_eq_some_iff.1 hsel
    obtain ⟨⟨n, hd, cp⟩, hdes, hsel⟩ := Option.bind_eq_some_iff.1 hsel
    obtain ⟨_, hg, hsel⟩ := Option.bind_eq_some_iff.1 hsel
    have hres : σ.slotsPath ty = [Layout.slots] ∧ ∀ p ∈ es, ∃ k, p = b.below [Layout.slots, k] := by
      refine ⟨laws.1 (Or.inr (Or.inl (of_guard_some hg).1)) (hval rfl), ?_⟩
      simp only [selStep] at hsel
      obtain ⟨⟨_, _, _⟩, _, he⟩ := Option.map_eq_some_iff.1 hsel
      simp only [Sel.elems.injEq] at he
      obtain ⟨_, rfl⟩ := he
      exact slotPlaces_slots
    exact hres
  | segment i =>
    simp only [selectorPlaces] at hsel
    obtain ⟨_, hg, hsel⟩ := Option.bind_eq_some_iff.1 hsel
    obtain ⟨k, _, hsel⟩ := Option.bind_eq_some_iff.1 hsel
    have hres : σ.slotsPath ty = [Layout.slots] ∧ ∀ p ∈ es, ∃ k, p = b.below [Layout.slots, k] := by
      refine ⟨laws.1 (Or.inr (Or.inr (of_guard_some hg))) (hval rfl), ?_⟩
      simp only [selStep] at hsel
      split at hsel
      · obtain ⟨⟨_, _⟩, _, he⟩ := Option.map_eq_some_iff.1 hsel
        simp only [Sel.elems.injEq] at he
        obtain ⟨_, rfl⟩ := he
        exact slotPlaces_slots
      · cases hsel
    exact hres
  | all =>
    simp only [selectorPlaces] at hsel
    obtain ⟨_, hg, hsel⟩ := Option.bind_eq_some_iff.1 hsel
    have hres : σ.slotsPath ty = [Layout.slots] ∧ ∀ p ∈ es, ∃ k, p = b.below [Layout.slots, k] := by
      refine ⟨laws.1 (Or.inr (Or.inr (of_guard_some hg))) (hval rfl), ?_⟩
      simp only [selStep] at hsel
      obtain ⟨⟨_, _, _⟩, _, he⟩ := Option.map_eq_some_iff.1 hsel
      simp only [Sel.elems.injEq] at he
      obtain ⟨_, rfl⟩ := he
      exact slotPlaces_slots
    exact hres
  | plain => cases hsel
  | formal _ => cases hsel
  | saved _ => cases hsel
  | element _ _ => cases hsel
  | entries _ _ => cases hsel

/-- Elements a selector captured fit a target of that capture, whose path leads
to the place the selector applies to. A part of another run needs no path. -/
theorem fits_of_run {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)}
    {tyOf : String → Option σ.Ty} {b : Place} {b' : RunBase} {ty : σ.Ty} {es ks : List Place}
    (hrun : SelectedRun σ memo b ty t.capture b' es)
    (hpast : t.capture.parent? = none → ∀ r, t.past σ (contentIndex memo) (v.place t.root)
      (t.projection.bind (contentIn memo)) (tyOf t.ver) ⟨b.root, b.path ++ r⟩ = some (ty, r)) :
    t.fits σ v memo tyOf (.range b' es ks) = true := by
  have hslot : t.capture.parent? = none → σ.slotsPath ty = [Layout.slots] → ∀ k,
      t.slotAt σ (contentIndex memo) (v.place t.root) (t.projection.bind (contentIn memo)) (tyOf t.ver)
        (b.below [Layout.slots, k]) = some k := by
    intro hp hs k
    have h1 : t.past σ (contentIndex memo) (v.place t.root) (t.projection.bind (contentIn memo)) (tyOf t.ver)
        (b.below [Layout.slots, k]) = some (ty, [Layout.slots, k]) := hpast hp [Layout.slots, k]
    have h2 : slotUnder σ ty [Layout.slots, k] = some k := by
      have h3 := slotUnder_of (σ := σ) ty k []
      rw [hs] at h3
      exact h3
    have h4 : [Layout.slots, k].length = (σ.slotsPath ty).length + 1 := by simp [hs]
    unfold RefTarget.slotAt
    rw [h1]
    dsimp only
    rw [ite_eq_left h4]
    exact h2
  have hall : t.capture.parent? = none →
      (σ.slotsPath ty = [Layout.slots] ∧ ∀ p ∈ es, ∃ k, p = b.below [Layout.slots, k]) →
      (es.all fun p => (t.slotAt σ (contentIndex memo) (v.place t.root) (t.projection.bind (contentIn memo))
        (tyOf t.ver) p).isSome) = true := by
    intro hp h
    refine List.all_eq_true.2 fun p hm => ?_
    obtain ⟨k, rfl⟩ := h.2 p hm
    rw [hslot hp h.1 k]
    rfl
  unfold RefTarget.fits
  dsimp only
  cases hcap : t.capture with
  | interval mode lo hi parent =>
    rw [hcap] at hrun hslot
    cases parent with
    | none =>
      obtain ⟨l, u, hlo, hhi, h1, h2, h3, rfl⟩ := hrun
      dsimp only
      rw [hlo, hhi]
      dsimp only
      refine decide_eq_true ⟨h1, h2, ?_⟩
      rw [List.map_map]
      exact List.map_congr_left fun j _ => hslot rfl h3 j
    | some ref =>
      obtain ⟨es', ks', l, u, hr, hlo, hhi, h1, h2, h3, rfl⟩ := hrun
      dsimp only
      rw [hr, hlo, hhi]
      dsimp only
      exact decide_eq_true ⟨rfl, h1, h2, h3, rfl⟩
  | page i => rw [hcap] at hrun hall; exact hall rfl hrun
  | segment i => rw [hcap] at hrun hall; exact hall rfl hrun
  | all => rw [hcap] at hrun hall; exact hall rfl hrun
  | plain => rfl
  | formal _ => rfl
  | saved _ => rw [hcap] at hrun; exact hrun.elim
  | element _ _ => rfl
  | entries _ _ => rw [hcap] at hrun; exact hrun.elim

/-! ### The formation of a run -/

/-- What the reference a root's paths are selected through is, in the contents
of a state that covers the arrival. -/
theorem source_held {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    {root ver : String} {p : Place} {source : Held} (hr : (st.formal? root).isNone = true ∨ st.formalsRooted = true)
    (hver : st.rootVer root = some ver) (hp : a.place root = some p) (hs : rootSource st a root = some source) :
    (st.projectionOf root = none ∧ ∃ ks, source = .ref p ks) ∨
      ∃ c b es ks, st.projectionOf root = some c ∧ contentIn (evalAll σ v st) c = some (.range b es ks) ∧
        source = .range b es ks := by
  unfold rootSource at hs
  cases hf : st.formal? root with
  | none =>
    rw [hf] at hs
    dsimp only at hs
    rw [hp] at hs
    cases hs
    refine Or.inl ⟨?_, _, rfl⟩
    unfold State.projectionOf
    rw [hf]
    rfl
  | some d =>
    rw [hf] at hs
    dsimp only at hs
    obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.1 hs
    have hrooted : st.formalsRooted = true := by
      rcases hr with h | h
      · rw [hf] at h
        cases h
      · exact h
    have hm := mem_of_lookup _ hver
    obtain ⟨q, hq, hag⟩ := hc.2.2.2.1 (root, ver) hm
    have hq' : a.place root = some q := hq
    rw [hp] at hq'
    cases hq'
    unfold RootAgreement at hag
    rw [hf] at hag
    dsimp only at hag
    unfold formalAgreement at hag
    dsimp only at hag
    split at hag
    · next c ty cur hh hty hcur =>
      simp only [Bool.and_eq_true] at hag
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hpar⟩, hcap⟩, _⟩, _⟩, _⟩, _⟩ := hag
      have hsc : source = c := by
        have h1 := List.all_eq_true.1 (show st.roots.all _ = true from hrooted) (root, ver) hm
        dsimp only at h1
        rw [hf] at h1
        have h2 := List.all_eq_true.1 (show (d.parameter :: d.params).all _ = true from h1) d.parameter
          List.mem_cons_self
        simp only [Bool.and_eq_true] at h2
        obtain ⟨xv, h3⟩ := Option.isSome_iff_exists.1 h2.1.1
        obtain ⟨p', hp', hx⟩ := hc.2.2.2.1 (d.parameter, xv) (mem_of_lookup _ h3)
        unfold RootAgreement at hx
        rw [Option.isNone_iff_eq_none.1 h2.1.2] at hx
        have h4 : a.entry.get? p' = contentIn (evalAll σ v st) (entryVerName d.parameter) := (hx.2.2 h2.2).1
        have h5 : a.capture d = some source := hs
        unfold ArrivalAt.capture at h5
        rw [show a.place d.parameter = some p' from hp'] at h5
        have h6 : a.entry.get? p' = some source := h5
        rw [h4, ← sameHeld_eq hpar] at h6
        exact (Option.some.inj h6).symm
      subst hsc
      cases source with
      | owned _ => cases hcap
      | ref q' ks =>
        simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at hcap
        refine Or.inl ⟨?_, ks, by rw [hcap.1.2]⟩
        simp [projection_of_formal hf, Option.isNone_iff_eq_none.1 hcap.1.1]
      | range b es ks =>
        simp only [captureTyped, Bool.and_eq_true] at hcap
        exact Or.inr ⟨d.capture, b, es, ks, by rw [projection_of_formal hf, ite_eq_left hcap.1.1.1.1], hh, rfl⟩
    · cases hag

/-- What a run's formation evidence says of the run it captures. -/
theorem rangeAt_parts {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name root : String} {path : SPath}
    {ty : σ.Ty} {selector : Capture} {extent : Term} (h : rangeAt σ st v a name root path ty selector extent = true) :
    ∃ tc ver baseTy p source b g, σ.rangeCells = some tc ∧ st.rootVer root = some ver ∧
      ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some baseTy ∧ a.place root = some p ∧
      rootSource st a root = some source ∧
      runBase σ st v a ver p source (path.canonical st.canon) = some b ∧
      selectionAt tc a.store b baseTy (contentIn (evalAll σ v st)) (selector.canonical st.canon) source.selectors =
        some g ∧
      v.own name = some g ∧ ∃ target el, σ.referent ty = some target ∧ σ.element target = some el ∧
        captureTyped σ target (selector.canonical st.canon).mode? a.store b g = true := by
  unfold rangeAt at h
  dsimp only [Id.run, pure, bind] at h
  split at h
  · next tc hcells =>
    split at h
    · next target htarget =>
      split at h
      · next el hel =>
        split at h
        · next ver hver =>
          split at h
          · next baseTy hbase =>
            split at h
            · split at h
              · next p hp =>
                split at h
                · cases h
                · split at h
                  · next source hsource =>
                    split at h
                    · next b hb =>
                      split at h
                      · next g hg =>
                        split at h
                        · simp only [Bool.and_eq_true] at h
                          exact ⟨tc, ver, baseTy, p, source, b, g, hcells, hver, hbase, hp, hsource, hb, hg,
                            sameHeld_eq h.1.2, target, el, htarget, hel, h.1.1.2⟩
                        · cases h
                      · cases h
                    · cases h
                  · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem canonical_nil {path : SPath} {f : String → String} (h : path.canonical f = []) : path = [] := by
  cases path with
  | nil => rfl
  | cons _ _ => cases h

theorem canonical_parent {c : Capture} {f : String → String} (h : (c.canonical f).parent? = none) :
    c.parent? = none := by
  cases c with
  | interval _ _ _ parent =>
    cases parent with
    | none => rfl
    | some _ => cases h
  | element _ _ => cases h
  | entries _ _ => cases h
  | _ => rfl

/-- The run a formation captures lies where its target says [REF-4]. A run of a
formal's storage is captured through the formal's parameter, which the state
still has, and a selector applied to a range formal's root itself takes a part
of the run its reference names (`Act.formedIn`). A type a run of storage is
formed of has a value, the storage itself, which the law on its slots asks for
(`StateLaws.run_slots`). -/
theorem rangeAt_fits (hl : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name root ver : String}
    {path : SPath} {ty : σ.Ty} {selector : Capture} {extent : Term} (hc : CoversUnder σ st a v)
    (hver : st.rootVer root = some ver)
    (hform : selector.parent? = none → ((st.formal? root).isNone || st.formalsRooted &&
      ((st.projectionOf root).isNone || !path.isEmpty)) = true)
    (hval : selector.parent? = none → ∀ bt,
      ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some bt → ∃ w, σ.typed w bt = true)
    (h : rangeAt σ st v a name root path ty selector extent = true) :
    ∃ g, v.own name = some g ∧ RefTarget.fits
      ⟨[], root, ver, path.canonical st.canon, selector.canonical st.canon, st.projectionOf root, none, false, false⟩
      σ v (evalAll σ v st) st.tyOf g = true := by
  obtain ⟨tc, ver', baseTy, p, source, b, g, hcells, hver', hbase, hp, hsource, hb, hg, hown, _⟩ := rangeAt_parts h
  rw [hver] at hver'
  cases hver'
  obtain ⟨b', es, ks, rfl, hrun⟩ := selectionAt_run hl hcells (fun hn => hval (canonical_parent hn) _ hbase) hg
  refine ⟨_, hown, fits_of_run (b := b) (ty := baseTy) hrun fun hn => ?_⟩
  have hf := hform (canonical_parent hn)
  obtain ⟨rt, hrt, hpt⟩ := Option.bind_eq_some_iff.1 hbase
  have hroots : (st.formal? root).isNone = true ∨ st.formalsRooted = true := by
    rcases Bool.or_eq_true_iff.1 hf with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Bool.and_eq_true_iff.1 h1).1
  have hheld := source_held hc hroots hver hp hsource
  have hsel : selectedPlace σ a.store (contentIndex (evalAll σ v st)) rt source (path.canonical st.canon) = some b := by
    unfold runBase at hb
    by_cases he : path.canonical st.canon = []
    · rw [he] at hb ⊢
      have hb' : some p = some b := hb
      cases hb'
      have hnone : st.projectionOf root = none := by
        rcases Bool.or_eq_true_iff.1 hf with h1 | h1
        · unfold State.projectionOf
          rw [Option.isNone_iff_eq_none.1 h1]
          rfl
        · rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 h1).2 with h2 | h2
          · exact Option.isNone_iff_eq_none.1 h2
          · rw [canonical_nil he] at h2
            cases h2
      rcases hheld with ⟨_, ks', rfl⟩ | ⟨c, _, _, _, h1, _⟩
      · rfl
      · rw [hnone] at h1
        cases h1
    · have hne : ¬ (path.canonical st.canon).isEmpty = true := fun h1 => he (List.isEmpty_iff.1 h1)
      rw [ite_eq_right hne, hrt] at hb
      exact hb
  have hsrc : SourceOf ⟨[], root, ver, path.canonical st.canon, selector.canonical st.canon, st.projectionOf root, none, false, false⟩
      p ((st.projectionOf root).bind (contentIn (evalAll σ v st))) source := by
    rcases hheld with h1 | ⟨c, b0, es0, ks0, h1, h2, h3⟩
    · exact Or.inl h1
    · refine Or.inr ⟨c, b0, es0, ks0, h1, ?_, h3⟩
      rw [h1]
      exact h2
  obtain ⟨bt, h1, h2⟩ := selected_past hl hsrc hsel
  have h1' : pathTy σ rt (path.canonical st.canon) = some bt := h1
  have hpt' : pathTy σ rt (path.canonical st.canon) = some baseTy := hpt
  rw [hpt'] at h1'
  cases h1'
  have hplace : v.place root = some p := by
    rw [hc.2.1]
    exact hp
  intro r
  show RefTarget.past _ σ _ (v.place root) _ (st.tyOf ver) _ = _
  rw [hplace, hrt]
  exact h2 r

theorem runPartOf_parts (hl : StateLaws σ) {tc : TypeCells σ.Ty} (hcells : σ.rangeCells = some tc) {s : Store}
    {ty : Option σ.Ty} {mode : RangeMode} {memo : List (String × Option Held)} {parent lo hi : String} {g : Held}
    (h : runPartOf tc s ty mode (contentIn memo) parent lo hi = some g) :
    ∃ b es ks l u, g = .range b es ks ∧ contentIndex memo lo = some l ∧ contentIndex memo hi = some u ∧
      0 ≤ l ∧ l ≤ u ∧
      ((∃ es', contentIn memo parent = some (.range b es' ks) ∧ u ≤ Int.ofNat es'.length ∧
          es = (es'.drop l.toNat).take (u.toNat - l.toNat)) ∨
        (contentIn memo parent = some (.ref b.toPlace ks) ∧
          es = (offsets l.toNat u.toNat).map fun j => b.toPlace.below [Layout.slots, j])) := by
  unfold runPartOf at h
  obtain ⟨c, hp, h⟩ := Option.bind_eq_some_iff.1 h
  cases c with
  | owned _ => cases h
  | range b es ks =>
    dsimp only at h
    split at h
    · next l hlo =>
      split at h
      · next u hhi =>
        obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨h1, h2, h3⟩ := of_guard_some hg
        exact ⟨b, _, ks, l, u, (Option.some.inj h).symm, index_of hlo, index_of hhi, h1, h2, Or.inl ⟨es, hp, h3, rfl⟩⟩
      · cases h
    · cases h
  | ref p ks =>
    dsimp only at h
    obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next b es ks' hsel =>
      cases h
      unfold selectionAt at hsel
      split at hsel
      · next b' es' hpl =>
        cases hsel
        obtain ⟨rfl, _, l, u, h1, h2, h3, h4, h5⟩ := interval_run hl hcells hpl
        exact ⟨_, _, ks, l, u, rfl, h1, h2, h3, h4, Or.inr ⟨hp, h5⟩⟩
      · cases hsel
    · cases h

/-- The run a formation takes through a reference is the one its target says
[REF-4]. -/
theorem sliceAt_fits (hl : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name ref lo hi : String} {mode : RangeMode}
    {ty : σ.Ty} {extent : Term} (h : sliceAt σ st v a name ref mode lo hi ty extent = true) :
    ∃ g, v.own name = some g ∧ ∀ (t : RefTarget) (m : RangeMode),
      t.capture = .interval m (st.canon lo) (st.canon hi) (some (st.canon ref)) →
        t.fits σ v (evalAll σ v st) st.tyOf g = true := by
  unfold sliceAt at h
  dsimp only at h
  split at h
  · next target b es ks _ hpart =>
    obtain ⟨tc, hcells, hpart⟩ := Option.bind_eq_some_iff.1 hpart
    simp only [Bool.and_eq_true] at h
    refine ⟨_, sameHeld_eq h.1.2, fun t m ht => ?_⟩
    obtain ⟨_, _, _, l, u, he, hlo, hhi, h1, h2, h3⟩ := runPartOf_parts hl hcells hpart
    cases he
    unfold RefTarget.fits
    rw [ht]
    dsimp only
    rw [hlo, hhi]
    rcases h3 with ⟨es', hp, h3, h4⟩ | ⟨hp, h4⟩
    · rw [hp]
      exact decide_eq_true ⟨rfl, h1, h2, h3, h4⟩
    · rw [hp]
      exact decide_eq_true ⟨rfl, h1, h2, h4⟩
  · cases h

/-- What the evidence for selected entries says: both references hold one place,
the set there has some keys, and the reference holds the entries of the map at
those keys, in their order [PRE-1]. -/
theorem mapEntriesAt_parts {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name map set : String} {ty : σ.Ty}
    {extent : Term} (h : mapEntriesAt σ st v a name map set ty extent = true) :
    ∃ target p ms q ss keys, σ.referent ty = some target ∧
      contentIn (evalAll σ v st) (st.canon map) = some (.ref p ms) ∧
      contentIn (evalAll σ v st) (st.canon set) = some (.ref q ss) ∧
      (ownedAt a.store q).bind Prelude.KeySet.ofOwned = some keys ∧
      referenceValid st a v map = true ∧ referenceValid st a v set = true ∧
      captureTyped σ target (some .run) a.store p
        (.range p.keyedBase (keys.keys.map p.entry) (ms ++ ss ++ [q])) = true ∧
      v.own name = some (.range p.keyedBase (keys.keys.map p.entry) (ms ++ ss ++ [q])) ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) extent =
        some (Int.ofNat keys.keys.length) := by
  unfold mapEntriesAt at h
  dsimp only at h
  split at h
  · next target p ms q ss ht hm hs =>
    obtain ⟨keys, hk, h⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 h).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨target, p, ms, q, ss, keys, ht, hm, hs, hk, h.1.1.1.1, h.1.1.1.2, h.1.1.2, sameHeld_eq h.1.2, h.2⟩
  · cases h

/-- The store has a value at the map's place where entries are selected in it, also
where the set has no key. -/
theorem mapEntriesAt_there {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name map set : String} {ty : σ.Ty}
    {extent : Term} (h : mapEntriesAt σ st v a name map set ty extent = true) {p : Place} {ms : List Place}
    (content : contentIn (evalAll σ v st) (st.canon map) = some (.ref p ms)) :
    (ownedAt a.store p).isSome = true := by
  unfold mapEntriesAt at h
  dsimp only at h
  split at h
  · next hm _ =>
    obtain ⟨rfl, _⟩ := Held.ref.inj (Option.some.inj (content.symm.trans hm))
    exact (Bool.and_eq_true_iff.1 h).1
  · cases h

/-- The entries a formation selects are those its target says. -/
theorem mapEntriesAt_fits {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name map set : String} {ty : σ.Ty}
    {extent : Term} (h : mapEntriesAt σ st v a name map set ty extent = true) :
    ∃ g, v.own name = some g ∧ ∀ t : RefTarget, t.capture = .entries (st.canon map) (st.canon set) →
      t.fits σ v (evalAll σ v st) st.tyOf g = true := by
  obtain ⟨_, p, _, _, _, keys, _, hm, hs, _, _, _, _, own, _⟩ := mapEntriesAt_parts h
  refine ⟨_, own, fun t ht => ?_⟩
  unfold RefTarget.fits
  rw [ht]
  dsimp only
  rw [hm, hs]
  dsimp only
  refine Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨rfl, rfl⟩, List.all_eq_true.2 fun x hx => ?_⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
  have last : (p.entry k).path.getLast? = some (Sparse.index k) := by
    show (p.path ++ [Layout.slots, Sparse.index k]).getLast? = _
    simp
  rw [last, Option.any_some]
  exact beq_iff_eq.2 rfl

/-! ### A saved reference -/

/-- A place the elements of a range capture have an offset for lies at or below
one of them. -/
theorem versionPath_range {src : RangeSource} {c : String} (hs : src.projection = some c) {base : Option Place}
    {parent : Held} {q : Place} (h : (src.versionPath base (some parent) q).isSome = true) :
    ∃ b es ks, parent = .range b es ks ∧ (es.any fun x => x.covers q) = true := by
  unfold RangeSource.versionPath at h
  rw [hs] at h
  cases parent with
  | owned _ => cases h
  | ref _ _ => cases h
  | range b es ks =>
    refine ⟨b, es, ks, rfl, ?_⟩
    cases hf : es.find? fun x : Place => x.covers q with
    | none =>
      dsimp only at h
      rw [hf] at h
      cases h
    | some x =>
      exact List.any_eq_true.2 ⟨x, List.mem_of_find?_eq_some hf, List.find?_some (p := fun y : Place => y.covers q) hf⟩

/-- A place below the one a target's path names in a store lies where the
target says. -/
theorem leadsTo_of (hl : StateLaws σ) {memo : List (String × Option Held)} {S : Store} {t : RefTarget} {p q0 q : Place}
    {baseTy : σ.Ty} {parent : Held} (hpar : parentIn memo t.projection p = some parent)
    (hk : KnownAt σ memo S p baseTy parent t.path q0) (hcov : q0.covers q = true)
    (hin : ∀ c, t.projection = some c → ∃ b es ks, parent = .range b es ks ∧ (es.any fun x => x.covers q) = true) :
    t.leadsTo σ (contentIndex memo) (some p) (t.projection.bind (contentIn memo)) (some baseTy) q = true := by
  have hbelow : selectedPlace σ S (contentIndex memo) baseTy parent t.path = some q0 →
      SourceOf t p (t.projection.bind (contentIn memo)) parent →
      (t.past σ (contentIndex memo) (some p) (t.projection.bind (contentIn memo)) (some baseTy) q).isSome = true := by
    intro h1 h2
    obtain ⟨bt, _, h3⟩ := selected_past hl h2 h1
    obtain ⟨r, rfl⟩ := covers_split hcov
    rw [h3 r]
    rfl
  unfold RefTarget.leadsTo
  cases hproj : t.projection with
  | none =>
    rw [hproj] at hpar hbelow
    have hparent : Held.ref p = parent := Option.some.inj hpar
    subst hparent
    exact hbelow hk.selected (Or.inl ⟨hproj, _, rfl⟩)
  | some c =>
    obtain ⟨b, es, ks, rfl, hany⟩ := hin c hproj
    rw [hproj] at hpar hbelow
    have hcont : contentIn memo c = some (.range b es ks) := hpar
    rcases hk with ⟨hn, _⟩ | ⟨hne, hsel⟩
    · rw [hn]
      simp [hcont, hany]
    · have hemp : t.path.isEmpty = false := by
        cases hp : t.path with
        | nil => exact absurd hp hne
        | cons _ _ => rfl
      rw [hemp]
      exact hbelow hsel (Or.inr ⟨c, b, es, ks, hproj, hcont, rfl⟩)

/-- The type of those places, `ty` being that of what the reference refers
to. -/
def savedType (σ : StateSetting) (ty : Option σ.Ty) : Held → Option σ.Ty
  | .range .. => ty.bind σ.element
  | _ => ty

/-- What a loop's holder refers to lies at or below the place its target's path
names, each element of a run it holds among them, so it lies where the target
says where each element of such a run lies in a slot of its storage, and each
place is one the header's location names. -/
theorem targetAt_fits (hl : StateLaws σ) {st : State σ} {v : SValuation} {S : Store} {t : RefTarget} {g : Held}
    {ty : σ.Ty} (hsaved : t.capture.isSaved = true) (hproj : t.projection = st.projectionOf t.root)
    (hty : ∀ ver, st.rootVer t.root = some ver → st.tyOf t.ver = st.tyOf ver)
    (hslot : ∀ b es ks, g = .range b es ks → ∀ q ∈ es, t.inSlot σ (contentIndex (evalAll σ v st)) (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v st))) (st.tyOf t.ver) q = true)
    (hplaced : ∀ l, t.capture = .saved l → ∀ q ∈ heldPlaces g, t.placed σ l (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v st))) (st.tyOf t.ver) (contentValue (evalAll σ v st) t.ver)
      (savedType σ ((t.choice.bind st.tyOf).bind σ.referent) g) q = true)
    (h : targetAt σ st v S t g ty = true) : t.fits σ v (evalAll σ v st) st.tyOf g = true := by
  obtain ⟨p, ver, baseTy, hp, hver, hv, hbase, hs⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) h (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rw [← hproj] at hs
  have htv : st.tyOf t.ver = some baseTy := (hty ver hver).trans hbase
  have hcap : ∃ m, t.capture = .saved m := by
    cases hc : t.capture with
    | saved m => exact ⟨m, rfl⟩
    | _ => rw [hc] at hsaved; cases hsaved
  obtain ⟨m, hcap⟩ := hcap
  rw [hp, htv] at hslot
  have hplaced := hplaced m hcap
  rw [hp, htv] at hplaced
  unfold RefTarget.fits
  dsimp only
  rw [hcap, hp, htv]
  cases g with
  | owned _ => exact hs.elim
  | ref q ks =>
    dsimp only
    refine Bool.and_eq_true_iff.2 ⟨?_, hplaced q List.mem_cons_self⟩
    cases hn : t.entriesLength with
    | true =>
      rcases hs with ⟨h1, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, _, parent, hpar, test⟩ | ⟨_, _, _, _, h1, _⟩
      · rw [hcap] at h1; cases h1
      · rw [hn] at he; cases he
      · have covers := option_any_mono (g := fun x : Place => x.covers q) (fun x hx => (Bool.and_eq_true_iff.1
          (show numberAt σ S t.projection.isSome t.path.isEmpty parent (pathTy σ baseTy t.path) (.ref q ks) q x = true from hx)).1) test
        obtain ⟨q0, hk, hcov⟩ := knownAt_of (path := t.path) (memo' := evalAll σ v st) (fun _ _ => rfl) covers
        have led := leadsTo_of hl hpar hk hcov
        cases proj : t.projection with
        | none =>
          have lead := led (fun c hc => by rw [proj] at hc; cases hc)
          simpa [proj] using lead
        | some c =>
          rw [proj] at test hpar
          change contentIn (evalAll σ v st) c = some parent at hpar
          obtain ⟨x, found, check⟩ := (Option.any_eq_true _ _).1 test
          cases emp : t.path.isEmpty with
          | true =>
            have empty := List.isEmpty_iff.1 emp
            rw [empty] at found check
            have eq : p = x := Option.some.inj found
            subst x
            rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 check).2 with own | below
            · obtain ⟨w, hw, _⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 own).2
              change EntriesWord.saved σ (some p) (some parent) (some baseTy) (.ref q ks) = some w at hw
              simp [hpar, hw]
            obtain ⟨_, named, ok⟩ := (Option.any_eq_true _ _).1 below
            have lead : parent.holds q = true :=
              holds_word (WaysKept.MapPaths.ofHeld_at named).1 (Bool.and_eq_true_iff.1 ok).2
            simp [hpar, lead]
          | false =>
            rw [emp] at check
            have lead := led (fun _ _ => Held.holds_range (numberAt_inside check))
            simpa [proj] using lead
      · rw [hcap] at h1; cases h1
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rcases hs with ⟨h1, _⟩ | ⟨_, _, _, parent, hpar, ⟨q0, hk, hcov⟩, hv⟩ | ⟨hn', _⟩ | ⟨_, _, _, _, h1, _⟩
      · rw [hcap] at h1
        cases h1
      · exact leadsTo_of hl hpar hk hcov fun c hc => versionPath_range (src := ⟨t.root, "", t.projection, []⟩) hc (hv "")
      · rw [hn] at hn'; cases hn'
      · rw [hcap] at h1
        cases h1
  | range b es ks =>
    dsimp only
    obtain ⟨_, _, _, parent, hpar, ⟨q0, hk, hcov⟩, _, hall⟩ := hs
    refine List.all_eq_true.2 fun q hq => ?_
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, hslot b es ks rfl q hq⟩, hplaced q hq⟩
    obtain ⟨h1, h3⟩ := hall q hq
    refine leadsTo_of hl hpar hk ?_ fun c hc => versionPath_range (src := ⟨t.root, "", t.projection, []⟩) hc (h3 "")
    obtain ⟨r1, hr1⟩ := covers_split hcov
    obtain ⟨r2, hr2⟩ := covers_split h1
    have h4 := covers_append q0 (r1 ++ r2)
    rw [← List.append_assoc] at h4
    rw [hr2, hr1]
    exact h4

end StateProof
end Kernel
