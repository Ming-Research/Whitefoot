module

public import Whitefoot.StateProof.Selections

/-!
# The observations of an overlay (#1742)

A loop's header overlays the content on entering the loop with the places the
loop changes, taken from the content of the current iteration [STATE-5].
`headerOverlayObserved` says that where a formal's regions observe the two
contents alike, they observe the overlay so too.

The overlay follows the changed place's path at its types, and an observation follows
a region at its own. The two can reach one part at different types, as two
variants may keep a field each in one part. So the first half describes the
overlay without types: each part of it is one content's or the other's, or
mixes the two contents' parts (`Mix`, `overlayPlace_mix`). The second half shows
that every such mix is observed as the two contents are (`observe_mix`), and says
of which relations of three contents this holds (`Blend`, `observe_blend`).
`Followed.lean` uses it for the overlay of a third content.

An observation of several elements is one list, so equal lists have to be
divided into the elements' own. `observe_divides` does it from the front, with
any rest behind the list. The list of a group does not give its number of
elements, so a group is divided only where nothing follows it, which is where
the regions have one (`regions_divide`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## Contents that mix two others -/

/-- Two contents with parts of one kind: sequences of one tag and one length,
however each is stored, or two maps of one rule for absent keys, which have an
entry at every key. -/
inductive SameParts : Owned → Owned → Prop where
  | agg (hp hp' : Bool) (t : Nat) (ps qs : Parts) (h : ps.length = qs.length) :
      SameParts (.agg hp t ps) (.agg hp' t qs)
  | keyed (m n : Sparse) (h : m.numbers = n.numbers) : SameParts (.keyed m) (.keyed n)

/-- Whether an aggregate's parts are in storage of their own, and none for a value
that has no numbered parts. -/
def _root_.Kernel.Owned.heap? : Owned → Option Bool
  | .agg hp _ _ => some hp
  | _ => none

/-- A content each of whose parts is taken from `o` or from `x`, or mixes the
two where both have a value there. It is a sequence with the tag and the
number of parts of one of them, stored as one of them is, or a map where one of them is; the other may
have no parts at all, as an overlay takes a part's absence too. -/
inductive Mix : Owned → Owned → Owned → Prop where
  | left (o x : Owned) : Mix o x o
  | right (o x : Owned) : Mix o x x
  | parts (o x z : Owned) (head : SameParts o z ∨ SameParts x z)
      (heap : z.heap? = o.heap? ∨ z.heap? = x.heap?)
      (one : ∀ i, o.at? [i] = none ∨ x.at? [i] = none →
        z.at? [i] = o.at? [i] ∨ z.at? [i] = x.at? [i])
      (both : ∀ i a b, o.at? [i] = some a → x.at? [i] = some b →
        ∃ c, z.at? [i] = some c)
      (mixed : ∀ i a b c, o.at? [i] = some a → x.at? [i] = some b →
        z.at? [i] = some c → Mix a b c) :
      Mix o x z

/-- `Mix` for contents that may be absent. -/
def OMix (a b c : Option Owned) : Prop :=
  c = a ∨ c = b ∨ ∃ u v w, a = some u ∧ b = some v ∧ c = some w ∧ Mix u v w

/-- Two contents with one tag and one number of parts. -/
def SameHeader (o z : Owned) : Prop :=
  o.tag? = z.tag? ∧ o.partCount = z.partCount

theorem Mix.symm {o x z : Owned} (h : Mix o x z) : Mix x o z := by
  induction h with
  | left o x => exact .right x o
  | right o x => exact .left x o
  | parts o x z head heap one both _ ih =>
    exact .parts x o z head.symm heap.symm (fun i hi => (one i hi.symm).symm)
      (fun i a b ha hb => both i b a hb ha) (fun i a b c ha hb hc => ih i b a c hb ha hc)

theorem SameParts.header {a b : Owned} (h : SameParts a b) : SameHeader a b := by
  cases h with
  | agg _ _ _ _ _ hn => exact ⟨rfl, hn⟩
  | keyed => exact ⟨rfl, rfl⟩

theorem SameParts.trans {a b c : Owned} (h1 : SameParts a b) (h2 : SameParts b c) :
    SameParts a c := by
  cases h1 with
  | agg hp _ t ps qs hn =>
    cases h2 with
    | agg _ hp'' _ _ rs hm => exact .agg hp hp'' t ps rs (hn.trans hm)
  | keyed m n hn =>
    cases h2 with
    | keyed _ k hm => exact .keyed m k (hn.trans hm)

theorem Mix.header {o x z : Owned} (h : Mix o x z) : SameHeader o z ∨ SameHeader x z := by
  cases h with
  | left => exact .inl ⟨rfl, rfl⟩
  | right => exact .inr ⟨rfl, rfl⟩
  | parts _ _ _ head _ _ _ _ =>
    rcases head with h | h
    · exact .inl h.header
    · exact .inr h.header

theorem at_part (hp : Bool) (t : Nat) (ps : Parts) (i : Nat) :
    (Owned.agg hp t ps).at? [i] = (ps.get? i).join := by
  cases hg : ps.get? i with
  | none => simp [Owned.at?, hg]
  | some o => cases o <;> simp [Owned.at?, hg]

theorem at_entry (m : Sparse) (i : Nat) : (Owned.keyed m).at? [i] = m.get i := by
  cases hg : m.get i <;> simp [Owned.at?, hg]

/-- As many parts, each the same, are the same parts. -/
theorem parts_ext : ∀ ps qs : Parts, ps.length = qs.length →
    (∀ i, (ps.get? i).join = (qs.get? i).join) → ps = qs
  | .nil, .nil, _, _ => rfl
  | .nil, .vacant _, h, _ => by simp [Parts.length] at h
  | .nil, .full _ _, h, _ => by simp [Parts.length] at h
  | .vacant _, .nil, h, _ => by simp [Parts.length] at h
  | .full _ _, .nil, h, _ => by simp [Parts.length] at h
  | .vacant p, .vacant q, h, hi => by
    simp only [Parts.length, Nat.add_right_cancel_iff] at h
    rw [parts_ext p q h fun i => by simpa [Parts.get?] using hi (i + 1)]
  | .full a p, .full b q, h, hi => by
    simp only [Parts.length, Nat.add_right_cancel_iff] at h
    have h0 : a = b := by simpa [Parts.get?] using hi 0
    rw [h0, parts_ext p q h fun i => by simpa [Parts.get?] using hi (i + 1)]
  | .vacant _, .full _ _, _, hi => by simpa [Parts.get?] using hi 0
  | .full _ _, .vacant _, _, hi => by simpa [Parts.get?] using hi 0

theorem SameParts.ext {a b : Owned} (h : SameParts a b) (heap : a.heap? = b.heap?) (hi : ∀ i, a.at? [i] = b.at? [i]) :
    a = b := by
  cases h with
  | agg hp hp' t ps qs hn =>
    obtain rfl : hp = hp' := Option.some.inj heap
    rw [parts_ext ps qs hn fun i => by
      rw [← at_part hp t ps i, ← at_part hp t qs i]
      exact hi i]
  | keyed m n =>
    exact congrArg Owned.keyed (Sparse.get_ext fun i => by
      rw [← at_entry m i, ← at_entry n i]
      exact hi i)

/-- What mixes a content with itself is that content. -/
theorem Mix.self {o x z : Owned} (h : Mix o x z) : o = x → z = o := by
  induction h with
  | left => exact fun _ => rfl
  | right => exact fun h => h.symm
  | parts o x z head heap one both _ ih =>
    intro he
    subst he
    have kind : SameParts o z := head.elim id id
    have hi : ∀ i, z.at? [i] = o.at? [i] := by
      intro i
      cases ha : o.at? [i] with
      | none =>
        rcases one i (.inl ha) with h | h <;> rw [h, ha]
      | some a =>
        obtain ⟨c, hc⟩ := both i a a ha ha
        rw [hc, ih i a a c ha ha hc rfl]
    exact (kind.ext (heap.elim id id).symm fun i => (hi i).symm).symm

theorem Mix.step {o x z : Owned} (h : Mix o x z) (i : Nat) :
    OMix (o.at? [i]) (x.at? [i]) (z.at? [i]) := by
  cases h with
  | left => exact .inl rfl
  | right => exact .inr (.inl rfl)
  | parts _ _ _ _ _ one both mixed =>
    cases ha : o.at? [i] with
    | none =>
      rcases one i (.inl ha) with h | h
      · exact .inl (h.trans ha)
      · exact .inr (.inl h)
    | some a =>
      cases hb : x.at? [i] with
      | none =>
        rcases one i (.inr hb) with h | h
        · exact .inl (h.trans ha)
        · exact .inr (.inl (h.trans hb))
      | some b =>
        obtain ⟨c, hc⟩ := both i a b ha hb
        exact .inr (.inr ⟨a, b, c, rfl, rfl, hc, mixed i a b c ha hb hc⟩)

/-- Along any path the parts mix too. -/
theorem Mix.at : ∀ (q : Path) {o x z : Owned}, Mix o x z → OMix (o.at? q) (x.at? q) (z.at? q)
  | [], o, x, z, h => .inr (.inr ⟨o, x, z, by simp [Owned.at?], by simp [Owned.at?], by simp [Owned.at?], h⟩)
  | i :: q, o, x, z, h => by
    rw [at_cons o i q, at_cons x i q, at_cons z i q]
    rcases h.step i with h | h | ⟨a, b, c, ha, hb, hc, hm⟩
    · exact .inl (by rw [h])
    · exact .inr (.inl (by rw [h]))
    · rw [ha, hb, hc]
      exact Mix.at q hm

/-- Where both contents have one part, or neither has one, so does the mix. -/
theorem Mix.at_same {o x z : Owned} (h : Mix o x z) {q : Path} (hq : o.at? q = x.at? q) :
    z.at? q = o.at? q := by
  rcases h.at q with h | h | ⟨a, b, c, ha, hb, hc, hm⟩
  · exact h
  · exact h.trans hq.symm
  · rw [ha, hb] at hq
    rw [hc, ha, hm.self (Option.some.inj hq)]

/-- What mixes a mix of two contents with the second of them mixes the two. -/
theorem Mix.trans {y x z : Owned} (h1 : Mix y x z) : ∀ {o : Owned}, Mix o x y → Mix o x z := by
  induction h1 with
  | left => exact fun h => h
  | right => exact fun _ => .right _ _
  | parts y x z head heap one both mixed ih =>
    intro o h2
    have hz : Mix y x z := .parts y x z head heap one both mixed
    cases h2 with
    | left => exact hz
    | right =>
      rw [hz.self rfl]
      exact .right _ _
    | parts _ _ _ head2 heap2 one2 both2 mixed2 =>
      refine .parts _ _ _ ?_ ?_ ?_ ?_ ?_
      · rcases head with h | h
        · exact head2.imp (fun k => k.trans h) (fun k => k.trans h)
        · exact .inr h
      · rcases heap with h | h
        · exact heap2.imp h.trans h.trans
        · exact .inr h
      · intro i hi
        have hy := one2 i hi
        have hb : x.at? [i] = none ∨ ∃ b, x.at? [i] = some b := by cases x.at? [i] <;> simp
        rcases hb with hb | ⟨b, hb⟩
        · rcases one i (.inr hb) with h | h
          · rcases hy with hy | hy
            · exact .inl (h.trans hy)
            · exact .inr (h.trans hy)
          · exact .inr h
        · have ho : o.at? [i] = none := by
            rcases hi with h | h
            · exact h
            · rw [hb] at h
              cases h
          rcases hy with hy | hy
          · rcases one i (.inl (hy.trans ho)) with h | h
            · exact .inl (h.trans hy)
            · exact .inr h
          · obtain ⟨c, hc⟩ := both i b b (hy.trans hb) hb
            have he := (mixed i b b c (hy.trans hb) hb hc).self rfl
            exact .inr (by rw [hc, he, hb])
      · intro i a b ha hb
        obtain ⟨d, hd⟩ := both2 i a b ha hb
        exact both i d b hd hb
      · intro i a b c ha hb hc
        obtain ⟨d, hd⟩ := both2 i a b ha hb
        exact ih i d b c hd hb hc (mixed2 i a b d ha hb hd)

/-! ### The overlay is a mix -/

/-- Setting one part to what mixes the two contents' parts there mixes them. -/
theorem Mix.setPart {o x z : Owned} {i : Nat} {v : Option Owned} (h : o.setAt [i] v = some z)
    (hv : OMix (o.at? [i]) (x.at? [i]) v) : Mix o x z := by
  have hself : z.at? [i] = v := (setAt_reads [] i o z v h).1
  obtain ⟨kind, heap, hother⟩ : SameParts o z ∧ z.heap? = o.heap? ∧ ∀ j, j ≠ i → z.at? [j] = o.at? [j] := by
    clear hself hv
    cases o
    case agg hp t ps =>
      obtain ⟨ps', hs, rfl⟩ := WinFacts.setAt_one_agg h
      refine ⟨.agg hp hp t ps ps' (parts_set_length i ps ps' v hs), rfl, fun j hj => ?_⟩
      rw [at_part, at_part, WinFacts.get?_set?_ne ps i v ps' j hs hj]
    case keyed m =>
      obtain ⟨m', rfl, reads⟩ := Sparse.set_spec (s := m) (i := i) (w := v) h
      refine ⟨.keyed m m' (setAt_numbers h).symm, rfl, fun j hj => ?_⟩
      rw [at_entry, at_entry, reads, ite_eq_right hj]
    all_goals simp [Owned.setAt] at h
  refine .parts _ _ _ (.inl kind) (.inl heap) ?_ ?_ ?_
  · intro j hj
    by_cases he : j = i
    · subst he
      rw [hself]
      rcases hv with h | h | ⟨a, b, c, ha, hb, _, _⟩
      · exact .inl h
      · exact .inr h
      · rcases hj with h | h
        · rw [ha] at h
          cases h
        · rw [hb] at h
          cases h
    · exact .inl (hother j he)
  · intro j a b ha hb
    by_cases he : j = i
    · subst he
      rw [hself]
      rcases hv with h | h | ⟨_, _, c, _, _, hc, _⟩
      · exact ⟨a, h.trans ha⟩
      · exact ⟨b, h.trans hb⟩
      · exact ⟨c, hc⟩
    · exact ⟨a, (hother j he).trans ha⟩
  · intro j a b c ha hb hc
    by_cases he : j = i
    · subst he
      rw [hself] at hc
      rcases hv with h | h | ⟨a', b', c', ha', hb', hc', hm⟩
      · rw [hc, ha] at h
        cases h
        exact .left _ _
      · rw [hc, hb] at h
        cases h
        exact .right _ _
      · rw [ha] at ha'
        rw [hb] at hb'
        rw [hc] at hc'
        cases ha'
        cases hb'
        cases hc'
        exact hm
    · rw [hother j he, ha] at hc
      cases hc
      exact .left _ _

/-- Setting a part below another sets that other to its own changed value. -/
theorem setAt_cons {o z : Owned} {i k : Nat} {ks : Path} {v : Option Owned}
    (h : o.setAt (i :: k :: ks) v = some z) :
    ∃ c c', o.at? [i] = some c ∧ c.setAt (k :: ks) v = some c' ∧ o.setAt [i] (some c') = some z := by
  cases o
  case agg hp t ps =>
    simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next child hchild =>
      split at h
      next changed hchanged =>
        refine ⟨child, changed, WinFacts.at?_one_of hchild, hchanged, ?_⟩
        rw [WinFacts.setAt_single]
        exact h
      next => cases h
    next => cases h
  case keyed m =>
    simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next child hchild =>
      split at h
      next changed hchanged => exact ⟨child, changed, (at_entry m i).trans hchild, hchanged, h⟩
      next => cases h
    next => cases h
  all_goals simp [Owned.setAt] at h

theorem Mix.setPath : ∀ (rest : Path) (i : Nat) {o x z a b m : Owned},
    o.at? (i :: rest) = some a → x.at? (i :: rest) = some b → Mix a b m →
    o.setAt (i :: rest) (some m) = some z → Mix o x z
  | [], i, o, x, z, a, b, m, ha, hb, hm, h =>
    .setPart h (.inr (.inr ⟨a, b, m, ha, hb, rfl, hm⟩))
  | k :: ks, i, o, x, z, a, b, m, ha, hb, hm, h => by
    obtain ⟨c, c', hc, hset, hz⟩ := setAt_cons h
    rw [at_cons, hc] at ha
    rw [at_cons] at hb
    obtain ⟨d, hd, hb⟩ := Option.bind_eq_some_iff.1 hb
    exact .setPart hz (.inr (.inr ⟨c, d, c', hc, hd, rfl, Mix.setPath ks k ha hb hm hset⟩))

/-- Setting a part to the second content's, whether or not it holds a value
there, mixes the two where the second holds the value the part is directly
in. -/
theorem Mix.setTaken : ∀ (rest : Path) (i : Nat) {o x z : Owned},
    (x.at? (i :: rest).dropLast).isSome = true → o.setAt (i :: rest) (x.at? (i :: rest)) = some z → Mix o x z
  | [], _, _, _, _, _, h => .setPart h (.inr (.inl rfl))
  | k :: ks, i, o, x, z, hx, h => by
    obtain ⟨c, c', hc, hset, hz⟩ := setAt_cons h
    have hx : (x.at? (i :: (k :: ks).dropLast)).isSome = true := hx
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
    rw [at_cons] at hu
    obtain ⟨d, hd, hu⟩ := Option.bind_eq_some_iff.1 hu
    have e : x.at? (i :: k :: ks) = d.at? (k :: ks) := by
      simp only [at_cons x i (k :: ks), hd, Option.bind_some]
    rw [e] at hset
    exact .setPart hz (.inr (.inr ⟨c, d, c', hc, hd, rfl,
      Mix.setTaken ks k (Option.isSome_iff_exists.2 ⟨u, hu⟩) hset⟩))

theorem takeFrom_mix (o x : Owned) (q : Path) : Mix o x (takeFrom x o q) := by
  unfold takeFrom
  split
  · next hx =>
    cases q with
    | nil => exact .right o x
    | cons i rest =>
      show Mix o x ((o.setAt (i :: rest) (x.at? (i :: rest))).getD o)
      cases h : o.setAt (i :: rest) (x.at? (i :: rest)) with
      | none => exact .left o x
      | some z => exact Mix.setTaken rest i hx h
  · exact .left o x

/-- The parts with room behind them read as before. -/
theorem withRoom_get (n : Nat) : ∀ (ps : Parts) (i : Nat), ((ps.withRoom n).get? i).join = (ps.get? i).join
  | .nil, i => by
    show ((Parts.ofList (List.replicate n none)).get? i).join = _
    rw [get?_ofList, List.getElem?_replicate]
    split <;> simp [Parts.get?]
  | .vacant _, 0 | .full _ _, 0 => rfl
  | .vacant r, i + 1 | .full _ r, i + 1 => withRoom_get n r i

theorem withRoom_length (n : Nat) : ∀ ps : Parts, (ps.withRoom n).length = ps.length + n
  | .nil => by
    show (Parts.ofList (List.replicate n none)).length = 0 + n
    rw [ofList_length, List.length_replicate, Nat.zero_add]
  | .vacant r | .full _ r => by
    show (r.withRoom n).length + 1 = r.length + 1 + n
    rw [withRoom_length n r]
    omega

/-- A slot sequence as long as the second content's mixes the two. -/
theorem withRoom_mix (hp hp' : Bool) (t : Nat) (ps qs : Parts) (hl : ps.length < qs.length) :
    Mix (.agg hp t ps) (.agg hp' t qs) (.agg hp t (ps.withRoom (qs.length - ps.length))) := by
  refine .parts _ _ _ (.inr (.agg hp' hp t qs _ (by rw [withRoom_length]; omega))) (.inl rfl) ?_ ?_ ?_
  · intro i _
    left
    rw [at_part, at_part, withRoom_get]
  · intro i a b ha _
    exact ⟨a, by rw [at_part, withRoom_get, ← at_part hp t, ha]⟩
  · intro i a b c ha _ hc
    rw [at_part, withRoom_get, ← at_part hp t, ha] at hc
    cases hc
    exact .left a b

theorem roomFrom_mix (o x : Owned) (q : Path) : Mix o x (roomFrom x o q) := by
  unfold roomFrom
  split
  · next hp t ps hp' t' qs ho hx =>
    split
    · next h =>
      obtain ⟨rfl, hl⟩ := h
      cases hs : o.setAt q (some (.agg hp t (ps.withRoom (qs.length - ps.length)))) with
      | none => exact .left o x
      | some z =>
        cases q with
        | nil => cases o <;> simp [Owned.setAt] at hs
        | cons i rest => exact Mix.setPath rest i ho hx (withRoom_mix hp hp' t ps qs hl) hs
    · exact .left o x
  · exact .left o x

theorem foldl_mix {f : Owned → Path → Owned} {x : Owned} (hf : ∀ w q, Mix w x (f w q)) {o : Owned} :
    ∀ (l : List Path) (w : Owned), Mix o x w → Mix o x (l.foldl f w)
  | [], _, h => h
  | q :: l, w, h => foldl_mix hf l (f w q) ((hf w q).trans h)

/-- A header's overlay by one changed place mixes the two contents [STATE-5]. -/
theorem overlayPlace_mix (projected : Bool) (o x : Owned) (ty : σ.Ty) (c : ChangedPlace) :
    Mix o x (overlayPlace σ projected o x ty c) :=
  foldl_mix (fun w q => takeFrom_mix w x q) _ _ (foldl_mix (fun w q => roomFrom_mix w x q) _ _ (.left o x))

/-- So does its overlay by a list of them, even where a later place crosses an
earlier one. -/
theorem headerOverlay_mix (projected : Bool) (o x : Owned) (ty : σ.Ty) (cs : List ChangedPlace) :
    Mix o x (headerOverlay σ projected o x ty cs) := by
  induction cs generalizing o with
  | nil => exact .left _ _
  | cons c cs ih =>
    exact (ih (overlayPlace σ projected o x ty c)).trans (overlayPlace_mix projected o x ty c)

variable (idx : String → Option Int)

/-! ## Dividing equal observations -/

theorem layoutWords_descriptor (projected : Bool) (base : Path) (ty : σ.Ty) (w : Option Owned) (q : LayoutQuery) :
    ∀ p ∈ layoutWords σ projected base ty w q, p.descriptor = true := by
  intro p hp
  cases w with
  | none => cases hp
  | some a =>
    cases projected with
    | true => cases hp
    | false =>
      obtain ⟨_, _, he⟩ := List.mem_map.1 hp
      rw [← he]

theorem layoutWords_below (projected : Bool) (base : Path) (ty : σ.Ty) (w : Option Owned) (q : LayoutQuery) :
    ∀ p ∈ layoutWords σ projected base ty w q, base <+: p.path := by
  intro p hp
  cases w with
  | none => cases hp
  | some a =>
    cases projected with
    | true => cases hp
    | false =>
      obtain ⟨r, _, he⟩ := List.mem_map.1 hp
      rw [← he]
      exact List.prefix_append base r

theorem positionWords_descriptor (projected : Bool) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (sel : SRowSelection) : ∀ p ∈ positionWords σ idx projected base ty w sel, p.descriptor = true := by
  cases sel with
  | interval => exact fun _ h => nomatch h
  | _ => exact layoutWords_descriptor projected base ty w _

theorem positionWords_below (projected : Bool) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (sel : SRowSelection) : ∀ p ∈ positionWords σ idx projected base ty w sel, base <+: p.path := by
  cases sel with
  | interval => exact fun _ h => nomatch h
  | _ => exact layoutWords_below projected base ty w _

/-- `words_split`, with the words themselves. -/
theorem words_divide {D D' R R' : List ObservedPart} {m m' : ObservedPart} (hD : ∀ p ∈ D, p.descriptor = true)
    (hD' : ∀ p ∈ D', p.descriptor = true) (hm : m.descriptor = false) (hm' : m'.descriptor = false)
    (h : D ++ m :: R = D' ++ m' :: R') : D = D' ∧ m = m' ∧ R = R' := by
  obtain ⟨rfl, rfl⟩ := words_split D D' hD hD' hm hm' h
  exact ⟨List.append_cancel_right h, rfl, rfl⟩

theorem slotTail_divide {base : Path} {D D' R R' : List ObservedPart} {s s' : Option Nat}
    {c c' : Nat → List ObservedPart} (hD : ∀ p ∈ D, p.descriptor = true) (hD' : ∀ p ∈ D', p.descriptor = true)
    (h : D ++ slotTail base s c ++ R = D' ++ slotTail base s' c' ++ R') :
    D = D' ∧ s = s' ∧ ∀ k, s = some k → c k ++ R = c' k ++ R' := by
  rw [List.append_assoc, List.append_assoc] at h
  cases s with
  | none =>
    cases s' with
    | none =>
      obtain ⟨h1, _, _⟩ := words_divide hD hD' rfl rfl h
      exact ⟨h1, rfl, fun _ h => nomatch h⟩
    | some k' =>
      obtain ⟨_, h2, _⟩ := words_divide hD hD' rfl rfl h
      exact nomatch congrArg ObservedPart.number h2
  | some k =>
    cases s' with
    | none =>
      obtain ⟨_, h2, _⟩ := words_divide hD hD' rfl rfl h
      exact nomatch congrArg ObservedPart.number h2
    | some k' =>
      obtain ⟨h1, h2, h3⟩ := words_divide hD hD' rfl rfl h
      have hk : k = k' := Int.ofNat.inj (Option.some.inj (congrArg ObservedPart.number h2))
      subst hk
      refine ⟨h1, rfl, fun j hj => ?_⟩
      cases hj
      exact h3

/-- An observation begins at or below the place it starts from. -/
theorem observe_first : ∀ (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned),
    ∃ p rest, observePath σ idx o base ty w false = p :: rest ∧ base <+: p.path := by
  have words : ∀ (base : Path) (D U : List ObservedPart) (m : ObservedPart), (∀ p ∈ D, base <+: p.path) →
      base <+: m.path → ∃ p rest, D ++ m :: U = p :: rest ∧ base <+: p.path := by
    intro base D U m hD hm
    cases D with
    | nil => exact ⟨m, U, rfl, hm⟩
    | cons d D => exact ⟨d, _, rfl, hD d List.mem_cons_self⟩
  intro o
  induction o with
  | nil =>
    intro base ty w
    exact ⟨_, _, observe_nil idx base ty w, List.prefix_refl _⟩
  | cons s o ih =>
    intro base ty w
    cases s with
    | field f =>
      cases hf : σ.field ty f with
      | none => exact ⟨_, _, step_field_none idx f o base ty w false hf, List.prefix_refl _⟩
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [step_field idx f o base ty el k w false hf]
        split
        · obtain ⟨p, rest, he, hp⟩ := ih (base ++ [k]) el (w.bind fun a => a.at? [k])
          exact ⟨p, rest, he, (List.prefix_append base [k]).trans hp⟩
        · exact ⟨_, _, rfl, List.prefix_refl _⟩
    | payload u f => exact ⟨_, _, step_payload idx u f o base ty w false, List.prefix_refl base⟩
    | index z =>
      cases he : σ.element ty with
      | none => exact ⟨_, _, step_index_none idx z o base ty w false he, List.prefix_refl _⟩
      | some el =>
        rw [step_index idx z o base ty el w false he]
        cases slotOf σ false ty w z with
        | none => exact words base _ _ _ (layoutWords_below false base ty w _) (List.prefix_refl _)
        | some k => exact words base _ _ _ (layoutWords_below false base ty w _) (List.prefix_refl _)
    | every =>
      rw [step_every]
      exact words base _ _ _ (layoutWords_below false base ty w _) (List.prefix_refl _)
    | group sel =>
      rw [step_group]
      cases positionsOf σ idx false ty w sel with
      | none => exact words base _ _ _ (positionWords_below idx false base ty w sel) (List.prefix_refl _)
      | some ks => exact words base _ _ _ (positionWords_below idx false base ty w sel) (List.prefix_refl _)
    | measure m =>
      rw [step_measure]
      exact words base _ _ _ (layoutWords_below false base ty w _) (List.prefix_append _ _)
    | missing => exact ⟨_, _, observe_missing idx o base ty w false, List.prefix_refl _⟩

/-- A path with no group. -/
def NoGroup (o : ObservationPath) : Prop :=
  ∀ sel, ObservationStep.group sel ∉ o

/-- A path whose observation has no group below several elements, so that
the lists of its elements can be divided. -/
def Divides : ObservationPath → Prop
  | [] => True
  | .every :: o => NoGroup o
  | .group _ :: o => NoGroup o
  | _ :: o => Divides o

theorem NoGroup.tail {s : ObservationStep} {o : ObservationPath} (h : NoGroup (s :: o)) : NoGroup o :=
  fun sel hs => h sel (List.mem_cons_of_mem _ hs)

theorem noGroup_divides : ∀ {o : ObservationPath}, NoGroup o → Divides o
  | [], _ => True.intro
  | s :: o, h => by
    have ih := noGroup_divides h.tail
    cases s with
    | every => exact h.tail
    | group sel => exact h.tail
    | _ => exact ih

theorem index_nonempty (z : Int) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) : observePath σ idx (.index z :: o) base ty w projected ≠ [] := by
  cases he : σ.element ty with
  | none =>
    rw [step_index_none idx z o base ty w projected he]
    exact fun h => nomatch h
  | some el =>
    rw [step_index idx z o base ty el w projected he]
    intro h
    have h := (List.append_eq_nil_iff.1 h).2
    cases hs : slotOf σ projected ty w z with
    | none =>
      rw [hs] at h
      exact nomatch h
    | some k =>
      rw [hs] at h
      exact nomatch h

/-- Two elements' observations, each with a rest behind it, are equal only
where the elements' own are, whatever position each is taken at. -/
theorem index_divides {o : ObservationPath}
    (ih : ∀ (base : Path) (ty : σ.Ty) (a b : Option Owned) (R R' : List ObservedPart),
      observePath σ idx o base ty a false ++ R = observePath σ idx o base ty b false ++ R' →
        observePath σ idx o base ty a false = observePath σ idx o base ty b false)
    (projected : Bool) (base : Path) (ty : σ.Ty) (a b : Option Owned) (i j : Int) (R R' : List ObservedPart)
    (h : observePath σ idx (.index i :: o) base ty a projected ++ R =
      observePath σ idx (.index j :: o) base ty b projected ++ R') :
    observePath σ idx (.index i :: o) base ty a projected =
      observePath σ idx (.index j :: o) base ty b projected := by
  cases he : σ.element ty with
  | none => rw [step_index_none idx i o base ty a projected he, step_index_none idx j o base ty b projected he]
  | some el =>
    rw [step_index idx i o base ty el a projected he, step_index idx j o base ty el b projected he] at h ⊢
    obtain ⟨h1, h2, h3⟩ := slotTail_divide (layoutWords_descriptor projected base ty a _)
      (layoutWords_descriptor projected base ty b _) h
    rw [h1, ← h2]
    cases hs : slotOf σ projected ty a i with
    | none => rfl
    | some k =>
      simp only [slotTail]
      rw [ih _ _ _ _ _ _ (h3 k hs)]

theorem stored_some (o : ObservationPath) (base : Path) (ty el : σ.Ty) (w : Option Owned) (projected : Bool) (k : Nat)
    (h : σ.element ty = some el) :
    storedParts σ idx o base ty w projected k =
      slotTail base (storedOf projected w k) fun k =>
        observePath σ idx o (base ++ slotAt σ projected ty k) el (w.bind fun a => a.at? (slotAt σ projected ty k))
          false := by
  unfold storedParts
  rw [h]
  rfl

/-- `slotTail_divide` where no layout words come first. -/
theorem tail_divide {base : Path} {R R' : List ObservedPart} {s s' : Option Nat} {c c' : Nat → List ObservedPart}
    (h : slotTail base s c ++ R = slotTail base s' c' ++ R') : s = s' ∧ ∀ k, s = some k → c k ++ R = c' k ++ R' :=
  (slotTail_divide (D := []) (D' := []) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (by simpa only [List.nil_append] using h)).2

/-- `index_divides` for elements a selector names by their slots. -/
theorem stored_divides {o : ObservationPath}
    (ih : ∀ (base : Path) (ty : σ.Ty) (a b : Option Owned) (R R' : List ObservedPart),
      observePath σ idx o base ty a false ++ R = observePath σ idx o base ty b false ++ R' →
        observePath σ idx o base ty a false = observePath σ idx o base ty b false)
    (projected : Bool) (base : Path) (ty : σ.Ty) (a b : Option Owned) (i j : Nat) (R R' : List ObservedPart)
    (h : storedParts σ idx o base ty a projected i ++ R = storedParts σ idx o base ty b projected j ++ R') :
    storedParts σ idx o base ty a projected i = storedParts σ idx o base ty b projected j := by
  cases he : σ.element ty with
  | none => rw [stored_none idx o base ty a projected i he, stored_none idx o base ty b projected j he]
  | some el =>
    rw [stored_some idx o base ty el a projected i he, stored_some idx o base ty el b projected j he] at h ⊢
    obtain ⟨h2, h3⟩ := tail_divide h
    rw [← h2]
    cases hs : storedOf projected a i with
    | none => rfl
    | some k =>
      simp only [slotTail]
      rw [ih _ _ _ _ _ _ (h3 k hs)]

theorem selected_divides {o : ObservationPath}
    (ih : ∀ (base : Path) (ty : σ.Ty) (a b : Option Owned) (R R' : List ObservedPart),
      observePath σ idx o base ty a false ++ R = observePath σ idx o base ty b false ++ R' →
        observePath σ idx o base ty a false = observePath σ idx o base ty b false)
    (projected : Bool) (base : Path) (ty : σ.Ty) (a b : Option Owned) (sel : SRowSelection) (i j : Nat)
    (R R' : List ObservedPart)
    (h : selectedParts σ idx o base ty a projected sel i ++ R = selectedParts σ idx o base ty b projected sel j ++ R') :
    selectedParts σ idx o base ty a projected sel i = selectedParts σ idx o base ty b projected sel j := by
  cases sel with
  | interval => exact index_divides idx ih projected base ty a b _ _ R R' h
  | _ => exact stored_divides idx ih projected base ty a b i j R R' h

theorem selected_nonempty (sel : SRowSelection) (k : Nat) (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (w : Option Owned) (projected : Bool) : selectedParts σ idx o base ty w projected sel k ≠ [] := by
  have stored : storedParts σ idx o base ty w projected k ≠ [] := by
    cases he : σ.element ty with
    | none =>
      rw [stored_none idx o base ty w projected k he]
      exact fun h => nomatch h
    | some el =>
      rw [stored_some idx o base ty el w projected k he]
      cases storedOf projected w k with
      | none => exact fun h => nomatch h
      | some k => exact fun h => nomatch h
  cases sel with
  | interval => exact index_nonempty idx _ o base ty w projected
  | _ => exact stored

theorem flatMap_eq {f g : Nat → List ObservedPart} : ∀ {l : List Nat}, (∀ k ∈ l, f k = g k) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | k :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h k List.mem_cons_self,
      flatMap_eq fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- Lists of one element after another over one range agree element by element. -/
theorem range_divides {f g : Nat → List ObservedPart} (hd : ∀ k R R', f k ++ R = g k ++ R' → f k = g k) :
    ∀ (l : List Nat) (R R' : List ObservedPart), l.flatMap f ++ R = l.flatMap g ++ R' → ∀ k ∈ l, f k = g k
  | [], _, _, _, _, hk => nomatch hk
  | n :: l, R, R', h, k, hk => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    have hn := hd n _ _ h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hn
    · rw [hn] at h
      exact range_divides hd l R R' (List.append_cancel_left h) k hk

/-- Two selections with nothing behind them agree only where each element of
the first is some element of the second. -/
theorem group_divides {f g : Nat → List ObservedPart} (hd : ∀ i j R R', f i ++ R = g j ++ R' → f i = g j)
    (hn : ∀ i, f i ≠ []) : ∀ l l' : List Nat, l.flatMap f = l'.flatMap g → ∀ i ∈ l, ∃ j, f i = g j
  | [], _, _, _, hi => nomatch hi
  | n :: l, [], h, _, _ => by
    rw [List.flatMap_cons, List.flatMap_nil] at h
    exact absurd (List.append_eq_nil_iff.1 h).1 (hn n)
  | n :: l, m :: l', h, i, hi => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    have he := hd n m _ _ h
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨m, he⟩
    · rw [he] at h
      exact group_divides hd hn l l' (List.append_cancel_left h) i hi

/-- An observation with no group is known from any list it begins: where two
of them are followed by anything and the lists are equal, so are they. -/
theorem observe_divides : ∀ o : ObservationPath, NoGroup o →
    ∀ (base : Path) (ty : σ.Ty) (a b : Option Owned) (R R' : List ObservedPart),
      observePath σ idx o base ty a false ++ R = observePath σ idx o base ty b false ++ R' →
        observePath σ idx o base ty a false = observePath σ idx o base ty b false := by
  intro o
  induction o with
  | nil =>
    intro _ base ty a b R R' h
    rw [observe_nil, observe_nil] at h ⊢
    rw [(List.cons.inj h).1]
  | cons s o ih =>
    intro hg base ty a b R R' h
    have ih := ih hg.tail
    cases s with
    | field f =>
      cases hf : σ.field ty f with
      | none => rw [step_field_none idx f o base ty a false hf, step_field_none idx f o base ty b false hf]
      | some r =>
        obtain ⟨k, el⟩ := r
        have apart : ∀ (w : Option Owned) (S S' : List ObservedPart),
            absentPart base :: S ≠ observePath σ idx o (base ++ [k]) el w false ++ S' := by
          intro w S S' h
          obtain ⟨p, rest, he, hp⟩ := observe_first idx o (base ++ [k]) el w
          rw [he] at h
          rw [← (List.cons.inj h).1] at hp
          exact not_below base k [] hp
        rw [step_field idx f o base ty el k a false hf, step_field idx f o base ty el k b false hf] at h ⊢
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some b => exact absurd h (apart _ R R')
        | some a =>
          cases b with
          | none => exact absurd h.symm (apart _ R' R)
          | some b => exact ih _ _ _ _ _ _ h
    | payload u f =>
      rw [step_payload, step_payload] at h ⊢
      have h := List.cons.inj h
      have ht : a.bind Owned.tag? = b.bind Owned.tag? :=
        map_ofNat_inj (congrArg ObservedPart.number h.1)
      have h2 := h.2
      rw [ht] at h2 ⊢
      cases hv : σ.variants ty with
      | none => rfl
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none => rfl
        | some r =>
          obtain ⟨k, el⟩ := r
          rw [hv, hf] at h2
          dsimp only at h2 ⊢
          split
          · next hc =>
            rw [ite_eq_left hc, ite_eq_left hc] at h2
            rw [ih _ _ _ _ _ _ h2]
          · rfl
    | index z => exact index_divides idx ih false base ty a b z z R R' h
    | every =>
      rw [step_every, step_every] at h ⊢
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨h1, h2, h3⟩ := words_divide (layoutWords_descriptor false base ty a _)
        (layoutWords_descriptor false base ty b _) rfl rfl h
      have hc : countOf σ false ty a = countOf σ false ty b := congrArg ObservedPart.number h2
      rw [hc] at h3
      rw [h1, hc]
      have he := range_divides (fun k => index_divides idx ih false base ty a b (Int.ofNat k) (Int.ofNat k))
        _ R R' h3
      rw [flatMap_eq he]
    | group sel => exact absurd List.mem_cons_self (hg sel)
    | measure m =>
      rw [step_measure, step_measure] at h ⊢
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨h1, h2, _⟩ := words_divide (layoutWords_descriptor false base ty a _)
        (layoutWords_descriptor false base ty b _) rfl rfl h
      rw [h1, h2]
    | missing => rw [observe_missing, observe_missing]

/-! ## A mix is observed as the two contents are -/

/-- Equal layout words come from equal paths and equal words at them. -/
theorem words_known (base : Path) (f g : Path → Option Owned) (m n : Path → Option (Int × Bool)) :
    ∀ l l' : List Path,
    l.map (fun p => ({ path := base ++ p, value := f p, support := true, descriptor := true,
                       lookup := m p } : ObservedPart)) =
      l'.map (fun p => { path := base ++ p, value := g p, support := true, descriptor := true, lookup := n p }) →
    ∀ p ∈ l, f p = g p ∧ m p = n p
  | [], _, _, _, hp => nomatch hp
  | q :: l, [], h, _, _ => nomatch h
  | q :: l, q' :: l', h, p, hp => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have hq : q = q' := List.append_cancel_left (congrArg ObservedPart.path h1)
    have hv : f q = g q' := congrArg ObservedPart.value h1
    have hl : m q = n q' := congrArg ObservedPart.lookup h1
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨by rw [hv, hq], by rw [hl, hq]⟩
    · exact words_known base f g m n l l' h2 p hp

/-- A mix of two lengths that both admit a position admits it, and one of two
that both do not does not. -/
theorem mix_admits {a b c : Option Owned} (hm : OMix a b c) {z : Int} (h : lengthAdmits a z = lengthAdmits b z) :
    lengthAdmits c z = lengthAdmits a z := by
  rcases hm with rfl | rfl | ⟨u, v, w, rfl, rfl, rfl, hm⟩
  · rfl
  · exact h.symm
  · cases hm with
    | left => rfl
    | right => exact h.symm
    | parts _ _ _ head _ _ _ _ =>
      rcases head with hh | hh
      · cases hh <;> rfl
      · cases hh <;> exact h.symm

/-- At an entering edge both inputs exclude a sparse parent on each
ordinary path. Any mix of their contents preserves this property. -/
theorem Mix.unmapped {o x z : Owned} (mix : Mix o x z) {p : Path}
    (left : o.unmapped p = true) (right : x.unmapped p = true) : z.unmapped p = true := by
  refine unmapped_iff.2 fun q r eq ne m hm => ?_
  have lo := unmapped_iff.1 left q r eq ne
  have hi := unmapped_iff.1 right q r eq ne
  rcases mix.at q with same | same | ⟨a, b, c, ha, hb, hc, child⟩
  · exact lo m (same.symm.trans hm)
  · exact hi m (same.symm.trans hm)
  obtain rfl := Option.some.inj (hc.symm.trans hm)
  cases child with
  | left => exact lo m ha
  | right => exact hi m hb
  | parts _ _ _ head _ _ _ _ =>
    rcases head with h | h
    · cases h
      exact lo _ ha
    · cases h
      exact hi _ hb

theorem Mix.ordinaryParents {o x z : Owned} (mix : Mix o x z) {regions : List (List ObservedPart)}
    (left : Kernel.ordinaryParents (some o) regions = true)
    (right : Kernel.ordinaryParents (some x) regions = true) :
    Kernel.ordinaryParents (some z) regions = true := by
  exact ordinaryParents_iff.2 fun ps hp part mem =>
    mix.unmapped (ordinaryParents_iff.1 left ps hp part mem) (ordinaryParents_iff.1 right ps hp part mem)

/-- Only the paths emitted by this observation constrain its parents.
A mix of two equal observations needs no such restriction. -/
def ClearParts (check : Bool) (w : Option Owned) (base : Path) (xs : List ObservedPart) : Prop :=
  check = true → ∀ a, w = some a → ∀ x ∈ xs, ∀ p, x.path = base ++ p → a.unmapped p = true

variable {check : Bool}

namespace ClearParts

variable {w : Option Owned} {base : Path} {xs ys : List ObservedPart}

theorem left (h : ClearParts check w base (xs ++ ys)) : ClearParts check w base xs :=
  fun on a ha x hx => h on a ha x (List.mem_append_left _ hx)

theorem right (h : ClearParts check w base (xs ++ ys)) : ClearParts check w base ys :=
  fun on a ha x hx => h on a ha x (List.mem_append_right _ hx)

theorem tail {y : ObservedPart} (h : ClearParts check w base (y :: xs)) : ClearParts check w base xs :=
  fun on a ha x hx => h on a ha x (List.mem_cons_of_mem _ hx)

theorem each {l : List Nat} {f : Nat → List ObservedPart} (h : ClearParts check w base (l.flatMap f))
    {k : Nat} (hk : k ∈ l) : ClearParts check w base (f k) :=
  fun on a ha x hx => h on a ha x (List.mem_flatMap.2 ⟨k, hk, hx⟩)

theorem mapped {α : Type} {l : List α} {f : α → ObservedPart} {a : Owned}
    (h : ClearParts check (some a) base (l.map f)) {k : α} (hk : k ∈ l)
    {p : Path} (eq : (f k).path = base ++ p) : check = true → a.unmapped p = true :=
  fun on => h on a rfl _ (List.mem_map_of_mem (f := f) hk) p eq

theorem down {a : Owned} {p : Path} {o : ObservationPath} {el : σ.Ty} {i : String → Option Int}
    (h : ClearParts check (some a) base (observePath σ i o (base ++ p) el (a.at? p) false)) :
    (check = true → a.unmapped p = true) ∧
      ClearParts check (a.at? p) (base ++ p) (observePath σ i o (base ++ p) el (a.at? p) false) := by
  constructor
  · intro on
    obtain ⟨x, rest, eq, r, hr⟩ := observe_first i o (base ++ p) el (a.at? p)
    have all := h on a rfl x (by rw [eq]; exact List.mem_cons_self) (p ++ r)
      (by rw [← List.append_assoc]; exact hr.symm)
    refine unmapped_iff.2 fun q t e ne => unmapped_iff.1 all q (t ++ r)
      (by rw [e, List.append_assoc]) (fun he => ne (List.append_eq_nil_iff.1 he).1)
  · intro on b hb x hx r hr
    have all := h on a rfl x hx (p ++ r) (by rw [hr, List.append_assoc])
    refine unmapped_iff.2 fun q t e ne m bad => unmapped_iff.1 all (p ++ q) t
      (by rw [e, List.append_assoc]) ne m ?_
    rw [rel_at?_append, hb, Option.bind_some]
    exact bad

end ClearParts

/-- What a relation of three values of a type gives at a part of them: the third
is the first's or the second's, or the second has none and the third has the
first's tag and number of parts, or the relation holds of them, in either order
of the first two. Only the unrestricted mix can reverse the order. -/
def Near (check : Bool) (M : Bool → σ.Ty → Owned → Owned → Owned → Prop) (ty : σ.Ty) (a b c : Option Owned) : Prop :=
  c = a ∨ c = b ∨ (∃ u w, a = some u ∧ b = none ∧ c = some w ∧ SameHeader u w) ∨
    ∃ u v w, a = some u ∧ b = some v ∧ c = some w ∧ (M false ty u v w ∨ check = false ∧ M false ty v u w)

/-- A relation of three values of a type under which the third is observed as the
first where the first two are observed alike: the third has the first's tag and
number of parts, is the first where the two are equal, has their layout words
where these agree, and is related so at each part a step reaches. Its flag is set
at the private projection of a range. -/
structure Blend (σ : StateSetting) (check : Bool) (M : Bool → σ.Ty → Owned → Owned → Owned → Prop) : Prop where
  head : ∀ {pj ty a b c}, M pj ty a b c → SameHeader a c
  whole : ∀ {ty a c}, M false ty a a c → c = a
  elements : ∀ {ty a b c k}, M true ty a b c → (σ.element ty).isSome = true → (check = true → a.unmapped [k] = true) → a.at? [k] = b.at? [k] →
    c.at? [k] = a.at? [k]
  word : ∀ {ty a b c w q p}, M false ty a b c → p ∈ layoutPaths σ ty w q → (check = true → a.unmapped p = true) → a.at? p = b.at? p → c.at? p = a.at? p
  admits : ∀ {ty a b c w q p z}, M false ty a b c → p ∈ layoutPaths σ ty w q → (check = true → a.unmapped p = true) →
    lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z → lengthAdmits (c.at? p) z = lengthAdmits (a.at? p) z
  field : ∀ {pj ty a b c f k el}, M pj ty a b c → σ.field ty f = some (k, el) →
    (check = true → a.unmapped [k] = true) → Near check M el (a.at? [k]) (b.at? [k]) (c.at? [k])
  payload : ∀ {pj ty a b c vs vn f n k el}, M pj ty a b c → σ.variants ty = some vs →
    σ.payloadField ty vn f = some (k, el) → indexIn vn vs = some n → c.tag? = some n →
      (check = true → a.unmapped [k] = true) → Near check M el (a.at? [k]) (b.at? [k]) (c.at? [k])
  slot : ∀ {pj ty a b c el k}, M pj ty a b c → σ.element ty = some el →
    (check = true → a.unmapped (slotAt σ pj ty k) = true) →
    Near check M el (a.at? (slotAt σ pj ty k)) (b.at? (slotAt σ pj ty k)) (c.at? (slotAt σ pj ty k))

variable {M : Bool → σ.Ty → Owned → Owned → Owned → Prop}

/-- Where the first two contents have equal layout words, the third answers the
query as the first does. -/
theorem layout_blend (laws : StateLaws σ) (B : Blend σ check M) {ty : σ.Ty} {o x z : Owned} (hm : M false ty o x z)
    (base : Path) (q q' : LayoutQuery)
    (h : layoutWords σ false base ty (some o) q = layoutWords σ false base ty (some x) q')
    (clear : ClearParts check (some o) base (layoutWords σ false base ty (some o) q)) :
    SameLayout σ ty o z q ∧ layoutWords σ false base ty (some z) q = layoutWords σ false base ty (some o) q := by
  have hh := B.head hm
  obtain ⟨hs, hw⟩ := layout_listed laws hh.1 hh.2 fun p hp => by
    obtain ⟨hv, hl⟩ := words_known base (listedValue σ ty o q) (listedValue σ ty x q') (lookupOf σ ty o q)
      (lookupOf σ ty x q') _ _ h p hp
    have good : check = true → o.unmapped p = true := by
      simp only [layoutWords, Bool.false_eq_true, ite_false] at clear
      exact clear.mapped hp rfl
    cases h0 : lookupOf σ ty o q p with
    | none =>
      have hx : lookupOf σ ty x q' p = none := hl.symm.trans h0
      rw [listedValue_whole h0, listedValue_whole hx] at hv
      have hz := B.word hm hp good hv
      exact ⟨(lookupOf_same laws ty z o q p hz).trans h0, listedValue_same laws ty z o q p hz⟩
    | some k =>
      obtain ⟨k, y⟩ := k
      have hx : lookupOf σ ty x q' p = some (k, y) := hl.symm.trans h0
      have h1 := B.admits hm hp good ((lookupOf_bit h0).trans (lookupOf_bit hx).symm)
      rw [← h0]
      exact lookupOf_admits laws ty o z q p h0 h1.symm
  exact ⟨hs, hw base⟩

/-- What the observation below a step keeps, as the steps above it use it. -/
def Keeps (check : Bool) (M : Bool → σ.Ty → Owned → Owned → Owned → Prop) (idx : String → Option Int) (o : ObservationPath) : Prop :=
  ∀ (base : Path) (ty : σ.Ty) (a b c : Option Owned), Near check M ty a b c →
    observePath σ idx o base ty a false = observePath σ idx o base ty b false →
    ClearParts check a base (observePath σ idx o base ty a false) →
      observePath σ idx o base ty c false = observePath σ idx o base ty a false

/-- A content observed as an absent one has no value below it observed, so
another with its tag and number of parts is observed so too. -/
theorem observe_absent (laws : StateLaws σ) {a c : Owned} (hh : SameHeader a c) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (h : observePath σ idx o base ty (some a) false = observePath σ idx o base ty none false) :
    observePath σ idx o base ty (some c) false = observePath σ idx o base ty none false := by
  have layout : ∀ q, layoutWords σ false base ty (some a) q = [] →
      SameLayout σ ty a c q ∧ layoutWords σ false base ty (some c) q = [] := by
    intro q h0
    have none_ : layoutPaths σ ty a q = [] := List.map_eq_nil_iff.1 h0
    obtain ⟨hs, hw⟩ := layout_listed laws hh.1 hh.2 (q := q) (ty := ty) fun p hp => by
      rw [none_] at hp
      cases hp
    exact ⟨hs, (hw base).trans h0⟩
  have front : ∀ {D R R' : List ObservedPart} {m m' : ObservedPart}, (∀ p ∈ D, p.descriptor = true) →
      m.descriptor = false → m'.descriptor = false → D ++ m :: R = m' :: R' → D = [] ∧ m = m' ∧ R = R' := by
    intro D R R' m m' hD hm hm' h
    exact words_divide (D' := []) hD (fun _ h => nomatch h) hm hm' h
  cases o with
  | nil =>
    rw [observe_nil, observe_nil] at h
    exact nomatch congrArg ObservedPart.value (List.cons.inj h).1
  | cons s o =>
    cases s with
    | field f =>
      cases hf : σ.field ty f with
      | none => rw [step_field_none idx f o base ty _ false hf, step_field_none idx f o base ty _ false hf]
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [step_field idx f o base ty el k _ false hf, step_field idx f o base ty el k _ false hf] at h
        have h : observePath σ idx o (base ++ [k]) el (a.at? [k]) false = [absentPart base] := h
        obtain ⟨p, rest, he, hp⟩ := observe_first idx o (base ++ [k]) el (a.at? [k])
        rw [he] at h
        rw [(List.cons.inj h).1] at hp
        exact (not_below base k [] hp).elim
    | payload u f =>
      rw [step_payload, step_payload] at h ⊢
      have ht : a.tag? = none := map_ofNat_inj (congrArg ObservedPart.number (List.cons.inj h).1)
      have hc : (some c).bind Owned.tag? = none := hh.1.symm.trans ht
      rw [hc]
      rfl
    | index z =>
      cases he : σ.element ty with
      | none => rw [step_index_none idx z o base ty _ false he, step_index_none idx z o base ty _ false he]
      | some el =>
        rw [step_index idx z o base ty el _ false he, step_index idx z o base ty el _ false he] at h ⊢
        have hs : slotOf σ false ty (some a) z = none ∧ layoutWords σ false base ty (some a) (.slot z) = [] := by
          cases hk : slotOf σ false ty (some a) z with
          | none =>
            rw [hk] at h
            exact ⟨rfl, (front (layoutWords_descriptor false base ty _ _) rfl rfl h).1⟩
          | some k =>
            rw [hk] at h
            exact nomatch congrArg ObservedPart.number (front (layoutWords_descriptor false base ty _ _) rfl rfl h).2.1
        obtain ⟨same, words⟩ := layout _ hs.2
        have hk : slotOf σ false ty (some c) z = none := (show σ.slot ty c z = _ from same.2.symm).trans hs.1
        rw [words, hk]
        rfl
    | every =>
      rw [step_every, step_every] at h ⊢
      obtain ⟨h1, h2, _⟩ := front (layoutWords_descriptor false base ty _ _) rfl rfl h
      obtain ⟨same, words⟩ := layout _ h1
      have hn : countOf σ false ty (some a) = none := congrArg ObservedPart.number h2
      have hk : countOf σ false ty (some c) = none := (show σ.measure ty "len" c = _ from same.2.2.symm).trans hn
      rw [words, hk]
      rfl
    | group sel =>
      have empty : positionWords σ idx false base ty none sel = [] := by cases sel <;> rfl
      rw [step_group, step_group, empty] at h ⊢
      have hs : positionsOf σ idx false ty (some a) sel = none ∧
          positionWords σ idx false base ty (some a) sel = [] := by
        cases hk : positionsOf σ idx false ty (some a) sel with
        | none =>
          rw [hk] at h
          exact ⟨rfl, (front (positionWords_descriptor idx false base ty _ sel) rfl rfl h).1⟩
        | some ks =>
          rw [hk] at h
          exact nomatch congrArg ObservedPart.typed
            (front (positionWords_descriptor idx false base ty _ sel) rfl rfl h).2.1
      have hc : positionsOf σ idx false ty (some c) sel = none ∧
          positionWords σ idx false base ty (some c) sel = [] := by
        cases sel with
        | interval => exact hs
        | _ =>
          obtain ⟨same, words⟩ := layout _ hs.2
          exact ⟨(group_slots same).symm.trans hs.1, words⟩
      rw [hc.1, hc.2]
      rfl
    | measure m =>
      rw [step_measure, step_measure] at h ⊢
      obtain ⟨h1, h2, _⟩ := front (layoutWords_descriptor false base ty _ _) rfl rfl h
      obtain ⟨same, words⟩ := layout _ h1
      rw [words]
      simp only [Option.bind_some] at h2 ⊢
      rw [← same.2.1, ← same.2.2]
      exact congrArg (fun p => [p]) h2
    | missing => rw [observe_missing, observe_missing]

/-- An element of the third content is observed as the first content's at that
position, where that one is observed as an element of the second, at whatever
position. -/
theorem index_blend (laws : StateLaws σ) (B : Blend σ check M) {o : ObservationPath} (ih : Keeps check M idx o) (projected : Bool)
    (base : Path) (ty : σ.Ty) {a b c : Owned} (hm : M projected ty a b c) (i j : Int)
    (h : observePath σ idx (.index i :: o) base ty (some a) projected =
      observePath σ idx (.index j :: o) base ty (some b) projected)
    (clear : ClearParts check (some a) base (observePath σ idx (.index i :: o) base ty (some a) projected)) :
    observePath σ idx (.index i :: o) base ty (some c) projected =
      observePath σ idx (.index i :: o) base ty (some a) projected := by
  have hh := B.head hm
  cases he : σ.element ty with
  | none => rw [step_index_none idx i o base ty _ projected he, step_index_none idx i o base ty _ projected he]
  | some el =>
    rw [step_index idx i o base ty el (some a) projected he] at clear
    rw [step_index idx i o base ty el (some a) projected he, step_index idx j o base ty el (some b) projected he] at h
    rw [step_index idx i o base ty el (some a) projected he, step_index idx i o base ty el (some c) projected he]
    have h := congrArg (fun l => l ++ ([] : List ObservedPart)) h
    obtain ⟨h1, h2, h3⟩ := slotTail_divide (layoutWords_descriptor projected base ty _ _)
      (layoutWords_descriptor projected base ty _ _) h
    have hw : layoutWords σ projected base ty (some c) (.slot i) =
          layoutWords σ projected base ty (some a) (.slot i) ∧
        slotOf σ projected ty (some c) i = slotOf σ projected ty (some a) i := by
      cases projected with
      | true =>
        refine ⟨rfl, ?_⟩
        show (if 0 ≤ i ∧ i.toNat < c.partCount then some i.toNat else none) =
          (if 0 ≤ i ∧ i.toNat < a.partCount then some i.toNat else none)
        rw [hh.2]
      | false =>
        obtain ⟨hs, hw⟩ := layout_blend laws B hm base _ _ h1 clear.left
        exact ⟨hw, hs.2.symm⟩
    rw [hw.1, hw.2]
    cases hs : slotOf σ projected ty (some a) i with
    | none => rfl
    | some k =>
      have hc := h3 k hs
      rw [List.append_nil, List.append_nil] at hc
      simp only [slotTail, Option.bind_some]
      rw [hs] at clear
      simp only [slotTail, Option.bind_some] at clear
      obtain ⟨good, next⟩ := clear.right.tail.down
      rw [ih _ _ _ _ _ (B.slot hm he good) hc next]

/-- `index_blend` for elements a selector names by their slots. -/
theorem stored_blend (B : Blend σ check M) {o : ObservationPath} (ih : Keeps check M idx o) (projected : Bool) (base : Path)
    (ty : σ.Ty) {a b c : Owned} (hm : M projected ty a b c) (i j : Nat)
    (h : storedParts σ idx o base ty (some a) projected i = storedParts σ idx o base ty (some b) projected j)
    (clear : ClearParts check (some a) base (storedParts σ idx o base ty (some a) projected i)) :
    storedParts σ idx o base ty (some c) projected i = storedParts σ idx o base ty (some a) projected i := by
  cases he : σ.element ty with
  | none => rw [stored_none idx o base ty _ projected i he, stored_none idx o base ty _ projected i he]
  | some el =>
    rw [stored_some idx o base ty el (some a) projected i he] at clear
    rw [stored_some idx o base ty el (some a) projected i he, stored_some idx o base ty el (some b) projected j he] at h
    rw [stored_some idx o base ty el (some c) projected i he, stored_some idx o base ty el (some a) projected i he]
    have h := congrArg (fun l => l ++ ([] : List ObservedPart)) h
    obtain ⟨_, h3⟩ := tail_divide h
    have hc : storedOf projected (some c) i = storedOf projected (some a) i := by
      unfold storedOf
      simp only [Option.bind_some, (B.head hm).2]
    rw [hc]
    cases hs : storedOf projected (some a) i with
    | none => rfl
    | some k =>
      have hk := h3 k hs
      rw [List.append_nil, List.append_nil] at hk
      simp only [slotTail, Option.bind_some]
      rw [hs] at clear
      simp only [slotTail, Option.bind_some] at clear
      obtain ⟨good, next⟩ := clear.tail.down
      rw [ih _ _ _ _ _ (B.slot hm he good) hk next]

theorem selected_blend (laws : StateLaws σ) (B : Blend σ check M) {o : ObservationPath} (ih : Keeps check M idx o)
    (projected : Bool) (base : Path) (ty : σ.Ty) {a b c : Owned} (hm : M projected ty a b c) (sel : SRowSelection)
    (i j : Nat)
    (h : selectedParts σ idx o base ty (some a) projected sel i =
      selectedParts σ idx o base ty (some b) projected sel j)
    (clear : ClearParts check (some a) base (selectedParts σ idx o base ty (some a) projected sel i)) :
    selectedParts σ idx o base ty (some c) projected sel i = selectedParts σ idx o base ty (some a) projected sel i := by
  cases sel with
  | interval => exact index_blend idx laws B ih projected base ty hm _ _ h clear
  | _ => exact stored_blend idx B ih projected base ty hm i j h clear

/-- Where the first two contents are observed alike, so is the third. -/
theorem observe_blend (laws : StateLaws σ) (B : Blend σ check M) : ∀ o : ObservationPath, Divides o →
    ∀ (projected : Bool) (base : Path) (ty : σ.Ty) (a b c : Owned),
      (projected = true → (σ.element ty).isSome = true ∧ a.partCount = b.partCount) → M projected ty a b c →
      observePath σ idx o base ty (some a) projected = observePath σ idx o base ty (some b) projected →
      ClearParts check (some a) base (observePath σ idx o base ty (some a) projected) →
        observePath σ idx o base ty (some c) projected = observePath σ idx o base ty (some a) projected := by
  intro o
  induction o with
  | nil =>
    intro _ projected base ty a b c hp hm h clear
    cases projected with
    | false =>
      rw [observe_nil, observe_nil] at h
      have hv : a = b := Option.some.inj (congrArg ObservedPart.value (List.cons.inj h).1)
      subst hv
      rw [B.whole hm]
    | true =>
      obtain ⟨some_, hn⟩ := hp rfl
      obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 some_
      have hc : c.partCount = a.partCount := (B.head hm).2.symm
      rw [observe_elements idx base ty el a he, observe_elements idx base ty el b he, ← hn] at h
      rw [observe_elements idx base ty el a he, observe_elements idx base ty el c he, hc]
      refine List.map_congr_left fun k hk => ?_
      have hv : a.at? [k] = b.at? [k] := congrArg ObservedPart.value (List.map_inj_left.1 h k hk)
      rw [observe_elements idx base ty el a he] at clear
      have good : check = true → a.unmapped [k] = true := clear.mapped hk rfl
      rw [B.elements hm some_ good hv]
  | cons s o ih =>
    intro hd projected base ty a b c hp hm h clear
    have hh := B.head hm
    have below : Divides o → Keeps check M idx o := by
      intro hd base ty a b c near h clear
      rcases near with rfl | rfl | ⟨u, w, rfl, rfl, rfl, same⟩ | ⟨u, v, w, rfl, rfl, rfl, hm | ⟨off, hm⟩⟩
      · rfl
      · exact h.symm
      · exact (observe_absent idx laws same o base ty h).trans h.symm
      · exact ih hd false base ty u v w (fun h => nomatch h) hm h clear
      · exact (ih hd false base ty v u w (fun h => nomatch h) hm h.symm (fun on => nomatch off.symm.trans on)).trans h.symm
    cases s with
    | field f =>
      cases hf : σ.field ty f with
      | none => rw [step_field_none idx f o base ty _ projected hf, step_field_none idx f o base ty _ projected hf]
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [step_field idx f o base ty el k _ projected hf, step_field idx f o base ty el k _ projected hf] at h ⊢
        rw [step_field idx f o base ty el k _ projected hf] at clear
        simp only [Option.isSome_some, ite_true, Option.bind_some] at clear
        obtain ⟨good, next⟩ := clear.down
        exact below hd _ _ _ _ _ (B.field hm hf good) h next
    | payload u f =>
      rw [step_payload] at clear
      have restClear := clear.tail
      rw [step_payload, step_payload] at h ⊢
      have h := List.cons.inj h
      have ht : (some a).bind Owned.tag? = (some b).bind Owned.tag? :=
        map_ofNat_inj (congrArg ObservedPart.number h.1)
      have hc : (some c).bind Owned.tag? = (some a).bind Owned.tag? := hh.1.symm
      have h2 := h.2
      rw [← ht] at h2
      rw [hc]
      cases hv : σ.variants ty with
      | none => rfl
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none => rfl
        | some r =>
          obtain ⟨k, el⟩ := r
          rw [hv, hf] at h2 restClear
          dsimp only at h2 restClear ⊢
          split
          · next hc' =>
            obtain ⟨some_, is⟩ := Bool.and_eq_true_iff.1 hc'
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 some_
            rw [ite_eq_left hc', ite_eq_left hc'] at h2
            rw [ite_eq_left hc'] at restClear
            obtain ⟨good, next⟩ := restClear.down
            rw [show observePath σ idx o (base ++ [k]) el ((some c).bind fun a => a.at? [k]) false =
              observePath σ idx o (base ++ [k]) el ((some a).bind fun a => a.at? [k]) false from
                below hd _ _ _ _ _ (B.payload hm hv hf ((beq_iff_eq.1 is).trans hn) (hc.trans hn) good) h2 next]
          · rfl
    | index z => exact index_blend idx laws B (below hd) projected base ty hm z z h clear
    | every =>
      have hdiv := observe_divides (σ := σ) idx o hd
      have hk := below (noGroup_divides hd)
      rw [step_every] at clear
      rw [step_every, step_every] at h ⊢
      obtain ⟨h1, h2, h3⟩ := words_divide (layoutWords_descriptor projected base ty _ _)
        (layoutWords_descriptor projected base ty _ _) rfl rfl h
      have hn : countOf σ projected ty (some a) = countOf σ projected ty (some b) := congrArg ObservedPart.number h2
      have hw : layoutWords σ projected base ty (some c) (.measure "len") =
          layoutWords σ projected base ty (some a) (.measure "len") ∧
          countOf σ projected ty (some c) = countOf σ projected ty (some a) := by
        cases projected with
        | true =>
          refine ⟨rfl, ?_⟩
          show some (Int.ofNat c.partCount) = some (Int.ofNat a.partCount)
          rw [hh.2]
        | false =>
          obtain ⟨hs, hw⟩ := layout_blend laws B hm base _ _ h1 clear.left
          exact ⟨hw, hs.2.2.symm⟩
      rw [← hn] at h3
      rw [hw.1, hw.2]
      have he := range_divides
        (fun k => index_divides idx hdiv projected base ty (some a) (some b) (Int.ofNat k) (Int.ofNat k))
        _ [] [] (by rw [h3])
      rw [flatMap_eq fun k hr => index_blend idx laws B hk projected base ty hm _ _ (he k hr) (clear.right.tail.each hr)]
    | group sel =>
      have hdiv := observe_divides (σ := σ) idx o hd
      have hk := below (noGroup_divides hd)
      rw [step_group] at clear
      rw [step_group, step_group] at h ⊢
      have hw : positionWords σ idx projected base ty (some a) sel = positionWords σ idx projected base ty (some b) sel →
          positionWords σ idx projected base ty (some c) sel = positionWords σ idx projected base ty (some a) sel ∧
          positionsOf σ idx projected ty (some c) sel = positionsOf σ idx projected ty (some a) sel := by
        intro h1
        cases projected with
        | true =>
          obtain ⟨he, _⟩ := hp rfl
          obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 he
          cases sel with
          | interval => exact ⟨rfl, rfl⟩
          | _ => exact ⟨rfl, (laws.projection_row_slots ty el a c _ idx he hh.2).symm⟩
        | false =>
          cases sel with
          | interval => exact ⟨rfl, rfl⟩
          | _ =>
            obtain ⟨hs, hw⟩ := layout_blend laws B hm base _ _ h1 clear.left
            exact ⟨hw, (group_slots hs).symm⟩
      have ha := positionWords_descriptor (σ := σ) idx projected base ty (some a) sel
      have hb := positionWords_descriptor (σ := σ) idx projected base ty (some b) sel
      cases hka : positionsOf σ idx projected ty (some a) sel with
      | none =>
        rw [hka] at h hw clear
        cases hkb : positionsOf σ idx projected ty (some b) sel with
        | none =>
          rw [hkb] at h
          obtain ⟨h1, _, _⟩ := words_divide ha hb rfl rfl h
          rw [(hw h1).1, (hw h1).2]
        | some l' =>
          rw [hkb] at h
          obtain ⟨_, h2, _⟩ := words_divide ha hb rfl rfl h
          exact nomatch congrArg ObservedPart.typed h2
      | some l =>
        rw [hka] at h hw clear
        cases hkb : positionsOf σ idx projected ty (some b) sel with
        | none =>
          rw [hkb] at h
          obtain ⟨_, h2, _⟩ := words_divide ha hb rfl rfl h
          exact nomatch congrArg ObservedPart.typed h2
        | some l' =>
          rw [hkb] at h
          obtain ⟨h1, _, h3⟩ := words_divide ha hb rfl rfl h
          rw [(hw h1).1, (hw h1).2]
          dsimp only
          have he := group_divides
            (fun i j => selected_divides idx hdiv projected base ty (some a) (some b) sel i j)
            (fun i => selected_nonempty idx sel i o base ty (some a) projected) l l' h3
          rw [flatMap_eq fun i hi => by
            obtain ⟨j, hj⟩ := he i hi
            exact selected_blend idx laws B hk projected base ty hm sel _ _ hj (clear.right.tail.each hi)]
    | measure m =>
      cases projected with
      | true =>
        rw [step_length, step_length]
        show [{ absentPart base with number := some (Int.ofNat c.partCount), backed := false, typed := m == "len" }] =
          [{ absentPart base with number := some (Int.ofNat a.partCount), backed := false, typed := m == "len" }]
        rw [hh.2]
      | false =>
        rw [step_measure] at clear
        rw [step_measure, step_measure] at h ⊢
        obtain ⟨h1, _, _⟩ := words_divide (layoutWords_descriptor false base ty _ _)
          (layoutWords_descriptor false base ty _ _) rfl rfl h
        obtain ⟨hs, hw⟩ := layout_blend laws B hm base _ _ h1 clear.left
        rw [hw]
        simp only [Option.bind_some]
        rw [hs.2.1, hs.2.2]
    | missing => rw [observe_missing, observe_missing]

/-- A mix with the first content's tag and number of parts is so related. -/
theorem mix_blend : Blend σ false fun _ _ a b c => Mix a b c ∧ SameHeader a c := by
  have near : ∀ {ty : σ.Ty} {a b c : Option Owned}, OMix a b c →
      Near false (fun _ _ a b c => Mix a b c ∧ SameHeader a c) ty a b c := by
    intro ty a b c h
    rcases h with h | h | ⟨u, v, w, ha, hb, hc, hm⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr (.inr ⟨u, v, w, ha, hb, hc, ?_⟩))
      rcases hm.header with hh | hh
      · exact .inl ⟨hm, hh⟩
      · exact .inr ⟨rfl, hm.symm, hh⟩
  exact {
    head := fun h => h.2
    whole := fun h => h.1.self rfl
    elements := fun h _ _ e => h.1.at_same e
    word := fun h _ _ e => h.1.at_same e
    admits := fun h _ _ e => mix_admits (h.1.at _) e
    field := fun h _ _ => near (h.1.at _)
    payload := fun h _ _ _ _ _ => near (h.1.at _)
    slot := fun h _ _ => near (h.1.at _) }

/-- Where two contents are observed alike, so is every mix of them. -/
theorem observe_mix (laws : StateLaws σ) (o : ObservationPath) (hd : Divides o) (projected : Bool) (base : Path)
    (ty : σ.Ty) (a b c : Owned) (hp : projected = true → (σ.element ty).isSome = true ∧ a.partCount = b.partCount)
    (hm : Mix a b c)
    (h : observePath σ idx o base ty (some a) projected = observePath σ idx o base ty (some b) projected) :
    observePath σ idx o base ty (some c) projected = observePath σ idx o base ty (some a) projected := by
  rcases hm.header with hh | hh
  · exact observe_blend idx laws mix_blend o hd projected base ty a b c hp ⟨hm, hh⟩ h (fun on => nomatch on)
  · exact (observe_blend idx laws mix_blend o hd projected base ty b a c (fun he => ⟨(hp he).1, (hp he).2.symm⟩)
      ⟨hm.symm, hh⟩ h.symm (fun on => nomatch on)).trans h.symm

/-! ## The regions of a formal -/

theorem divides_append : ∀ (o o' : ObservationPath), (∀ s ∈ o, s ≠ .every ∧ ∀ sel, s ≠ .group sel) →
    Divides o' → Divides (o ++ o')
  | [], _, _, h => h
  | s :: o, o', hs, h => by
    have ih := divides_append o o' (fun s hm => hs s (List.mem_cons_of_mem _ hm)) h
    have h0 := hs s List.mem_cons_self
    cases s with
    | every => exact absurd rfl h0.1
    | group sel => exact absurd rfl (h0.2 sel)
    | _ => exact ih

/-- The steps a term's observation takes are no group, where its positions
are none. -/
theorem term_noGroup (pos : Term → ObservationStep) (hpos : ∀ t sel, pos t ≠ .group sel) :
    ∀ t : Term, NoGroup (t.observation pos)
  | .deref _, sel, hs => by simp [Term.observation] at hs
  | .field t _, sel, hs => by
    simp [Term.observation] at hs
    exact term_noGroup pos hpos t sel hs
  | .payload t _ _, sel, hs => by
    simp [Term.observation] at hs
    exact term_noGroup pos hpos t sel hs
  | .index t i, sel, hs => by
    simp only [Term.observation, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact term_noGroup pos hpos t sel hs
    · exact hpos i sel hs.symm
  | .measure t _, sel, hs => by
    simp [Term.observation] at hs
    exact term_noGroup pos hpos t sel hs
  | .lit .., sel, hs => by simp [Term.observation] at hs
  | .flt .., sel, hs => by simp [Term.observation] at hs
  | .name _, sel, hs => by simp [Term.observation] at hs
  | .entry _, sel, hs => by simp [Term.observation] at hs
  | .row .., sel, hs => by simp [Term.observation] at hs
  | .add .., sel, hs => by simp [Term.observation] at hs
  | .sub .., sel, hs => by simp [Term.observation] at hs
  | .mul .., sel, hs => by simp [Term.observation] at hs

/-- Each region of a formal can be divided: a row's has one selection between
two paths of single places, and a clause's has no group. -/
theorem regions_divide (d : FormalReads) (eval : Term → Option Int) (includeEntry : Bool) :
    ∀ o ∈ d.regions σ eval includeEntry, Divides o := by
  have steps : ∀ (path : SPath), ∀ s ∈ (path.map fun s => match s with
      | .field f => ObservationStep.field f
      | .payload v f => .payload v f
      | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing),
      s ≠ .every ∧ ∀ sel, s ≠ .group sel := by
    intro path s hs
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
    cases t with
    | field f => exact ⟨nofun, nofun⟩
    | payload v f => exact ⟨nofun, nofun⟩
    | index x =>
      dsimp only
      cases eval (.name x) with
      | none => exact ⟨nofun, nofun⟩
      | some z => exact ⟨nofun, nofun⟩
  have clause : ∀ (req : Bool) (uses : List ReadUse),
      ∀ o ∈ ((uses.filter fun u => includeEntry || u.selection == some false).map (ReadUse.region σ d req eval)),
        Divides o := by
    intro req uses o ho
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 ho
    apply noGroup_divides
    apply term_noGroup
    intro t sel
    split
    · unfold keptStep
      split
      · exact fun h => nomatch h
      · split <;> exact fun h => nomatch h
    · exact fun h => nomatch h
  intro o ho
  rcases List.mem_append.1 ho with ho | ho
  · rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 ho
      have plain := divides_append _ [] (steps r.suffix) True.intro
      rw [List.append_nil] at plain
      have single := fun sel hs => (steps r.suffix (.group sel) hs).2 sel rfl
      unfold RowRegion.region
      dsimp only
      rw [List.append_assoc]
      refine divides_append _ _ (steps r.path) ?_
      cases r.selection with
      | whole => exact plain
      | measure m => exact plain
      | _ => exact single
    · exact clause true _ o ho
  · exact clause false _ o ho

end StateProof

open StateProof

/-- STATE-5's overlay leaves a formal's observations of a content those of
the content it takes the changed places from. -/
theorem headerOverlayObserved : HeaderOverlayObserved := by
  intro σ st d memo entry ty o x pats laws hp h
  unfold headerOverlay
  induction pats generalizing o with
  | nil => exact h
  | cons pat pats ih =>
    have hm := overlayPlace_mix (σ := σ) d.mode.isSome o x ty pat
    rw [List.foldl_cons]
    refine ih _ (fun he => ⟨(hp he).1, ?_⟩) ?_
    · rcases hm.header with hh | hh
      · exact hh.2.symm.trans (hp he).2
      · exact hh.2.symm
    · refine Eq.trans ?_ h
      unfold observedEach at h ⊢
      dsimp only at h ⊢
      refine List.map_congr_left fun path hpath => ?_
      exact observe_mix _ laws path (regions_divide d _ _ path hpath) _ [] ty o x _ hp hm
        (List.map_inj_left.1 h path hpath)

end Kernel
