import Whitefoot.StateProof.Selections

/-!
# The observations of an overlay (#1742)

A loop's header overlays the content on entering the loop with the places the
loop writes, taken from the content of the current iteration [STATE-5].
`headerOverlayObserved` says that where a formal's regions observe the two
contents alike, they observe the overlay so too.

The overlay follows the written path at its types, and an observation follows
a region at its own. The two can reach one part at different types, as two
variants may keep a field each in one part. So the first half describes the
overlay without types: each part of it is one content's or the other's, or
mixes the two contents' parts (`Mix`, `overlayAt_mix`). The second half shows
that every such mix is observed as the two contents are (`observe_mix`).

An observation of several elements is one list, so equal lists have to be
divided into the elements' own. `observe_divides` does it from the front, with
any rest behind the list. The list of a group does not give its number of
elements, so a group is divided only where nothing follows it, which is where
the regions have one (`regions_divide`).
-/

namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## Contents that mix two others -/

/-- A content each of whose parts is taken from `o` or from `x`, or mixes the
two where both have a value there. Its own tag and number of parts are those
of one of them; the other may have no parts at all, as an overlay empties a
part of the entering content where the later content has none. -/
inductive Mix : Owned → Owned → Owned → Prop where
  | left (o x : Owned) : Mix o x o
  | right (o x : Owned) : Mix o x x
  | parts (o x : Owned) (hp : Bool) (t : Nat) (ps : Parts)
      (head : (∃ qs, o = .agg hp t qs ∧ qs.length = ps.length) ∨
        ∃ qs, x = .agg hp t qs ∧ qs.length = ps.length)
      (one : ∀ i, o.at? [i] = none ∨ x.at? [i] = none →
        (Owned.agg hp t ps).at? [i] = o.at? [i] ∨ (Owned.agg hp t ps).at? [i] = x.at? [i])
      (both : ∀ i a b, o.at? [i] = some a → x.at? [i] = some b →
        ∃ c, (Owned.agg hp t ps).at? [i] = some c)
      (mixed : ∀ i a b c, o.at? [i] = some a → x.at? [i] = some b →
        (Owned.agg hp t ps).at? [i] = some c → Mix a b c) :
      Mix o x (.agg hp t ps)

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
  | parts o x hp t ps head one both _ ih =>
    exact .parts x o hp t ps head.symm (fun i hi => (one i hi.symm).symm)
      (fun i a b ha hb => both i b a hb ha) (fun i a b c ha hb hc => ih i b a c hb ha hc)

theorem Mix.header {o x z : Owned} (h : Mix o x z) : SameHeader o z ∨ SameHeader x z := by
  cases h with
  | left => exact .inl ⟨rfl, rfl⟩
  | right => exact .inr ⟨rfl, rfl⟩
  | parts _ _ hp t ps head _ _ _ =>
    rcases head with ⟨qs, rfl, hn⟩ | ⟨qs, rfl, hn⟩
    · exact .inl ⟨rfl, hn⟩
    · exact .inr ⟨rfl, hn⟩

theorem at_part (hp : Bool) (t : Nat) (ps : Parts) (i : Nat) :
    (Owned.agg hp t ps).at? [i] = (ps.get? i).join := by
  cases hg : ps.get? i with
  | none => simp [Owned.at?, hg]
  | some o => cases o <;> simp [Owned.at?, hg]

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

/-- What mixes a content with itself is that content. -/
theorem Mix.self {o x z : Owned} (h : Mix o x z) : o = x → z = o := by
  induction h with
  | left => exact fun _ => rfl
  | right => exact fun h => h.symm
  | parts o x hp t ps head one both _ ih =>
    intro he
    subst he
    obtain ⟨qs, hq, hn⟩ : ∃ qs, o = .agg hp t qs ∧ qs.length = ps.length := by
      rcases head with h | h <;> exact h
    have hi : ∀ i, (Owned.agg hp t ps).at? [i] = o.at? [i] := by
      intro i
      cases ha : o.at? [i] with
      | none =>
        rcases one i (.inl ha) with h | h <;> rw [h, ha]
      | some a =>
        obtain ⟨c, hc⟩ := both i a a ha ha
        rw [hc, ih i a a c ha ha hc rfl]
    subst hq
    rw [parts_ext ps qs hn.symm fun i => by
      rw [← at_part hp t ps i, ← at_part hp t qs i]
      exact hi i]

theorem Mix.step {o x z : Owned} (h : Mix o x z) (i : Nat) :
    OMix (o.at? [i]) (x.at? [i]) (z.at? [i]) := by
  cases h with
  | left => exact .inl rfl
  | right => exact .inr (.inl rfl)
  | parts _ _ hp t ps _ one both mixed =>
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

/-! ### The overlay is a mix -/

/-- Setting one part to what mixes the two contents' parts there mixes them. -/
theorem Mix.setPart {o x z : Owned} {i : Nat} {v : Option Owned} (h : o.setAt [i] v = some z)
    (hv : OMix (o.at? [i]) (x.at? [i]) v) : Mix o x z := by
  have hshape := setAt_shape h
  have hself : z.at? [i] = v := (setAt_reads [] i o z v h).1
  obtain ⟨hp, t, ps, ps', rfl, hs, rfl⟩ := WinFacts.setAt_one h
  have hother : ∀ j, j ≠ i → (Owned.agg hp t ps').at? [j] = (Owned.agg hp t ps).at? [j] := by
    intro j hj
    rw [at_part, at_part, WinFacts.get?_set?_ne ps i v ps' j hs hj]
  refine .parts _ _ hp t ps' (.inl ⟨ps, rfl, hshape.2⟩) ?_ ?_ ?_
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

/-- What `Parts.overlayWith` gives at one index. -/
def overlayOne (k : Owned → Owned → Owned) : Option Owned → Option Owned → Option Owned
  | some a, some b => some (k a b)
  | _, r => r

theorem overlayOne_none (k : Owned → Owned → Owned) (r : Option Owned) : overlayOne k r none = none := by
  cases r <;> rfl

theorem overlayWith_get (k : Owned → Owned → Owned) : ∀ (ps qs : Parts) (i : Nat),
    ((Parts.overlayWith k ps qs).get? i).join = overlayOne k (ps.get? i).join (qs.get? i).join
  | .nil, .nil, _ => by simp [Parts.overlayWith, Parts.get?, overlayOne]
  | .nil, .vacant q, i => by
    rw [show Parts.overlayWith k .nil (.vacant q) = .vacant q by simp [Parts.overlayWith]]
    simp [Parts.get?, overlayOne]
  | .nil, .full b q, i => by
    rw [show Parts.overlayWith k .nil (.full b q) = .full b q by simp [Parts.overlayWith]]
    simp [Parts.get?, overlayOne]
  | .vacant p, .nil, i => by
    rw [show Parts.overlayWith k (.vacant p) .nil = .nil by simp [Parts.overlayWith]]
    simp [Parts.get?, overlayOne_none]
  | .full a p, .nil, i => by
    rw [show Parts.overlayWith k (.full a p) .nil = .nil by simp [Parts.overlayWith]]
    simp [Parts.get?, overlayOne_none]
  | .vacant _, .vacant _, 0 => by simp [Parts.overlayWith, Parts.get?, overlayOne]
  | .vacant _, .full _ _, 0 => by simp [Parts.overlayWith, Parts.get?, overlayOne]
  | .full _ _, .vacant _, 0 => by simp [Parts.overlayWith, Parts.get?, overlayOne]
  | .full _ _, .full _ _, 0 => by simp [Parts.overlayWith, Parts.get?, overlayOne]
  | .vacant p, .vacant q, i + 1 => by
    simpa only [Parts.overlayWith, Parts.get?] using overlayWith_get k p q i
  | .vacant p, .full _ q, i + 1 => by
    simpa only [Parts.overlayWith, Parts.get?] using overlayWith_get k p q i
  | .full _ p, .vacant q, i + 1 => by
    simpa only [Parts.overlayWith, Parts.get?] using overlayWith_get k p q i
  | .full _ p, .full _ q, i + 1 => by
    simpa only [Parts.overlayWith, Parts.get?] using overlayWith_get k p q i

theorem overlayWith_length (k : Owned → Owned → Owned) : ∀ ps qs : Parts,
    (Parts.overlayWith k ps qs).length = qs.length
  | .nil, .nil => by simp [Parts.overlayWith]
  | .nil, .vacant _ => by simp [Parts.overlayWith]
  | .nil, .full _ _ => by simp [Parts.overlayWith]
  | .vacant _, .nil => by simp [Parts.overlayWith]
  | .full _ _, .nil => by simp [Parts.overlayWith]
  | .vacant p, .vacant q => by simp [Parts.overlayWith, Parts.length, overlayWith_length k p q]
  | .vacant p, .full _ q => by simp [Parts.overlayWith, Parts.length, overlayWith_length k p q]
  | .full _ p, .vacant q => by simp [Parts.overlayWith, Parts.length, overlayWith_length k p q]
  | .full _ p, .full _ q => by simp [Parts.overlayWith, Parts.length, overlayWith_length k p q]

/-- The elements of two sequences, each pair mixed, under the later one's tag. -/
theorem overlayWith_mix (k : Owned → Owned → Owned) (hk : ∀ a b, Mix a b (k a b)) (h1 h2 : Bool) (t1 t2 : Nat)
    (ps qs : Parts) : Mix (.agg h1 t1 ps) (.agg h2 t2 qs) (.agg h2 t2 (Parts.overlayWith k ps qs)) := by
  refine .parts _ _ h2 t2 _ (.inr ⟨qs, rfl, (overlayWith_length k ps qs).symm⟩) ?_ ?_ ?_
  · intro i hi
    right
    rw [at_part, at_part] at hi
    rw [at_part, at_part, overlayWith_get]
    rcases hi with h | h
    · rw [h]
      rfl
    · rw [h, overlayOne_none]
  · intro i a b ha hb
    rw [at_part] at ha hb
    exact ⟨k a b, by rw [at_part, overlayWith_get, ha, hb]; rfl⟩
  · intro i a b c ha hb hc
    rw [at_part] at ha hb hc
    rw [overlayWith_get, ha, hb] at hc
    cases hc
    exact hk a b

/-- One part overlaid. Where the later content has no value there, an integer
for one, the part is emptied, and the result is neither content. -/
theorem overlayPart_mix (o x : Owned) (i : Nat) (k : Owned → Owned → Owned) (hk : ∀ a b, Mix a b (k a b)) :
    Mix o x (overlayPart o x i k) := by
  have set : ∀ v, OMix (o.at? [i]) (x.at? [i]) v → Mix o x ((o.setAt [i] v).getD o) := by
    intro v hv
    cases hs : o.setAt [i] v with
    | none => exact .left o x
    | some z => exact .setPart hs hv
  unfold overlayPart
  cases ha : o.at? [i] with
  | none => exact set _ (.inr (.inl rfl))
  | some a =>
    cases hb : x.at? [i] with
    | none => exact set none (.inr (.inl hb.symm))
    | some b => exact set _ (.inr (.inr ⟨a, b, k a b, ha, hb, rfl, hk a b⟩))

/-- A header's overlay by one written path mixes the two contents [STATE-5]. -/
theorem overlayAt_mix : ∀ (pat : SPath) (projected : Bool) (o x : Owned) (ty : σ.Ty),
    Mix o x (overlayAt σ projected o x ty pat)
  | [], _, o, x, _ => by
    rw [overlayAt]
    exact .right o x
  | .field f :: rest, _, o, x, ty => by
    rw [overlayAt]
    cases σ.field ty f with
    | none => exact .left o x
    | some p =>
      obtain ⟨i, ty'⟩ := p
      exact overlayPart_mix o x i _ fun a b => overlayAt_mix rest false a b ty'
  | .payload vn f :: rest, _, o, x, ty => by
    rw [overlayAt]
    cases σ.payloadField ty vn f with
    | none => exact .left o x
    | some p =>
      obtain ⟨i, ty'⟩ := p
      exact overlayPart_mix o x i _ fun a b => overlayAt_mix rest false a b ty'
  | .index _ :: rest, projected, o, x, ty => by
    rw [overlayAt]
    dsimp only
    generalize (if projected = true then [] else σ.slotsPath ty) = pre
    cases σ.element ty with
    | none => exact .right o x
    | some ty' =>
      cases ho : o.at? pre with
      | none => exact .right o x
      | some c =>
        cases hx : x.at? pre with
        | none => cases c <;> exact .right o x
        | some d =>
          cases c
          case agg h1 t1 ps =>
            cases d
            case agg h2 t2 qs =>
              dsimp only
              have hm := overlayWith_mix (fun a b => overlayAt σ false a b ty' rest)
                (fun a b => overlayAt_mix rest false a b ty') h1 h2 t1 t2 ps qs
              cases pre with
              | nil =>
                simp only [Owned.at?, Option.some.injEq] at ho hx
                subst ho
                subst hx
                exact hm
              | cons i tail =>
                generalize Owned.agg h2 t2 (Parts.overlayWith (fun a b => overlayAt σ false a b ty' rest) ps qs) = m
                  at hm ⊢
                show Mix o x ((o.setAt (i :: tail) (some m)).getD o)
                cases hs : o.setAt (i :: tail) (some m) with
                | none => exact .left o x
                | some z => exact Mix.setPath tail i ho hx hm hs
            all_goals exact .right o x
          all_goals exact .right o x

/-! ## One step of an observation -/

/-- The words of the layout a query reads, as an observation lists them. -/
def layoutWords (σ : StateSetting) (projected : Bool) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (q : LayoutQuery) : List ObservedPart :=
  match w with
  | none => []
  | some a =>
    if projected then [] else
      (layoutPaths σ ty a q).map fun p =>
        { path := base ++ p, value := a.at? p, support := true, descriptor := true }

/-- The slot a position selects. -/
def slotOf (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (w : Option Owned) (z : Int) : Option Nat :=
  w.bind fun a =>
    if projected then
      if 0 ≤ z ∧ z.toNat < a.partCount then some z.toNat else none
    else σ.slot ty a z

/-- The slot a selector names, where a projection has it. -/
def storedOf (projected : Bool) (w : Option Owned) (k : Nat) : Option Nat :=
  w.bind fun a => if projected then (if k < a.partCount then some k else none) else some k

/-- The path of a slot. -/
def slotAt (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (k : Nat) : Path :=
  if projected then [k] else σ.toRelSetting.slotPath ty k

/-- The number of elements of a content. -/
def countOf (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (w : Option Owned) : Option Int :=
  w.bind fun a => if projected then some (Int.ofNat a.partCount) else σ.measure ty "len" a

/-- The positions a selector gives: an interval's offsets, any other
selector's slots. -/
def positionsOf (σ : StateSetting) (idx : String → Option Int) (projected : Bool) (ty : σ.Ty) (w : Option Owned)
    (sel : SRowSelection) : Option (List Nat) :=
  w.bind fun a => match sel with
    | .interval lo hi => do
      let l ← idx lo
      let h ← idx hi
      if 0 ≤ l ∧ l ≤ h then some (List.range' l.toNat (h - l).toNat) else none
    | _ => σ.rowSlots (if projected then σ.projectionTy ty else ty) a sel idx

/-- The layout words a selector reads: an interval's positions read none. -/
def positionWords (σ : StateSetting) (projected : Bool) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (sel : SRowSelection) : List ObservedPart :=
  match sel with
  | .interval .. => []
  | _ => layoutWords σ projected base ty w (.rowSlots sel)

/-- What follows the layout words of an index: the slot's mark and what lies
below it, or the mark of no slot. -/
def slotTail (base : Path) (s : Option Nat) (child : Nat → List ObservedPart) : List ObservedPart :=
  match s with
  | some k => { absentPart base with number := some (Int.ofNat k) } :: child k
  | none => [absentPart base]

variable (idx : String → Option Int)

theorem step_index (z : Int) (o : ObservationPath) (base : Path) (ty el : σ.Ty) (w : Option Owned)
    (projected : Bool) (h : σ.element ty = some el) :
    observePath σ idx (.index z :: o) base ty w projected =
      layoutWords σ projected base ty w (.slot z) ++
        slotTail base (slotOf σ projected ty w z) fun k =>
          observePath σ idx o (base ++ slotAt σ projected ty k) el (w.bind fun a => a.at? (slotAt σ projected ty k))
            false := by
  cases w with
  | none =>
    rw [observe_index_none]
    rfl
  | some a =>
    cases projected with
    | false =>
      rw [observe_index idx z o base ty el a h]
      rfl
    | true =>
      rw [observe_slot idx z o base ty el a h]
      rfl

theorem step_index_none (z : Int) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) (h : σ.element ty = none) :
    observePath σ idx (.index z :: o) base ty w projected = [absentPart base] := by
  rw [observePath]
  cases w with
  | none => rfl
  | some a =>
    simp only [h]
    rfl

theorem step_field (f : String) (o : ObservationPath) (base : Path) (ty el : σ.Ty) (k : Nat) (w : Option Owned)
    (projected : Bool) (h : σ.field ty f = some (k, el)) :
    observePath σ idx (.field f :: o) base ty w projected =
      if w.isSome then observePath σ idx o (base ++ [k]) el (w.bind fun a => a.at? [k]) false
      else [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl

theorem step_field_none (f : String) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) (h : σ.field ty f = none) :
    observePath σ idx (.field f :: o) base ty w projected = [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl

theorem step_payload (u f : String) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) :
    observePath σ idx (.payload u f :: o) base ty w projected =
      { absentPart base with number := (w.bind Owned.tag?).map Int.ofNat } ::
        (match σ.variants ty, σ.payloadField ty u f with
          | some vs, some (k, el) =>
            if ((w.bind Owned.tag?).isSome && indexIn u vs == w.bind Owned.tag?) = true
              then observePath σ idx o (base ++ [k]) el (w.bind fun a => a.at? [k]) false else []
          | _, _ => []) := by
  rw [observePath]
  cases σ.variants ty with
  | none => rfl
  | some vs =>
    cases σ.payloadField ty u f with
    | none => rfl
    | some r =>
      dsimp only
      split <;> rfl

theorem step_measure (m : String) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned) :
    observePath σ idx (.measure m :: o) base ty w false =
      layoutWords σ false base ty w (.measure m) ++
        [{ path := base ++ (w.bind fun a => σ.measurePath ty a m).getD [], number := w.bind (σ.measure ty m),
           support := (w.bind fun a => σ.measurePath ty a m).isNone,
           backed := (w.bind fun a => σ.measurePath ty a m).isSome }] := by
  rw [observePath]
  rfl

theorem step_length (m : String) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned) :
    observePath σ idx (.measure m :: o) base ty w true =
      [{ absentPart base with number := w.map fun a => Int.ofNat a.partCount, backed := false,
                              typed := m == "len" }] := by
  rw [observePath]
  rfl

theorem step_every (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool) :
    observePath σ idx (.every :: o) base ty w projected =
      layoutWords σ projected base ty w (.measure "len") ++
        ({ absentPart base with number := countOf σ projected ty w } ::
          (List.range ((countOf σ projected ty w).getD 0).toNat).flatMap fun k =>
            observePath σ idx (.index (Int.ofNat k) :: o) base ty w projected) := by
  first
    | rfl
    | (simp only [observePath]; rfl)

theorem step_group (sel : SRowSelection) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) :
    observePath σ idx (.group sel :: o) base ty w projected =
      positionWords σ projected base ty w sel ++
        (match positionsOf σ idx projected ty w sel with
          | none => [{ absentPart base with typed := false }]
          | some ks => absentPart base :: ks.flatMap fun k => selectedParts σ idx o base ty w projected sel k) := by
  first
    | rfl
    | (cases sel <;> first
        | rfl
        | (simp only [observePath]; rfl)
        | (rw [observePath]
           simp only [positionWords, positionsOf, selectedParts, storedParts, absentPart]
           rfl))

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
    (sel : SRowSelection) : ∀ p ∈ positionWords σ projected base ty w sel, p.descriptor = true := by
  cases sel with
  | interval => exact fun _ h => nomatch h
  | _ => exact layoutWords_descriptor projected base ty w _

theorem positionWords_below (projected : Bool) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (sel : SRowSelection) : ∀ p ∈ positionWords σ projected base ty w sel, base <+: p.path := by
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
      | none => exact words base _ _ _ (positionWords_below false base ty w sel) (List.prefix_refl _)
      | some ks => exact words base _ _ _ (positionWords_below false base ty w sel) (List.prefix_refl _)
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

theorem number_inj : ∀ {a b : Option Nat}, a.map Int.ofNat = b.map Int.ofNat → a = b
  | none, none, _ => rfl
  | none, some _, h => nomatch h
  | some _, none, h => nomatch h
  | some _, some _, h => congrArg some (Int.ofNat.inj (Option.some.inj h))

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
        number_inj (congrArg ObservedPart.number h.1)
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
theorem words_known (base : Path) (f g : Path → Option Owned) : ∀ l l' : List Path,
    l.map (fun p => ({ path := base ++ p, value := f p, support := true, descriptor := true } : ObservedPart)) =
      l'.map (fun p => { path := base ++ p, value := g p, support := true, descriptor := true }) →
    ∀ p ∈ l, f p = g p
  | [], _, _, _, hp => nomatch hp
  | q :: l, [], h, _, _ => nomatch h
  | q :: l, q' :: l', h, p, hp => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have hq : q = q' := List.append_cancel_left (congrArg ObservedPart.path h1)
    have hv : f q = g q' := congrArg ObservedPart.value h1
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [hv, hq]
    · exact words_known base f g l l' h2 p hp

/-- Where the two contents have equal layout words, a mix with the first one's
tag and number of parts answers the query as the first does. -/
theorem layout_mix (laws : StateLaws σ) {o x z : Owned} (hm : Mix o x z) (hh : SameHeader o z) (base : Path)
    (ty : σ.Ty) (q q' : LayoutQuery)
    (h : layoutWords σ false base ty (some o) q = layoutWords σ false base ty (some x) q') :
    SameLayout σ ty o z q ∧ layoutWords σ false base ty (some z) q = layoutWords σ false base ty (some o) q := by
  have hv : ∀ p ∈ layoutPaths σ ty o q, z.at? p = o.at? p := fun p hp =>
    hm.at_same (words_known base (fun p => o.at? p) (fun p => x.at? p) _ _ h p hp)
  have hs := laws.layout_stable ty o z q hh.1 hh.2 fun p hp => (hv p hp).symm
  refine ⟨hs, ?_⟩
  show (layoutPaths σ ty z q).map _ = (layoutPaths σ ty o q).map _
  rw [← hs.1]
  exact List.map_congr_left fun p hp => by rw [hv p hp]

/-- What the observation below a step keeps, as the steps above it use it. -/
def Keeps (σ : StateSetting) (idx : String → Option Int) (o : ObservationPath) : Prop :=
  ∀ (base : Path) (ty : σ.Ty) (a b c : Option Owned), OMix a b c →
    observePath σ idx o base ty a false = observePath σ idx o base ty b false →
      observePath σ idx o base ty c false = observePath σ idx o base ty a false

/-- An element of a mix with the first content's header is observed as the
first content's at that position, where that one is observed as an element of
the second, at whatever position. -/
theorem index_mix (laws : StateLaws σ) {o : ObservationPath} (ih : Keeps σ idx o) (projected : Bool) (base : Path)
    (ty : σ.Ty) {a b c : Owned} (hm : Mix a b c) (hh : SameHeader a c) (i j : Int)
    (h : observePath σ idx (.index i :: o) base ty (some a) projected =
      observePath σ idx (.index j :: o) base ty (some b) projected) :
    observePath σ idx (.index i :: o) base ty (some c) projected =
      observePath σ idx (.index i :: o) base ty (some a) projected := by
  cases he : σ.element ty with
  | none => rw [step_index_none idx i o base ty _ projected he, step_index_none idx i o base ty _ projected he]
  | some el =>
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
        obtain ⟨hs, hw⟩ := layout_mix laws hm hh base ty _ _ h1
        exact ⟨hw, hs.2.symm⟩
    rw [hw.1, hw.2]
    cases hs : slotOf σ projected ty (some a) i with
    | none => rfl
    | some k =>
      have hc := h3 k hs
      rw [List.append_nil, List.append_nil] at hc
      simp only [slotTail, Option.bind_some]
      rw [ih _ _ _ _ _ (hm.at (slotAt σ projected ty k)) hc]

/-- `index_mix` for elements a selector names by their slots. -/
theorem stored_mix {o : ObservationPath} (ih : Keeps σ idx o) (projected : Bool) (base : Path) (ty : σ.Ty)
    {a b c : Owned} (hm : Mix a b c) (hh : SameHeader a c) (i j : Nat)
    (h : storedParts σ idx o base ty (some a) projected i = storedParts σ idx o base ty (some b) projected j) :
    storedParts σ idx o base ty (some c) projected i = storedParts σ idx o base ty (some a) projected i := by
  cases he : σ.element ty with
  | none => rw [stored_none idx o base ty _ projected i he, stored_none idx o base ty _ projected i he]
  | some el =>
    rw [stored_some idx o base ty el (some a) projected i he, stored_some idx o base ty el (some b) projected j he] at h
    rw [stored_some idx o base ty el (some c) projected i he, stored_some idx o base ty el (some a) projected i he]
    have h := congrArg (fun l => l ++ ([] : List ObservedPart)) h
    obtain ⟨_, h3⟩ := tail_divide h
    have hc : storedOf projected (some c) i = storedOf projected (some a) i := by
      unfold storedOf
      simp only [Option.bind_some, hh.2]
    rw [hc]
    cases hs : storedOf projected (some a) i with
    | none => rfl
    | some k =>
      have hk := h3 k hs
      rw [List.append_nil, List.append_nil] at hk
      simp only [slotTail, Option.bind_some]
      rw [ih _ _ _ _ _ (hm.at (slotAt σ projected ty k)) hk]

theorem selected_mix (laws : StateLaws σ) {o : ObservationPath} (ih : Keeps σ idx o) (projected : Bool)
    (base : Path) (ty : σ.Ty) {a b c : Owned} (hm : Mix a b c) (hh : SameHeader a c) (sel : SRowSelection) (i j : Nat)
    (h : selectedParts σ idx o base ty (some a) projected sel i =
      selectedParts σ idx o base ty (some b) projected sel j) :
    selectedParts σ idx o base ty (some c) projected sel i = selectedParts σ idx o base ty (some a) projected sel i := by
  cases sel with
  | interval => exact index_mix idx laws ih projected base ty hm hh _ _ h
  | _ => exact stored_mix idx ih projected base ty hm hh i j h

/-- Where two contents are observed alike, so is every mix of them. -/
theorem observe_mix (laws : StateLaws σ) : ∀ o : ObservationPath, Divides o →
    ∀ (projected : Bool) (base : Path) (ty : σ.Ty) (a b c : Option Owned),
      (projected = true → (σ.element ty).isSome = true ∧ a.map Owned.partCount = b.map Owned.partCount) →
      OMix a b c →
      observePath σ idx o base ty a projected = observePath σ idx o base ty b projected →
        observePath σ idx o base ty c projected = observePath σ idx o base ty a projected := by
  intro o
  induction o with
  | nil =>
    intro _ projected base ty a b c hp hm h
    rcases hm with rfl | rfl | ⟨a, b, c, rfl, rfl, rfl, hm⟩
    · rfl
    · exact h.symm
    · cases projected with
      | false =>
        rw [observe_nil, observe_nil] at h
        have hv : a = b := Option.some.inj (congrArg ObservedPart.value (List.cons.inj h).1)
        rw [hm.self hv]
      | true =>
        obtain ⟨he, hn⟩ := hp rfl
        obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 he
        have hn : a.partCount = b.partCount := Option.some.inj hn
        have hc : c.partCount = a.partCount := by
          rcases hm.header with hh | hh
          · exact hh.2.symm
          · exact hh.2.symm.trans hn.symm
        rw [observe_elements idx base ty el a he, observe_elements idx base ty el b he, ← hn] at h
        rw [observe_elements idx base ty el a he, observe_elements idx base ty el c he, hc]
        refine List.map_congr_left fun k hk => ?_
        have hv : a.at? [k] = b.at? [k] := congrArg ObservedPart.value (List.map_inj_left.1 h k hk)
        rw [hm.at_same hv]
  | cons s o ih =>
    intro hd projected base ty a b c hp hm h
    rcases hm with rfl | rfl | ⟨a, b, c, rfl, rfl, rfl, hm⟩
    · rfl
    · exact h.symm
    -- The mix has the header of one of the two, and the claim is symmetric.
    suffices key : ∀ a b : Owned, Mix a b c → SameHeader a c →
        (projected = true → (σ.element ty).isSome = true ∧ a.partCount = b.partCount) →
        observePath σ idx (s :: o) base ty (some a) projected =
          observePath σ idx (s :: o) base ty (some b) projected →
        observePath σ idx (s :: o) base ty (some c) projected =
          observePath σ idx (s :: o) base ty (some a) projected by
      have hp' : projected = true → (σ.element ty).isSome = true ∧ a.partCount = b.partCount :=
        fun he => ⟨(hp he).1, Option.some.inj (hp he).2⟩
      rcases hm.header with hh | hh
      · exact key a b hm hh hp' h
      · exact (key b a hm.symm hh (fun he => ⟨(hp' he).1, (hp' he).2.symm⟩) h.symm).trans h.symm
    clear hm h hp a b
    intro a b hm hh hp h
    have below : Divides o → Keeps σ idx o := fun hd base ty a b c hm h =>
      ih hd false base ty a b c (fun h => nomatch h) hm h
    cases s with
    | field f =>
      cases hf : σ.field ty f with
      | none => rw [step_field_none idx f o base ty _ projected hf, step_field_none idx f o base ty _ projected hf]
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [step_field idx f o base ty el k _ projected hf, step_field idx f o base ty el k _ projected hf] at h ⊢
        exact below hd _ _ _ _ _ (hm.at [k]) h
    | payload u f =>
      rw [step_payload, step_payload] at h ⊢
      have h := List.cons.inj h
      have ht : (some a).bind Owned.tag? = (some b).bind Owned.tag? :=
        number_inj (congrArg ObservedPart.number h.1)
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
          rw [hv, hf] at h2
          dsimp only at h2 ⊢
          split
          · next hc =>
            rw [ite_eq_left hc, ite_eq_left hc] at h2
            rw [show observePath σ idx o (base ++ [k]) el ((some c).bind fun a => a.at? [k]) false =
              observePath σ idx o (base ++ [k]) el ((some a).bind fun a => a.at? [k]) false from
                below hd _ _ _ _ _ (hm.at [k]) h2]
          · rfl
    | index z => exact index_mix idx laws (below hd) projected base ty hm hh z z h
    | every =>
      have hdiv := observe_divides (σ := σ) idx o hd
      have hk := below (noGroup_divides hd)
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
          obtain ⟨hs, hw⟩ := layout_mix laws hm hh base ty _ _ h1
          exact ⟨hw, hs.2.2.symm⟩
      rw [← hn] at h3
      rw [hw.1, hw.2]
      have he := range_divides
        (fun k => index_divides idx hdiv projected base ty (some a) (some b) (Int.ofNat k) (Int.ofNat k))
        _ [] [] (by rw [h3])
      rw [flatMap_eq fun k hr => index_mix idx laws hk projected base ty hm hh _ _ (he k hr)]
    | group sel =>
      have hdiv := observe_divides (σ := σ) idx o hd
      have hk := below (noGroup_divides hd)
      rw [step_group, step_group] at h ⊢
      have hw : positionWords σ projected base ty (some a) sel = positionWords σ projected base ty (some b) sel →
          positionWords σ projected base ty (some c) sel = positionWords σ projected base ty (some a) sel ∧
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
            obtain ⟨hs, hw⟩ := layout_mix laws hm hh base ty _ _ h1
            exact ⟨hw, (hs.2 idx).symm⟩
      have ha := positionWords_descriptor (σ := σ) projected base ty (some a) sel
      have hb := positionWords_descriptor (σ := σ) projected base ty (some b) sel
      cases hka : positionsOf σ idx projected ty (some a) sel with
      | none =>
        rw [hka] at h hw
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
        rw [hka] at h hw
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
            exact selected_mix idx laws hk projected base ty hm hh sel _ _ hj]
    | measure m =>
      cases projected with
      | true =>
        rw [step_length, step_length]
        show [{ absentPart base with number := some (Int.ofNat c.partCount), backed := false, typed := m == "len" }] =
          [{ absentPart base with number := some (Int.ofNat a.partCount), backed := false, typed := m == "len" }]
        rw [hh.2]
      | false =>
        rw [step_measure, step_measure] at h ⊢
        obtain ⟨h1, _, _⟩ := words_divide (layoutWords_descriptor false base ty _ _)
          (layoutWords_descriptor false base ty _ _) rfl rfl h
        obtain ⟨hs, hw⟩ := layout_mix laws hm hh base ty _ _ h1
        rw [hw]
        simp only [Option.bind_some]
        rw [hs.2.1, hs.2.2]
    | missing => rw [observe_missing, observe_missing]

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
    · cases eval t with
      | none => exact fun h => nomatch h
      | some z => exact fun h => nomatch h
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
the content it takes the written places from. -/
theorem headerOverlayObserved : HeaderOverlayObserved := by
  intro σ st d memo entry ty o x pats laws hp h
  unfold headerOverlay
  induction pats generalizing o with
  | nil => exact h
  | cons pat pats ih =>
    have hm := overlayAt_mix (σ := σ) pat d.mode.isSome o x ty
    rw [List.foldl_cons]
    refine ih _ (fun he => ⟨(hp he).1, ?_⟩) ?_
    · rcases hm.header with hh | hh
      · exact hh.2.symm.trans (hp he).2
      · exact hh.2.symm
    · refine Eq.trans ?_ h
      unfold observedEach at h ⊢
      dsimp only at h ⊢
      refine List.map_congr_left fun path hpath => ?_
      exact observe_mix _ laws path (regions_divide d _ _ path hpath) _ [] ty (some o) (some x) _
        (fun he => ⟨(hp he).1, congrArg some (hp he).2⟩) (.inr (.inr ⟨o, x, _, rfl, rfl, rfl, hm⟩))
        (List.map_inj_left.1 h path hpath)

end Kernel
