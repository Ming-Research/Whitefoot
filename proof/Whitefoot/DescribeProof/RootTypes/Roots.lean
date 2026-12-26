import Whitefoot.DescribeProof.RootTypes.Restored
import Whitefoot.DescribeProof.Forms.Simple
import Whitefoot.TypeProof.BoundaryDecode

/-!
# The kinds of roots a function's states have (#2031)

A state's root is a binding of the function, the referent of one, the slot of
a value a part move holds, or a root the acts of one edge make for themselves
(`machineWords`). No name is of two kinds: a binder's word is none of the
machine's (`Wrote.free`), a parameter's word is letters, digits and
underscores (`param_word`), and a referent's root ends as no binding's does.
-/

namespace Kernel.DescribeProof.RootTypes

open DeliveryProof (production_mem Desc inv_seqCons inv_term)
open L3 (digits_toList)

/-! ## A key and its position -/

theorem list_chars : ∀ (l : List Nat) (s : String), ∀ c ∈ (l.foldl (fun l r => l ++ ", " ++ toString r) s).toList,
    c ∈ s.toList ∨ c = ',' ∨ c = ' ' ∨ c.isDigit = true
  | [], _, _, h => .inl h
  | x :: l, s, c, h => by
    rcases list_chars l _ c h with h | h
    · rw [String.toList_append, String.toList_append, List.mem_append, List.mem_append,
        show ", ".toList = [',', ' '] by decide] at h
      rcases h with (h | h) | h
      · exact .inl h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (digits_toList x c h)))
    · exact .inr h

/-- A position's text has no `@`. -/
theorem position_free (pos : SPos) : '@' ∉ (toString pos).toList := by
  show '@' ∉ (List.toString pos).toList
  intro h
  match pos with
  | [] =>
    rw [show List.toString ([] : SPos) = "[]" from rfl, show "[]".toList = ['[', ']'] by decide] at h
    exact absurd h (by decide)
  | x :: rest =>
    have all : ∀ c ∈ (List.toString (x :: rest)).toList, c = '[' ∨ c = ']' ∨ c = ',' ∨ c = ' ' ∨ c.isDigit = true := by
      have first : ∀ c ∈ ("[" ++ toString x).toList, c = '[' ∨ c.isDigit = true := by
        intro c hc
        rw [String.toList_append, List.mem_append, show "[".toList = ['['] by decide, List.mem_singleton] at hc
        exact hc.imp_right (digits_toList x c)
      intro c hc
      cases rest with
      | nil =>
        rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl, String.toList_append, List.mem_append,
          show "]".toList = [']'] by decide, List.mem_singleton] at hc
        rcases hc with hc | hc
        · rcases first c hc with h | h
          · exact .inl h
          · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inl hc)
      | cons y rest =>
        have shape : (List.toString (x :: y :: rest)).toList =
            (List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: rest)).toList ++ [']'] := by
          simp only [List.toString, String.toList_push]
        rw [shape, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | hc
        · rcases list_chars (y :: rest) _ c hc with h | h | h | h
          · rcases first c h with h | h
            · exact .inl h
            · exact .inr (.inr (.inr (.inr h)))
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inl hc)
    rcases all '@' h with h | h | h | h | h <;> exact absurd h (by decide)

/-- Where a character is in neither rest, what stands before its last place is
the same. -/
theorem split_last {α : Type} {c : α} : ∀ {a b r s : List α}, c ∉ r → c ∉ s → a ++ c :: r = b ++ c :: s → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], y :: b, r, s, hr, _, h => by
    have h : c :: r = y :: (b ++ c :: s) := h
    refine absurd ?_ hr
    rw [(List.cons.inj h).2]
    exact List.mem_append_right _ List.mem_cons_self
  | x :: a, [], r, s, _, hs, h => by
    have h : x :: (a ++ c :: r) = c :: s := h
    refine absurd ?_ hs
    rw [← (List.cons.inj h).2]
    exact List.mem_append_right _ List.mem_cons_self
  | x :: a, y :: b, r, s, hr, hs, h => by
    have h : x :: (a ++ c :: r) = y :: (b ++ c :: s) := h
    rw [(List.cons.inj h).1, split_last hr hs (List.cons.inj h).2]

theorem binder_chars (x : String) (pos : SPos) :
    (binderName x pos).toList = x.toList ++ '@' :: (toString pos).toList := by
  rw [binderName, String.toList_append, String.toList_append, show "@".toList = ['@'] by decide, List.append_assoc]
  rfl

/-- A binding's key gives back its name. -/
theorem binder_name {x y : String} {p q : SPos} (h : binderName x p = binderName y q) : x = y := by
  have h := congrArg String.toList h
  rw [binder_chars, binder_chars] at h
  exact String.toList_injective (split_last (position_free p) (position_free q) h)

theorem referent_own (x : String) : referentBinding (referentName x) = some x := by
  unfold referentBinding referentName
  rw [String.toList_append, show "^".toList = ['^'] by decide, List.reverse_append]
  simp

theorem binder_no_referent (x y : String) (pos : SPos) : binderName x pos ≠ referentName y := fun h => by
  have own := FormsProof.binder_own x pos
  rw [h, referent_own] at own
  cases own

/-! ## Words -/

/-- The names of the roots an edge makes for itself. -/
def machineWords : List String := ["%outcome", "%results", "%scrutinee"]

theorem machine_formed : ∀ w ∈ machineWords,
    (match formSegment 0 (bytesOf w) with
     | Except.ok [u] => u.shape == Shape.oper
     | _ => false) = true := by
  decide +kernel

theorem sat_machine {w : String} (hw : w ∈ machineWords) {tok : Tok} {x : Terminal} (hs : satisfies tok x = true)
    (hsh : tok.shaped = true) (ht : tok.text = w) : x = .fixed w := by
  have hp := shaped_text (machine_formed w hw) hsh ht
  cases x with
  | fixed s =>
    have e : tok.text = s := eq_of_beq hs
    rw [← e, ht]
  | _ => simp [satisfies, literalShape?, hp] at hs

theorem machine_production : ∀ w ∈ machineWords, ∀ p ∈ grammar, spellE w p.rhs = false := by decide +kernel

/-- A word is written below a tree. -/
def Wrote (s : Tree) (x : String) : Prop := ∃ u, Desc u s ∧ ∃ t, Tree.leaf t ∈ u.kids ∧ t.text = x

theorem Wrote.free {s : Tree} {x : String} (h : Wrote s x) (d : Each Derived s) :
    x.toList.head? ≠ some '#' ∧ x ∉ machineWords := by
  obtain ⟨u, below, t, ht, rfl⟩ := h
  have du := d.below below
  have shaped : t.shaped = true := (du.kid ht).self
  refine ⟨shaped_head shaped, fun hw => ?_⟩
  cases u with
  | leaf _ => cases ht
  | node p ks =>
    obtain ⟨pr, hp, shape⟩ := du.self
    exact shapes_spell (sat_machine hw) shape (machine_production _ hw pr (production_mem hp).1) t ht shaped rfl

theorem Wrote.up {s k : Tree} {x : String} (h : Wrote k x) (hk : k ∈ s.kids) : Wrote s x := by
  obtain ⟨u, below, h⟩ := h
  cases s with
  | leaf _ => cases hk
  | node p ks => exact ⟨u, .kid hk below, h⟩

theorem Wrote.stmt {s : Tree} {x : String} (h : Wrote s.stmt x) : Wrote s x := by
  unfold Tree.stmt at h
  split at h
  · exact h.up List.mem_cons_self
  · exact h

theorem wrote_kid {s : Tree} {t : Tok} (h : Tree.leaf t ∈ s.kids) : Wrote s t.text := ⟨s, .refl s, t, h, rfl⟩

theorem binder_wrote {arm : Tree} : ∀ p ∈ armBinders arm, Wrote arm p.2 := by
  intro p hp
  unfold armBinders at hp
  split at hp
  · next fl found =>
    obtain ⟨fb, hb, h⟩ := List.mem_filterMap.1 hp
    split at h
    · next a k b hk =>
      cases h
      have mem : Tree.leaf b ∈ fb.kids := by
        rw [hk]
        simp
      exact ((wrote_kid mem).up (List.mem_filter.1 hb).1).up (List.mem_of_find?_eq_some found)
    · cases h
  · cases hp

theorem target_wrote {s : Tree} : ∀ p ∈ atomicTargets s, Wrote s.stmt p.1 := by
  intro p hp
  unfold atomicTargets at hp
  dsimp only at hp
  obtain ⟨i, _, h⟩ := List.mem_filterMap.1 hp
  split at h
  · next x eq amp t more hd =>
    split at h
    · cases h
      exact wrote_kid (List.mem_of_mem_drop (i := i) (by rw [hd]; exact List.mem_cons_self))
    · cases h
  · cases h

theorem after_wrote {s : Tree} : ∀ x ∈ bindsAfter s, Wrote s.stmt x := by
  intro x hx
  unfold bindsAfter at hx
  dsimp only at hx
  split at hx
  · cases hx
  · split at hx
    · obtain ⟨k, hk, h⟩ := List.mem_filterMap.1 hx
      split at h
      · split at h
        · cases h
          exact wrote_kid (List.mem_of_mem_drop ((List.takeWhile_sublist _).subset hk))
        · cases h
      · cases h
    · split at hx
      · next fl found =>
        obtain ⟨fb, hb, h⟩ := List.mem_filterMap.1 hx
        split at h
        · next a k b hk =>
          cases h
          have mem : Tree.leaf b ∈ fb.kids := by
            rw [hk]
            simp
          exact ((wrote_kid mem).up (List.mem_filter.1 hb).1).up (List.mem_of_find?_eq_some found)
        · cases h
      · cases hx
    · split at hx
      · next a y rest hk =>
        cases List.mem_singleton.1 hx
        exact wrote_kid (by rw [hk]; simp)
      · cases hx

theorem arm_wrote {s arm : Tree} (h : arm ∈ armsOf s) {x : String} (hx : Wrote arm x) : Wrote s.stmt x := by
  unfold armsOf at h
  have h := (List.mem_filter.1 h).1
  cases hv : valueForm? s.stmt with
  | none =>
    rw [hv] at h
    exact hx.up h
  | some v =>
    rw [hv] at h
    have mem : v ∈ s.stmt.kids := by
      unfold valueForm? at hv
      split at hv
      · exact List.mem_of_find?_eq_some hv
      · cases hv
    exact (hx.up h).up mem

theorem in_wrote {s : Tree} {k : Nat} : ∀ x ∈ bindsIn s k, Wrote s.stmt x := by
  intro x hx
  unfold bindsIn at hx
  dsimp only at hx
  split at hx
  · split at hx
    · next b found =>
      rw [Option.mem_toList] at hx
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact (wrote_kid (first_word ht)).up (List.mem_of_find?_eq_some found)
    · cases hx
  · split at hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (target_wrote p hp).stmt
    · cases ha : (armsOf s.stmt)[k]? with
      | none =>
        rw [ha] at hx
        cases hx
      | some a =>
        rw [ha] at hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact (arm_wrote (List.mem_of_getElem? ha) (binder_wrote p hp)).stmt

/-! ## A parameter's word -/

theorem span_all {p : Nat → Bool} : ∀ {l : Bytes}, spanWhile p l = l.length → ∀ x ∈ l, p x = true
  | [], _, _, h => by cases h
  | b :: l, h, x, hx => by
    unfold spanWhile at h
    split at h
    · next hb =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact span_all (by simpa using h) x hx
    · cases h

theorem lower_first {pos b n : Nat} {rest : Bytes} (h : formAt pos (b :: rest) = .token .lower n) :
    isLowerByte b = true := by
  cases hb : isLowerByte b with
  | true => rfl
  | false =>
    exfalso
    unfold formAt at h
    dsimp only at h
    cases hu : utf8Length (b :: rest) with
    | none =>
      rw [hu] at h
      cases h
    | some len =>
      rw [hu] at h
      dsimp only at h
      by_cases h1 : len > 1
      · rw [ite_eq_left h1] at h
        cases h
      rw [ite_eq_right h1] at h
      by_cases h2 : isControl b = true
      · rw [ite_eq_left h2] at h
        cases h
      rw [ite_eq_right h2] at h
      by_cases h3 : (b == 0x2F && (rest.head? == some 0x2F || rest.head? == some 0x2A)) = true
      · rw [ite_eq_left h3] at h
        cases h
      rw [ite_eq_right h3] at h
      by_cases h4 : (b == 0x20) = true
      · rw [ite_eq_left h4] at h
        cases h
      rw [ite_eq_right h4] at h
      by_cases h5 : (b == 0x0A) = true
      · rw [ite_eq_left h5] at h
        cases h
      rw [ite_eq_right h5, ite_eq_right (by rw [hb]; decide)] at h
      by_cases h7 : isUpperByte b = true
      · rw [ite_eq_left h7] at h
        cases h
      rw [ite_eq_right h7] at h
      by_cases h8 : (b == 0x40) = true
      · rw [ite_eq_left h8] at h
        rcases rest with _ | ⟨c, more⟩
        · cases h
        · dsimp only at h
          by_cases hc : isLowerByte c = true
          · rw [ite_eq_left hc] at h
            cases h
          · rw [ite_eq_right hc] at h
            cases h
      rw [ite_eq_right h8] at h
      by_cases h9 : isDigitByte b = true
      · rw [ite_eq_left h9] at h
        cases h
      rw [ite_eq_right h9] at h
      by_cases h10 : (b == 0x2D && (rest.head?.map isDigitByte |>.getD false)) = true
      · rw [ite_eq_left h10] at h
        rcases rest with _ | ⟨d, more⟩ <;> cases h
      rw [ite_eq_right h10] at h
      by_cases h11 : (b == 0x2B || b == 0x2A || b == 0x2F || b == 0x25 ||
          (b == 0x2D && rest.head? != some 0x3E)) = true
      · rw [ite_eq_left h11] at h
        cases h
      rw [ite_eq_right h11] at h
      by_cases h12 : (b == 0x27 || b == 0x22) = true
      · rw [ite_eq_left h12] at h
        cases hq : scanQuoted b pos (rest.length + 1) (pos + 1) rest with
        | defect r s e w =>
          rw [hq] at h
          cases h
        | closed m =>
          rw [hq] at h
          dsimp only at h
          by_cases hc : (b == 0x27) = true
          · rw [ite_eq_left hc] at h
            cases h
          · rw [ite_eq_right hc] at h
            cases h
      rw [ite_eq_right h12] at h
      by_cases h13 : compoundPunct.contains (asciiText ((b :: rest).take 2)) = true
      · rw [ite_eq_left h13] at h
        cases h
      rw [ite_eq_right h13] at h
      by_cases h14 : (b == 0x21) = true
      · rw [ite_eq_left h14] at h
        cases h
      rw [ite_eq_right h14] at h
      by_cases h15 : singlePunct.contains (asciiText [b]) = true
      · rw [ite_eq_left h15] at h
        cases h
      · rw [ite_eq_right h15] at h
        cases h

/-- A lower word is letters, digits and underscores. -/
theorem lower_bytes {t : Tok} (h : t.shaped = true) (low : t.shape = .lower) :
    ∀ b ∈ bytesOf t.text, isLowerCont b = true := by
  unfold Tok.shaped at h
  split at h
  · next u formed =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨shape, text⟩ := h
    rw [low] at shape
    unfold formSegment at formed
    generalize bs : bytesOf t.text = l at formed ⊢
    have len : u.text.length = l.length := by rw [text, ← RenderInv.bytesOf_length, bs]
    cases l with
    | nil => exact fun _ h => by cases h
    | cons b rest =>
      rw [show (b :: rest).length + 1 = rest.length + 1 + 1 from rfl, RenderInv.formTokens_cons] at formed
      have view := RenderInv.formAt_view 0 b rest
      cases hf : formAt 0 (b :: rest) with
      | defect r s e w =>
        rw [hf] at formed
        cases formed
      | trivia n =>
        rw [hf] at formed
        dsimp only at formed
        by_cases hn : n = 0
        · subst hn
          cases formed
        · rw [ite_eq_right (by simpa using hn)] at formed
          have le := RenderInv.formTokens_text_le _ _ _ _ formed u List.mem_cons_self
          rw [List.length_drop, len] at le
          simp only [List.length_cons] at le
          omega
      | token sh n =>
        rw [hf] at formed view
        dsimp only at formed
        split at formed
        · cases formed
          dsimp only at shape len
          subst shape
          have first := lower_first hf
          rw [RenderInv.asciiText_length, List.length_take] at len
          cases view with
          | lower =>
            have le := RenderInv.spanWhile_le isLowerCont rest
            simp only [List.length_cons] at len
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · unfold isLowerCont
              rw [first]
              rfl
            · exact span_all (by omega) x hx
        · cases formed
  · cases h

variable {f : SourceFn} {pos : SPos}

section Reading

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)}

/-- A parameter's name is letters, digits and underscores. -/
theorem param_word (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) :
    ∀ p ∈ f.params, ∀ c ∈ p.toList, isLowerCont c.toNat = true := by
  obtain ⟨d, rfl, derived⟩ := decl_derived reads hf
  intro x hx c hc
  obtain ⟨p, hp, hx⟩ := List.mem_filterMap.1 hx
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
  split at hp
  · next pl found =>
    obtain ⟨mem, is⟩ := List.mem_filter.1 hp
    have dp := (derived.kid (List.mem_of_find?_eq_some found)).kid mem
    obtain ⟨ks, rfl⟩ := node_of (eq_of_beq is) (by decide)
    have shaped : t.shaped = true := (dp.kid (first_word ht)).self
    obtain ⟨pr, hpr, shape⟩ := dp.self
    have rhs : pr.rhs = .seq [.term .ident, .k ":",
        .alt [.r "type", .seq [.k "&", .alt [.r "type", .seq [.k "[", .r "type", .k "]"]]]]] :=
      DeliveryProof.rhs_of (n := "param") (by decide +kernel) hpr
    rw [rhs] at shape
    obtain ⟨a, b, e, h1, _⟩ := inv_seqCons shape
    obtain ⟨t', rfl, sat⟩ := inv_term h1
    have e : ks = .leaf t' :: b := e
    subst e
    have ht : some t' = some t := ht
    cases ht
    unfold satisfies at sat
    rw [Bool.and_eq_true] at sat
    exact lower_bytes shaped (eq_of_beq sat.1) _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  · cases hp

/-! ## The bindings of a function -/

/-- The name of a binder of the function: one its body writes, or a counted
loop's capture. -/
def Word (x : String) : Prop := x.toList.head? ≠ some '#' ∧ x ∉ machineWords

theorem stmt_derived (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {s : Tree}
    (h : stmtAt f.body pos = some s) : Each Derived s.stmt :=
  down_stmt (each_down Derived) (down_stmtAt (each_down Derived) (body_derived reads hf) h)

theorem after_word (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {s : Tree}
    (h : stmtAt f.body pos = some s) : ∀ x ∈ bindsAfter s, Word x :=
  fun x hx => (after_wrote x hx).free (stmt_derived reads hf h)

theorem in_word (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {s : Tree}
    (h : stmtAt f.body pos = some s) {k : Nat} : ∀ x ∈ bindsIn s k, Word x :=
  fun x hx => (in_wrote x hx).free (stmt_derived reads hf h)

/-- The names a counted loop's captures have. -/
def captureWords : List String := ["#lower", "#upper"]

theorem binding_root (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String} (h : r ∈ bindingRoots f) :
    r ∈ f.params ∨ ∃ x q, r = binderName x q ∧ (Word x ∨ x ∈ captureWords) := by
  unfold bindingRoots at h
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  · obtain ⟨q, _, h⟩ := List.mem_flatMap.1 h
    split at h
    · next s hs =>
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          exact .inr ⟨x, _, rfl, .inl (after_word reads hf hs x hx)⟩
        · obtain ⟨k, _, h⟩ := List.mem_flatMap.1 h
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          exact .inr ⟨x, _, rfl, .inl (in_word reads hf hs x hx)⟩
      · split at h
        · unfold countedCaptures at h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact .inr ⟨"#upper", _, rfl, .inr (by decide)⟩
          · exact .inr ⟨"#lower", _, rfl, .inr (by decide)⟩
        · cases h
    · cases h

theorem param_char (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {p : String} (hp : p ∈ f.params) {c : Char}
    (no : isLowerCont c.toNat = false) : c ∉ p.toList := fun hc => by
  have := param_word reads hf p hp c hc
  rw [no] at this
  cases this

/-- No parameter is named as a binder of the body is keyed. -/
theorem param_binder (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {p : String} (hp : p ∈ f.params)
    (x : String) (q : SPos) : p ≠ binderName x q := fun e => by
  refine param_char reads hf hp (c := '@') (by decide) ?_
  rw [e, binder_chars]
  exact List.mem_append_right _ List.mem_cons_self

/-- No binding is named as a referent is. -/
theorem binding_no_referent (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String}
    (h : r ∈ bindingRoots f) (y : String) : r ≠ referentName y := fun e => by
  rcases binding_root reads hf h with h | ⟨x, q, rfl, _⟩
  · refine param_char reads hf h (c := '^') (by decide) ?_
    rw [e, referentName, String.toList_append, show "^".toList = ['^'] by decide]
    exact List.mem_append_right _ List.mem_cons_self
  · exact binder_no_referent x y q e

/-! ## The other kinds -/

/-- A root an edge makes for itself. -/
def Machine (r : String) : Prop := ∃ w ∈ machineWords, ∃ q, r = binderName w q

/-- The slot of a value a part move holds. -/
def Slot (r : String) : Prop := ∃ (n : Nat) (q : SPos), r = binderName s!"#held{n}" q

theorem held_chars (n : Nat) : (s!"#held{n}").toList = '#' :: 'h' :: (['e', 'l', 'd'] ++ (toString n).toList) := by
  show ("#held" ++ toString n).toList = _
  rw [String.toList_append, show "#held".toList = ['#', 'h', 'e', 'l', 'd'] by decide] <;> rfl

theorem machine_no_binding (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String} (m : Machine r) :
    r ∉ bindingRoots f := fun h => by
  obtain ⟨w, hw, q, rfl⟩ := m
  rcases binding_root reads hf h with h | ⟨x, q', e, word⟩
  · exact param_binder reads hf h _ _ rfl
  · cases binder_name e
    rcases word with word | word
    · exact word.2 hw
    · revert hw word
      unfold machineWords captureWords
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl) (h | h) <;> exact absurd h (by decide)

theorem machine_first : ∀ w ∈ machineWords, w.toList.head? = some '%' := by decide

theorem machine_no_slot {r : String} (m : Machine r) : ¬Slot r := fun ⟨n, q, e⟩ => by
  obtain ⟨w, hw, q', rfl⟩ := m
  have e := congrArg String.toList (binder_name e)
  have first := machine_first w hw
  rw [e, held_chars] at first
  cases first

theorem slot_no_binding (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String} (s : Slot r) :
    r ∉ bindingRoots f := fun h => by
  obtain ⟨n, q, rfl⟩ := s
  rcases binding_root reads hf h with h | ⟨x, q', e, word⟩
  · exact param_binder reads hf h _ _ rfl
  · cases binder_name e
    rcases word with word | word
    · exact word.1 (by rw [held_chars] <;> rfl)
    · unfold captureWords at word
      simp only [List.mem_cons, List.not_mem_nil, or_false] at word
      rcases word with e | e <;>
      · have e := congrArg String.toList e
        rw [held_chars] at e
        exact absurd (congrArg (fun l => l[1]?) e) (by simp)

theorem slot_no_referent {r y : String} (s : Slot r) : r ≠ referentName y := fun e => by
  obtain ⟨n, q, rfl⟩ := s
  exact binder_no_referent _ _ _ e

theorem machine_no_referent {r y : String} (m : Machine r) : r ≠ referentName y := fun e => by
  obtain ⟨w, _, q, rfl⟩ := m
  exact binder_no_referent _ _ _ e

end Reading

end Kernel.DescribeProof.RootTypes
