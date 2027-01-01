module

public import Whitefoot.ObligationProblem.KeptProof
public import Whitefoot.StateProof.Fits

/-!
# What a change of some offsets of a container keeps

A changed place of a problem (`Zone`) stands for the paths that lead to or
below it. A path that touches it by its meaning is one `Zone.hits` finds
(`hits_of_touches`), each part of an element of a run lies at the run's place
(`run_hit`), and contents that differ at such parts alone hold the same
integer along every other path (`zone_leaf`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (PathVal)
open StateProof

variable {σ : StateSetting} {L : Labels} {val : ZBound → Int}

/-! ## What a changed place means -/

def ZoneStep.sem (val : ZBound → Int) : ZoneStep → ZStep
  | .field f => .field f
  | .any => .elems fun _ => True
  | .span lo hi => .elems fun x => val lo ≤ x ∧ ∀ h, hi = some h → x < val h

/-- The word a changed place is, with the offsets the change bears on. -/
def Zone.wordAt (val : ZBound → Int) (z : Zone) : Option ZWord :=
  z.word.map fun w => (w.1, fun x => ∀ bs, w.2 = some bs → ∃ b ∈ bs, val b ≤ x)

/-- Whether a path leads to or below a changed place, or reads the word it
is. -/
def Zone.touched (σ : StateSetting) (L : Labels) (val : ZBound → Int) (ty : σ.Ty) (z : Zone) (q : List PathVal) : Prop :=
  Touches σ L ty (z.steps.map (·.sem val)) (z.wordAt val) q

theorem matches_meets (hL : L.Nodup) {st : ZoneStep} {s : PathVal} (h : StepMatches L (st.sem val) s) :
    st.meets L val s = true := by
  cases st with
  | field f =>
    have h1 : shapeOf L [.field f] = [s.shape] := matches_shape (st := .field f) hL h
    have h2 : some ((labelAt L (.field f)).getD L.length) = s.shape := (List.cons.inj h1).1
    show (s.shape == some ((labelAt L (.field f)).getD L.length)) = true
    rw [← h2]
    exact beq_self_eq_true _
  | any =>
    obtain ⟨x, rfl, _⟩ := h
    rfl
  | span lo hi =>
    obtain ⟨x, rfl, h1, h2⟩ := h
    show (decide (val lo ≤ x) && hi.all fun h => decide (x < val h)) = true
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true h1, ?_⟩
    cases hi with
    | none => rfl
    | some b => exact decide_eq_true (h2 b rfl)

theorem touches_meets (hL : L.Nodup) : ∀ (S : List ZoneStep) (ty : σ.Ty) (w : Option ZWord) (q : List PathVal),
    Touches σ L ty (S.map (·.sem val)) w q → meetsAll L val S q = true
  | [], _, _, _, _ => by simp only [meetsAll]
  | _ :: _, _, _, [], h => by simp [Touches] at h
  | st :: S, ty, w, s :: q, h => by
    simp only [List.map_cons, Touches] at h
    obtain ⟨h1, el, _, h2⟩ := h
    simp only [meetsAll, matches_meets hL h1, touches_meets hL S el w q h2, Bool.and_self]

/-- What a changed place says of a path rests on the path's first steps alone. -/
theorem meets_take : ∀ (S : List ZoneStep) (d : Nat) (q r : List PathVal), S.length ≤ d → r.take d = q.take d →
    meetsAll L val S r = meetsAll L val S q
  | [], _, _, _, _, _ => by simp only [meetsAll]
  | _ :: _, 0, _, _, h, _ => by simp at h
  | _ :: _, _ + 1, [], [], _, _ => rfl
  | _ :: _, _ + 1, [], _ :: _, _, h => by simp at h
  | _ :: _, _ + 1, _ :: _, [], _, h => by simp at h
  | st :: S, d + 1, s :: q, s' :: r, hl, h => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [meetsAll]
    rw [meets_take S d q r (by simpa using hl) h]

theorem touches_take : ∀ (S : List ZStep) (ty : σ.Ty) (d : Nat) (q r : List PathVal), S.length ≤ d →
    r.take d = q.take d → Touches σ L ty S none q → Touches σ L ty S none r
  | [], ty, _, _, r, _, _, _ => touches_here ty r
  | _ :: _, _, 0, _, _, h, _, _ => by simp at h
  | _ :: _, _, _ + 1, [], _, _, _, ht => by simp [Touches] at ht
  | _ :: _, _, _ + 1, _ :: _, [], _, h, _ => by simp at h
  | st :: S, ty, d + 1, s :: q, s' :: r, hl, h, ht => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Touches] at ht ⊢
    obtain ⟨h1, el, h2, h3⟩ := ht
    exact ⟨h1, el, h2, touches_take S el d q r (by simpa using hl) h h3⟩

theorem touches_word : ∀ (S : List ZoneStep) (ty : σ.Ty) (w : ZWord) (q : List PathVal),
    Touches σ L ty (S.map (·.sem val)) (some w) q → ∃ s ty', q[S.length]? = some s ∧ zoneTy σ ty S = some ty' ∧
      readsWord σ L ty' w.1 s = true ∧ ∀ x, s = .sub x → w.2 x
  | [], _, _, [], h => by simp [Touches] at h
  | [], ty, w, s :: q, h => ⟨s, ty, rfl, rfl, h.1, h.2⟩
  | _ :: _, _, _, [], h => by simp [Touches] at h
  | st :: S, ty, w, s :: q, h => by
    simp only [List.map_cons, Touches] at h
    obtain ⟨_, el, hel, h2⟩ := h
    obtain ⟨s', ty', h3, h4, h5⟩ := touches_word S el w q h2
    refine ⟨s', ty', by simpa using h3, ?_, h5⟩
    cases st with
    | field f =>
      obtain ⟨e, h6, rfl⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from hel)
      simp only [zoneTy, h6, Option.bind_some, h4]
    | any =>
      have h6 : σ.element ty = some el := hel
      simp only [zoneTy, h6, Option.bind_some, h4]
    | span lo hi =>
      have h6 : σ.element ty = some el := hel
      simp only [zoneTy, h6, Option.bind_some, h4]

theorem hits_of_touches (hL : L.Nodup) {ty : σ.Ty} {z : Zone} {q : List PathVal} (h : z.touched σ L val ty q) :
    z.hits σ L val ty q = true := by
  obtain ⟨steps, word⟩ := z
  unfold Zone.touched at h
  unfold Zone.hits
  dsimp only at h ⊢
  rw [touches_meets hL steps ty _ q h, Bool.true_and]
  cases word with
  | none => rfl
  | some w =>
    obtain ⟨m, bs⟩ := w
    obtain ⟨s, ty', h3, h4, h5, h6⟩ := touches_word steps ty _ q h
    have h7 : (wordReaders σ L (zoneTy σ ty steps) m).contains s.shape = true := by
      rw [h4]
      exact List.elem_eq_true_of_mem (readsWord_reader (.inr rfl) h5)
    simp only [h3, h7, Bool.true_and]
    cases s with
    | sel n => cases bs <;> rfl
    | sub x =>
      cases bs with
      | none => rfl
      | some bs =>
        obtain ⟨b, hb, hle⟩ := h6 x rfl bs rfl
        exact List.any_eq_true.2 ⟨b, hb, decide_eq_true hle⟩

/-- Changes at parts that lie at some places leave the integers along each path
that leads to none of them. -/
theorem zone_leaf (laws : StateLaws σ) (hL : L.Nodup) {ty : σ.Ty} (hs : SlotsBeside σ ty) {zs : List Zone} {o w : Owned}
    (h : Changed (fun p => ∃ z ∈ zs, ∀ w, Hit σ o w ty (z.steps.map (·.sem val)) (z.wordAt val) false p) o w)
    {q : List PathVal} (hq : ∀ z ∈ zs, z.hits σ L val ty q = false) : leaf σ L q w ty = leaf σ L q o ty := by
  refine leaf_beside laws q o w ty _ _ h.beside hs (fun p hp => ?_) fun _ h => h.elim
  obtain ⟨z, hz, hh⟩ := hp
  refine ⟨_, _, hh w, fun ht => ?_⟩
  have h1 := hits_of_touches hL (z := z) ht
  rw [hq z hz] at h1
  cases h1

/-! ## Where the elements of a run lie -/

theorem slotUnder_split {ty : σ.Ty} {q : Path} {k : Nat} (h : slotUnder σ ty q = some k) :
    q = σ.slotsPath ty ++ k :: q.drop ((σ.slotsPath ty).length + 1) := by
  unfold slotUnder at h
  split at h
  · next hp =>
    obtain ⟨s, rfl⟩ := List.isPrefixOf_iff_prefix.1 hp
    cases s with
    | nil =>
      rw [List.append_nil] at h
      simp at h
    | cons j s =>
      rw [slotUnder_slot] at h
      cases h
      rw [drop_slot]
  · cases h

/-- Where a slot is its offset, the offset that selects a slot is it. -/
theorem offset_slot (laws : StateLaws σ) {ty : σ.Ty} (h : slotIsOffset σ ty = true) {o : Owned} {x : Int} {k : Nat}
    (hk : σ.slot ty o x = some k) : Int.ofNat k = x := by
  unfold slotIsOffset at h
  cases hc : σ.rangeCells with
  | none =>
    rw [hc] at h
    cases h
  | some tc =>
    rw [hc] at h
    have h1 : (tc.rangeKind ty).isSome = true := h
    refine ((laws.run_slots tc ty hc).2 fun he => ?_).1 o x k hk
    rw [he] at h1
    cases h1

theorem steady_cons {ty el : σ.Ty} {s : SStep} {rest : SPath} (h : steady σ ty (s :: rest) = true)
    (he : (∃ f i, s = .field f ∧ σ.field ty f = some (i, el)) ∨ (∃ x, s = .index x ∧ σ.element ty = some el)) :
    steady σ el rest = true := by
  rcases he with ⟨f, i, rfl, he⟩ | ⟨x, rfl, he⟩
  · simpa only [steady, he] using h
  · simp only [steady, he, Bool.and_eq_true] at h
    exact h.2

theorem steady_fields : ∀ (S : SPath) (ty : σ.Ty), S.all isField = true → steady σ ty S = true
  | [], _, _ => rfl
  | .field f :: S, ty, h => by
    cases hf : σ.field ty f with
    | none => simp only [steady, hf]
    | some e =>
      simp only [steady, hf]
      exact steady_fields S _ (Bool.and_eq_true_iff.1 h).2
  | .payload _ _ :: _, _, h => Bool.noConfusion (show false = true from h)
  | .index _ :: _, _, h => Bool.noConfusion (show false = true from h)

/-- Fields after a path that leads to one place leave it so. -/
theorem steady_append {S : SPath} (hS : S.all isField = true) : ∀ (path : SPath) (ty : σ.Ty),
    steady σ ty path = true → steady σ ty (path ++ S) = true
  | [], ty, _ => steady_fields S ty hS
  | .field f :: rest, ty, h => by
    rw [List.cons_append]
    cases hf : σ.field ty f with
    | none => simp only [steady, hf]
    | some e =>
      simp only [steady, hf] at h ⊢
      exact steady_append hS rest _ h
  | .payload u f :: rest, ty, h => by cases h
  | .index x :: rest, ty, h => by
    rw [List.cons_append]
    cases he : σ.element ty with
    | none =>
      simp only [steady, he] at h ⊢
      exact h
    | some el =>
      simp only [steady, he, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, steady_append hS rest _ h.2⟩

/-- A part below the one such a path leads to in one content is at the place of
the path's own steps in every other. -/
theorem steady_hit (laws : StateLaws σ) {val : String → Int} : ∀ (path : SPath) (a : Option Owned) (o w : Owned)
    (ty el : σ.Ty) (t r : Path), steady σ ty path = true → leadPath σ val a ty path = some (t, el) →
    Hit σ o w ty (path.map (exactStep val)) none false (t ++ r)
  | [], _, o, w, ty, _, t, r, _, _ => .here o w ty (t ++ r)
  | s :: path, a, o, w, ty, el, t, r, ha, hl => by
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some hl
    rw [List.append_assoc]
    have hnil : t2 ++ r = [] → path.map (exactStep val) = [] ∧ (none : Option ZWord) = none ∧ false = false := by
      intro he
      refine ⟨?_, rfl, rfl⟩
      cases path with
      | nil => rfl
      | cons s1 path => exact absurd (List.append_eq_nil_iff.1 he).1 (lead_ne (List.cons_ne_nil _ _) h2)
    cases s with
    | field f =>
      obtain ⟨i, hf, rfl⟩ := stepPart_lies h1
      exact Hit.step (st := .field f) (field_part hf)
        (fun o' w' _ _ => steady_hit laws path _ o' w' el1 el t2 r (steady_cons ha (.inl ⟨f, i, rfl, hf⟩)) h2) hnil
    | payload u f => cases ha
    | index x =>
      have hoff : slotIsOffset σ ty = true := by
        unfold steady at ha
        exact (Bool.and_eq_true_iff.1 ha).1
      obtain ⟨a', rfl, h3⟩ := Option.bind_eq_some_iff.1 h1
      have h3 : (ObservationStep.index (val x)).part σ a' ty = some (t1, el1) := h3
      simp only [ObservationStep.part] at h3
      split at h3
      · next el' k he hk =>
        cases h3
        exact Hit.step (st := .elems fun z => z = val x)
          ⟨StateSetting.wild_of_element he, k, rfl, fun z hz => (offset_slot laws hoff hz).symm.trans (offset_slot laws hoff hk)⟩
          (fun o' w' _ _ => steady_hit laws path _ o' w' el1 el t2 r (steady_cons ha (.inr ⟨x, rfl, he⟩)) h2) hnil
      · cases h3

/-- Changes at and below the part such a path leads to leave the integers along
each path that does not take its steps. -/
theorem steady_leaf (laws : StateLaws σ) (hL : L.Nodup) {val : String → Int} {path : SPath} {p : List PathVal}
    {ty el : σ.Ty} {t : Path} (hs : SlotsBeside σ ty) (hc : concrete L val path = some p) {a : Option Owned}
    {o w : Owned} (ha : steady σ ty path = true) (hl : leadPath σ val a ty path = some (t, el))
    (h : Changed (fun x => ∃ r, x = t ++ r) o w) (q : List PathVal) (hq : Der.isPrefix p q = false) :
    leaf σ L q w ty = leaf σ L q o ty := by
  refine hit_leaf laws hs h fun x hx => ?_
  obtain ⟨r, rfl⟩ := hx
  exact ⟨_, _, steady_hit laws path a o w ty el t r ha hl, fun ht =>
    Bool.noConfusion (hq.symm.trans (touches_exact hL path p q ty hc ht))⟩

theorem after_append {idx : String → Option Int} (s : Path) : ∀ (path : SPath) (ty : σ.Ty) (q : Path) (el : σ.Ty) (r : Path),
    afterPath σ idx ty path q = some (el, r) → afterPath σ idx ty path (q ++ s) = some (el, r ++ s)
  | [], ty, q, el, r, h => by
    simp only [afterPath, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]⟩
  | .field f :: rest, ty, q, el, r, h => by
    cases hf : σ.field ty f with
    | none => simp only [afterPath, hf, reduceCtorEq] at h
    | some e =>
      cases q with
      | nil => simp only [afterPath, hf, reduceCtorEq] at h
      | cons j q =>
        simp only [afterPath, hf, List.cons_append] at h ⊢
        split at h
        · next hj =>
          rw [ite_eq_left hj]
          exact after_append s rest _ q el r h
        · cases h
  | .payload u f :: rest, ty, q, el, r, h => by
    cases hf : σ.payloadField ty u f with
    | none => simp only [afterPath, hf, reduceCtorEq] at h
    | some e =>
      cases q with
      | nil => simp only [afterPath, hf, reduceCtorEq] at h
      | cons j q =>
        simp only [afterPath, hf, List.cons_append] at h ⊢
        split at h
        · next hj =>
          rw [ite_eq_left hj]
          exact after_append s rest _ q el r h
        · cases h
  | .index x :: rest, ty, q, el, r, h => by
    cases he : σ.element ty with
    | none => simp only [afterPath, he, reduceCtorEq] at h
    | some e =>
      cases hk : slotUnder σ ty q with
      | none => simp only [afterPath, he, hk, reduceCtorEq] at h
      | some k =>
        have hq := slotUnder_split hk
        generalize hd : q.drop ((σ.slotsPath ty).length + 1) = d at hq
        subst hq
        have hk2 : slotUnder σ ty (σ.slotsPath ty ++ k :: d ++ s) = some k := by
          rw [List.append_assoc]
          exact slotUnder_of ty k (d ++ s)
        have hd2 : (σ.slotsPath ty ++ k :: d ++ s).drop ((σ.slotsPath ty).length + 1) = d ++ s := by
          rw [List.append_assoc]
          exact drop_slot _ k (d ++ s)
        simp only [afterPath, he, hk, drop_slot] at h
        simp only [afterPath, he, hk2, hd2]
        split at h
        · next hc =>
          rw [ite_eq_left hc]
          exact after_append s rest e d el r h
        · cases h

theorem after_nil {idx : String → Option Int} : ∀ (path : SPath) (ty : σ.Ty) (el : σ.Ty) (r : Path),
    afterPath σ idx ty path [] = some (el, r) → r = []
  | [], ty, el, r, h => by
    simp only [afterPath, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | .field f :: rest, ty, el, r, h => by
    cases hf : σ.field ty f <;> simp only [afterPath, hf, reduceCtorEq] at h
  | .payload u f :: rest, ty, el, r, h => by
    cases hf : σ.payloadField ty u f <;> simp only [afterPath, hf, reduceCtorEq] at h
  | .index x :: rest, ty, el, r, h => by
    cases he : σ.element ty with
    | none => simp only [afterPath, he, reduceCtorEq] at h
    | some e =>
      cases hk : slotUnder σ ty [] with
      | none => simp only [afterPath, he, hk, reduceCtorEq] at h
      | some k =>
        have h1 := congrArg List.length (slotUnder_split hk)
        simp at h1

theorem fieldSteps_length : ∀ p : SPath, (fieldSteps p).length ≤ p.length
  | [] => Nat.le_refl _
  | .field _ :: p => Nat.succ_le_succ (fieldSteps_length p)
  | .payload _ _ :: _ | .index _ :: _ => Nat.zero_le _

theorem runSteps_length {led : Bool} {tail : σ.Ty → List ZoneStep} {m : Nat} (ht : ∀ ty, (tail ty).length ≤ m) :
    ∀ (path : SPath) (ty : σ.Ty), (runSteps σ led tail ty path).length ≤ path.length + m
  | [], ty => by
    simp only [runSteps, List.length_nil, Nat.zero_add]
    exact ht ty
  | .field f :: path, ty => by
    simp only [runSteps]
    split
    · next e _ =>
      have := runSteps_length (led := led) ht path e.2
      simp only [List.length_cons]
      omega
    · exact Nat.zero_le _
  | .payload _ _ :: _, _ => Nat.zero_le _
  | .index x :: path, ty => by
    simp only [runSteps]
    split
    · next el _ =>
      have := runSteps_length (led := led) ht path el
      simp only [List.length_cons]
      omega
    · exact Nat.zero_le _

/-- A run's place is no deeper than the fields below its elements. -/
theorem zone_length (u : RunAt) {led : Bool} (ty : σ.Ty) (el : Option σ.Ty) (k : Option String) (more : SPath) :
    (u.zone σ led ty el k more).steps.length ≤ u.path.length + (more.length + 1) := by
  refine runSteps_length (fun cty => ?_) u.path ty
  unfold RunAt.tail
  split
  · next e _ =>
    have h : (fieldsBelow σ e el more).length ≤ more.length := by
      unfold fieldsBelow
      split
      · rw [List.length_map]
        exact fieldSteps_length more
      · exact Nat.zero_le _
    simp only [List.length_cons]
    omega
  · exact Nat.zero_le _

/-- A part at or below one some fields lead to is at the place of the fields. -/
theorem fields_hit : ∀ (fs : List String) (ty el : σ.Ty) (t x : Path), fieldsAt σ ty fs = some (t, el) → t <+: x →
    (∀ o w, Hit σ o w ty ((fs.map ZoneStep.field).map (·.sem val)) none false x) ∧ (x = [] → fs = [])
  | [], ty, _, _, x, _, _ => ⟨fun o w => .here o w ty x, fun _ => rfl⟩
  | f :: fs, ty, el, t, x, h, hx => by
    obtain ⟨i, el1, t', h1, h2, rfl⟩ := fieldsAt_cons h
    obtain ⟨u, rfl⟩ := hx
    have ih := fields_hit fs el1 el t' (t' ++ u) h2 (List.prefix_append _ _)
    refine ⟨fun o w => ?_, fun he => by simp at he⟩
    exact Hit.step (t := [i]) (p := t' ++ u) (st := .field f) (field_part h1) (fun o' w' _ _ => ih.1 o' w')
      fun he => ⟨by rw [ih.2 he]; rfl, rfl, rfl⟩

/-- A part that lies along a path is at the place of the path's steps, where
what is left of it is at the place of the rest. -/
theorem runSteps_hit (laws : StateLaws σ) {g : String → Mem} {idx : String → Option Int}
    (hidx : ∀ x n, idx x = some n → g x [] = n) {tail : σ.Ty → List ZoneStep} {el : σ.Ty} {r : Path}
    (htail : ∀ o w, Hit σ o w el ((tail el).map (·.sem (ZBound.val L g))) none false r) (hnil : r = [] → tail el = []) :
    ∀ (path : SPath) (ty : σ.Ty) (q : Path), afterPath σ idx ty path q = some (el, r) →
      (∀ o w, Hit σ o w ty ((runSteps σ false tail ty path).map (·.sem (ZBound.val L g))) none false q) ∧
        (q = [] → runSteps σ false tail ty path = [])
  | [], ty, q, h => by
    simp only [afterPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨htail, hnil⟩
  | .field f :: rest, ty, q, h => by
    cases hf : σ.field ty f with
    | none => simp only [afterPath, hf, reduceCtorEq] at h
    | some e =>
      obtain ⟨i, el1⟩ := e
      cases q with
      | nil => simp only [afterPath, hf, reduceCtorEq] at h
      | cons j q =>
        simp only [afterPath, hf] at h
        split at h
        · next hj =>
          subst hj
          have ih := runSteps_hit laws hidx htail hnil rest el1 q h
          refine ⟨fun o w => ?_, fun he => by cases he⟩
          simp only [runSteps, hf, List.map_cons]
          exact Hit.step (t := [i]) (p := q) (st := .field f) (field_part hf) (fun o' w' _ _ => ih.1 o' w')
            fun he => ⟨by rw [ih.2 he]; rfl, rfl, rfl⟩
        · cases h
  | .payload u f :: rest, ty, q, _ => by
    simp only [runSteps]
    exact ⟨fun o w => .here o w ty q, fun _ => trivial⟩
  | .index x :: rest, ty, q, h => by
    cases he : σ.element ty with
    | none => simp only [afterPath, he, reduceCtorEq] at h
    | some e =>
      cases hk : slotUnder σ ty q with
      | none => simp only [afterPath, he, hk, reduceCtorEq] at h
      | some k =>
        have hq := slotUnder_split hk
        generalize hd : q.drop ((σ.slotsPath ty).length + 1) = d at hq
        subst hq
        simp only [afterPath, he, hk, drop_slot] at h
        split at h
        · next hc =>
          have ih := runSteps_hit laws hidx htail hnil rest e d h
          refine ⟨fun o w => ?_, fun h0 => by simp at h0⟩
          simp only [runSteps, he, List.map_cons, Bool.or_false]
          have hp : σ.slotsPath ty ++ k :: d = (σ.slotsPath ty ++ [k]) ++ d := by simp
          rw [hp]
          refine Hit.step ?_ (fun o' w' _ _ => ih.1 o' w') fun h0 => ⟨by rw [ih.2 h0]; rfl, rfl, rfl⟩
          by_cases ho : slotIsOffset σ ty = true
          · rw [ite_eq_left ho]
            refine ⟨StateSetting.wild_of_element he, k, rfl, fun n hn => ?_⟩
            have h1 := offset_slot laws ho hn
            have h2 := hidx x _ (hc ho)
            have h3 : ZBound.val L g { names := [x] } = g x [] + (0 + 0) := rfl
            have h4 : ZBound.val L g (ZBound.next { names := [x] }) = g x [] + (0 + (0 + 1)) := rfl
            refine ⟨by rw [h3]; omega, fun b hb => ?_⟩
            cases hb
            rw [h4]
            omega
          · rw [ite_eq_right ho]
            exact ⟨StateSetting.wild_of_element he, k, rfl, fun _ _ => trivial⟩
        · cases h

/-- The same in a content the path leads in as where it was taken, as in any
type two offsets that one content admits have two slots. -/
theorem runSteps_led (laws : StateLaws σ) {g : String → Mem} {tail : σ.Ty → List ZoneStep} {el : σ.Ty} {r : Path}
    (htail : ∀ o w, Hit σ o w el ((tail el).map (·.sem (ZBound.val L g))) none false r) (hnil : r = [] → tail el = []) :
    ∀ (path : SPath) (a : Option Owned) (o w : Owned) (ty : σ.Ty) (t : Path),
      Aligned σ (fun x => g x []) path a (some o) ty → leadPath σ (fun x => g x []) a ty path = some (t, el) →
      Hit σ o w ty ((runSteps σ true tail ty path).map (·.sem (ZBound.val L g))) none false (t ++ r)
  | [], _, o, w, _, _, _, hl => by
    cases hl
    exact htail o w
  | s :: path, a, o, w, ty, _, ha, hl => by
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some hl
    rw [List.append_assoc]
    have hend : t2 ++ r = [] → (runSteps σ true tail el1 path).map (·.sem (ZBound.val L g)) = [] ∧
        (none : Option ZWord) = none ∧ false = false := by
      intro he
      obtain ⟨h3, h4⟩ := List.append_eq_nil_iff.1 he
      refine ⟨?_, rfl, rfl⟩
      cases path with
      | nil =>
        cases h2
        show (tail el).map _ = []
        rw [hnil h4]
        rfl
      | cons s1 path => exact absurd h3 (lead_ne (List.cons_ne_nil _ _) h2)
    cases s with
    | field f =>
      obtain ⟨i, hf, rfl⟩ := stepPart_lies h1
      simp only [runSteps, hf, List.map_cons]
      refine Hit.step (st := .field f) (field_part hf) (fun o' w' ho _ => ?_) hend
      have h3 : Aligned σ (fun x => g x []) path (a.bind fun x => x.at? [i]) (o.at? [i]) el1 := ha i el1 hf
      rw [ho] at h3
      exact runSteps_led laws htail hnil path _ o' w' el1 t2 h3 h2
    | payload u f =>
      simp only [runSteps]
      exact .here o w ty _
    | index x =>
      obtain ⟨a', rfl, h3⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨o', ho, hwin, hrest⟩ := ha a' rfl
      cases ho
      have h3 : (ObservationStep.index (g x [])).part σ a' ty = some (t1, el1) := h3
      simp only [ObservationStep.part] at h3
      split at h3
      · next el' k he hk =>
        cases h3
        simp only [runSteps, he, Bool.or_true, ↓reduceIte, List.map_cons]
        refine Hit.step (el := el1) ?_ (fun o' w' ho _ => ?_) hend
        · refine ⟨StateSetting.wild_of_element he, k, rfl, fun z hz => ?_⟩
          have h5 : g x [] = z :=
            (laws.slots_aligned ty a' o (g x []) z k k hwin.tag hwin.count (hwin.support (g x [])) hk hz).1 rfl
          have h6 : ZBound.val L g { names := [x] } = g x [] + (0 + 0) := rfl
          have h7 : ZBound.val L g (ZBound.next { names := [x] }) = g x [] + (0 + (0 + 1)) := rfl
          refine ⟨by rw [h6]; omega, fun b hb => ?_⟩
          cases hb
          rw [h7]
          omega
        · have h4 := hrest _ el1 h1
          rw [ho] at h4
          exact runSteps_led laws htail hnil path _ o' w' el1 t2 h4 h2
      · cases h3

theorem val_plus (g : String → Mem) (b : ZBound) (x : String) :
    ZBound.val L g (b.plus x) = g x [] + ZBound.val L g b := rfl

theorem foldr_add (f : String → Int) (c d : Int) : ∀ xs : List String,
    xs.foldr (fun x z => f x + z) (c + d) = xs.foldr (fun x z => f x + z) c + d
  | [] => rfl
  | x :: xs => by
    simp only [List.foldr_cons, foldr_add f c d xs]
    omega

theorem val_next (g : String → Mem) (b : ZBound) : ZBound.val L g b.next = ZBound.val L g b + 1 := by
  unfold ZBound.val ZBound.next
  dsimp only
  rw [← Int.add_assoc]
  exact foldr_add (fun x => g x []) _ 1 b.names

/-- A part below a value at or below the fields a row names there is at their
place. -/
theorem fieldsBelow_hit (laws : StateLaws σ) {e : σ.Ty} {elTy : Option σ.Ty} {more : SPath} {r : Path}
    (hr : ∀ e', elTy = some e' → ∀ t u, fieldsAt σ e' (fieldSteps more) = some (t, u) → t <+: r) :
    (∀ o w, Hit σ o w e ((fieldsBelow σ e elTy more).map (·.sem val)) none false r) ∧
      (r = [] → fieldsBelow σ e elTy more = []) := by
  unfold fieldsBelow
  split
  · next hc =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    cases elTy with
    | none => cases hc1
    | some e1 =>
      have h2 : e1 = e := laws.same_ty _ _ hc1
      subst h2
      obtain ⟨⟨t, e'⟩, hf⟩ := Option.isSome_iff_exists.1 hc2
      have h3 := fields_hit (val := val) _ e1 e' t r hf (hr e1 rfl t e' hf)
      exact ⟨h3.1, fun h0 => by rw [h3.2 h0]; rfl⟩
  · exact ⟨fun o w => .here o w e r, fun _ => rfl⟩

/-- A part at or below an element of a run is at the run's place. -/
theorem run_hit (laws : StateLaws σ) {g : String → Mem} {idx : String → Option Int}
    (hidx : ∀ x n, idx x = some n → g x [] = n) {u : RunAt} {ty cty : σ.Ty} {qp r : Path} {m : Nat} {i : Int}
    {k : Option String} {more : SPath} {elTy : Option σ.Ty} {led : Bool}
    (h : afterPath σ idx ty u.path qp = some (cty, σ.slotsPath cty ++ [m]))
    (hspan : ∀ s, u.span = some s → Int.ofNat m = ZBound.val L g s.1 + i ∧ Int.ofNat m < ZBound.val L g s.2)
    (hi0 : 0 ≤ i)
    (hk : ∀ x, k = some x → i = g x [])
    (hr : ∀ e, elTy = some e → ∀ t e', fieldsAt σ e (fieldSteps more) = some (t, e') → t <+: r) (o w : Owned)
    (hled : led = true → ∃ a t, leadPath σ (fun x => g x []) a ty u.path = some (t, cty) ∧
      Aligned σ (fun x => g x []) u.path a (some o) ty ∧ qp = t ++ (σ.slotsPath cty ++ [m])) :
    Hit σ o w ty ((u.zone σ led ty elTy k more).steps.map (·.sem (ZBound.val L g))) none false (qp ++ r) := by
  have h1 := after_append r _ _ _ _ _ h
  have hnil : (σ.slotsPath cty ++ [m]) ++ r = [] → u.tail σ elTy k more cty = [] := by
    intro h0
    simp at h0
  have htail : ∀ o w, Hit σ o w cty ((u.tail σ elTy k more cty).map (·.sem (ZBound.val L g))) none false
      ((σ.slotsPath cty ++ [m]) ++ r) := by
    intro o w
    unfold RunAt.tail
    cases he : σ.element cty with
    | none => exact .here o w cty _
    | some e =>
      dsimp only
      rw [List.map_cons]
      have below := fieldsBelow_hit (val := ZBound.val L g) laws (e := e) hr
      refine Hit.step ?_ (fun o' w' _ _ => below.1 o' w') fun h0 => ⟨by rw [below.2 h0]; rfl, rfl, rfl⟩
      by_cases ho : slotIsOffset σ cty = true
      · rw [ite_eq_left ho]
        cases hs : u.span with
        | none => exact ⟨StateSetting.wild_of_element he, m, rfl, fun _ _ => trivial⟩
        | some s =>
          obtain ⟨lo, hi⟩ := s
          obtain ⟨hlo, hhi⟩ := hspan _ hs
          dsimp only at hlo hhi ⊢
          cases k with
          | none =>
            refine ⟨StateSetting.wild_of_element he, m, rfl, fun n hn => ?_⟩
            have h2 := offset_slot laws ho hn
            refine ⟨by omega, fun b hb => ?_⟩
            cases hb
            omega
          | some x =>
            refine ⟨StateSetting.wild_of_element he, m, rfl, fun n hn => ?_⟩
            have h2 := offset_slot laws ho hn
            have h3 := hk x rfl
            have h4 := val_plus (L := L) g lo x
            have h5 := val_next (L := L) g (lo.plus x)
            refine ⟨by omega, fun b hb => ?_⟩
            cases hb
            omega
      · rw [ite_eq_right ho]
        exact ⟨StateSetting.wild_of_element he, m, rfl, fun _ _ => trivial⟩
  cases led with
  | false => exact (runSteps_hit laws hidx htail hnil u.path ty (qp ++ r) h1).1 o w
  | true =>
    obtain ⟨a, t, h2, h3, rfl⟩ := hled rfl
    rw [List.append_assoc]
    exact runSteps_led laws htail hnil u.path a o w ty t h3 h2

/-- A place a target's path leads to, by the path from the root's place. -/
theorem past_spec {t : RefTarget} (hproj : t.projection = none) {idx : String → Option Int} {base : Option Place}
    {parent : Option Held} {ty : Option σ.Ty} {p : Place} {el : σ.Ty} {q : Path}
    (h : t.past σ idx base parent ty p = some (el, q)) :
    ∃ b tt qp, base = some b ∧ ty = some tt ∧ p = ⟨b.root, b.path ++ qp⟩ ∧
      afterPath σ idx tt t.path qp = some (el, q) := by
  unfold RefTarget.past RefTarget.start at h
  rw [hproj] at h
  cases base with
  | none => cases h
  | some b =>
    cases ty with
    | none => cases h
    | some tt =>
      dsimp only at h
      split at h
      · next hc =>
        obtain ⟨qp, rfl⟩ := covers_split hc
        dsimp only at h
        rw [List.drop_left] at h
        exact ⟨b, tt, qp, rfl, rfl, rfl, h⟩
      · cases h

/-- A part at or below a place a header's target gives is in the target's
zone: `r` is what the place has below the target's path, `s` the part's path
from the place. -/
theorem head_hit (laws : StateLaws σ) {g : String → Mem} {idx : String → Option Int}
    (hidx : ∀ x n, idx x = some n → g x [] = n) {t : RefTarget} {ty el : σ.Ty} {qp r s : Path} {rt : Option σ.Ty}
    {more : SPath} (h : afterPath σ idx ty t.path qp = some (el, r)) (hplain : t.capture = .plain → r = [])
    (hrun : t.capture.isRun = true → (σ.element el).isSome = true → (slotUnder σ el r).isSome = true)
    (hs : t.capture = .plain → ∀ e, rt = some e → ∀ u e', fieldsAt σ e (fieldSteps more) = some (u, e') → u <+: s)
    (o w : Owned) :
    Hit σ o w ty ((t.headZone σ ty rt more).steps.map (·.sem (ZBound.val L g))) none false (qp ++ s) := by
  refine (runSteps_hit laws hidx ?_ ?_ t.path ty (qp ++ s) (after_append s _ _ _ _ _ h)).1 o w
  · intro o w
    split
    · next hp =>
      have hp := beq_iff_eq.1 hp
      rw [hplain hp, List.nil_append]
      exact (fieldsBelow_hit laws (hs hp)).1 o w
    · split
      · next hr =>
        rw [Bool.and_eq_true] at hr
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hr.2
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hrun hr.1 hr.2)
        have hsplit := slotUnder_split hk
        generalize r.drop ((σ.slotsPath el).length + 1) = d at hsplit
        have hp : r ++ s = (σ.slotsPath el ++ [k]) ++ (d ++ s) := by
          rw [hsplit]
          simp
        rw [hp]
        exact Hit.step (st := .elems fun _ => True) ⟨StateSetting.wild_of_element he, k, rfl, fun _ _ => trivial⟩
          (fun o' w' _ _ => .here o' w' e _) fun _ => ⟨rfl, rfl, rfl⟩
      · exact .here o w el _
  · intro h0
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h0
    split
    · next hp => exact (fieldsBelow_hit (val := ZBound.val L g) laws (hs (beq_iff_eq.1 hp))).2 h2
    · split
      · next hr =>
        rw [Bool.and_eq_true] at hr
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hrun hr.1 hr.2)
        have hsplit := congrArg List.length (slotUnder_split hk)
        rw [h1] at hsplit
        simp at hsplit
      · rfl

/-- An element the slot of a target selects lies along the target's path. -/
theorem slotAt_spec {t : RefTarget} (hproj : t.projection = none) {idx : String → Option Int} {base : Option Place}
    {parent : Option Held} {ty : Option σ.Ty} {p : Place} {m : Nat}
    (h : t.slotAt σ idx base parent ty p = some m) :
    ∃ b tt qp cty, base = some b ∧ ty = some tt ∧ p = ⟨b.root, b.path ++ qp⟩ ∧
      afterPath σ idx tt t.path qp = some (cty, σ.slotsPath cty ++ [m]) := by
  unfold RefTarget.slotAt at h
  split at h
  · next cty q hq =>
    split at h
    · next hlen =>
      obtain ⟨b, tt, qp, h3, h4, h5, h6⟩ := past_spec hproj hq
      refine ⟨b, tt, qp, cty, h3, h4, h5, ?_⟩
      have h1 := slotUnder_split h
      have h2 : q.drop ((σ.slotsPath cty).length + 1) = [] := by
        rw [← hlen]
        exact List.drop_length
      rw [h2] at h1
      rw [h6, h1]
    · cases h
  · cases h

theorem offsets_at {a b i j : Nat} (h : (offsets a b)[i]? = some j) : j = i + a ∧ j < b := by
  unfold offsets at h
  rw [List.getElem?_map] at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hk
  rw [List.length_range] at h1
  rw [List.getElem_range] at h2
  omega

/-- The part a walk finds lies in the one the path's first fields lead to. -/
theorem walk_fields {idx : String → Option Int} {path : SPath} {w : Owned} {ty el e : σ.Ty} {t tail : Path}
    (h : walkPath σ idx w ty path = some (tail, el)) (hf : fieldsAt σ ty (fieldSteps path) = some (t, e)) : t <+: tail := by
  obtain ⟨S, hS⟩ := fieldSteps_split path
  have h1 := walk_lead (val := fun x => (idx x).getD 0) (fun x n hx => by simp only [hx, Option.getD_some]) path w ty el
    tail h
  have h2 : leadPath σ (fun x => (idx x).getD 0) (some w) ty ((fieldSteps path).map .field ++ S) = some (tail, el) := by
    rw [← hS]
    exact h1
  rw [lead_append, lead_fields, hf, Option.bind_some] at h2
  obtain ⟨r, _, h3⟩ := Option.map_eq_some_iff.1 h2
  cases h3
  exact List.prefix_append _ _

/-- A path that continues the one place of a reference leads to a part at or
below it. -/
theorem place_at {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent : Option Held}
    {p : Place} {ty : Option σ.Ty} {version : Option Owned} {path : SPath} {r : Place × Path}
    (h : src.placeAddress σ idx base parent p ty version path = some r) :
    ∃ q s, src.versionPath base parent p = some q ∧ r.2 = q ++ s ∧
      ∀ el, ty.bind σ.referent = some el → ∀ t e, fieldsAt σ el (fieldSteps path) = some (t, e) → t <+: s := by
  unfold RangeSource.placeAddress at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨el, hel, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨q, ?_⟩
  split at h
  · next hnil =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨[], hq, (List.append_nil _).symm, fun e _ t u ht => ?_⟩
    rw [List.isEmpty_iff.1 hnil] at ht
    cases ht
    exact List.nil_prefix
  · obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨tail, _⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨tail, hq, rfl, fun e he t u ht => ?_⟩
    rw [hel] at he
    cases he
    exact walk_fields hw ht

theorem element_none {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent : Option Held}
    {ty : Option σ.Ty} {version : Option Owned} {path : SPath} {r : Place × Path}
    (h : src.elementAddress σ idx base parent none ty version path = some r) : False := by
  cases path with
  | nil => simp [RangeSource.elementAddress] at h
  | cons s rest =>
    cases s with
    | field _ => simp [RangeSource.elementAddress] at h
    | payload _ _ => simp [RangeSource.elementAddress] at h
    | index x =>
      cases hz : idx x with
      | none => simp [RangeSource.elementAddress, hz] at h
      | some z => simp [RangeSource.elementAddress, hz, guard] at h

/-- A path through a run leads to the element at an offset of it, or to a part
of that element at or below the one the path's fields lead to. -/
theorem element_at {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent : Option Held}
    {c : Held} {ty : Option σ.Ty} {version : Option Owned} {x : String} {rest : SPath} {p : Place} {q : Path}
    (h : src.elementAddress σ idx base parent (some c) ty version (.index x :: rest) = some (p, q)) :
    ∃ z p0 q0 el r, idx x = some z ∧ 0 ≤ z ∧ derefStep c (.index z.toNat) = some (.inl p0) ∧
      src.versionPath base parent p0 = some q0 ∧ (ty.bind σ.referent).bind σ.element = some el ∧ q = q0 ++ r ∧
      p = ⟨p0.root, p0.path ++ r⟩ ∧ (∃ child t, walkPath σ idx child el rest = some (r, t)) ∧
      ∀ t e, fieldsAt σ el (fieldSteps rest) = some (t, e) → t <+: r := by
  cases hz : idx x with
  | none => simp [RangeSource.elementAddress, hz] at h
  | some z =>
    by_cases h0 : 0 ≤ z
    · cases hd : derefStep c (.index z.toNat) with
      | none => simp [RangeSource.elementAddress, hz, h0, guard, hd] at h
      | some o =>
        cases o with
        | inr _ => simp [RangeSource.elementAddress, hz, h0, guard, hd] at h
        | inl p0 =>
          cases hr : src.versionPath base parent p0 with
          | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr] at h
          | some q0 =>
            cases he : (ty.bind σ.referent).bind σ.element with
            | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, he] at h
            | some el =>
              cases version with
              | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, he] at h
              | some w =>
                cases rest with
                | nil =>
                  cases hg : (w.setAt q0 none).isSome with
                  | false => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hg, option_failure] at h
                  | true =>
                    have h' : some (p0, q0) = some (p, q) := by
                      simpa [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hg] using h
                    cases h'
                    refine ⟨z, _, _, el, [], rfl, h0, hd, hr, rfl, (List.append_nil _).symm, by rw [List.append_nil], ⟨w, el, rfl⟩,
                      fun t e ht => ?_⟩
                    cases ht
                    exact List.nil_prefix
                | cons s' rest =>
                  cases hc : w.at? q0 with
                  | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc] at h
                  | some child =>
                    cases hw : walkPath σ idx child el (s' :: rest) with
                    | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc, hw] at h
                    | some r =>
                      obtain ⟨tail, t⟩ := r
                      have h' : some ((⟨p0.root, p0.path ++ tail⟩ : Place), q0 ++ tail) = some (p, q) := by
                        simpa [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc, hw] using h
                      cases h'
                      exact ⟨z, p0, q0, el, tail, rfl, h0, hd, hr, rfl, rfl, rfl, ⟨child, t, hw⟩,
                        fun t e ht => walk_fields hw ht⟩
    · simp [RangeSource.elementAddress, hz, h0, guard, option_failure] at h

/-! ## What a write at an element puts there -/

/-- A part `n` steps below a value of a type: a field at each, or a slot. -/
inductive PartBelow (σ : StateSetting) : σ.Ty → Nat → Path → σ.Ty → Prop where
  | nil (ty : σ.Ty) : PartBelow σ ty 0 [] ty
  | field {ty e el : σ.Ty} {f : String} {i n : Nat} {p : Path} :
      σ.field ty f = some (i, e) → PartBelow σ e n p el → PartBelow σ ty (n + 1) ([i] ++ p) el
  | slot {ty e el : σ.Ty} {k n : Nat} {p : Path} :
      σ.element ty = some e → PartBelow σ e n p el → PartBelow σ ty (n + 1) ((σ.slotsPath ty ++ [k]) ++ p) el

theorem PartBelow.at_nil {ty el : σ.Ty} {n : Nat} {p : Path} (h : PartBelow σ ty n p el) (hp : p = []) :
    n = 0 ∧ el = ty := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | field _ _ => simp at hp
  | slot _ _ => simp at hp

theorem walk_below {idx : String → Option Int} : ∀ (path : SPath) (w : Owned) (ty el : σ.Ty) (t : Path),
    path.all isField = true → walkPath σ idx w ty path = some (t, el) → PartBelow σ ty path.length t el
  | [], w, ty, el, t, _, h => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil _
  | .field f :: rest, w, ty, el, t, ha, h => by
    simp only [walkPath] at h
    cases hf : σ.field ty f with
    | none => rw [hf] at h; cases h
    | some e =>
      obtain ⟨i, e⟩ := e
      rw [hf] at h
      dsimp only at h
      cases hc : w.at? [i] with
      | none =>
        rw [hc] at h
        dsimp only at h
        split at h
        · next hr =>
          rw [Bool.and_eq_true] at hr
          rw [List.isEmpty_iff.1 hr.1]
          cases h
          exact PartBelow.field hf (.nil _)
        · cases h
      | some c =>
        rw [hc] at h
        dsimp only at h
        obtain ⟨⟨r, el2⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        cases h2
        exact PartBelow.field hf (walk_below rest c e _ r (by
          rw [List.all_cons, Bool.and_eq_true] at ha
          exact ha.2) h1)
  | .index _ :: _, _, _, _, _, ha, _ => by simp [isField] at ha
  | .payload _ _ :: _, _, _, _, _, ha, _ => by simp [isField] at ha

/-- What is left of a path is below a value of the type the symbolic path
leads to. -/
theorem after_ty {idx : String → Option Int} : ∀ (path : SPath) (ty : σ.Ty) (q : Path) {e : σ.Ty} {r : Path},
    afterPath σ idx ty path q = some (e, r) → pathTy σ ty path = some e
  | [], ty, q, _, _, h => by
    simp only [afterPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .field f :: rest, ty, q, e, r, h => by
    cases hf : σ.field ty f with
    | none => simp only [afterPath, hf, reduceCtorEq] at h
    | some x =>
      cases q with
      | nil => simp only [afterPath, hf, reduceCtorEq] at h
      | cons j q =>
        simp only [afterPath, hf] at h
        split at h
        · simp only [pathTy, hf, Option.bind_some, after_ty rest x.2 q h]
        · cases h
  | .payload vn f :: rest, ty, q, e, r, h => by
    cases hf : σ.payloadField ty vn f with
    | none => simp only [afterPath, hf, reduceCtorEq] at h
    | some x =>
      cases q with
      | nil => simp only [afterPath, hf, reduceCtorEq] at h
      | cons j q =>
        simp only [afterPath, hf] at h
        split at h
        · simp only [pathTy, hf, Option.bind_some, after_ty rest x.2 q h]
        · cases h
  | .index x :: rest, ty, q, e, r, h => by
    cases he : σ.element ty with
    | none => simp only [afterPath, he, reduceCtorEq] at h
    | some e1 =>
      cases hk : slotUnder σ ty q with
      | none => simp only [afterPath, he, hk, reduceCtorEq] at h
      | some k =>
        simp only [afterPath, he, hk] at h
        split at h
        · simp only [pathTy, he, Option.bind_some, after_ty rest e1 _ h]
        · cases h

theorem after_below {idx : String → Option Int} {n : Nat} {el e : σ.Ty} {r : Path} (h0 : PartBelow σ e n r el) :
    ∀ (path : SPath) (ty : σ.Ty) (q : Path),
      path.all (fun s => match s with | .payload _ _ => false | _ => true) = true →
      afterPath σ idx ty path q = some (e, r) → PartBelow σ ty (path.length + n) q el
  | [], ty, q, _, h => by
    simp only [afterPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.length_nil, Nat.zero_add]
    exact h0
  | .payload _ _ :: _, _, _, ha, _ => by simp at ha
  | .field f :: rest, ty, q, ha, h => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    cases hf : σ.field ty f with
    | none => simp only [afterPath, hf, reduceCtorEq] at h
    | some x =>
      cases q with
      | nil => simp only [afterPath, hf, reduceCtorEq] at h
      | cons j q =>
        simp only [afterPath, hf] at h
        split at h
        · next hj =>
          subst hj
          rw [List.length_cons, Nat.add_right_comm]
          exact PartBelow.field hf (after_below h0 rest x.2 q ha.2 h)
        · cases h
  | .index x :: rest, ty, q, ha, h => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    cases he : σ.element ty with
    | none => simp only [afterPath, he, reduceCtorEq] at h
    | some e1 =>
      cases hk : slotUnder σ ty q with
      | none => simp only [afterPath, he, hk, reduceCtorEq] at h
      | some k =>
        have hq := slotUnder_split hk
        generalize hd : q.drop ((σ.slotsPath ty).length + 1) = d at hq
        subst hq
        simp only [afterPath, he, hk, drop_slot] at h
        split at h
        · rw [List.length_cons, Nat.add_right_comm]
          have hp : σ.slotsPath ty ++ k :: d = (σ.slotsPath ty ++ [k]) ++ d := by simp
          rw [hp]
          exact PartBelow.slot he (after_below h0 rest e1 d ha.2 h)
        · cases h

/-- A value put at a part is what a path that selects the part holds then. -/
theorem below_put (laws : StateLaws σ) {ty el : σ.Ty} {n : Nat} {p : Path} (h : PartBelow σ ty n p el) {y : Owned} :
    ∀ {o w : Owned}, p ≠ [] → o.setAt p (some y) = some w →
      ∃ S : List ZStep, S.length ≤ n ∧ Hit σ o w ty S none false p ∧
        ∀ q, Touches σ L ty S none q → leaf σ L q w ty = leaf σ L (q.drop n) y el := by
  -- one step to a part, and what is put below it
  have step : ∀ {ty e el : σ.Ty} {n : Nat} {t p : Path} {st : ZStep} {o w : Owned}, t ≠ [] →
      StepPart σ o ty st t e → stepTy σ ty st = some e →
      (∀ s, StepMatches L st s → ∃ a, partStep L s = some a ∧ a.part σ o ty = some (t, e)) →
      (p = [] → n = 0 ∧ el = e) →
      (∀ {o w : Owned}, p ≠ [] → o.setAt p (some y) = some w →
        ∃ S : List ZStep, S.length ≤ n ∧ Hit σ o w e S none false p ∧
          ∀ q, Touches σ L e S none q → leaf σ L q w e = leaf σ L (q.drop n) y el) →
      o.setAt (t ++ p) (some y) = some w →
      ∃ S : List ZStep, S.length ≤ n + 1 ∧ Hit σ o w ty S none false (t ++ p) ∧
        ∀ q, Touches σ L ty S none q → leaf σ L q w ty = leaf σ L (q.drop (n + 1)) y el := by
    intro ty e el n t p st o w hne hst hty hm hnil ih hw
    have hk := Writes.keeps_of_setAt laws ty hne hw
    -- the step finds the part in the new value too
    have sel : ∀ {s : PathVal} {q : List PathVal} {c : Owned}, StepMatches L st s → w.at? t = some c →
        leaf σ L (s :: q) w ty = leaf σ L q c e := by
      intro s q c hs hc
      obtain ⟨a, h1, h2⟩ := hm s hs
      exact leaf_step h1 ((part_kept laws h2 hk).trans h2) hc
    have split : ∀ {S : List ZStep} {q : List PathVal}, Touches σ L ty (st :: S) none q →
        ∃ s q', q = s :: q' ∧ StepMatches L st s ∧ Touches σ L e S none q' := by
      intro S q ht
      cases q with
      | nil => simp [Touches] at ht
      | cons s q =>
        simp only [Touches] at ht
        obtain ⟨h1, e', h2, h3⟩ := ht
        rw [hty] at h2
        cases h2
        exact ⟨s, q, rfl, h1, h3⟩
    rcases Writes.put_child hne hw with ⟨h1, h2⟩ | ⟨c, d, h1, h2, h3, h4⟩
    · subst h1
      obtain ⟨rfl, rfl⟩ := hnil rfl
      refine ⟨[st], Nat.le_refl _, Hit.step hst (fun o' z' _ _ => .here o' z' _ _) fun _ => ⟨rfl, rfl, rfl⟩, fun q ht => ?_⟩
      obtain ⟨s, q', rfl, hs, _⟩ := split ht
      exact sel hs h2
    · obtain ⟨S, hl, h5, h6⟩ := ih h3 h4
      refine ⟨st :: S, Nat.succ_le_succ hl, Hit.step hst (fun o' z' ho hz => ?_) fun h => absurd h h3, fun q ht => ?_⟩
      · rw [h1] at ho
        rw [h2] at hz
        cases ho
        cases hz
        exact h5
      · obtain ⟨s, q', rfl, hs, hq⟩ := split ht
        exact (sel hs h2).trans (h6 q' hq)
  induction h with
  | nil ty => exact fun hp => absurd rfl hp
  | @field ty e el f i n p hf hl ih =>
    intro o w _ hw
    exact step (st := .field f) (by simp) (field_part hf) (by simp only [stepTy, hf, Option.map_some])
      (fun s hs => ⟨_, hs, field_part hf⟩) hl.at_nil ih hw
  | @slot ty e el k n p he hl ih =>
    intro o w _ hw
    refine step (st := .elems fun x => σ.slot ty o x = some k) (by simp) ⟨StateSetting.wild_of_element he, k, rfl, fun _ h => h⟩ he
      (fun s hs => ?_) hl.at_nil ih hw
    obtain ⟨x, rfl, hx⟩ := hs
    exact ⟨.index x, rfl, by simp only [ObservationStep.part, he, hx]; rfl⟩

/-- Along a path, and along each that shares the steps to the part, the new
value holds what the old one did, or along each what is put, from the step the
part lies at on. -/
theorem below_or (laws : StateLaws σ) {ty el : σ.Ty} (hs : SlotsBeside σ ty) {n : Nat} {p : Path}
    (h : PartBelow σ ty n p el) {y o w : Owned} (hp : p ≠ []) (hw : o.setAt p (some y) = some w) (q : List PathVal) :
    (∀ r : List PathVal, r.take n = q.take n → leaf σ L r w ty = leaf σ L r o ty) ∨
      ∀ r : List PathVal, r.take n = q.take n → leaf σ L r w ty = leaf σ L (r.drop n) y el := by
  obtain ⟨S, hl, h1, h2⟩ := below_put (L := L) laws h hp hw
  by_cases ht : Touches σ L ty S none q
  · exact .inr fun r hr => h2 r (touches_take S ty n q r hl hr ht)
  · have hc : Changed (fun x => x = p) o w := .set rfl hp hw (.refl _)
    refine .inl fun r hr => leaf_beside laws r o w ty _ _ hc.beside hs (fun x hx => ?_) fun _ h => h.elim
    subst hx
    exact ⟨S, none, h1, fun h => ht (touches_take S ty n r q hl hr.symm h)⟩

/-- Below an element a step names, a part a row names lies in the element. -/
theorem projected_index {idx : String → Option Int} {rest : ObservationPath} {ty : σ.Ty} {a : Owned} {n : Int}
    {x : ObservedPart} (hx : x ∈ observePath σ idx (.index n :: rest) [] ty (some a) true) (hs : x.support = false) :
    ∃ el w, σ.element ty = some el ∧ 0 ≤ n ∧ x ∈ observePath σ idx rest [n.toNat] el w false := by
  cases he : σ.element ty with
  | none =>
    simp only [observePath, he, List.mem_singleton] at hx
    rw [hx] at hs
    cases hs
  | some el =>
    by_cases hc : 0 ≤ n ∧ n.toNat < a.partCount
    · simp only [observePath, he, ↓reduceIte, ite_eq_left hc, List.nil_append, List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx] at hs
        cases hs
      · exact ⟨el, _, rfl, hc.1, hx⟩
    · simp only [observePath, he, ↓reduceIte, ite_eq_right hc, List.nil_append, List.mem_singleton] at hx
      rw [hx] at hs
      cases hs

end Kernel.ObligationProblem
