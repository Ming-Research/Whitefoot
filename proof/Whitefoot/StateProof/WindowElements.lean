module

public import Whitefoot.StateProof.Beside
public import Whitefoot.StateProof.CallWrites.Fold
public import Whitefoot.StateProof.Growing
public import Whitefoot.StateProof.Values

/-!
# The element a take hands back

`State.backElement` follows one element of a window from the state a row left it in
back to the value that put it there [STATE-3]. The element is named by its distance from
the last one. A write or a call beside the window keeps the window. A write below it keeps
the length and every element but the one it is at or below, and a checked row at an end
of the window shifts the others together [OP-17], so the element followed is one element
all along. Where a step depends on the window's length, `State.entryLength` gives a
length a fact states or a bound of it.
-/

@[expose] public section

namespace Kernel.StateProof.WindowElements

open Growing

variable {σ : StateSetting} {st : State σ} {v : SValuation}

/-! ## A write below a window -/

/-- A write at or below a path is a write in what the path finds, and the path finds
the written value after it. -/
theorem walk_into (laws : StateLaws σ) {lit idx : String → Option Int}
    (hlit : ∀ x z, lit x = some z → idx x = some z) :
    ∀ (path place rest : SPath) (a b : Owned) (ty tq : σ.Ty) (q : Path) (y : Option Owned),
      rest ≠ [] → SPath.below lit place path = some rest → walkPath σ idx a ty place = some (q, tq) →
      a.setAt q y = some b →
      ∃ w w' t q', Writes.look σ idx a ty path = some w ∧ Writes.look σ idx b ty path = some w' ∧
        pathTy σ ty path = some t ∧ walkPath σ idx w t rest = some (q', tq) ∧ w.setAt q' y = some w'
  | [], place, rest, a, b, ty, tq, q, y, _, h, hw, hset => by
    have same : place = rest := by
      cases place <;> exact Option.some.inj h
    subst same
    exact ⟨a, b, ty, q, Writes.look_nil _ _ _, Writes.look_nil _ _ _, rfl, hw, hset⟩
  | _ :: _, [], _, _, _, _, _, _, _, _, h, _, _ => by simp [SPath.below] at h
  | s :: path, t :: place, rest, a, b, ty, tq, q, y, hne, h, hw, hset => by
    obtain ⟨o, tp, el, ho, hpart, hr⟩ := Writes.walk_uncons hw
    have htp := Writes.part_ne_nil hpart
    obtain ⟨hsame, hb⟩ : t.same lit s = true ∧ SPath.below lit place path = some rest := by
      unfold SPath.below at h
      split at h
      · next h1 => exact ⟨h1, h⟩
      · cases h
    have hpl : place ≠ [] := by
      intro he
      subst he
      cases path with
      | nil => exact hne (Option.some.inj hb).symm
      | cons _ _ => simp [SPath.below] at hb
    rcases hr with ⟨c, r, hc, hwc, hqr⟩ | ⟨he, _⟩
    · subst hqr
      have K : Writes.Keeps σ ty tp a b := Writes.keeps_of_setAt laws ty htp hset
      have hs : Writes.stepAt idx s = some o := (Writes.stepAt_same hlit hsame).symm.trans ho
      rcases Writes.put_child htp hset with ⟨h1, _⟩ | ⟨a1, b1, ha1, hb1, _, h1⟩
      · exact absurd h1 (Writes.walk_ne_nil hpl hwc)
      · rw [hc] at ha1
        cases ha1
        obtain ⟨w, w', t', q', g1, g2, g3, g4, g5⟩ :=
          walk_into laws hlit path place rest c b1 el tq r y hne hb hwc h1
        refine ⟨w, w', t', q', ?_, ?_, ?_, g4, g5⟩
        · rw [Writes.look_cons, hs]
          simp only [Option.bind_some]
          rw [hpart]
          simp only [Option.bind_some]
          rw [hc]
          exact g1
        · rw [Writes.look_cons, hs]
          simp only [Option.bind_some]
          rw [K.part laws hpart o, hpart]
          simp only [Option.bind_some]
          rw [hb1]
          exact g2
        · rw [Writes.part_pathTy (idx := idx) (w := a) (t := tp) (el := el) path
            (by rw [hs]; exact hpart)]
          exact g3
    · exact absurd he hpl

/-- A write at or below one element keeps the length and every other element, and a
write of the whole element puts its value there. -/
theorem element_write (laws : StateLaws σ) {idx : String → Option Int} {w w' : Owned} {ty tq : σ.Ty}
    {i : String} {rest : SPath} {q : Path} {y : Option Owned} {z : Int}
    (walk : walkPath σ idx w ty (.index i :: rest) = some (q, tq)) (set : w.setAt q y = some w')
    (at_ : idx i = some z) :
    σ.measure ty "len" w = σ.measure ty "len" w' ∧
      (∀ k, k ≠ z → σ.elementAt ty w' k = σ.elementAt ty w k) ∧
      (rest = [] → σ.elementAt ty w' z = y) := by
  obtain ⟨o, tp, el, ho, hpart, hr⟩ := Writes.walk_uncons walk
  have htp := Writes.part_ne_nil hpart
  have named : o = .index z := by
    have h1 : (idx i).map ObservationStep.index = some o := ho
    rw [at_] at h1
    exact (Option.some.inj h1).symm
  subst named
  obtain ⟨r, hq⟩ : ∃ r, q = tp ++ r := by
    rcases hr with ⟨_, r, _, _, h1⟩ | ⟨_, h1, _⟩
    · exact ⟨r, h1⟩
    · exact ⟨[], by rw [h1, List.append_nil]⟩
  have K : Writes.Keeps σ ty tp w w' := Writes.keeps_of_setAt laws ty htp (hq ▸ set)
  refine ⟨(K.layout (.measure "len") ((Writes.step_apart laws hpart).2.1 (.measure "len"))).2.2, ?_, ?_⟩
  · intro k ne
    unfold StateSetting.elementAt
    rw [K.part laws hpart]
    cases hp : ObservationStep.part σ w ty (.index k) with
    | none => rfl
    | some e =>
      obtain ⟨ts, el'⟩ := e
      simp only [Option.bind_some]
      rcases (Writes.step_apart laws hpart).1 _ ts el' hp with ⟨h1, _⟩ | hap
      · subst h1
        have eq := laws.parts_distinct ty w _ _ tp el el' hpart hp
        exact absurd (ObservationStep.index.inj eq).symm ne
      · exact K.other ts hap
  · intro whole
    subst whole
    have last : q = tp := by
      rcases hr with ⟨c, r', _, h1, h2⟩ | ⟨_, h1, _⟩
      · simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h1
        rw [h2, ← h1.1, List.append_nil]
      · exact h1
    unfold StateSetting.elementAt
    rw [K.part laws hpart, hpart, Option.bind_some]
    rcases Writes.put_child (q := []) htp (by rw [List.append_nil, ← last]; exact set) with
      ⟨_, h4⟩ | ⟨_, _, _, _, h4, _⟩
    · exact h4
    · exact absurd rfl h4

/-! ## A change beside a window -/

/-- Two paths that fields part lead apart in every value, so the place of one may be
found in an earlier value of the root. -/
theorem fields_beside (laws : StateLaws σ) {idx : String → Option Int} :
    ∀ (p place : SPath) (w0 a b : Owned) (ty tq : σ.Ty) (q r : Path) (y : Option Owned),
      SPath.fieldsPart p place = true → walkPath σ idx w0 ty place = some (q, tq) →
      a.setAt (q ++ r) y = some b → Writes.look σ idx b ty p = Writes.look σ idx a ty p := by
  intro p
  induction p with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ h
    simp [SPath.fieldsPart] at h
  | cons s p ih =>
    intro place w0 a b ty tq q r y h hw hset
    cases place with
    | nil => cases s <;> simp [SPath.fieldsPart] at h
    | cons t place =>
      cases s with
      | payload _ _ => simp [SPath.fieldsPart] at h
      | index _ => simp [SPath.fieldsPart] at h
      | field f =>
        cases t with
        | payload _ _ => simp [SPath.fieldsPart] at h
        | index _ => simp [SPath.fieldsPart] at h
        | field g =>
          obtain ⟨o, tp, el, ho, hpart0, hr⟩ := Writes.walk_uncons hw
          have named : ObservationStep.field g = o := Option.some.inj ho
          subst named
          have hpart : ObservationStep.part σ a ty (.field g) = some (tp, el) := hpart0
          have hne := Writes.part_ne_nil hpart
          obtain ⟨r0, hq⟩ : ∃ r0, q = tp ++ r0 := by
            rcases hr with ⟨_, r, _, _, h1⟩ | ⟨_, h1, _⟩
            · exact ⟨r, h1⟩
            · exact ⟨[], by rw [h1, List.append_nil]⟩
          have K : Writes.Keeps σ ty tp a b := Writes.keeps_of_setAt laws ty (q := r0 ++ r) hne
            (by rw [← List.append_assoc, ← hq]; exact hset)
          rw [Writes.look_cons, Writes.look_cons]
          show ((ObservationStep.part σ b ty (.field f)).bind fun e => (b.at? e.1).bind fun c =>
              Writes.look σ idx c e.2 p) = (ObservationStep.part σ a ty (.field f)).bind fun e =>
                (a.at? e.1).bind fun c => Writes.look σ idx c e.2 p
          rw [K.part laws hpart (.field f)]
          cases hp' : ObservationStep.part σ a ty (.field f) with
          | none => rfl
          | some e =>
            obtain ⟨ts, el'⟩ := e
            simp only [Option.bind_some]
            rcases (Writes.step_apart laws hpart).1 _ ts el' hp' with ⟨h1, h2⟩ | hap
            · subst h1
              subst h2
              have same := laws.parts_distinct ty a _ _ tp el el hpart hp'
              have names : g = f := ObservationStep.field.inj same
              subst names
              have tail : SPath.fieldsPart p place = true := by simpa [SPath.fieldsPart] using h
              have nonempty : place ≠ [] := by
                intro he
                subst he
                cases p with
                | nil => simp [SPath.fieldsPart] at tail
                | cons s _ => cases s <;> simp [SPath.fieldsPart] at tail
              rcases hr with ⟨c0, r', _, hwc, hqr⟩ | ⟨he, _⟩
              · subst hqr
                rw [List.append_assoc] at hset
                rcases Writes.put_child hne hset with ⟨h1, _⟩ | ⟨a1, b1, ha1, hb1, _, h1⟩
                · exact absurd (List.append_eq_nil_iff.1 h1).1 (Writes.walk_ne_nil nonempty hwc)
                · rw [ha1, hb1]
                  exact ih place c0 a1 b1 el tq r' r y tail hwc h1
              · exact absurd he nonempty
            · rw [K.other ts hap]

/-- The steps of `place` lead to the part `q` of a value, which may hold nothing at its
end. -/
def Along (σ : StateSetting) (idx : String → Option Int) : SPath → Owned → σ.Ty → Path → Prop
  | [], _, _, q => q = []
  | s :: place, a, ty, q => ∃ o tp el r, Writes.stepAt idx s = some o ∧
      ObservationStep.part σ a ty o = some (tp, el) ∧ q = tp ++ r ∧
      ((place = [] ∧ r = []) ∨ (place ≠ [] ∧ ∃ c, a.at? tp = some c ∧ Along σ idx place c el r))

theorem along_walk {idx : String → Option Int} : ∀ (place : SPath) (a : Owned) (ty tq : σ.Ty) (q : Path),
    walkPath σ idx a ty place = some (q, tq) → Along σ idx place a ty q
  | [], _, _, _, _, h => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | s :: place, a, ty, tq, q, h => by
    obtain ⟨o, tp, el, ho, hpart, hr⟩ := Writes.walk_uncons h
    rcases hr with ⟨c, r, hc, hwc, hqr⟩ | ⟨he, hqr, _⟩
    · by_cases he : place = []
      · subst he
        simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hwc
        unfold Along
        exact ⟨o, tp, el, r, ho, hpart, hqr, .inl ⟨rfl, hwc.1.symm⟩⟩
      · unfold Along
        exact ⟨o, tp, el, r, ho, hpart, hqr, .inr ⟨he, c, hc, along_walk place c el tq r hwc⟩⟩
    · unfold Along
      exact ⟨o, tp, el, [], ho, hpart, by rw [hqr, List.append_nil], .inl ⟨he, rfl⟩⟩

theorem along_ne_nil {idx : String → Option Int} {place : SPath} {a : Owned} {ty : σ.Ty} {q : Path}
    (nonempty : place ≠ []) (h : Along σ idx place a ty q) : q ≠ [] := by
  obtain ⟨s, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨o, tp, el, r, _, hpart, hq, _⟩ := h
  intro he
  rw [he] at hq
  exact Writes.part_ne_nil hpart (List.append_eq_nil_iff.1 hq.symm).1

/-- A change at or below the part some steps lead to leaves them leading there, and
leaves what a path apart from them finds. -/
theorem along_beside (laws : StateLaws σ) {lit idx : String → Option Int}
    (hlit : ∀ x z, lit x = some z → idx x = some z) :
    ∀ (place p : SPath) (a b : Owned) (ty : σ.Ty) (q r : Path) (y : Option Owned),
      Along σ idx place a ty q → a.setAt (q ++ r) y = some b →
      Along σ idx place b ty q ∧
        (SPath.apart lit p place = true → Writes.look σ idx b ty p = Writes.look σ idx a ty p)
  | [], p, _, _, _, _, _, _, h, _ => by
    refine ⟨h, fun apart => ?_⟩
    cases p <;> simp [SPath.apart] at apart
  | t :: place, p, a, b, ty, q, r, y, h, hset => by
    obtain ⟨o, tp, el, r0, ho, hpart, hq, hr⟩ := h
    have hne := Writes.part_ne_nil hpart
    subst hq
    rw [List.append_assoc] at hset
    have K : Writes.Keeps σ ty tp a b := Writes.keeps_of_setAt laws ty hne hset
    have child : ∀ c, place ≠ [] → a.at? tp = some c → Along σ idx place c el r0 →
        ∃ d, b.at? tp = some d ∧ c.setAt (r0 ++ r) y = some d := by
      intro c nonempty hc along
      rcases Writes.put_child hne hset with ⟨h1, _⟩ | ⟨a1, b1, ha1, hb1, _, h1⟩
      · exact absurd (List.append_eq_nil_iff.1 h1).1 (along_ne_nil nonempty along)
      · rw [hc] at ha1
        cases ha1
        exact ⟨b1, hb1, h1⟩
    refine ⟨?_, fun apart => ?_⟩
    · unfold Along
      refine ⟨o, tp, el, r0, ho, (K.part laws hpart o).trans hpart, rfl, ?_⟩
      rcases hr with ends | ⟨nonempty, c, hc, along⟩
      · exact .inl ends
      · obtain ⟨d, hd, set⟩ := child c nonempty hc along
        exact .inr ⟨nonempty, d, hd, (along_beside laws hlit place [] c d el r0 r y along set).1⟩
    · cases p with
      | nil => simp [SPath.apart] at apart
      | cons s p =>
        rw [Writes.look_cons, Writes.look_cons]
        cases hs : Writes.stepAt idx s with
        | none => rfl
        | some o' =>
          simp only [Option.bind_some]
          rw [K.part laws hpart o']
          cases hp' : ObservationStep.part σ a ty o' with
          | none => rfl
          | some e =>
            obtain ⟨ts, el'⟩ := e
            simp only [Option.bind_some]
            rcases (Writes.step_apart laws hpart).1 o' ts el' hp' with ⟨h1, h2⟩ | hap
            · subst h1
              subst h2
              have hoo : o = o' := laws.parts_distinct ty a o o' tp el el hpart hp'
              subst hoo
              have tail : SPath.apart lit p place = true := by
                unfold SPath.apart at apart
                rcases Bool.or_eq_true_iff.1 apart with h | h
                · exact (Writes.stepAt_apart hlit h hs ho).elim
                · exact (Bool.and_eq_true_iff.1 h).2
              rcases hr with ⟨he, _⟩ | ⟨nonempty, c, hc, along⟩
              · exact absurd he (apart_place tail)
              · obtain ⟨d, hd, set⟩ := child c nonempty hc along
                rw [hd, hc]
                exact (along_beside laws hlit place p c d el r0 r y along set).2 tail
            · rw [K.other ts hap]

/-! ## A call through one reference -/

theorem fold_keeps {at_ : Place → Option Path} {post : Owned} {q : Path} (ne : q ≠ []) {S : Owned → Prop}
    (keep : ∀ a r y b, S a → a.setAt (q ++ r) y = some b → S b) :
    ∀ (ps : List Place) (o w : Owned), (∀ x ∈ ps, ∃ r, at_ x = some (q ++ r)) →
      ps.foldlM (fun (acc : Owned) x => (at_ x).map (takeShared post acc)) o = some w → S o → S w
  | [], o, w, _, h, held => by
    rw [List.foldlM_nil] at h
    cases (Option.some.inj h)
    exact held
  | x :: ps, o, w, hx, h, held => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, h3, h4⟩ := rel_bind_some h
    refine fold_keeps ne keep ps o1 w (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h4 ?_
    obtain ⟨r, hp⟩ := hx x List.mem_cons_self
    have h5 : (at_ x).map (takeShared post o) = some o1 := h3
    rw [hp] at h5
    have h6 : takeShared post o (q ++ r) = o1 := Option.some.inj h5
    have he : ¬ (q ++ r).isEmpty = true := fun he => ne (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 he)).1
    unfold takeShared at h6
    split at h6
    · have h7 : post.takePart (q ++ r) o = o.setAt (q ++ r) (post.at? (q ++ r)) := by
        unfold Owned.takePart
        rw [ite_eq_right he]
      rw [h7] at h6
      cases hs : o.setAt (q ++ r) (post.at? (q ++ r)) with
      | none =>
        rw [hs] at h6
        rw [← show o = o1 from h6]
        exact held
      | some m =>
        rw [hs] at h6
        rw [show m = o1 from h6] at hs
        exact keep o r _ o1 held hs
    · rw [← h6]
      exact held

/-- What holds of the value before a call through one reference, and is kept by every
change at or below the part that names, holds of each version the call makes. -/
theorem only_through (wf : st.WellFormed = true) {src : RangeSource} {before : String} {b : Place} {q : Path}
    {ks : List Place} (placed : v.place src.root = some b)
    (held : contentIn (evalAll σ v st) src.ref = some (.ref ⟨b.root, b.path ++ q⟩ ks)) (ne : q ≠ [])
    {S : Owned → Prop} (keep : ∀ a r y c, S a → a.setAt (q ++ r) y = some c → S c)
    (start : ∀ a, contentValue (evalAll σ v st) before = some a → S a) :
    ∀ (n : Nat) (ver : String) (w : Owned), st.onlyThrough src before n ver = true →
      contentValue (evalAll σ v st) ver = some w → S w
  | 0, _, _, h, _ => by simp [State.onlyThrough] at h
  | n + 1, ver, w, h, hw => by
    unfold State.onlyThrough at h
    replace h := Bool.or_eq_true_iff.1 h
    rcases h with h | h
    · rw [beq_iff_eq.1 h] at hw
      exact start w hw
    split at h
    · next nm old before' from_ row ty hn =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨root, ref⟩, proj⟩, rest⟩ := h
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = ver at name
      subst name
      have h1 : nodeContent σ v (evalAll σ v st) st.tyOf ⟨nm, .ver (.region old before' from_ row), ty⟩ =
          some (.owned w) := (node_content wf v member).symm.trans (contentValue_some hw)
      have h3 := (region_taken h1).2
      obtain ⟨cap, rty, u, sel, ps, hcap, hrty, hu, hsel, hps⟩ := CallWrites.applyRegion_some h3
      rw [CallWrites.applyRegion_eq _ _ hcap hrty hu hsel hps] at h3
      cases hown : ownedOf (v.own nm) with
      | none =>
        rw [hown, Option.elim_none] at h3
        rw [h3] at hown
        cases hown
      | some post =>
        rw [hown, Option.elim_some] at h3
        obtain ⟨out, hout, he⟩ := rel_map_some h3
        cases he
        obtain ⟨o, ho, hout⟩ := rel_bind_some hout
        refine fold_keeps ne keep ps o _ (fun x hx => ?_) hout
          (only_through wf placed held ne keep start n old o rest ho)
        rw [ref, held] at hcap
        cases hcap
        unfold RowRegion.places at hps
        dsimp only at hps
        obtain ⟨_, _, hps⟩ := rel_bind_some hps
        obtain ⟨part, _, hx'⟩ := Extend.mapM_mem _ hps _ hx
        have hxe : x = ⟨b.root, b.path ++ (q ++ part.path)⟩ := by
          rw [← List.append_assoc]
          exact (Option.some.inj hx').symm
        refine ⟨part.path, ?_⟩
        rw [hxe, root, placed]
        exact versionPath_plain proj b _ _
    · next nm old call k t ty hn =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨root, ref⟩, proj⟩, rest⟩ := h
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = ver at name
      subst name
      have h1 : nodeContent σ v (evalAll σ v st) st.tyOf ⟨nm, .ver (.stored old call k t), ty⟩ =
          some (.owned w) := (node_content wf v member).symm.trans (contentValue_some hw)
      have h3 := stored_taken h1
      split at h3
      · next w1 hput =>
        cases h3
        obtain ⟨o, ho, hput⟩ := rel_bind_some hput
        have before := only_through wf placed held ne keep start n old o rest ho
        unfold TableCall.puts at hput
        split at hput
        · next ws _ pl p1 _ hplace =>
          obtain ⟨u, _, hput⟩ := rel_bind_some hput
          unfold TableTarget.place at hplace
          split at hplace
          · split at hplace
            · next pl' ks' hcap =>
              obtain ⟨p2, hp2, he⟩ := rel_map_some hplace
              cases he
              rw [ref, held] at hcap
              cases hcap
              rw [root, placed] at hp2
              rw [← Option.some.inj ((versionPath_plain proj b _ q).symm.trans hp2)] at hput
              unfold Owned.putPart at hput
              split at hput
              · cases hput
                exact before
              · split at hput
                · next empty => exact absurd (List.isEmpty_iff.1 empty) ne
                · exact keep o [] (some u) _ before (by rw [List.append_nil]; exact hput)
            · cases hplace
          · cases hplace
        · cases hput
      · exact only_through wf placed held ne keep start n old w rest (contentValue_of h3)
    · next nm chosen other ty hn =>
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = ver at name
      subst name
      have content := cond_content wf v member
      rw [ite_eq_left (show (v.holds [] && choiceHolds (evalAll σ v st) none) = true from rfl)] at content
      exact only_through wf placed held ne keep start n chosen w h (content.symm.trans hw)
    · cases h

/-- Where a reference with one target by a path has content, it is the place the path
leads to in the version the target names. -/
theorem one_place (wf : st.WellFormed = true) {src : RangeSource} {t : RefTarget} (found : st.onePlace src = some t)
    {cap : Held} (held : contentIn (evalAll σ v st) src.ref = some cap) :
    ∃ b w ty q el ks, v.place src.root = some b ∧ st.tyOf t.ver = some ty ∧
      contentValue (evalAll σ v st) t.ver = some w ∧
      walkPath σ (contentIndex (evalAll σ v st)) w ty t.path = some (q, el) ∧
      cap = .ref ⟨b.root, b.path ++ q⟩ ks := by
  unfold State.onePlace at found
  split at found
  · next nm t' ty _ hn =>
    split at found
    · next plain =>
      have eT := (Option.some.inj found).symm
      subst eT
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at plain
      obtain ⟨⟨capture, projection⟩, sameRoot⟩ := plain
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = src.ref at name
      rw [← name] at held
      have h5 := val_content wf member (sv := .ref [t]) rfl held
      simp only [nodeContent] at h5
      split at h5
      · next t2 ht2 =>
        have same : t2 = t := List.mem_singleton.1 (List.mem_of_find?_eq_some ht2)
        subst same
        rw [← sameRoot]
        obtain ⟨cond, root, ver, path, capture', projection', choice⟩ := t2
        dsimp only at capture projection
        subst capture projection
        have h2 : (match v.place root, contentValue (evalAll σ v st) ver, st.tyOf ver with
            | some p, some w, some ty =>
              (walkPath σ (contentIndex (evalAll σ v st)) w ty path).map fun (q, _) =>
                Held.ref ⟨p.root, p.path ++ q⟩ (((v.own nm).map Held.selectors).getD [])
            | _, _, _ => none) = some cap := h5
        split at h2
        · next b w ty' hb hw' ht' =>
          obtain ⟨⟨q, el⟩, hw, he⟩ := rel_map_some h2
          exact ⟨b, w, ty', q, el, _, hb, ht', hw', hw, he.symm⟩
        · cases h2
      · cases h5
    · cases found
  · cases found

/-- The reference a call wrote through has content where the version it left has. -/
theorem through_held (wf : st.WellFormed = true) {src : RangeSource} {before : String} :
    ∀ (n : Nat) (ver : String) (w : Owned), st.onlyThrough src before n ver = true →
      contentValue (evalAll σ v st) ver = some w →
      contentValue (evalAll σ v st) before = some w ∨ ∃ cap, contentIn (evalAll σ v st) src.ref = some cap
  | 0, _, _, h, _ => by simp [State.onlyThrough] at h
  | n + 1, ver, w, h, hw => by
    unfold State.onlyThrough at h
    replace h := Bool.or_eq_true_iff.1 h
    rcases h with h | h
    · rw [beq_iff_eq.1 h] at hw
      exact .inl hw
    split at h
    · next nm old before' from_ row ty hn =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = ver at name
      subst name
      have h1 : nodeContent σ v (evalAll σ v st) st.tyOf ⟨nm, .ver (.region old before' from_ row), ty⟩ =
          some (.owned w) := (node_content wf v member).symm.trans (contentValue_some hw)
      obtain ⟨cap, _, _, _, _, hcap, _⟩ := CallWrites.applyRegion_some (region_taken h1).2
      rw [h.1.1.2] at hcap
      exact .inr ⟨cap, hcap⟩
    · next nm old call k t ty hn =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = ver at name
      subst name
      have h1 : nodeContent σ v (evalAll σ v st) st.tyOf ⟨nm, .ver (.stored old call k t), ty⟩ =
          some (.owned w) := (node_content wf v member).symm.trans (contentValue_some hw)
      have h3 := stored_taken h1
      split at h3
      · next w1 hput =>
        obtain ⟨o, _, hput⟩ := rel_bind_some hput
        unfold TableCall.puts at hput
        split at hput
        · next ws _ pl p1 _ hplace =>
          unfold TableTarget.place at hplace
          split at hplace
          · split at hplace
            · next pl' ks' hcap =>
              rw [h.1.1.2] at hcap
              exact .inr ⟨_, hcap⟩
            · cases hplace
          · cases hplace
        · cases hput
      · exact through_held wf n old w h.2 (contentValue_of h3)
    · next nm chosen other ty hn =>
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = ver at name
      subst name
      have content := cond_content wf v member
      rw [ite_eq_left (show (v.holds [] && choiceHolds (evalAll σ v st) none) = true from rfl)] at content
      exact through_held wf n chosen w h (content.symm.trans hw)
    · cases h

/-! ## The windows a state names -/

/-- The version `ver` holds `w`, of the type `ty`, at the end of `path`. -/
def WindowAt (st : State σ) (v : SValuation) (ver : String) (path : SPath) (w : Owned) (ty : σ.Ty) : Prop :=
  ∃ V T, contentValue (evalAll σ v st) ver = some V ∧ st.tyOf ver = some T ∧ pathTy σ T path = some ty ∧
    Writes.look σ (contentIndex (evalAll σ v st)) V T path = some w

/-- A path spelled with other occurrences of the same literal indices reaches
the same type and reads the same part [STATE-3]. -/
theorem same_read (σ : StateSetting) {lit idx : String → Option Int} (index : ∀ x z, lit x = some z → idx x = some z) :
    ∀ (p q : SPath), SPath.below lit p q = some [] →
      (∀ T, pathTy σ T p = pathTy σ T q) ∧
      ∀ V T, Writes.look σ idx V T p = Writes.look σ idx V T q
  | [], [], _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [SPath.below] at h
  | s :: p, t :: q, h => by
    unfold SPath.below at h
    split at h
    · next same =>
      obtain ⟨types, reads⟩ := same_read σ index p q h
      constructor
      · intro T
        unfold SStep.same at same
        replace same := Bool.or_eq_true_iff.1 same
        rcases same with eq | offsets
        · rw [beq_iff_eq.1 eq]
          cases t <;> simp only [pathTy, types]
        · split at offsets
          · simp only [pathTy, types]
          · cases offsets
      · intro V T
        rw [Writes.look_cons, Writes.look_cons, Writes.stepAt_same index same]
        simp only [reads]
    · cases h

theorem WindowAt.unique {ver : String} {path other : SPath} {w w' : Owned} {ty ty' : σ.Ty}
    (a : WindowAt st v ver path w ty) (b : WindowAt st v ver other w' ty')
    (wf : st.WellFormed = true) (same : SPath.below st.litIndex path other = some []) : w = w' ∧ ty = ty' := by
  obtain ⟨V, T, h1, h2, h3, h4⟩ := a
  obtain ⟨V', T', g1, g2, g3, g4⟩ := b
  have eV := Option.some.inj (h1.symm.trans g1)
  have eT := Option.some.inj (h2.symm.trans g2)
  subst eV
  subst eT
  obtain ⟨types, reads⟩ := same_read σ ((litIndex_in st).index wf v) path other same
  rw [types] at h3
  rw [reads] at h4
  exact ⟨Option.some.inj (h4.symm.trans g4), Option.some.inj (h3.symm.trans g3)⟩

/-- A value that reads a window holds that window. -/
theorem read_at (laws : StateLaws σ) (wf : st.WellFormed = true) {x ver : String} {path : SPath}
    {w : Owned} {ty : σ.Ty} (read : st.readOf x = some (ver, path))
    (held : contentIn (evalAll σ v st) x = some (.owned w)) (type : st.tyOf x = some ty) :
    WindowAt st v ver path w ty := by
  unfold State.readOf at read
  split at read
  · next nm u q tx hn =>
    cases read
    obtain ⟨member, name⟩ := node_of_node? hn
    change nm = x at name
    subst name
    have own : tx = ty := Option.some.inj ((tyOf_of_mem (wf_parts wf).1 member).symm.trans type)
    rw [own] at member
    have kinds : st.nodeKinds = true := by
      have wf' := wf
      unfold State.WellFormed at wf'
      simp only [Bool.and_eq_true] at wf'
      exact wf'.2.1.1.1
    unfold State.nodeKinds at kinds
    rw [Bool.and_eq_true] at kinds
    have h1 := List.all_eq_true.1 kinds.2 _ member
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    cases htu : st.tyOf ver with
    | none => rw [htu] at h2; cases h2
    | some tu =>
      rw [htu] at h2
      cases hpt : pathTy σ tu path with
      | none =>
        rw [Option.bind_some, hpt] at h2
        cases h2
      | some t =>
        rw [Option.bind_some, hpt] at h2
        have h3 : t = ty := laws.same_ty _ _ h2
        subst h3
        have h4 : readContent σ (evalAll σ v st) st.tyOf ver path = some (.owned w) :=
          val_content wf member rfl held
        by_cases hq : path = []
        · subst hq
          exact ⟨w, tu, contentValue_of h4, htu, hpt, Writes.look_nil _ _ _⟩
        · rw [readContent_look hq htu] at h4
          obtain ⟨z, h5, h6⟩ := Option.map_eq_some_iff.1 h4
          cases h6
          obtain ⟨V, h7, h8⟩ := Option.bind_eq_some_iff.1 h5
          exact ⟨V, tu, h7, htu, hpt, h8⟩
  · cases read

/-- A call through one reference to a place apart from a window leaves the window as it
was. -/
theorem below_call (laws : StateLaws σ) (wf : st.WellFormed = true) {src : RangeSource} {before ver old : String}
    {path : SPath} {T ty : σ.Ty} {w : Owned} (found : st.belowCall src before ver path T = some old)
    (type : st.tyOf ver = some T) (held : WindowAt st v ver path w ty) : WindowAt st v old path w ty := by
  obtain ⟨V, T', value, type', reach, looked⟩ := held
  have sameTy := Option.some.inj (type.symm.trans type')
  subst sameTy
  have index := (litIndex_in st).index wf v
  unfold State.belowCall at found
  obtain ⟨t, one, found⟩ := Option.bind_eq_some_iff.1 found
  split at found
  · next good =>
    cases found
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at good
    obtain ⟨⟨⟨formed, same⟩, through⟩, apart⟩ := good
    obtain ⟨m, hm, named, typed⟩ := node_of_type laws same
    have beforeTy : st.tyOf before = some T := by
      rw [← named, tyOf_of_mem (wf_parts wf).1 hm, typed]
    rcases through_held wf _ _ _ through value with kept | ⟨cap, hcap⟩
    · exact ⟨V, T, kept, beforeTy, reach, looked⟩
    obtain ⟨b, w0, T0, q, el, ks, placed, type0, value0, walk, eq⟩ := one_place wf one hcap
    subst eq
    obtain ⟨m0, hm0, named0, typed0⟩ := node_of_type laws formed
    rw [← named0, tyOf_of_mem (wf_parts wf).1 hm0, typed0] at type0
    have sameTy := Option.some.inj type0
    subst sameTy
    have nonempty : t.path ≠ [] := by
      intro he
      rw [he] at apart
      rcases apart with h | ⟨_, h⟩
      · cases path with
        | nil => simp [SPath.fieldsPart] at h
        | cons s _ => cases s <;> simp [SPath.fieldsPart] at h
      · exact apart_place h rfl
    have ne := Writes.walk_ne_nil nonempty walk
    rcases apart with parts | ⟨version, apart⟩
    · obtain ⟨a, ha, eq⟩ := only_through wf placed hcap ne
        (S := fun c => ∃ a, contentValue (evalAll σ v st) before = some a ∧
          Writes.look σ (contentIndex (evalAll σ v st)) c T path =
            Writes.look σ (contentIndex (evalAll σ v st)) a T path)
        (fun c r y d ⟨a, ha, eq⟩ set =>
          ⟨a, ha, (fields_beside laws path t.path w0 c d T el q r y parts walk set).trans eq⟩)
        (fun a ha => ⟨a, ha, rfl⟩) _ _ _ through value
      exact ⟨a, T, ha, beforeTy, reach, eq.symm.trans looked⟩
    · obtain ⟨a, ha, _, eq⟩ := only_through wf placed hcap ne
        (S := fun c => ∃ a, contentValue (evalAll σ v st) before = some a ∧
          Along σ (contentIndex (evalAll σ v st)) t.path c T q ∧
          Writes.look σ (contentIndex (evalAll σ v st)) c T path =
            Writes.look σ (contentIndex (evalAll σ v st)) a T path)
        (fun c r y d ⟨a, ha, along, eq⟩ set =>
          have kept := along_beside laws index t.path path c d T q r y along set
          ⟨a, ha, kept.1, (kept.2 apart).trans eq⟩)
        (fun a ha => by
          rw [version, ha] at value0
          have sameValue := Option.some.inj value0
          subst sameValue
          exact ⟨a, ha, along_walk _ _ _ _ _ walk, rfl⟩) _ _ _ through value
      exact ⟨a, T, ha, beforeTy, reach, eq.symm.trans looked⟩
  · cases found

/-- What `State.belowWrite` finds holds the same window but for the element written. -/
theorem below_write (laws : StateLaws σ) (wf : st.WellFormed = true) {ver old : String} {path : SPath}
    {p : Option (Int × Option String)} (found : st.belowWrite ver path = some (old, p))
    {w : Owned} {ty : σ.Ty} (held : WindowAt st v ver path w ty) :
    ∃ w0, WindowAt st v old path w0 ty ∧ σ.measure ty "len" w0 = σ.measure ty "len" w ∧
      (p = none → w0 = w) ∧
      ∀ z put, p = some (z, put) → (∀ k, k ≠ z → σ.elementAt ty w k = σ.elementAt ty w0 k) ∧
        ∀ x, put = some x → ∃ y, contentIn (evalAll σ v st) x = some (.owned y) ∧
          σ.elementAt ty w z = some y := by
  obtain ⟨V, T, value, type, reach, looked⟩ := held
  have index := (litIndex_in st).index wf v
  unfold State.belowWrite at found
  split at found
  · next nm chosen other t hn =>
    split at found
    · next same =>
      cases found
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = ver at name
      subst name
      have own : t = T := Option.some.inj ((tyOf_of_mem (wf_parts wf).1 member).symm.trans type)
      rw [own] at member same
      obtain ⟨m, hm, named, typed⟩ := node_of_type laws same
      have content := cond_content wf v member
      rw [ite_eq_left (show (v.holds [] && choiceHolds (evalAll σ v st) none) = true from rfl)] at content
      refine ⟨w, ⟨V, T, content.symm.trans value, ?_, reach, looked⟩, rfl, fun _ => rfl, nofun⟩
      rw [← named, tyOf_of_mem (wf_parts wf).1 hm, typed]
    · cases found
  · next nm prior place x t hn =>
    split at found
    · cases found
    · next same =>
      have same' : (st.tyOf prior).any (σ.sameTy t) = true := by simpa using same
      obtain ⟨member, name⟩ := node_of_node? hn
      change nm = ver at name
      subst name
      have own : t = T := Option.some.inj ((tyOf_of_mem (wf_parts wf).1 member).symm.trans type)
      rw [own] at member same'
      have write : WriteNode st nm prior place (.value x) T := ⟨member, node_of_type laws same'⟩
      have before := (write.types (wf_parts wf).1).2
      split at found
      · next apart =>
        cases found
        obtain ⟨o, q, tq, y, ho, walk, set, _⟩ := write_parts wf v write (apart_place apart) value
        rw [Writes.look_beside laws index path place o V T tq q y apart walk set] at looked
        exact ⟨w, ⟨o, T, ho, before, reach, looked⟩, rfl, fun _ => rfl, nofun⟩
      · split at found
        · next i rest below =>
          obtain ⟨z, literal, eq⟩ := Option.map_eq_some_iff.1 found
          cases eq
          have nonempty : place ≠ [] := by
            intro he
            subst he
            cases path <;> simp [SPath.below] at below
          obtain ⟨o, q, tq, y, ho, walk, set, content⟩ := write_parts wf v write nonempty value
          obtain ⟨w0, w1, t', q', g1, g2, g3, g4, g5⟩ :=
            walk_into laws index path place _ o V T tq q y (List.cons_ne_nil _ _) below walk set
          have et : t' = ty := Option.some.inj (g3.symm.trans reach)
          subst et
          have ew : w1 = w := Option.some.inj (g2.symm.trans looked)
          subst ew
          obtain ⟨len, others, whole⟩ := element_write laws g4 g5 (index _ _ literal)
          refine ⟨w0, ⟨o, T, ho, before, reach, g1⟩, len, nofun, ?_⟩
          intro z' put he
          cases he
          refine ⟨others, fun x' hx => ?_⟩
          split at hx
          · next empty =>
            cases hx
            obtain ⟨h1, h2⟩ := content x rfl
            obtain ⟨y', hy⟩ := Option.isSome_iff_exists.1 h2
            exact ⟨y', contentValue_some (h1.symm.trans hy), (whole (List.isEmpty_iff.1 empty)).trans hy⟩
          · cases hx
        · cases found
  · next nm _ before src _ t hn =>
    obtain ⟨earlier, call, eq⟩ := Option.map_eq_some_iff.1 found
    cases eq
    obtain ⟨member, name⟩ := node_of_node? hn
    change nm = ver at name
    subst name
    exact ⟨w, below_call laws wf call (tyOf_of_mem (wf_parts wf).1 member)
      ⟨V, T, value, type, reach, looked⟩, rfl, fun _ => rfl, nofun⟩
  · next nm _ _ _ target t hn =>
    obtain ⟨earlier, call, eq⟩ := Option.map_eq_some_iff.1 found
    cases eq
    obtain ⟨member, name⟩ := node_of_node? hn
    change nm = ver at name
    subst name
    exact ⟨w, below_call laws wf call (tyOf_of_mem (wf_parts wf).1 member)
      ⟨V, T, value, type, reach, looked⟩, rfl, fun _ => rfl, nofun⟩
  · cases found

/-! ## The checked rows -/

/-- A row the state keeps as checked and under no condition. -/
def Checked (st : State σ) (d : BackExit) : Prop := ∃ f ∈ st.facts, f.cond = [] ∧ f.backExit = some d

/-- The elements a row leaves, against those it had. -/
def EndStep (st : State σ) (v : SValuation) (d : BackExit) (entry exit : List Owned) : Prop :=
  (∃ x y, d.placed = some x ∧ contentIn (evalAll σ v st) x = some (.owned y) ∧
      exit = if d.front then y :: entry else entry ++ [y]) ∨
    d.placed = none ∧ ∃ y, contentIn (evalAll σ v st) d.result = some (.owned y) ∧
      entry = if d.front then y :: exit else exit ++ [y]

theorem exit_at {ver : String} {path : SPath} {d : BackExit} (found : st.exitAt ver path = some d) :
    Checked st d ∧ ∃ q, st.readOf d.exitName = some (ver, q) ∧ SPath.below st.litIndex q path = some [] := by
  unfold State.exitAt at found
  obtain ⟨f, member, h⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨link, active⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at active
  obtain ⟨free, matchRead⟩ := active
  cases read : st.readOf d.exitName with
  | none => rw [read] at matchRead; cases matchRead
  | some pair =>
    obtain ⟨u, q⟩ := pair
    rw [read] at matchRead
    change (u == ver && SPath.below st.litIndex q path == some []) = true at matchRead
    simp only [Bool.and_eq_true, beq_iff_eq] at matchRead
    exact ⟨⟨f, member, free, link⟩, q, by rw [matchRead.1], matchRead.2⟩

section Rows

variable {entry now : Store} {history : σ.History} (facts : FactsHold σ st v entry now history)
  (laws : StateLaws σ) (wf : st.WellFormed = true) {elems : σ.Ty → Owned → List Owned}
  (places : ∀ (front : Bool) (ty e : σ.Ty) (a x b u : Owned),
    σ.rowStored (endRow front true) [(ty, a), (e, x)] = some ([b], u) →
    ElementsRead σ ty (elems ty) ∧ elems ty b = if front then x :: elems ty a else elems ty a ++ [x])
  (takes : ∀ (front : Bool) (ty : σ.Ty) (a b r : Owned),
    σ.rowStored (endRow front false) [(ty, a)] = some ([b], r) →
    ElementsRead σ ty (elems ty) ∧ elems ty a = if front then r :: elems ty b else elems ty b ++ [r])
include facts laws places takes

/-- What the check of a row gives: its two windows, of one type whose elements the
length counts, and how their elements differ. -/
theorem checked_step {d : BackExit} (checked : Checked st d) :
    ∃ ty a b, contentIn (evalAll σ v st) d.entryName = some (.owned a) ∧ st.tyOf d.entryName = some ty ∧
      σ.typed a ty = true ∧ contentIn (evalAll σ v st) d.exitName = some (.owned b) ∧
      st.tyOf d.exitName = some ty ∧ σ.typed b ty = true ∧ ElementsRead σ ty (elems ty) ∧
      EndStep st v d (elems ty a) (elems ty b) := by
  obtain ⟨f, member, free, link⟩ := checked
  obtain ⟨ty, a, b, r, before, beforeTy, after, afterTy, okA, okB, result, row⟩ :=
    BackExit.operands laws.same_ty (facts.back_agrees member (by rw [free]; rfl) link)
  cases put : d.placed with
  | none =>
    rw [put] at row
    obtain ⟨read, step⟩ := takes _ _ _ _ _ row
    exact ⟨ty, a, b, before, beforeTy, okA, after, afterTy, okB, read, .inr ⟨put, r, result, step⟩⟩
  | some x =>
    rw [put] at row
    obtain ⟨e, y, value, _, row⟩ := row
    obtain ⟨read, step⟩ := places _ _ _ _ _ _ _ row
    exact ⟨ty, a, b, before, beforeTy, okA, after, afterTy, okB, read, .inl ⟨x, y, put, value, step⟩⟩

include wf

/-- The row found below the writes left a window as long as the one asked about. -/
theorem exit_under : ∀ (n : Nat) {ver : String} {path : SPath} {d : BackExit} {w : Owned} {ty : σ.Ty},
    st.exitUnder n ver path = some d → WindowAt st v ver path w ty →
    Checked st d ∧ ∃ b, contentIn (evalAll σ v st) d.exitName = some (.owned b) ∧
      st.tyOf d.exitName = some ty ∧ σ.measure ty "len" b = σ.measure ty "len" w
  | 0, _, _, _, _, _, found, _ => by simp [State.exitUnder] at found
  | n + 1, ver, path, d, w, ty, found, held => by
    simp only [State.exitUnder] at found
    split at found
    · next old p below =>
      obtain ⟨w0, held0, len, _⟩ := below_write laws wf below held
      obtain ⟨checked, b, content, type, same⟩ := exit_under n found held0
      exact ⟨checked, b, content, type, same.trans len⟩
    · obtain ⟨checked, _, read, samePath⟩ := exit_at found
      obtain ⟨_, _, b, _, _, _, content, type, _⟩ := checked_step facts laws places takes checked
      obtain ⟨eq, eqTy⟩ := (read_at laws wf read content type).unique held wf samePath
      subst eq
      subst eqTy
      exact ⟨checked, b, content, type, rfl⟩

end Rows

/-! ## The lengths known -/

/-- `e` is a length or a bound of it. -/
def Counts (e : Nat × Bool) (n : Nat) : Prop := e.1 ≤ n ∧ (e.2 = true → n = e.1)

theorem exit_length {d : BackExit} {e : Nat × Bool} {entry exit : List Owned}
    (step : EndStep st v d entry exit) (known : Counts e entry.length) :
    Counts (d.exitLength e) exit.length := by
  obtain ⟨low, exact_⟩ := known
  unfold BackExit.exitLength Counts
  rcases step with ⟨x, y, put, _, eq⟩ | ⟨put, y, _, eq⟩
  · have len : exit.length = entry.length + 1 := by
      rw [eq]
      cases d.front <;> simp
    rw [put, len]
    show e.1 + 1 ≤ entry.length + 1 ∧ (e.2 = true → entry.length + 1 = e.1 + 1)
    exact ⟨Nat.succ_le_succ low, fun h => congrArg (· + 1) (exact_ h)⟩
  · have len : entry.length = exit.length + 1 := by
      rw [eq]
      cases d.front <;> simp
    rw [put]
    show e.1 - 1 ≤ exit.length ∧ (e.2 = true → exit.length = e.1 - 1)
    refine ⟨by omega, fun h => ?_⟩
    have whole := exact_ h
    omega

theorem counts_none (n : Nat) : Counts (0, false) n := ⟨Nat.zero_le _, fun h => nomatch h⟩

/-- A literal length a fact states is the length. -/
theorem stated_length {entry now : Store} {history : σ.History}
    (facts : FactsHold σ st v entry now history) (wf : st.WellFormed = true) {x : String} {k n : Nat}
    {ty : σ.Ty} {a : Owned} (found : st.statedLength x = some k)
    (held : contentIn (evalAll σ v st) x = some (.owned a)) (type : st.tyOf x = some ty)
    (len : σ.measure ty "len" a = some (n : Int)) : n = k := by
  unfold State.statedLength at found
  obtain ⟨f, member, h⟩ := List.exists_of_findSome?_eq_some found
  split at h
  · next y bits signed z stated =>
    split at h
    · next good =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at good
      obtain ⟨⟨⟨plain, named⟩, value⟩, positive⟩ := good
      subst named
      unfold Fact.plain at plain
      obtain ⟨free, unrouted⟩ := Bool.and_eq_true_iff.mp plain
      obtain ⟨m, hm, name, sv, kind⟩ := isVal_mem value
      subst name
      rw [tyOf_of_mem (wf_parts wf).1 hm] at type
      cases type
      have holds := (facts f member (by rw [List.isEmpty_iff.1 free]; rfl)).1 (by
        unfold Fact.Selected
        rw [Option.isNone_iff_eq_none.1 unrouted]
        trivial)
      rw [stated] at holds
      have read := ValueActs.evalVal_node_measure wf hm kind held entry now history "len" _ len
      have literal : evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history)
          (.lit bits signed z) = some (.int z) := by simp [evalVal]
      unfold Kernel.Holds at holds
      simp only [evalRel, read, literal, Option.some.injEq, Cmp.eval, decide_eq_true_eq] at holds
      omega
    · cases h
  · cases h

section Lengths

variable {entry now : Store} {history : σ.History} (facts : FactsHold σ st v entry now history)
  (laws : StateLaws σ) (wf : st.WellFormed = true) {elems : σ.Ty → Owned → List Owned}
  (places : ∀ (front : Bool) (ty e : σ.Ty) (a x b u : Owned),
    σ.rowStored (endRow front true) [(ty, a), (e, x)] = some ([b], u) →
    ElementsRead σ ty (elems ty) ∧ elems ty b = if front then x :: elems ty a else elems ty a ++ [x])
  (takes : ∀ (front : Bool) (ty : σ.Ty) (a b r : Owned),
    σ.rowStored (endRow front false) [(ty, a)] = some ([b], r) →
    ElementsRead σ ty (elems ty) ∧ elems ty a = if front then r :: elems ty b else elems ty b ++ [r])
include facts laws wf places takes

theorem entry_length : ∀ (n : Nat) {d : BackExit} {ty : σ.Ty} {a : Owned},
    contentIn (evalAll σ v st) d.entryName = some (.owned a) → st.tyOf d.entryName = some ty →
    σ.typed a ty = true → ElementsRead σ ty (elems ty) →
    Counts (st.entryLength n d) (elems ty a).length
  | 0, _, _, _, _, _, _, _ => by
    simp only [State.entryLength]
    exact counts_none _
  | n + 1, d, ty, a, held, type, ok, read => by
    simp only [State.entryLength]
    split
    · next k stated =>
      have eq := stated_length facts wf stated held type (read a ok).1
      exact ⟨Nat.le_of_eq eq.symm, fun _ => eq⟩
    · split
      · next e found =>
        obtain ⟨⟨ver, path⟩, reads, under⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨checked, b, exit, exitTy, len⟩ :=
          exit_under facts laws wf places takes _ under (read_at laws wf reads held type)
        obtain ⟨t, a', b', before, beforeTy, okA, after, afterTy, okB, read', step⟩ :=
          checked_step facts laws places takes checked
        rw [exit] at after
        cases after
        rw [exitTy] at afterTy
        cases afterTy
        have same : (elems ty b).length = (elems ty a).length := by
          have h := Option.some.inj ((read b okB).1.symm.trans (len.trans (read a ok).1))
          omega
        rw [← same]
        exact exit_length step (entry_length n before beforeTy okA read')
      · exact counts_none _

theorem length_under {ver : String} {path : SPath} {w : Owned} {ty : σ.Ty} {n : Nat}
    (held : WindowAt st v ver path w ty) (len : σ.measure ty "len" w = some (n : Int)) :
    Counts (st.lengthUnder ver path) n := by
  unfold State.lengthUnder
  split
  · next e under =>
    obtain ⟨checked, b, exit, exitTy, same⟩ := exit_under facts laws wf places takes _ under held
    obtain ⟨t, a', b', before, beforeTy, okA, after, afterTy, okB, read, step⟩ :=
      checked_step facts laws places takes checked
    rw [exit] at after
    cases after
    rw [exitTy] at afterTy
    cases afterTy
    have eq : (elems ty b).length = n := by
      have h := Option.some.inj ((read b okB).1.symm.trans (same.trans len))
      omega
    rw [← eq]
    exact exit_length step (entry_length facts laws wf places takes _ before beforeTy okA read)
  · exact counts_none _

end Lengths

/-- An element of the exit window is the operand the row placed or one element of the
entry window. -/
theorem entry_depth {d : BackExit} {e : Nat × Bool} {entry exit : List Owned} {depth : Nat}
    {next : String ⊕ Nat} (step : EndStep st v d entry exit) (known : Counts e entry.length)
    (inside : depth < exit.length) (found : d.entryDepth e depth = some next) :
    match next with
    | .inl x => ∃ y, contentIn (evalAll σ v st) x = some (.owned y) ∧
        exit[exit.length - 1 - depth]? = some y
    | .inr k => k < entry.length ∧ exit[exit.length - 1 - depth]? = entry[entry.length - 1 - k]? := by
  obtain ⟨low, exact_⟩ := known
  unfold BackExit.entryDepth at found
  rcases step with ⟨x, y, put, value, eq⟩ | ⟨put, y, value, eq⟩
  · cases front : d.front with
    | false =>
      simp only [front, Bool.false_eq_true, ite_false] at eq
      have len : exit.length = entry.length + 1 := by rw [eq]; simp
      rw [front, put] at found
      cases depth with
      | zero =>
        cases found
        refine ⟨y, value, ?_⟩
        have at_ : exit.length - 1 - 0 = entry.length := by omega
        rw [at_, eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      | succ k =>
        cases found
        have small : k < entry.length := by omega
        refine ⟨small, ?_⟩
        have at_ : exit.length - 1 - (k + 1) = entry.length - 1 - k := by omega
        rw [at_, eq, List.getElem?_append_left (by omega)]
    | true =>
      simp only [front, ite_true] at eq
      have len : exit.length = entry.length + 1 := by rw [eq]; simp
      rw [front, put] at found
      dsimp only at found
      split at found
      · next small =>
        cases found
        have small' : depth < entry.length := by omega
        refine ⟨small', ?_⟩
        have at_ : exit.length - 1 - depth = (entry.length - 1 - depth) + 1 := by omega
        rw [at_, eq, List.getElem?_cons_succ]
      · split at found
        · next first =>
          cases found
          simp only [Bool.and_eq_true, beq_iff_eq] at first
          have whole := exact_ first.1
          refine ⟨y, value, ?_⟩
          have at_ : exit.length - 1 - depth = 0 := by omega
          rw [at_, eq, List.getElem?_cons_zero]
        · cases found
  · cases front : d.front with
    | false =>
      simp only [front, Bool.false_eq_true, ite_false] at eq
      have len : entry.length = exit.length + 1 := by rw [eq]; simp
      rw [front, put] at found
      cases found
      refine ⟨by omega, ?_⟩
      have at_ : entry.length - 1 - (depth + 1) = exit.length - 1 - depth := by omega
      rw [at_, eq, List.getElem?_append_left (by omega)]
    | true =>
      simp only [front, ite_true] at eq
      have len : entry.length = exit.length + 1 := by rw [eq]; simp
      rw [front, put] at found
      cases found
      refine ⟨by omega, ?_⟩
      have at_ : entry.length - 1 - depth = (exit.length - 1 - depth) + 1 := by omega
      rw [at_, eq, List.getElem?_cons_succ]

section Elements

variable {entry now : Store} {history : σ.History} (facts : FactsHold σ st v entry now history)
  (laws : StateLaws σ) (wf : st.WellFormed = true) {elems : σ.Ty → Owned → List Owned}
  (places : ∀ (front : Bool) (ty e : σ.Ty) (a x b u : Owned),
    σ.rowStored (endRow front true) [(ty, a), (e, x)] = some ([b], u) →
    ElementsRead σ ty (elems ty) ∧ elems ty b = if front then x :: elems ty a else elems ty a ++ [x])
  (takes : ∀ (front : Bool) (ty : σ.Ty) (a b r : Owned),
    σ.rowStored (endRow front false) [(ty, a)] = some ([b], r) →
    ElementsRead σ ty (elems ty) ∧ elems ty a = if front then r :: elems ty b else elems ty b ++ [r])
include facts laws wf places takes

/-- **The value `State.backElement` names is the element asked about.** -/
theorem back_element : ∀ (n : Nat) {ver x : String} {path : SPath} {depth len : Nat} {w : Owned}
    {ty : σ.Ty}, st.backElement n ver path depth = some x → WindowAt st v ver path w ty →
    σ.measure ty "len" w = some (len : Int) → depth < len →
    ∃ y, contentIn (evalAll σ v st) x = some (.owned y) ∧
      σ.elementAt ty w ((len - 1 - depth : Nat) : Int) = some y
  | 0, _, _, _, _, _, _, _, found, _, _, _ => by simp [State.backElement] at found
  | n + 1, ver, x, path, depth, len, w, ty, found, held, count, inside => by
    simp only [State.backElement] at found
    split at found
    · next old below =>
      obtain ⟨w0, held0, _, same, _⟩ := below_write laws wf below held
      have eq := same rfl
      subst eq
      exact back_element n found held0 count inside
    · next old z put below =>
      obtain ⟨w0, held0, same, _, write⟩ := below_write laws wf below held
      obtain ⟨others, written⟩ := write z put rfl
      have count0 := same.trans count
      obtain ⟨low, exact_⟩ := length_under facts laws wf places takes held0 count0
      split at found
      · next here =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at here
        have whole := exact_ here.1
        obtain ⟨y, value, element⟩ := written x found
        refine ⟨y, value, ?_⟩
        have at_ : ((len - 1 - depth : Nat) : Int) = z := by omega
        rw [at_]
        exact element
      · next elsewhere =>
        split at found
        · next apart =>
          obtain ⟨y, value, element⟩ := back_element n found held0 count0 inside
          refine ⟨y, value, (others _ ?_).trans element⟩
          intro eq
          rcases Bool.or_eq_true_iff.1 apart with known | far
          · have whole := exact_ known
            exact elsewhere (Bool.and_eq_true_iff.2 ⟨known, decide_eq_true (by omega)⟩)
          · have far' := of_decide_eq_true far
            omega
        · cases found
    · obtain ⟨d, exit, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨checked, _, read, samePath⟩ := exit_at exit
      obtain ⟨t, a, b, before, beforeTy, okA, after, afterTy, okB, elements, step⟩ :=
        checked_step facts laws places takes checked
      obtain ⟨eq, eqTy⟩ := (read_at laws wf read after afterTy).unique held wf samePath
      subst eq
      subst eqTy
      have size : (elems t b).length = len := by
        have h := Option.some.inj ((elements b okB).1.symm.trans count)
        omega
      subst size
      have known := entry_length facts laws wf places takes st.facts.length before beforeTy okA elements
      have at_ := (elements b okB).2 ((elems t b).length - 1 - depth) (by omega)
      split at found
      · next x' next =>
        cases found
        obtain ⟨y, value, element⟩ := entry_depth step known inside next
        exact ⟨y, value, at_.trans element⟩
      · next k next =>
        obtain ⟨small, element⟩ := entry_depth step known inside next
        obtain ⟨⟨ver', path'⟩, reads, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨y, value, inner⟩ := back_element n found (read_at laws wf reads before beforeTy)
          (elements a okA).1 small
        refine ⟨y, value, at_.trans (element.trans ?_)⟩
        rw [← inner]
        exact ((elements a okA).2 _ (by omega)).symm
      · cases found

end Elements

end Kernel.StateProof.WindowElements

/-- Every source that a take under no condition has holds an actual owned value, the one
the take handed over. No default from the relation frame is used. -/
theorem Kernel.FactsHold.back_source {σ : Kernel.StateSetting} {st : Kernel.State σ} {v : Kernel.SValuation}
    {entry now : Kernel.Store} {history : σ.History} (facts : Kernel.FactsHold σ st v entry now history)
    (laws : Kernel.StateLaws σ) (wf : st.WellFormed = true) {result x : String}
    (link : st.backSource result = some x) :
    ∃ w, Kernel.contentIn (Kernel.evalAll σ v st) x = some (.owned w) ∧
      Kernel.contentIn (Kernel.evalAll σ v st) result = some (.owned w) := by
  unfold Kernel.State.backSource at link
  obtain ⟨take, found, next⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨g, member, hg⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨taken, selected⟩ := Option.filter_eq_some_iff.mp hg
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at selected
  obtain ⟨⟨⟨free, named⟩, unplaced⟩, back⟩ := selected
  obtain ⟨elems, places, takes⟩ := laws.end_rows.elements
  obtain ⟨ty, a, b, before, beforeTy, okA, _, _, _, elements, step⟩ :=
    Kernel.StateProof.WindowElements.checked_step facts laws places takes ⟨g, member, free, taken⟩
  rcases step with ⟨_, _, put, _⟩ | ⟨_, y, output, eq⟩
  · rw [unplaced] at put
    cases put
  · simp only [back, Bool.false_eq_true, ite_false] at eq
    have size : (elems ty a).length = (elems ty b).length + 1 := by rw [eq]; simp
    obtain ⟨⟨ver, path⟩, reads, inner⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨w, value, element⟩ := Kernel.StateProof.WindowElements.back_element facts laws wf places takes _
      inner (Kernel.StateProof.WindowElements.read_at laws wf reads before beforeTy) (elements a okA).1 (by omega)
    rw [(elements a okA).2 ((elems ty a).length - 1 - 0) (by omega)] at element
    have last : (elems ty a).length - 1 - 0 = (elems ty b).length := by omega
    rw [last, eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at element
    have same : y = w := Option.some.inj element
    rw [named] at output
    exact ⟨w, value, same ▸ output⟩
