module

public import Whitefoot.DescribeProof.ReferencesSelect.Leads
public import Whitefoot.StateProof.CallWrites.Mixed

/-!
# What a write leaves of the way to a place

A reference's target names its place by steps (`RefTarget.path`), and the place
they reach in the store is found again at each use (`selectedPlace`). A write
elsewhere in the same value leaves it the same place where it replaces no value
the steps pass and no word of a layout they look a slot up by (`Clear`,
`walk_put`). A write of a place that steps of the value's type lead to (`TypeLeads`)
is such a write of every path it does not end [REF-2]: the parts of a layout lie
apart from its words (`walk_led`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace ReferencesSelect

open StateProof StateProof.Writes

variable {σ : StateSetting}

/-! ## A walk by its first step -/

/-- Whether the value above a path's last step has the part it names, which may
hold no value. -/
def room (w : Owned) (t : Path) : Bool :=
  (w.at? t.dropLast).any fun c => decide (t.getLast?.getD 0 < c.partCount)

theorem room_one (w : Owned) (i : Nat) : room w [i] = decide (i < w.partCount) := by
  show (w.at? []).any _ = _
  rw [at_nil]
  rfl

theorem room_slot (w : Owned) (ty : σ.Ty) (k : Nat) :
    room w (σ.toRelSetting.slotPath ty k) = (w.at? (σ.slotsPath ty)).any fun a => decide (k < a.partCount) := by
  unfold room RelSetting.slotPath
  rw [List.dropLast_concat, List.getLast?_concat]
  rfl

/-- A walk goes to the first step's part, and on from the value there. -/
theorem walk_cons (idx : String → Option Int) (w : Owned) (ty : σ.Ty) (s : SStep) (rest : SPath) :
    walkPath σ idx w ty (s :: rest) =
      ((Writes.stepAt idx s).bind fun o => ObservationStep.part σ w ty o).bind fun e =>
        match w.at? e.1 with
        | some c => (walkPath σ idx c e.2 rest).map fun x => (e.1 ++ x.1, x.2)
        | none => if rest.isEmpty && room w e.1 then some e else none := by
  cases s with
  | field f =>
    have hr : ((Writes.stepAt idx (.field f)).bind fun o => ObservationStep.part σ w ty o) =
      (σ.field ty f).map fun e => ([e.1], e.2) := rfl
    rw [hr]
    simp only [walkPath]
    cases σ.field ty f with
    | none => rfl
    | some e =>
      obtain ⟨i, el⟩ := e
      simp only [Option.map_some, Option.bind_some, room_one]
      cases w.at? [i] <;> rfl
  | payload vn f =>
    have hr : ((Writes.stepAt idx (.payload vn f)).bind fun o => ObservationStep.part σ w ty o) =
      ObservationStep.part σ w ty (.payload vn f) := rfl
    rw [hr]
    simp only [walkPath, ObservationStep.part]
    cases σ.variants ty with
    | none => rfl
    | some vs =>
      cases σ.payloadField ty vn f with
      | none => rfl
      | some e =>
        obtain ⟨i, el⟩ := e
        dsimp only
        by_cases hc : (w.tag?.isSome && indexIn vn vs == w.tag?) = true
        · simp only [hc, ↓reduceIte, Option.bind_some, room_one]
          cases w.at? [i] <;> rfl
        · rw [ite_eq_right hc, ite_eq_right hc]
          rfl
  | index x =>
    rw [part_index]
    simp only [walkPath]
    cases σ.element ty with
    | none => rfl
    | some el =>
      cases idx x with
      | none => rfl
      | some z =>
        dsimp only [Option.bind_some]
        cases σ.slot ty w z with
        | none => rfl
        | some k =>
          simp only [Option.map_some, Option.bind_some, room_slot]
          cases w.at? (σ.toRelSetting.slotPath ty k) <;> rfl

/-- A part a walk reaches in a value of a type holds a value. -/
theorem walk_present (laws : StateLaws σ) {idx : String → Option Int} : ∀ (p : SPath) (a : Owned) (ty tq : σ.Ty)
    (q : Path), σ.typed a ty = true → walkPath σ idx a ty p = some (q, tq) → (a.at? q).isSome = true
  | [], a, _, _, _, _, h => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rw [at_nil]
    rfl
  | s :: p, a, ty, tq, q, typed, h => by
    obtain ⟨o, t, el, step, part, rest⟩ := walk_uncons h
    rcases rest with ⟨c, r, here, walk, rfl⟩ | ⟨_, rfl, _⟩
    · have one : walkPath σ idx a ty [s] = some (t, el) := by
        rw [walk_cons, step, Option.bind_some, part, Option.bind_some]
        simp only [here, walkPath, Option.map_some, List.append_nil]
      rw [rel_at?_append, here, Option.bind_some]
      exact walk_present laws p c el tq r (laws.parts idx a ty [s] t el c typed one here) walk
    · exact laws.part_present ty el a o q typed part

/-- `StateLaws.part_replaced` for the parts a walk reaches. -/
theorem walk_replaced (laws : StateLaws σ) {idx : String → Option Int} {w w' w'' : Owned} {ty ty' : σ.Ty}
    {path : SPath} {q : Path} (typed : σ.typed w ty = true) (walk : walkPath σ idx w ty path = some (q, ty'))
    (typed' : σ.typed w' ty' = true) (put : w.setAt q (some w') = some w'') : σ.typed w'' ty = true :=
  laws.part_replaced w w' w'' ty ty' q typed (leads_of_walk path w ty ty' q walk)
    (walk_present laws path w ty ty' q typed walk) typed' put

/-! ## What a put keeps of the values above and beside it -/

theorem shape_put {a b : Owned} {q u : Path} {y : Option Owned} (h : a.setAt q y = some b) (hn : ¬ q <+: u) :
    shapeAt (some b) u = shapeAt (some a) u := by
  by_cases hu : u <+: q
  · exact CallWrites.setAt_shape_above h hu fun e => hn (e ▸ List.prefix_refl _)
  · cases q with
    | nil => exact absurd List.nil_prefix hn
    | cons i rest =>
      rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some, (setAt_reads rest i a b y h).2 u hn hu]

theorem room_put {a b : Owned} {q t : Path} {y : Option Owned} (h : a.setAt q y = some b) (hn : ¬ q <+: t.dropLast)
    (hr : room a t = true) : room b t = true := by
  have hs := shape_put h hn
  rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some] at hs
  unfold room at hr ⊢
  cases ha : a.at? t.dropLast with
  | none => rw [ha] at hr; cases hr
  | some c =>
    cases hb : b.at? t.dropLast with
    | none => rw [ha, hb] at hs; cases hs
    | some d =>
      rw [ha, hb, Option.map_some, Option.map_some, Option.some.injEq] at hs
      rw [ha] at hr
      have lt : t.getLast?.getD 0 < c.partCount := of_decide_eq_true hr
      show decide _ = true
      refine decide_eq_true ?_
      cases c with
      | agg hp tg ps =>
        cases d with
        | agg hp' tg' qs =>
          simp only [Owned.shape, Option.some.injEq, Prod.mk.injEq] at hs
          show _ < qs.length
          rw [hs.2.2]
          exact lt
        | _ => cases hs
      | _ => exact absurd lt (Nat.not_lt_zero _)

/-! ## A write that leaves a walk its place -/

/-- A write at `q` in the value `a` leaves the steps of `p` their way: at each
value they pass, `q` lies apart from the words the step's slot is looked up by,
and it lies apart from the step's part or at or below it, at it only where the
steps end there. -/
def Clear (σ : StateSetting) (idx : String → Option Int) : Owned → σ.Ty → SPath → Path → Prop
  | _, _, [], _ => True
  | a, ty, s :: p, q => ∃ o t el, Writes.stepAt idx s = some o ∧ ObservationStep.part σ a ty o = some (t, el) ∧
      (∀ z, o = .index z → ∀ w ∈ layoutPaths σ ty a (.slot z), pathsApart q w = true) ∧
      (pathsApart t q = true ∨ ∃ q', q = t ++ q' ∧ (q' = [] → p = []) ∧ ∀ c, a.at? t = some c → Clear σ idx c el p q')

theorem setAt_ne_nil {a b : Owned} {q : Path} {y : Option Owned} (h : a.setAt q y = some b) : q ≠ [] := by
  rintro rfl
  cases a <;> simp [Owned.setAt] at h

theorem walk_put (laws : StateLaws σ) {idx : String → Option Int} : ∀ (p : SPath) (a b : Owned) (ty tp : σ.Ty)
    (q r : Path) (y : Option Owned), (y = none → ¬ q <+: r) → Clear σ idx a ty p q → a.setAt q y = some b →
      walkPath σ idx a ty p = some (r, tp) → walkPath σ idx b ty p = some (r, tp)
  | [], _, _, _, _, _, _, _, _, _, _, h => by
    simp only [walkPath] at h ⊢
    exact h
  | s :: p, a, b, ty, tp, q, r, y, held, hclear, hset, hwalk => by
    obtain ⟨o, t, el, ho, hpart, words, way⟩ := hclear
    have hq := setAt_ne_nil hset
    obtain ⟨i, rest, hqe⟩ := List.exists_cons_of_ne_nil hq
    have hset' : a.setAt (i :: rest) y = some b := hqe ▸ hset
    have hb : ObservationStep.part σ b ty o = some (t, el) := by
      cases o with
      | payload vn f =>
        rw [← hpart]
        simp only [ObservationStep.part, (setAt_shape hset').1]
      | index z =>
        have hl : SameLayout σ ty a b (.slot z) := layout_setAt laws ty (.slot z) hset' fun w hw => by
          have := pathsApart_iff.1 (words z rfl w hw)
          rwa [hqe] at this
        have hs : σ.slot ty a z = σ.slot ty b z := hl.2
        rw [← hpart]
        simp only [ObservationStep.part, hs]
      | _ => exact hpart
    have ht := part_ne_nil hpart
    rw [walk_cons, ho, Option.bind_some, hpart, Option.bind_some] at hwalk
    rw [walk_cons, ho, Option.bind_some, hb, Option.bind_some]
    dsimp only at hwalk ⊢
    rcases way with apart | ⟨q', rfl, last, below⟩
    · obtain ⟨n1, n2⟩ := pathsApart_iff.1 apart
      have hat : b.at? t = a.at? t := (setAt_reads rest i a b _ hset').2 t (hqe ▸ n2) (hqe ▸ n1)
      rw [hat]
      cases ha : a.at? t with
      | some c => rw [ha] at hwalk; exact hwalk
      | none =>
        rw [ha] at hwalk
        dsimp only at hwalk ⊢
        split at hwalk
        · next hc =>
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
          have h3 := room_put hset (fun h => n2 (h.trans (List.dropLast_prefix t))) h2
          rw [ite_eq_left (Bool.and_eq_true_iff.2 ⟨h1, h3⟩)]
          exact hwalk
        · cases hwalk
    · rcases put_child ht hset with ⟨rfl, hy⟩ | ⟨c, d, hc, hd, _, hin⟩
      · obtain rfl := last rfl
        have he : r = t ∧ tp = el := by
          cases ha : a.at? t with
          | some c =>
            rw [ha] at hwalk
            simp only [walkPath, Option.map_some, List.append_nil, Option.some.injEq, Prod.mk.injEq] at hwalk
            exact ⟨hwalk.1.symm, hwalk.2.symm⟩
          | none =>
            rw [ha] at hwalk
            dsimp only at hwalk
            split at hwalk
            · simp only [Option.some.injEq, Prod.mk.injEq] at hwalk
              exact ⟨hwalk.1.symm, hwalk.2.symm⟩
            · cases hwalk
        obtain ⟨y, rfl⟩ : ∃ w, y = some w := by
          cases y with
          | some w => exact ⟨w, rfl⟩
          | none => exact absurd (by rw [he.1, List.append_nil]; exact List.prefix_refl t) (held rfl)
        rw [hy, he.1, he.2]
        simp only [walkPath, Option.map_some, List.append_nil]
      · rw [hc] at hwalk
        rw [hd]
        dsimp only at hwalk ⊢
        obtain ⟨⟨r', t'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hwalk
        have eq : t ++ r' = r := congrArg Prod.fst h2
        rw [walk_put laws p c d el t' q' r' y
          (fun none pre => held none (by rw [← eq]; exact (List.prefix_append_right_inj t).2 pre)) (below c hc) hin h1]
        exact congrArg some h2

/-! ## A write of a place that steps of the type lead to -/

/-- A write of a part that steps of a value's type lead to leaves the steps of
every path whose place it does not replace a proper ancestor of. -/
theorem clear_of_leads (laws : StateLaws σ) {idx : String → Option Int} : ∀ (p : SPath) (a : Owned)
    (ty tq tp : σ.Ty) (q r : Path), TypeLeads σ (tagsIn a) ty q tq → walkPath σ idx a ty p = some (r, tp) →
      (q <+: r → q = r) → Clear σ idx a ty p q
  | [], _, _, _, _, _, _, _, _, _ => True.intro
  | s :: p, a, ty, tq, tp, q, r, way, hp, hn => by
    obtain ⟨o, t, el, ho, hpart, hr⟩ := walk_uncons hp
    obtain ⟨v, hv⟩ : ∃ v, r = t ++ v := by
      rcases hr with ⟨_, v, _, _, h⟩ | ⟨_, h, _⟩
      · exact ⟨v, h⟩
      · exact ⟨[], by rw [h, List.append_nil]⟩
    have step : TypeStep σ (tagsIn a []) ty t el := typeStep_of_part hpart
    cases way with
    | nil =>
      have e := hn List.nil_prefix
      rw [hv] at e
      exact absurd (List.append_eq_nil_iff.1 e.symm).1 (part_ne_nil hpart)
    | cons t' u _ _ step' rest =>
      refine ⟨o, t, el, ho, hpart, fun z hz w hw => ?_, ?_⟩
      · subst hz
        exact apart_below u (typeStep_word laws step' (part_element hpart) hw)
      rcases typeStep_apart laws step step' with ⟨rfl, rfl⟩ | apart
      · refine .inr ⟨u, rfl, fun hnil => ?_, fun c hc => ?_⟩
        · subst hnil
          rw [List.append_nil] at hn
          have he := hn (by rw [hv]; exact List.prefix_append t v)
          have hv' : v = [] := by
            rw [hv] at he
            simpa using he.symm
          subst hv'
          rcases hr with ⟨c, v', _, hwalk, h⟩ | ⟨h, _, _⟩
          · obtain rfl : v' = [] := by simpa using h.symm.trans hv
            by_cases hpe : p = []
            · exact hpe
            · exact (walk_ne_nil hpe hwalk rfl).elim
          · exact h
        · rcases hr with ⟨c', v', hc', hwalk, h⟩ | ⟨h, _, _⟩
          · obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
            refine clear_of_leads laws p c el tq tp u v' (by rw [← tagsIn_below hc]; exact rest) hwalk fun hpre => ?_
            have he := hn (by rw [h]; exact (List.prefix_append_right_inj t).2 hpre)
            rw [h] at he
            exact List.append_cancel_left he
          · subst h
            exact True.intro
      · exact .inl (apart_symm (apart_below u (apart_symm apart)))

/-- A write or a consumption of a part that steps of a value's type lead to
leaves each path its place unless it replaces a proper ancestor of that, or
consumes the place. -/
theorem walk_led (laws : StateLaws σ) {idx : String → Option Int} {p : SPath} {a b : Owned} {y : Option Owned}
    {ty tq tp : σ.Ty} {q r : Path} (way : TypeLeads σ (tagsIn a) ty q tq) (hp : walkPath σ idx a ty p = some (r, tp))
    (hset : a.setAt q y = some b) (hn : q <+: r → q = r) (held : y = none → ¬ q <+: r) :
    walkPath σ idx b ty p = some (r, tp) :=
  walk_put laws p a b ty tp q r y held (clear_of_leads laws p a ty tq tp q r way hp hn) hset hp

end ReferencesSelect
end DescribeProof
end Kernel
