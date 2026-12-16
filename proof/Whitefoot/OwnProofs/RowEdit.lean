import Whitefoot.OwnProofs.Joins
import Whitefoot.OpProof.WindowFacts
import Whitefoot.OwnProofs.RowComparison
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.ConcurrencyProof.FrameStep

/-! # Replay of a bounded walk at one edit -/

namespace Kernel.RowEdit

variable {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {s u : Store}

/-- A successfully typed prefix can be factored out of any longer route,
including a route that fails after that prefix. -/
theorem route_append {p : Path} {q : Place} {t a : Ty}
    (short : route tc s q t p = some a) (tail : Path) :
    route tc s q t (p ++ tail) = route tc s (q.below p) a tail := by
  cases p with
  | nil =>
    simp [route] at short
    subst a
    simp [Place.below]
  | cons i rest =>
    rw [List.cons_append, route]
    rw [route] at short
    split at short
    · contradiction
    · rename_i outer
      rw [ite_eq_right outer]
      cases el : tc.elem t with
      | none =>
        simp only [el] at short
        split at short
        · rename_i v _
          cases f : partTy tc t v i with
          | none => simp [f] at short
          | some child =>
            simp only [f, Option.bind_some] at short ⊢
            simpa [Place.below] using route_append short tail
        · contradiction
      | some child =>
        cases rest with
        | nil => simp [el] at short
        | cons j rest =>
          by_cases hi : i == Layout.slots
          · simp only [el, List.cons_append, hi, ite_true] at short ⊢
            simpa [Place.below] using route_append short tail
          · simp [el, hi] at short
termination_by p.length

/-- A prefix attested in the same store fixes the type from which
the rest of the address has to continue. -/
theorem route_cut {p tail : Path} {q : Place} {t a b : Ty}
    (short : route tc s q t p = some a) (long : route tc s q t (p ++ tail) = some b) :
    route tc s (q.below p) a tail = some b := by
  rw [route_append short] at long
  exact long

/-- The declarations that permit a storage projection. -/
theorem storage_facts {rt : Root → Option Ty} {b : Place} {t : Ty}
    (base : storageAt tc s rt b = some t) :
    addressTy tc s rt b = some t ∧ (tc.primitive t || tc.handle t) = false ∧
      ∃ e, tc.elem t = some e := by
  unfold storageAt at base
  cases h : addressTy tc s rt b with
  | none => simp [h] at base
  | some a =>
    simp [h] at base
    obtain ⟨⟨hp, hh⟩, el, rfl⟩ := base
    exact ⟨rfl, by simp [hp, hh], el⟩

/-- A range's base supplies the type of every one of its slots. The
argument uses no occupancy or bound on a slot. -/
theorem slot_types {rt : Root → Option Ty} {b : Place} {es : List Place} {t e : Ty}
    (base : storageAt tc s rt b = some t) (el : tc.elem t = some e) (slots : SlotsOf b es) :
    ∀ p ∈ es, addressTy tc s rt p = some e := by
  intro p hp
  obtain ⟨k, rfl⟩ := slots p hp
  obtain ⟨h, outer, _⟩ := storage_facts base
  unfold addressTy at h ⊢
  cases hr : rt b.root with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.bind_some] at h
    simp only [Place.below, hr, Option.bind_some, route_append h, route, outer, el, beq_self_eq_true,
      ite_true, Bool.false_eq_true, ite_false]

/-- The one base lookup of the range check suffices to type all the
ordered elements. The declaration must accept a range even for an
empty list, when element membership says nothing. -/
theorem range_types [DecidableEq Ty] {rt : Root → Option Ty} {b : Place} {es : List Place} {want : Ty}
    (h : selectionTyped tc s rt want (.elems b es) = true) :
    ∃ t e, storageAt tc s rt b = some t ∧ tc.elem t = some e ∧ tc.rangeElem? want = some e ∧
      es.Nodup ∧ ∀ p ∈ es, addressTy tc s rt p = some e := by
  cases hb : storageAt tc s rt b with
  | none => simp [selectionTyped, hb] at h
  | some t =>
    simp only [selectionTyped, hb, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨slots, unique⟩ := ov_range_ok h.2
    obtain ⟨_, _, e, he⟩ := storage_facts hb
    exact ⟨t, e, rfl, he, h.1.symm.trans he, unique, slot_types hb he slots⟩

theorem fresh_fold [DecidableEq Ty] {rt : Root → Option Ty} (ss : List (StepR Ty))
    (start : Option Sel) {y : Sel}
    (ok : ss.foldl (fun o a => o.bind fun z => freshStep tc val s rt z a) start = some y) :
    ss.foldl (fun o a => o.bind fun z => formationStep tc val s z a) start = some y := by
  induction ss generalizing start with
  | nil => exact ok
  | cons a ss ih =>
    rw [List.foldl_cons] at ok ⊢
    cases start with
    | none => exact ih none ok
    | some z =>
      simp only [Option.bind_some, freshStep] at ok
      split at ok
      · exact ih _ ok
      · have no : ∀ xs : List (StepR Ty),
            xs.foldl (fun o a => o.bind fun v => freshStep tc val s rt v a) (none : Option Sel) = none := by
          intro xs
          induction xs with
          | nil => rfl
          | cons _ _ h => exact h
        have impossible : (none : Option Sel) = some y := (no ss).symm.trans ok
        cases impossible

/-- A checked operand gives the same ordered selection to the overlap
proof, which only needs bounds and shape. -/
theorem fresh_resolves [DecidableEq Ty] {rt : Root → Option Ty} {c : Ctx Ty} {entry : Store}
    {act : ActId} {refs : List (String × Option Sel)} {p : RPlace Ty} {y : Sel}
    (ok : fresh c val entry s rt act refs p = some y) :
    resolvePlaceWith (formationStep c.tc val s) c.body (formationStore entry s act p.root)
      act refs p = some y := by
  rcases p with ⟨root, steps⟩
  unfold fresh resolvePlaceWith at *
  cases root with
  | refParam | constant | state => exact fresh_fold _ _ ok
  | binding r =>
    cases steps with
    | nil => exact ok
    | cons a ss =>
      cases a <;> try exact fresh_fold _ _ ok
      by_cases hr : c.body.isRef r = true
      · simp only [ite_eq_left hr] at ok ⊢
        exact fresh_fold _ _ ok
      · simp only [ite_eq_right hr] at ok ⊢
        exact fresh_fold _ _ ok

theorem primitive_leaf {q : Place} {t a : Ty} {p : Path}
    (hp : tc.primitive t = true) (h : route tc s q t p = some a) : p = [] := by
  cases p with
  | nil => rfl
  | cons => simp [route, hp] at h

theorem storage_tail {q : Place} {t a e : Ty} {p : Path}
    (el : tc.elem t = some e) (h : route tc s q t p = some a) (hne : p ≠ []) :
    ∃ j rest, p = Layout.slots :: j :: rest := by
  cases p with
  | nil => contradiction
  | cons i rest =>
    cases rest with
    | nil => simp [route, el] at h
    | cons j rest =>
      by_cases hi : i = Layout.slots
      · exact ⟨j, rest, by rw [hi]⟩
      · simp [route, el, hi] at h

/-- An edit below a storage base is disjoint from each descriptor
word. The path of the edit and the base are typed at the same root. -/
theorem outside_word {p tail : Path} {q : Place} {t a b e : Ty}
    (short : route tc s q t p = some a) (el : tc.elem a = some e)
    (long : route tc s q t (p ++ tail) = some b) (hne : tail ≠ [])
    (i : Nat) (hi : i ≠ Layout.slots) : ¬ tail <+: [i] ∧ ¬ [i] <+: tail := by
  obtain ⟨j, rest, rfl⟩ := storage_tail el (route_cut short long) hne
  constructor
  · rintro ⟨_, eq⟩
    exact hi (List.cons.inj eq).1.symm
  · rintro ⟨_, eq⟩
    exact hi (List.cons.inj eq).1

/-- Localize a successful nested edit, including clearing a slot. -/
theorem setAt_inside {p tail : Path} {v v' : Owned} {w : Option Owned}
    (hne : tail ≠ []) (edit : v.setAt (p ++ tail) w = some v') :
    ∃ x x', v.at? p = some x ∧ v'.at? p = some x' ∧ x.setAt tail w = some x' := by
  induction p generalizing v v' with
  | nil => exact ⟨v, v', rfl, rfl, edit⟩
  | cons i p ih =>
    have ht : (p ++ tail).isEmpty = false := by
      cases p with
      | nil => cases tail <;> first | contradiction | rfl
      | cons => rfl
    cases v with
    | agg hp tag ps =>
      simp only [List.cons_append, Owned.setAt, ht, Bool.false_eq_true, ite_false] at edit
      cases get : ps.get? i with
      | none => simp [get] at edit
      | some c =>
        cases c with
        | none => simp [get] at edit
        | some c =>
          cases put : c.setAt (p ++ tail) w with
          | none => simp [get, put] at edit
          | some c' =>
            simp only [get, put] at edit
            obtain ⟨ps', new, rfl⟩ := WinFacts.map_some edit
            have here := WinFacts.get?_set?_self ps i (some c') ps' new
            simpa only [Owned.at?, get, here] using ih put
    | _ => simp [Owned.setAt] at edit

theorem segment_inside {p tail : Path} {q : Place} {t a b e : Ty}
    {v v' : Owned} {w : Option Owned}
    (short : route tc s q t p = some a) (el : tc.elem a = some e)
    (long : route tc s q t (p ++ tail) = some b) (hne : tail ≠ [])
    (edit : v.setAt (p ++ tail) w = some v') :
    ∃ x x', v.at? p = some x ∧ v'.at? p = some x' ∧ SegmentSlotEdit x x' := by
  obtain ⟨x, x', old, new, inside⟩ := setAt_inside hne edit
  obtain ⟨j, rest, rfl⟩ := storage_tail el (route_cut short long) hne
  exact ⟨x, x', old, new, .inr ⟨j, rest, w, inside⟩⟩

/-- At one slot step from one place, replay needs the descriptor and,
for a segment, the location of the edit within the old value. -/
def Observed (s u : Store) (q : Place) (a : StepR Ty) : Prop :=
  wordAt u q Layout.len = wordAt s q Layout.len ∧
  wordAt u q Layout.head = wordAt s q Layout.head ∧
  wordAt u q Layout.cap = wordAt s q Layout.cap ∧
  ∀ t i, a = .segment t i → ∃ v v', s.get? q = some (.owned v) ∧
    u.get? q = some (.owned v') ∧ SegmentSlotEdit v v'

theorem replay_step (law : LawfulCells tc) {z y : Sel} {a : StepR Ty}
    (ok : formationStep tc val s z a = some y) (hd : a ≠ .deref)
    (obs : ∀ q, z = .one q → a.isSlot = true → Observed s u q a) :
    formationStep tc val u z a = some y := by
  cases z with
  | elems b es =>
    cases a <;> exact ok
  | one q =>
    by_cases slot : a.isSlot = true
    · obtain ⟨len, head, cap, seg⟩ := obs q rfl slot
      have desc : descriptor u q = descriptor s q := by rw [descriptor, len, head, cap, descriptor]
      suffices formationStep tc val u (.one q) a = formationStep tc val s (.one q) a by
        exact this.trans ok
      suffices ((Sel.one q).stepBound val u a && (Sel.one q).stepShaped tc val u a) =
          ((Sel.one q).stepBound val s a && (Sel.one q).stepShaped tc val s a) ∧
          selStep tc val u (.one q) a = selStep tc val s (.one q) a by
        unfold formationStep
        rw [this.1, this.2]
      ·
        cases a with
        | segment t i =>
          obtain ⟨v, v', h, h', edit⟩ := seg t i rfl
          have ht : tc.segmented t = true := by
            cases ht : tc.segmented t with
            | true => rfl
            | false =>
              cases hdsc : descriptor s q <;>
                simp [formationStep, Sel.stepShaped, h, hdsc, ht] at ok
          have he := edit.extent law ht (val i)
          cases hdsc : descriptor s q <;>
            simp [Sel.stepBound, Sel.len?, Sel.stepShaped, selStep, len, desc, hdsc, h, h', ← he]
        | deref => contradiction
        | _ => simp [Sel.stepBound, Sel.len?, Sel.stepShaped, Sel.lenShaped, selStep, len, desc]
    · cases a <;> first | contradiction | exact ok

/-- A known path starts at its resolved root. A suffix starts at the
selection the map gives. Indices and slices from captured elements need
no storage observation. -/
theorem replay (law : LawfulCells tc) (ss : List (StepR Ty)) {z y : Sel}
    (hd : .deref ∉ ss) (ok : stepsFrom tc val s z ss = some y)
    (obs : ∀ n q a, ss[n]? = some a → stepsFrom tc val s z (ss.take n) = some (.one q) →
      a.isSlot = true → Observed s u q a) :
    stepsFrom tc val u z ss = some y := by
  induction ss generalizing z with
  | nil => exact ok
  | cons a ss ih =>
    simp only [stepsFrom, List.foldl_cons, Option.bind_some] at ok ⊢
    cases ha : formationStep tc val s z a with
    | none =>
      rw [ha] at ok
      have hn : ∀ xs : List (StepR Ty), xs.foldl
          (fun o b => o.bind fun x => formationStep tc val s x b) (none : Option Sel) = none := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ _ h => exact h
      rw [hn] at ok
      contradiction
    | some x =>
      rw [ha] at ok
      have head := replay_step (u := u) law ha (by rintro rfl; simp at hd)
        (fun q h => obs 0 q a rfl (by rw [h]; rfl))
      rw [head]
      apply ih (z := x) (fun h => hd (List.mem_cons_of_mem a h)) ok
      intro n q b hb hq
      apply obs (n + 1) q b (by simpa using hb)
      simpa only [stepsFrom, List.take_succ_cons, List.foldl_cons, Option.bind_some, ha] using hq

/-! ## What the physical edit preserves -/

private theorem below_of_covers {p q : Place} (h : q.covers p = true) :
    ∃ tail, p = q.below tail := by
  obtain ⟨hr, tail, hp⟩ := ov_covers_iff.mp h
  refine ⟨tail, ?_⟩
  cases p
  cases q
  simpa only [Place.below, Place.mk.injEq] using And.intro hr hp

private theorem below_append (q : Place) (p tail : Path) :
    (q.below p).below tail = q.below (p ++ tail) := by
  simp [Place.below, List.append_assoc]

private theorem strict_below {q p : Place} {l : Path} (eq : p = q.below l) (hn : l ≠ []) :
    q.path.length < p.path.length := by
  rw [eq]
  simp only [Place.below, List.length_append]
  cases l with
  | nil => contradiction
  | cons j l => simp only [List.length_cons]; omega

private theorem prefix_false_of_longer {p q : Place} (h : q.path.length < p.path.length) :
    p.covers q = false := by
  cases hc : p.covers q
  · rfl
  · exact False.elim (Nat.not_le_of_lt h (ov_covers_iff.mp hc).2.length_le)

private theorem put_at_uncovered {p q : Place} {w : Option Held}
    (put : s.put p w = some u) (safe : p.covers q = false) :
    u.get? q = s.get? q ∨ ∃ v v' tail x,
      s.get? q = some (.owned v) ∧ u.get? q = some (.owned v') ∧
      p = q.below tail ∧ tail ≠ [] ∧ v.setAt tail x = some v' := by
  by_cases hc : q.covers p = true
  · obtain ⟨tail, htail⟩ := below_of_covers hc
    have hn : tail ≠ [] := by
      rintro rfl
      have eq : p = q := by simpa [Place.below] using htail
      simp [eq, ov_covers_refl] at safe
    have hp : p.path ≠ [] := by
      rw [htail]
      cases tail <;> simp_all [Place.below]
    cases ep : p.path with
    | nil => exact (hp ep).elim
    | cons i rest =>
      obtain ⟨v, v', x, hv, he, eq⟩ := FrameStep.put_cons ep put
      have hp' : p.path = q.path ++ tail := congrArg Place.path htail
      rw [← ep, hp'] at he
      obtain ⟨cv, cv', before, after, edit⟩ := setAt_inside hn he
      have hr := (ov_covers_iff.mp hc).1
      refine .inr ⟨cv, cv', tail, x, ?_, ?_, htail, hn, edit⟩
      · cases hq : q.path <;> simpa [Store.get?, hq, ← hr, hv, Owned.at?] using congrArg (Option.map Held.owned) before
      · cases hq : q.path <;>
          simpa [Store.get?, hq, eq, ← hr, Store.root?_setRoot_self, Owned.at?] using
            congrArg (Option.map Held.owned) after
  · left
    apply FrameStep.get?_put_apart put
    have hf : q.covers p = false := Bool.eq_false_iff.mpr hc
    simp [Place.overlaps, safe, hf]

/-- A proper subpath edit rebuilds its aggregate parents with the same tag. -/
private theorem partTy_setAt {v v' : Owned} {l : Path} {w : Option Owned}
    (hn : l ≠ []) (h : v.setAt l w = some v') (t : Ty) (i : Nat) :
    partTy tc t v' i = partTy tc t v i := by
  cases l with
  | nil => contradiction
  | cons j rest =>
    cases rest with
    | nil =>
      obtain ⟨_, _, _, _, rfl, _, rfl⟩ := WinFacts.setAt_one h
      rfl
    | cons k rest =>
      cases v with
      | agg hp tag ps =>
        cases get : ps.get? j with
        | none => simp [Owned.setAt, get] at h
        | some c =>
          cases c with
          | none => simp [Owned.setAt, get] at h
          | some c =>
            cases edit : c.setAt (k :: rest) w with
            | none => simp [Owned.setAt, get, edit] at h
            | some c' =>
              obtain ⟨_, _, rfl⟩ := WinFacts.map_some
                (show (ps.set? j (some c')).map (Owned.agg hp tag) = some v' from
                  by simpa [Owned.setAt, get, edit] using h)
              rfl
      | _ => simp [Owned.setAt] at h

private def partAt (tc : TypeCells Ty) (s : Store) (q : Place) (t : Ty) (i : Nat) : Option Ty :=
  match s.get? q with
  | some (.owned v) => partTy tc t v i
  | _ => none

private theorem partAt_put {p q : Place} {w : Option Held} (put : s.put p w = some u)
    (safe : p.covers q = false) (t : Ty) (i : Nat) :
    partAt tc u q t i = partAt tc s q t i := by
  rcases put_at_uncovered put safe with eq | ⟨_, _, _, _, before, after, _, hn, edit⟩
  · simp [partAt, eq]
  · simpa [partAt, before, after] using partTy_setAt (tc := tc) hn edit t i

/-- A terminal position can itself be rewritten or cleared. Its type
reads only the parents on the address. -/
private theorem route_put {p dest : Place} {w : Option Held} (put : s.put p w = some u)
    (safe : p.covers dest = true → dest.path.length ≤ p.path.length) :
    ∀ (l : Path) (q : Place) (t : Ty), dest = q.below l → route tc u q t l = route tc s q t l
  | [], _, _, _ => rfl
  | i :: rest, q, t, eq => by
    have hn : p.covers q = false := by
      cases hc : p.covers q
      · rfl
      · have le := (ov_covers_iff.mp hc).2.length_le
        have lt := strict_below eq (by simp)
        have bound := safe (ov_covers_trans hc (eq ▸ ov_covers_below q (i :: rest)))
        omega
    simp only [route]
    by_cases leaf : (tc.primitive t || tc.handle t) = true
    · simp [leaf]
    · simp only [leaf, if_false]
      cases el : tc.elem t with
      | none =>
        have fold (st : Store) :
            (match st.get? q with
             | some (.owned v) => (partTy tc t v i).bind fun a => route tc st (q.below [i]) a rest
             | _ => none) =
              (partAt tc st q t i).bind fun a => route tc st (q.below [i]) a rest := by
          cases h : st.get? q with
          | none => simp [partAt, h]
          | some v => cases v <;> simp [partAt, h]
        rw [fold, fold, partAt_put (tc := tc) put hn]
        congr 1
        funext a
        apply route_put put safe
        rw [below_append, eq]
        rfl
      | some e =>
        cases rest with
        | nil => rfl
        | cons j tail =>
          by_cases h : (i == Layout.slots) = true
          · simp only [h, if_true]
            apply route_put put safe
            rw [below_append, eq]
            rfl
          · simp [h]
termination_by l => l.length

private theorem addressTy_put {p q : Place} {w : Option Held} {rt : Root → Option Ty}
    (put : s.put p w = some u) (safe : p.covers q = true → q.path.length ≤ p.path.length) :
    addressTy tc u rt q = addressTy tc s rt q := by
  unfold addressTy
  congr 1
  funext t
  exact route_put put safe q.path ⟨q.root, []⟩ t (by cases q; rfl)

private theorem storageAt_put {p q : Place} {w : Option Held} {rt : Root → Option Ty}
    (put : s.put p w = some u) (safe : p.covers q = true → q.path.length ≤ p.path.length) :
    storageAt tc u rt q = storageAt tc s rt q := by
  unfold storageAt
  rw [addressTy_put put safe]

section
variable [DecidableEq Ty]

private theorem kept_positions {strand origin : StrandId} {a : Access} {w : RowSelection Ty}
    (keep : keepsTests strand origin a w = true) (wr : a.kind ≠ .read) :
    (∀ p ∈ w.targets, a.place.covers p = true → p.path.length ≤ a.place.path.length) ∧
    (∀ b ∈ w.held.base, a.place.covers b = false) := by
  have ofEvent (iv : InvEv Place Root)
      (hi : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ = some iv) :
      (∀ p ∈ w.targets, invalidates machineRel iv p = false) ∧
        (∀ b ∈ w.held.base, rangePathEnds iv b = false) := by
    simp only [keepsTests, hi, Bool.and_eq_true, Bool.not_eq_true'] at keep
    constructor
    · intro p hp
      cases bad : invalidates machineRel iv p with
      | false => rfl
      | true =>
        have yes := List.any_eq_true.mpr ⟨p, hp, bad⟩
        simp [yes] at keep
    · intro b hb
      have hb' : w.held.base = some b := by simpa using hb
      simpa [hb'] using keep.2
  have wrote (he : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ =
      some (.write a.place)) :
      (∀ p ∈ w.targets, a.place.covers p = true → p.path.length ≤ a.place.path.length) ∧
      (∀ b ∈ w.held.base, a.place.covers b = false) := by
    obtain ⟨ht, hb⟩ := ofEvent _ he
    refine ⟨fun p hp hc => Nat.le_of_not_lt fun lt => ?_, hb⟩
    have above : machineRel.properPrefix a.place p = true := by
      obtain ⟨hr, hpath⟩ := ov_covers_iff.mp hc
      simp [machineRel, hr, lt, List.isPrefixOf_iff_prefix.mpr hpath]
    have bad := ht p hp
    simp [invalidates, above] at bad
  cases h : a.kind with
  | read => contradiction
  | write => exact wrote (by simp [invEvOf, h])
  | consume =>
    cases hm : a.updateTarget with
    | true => exact wrote (by simp [invEvOf, h, hm])
    | false =>
      obtain ⟨ht, hb⟩ := ofEvent (.consume a.place) (by simp [invEvOf, h, hm])
      exact ⟨fun p hp hc => by simpa [invalidates, machineRel, hc] using ht p hp, hb⟩

private theorem edit_below_storage {rt : Root → Option Ty} {a : Access}
    {uses : Place → StepR Ty → Prop} {q : Place} {step : StepR Ty} {t : Ty} {tail : Path}
    (base : storageAt tc s rt q = some t) (here : uses q step)
    (classified : RowEdit.classified tc s rt a uses) (wr : a.kind ≠ .read)
    (eq : a.place = q.below tail) (hn : tail ≠ []) :
    ∃ j rest, tail = Layout.slots :: j :: rest := by
  obtain ⟨ty, _, e, elem⟩ := storage_facts base
  have typed_tail {p : Path} {v : Ty}
      (typed : addressTy tc s rt (q.below p) = some v) (ne : p ≠ []) :
      ∃ j rest, p = Layout.slots :: j :: rest := by
    unfold addressTy at ty typed
    cases root : rt q.root with
    | none => simp [root] at ty
    | some r =>
      simp only [root, Place.below, Option.bind_some] at ty typed
      exact storage_tail elem (route_cut ty typed) ne
  rcases classified with h | h | ⟨v, hv⟩ | ⟨b, v, _, hb, bv, avoid⟩
  · exact (wr h).elim
  · have lt := strict_below eq hn
    simp [h] at lt
  · rw [eq] at hv
    exact typed_tail hv hn
  · have same : q.root = b.root := by
      have roots := congrArg Place.root (hb.symm.trans eq)
      exact roots.symm
    have paths : b.path ++ [Layout.len] = q.path ++ tail := congrArg Place.path (hb.symm.trans eq)
    have le : q.path.length ≤ b.path.length := by
      have lt := strict_below eq hn
      simp only [hb, Place.below, List.length_append, List.length_singleton] at lt
      omega
    have prefix : q.path <+: b.path := by
      rcases ov_prefix_total q.path b.path (b.path ++ [Layout.len]) ⟨tail, paths⟩ ⟨_, rfl⟩ with
        h | ⟨extra, he⟩
      · exact h
      · have len := congrArg List.length he
        simp only [List.length_append] at len
        have zero : extra.length = 0 := by omega
        rw [List.eq_nil_of_length_eq_zero zero, List.append_nil] at he
        exact ⟨[], by simp [he]⟩
    obtain ⟨l, hl⟩ := below_of_covers (ov_covers_iff.mpr ⟨same.symm, prefix⟩)
    have ne : l ≠ [] := by
      rintro rfl
      have sameBase : b = q := by simpa [Place.below] using hl
      exact avoid step (sameBase ▸ here)
    obtain ⟨bt, _, _⟩ := storage_facts bv
    obtain ⟨j, rest, ep⟩ := typed_tail (by rw [← hl]; exact bt) ne
    refine ⟨j, rest ++ [Layout.len], ?_⟩
    have epath : b.path = q.path ++ l := congrArg Place.path hl
    rw [epath, ep, List.append_assoc] at paths
    exact (List.append_cancel_left paths).symm

private theorem descriptor_apart {rt : Root → Option Ty} {a : Access}
    {uses : Place → StepR Ty → Prop} {q : Place} {step : StepR Ty} {t : Ty}
    (base : storageAt tc s rt q = some t) (here : uses q step)
    (classified : RowEdit.classified tc s rt a uses) (wr : a.kind ≠ .read)
    (safe : a.place.covers q = false) (i : Nat) (word : i ≠ Layout.slots) :
    a.place.overlaps (q.below [i]) = false := by
  cases covers : q.covers a.place with
  | false =>
    have apart : a.place.overlaps q = false := by simp [Place.overlaps, safe, covers]
    exact ov_apart_of_covers apart (ov_covers_refl _) (ov_covers_below _ _)
  | true =>
    obtain ⟨tail, eq⟩ := below_of_covers covers
    have hn : tail ≠ [] := by
      rintro rfl
      have same : a.place = q := by simpa [Place.below] using eq
      simp [same, ov_covers_refl] at safe
    obtain ⟨j, rest, rfl⟩ := edit_below_storage base here classified wr eq hn
    rw [eq]
    exact ov_below_apart q [] (j :: rest) [] (Ne.symm word)

private theorem segment_before {q : Place} {t : Ty} {i : Sym} {y : Sel}
    (ok : formationStep tc val s (.one q) (.segment t i) = some y) :
    tc.segmented t = true ∧ ∃ v, s.get? q = some (.owned v) := by
  unfold formationStep at ok
  split at ok
  · rename_i h
    have shape := (Bool.and_eq_true_iff.mp h).2
    simp only [Sel.stepShaped] at shape
    split at shape
    · rename_i v n hh c get desc
      exact ⟨(Bool.and_eq_true_iff.mp shape).1, v, get⟩
    · contradiction
  · contradiction

private theorem observe_slot {rt : Root → Option Ty} {a : Access}
    {uses : Place → StepR Ty → Prop} {q : Place} {step : StepR Ty} {t : Ty} {y : Sel}
    (law : LawfulCells tc) (base : storageAt tc s rt q = some t)
    (here : uses q step) (classified : RowEdit.classified tc s rt a uses)
    (protect : a.kind ≠ .read → a.place.covers q = false)
    (effect : u = s ∨ ∃ v, s.put a.place v = some u ∧ a.kind ≠ .read)
    (ok : formationStep tc val s (.one q) step = some y) :
    (a.kind ≠ .read → ∀ i ∈ [Layout.len, Layout.head, Layout.cap],
      a.place.covers (q.below [i]) = false) ∧
    wordAt u q Layout.len = wordAt s q Layout.len ∧
    wordAt u q Layout.head = wordAt s q Layout.head ∧
    wordAt u q Layout.cap = wordAt s q Layout.cap ∧
    ∀ t i, step = .segment t i → ∃ v v', s.get? q = some (.owned v) ∧
      u.get? q = some (.owned v') ∧ SegmentSlotEdit v v' ∧
      tc.segmentExtent t v (val i) = tc.segmentExtent t v' (val i) := by
  have separate (wr : a.kind ≠ .read) (i : Nat) (hi : i ∈ [Layout.len, Layout.head, Layout.cap]) :
      a.place.overlaps (q.below [i]) = false := by
    apply descriptor_apart base here classified wr (protect wr)
    simp only [List.mem_cons, List.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  refine ⟨fun wr i hi => ?_, ?_⟩
  · have apart := separate wr i hi
    exact (Bool.or_eq_false_iff.mp apart).1
  rcases effect with rfl | ⟨v, put, wr⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    rintro t i rfl
    obtain ⟨_, old, get⟩ := segment_before ok
    exact ⟨old, old, get, get, .inl rfl, rfl⟩
  have word (i : Nat) (hi : i ∈ [Layout.len, Layout.head, Layout.cap]) :
      wordAt u q i = wordAt s q i := by
    unfold wordAt
    rw [FrameStep.get?_put_apart put (separate wr i hi)]
  refine ⟨word _ (by simp), word _ (by simp), word _ (by simp), ?_⟩
  rintro t i rfl
  obtain ⟨ht, old, get⟩ := segment_before ok
  rcases put_at_uncovered put (protect wr) with eq | ⟨x, x', tail, z, before, after, eq, hn, ed⟩
  · exact ⟨old, old, get, eq.trans get, .inl rfl, rfl⟩
  · obtain ⟨j, rest, rfl⟩ := edit_below_storage base here classified wr eq hn
    have slot : SegmentSlotEdit x x' := .inr ⟨j, rest, z, ed⟩
    exact ⟨x, x', before, after, slot, slot.extent law ht (val i)⟩

/-! ## A walk from a resolved selection -/

private def rawFrom (tc : TypeCells Ty) (val : Valuation) (s : Store)
    (start : Option Sel) (ss : List (StepR Ty)) : Option Sel :=
  ss.foldl (ovStep tc val s) start

private theorem cut_steps {ss : List (StepR Ty)} {n : Nat} {a : StepR Ty}
    (h : ss[n]? = some a) : ss = ss.take n ++ a :: ss.drop (n + 1) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  conv_lhs => rw [← List.take_append_drop n ss]
  rw [List.drop_eq_getElem_cons lt, eq]

private theorem take_step {ss : List (StepR Ty)} {n : Nat} {a : StepR Ty}
    (h : ss[n]? = some a) : ss.take (n + 1) = ss.take n ++ [a] := by
  induction ss generalizing n with
  | nil => simp at h
  | cons b ss ih =>
    cases n with
    | zero => simpa using h
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      simpa only [List.take_succ_cons, List.cons_append] using congrArg (b :: ·) (ih h)

private def Checks (tc : TypeCells Ty) (val : Valuation) (s : Store)
    (start : Option Sel) (ss : List (StepR Ty)) : Prop :=
  ∀ n a x, ss[n]? = some a → rawFrom tc val s start (ss.take n) = some x →
    ∃ y, formationStep tc val s x a = some y

private theorem checks_from_steps {ss : List (StepR Ty)} {x y : Sel}
    (h : stepsFrom tc val s x ss = some y) : Checks tc val s (some x) ss := by
  induction ss generalizing x with
  | nil => intro n a z hn; simp at hn
  | cons a ss ih =>
    simp only [stepsFrom, List.foldl_cons, Option.bind_some] at h
    cases old : formationStep tc val s x a with
    | none => rw [old, ov_formation_none] at h; contradiction
    | some next =>
      rw [old] at h
      have step := (formation_ok old).1
      intro n b z hn hz
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
        change some x = some z at hz
        cases hz
        exact ⟨next, hn ▸ old⟩
      | succ n =>
        simp only [List.getElem?_cons_succ] at hn
        simp only [rawFrom, List.take_succ_cons, List.foldl_cons, step] at hz
        exact ih h n b z hn hz

private theorem checks_of_known {act : ActId} {p : RPlace Ty} {endSel : Sel}
    (hold : boundedIn (fun q => q.holds tc val s act) p = true)
    (shape : shapedAlong tc val s act p = true)
    (endOk : concretize tc val s act p = some endSel) :
    Checks tc val s (rootSel s act p.root) p.steps := by
  intro n a x hn hx
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  have hb := List.all_eq_true.mp hold n (List.mem_range.mpr lt)
  have hs := List.all_eq_true.mp shape n (List.mem_range.mpr lt)
  change concretize tc val s act (p.take n) = some x at hx
  have hs' : x.stepShaped tc val s a = true := by simpa [hn, hx] using hs
  have bound : x.stepBound val s a = true := by
    have len : lenOf tc val s act (p.take n) = x.len? s := by cases x <;> simp [lenOf, hx, Sel.len?]
    rw [hn] at hb
    cases a <;> simp_all [Query.holds, Sel.stepBound]
  have splitAt := cut_steps hn
  change rawFrom tc val s (rootSel s act p.root) (p.steps.take n) = some x at hx
  change rawFrom tc val s (rootSel s act p.root) p.steps = some endSel at endOk
  rw [splitAt, rawFrom, List.foldl_append] at endOk
  change (a :: p.steps.drop (n + 1)).foldl (ovStep tc val s)
    (rawFrom tc val s (rootSel s act p.root) (p.steps.take n)) = some endSel at endOk
  rw [hx, List.foldl_cons, ov_step_some] at endOk
  cases h : selStep tc val s x a with
  | none => rw [h, ov_none] at endOk; contradiction
  | some y => exact ⟨y, by simp [formationStep, bound, hs', h]⟩

private theorem checked_to_bound {s : Store} {x y : Sel} {a : StepR Ty}
    (ok : formationStep tc val s x a = some y) :
    x.stepBound val s a = true ∧ x.stepShaped tc val s a = true := by
  unfold formationStep at ok
  split at ok
  · exact Bool.and_eq_true_iff.mp ‹_›
  · contradiction

private theorem replay_prefixes (law : LawfulCells tc) {ss : List (StepR Ty)} {start : Option Sel}
    (hd : .deref ∉ ss) (checks : Checks tc val s start ss)
    (obs : ∀ n q a, ss[n]? = some a → rawFrom tc val s start (ss.take n) = some (.one q) →
      a.isSlot = true → Observed s u q a) :
    ∀ n, rawFrom tc val u start (ss.take n) = rawFrom tc val s start (ss.take n) := by
  induction ss generalizing start with
  | nil => intro n; simp [rawFrom]
  | cons a ss ih =>
    cases start with
    | none => intro n; unfold rawFrom; rw [ov_none, ov_none]
    | some x =>
      obtain ⟨y, old⟩ := checks 0 a x rfl rfl
      have new := replay_step (u := u) law old (by rintro rfl; simp at hd)
        (fun q eq slot => obs 0 q a rfl (by rw [← eq]; rfl) slot)
      have before := (formation_ok old).1
      have after := (formation_ok new).1
      have checksTail : Checks tc val s (some y) ss := by
        intro n b z hn hz
        apply checks (n + 1) b z (by simpa using hn)
        simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, before] using hz
      intro n
      cases n with
      | zero => rfl
      | succ n =>
        simp only [rawFrom, List.take_succ_cons, List.foldl_cons, before, after]
        exact ih (fun he => hd (List.mem_cons_of_mem a he)) checksTail
          (fun i q b hi hq => obs (i + 1) q b (by simpa using hi)
            (by simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, before] using hq)) n

private theorem typed_at_step {rt : Root → Option Ty} {ss : List (StepR Ty)} {start : Option Sel}
    (typed : basesTyped tc val s rt start ss = true) {n : Nat} {a : StepR Ty} {z : Sel}
    (hn : ss[n]? = some a) (hz : rawFrom tc val s start (ss.take n) = some z) :
    RowEdit.slotBase tc s rt z a = true := by
  induction ss generalizing start n with
  | nil => simp at hn
  | cons step ss ih =>
    cases start with
    | none => simp [basesTyped] at typed
    | some x =>
      simp only [basesTyped, Bool.and_eq_true] at typed
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
        change some x = some z at hz
        cases hz
        exact hn ▸ typed.1
      | succ n =>
        apply ih typed.2 (by simpa using hn)
        simpa only [rawFrom, List.take_succ_cons, List.foldl_cons, ov_step_some] using hz

private theorem sibs_at_prefix (wf : rangesWellFormed s = true) {ss : List (StepR Ty)}
    {start : Option Sel} (h : SibsO start) : SibsO (rawFrom tc val s start ss) := by
  induction ss generalizing start with
  | nil => exact h
  | cons a ss ih => exact ih (ov_sibs_step wf h a)

private theorem encloses_at_prefix {ss p tail : List (StepR Ty)} {start : Option Sel}
    {w : RowSelection Ty} (eq : ss = p ++ tail) (hd : .deref ∉ ss)
    (hen : Joins.Encloses (rawFrom tc val s start ss) w.targets w.held.base) :
    Joins.Encloses (rawFrom tc val s start p) w.targets w.held.base := by
  subst ss
  rw [rawFrom, List.foldl_append] at hen
  exact Joins.enclose_prefix _ _ (fun a ha eq => hd (eq ▸ List.mem_append.mpr (.inr ha))) hen

private theorem encloses_one {o : Option Sel} {q : Place} {w : RowSelection Ty}
    (hen : Joins.Encloses o w.targets w.held.base)
    (strict : ∀ p ∈ ovPlaces o, q.covers p = true ∧ q.path.length < p.path.length)
    (base : ∀ b es, o = some (.elems b es) → q.covers b = true) :
    (∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length) ∧
    (∀ b ∈ w.held.base, q.covers b = true) := by
  have below p (h : Joins.Under o p) : q.covers p = true ∧ q.path.length < p.path.length := by
    obtain ⟨x, hx, hxp⟩ := h
    have ⟨hq, hlt⟩ := strict x hx
    exact ⟨ov_covers_trans hq hxp, Nat.lt_of_lt_of_le hlt (ov_covers_iff.mp hxp).2.length_le⟩
  refine ⟨fun p hp => below p (hen.1 p hp), ?_⟩
  intro b hb
  have eq : w.held.base = some b := by simpa using hb
  rcases hen.2 b eq with under | ⟨es, he⟩
  · exact (below _ under).1
  · exact base b es he

private theorem encloses_slots {q : Place} {es : List Place} {w : RowSelection Ty}
    (hen : Joins.Encloses (some (.elems q es)) w.targets w.held.base) (slots : SlotsOf q es) :
    (∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length) ∧
    (∀ b ∈ w.held.base, q.covers b = true) := by
  apply encloses_one hen
  · intro p hp
    obtain ⟨k, rfl⟩ := slots p hp
    exact ⟨ov_covers_below _ _, strict_below rfl (by simp)⟩
  · intro b es eq
    cases eq
    exact ov_covers_refl _

private theorem encloses_after_step {q : Place} {a : StepR Ty} {w : RowSelection Ty}
    (hd : a ≠ .deref) (hen : Joins.Encloses (selStep tc val s (.one q) a) w.targets w.held.base)
    (held : w.held.targets = some w.targets) :
    (∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length) ∧
    (∀ b ∈ w.held.base, q.covers b = true) := by
  rcases ov_one_shape (tc := tc) (val := val) (st := s) q a hd with h | ⟨k, rest, h⟩ | ⟨es, h, slots⟩
  · rw [h] at hen
    cases x : w.held with
    | owned => simp [x, Held.targets] at held
    | ref p =>
      have ht : w.targets = [p] := by simpa [x, Held.targets, eq_comm] using held
      obtain ⟨_, hm, _⟩ := hen.1 p (by simp [ht])
      exact (ov_mem_none hm).elim
    | range b es =>
      rcases hen.2 b (by simp [x, Held.base]) with ⟨_, hm, _⟩ | ⟨_, eq⟩
      · exact (ov_mem_none hm).elim
      · cases eq
  · rw [h] at hen
    apply encloses_one hen
    · intro p hp
      have eq := ov_mem_one.mp hp
      subst p
      exact ⟨ov_covers_below _ _, strict_below rfl (by simp)⟩
    · intro b es eq
      cases eq
  · rw [h] at hen
    exact encloses_slots hen slots

end

end

/-- Each selected field comes from the common snapshot. Earlier
bindings of the name do not participate in the uniqueness check. -/
theorem select_source (st : AState Ty) (p : RPlace Ty) (v : Nat) (bs : List (String × Nat))
    (unique : (bs.map Prod.fst).Nodup) (h : Holder Ty)
    (member : h ∈ (selectRef st p v bs).holders) (name : h.name ∈ bs.map Prod.fst) :
    ∃ i, bs.find? (·.1 == h.name) = some (h.name, i) ∧
      h.targets = (resolve st p).map (·.extend [.payload v i]) := by
  let put := fun (s : AState Ty) (b : String × Nat) =>
    s.bindRef b.1 ((resolve st p).map (·.extend [.payload v b.2]))
  have untouched : ∀ (xs : List (String × Nat)) (s : AState Ty), h.name ∉ xs.map Prod.fst →
      h ∈ (xs.foldl put s).holders → h ∈ s.holders := by
    intro xs
    induction xs with
    | nil => exact fun _ _ hm => hm
    | cons b xs ih =>
      intro s hn hm
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      have hh := ih (put s b) hn.2 hm
      simp only [put, AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hh
      rcases hh with h' | rfl
      · exact h'.1
      · exact (hn.1 rfl).elim
  suffices ∀ init, h ∈ (bs.foldl put init).holders →
      ∃ i, bs.find? (·.1 == h.name) = some (h.name, i) ∧
        h.targets = (resolve st p).map (·.extend [.payload v i]) from this st member
  clear member
  intro init member
  induction bs generalizing init with
  | nil => simp at name
  | cons b bs ih =>
    obtain ⟨x, i⟩ := b
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.map_cons, List.mem_cons] at name
    by_cases hx : x = h.name
    · subst x
      have hh := untouched bs (put init (h.name, i)) unique.1 member
      simp [put, AState.bindRef] at hh
      exact ⟨i, by simp, congrArg Holder.targets hh⟩
    · have rest : h.name ∈ bs.map Prod.fst := name.resolve_left (Ne.symm hx)
      obtain ⟨j, hj, hts⟩ := ih (init := put init (x, i)) unique.2 rest member
      exact ⟨j, by simp [hx, hj], hts⟩

section
variable {C P : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}

/-- The static description immediately before an event has resolved both
walks. No assumption about its survival at the end of the node is needed. -/
theorem prefix_good {pre : List (Ev Ty)} (hp : pre <+: d.node.evs) :
    Joins.Good (fun _ => True) (d.captures pre).input := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have hj := (List.getElem?_eq_some_iff.mp d.atNode).1
  have hi := Realized.ins_of_stateAt d.body d.state
  rw [(pass.atNode hj).before] at hi
  have good : Joins.Good (fun _ => True) d.input :=
    Option.some.inj (Option.some.inj hi) ▸ (pass.goodAt hj).1
  unfold RowContext.captures capturesThrough
  apply Joins.fold_inv (fun s : CaptureState Ty => Joins.Good (fun _ => True) s.input) good
  intro s hs e he
  have mem : e ∈ ((d.b.nodes[d.j]?).getD {}).evs := by
    rw [d.atNode]
    exact hp.subset he
  exact hs.event d.context e (pass.formed.2 d.j hj e mem)

theorem witness_resolved {pre : List (Ev Ty)} {h : Holder Ty} {l : Loc Ty}
    (hp : pre <+: d.node.evs) (hm : h ∈ (d.captures pre).input.holders) (hl : l ∈ h.targets) :
    .deref ∉ l.known.steps ∧ l.suffixResolved := by
  have facts := (prefix_good hp).holders.paths h hm l hl
  exact ⟨fun he => facts.known _ he rfl, facts.suffix⟩

theorem selected_resolved {h : Holder Ty} {w : RowSelection Ty} {es : List RowEvent}
    (hm : h ∈ d.output.holders) (hs : RowSelected d h s es w) : .deref ∉ w.loc.known.steps := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have hj := (List.getElem?_eq_some_iff.mp d.atNode).1
  have ho := d.out
  simp only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] at ho
  exact fun he => ((pass.outGood hj ho).holders.paths h hm w.loc hs.member).known _ he rfl

theorem selected_known {h : Holder Ty} {w : RowSelection Ty} {es : List RowEvent}
    (hs : RowSelected d h s es w) :
    w.Known d.R.tc (d.R.val d.m d.f) d.f.act s (d.R.rootTy d.st.frames s) d.b h :=
  ⟨hs.root, hs.places, hs.member, hs.selection, hs.2⟩

end

/-- The access argument consumes the walk result. The row induction
then uses the resulting access theorem and the binding theorem. -/
theorem compose (induct : RowSharingInduction) (compare : RowComparisonSound)
    (prefixes : RowPrefixCorrespondence) (binding : RowBindingShares)
    (walk : RowEditWalk) (access : RowEditWalk → RowEditShares) :
    RowKeepsSharing ∧ RowCoversApart ∧ RowCallApart :=
  (induct compare prefixes binding (access walk)).2

end Kernel.RowEdit
