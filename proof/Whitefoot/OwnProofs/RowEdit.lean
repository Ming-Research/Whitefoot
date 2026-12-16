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
  exact Place.mk.injEq.mpr ⟨hr, hp⟩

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
    simp [Place.overlaps, safe, show q.covers p = false by cases q.covers p <;> simp_all]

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
        simp only [Owned.setAt] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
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
    · simp only [leaf, ite_false]
      cases el : tc.elem t with
      | none =>
        simp only [el]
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
        | nil => simp [el]
        | cons j tail =>
          simp only [el]
          split
          · apply route_put put safe
            rw [below_append, eq]
            rfl
          · rfl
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
