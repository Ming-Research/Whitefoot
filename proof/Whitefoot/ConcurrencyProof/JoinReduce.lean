import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OpProof.WindowFacts
import Whitefoot.RelProofs
import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-! # Reduction, removal of child activations and resumption (#1129)

The join takes its step from the available targets and returned copies.
A chain from the in-order execution identifies the value left at a target
but is not needed to produce the step.
-/

namespace Kernel
namespace JoinReduce

/-! ## Writing one target

Two targets can share a root. A write changes the values of their common
ancestors, but keeps each such aggregate occupied and of the same length,
and each keyed component keyed. These are exactly the observations of
ancestors made by placeExists and selectsEntry.
-/

private def inBounds (i : Nat) : Option Held → Bool
  | some (.owned (.agg _ _ ps)) => decide (i < ps.length)
  | some (.owned (.keyed _)) => true
  | _ => false

private def SameShape (a b : Option Held) : Prop :=
  a.isSome = b.isSome ∧ (∀ i, inBounds i a = inBounds i b) ∧ keyedRead a = keyedRead b

private theorem same (a : Option Held) : SameShape a a := ⟨rfl, fun _ => rfl, rfl⟩

/-- The place agrees, and so does whether it is an entry of a keyed
component, which a later write to it needs. -/
private def Agrees (s t : Store) (p : Place) : Prop :=
  PlaceAgrees s t p ∧ s.selectsEntry p = t.selectsEntry p

private theorem sameExistence {s t : Store} {r : Root} {path : Path}
    (root : s.rootExists r = t.rootExists r)
    (shape : ∀ q : Path, q <+: path → SameShape (s.get? ⟨r, q⟩) (t.get? ⟨r, q⟩)) :
    s.placeExists ⟨r, path⟩ = t.placeExists ⟨r, path⟩ := by
  have pre : (fun n => s.holds ⟨r, path.take n⟩) = (fun n => t.holds ⟨r, path.take n⟩) := by
    funext n
    exact (shape _ ⟨path.drop n, List.take_append_drop n path⟩).1
  simp only [Store.placeExists, root, pre]
  rcases rel_nil_or_snoc path with h | ⟨q, i, h⟩
  · subst path
    rfl
  · subst path
    simp only [(rel_snoc_last q i).1, (rel_snoc_last q i).2]
    exact congrArg (fun b => _ && b) ((shape q ⟨[i], rfl⟩).2.1 i)

private theorem dropLast_prefix (q : Path) : q.dropLast <+: q := by
  rcases rel_nil_or_snoc q with h | ⟨q', k, h⟩
  · subst h
    exact ⟨[], rfl⟩
  · subst h
    rw [(rel_snoc_last q' k).2]
    exact ⟨[k], rfl⟩

private theorem fromRoot {s t : Store} {p : Place} (live : s.rootExists p.root = t.rootExists p.root)
    (eq : s.root? p.root = t.root? p.root) : Agrees s t p := by
  have read : ∀ l, s.get? ⟨p.root, l⟩ = t.get? ⟨p.root, l⟩ := by
    intro l
    unfold Store.get?
    rw [eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply sameExistence live
    intro l _
    rw [read]
    exact same _
  · rintro ⟨r, l⟩ h
    have hr : r = p.root := (ov_covers_iff.mp h).1
    subst r
    exact read l
  · simp only [Store.selectsEntry, read]

private theorem setPart (ps : Parts) (i : Nat) (x : Owned) (bound : i < ps.length) :
    ∃ qs, ps.set? i (some x) = some qs ∧ qs.length = ps.length := by
  induction i generalizing ps with
  | zero =>
    cases ps with
    | nil => simp [Parts.length] at bound
    | vacant _ | full _ _ => exact ⟨_, rfl, rfl⟩
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.length] at bound
    | vacant ps | full _ ps =>
      obtain ⟨qs, hs, len⟩ := ih ps (by simpa [Parts.length] using bound)
      simp [Parts.set?, hs, Parts.length, len]

/-- A part update leaves parts, never an empty list. -/
private theorem setShape {ps : Parts} {i : Nat} {w : Option Owned} {qs : Parts}
    (h : ps.set? i w = some qs) : ps ≠ .nil ∧ ((∃ r, qs = .vacant r) ∨ ∃ v r, qs = .full v r) := by
  cases ps with
  | nil => simp [Parts.set?] at h
  | vacant r =>
    refine ⟨by simp, ?_⟩
    cases i with
    | zero =>
      cases w with
      | none => exact .inl ⟨r, (Option.some.inj h).symm⟩
      | some v => exact .inr ⟨v, r, (Option.some.inj h).symm⟩
    | succ n =>
      obtain ⟨r', _, rfl⟩ := WinFacts.map_some h
      exact .inl ⟨r', rfl⟩
  | full v r =>
    refine ⟨by simp, ?_⟩
    cases i with
    | zero =>
      cases w with
      | none => exact .inl ⟨r, (Option.some.inj h).symm⟩
      | some u => exact .inr ⟨u, r, (Option.some.inj h).symm⟩
    | succ n =>
      obtain ⟨r', _, rfl⟩ := WinFacts.map_some h
      exact .inr ⟨v, r', rfl⟩

/-- An aggregate stays an aggregate with the same tag below any write. -/
private theorem setAt_agg {h : Bool} {t : Nat} {ps : Parts} {k : Nat} {rest : Path}
    {w : Option Owned} {b : Owned} (set : (Owned.agg h t ps).setAt (k :: rest) w = some b) :
    ∃ qs, b = .agg h t qs ∧ ps ≠ .nil ∧ ((∃ r, qs = .vacant r) ∨ ∃ v r, qs = .full v r) := by
  simp only [Owned.setAt] at set
  split at set
  · obtain ⟨qs, hq, rfl⟩ := WinFacts.map_some set
    exact ⟨qs, rfl, setShape hq⟩
  · split at set
    · split at set
      · obtain ⟨qs, hq, rfl⟩ := WinFacts.map_some set
        exact ⟨qs, rfl, setShape hq⟩
      · cases set
    · cases set

/-- An entry is absent (`None`) or an aggregate of tag 1 [PRE-1]. -/
private theorem entryForm {s : Sparse} {j : Nat} {a : Owned} (hg : s.get j = some a) :
    a = .agg false 0 .nil ∨ ∃ ps, a = .agg false 1 ps := by
  unfold Sparse.get at hg
  cases hf : s.find? j with
  | none =>
    rw [hf] at hg
    exact .inl (Option.some.inj hg).symm
  | some ps =>
    rw [hf] at hg
    cases ps with
    | nil => cases hg
    | vacant r => exact .inr ⟨_, (Option.some.inj hg).symm⟩
    | full v r => exact .inr ⟨_, (Option.some.inj hg).symm⟩

/-- A write below an entry leaves an entry. -/
private theorem entryPack {s : Sparse} {j k : Nat} {a b : Owned} {rest : Path} {w : Option Owned}
    (hg : s.get j = some a) (hb : a.setAt (k :: rest) w = some b) :
    ∃ e, Sparse.pack (some b) = some e := by
  rcases entryForm hg with rfl | ⟨ps, rfl⟩
  · obtain ⟨_, _, nonempty, _⟩ := setAt_agg hb
    exact absurd rfl nonempty
  · obtain ⟨qs, rfl, _, shape⟩ := setAt_agg hb
    rcases shape with ⟨r, rfl⟩ | ⟨v, r, rfl⟩ <;> exact ⟨_, rfl⟩

private structure Updated (v w : Owned) (path : Path) (x : Owned) : Prop where
  read : w.at? path = some x
  outside : ∀ q : Path, ¬ path <+: q →
    SameShape ((v.at? q).map Held.owned) ((w.at? q).map Held.owned) ∧
    (¬ q <+: path → v.at? q = w.at? q)

private theorem updatePart {h : Bool} {tag i : Nat} {ps qs : Parts} {b x : Owned} {rest : Path}
    (set : ps.set? i (some b) = some qs) (len : qs.length = ps.length)
    (read : b.at? rest = some x)
    (inner : rest ≠ [] → ∃ a, ps.get? i = some (some a) ∧ Updated a b rest x) :
    Updated (.agg h tag ps) (.agg h tag qs) (i :: rest) x := by
  have self := WinFacts.get?_set?_self _ _ _ _ set
  refine ⟨by simp [Owned.at?, self, read], ?_⟩
  intro q outside
  cases q with
  | nil =>
    refine ⟨⟨rfl, fun j => ?_, rfl⟩, fun hn => False.elim (hn ⟨_, rfl⟩)⟩
    simp [Owned.at?, inBounds, len]
  | cons j tail =>
    by_cases e : j = i
    · subst j
      have apart : ¬ rest <+: tail := by
        rintro ⟨suffix, rfl⟩
        exact outside ⟨suffix, rfl⟩
      obtain ⟨a, old, sub⟩ := inner (by rintro rfl; exact apart ⟨tail, rfl⟩)
      simp only [Owned.at?, old, self]
      obtain ⟨shape, kept⟩ := sub.outside tail apart
      refine ⟨shape, fun hn => kept ?_⟩
      rintro ⟨suffix, he⟩
      exact hn ⟨suffix, by rw [List.cons_append, he]⟩
    · have other := WinFacts.get?_set?_ne _ _ _ _ _ set e
      simp only [Owned.at?, other]
      exact ⟨same _, fun _ => trivial⟩

/-- The keyed counterpart of `updatePart`. Every other entry keeps its
value. The written entry may be absent before the write. -/
private theorem updateEntry {s s' : Sparse} {j : Nat} {b x : Owned} {rest : Path}
    (entries : ∀ k, s'.get k = if k = j then some b else s.get k)
    (read : b.at? rest = some x)
    (inner : rest ≠ [] → ∃ a, s.get j = some a ∧ Updated a b rest x) :
    Updated (.keyed s) (.keyed s') (j :: rest) x := by
  refine ⟨by simp [Owned.at?, entries, read], ?_⟩
  intro q outside
  cases q with
  | nil => exact ⟨⟨rfl, fun _ => rfl, rfl⟩, fun hn => False.elim (hn ⟨_, rfl⟩)⟩
  | cons k tail =>
    by_cases e : k = j
    · subst k
      have apart : ¬ rest <+: tail := by
        rintro ⟨suffix, rfl⟩
        exact outside ⟨suffix, rfl⟩
      obtain ⟨a, old, sub⟩ := inner (by rintro rfl; exact apart ⟨tail, rfl⟩)
      simp only [Owned.at?, entries, old, ↓reduceIte]
      obtain ⟨shape, kept⟩ := sub.outside tail apart
      refine ⟨shape, fun hn => kept ?_⟩
      rintro ⟨suffix, he⟩
      exact hn ⟨suffix, by rw [List.cons_append, he]⟩
    · simp only [Owned.at?, entries, ite_eq_right e]
      exact ⟨same _, fun _ => trivial⟩

/-- The parent of a written slot: an aggregate with the slot in bounds,
or a keyed component, which takes only entries. -/
private def Slot (u : Owned) (i : Nat) (x : Owned) : Prop :=
  (∃ h t ps, u = .agg h t ps ∧ i < ps.length) ∨
    (∃ s, u = .keyed s) ∧ ∃ e, Sparse.pack (some x) = some e

private theorem setLast {u : Owned} {i : Nat} {x : Owned} (slot : Slot u i x) :
    ∃ w, u.setAt [i] (some x) = some w ∧ Updated u w [i] x := by
  rcases slot with ⟨h, tag, ps, rfl, bound⟩ | ⟨⟨s, rfl⟩, e, packed⟩
  · obtain ⟨qs, set, len⟩ := setPart ps i x bound
    exact ⟨.agg h tag qs, by simp [Owned.setAt, set], updatePart set len rfl (by simp)⟩
  · have set : s.set? i (some x) = some (.keyed (s.put i e)) := by simp [Sparse.set?, packed]
    obtain ⟨s', same, entries⟩ := Sparse.set_spec set
    cases same
    exact ⟨.keyed (s.put i e), by simp [Owned.setAt, set], updateEntry entries rfl (by simp)⟩

/-- Only the parent needs to hold the slot. Its last slot can be vacant,
and an entry absent. -/
private theorem updateAt {v u : Owned} {i : Nat}
    (q : Path) (x : Owned) (parent : v.at? q = some u) (slot : Slot u i x) :
    ∃ w, v.setAt (q ++ [i]) (some x) = some w ∧ Updated v w (q ++ [i]) x := by
  induction q generalizing v with
  | nil =>
    simp only [Owned.at?, Option.some.injEq] at parent
    subst v
    exact setLast slot
  | cons j rest ih =>
    cases v with
    | agg heap t parts =>
      cases hp : parts.get? j with
      | none => simp [Owned.at?, hp] at parent
      | some held =>
        cases held with
        | none => simp [Owned.at?, hp] at parent
        | some a =>
          simp only [Owned.at?, hp] at parent
          obtain ⟨b, hb, sub⟩ := ih parent
          obtain ⟨qs, set, len⟩ := setPart parts j b (rel_parts_get?_lt _ _ _ hp)
          refine ⟨.agg heap t qs, ?_, updatePart set len sub.read (fun _ => ⟨a, hp, sub⟩)⟩
          cases rest <;> simp only [List.cons_append, List.nil_append] at hb ⊢ <;>
            rw [Owned.setAt, hp] <;> simp [hb, set]
    | keyed s =>
      cases hg : s.get j with
      | none => simp [Owned.at?, hg] at parent
      | some a =>
        simp only [Owned.at?, hg] at parent
        obtain ⟨b, hb, sub⟩ := ih parent
        obtain ⟨k, tail, cons⟩ : ∃ k tail, rest ++ [i] = k :: tail := by
          cases rest with
          | nil => exact ⟨i, [], rfl⟩
          | cons k tail => exact ⟨k, tail ++ [i], rfl⟩
        have hb' := hb
        rw [cons] at hb'
        obtain ⟨e, packed⟩ := entryPack hg hb'
        have set : s.set? j (some b) = some (.keyed (s.put j e)) := by simp [Sparse.set?, packed]
        obtain ⟨s', same, entries⟩ := Sparse.set_spec set
        cases same
        refine ⟨.keyed (s.put j e), ?_, updateEntry entries sub.read (fun _ => ⟨a, hg, sub⟩)⟩
        cases rest <;> simp only [List.cons_append, List.nil_append] at hb ⊢ <;>
          rw [Owned.setAt, hg] <;> simp [hb, set]
    | _ => simp [Owned.at?] at parent

private theorem rootRead {s : Store} {r : Root} {v : Owned}
    (hr : s.root? r = some (.owned v)) (q : Path) :
    s.get? ⟨r, q⟩ = (v.at? q).map Held.owned := by
  cases q <;> simp [Store.get?, hr, Owned.at?]

private theorem apartUpdate {s t : Store} {r : Root} {path : Path} {v w x : Owned}
    (live : s.rootExists r = t.rootExists r)
    (old : s.root? r = some (.owned v)) (new : t.root? r = some (.owned w))
    (update : Updated v w path x) {q : Path} (apart : (Place.mk r q).overlaps ⟨r, path⟩ = false) :
    Agrees s t ⟨r, q⟩ := by
  have sep : ¬ q <+: path ∧ ¬ path <+: q := by
    constructor
    · intro h
      have hit : (Place.mk r q).covers ⟨r, path⟩ = true := ov_covers_iff.mpr ⟨rfl, h⟩
      simp [Place.overlaps, hit] at apart
    · intro h
      have hit : (Place.mk r path).covers ⟨r, q⟩ = true := ov_covers_iff.mpr ⟨rfl, h⟩
      simp [Place.overlaps, hit] at apart
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply sameExistence live
    intro l pre
    rw [rootRead old, rootRead new]
    exact (update.outside l (fun h => sep.2 (h.trans pre))).1
  · rintro ⟨r', l⟩ h
    obtain ⟨hr, pre⟩ := ov_covers_iff.mp h
    change r' = r at hr
    subst r'
    have n : ¬ path <+: l := fun hl => (ov_prefix_total q path l pre hl).elim sep.1 sep.2
    have e := (update.outside l n).2 (fun hl => sep.1 (pre.trans hl))
    rw [rootRead old, rootRead new, e]
  · have shape := (update.outside q.dropLast (fun h => sep.2 (h.trans (dropLast_prefix q)))).1
    simp only [Store.selectsEntry]
    rw [rootRead old, rootRead new, shape.2.2]

private theorem ownWrite {s : Store} {p : Place} (existsP : s.placeExists p = true) (x : Owned)
    (fits : s.selectsEntry p = true → ∃ e, Sparse.pack (some x) = some e) :
    ∃ t, s.put p (some (.owned x)) = some t ∧ t.get? p = some (.owned x) ∧ t.acts = s.acts ∧
      ∀ q : Place, q.overlaps p = false → Agrees s t q := by
  obtain ⟨r, path⟩ := p
  rcases rel_nil_or_snoc path with h | ⟨q, i, h⟩
  · subst path
    refine ⟨s.setRoot r (some (.owned x)), rfl, Store.root?_setRoot_self _ _ _, rfl, ?_⟩
    intro p apart
    have ne : p.root ≠ r := by
      intro e
      have h : (Place.mk r []).covers p = true := ov_covers_iff.mpr ⟨e, ⟨p.path, rfl⟩⟩
      simp [Place.overlaps, h] at apart
    exact fromRoot (by cases p.root <;> rfl) (Store.root?_setRoot_other _ _ ne).symm
  · subst path
    simp only [Store.placeExists, (rel_snoc_last q i).1, (rel_snoc_last q i).2,
      Bool.and_eq_true] at existsP
    have slot := existsP.2
    obtain ⟨u, parent, room⟩ : ∃ u, s.get? ⟨r, q⟩ = some (.owned u) ∧ Slot u i x := by
      split at slot
      · rename_i hp tag ps eq
        exact ⟨_, eq, .inl ⟨hp, tag, ps, rfl, of_decide_eq_true slot⟩⟩
      · rename_i entries eq
        refine ⟨_, eq, .inr ⟨⟨entries, rfl⟩, fits ?_⟩⟩
        simp [Store.selectsEntry, keyedRead, eq]
      · contradiction
    obtain ⟨v, old, hv⟩ := rel_get?_owned parent
    obtain ⟨w, set, upd⟩ := updateAt q x hv room
    let t := s.setRoot r (some (.owned w))
    have new : t.root? r = some (.owned w) := Store.root?_setRoot_self _ _ _
    refine ⟨t, ?_, rel_get?_of_root new upd.read, rfl, ?_⟩
    · cases q <;> simp only [List.cons_append, List.nil_append] at set ⊢ <;>
        simp [Store.put, old, set, t]
    · rintro ⟨r', l⟩ apart
      by_cases eq : r' = r
      · subst r'
        exact apartUpdate (by cases r <;> rfl) old new upd apart
      · exact fromRoot (by cases r' <;> rfl) (Store.root?_setRoot_other _ _ eq).symm

/-! ## One column of returned copies -/

private def operand (h : Option Held) : Option Owned :=
  match h with
  | some (.owned v) => some v
  | _ => none

private theorem allOperands {T : Owned → Prop} {e : Owned} {op : Owned → Owned → Owned}
    {copies : List (Option Held)} (full : ∀ h ∈ copies, (Family.op e op).Holds T h) :
    (copies.filterMap operand).length = copies.length := by
  induction copies with
  | nil => rfl
  | cons a tail ih =>
    have h := full a (by simp)
    have len := ih (fun b hb => full b (List.mem_cons_of_mem _ hb))
    cases a with
    | none => exact False.elim h
    | some v =>
      cases v with
      | owned x => simp [operand, len]
      | _ => exact False.elim h

private theorem foldClosed {T : Owned → Prop} {op : Owned → Owned → Owned}
    (closed : ∀ a b, T a → T b → T (op a b)) :
    ∀ (cs : List Owned) (v : Owned), T v → (∀ c ∈ cs, T c) → T (cs.foldl op v)
  | [], _, hv, _ => hv
  | c :: cs, v, hv, hc =>
    foldClosed closed cs (op v c) (closed v c hv (hc c List.mem_cons_self))
      (fun d hd => hc d (List.mem_cons_of_mem _ hd))

private theorem opChain {T : Owned → Prop} {e : Owned} {op : Owned → Owned → Owned}
    (law : (Family.op e op).Lawful T) {copies : List (Option Held)} {v : Owned} {last : Option Held}
    (chain : (Family.op e op).CopyChain T copies (some (.owned v)) last) :
    some (Held.owned ((copies.filterMap operand).foldl op v)) = last := by
  induction copies generalizing v with
  | nil => exact Eq.symm chain
  | cons copy tail ih =>
    obtain ⟨next, link, rest⟩ := chain
    simp only [Family.initialCopy, Family.Leaves] at link
    obtain ⟨d, typed, hc, hn⟩ := link
    have unit : op e d = d := law.2.2.2.2 d typed
    rw [unit] at hc
    subst copy next
    exact ih rest

private theorem markChain {T : Owned → Prop} {x : Owned} {copies : List (Option Held)}
    {v last : Option Held} (chain : (Family.mark x).CopyChain T copies v last) :
    (if copies.any Option.isSome then some (.owned x) else v) = last := by
  induction copies generalizing v with
  | nil => exact Eq.symm chain
  | cons copy tail ih =>
    obtain ⟨next, link, rest⟩ := chain
    simp only [Family.initialCopy, Family.Leaves] at link
    rcases link with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using ih rest
    · exact ih rest

private def actsOf (ids : List StrandId) : List ActId := ids.map fun z => (z, 0)

private theorem operands (s : Store) (ids : List StrandId) (i : Nat) :
    ((actsOf ids).filterMap fun a =>
      match s.get? (copyPlace a i) with
      | some (.owned w) => some w
      | _ => none) = (returnedCopies s ids i).filterMap operand := by
  induction ids with
  | nil => rfl
  | cons z ids ih =>
    simp only [actsOf, returnedCopies, List.map_cons, List.filterMap_cons, operand] at ih ⊢
    rw [ih]

private theorem marked (s : Store) (ids : List StrandId) (i : Nat) :
    ((actsOf ids).any fun a => (s.get? (copyPlace a i)).isSome) =
      (returnedCopies s ids i).any Option.isSome := by
  simp [actsOf, returnedCopies, List.any_map, Function.comp_def]

variable {P : Type} {m n u : Machine P} {st : Strand P} {ids : List StrandId}
  {T : Place → Owned → Prop} {i : Nat} {cl : Cell}

private structure Preserved (m n : Machine P) : Prop where
  strands : n.strands = m.strands
  ended : n.ended = m.ended
  members : n.members = m.members
  origins : n.origins = m.origins
  acts : n.store.acts = m.store.acts

private theorem Preserved.refl (m : Machine P) : Preserved m m := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem Preserved.trans (a : Preserved m n) (b : Preserved n u) : Preserved m u :=
  ⟨b.strands.trans a.strands, b.ended.trans a.ended, b.members.trans a.members,
   b.origins.trans a.origins, b.acts.trans a.acts⟩

private theorem emit (m : Machine P) (y : StrandId) (ks : List EvKind) :
    Preserved m (m.emit y ks) ∧ (m.emit y ks).store = m.store := by
  unfold Machine.emit
  split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem write (m : Machine P) (y : StrandId) (ks : List EvKind) (holding : List ObjId)
    (p : Place) (v : Owned)
    (ok : ({kind := .write, place := p} : Access).defined m.store holding = true)
    (fits : m.store.selectsEntry p = true → ∃ e, Sparse.pack (some v) = some e) :
    ∃ n, lifecycleWrite (m.emit y ks) y holding p (.owned v) = .ok n ∧ Preserved m n ∧
      n.store.get? p = some (.owned v) ∧
      (∀ q : Place, q.overlaps p = false → Agrees m.store n.store q) ∧
      ∀ q : Place, p.covers q = false → m.store.observe q = n.store.observe q := by
  have existsP : m.store.placeExists p = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1
  obtain ⟨s, put, read, acts, kept⟩ := ownWrite existsP v fits
  let a : Access := {kind := .write, place := p}
  let mid : Machine P := { m.emit y ks with store := s }
  let events := EvKind.ofWrite a p (.owned v)
  obtain ⟨before, eq⟩ := emit m y ks
  obtain ⟨after, store⟩ := emit mid y events
  refine ⟨mid.emit y events, ?_, Preserved.trans (n := mid) ?_ after, ?_, ?_, ?_⟩
  · unfold lifecycleWrite
    simp only [eq, ok, put]
    rfl
  · exact ⟨before.strands, before.ended, before.members, before.origins, acts⟩
  · rw [store]
    exact read
  · rw [store]
    exact kept
  · rw [store]
    exact fun q away => PlaceFrame.put_observe put away

private structure Available (T : Place → Owned → Prop) (st : Strand P) (ids : List StrandId)
    (s : Store) (i : Nat) (cl : Cell) : Prop where
  lawful : cl.family.Lawful (T cl.cell)
  holds : cl.family.Holds (T cl.cell) (s.get? (st.reached cl.cell))
  write : ({kind := .write, place := st.reached cl.cell} : Access).defined s st.writes = true
  separate : ∀ z ∈ ids, ∀ name, (st.reached cl.cell).root ≠ .binding (z, 0) name
  copies : ∀ h ∈ returnedCopies s ids i, cl.family.Holds (T cl.cell) h
  entries : s.selectsEntry (st.reached cl.cell) = true → cl.family.WritesEntries (T cl.cell)

private def Endpoint (T : Place → Owned → Prop) (st : Strand P) (ids : List StrandId)
    (s t : Store) (i : Nat) (cl : Cell) : Prop :=
  ∀ last, cl.family.CopyChain (T cl.cell) (returnedCopies s ids i)
    (s.get? (st.reached cl.cell)) last → t.get? (st.reached cl.cell) = last

private theorem one (m : Machine P) (y : StrandId) (a : Available T st ids m.store i cl) :
    ∃ n, reduceCell m y st.reach (actsOf ids) i cl = .ok n ∧ Preserved m n ∧
      Endpoint T st ids m.store n.store i cl ∧
      (∀ q : Place, q.overlaps (st.reached cl.cell) = false → Agrees m.store n.store q) ∧
      ∀ q : Place, (st.reached cl.cell).covers q = false →
        m.store.observe q = n.store.observe q := by
  let reads := (actsOf ids).map fun a => EvKind.access {kind := .read, place := copyPlace a i}
  obtain ⟨cell, family⟩ := cl
  let p := st.reached cell
  cases family with
  | op e op =>
    have holds : (Family.op e op).Holds (T cell) (m.store.get? p) := a.holds
    obtain ⟨v, hv⟩ : ∃ v, m.store.get? p = some (.owned v) := by
      cases h : m.store.get? p with
      | none => rw [h] at holds; exact False.elim holds
      | some w =>
        cases w with
        | owned v => exact ⟨v, rfl⟩
        | _ => rw [h] at holds; exact False.elim holds
    let copies := (returnedCopies m.store ids i).filterMap operand
    have len : copies.length = (actsOf ids).length := by
      rw [show copies.length = _ from allOperands a.copies]
      simp [returnedCopies, actsOf]
    let ks := EvKind.access {kind := .read, place := p} :: reads
    have typed : ∀ c ∈ copies, T cell c := by
      intro c hc
      obtain ⟨h, hh, eq⟩ := List.mem_filterMap.mp hc
      have held := a.copies h hh
      cases h with
      | none => cases eq
      | some h =>
        cases h with
        | owned w =>
          cases eq
          exact held
        | _ => cases eq
    have current : T cell v := by
      have h := holds
      rw [hv] at h
      exact h
    have result : T cell (copies.foldl op v) :=
      foldClosed a.lawful.2.1 copies v current typed
    obtain ⟨n, step, keep, read, frame, shape⟩ :=
      write m y ks st.writes p (copies.foldl op v) a.write fun h => a.entries h _ result
    refine ⟨n, ?_, keep, ?_, frame, shape⟩
    · simp only [reduceCell]
      change m.store.get? (cell.redirectBy st.reach.redirect) = _ at hv
      rw [hv]
      let vs := (actsOf ids).filterMap fun a => operand (m.store.get? (copyPlace a i))
      have eq : vs = copies := operands m.store ids i
      change (if vs.length != (actsOf ids).length then _
        else lifecycleWrite (m.emit y ks) y st.writes p (.owned (vs.foldl op v))) = .ok n
      rw [eq, len]
      simpa using step
    · intro last chain
      change (Family.op e op).CopyChain (T cell) _ (m.store.get? p) last at chain
      rw [hv] at chain
      exact read.trans (opChain a.lawful chain)
  | mark x =>
    cases test : (returnedCopies m.store ids i).any Option.isSome with
    | true =>
      obtain ⟨n, step, keep, read, frame, shape⟩ := write m y reads st.writes p x a.write a.entries
      refine ⟨n, ?_, keep, ?_, frame, shape⟩
      · simp only [reduceCell, marked, test, ite_true]
        exact step
      · intro last chain
        have h := markChain chain
        rw [test, ite_eq_left rfl] at h
        exact read.trans h
    | false =>
      obtain ⟨keep, store⟩ := emit m y reads
      refine ⟨m.emit y reads, ?_, keep, ?_, ?_, ?_⟩
      · simp only [reduceCell, marked, test, Bool.false_eq_true, ite_false]
        rfl
      · intro last chain
        have h := markChain chain
        simp only [test, Bool.false_eq_true, ite_false] at h
        rw [store]
        exact h
      · rw [store]
        exact fun _ _ => ⟨⟨rfl, fun _ _ => rfl⟩, rfl⟩
      · rw [store]
        exact fun _ _ => rfl

/-! ## A suffix of the cells, starting at any column -/

private theorem readEq {s t : Store} {p : Place} (h : PlaceAgrees s t p) :
    s.get? p = t.get? p := h.2 p (ov_covers_refl p)

private theorem compose {s t u : Store} {p : Place} (a : PlaceAgrees s t p)
    (b : PlaceAgrees t u p) : PlaceAgrees s u p :=
  ⟨a.1.trans b.1, fun q h => (a.2 q h).trans (b.2 q h)⟩

private theorem Agrees.compose {s t u : Store} {p : Place} (a : Agrees s t p)
    (b : Agrees t u p) : Agrees s u p :=
  ⟨JoinReduce.compose a.1 b.1, a.2.trans b.2⟩

private theorem Available.move {s t : Store} (a : Available T st ids s i cl)
    (target : Agrees s t (st.reached cl.cell))
    (col : returnedCopies s ids i = returnedCopies t ids i) : Available T st ids t i cl := by
  refine ⟨a.lawful, ?_, ?_, a.separate, ?_, fun h => a.entries (target.2.trans h)⟩
  · rw [← readEq target.1]
    exact a.holds
  · have h := a.write
    simp [Access.defined, target.1.1] at h ⊢
    exact h
  · rw [← col]
    exact a.copies

private theorem flipApart {p q : Place} (h : p.overlaps q = false) : q.overlaps p = false := by
  simpa only [Place.overlaps, Bool.or_comm] using h

private theorem suffix (m : Machine P) (y : StrandId) (st : Strand P) (ids : List StrandId)
    (i : Nat) (cs : List Cell)
    (apart : cs.Pairwise fun a b => (st.reached a.cell).overlaps (st.reached b.cell) = false)
    (inputs : ∀ j cl, cs[j]? = some cl → Available T st ids m.store (i + j) cl) :
    ∃ n, reduceCells m y st.reach (actsOf ids) i cs = .ok n ∧ Preserved m n ∧
      (∀ j cl, cs[j]? = some cl → Endpoint T st ids m.store n.store (i + j) cl) ∧
      (∀ p : Place, (∀ cl ∈ cs, p.overlaps (st.reached cl.cell) = false) →
        Agrees m.store n.store p) ∧
      ∀ p : Place, (∀ cl ∈ cs, (st.reached cl.cell).covers p = false) →
        m.store.observe p = n.store.observe p := by
  induction cs generalizing m i with
  | nil =>
    exact ⟨m, rfl, .refl m, by simp, fun _ _ => ⟨⟨rfl, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl⟩
  | cons head tail ih =>
    obtain ⟨separate, pair⟩ := List.pairwise_cons.mp apart
    have first : Available T st ids m.store i head := inputs 0 head rfl
    obtain ⟨mid, step, kept, endpoint, frame, shape⟩ := one m y first
    have col (k : Nat) : returnedCopies m.store ids k = returnedCopies mid.store ids k := by
      apply List.map_congr_left
      intro z hz
      exact readEq (frame (copyPlace (z, 0) k) (ov_overlaps_of_root
        (first.separate z hz (copyName k)).symm)).1
    have later (cl : Cell) (h : cl ∈ tail) :=
      frame (st.reached cl.cell) (flipApart (separate cl h))
    have index (j : Nat) : i + (j + 1) = i + 1 + j := by omega
    have next : ∀ j cl, tail[j]? = some cl → Available T st ids mid.store (i + 1 + j) cl := by
      intro j cl hj
      rw [← index]
      exact (inputs (j + 1) cl (by rw [List.getElem?_cons_succ]; exact hj)).move
        (later cl (List.mem_of_getElem? hj)) (col _)
    obtain ⟨n, steps, preserved, ends, rest, shapes⟩ := ih mid (i + 1) pair next
    refine ⟨n, ?_, kept.trans preserved, ?_, ?_, ?_⟩
    · rw [reduceCells, step]
      exact steps
    · intro j cl hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst cl
        intro last chain
        exact (readEq (rest _ separate).1).symm.trans (endpoint last chain)
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        rw [index]
        intro last chain
        rw [col, readEq (later cl (List.mem_of_getElem? hj)).1] at chain
        exact ends j cl hj last chain
    · intro p hp
      exact (frame p (hp head List.mem_cons_self)).compose
        (rest p (fun cl h => hp cl (List.mem_cons_of_mem _ h)))
    · intro p hp
      exact (shape p (hp head List.mem_cons_self)).trans
        (shapes p (fun cl h => hp cl (List.mem_cons_of_mem _ h)))

/-! ## Completion and removal of the child activations -/

private def Complete (m : Machine P) (ids : List StrandId) : Prop :=
  ∀ z ∈ ids, ∃ child, m.strand? z = some child ∧ child.completed = true ∧ child.resultTo = none

private theorem ready (done : Complete m ids) : waitingAtJoin m ids = none := by
  unfold waitingAtJoin
  induction ids with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨child, h, complete, _⟩ := done z List.mem_cons_self
    have rest := ih (fun x hx => done x (List.mem_cons_of_mem _ hx))
    simp [List.find?, h, complete, rest]

private theorem noResults (y : StrandId) (reach : StrandReach) (done : Complete m ids) :
    joinResults m y reach ids = .ok m := by
  induction ids with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨child, h, _, dest⟩ := done z List.mem_cons_self
    rw [joinResults, h]
    simp only [dest]
    exact ih (fun x hx => done x (List.mem_cons_of_mem _ hx))

private theorem dropActs (s : Store) (acts : List ActId) (a : ActId) :
    a ∈ (acts.foldl Store.dropActivation s).acts ↔ a ∈ s.acts ∧ a ∉ acts := by
  induction acts generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    simp [Store.dropActivation, and_assoc]

private def keep (a : ActId) : Root → Bool
  | .binding b _ => b != a
  | _ => true

private theorem dropRoot (s : Store) (a : ActId) (r : Root) :
    (s.dropActivation a).root? r = if keep a r then s.root? r else none := by
  change ((s.roots.filter fun x => keep a x.1).find? (·.1 == r)).map Prod.snd = _
  split
  · rename_i hk
    rw [own_find?_filter_of_keeps _ _ (fun x hx => by rw [beq_iff_eq.mp hx]; exact hk)]
    rfl
  · rename_i hk
    rw [own_find?_filter_of_drops _ _ (fun x hx => by rw [beq_iff_eq.mp hx]; simpa using hk)]
    rfl

private theorem dropRoots (s : Store) (acts : List ActId) (r : Root) :
    (acts.foldl Store.dropActivation s).root? r =
      if acts.all (fun a => keep a r) then s.root? r else none := by
  induction acts generalizing s with
  | nil => simp
  | cons a acts ih =>
    rw [List.foldl_cons, ih, dropRoot, List.all_cons]
    cases keep a r <;> simp <;> rfl

private theorem dropApart (s : Store) (ids : List StrandId) (p : Place)
    (sep : ∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) :
    PlaceAgrees s ((actsOf ids).foldl Store.dropActivation s) p := by
  obtain ⟨r, path⟩ := p
  change ∀ z ∈ ids, ∀ name, r ≠ .binding (z, 0) name at sep
  have kept : (actsOf ids).all (fun a => keep a r) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    cases r with
    | binding b name =>
      have ne : b ≠ (z, 0) := fun he => sep z hz name (by rw [he])
      simp [keep, ne]
    | _ => rfl
  refine (fromRoot (s := s) (t := (actsOf ids).foldl Store.dropActivation s) (p := ⟨r, path⟩) ?_ ?_).1
  · cases r with
    | binding b name =>
      have ne : b ∉ actsOf ids := by
        intro hb
        obtain ⟨z, hz, he⟩ := List.mem_map.mp hb
        exact sep z hz name (by rw [← he])
      simp [Store.rootExists, dropActs, ne]
    | _ => rfl
  · rw [dropRoots, ite_eq_left kept]

private theorem dropChild (s : Store) {z : StrandId} (hz : z ∈ ids) (name : String) :
    ((actsOf ids).foldl Store.dropActivation s).root? (.binding (z, 0) name) = none := by
  rw [dropRoots, ite_eq_right]
  intro h
  have kept := List.all_eq_true.mp h (z, 0) (List.mem_map_of_mem hz)
  simp [keep] at kept

private theorem lookupSet {y : StrandId} {t : Strand P} (found : m.strand? y = some st)
    (id : t.id = y) : (m.setStrand t).strand? y = some t := by
  unfold Machine.strand? at found ⊢
  simp only [Machine.setStrand, id]
  generalize m.strands = xs at found ⊢
  induction xs with
  | nil => simp at found
  | cons a rest ih =>
    by_cases he : a.id = y
    · simp [he, id]
    · have no : (a.id == y) = false := by simp [he]
      simp only [List.map_cons, List.find?, no, Bool.false_eq_true, ite_false] at found ⊢
      exact ih found

variable {C : Type} [Code C P] {c : C} {env : Env} {y : StrandId} {b : MemberSite P}

private theorem inputs (avail : JoinAvailable c env T m y st b ids)
    (j : Nat) (cl : Cell) (hj : b.cells[j]? = some cl) :
    Available T st ids m.store j cl := by
  obtain ⟨law, held, _, sep, accesses⟩ := avail.targets cl (List.mem_of_getElem? hj)
  refine ⟨law, held, ?_, sep, ?_, avail.entries cl (List.mem_of_getElem? hj)⟩
  · let a : Access := {kind := .write, place := st.reached cl.cell}
    have ha : a ∈ cl.reductionAccesses st.reach := by
      cases hf : cl.family <;> simp [Cell.reductionAccesses, hf, a, Strand.reached]
    exact accesses a ha
  · intro h hh
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
    obtain ⟨child, key, u, _, _, _, _, copies⟩ := avail.children z hz
    exact (copies j cl hj).2.1

private theorem join (avail : JoinAvailable c env T m y st b ids) :
    ∃ raw t, stepStrand c env m y = .next raw [] ∧
      JoinReduced T m y st b ids (commit raw []) t ∧
      ∀ p : Place, (∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) →
        (∀ cl ∈ b.cells, (st.reached cl.cell).covers p = false) →
        m.store.observe p = raw.store.observe p := by
  have done : Complete m ids := by
    intro z hz
    obtain ⟨child, key, u, completed, result, _, pos, _⟩ := avail.children z hz
    exact ⟨child, pos.strand, completed, result⟩
  let start := m.emit y (ids.map EvKind.join)
  have initial := emit m y (ids.map EvKind.join)
  have store : start.store = m.store := initial.2
  obtain ⟨n, steps, stable, ends, frame, shapes⟩ :=
    suffix (T := T) start y st ids 0 b.cells avail.apart (by
      intro j cl hj
      rw [store, Nat.zero_add]
      exact inputs avail j cl hj)
  have kept := initial.1.trans stable
  have strands (z : StrandId) : n.strand? z = m.strand? z := by
    rw [Machine.strand?, kept.strands]
    rfl
  have results : joinResults n y st.reach ids = .ok n := by
    apply noResults
    intro z hz
    rw [strands]
    exact done z hz
  let acts := actsOf ids
  let events := acts.flatMap (activationEnd n)
  let before : Machine P := (n.emit y events).dropActivations acts
  let t := Strand.goto { st with mode := .run, steps := st.steps + 1 } b.next
  have finalFields := kept.trans (emit n y events).1
  have afterEvents : (n.emit y events).store = n.store := (emit n y events).2
  obtain ⟨fs, stack⟩ := avail.frame
  have resumed : t.id = y ∧ t.completed = false ∧
      ∃ f fs, t.frames = f :: fs ∧ f.point = b.next := by
    simp [t, Strand.goto, stack, avail.id, avail.running]
  refine ⟨before.setStrand t, t, ?_, ?_, ?_⟩
  · simp only [stepStrand, avail.live, avail.current, avail.running, avail.resources,
      Bool.false_eq_true, ite_false, avail.pending, avail.waiting, ready done]
    simp only [Strand.reach] at steps results ⊢
    unfold actsOf at steps
    unfold start at steps
    rw [steps]
    simp only [results, t, avail.pending, avail.running]
    all_goals rfl
  · have current : before.strand? y = some st := by
      change ((n.emit y events).strands.find? (·.id == y)) = some st
      rw [finalFields.strands]
      exact avail.current
    refine ⟨lookupSet current resumed.1, rfl, resumed.1, resumed.2.1, resumed.2.2,
      finalFields.ended.trans avail.live, finalFields.members, ?_, ?_, ?_, ?_, ?_⟩
    · intro o
      change (n.emit y events).counts o = m.counts o
      rw [Machine.counts, finalFields.origins]
      rfl
    · intro a
      change a ∈ (acts.foldl Store.dropActivation (n.emit y events).store).acts ↔ _
      rw [afterEvents, dropActs, kept.acts]
      rfl
    · intro z hz name
      change (acts.foldl Store.dropActivation (n.emit y events).store).root? (.binding (z, 0) name) = none
      rw [afterEvents]
      exact dropChild n.store hz name
    · intro p outside apart
      have h := frame p apart
      rw [store] at h
      change PlaceAgrees m.store (acts.foldl Store.dropActivation (n.emit y events).store) p
      rw [afterEvents]
      exact compose h.1 (dropApart n.store ids p outside)
    · intro j cl hj
      have e := ends j cl hj
      rw [store, Nat.zero_add] at e
      have sep := (avail.targets cl (List.mem_of_getElem? hj)).2.2.2.1
      have h := dropApart n.store ids (st.reached cl.cell) sep
      exact fun last chain => by
        change (acts.foldl Store.dropActivation (n.emit y events).store).get? (st.reached cl.cell) = last
        rw [afterEvents]
        exact (readEq h).symm.trans (e last chain)
  · intro p outside uncovered
    have h := shapes p uncovered
    rw [store] at h
    change m.store.observe p =
      (acts.foldl Store.dropActivation (n.emit y events).store).observe p
    rw [afterEvents]
    exact h.trans (PlaceFrame.agrees_observe (dropApart n.store ids p outside))

/-- The join writes only the targets and ends only the children's first
activations, so it keeps the observation of every other path no target
covers, an enclosing record included. -/
theorem observes (avail : JoinAvailable c env T m y st b ids) {next : Machine P}
    (step : stepBy c env m y = some next) (p : Place)
    (outside : ∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name)
    (uncovered : ∀ cl ∈ b.cells, (st.reached cl.cell).covers p = false) :
    m.store.observe p = next.store.observe p := by
  obtain ⟨raw, t, eq, _, shapes⟩ := join avail
  simp only [stepBy, eq] at step
  split at step
  · cases step
    exact shapes p outside uncovered
  · cases step

end JoinReduce

theorem memberJoinReduce : MemberJoinReduce := by
  intro C P inst c env T m y st b ids avail
  obtain ⟨raw, t, eq, reduced, _⟩ := JoinReduce.join avail
  exact ⟨raw, t, eq, reduced⟩

end Kernel
