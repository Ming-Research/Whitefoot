import Whitefoot.OwnProofs.Interface
import Whitefoot.Concurrency

/-!
# Release and handle counts (part L4, block H)

A creation, a handle end and a free have separate effects on the trace.
The balance below counts what the object table says is outstanding. Relating
that number to values in the store is a separate obligation.
-/

namespace Kernel

/-- Clause 3 of `ReleasedExactlyOnce`, on the list of events. -/
def FreesFollowConsumes (t : List Event) : Prop :=
  ∀ (i n : Nat) (e : Event), t[i]? = some e → e.kind = .free n →
    ∃ (d : Event) (a : Access), 0 < i ∧ t[i - 1]? = some d ∧ d.strand = e.strand ∧
      d.kind = .access a ∧ a.kind = .consume

/-- Outstanding handles, including zero for an identity never created. -/
def Machine.outstanding {P : Type} (m : Machine P) (o : ObjId) : Nat :=
  ((m.obj? o).map Obj.handles).getD 0

/-- A trace accounts for each handle, even between the last end and the
object's end of life. -/
def ReleaseTrace {P : Type} (m : Machine P) : Prop :=
  m.record = true ∧
  (∀ o, handlesEnded m.trace o + m.outstanding o = handlesGiven m.trace o) ∧
  FreesFollowConsumes m.trace.toList

namespace ReleaseTrace

variable {P : Type} {m m' : Machine P}

private theorem append_frees {xs ys : List Event} (hx : FreesFollowConsumes xs)
    (hy : FreesFollowConsumes ys) : FreesFollowConsumes (xs ++ ys) := by
  intro i n e h he
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h
    obtain ⟨d, a, hp, hd, hs⟩ := hx _ _ _ h he
    exact ⟨d, a, hp, by rw [List.getElem?_append_left (by omega), hd], hs⟩
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨d, a, hp, hd, hs⟩ := hy _ _ _ h he
    refine ⟨d, a, by omega, ?_, hs⟩
    rw [List.getElem?_append_right (by omega), show i - 1 - xs.length = i - xs.length - 1 by omega, hd]

private theorem no_free {xs : List Event} (h : ∀ e ∈ xs, ∀ n, e.kind ≠ .free n) :
    FreesFollowConsumes xs := by
  intro i n e he hf
  exact (h e (List.mem_of_getElem? he) n hf).elim

/-- Events other than issuance, handle ends and frees. -/
private def quiet : EvKind → Prop
  | .access _ | .refBind .. | .scopeEnd _ | .ended | .endOfLife .. => True
  | _ => False

private theorem emit_quiet (hm : ReleaseTrace m) (s : StrandId) (ks : List EvKind)
    (hk : ∀ k ∈ ks, quiet k) : ReleaseTrace (m.emit s ks) := by
  let es := ks.map fun k => (⟨s, k, m.originOf s⟩ : Event)
  have he : ∀ e ∈ es, quiet e.kind := by
    intro e h
    obtain ⟨k, hmem, rfl⟩ := List.mem_map.mp h
    exact hk k hmem
  have hrec := hm.1
  unfold Machine.emit
  rw [if_pos hrec]
  refine ⟨hrec, fun o => ?_, ?_⟩
  · have drop : ∀ (p : Event → Bool), (∀ e, quiet e.kind → p e = false) →
        (m.trace.toList ++ es).filter p = m.trace.toList.filter p := by
      intro p hp
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun e hem => by simp [hp e (he e hem)]),
        List.append_nil]
    have h := hm.2.1 o
    unfold handlesEnded handlesGiven at h ⊢
    simp only [Array.toList_append, List.toList_toArray]
    rw [drop _ (by rintro ⟨_, k, _⟩ hq; cases k <;> first | rfl | exact False.elim hq),
        drop _ (by rintro ⟨_, k, _⟩ hq; cases k <;> first | rfl | exact False.elim hq)]
    exact h
  · simp only [Array.toList_append, List.toList_toArray]
    apply append_frees hm.2.2
    apply no_free
    intro e h n hf
    have hq := he e h
    rw [hf] at hq
    exact hq

private theorem emit_rows (hm : ReleaseTrace m) (s : StrandId) (es : List RowEvent) :
    ReleaseTrace (m.emit s (es.map RowEvent.toEvKind)) := by
  apply emit_quiet hm
  intro k hk
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
  cases e <;> trivial

private theorem lookup_set (xs : List (ObjId × Obj)) (o q : ObjId) (v : Obj) :
    ((xs.map fun (i, x) => if i == o then (i, v) else (i, x)).find? (·.1 == q)).map (·.2) =
      ((xs.find? (·.1 == q)).map (·.2)).map (fun x => if q = o then v else x) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨i, x⟩ := pair
    by_cases h : i = q
    · subst i
      by_cases he : q = o <;> simp [he]
    · by_cases he : i = o
      · subst i
        simp [h, ih]
      · simp [h, he, ih]

private theorem outstanding_set {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob)
    (v : Obj) (q : ObjId) :
    (m.setObj o v).outstanding q = if q = o then v.handles else m.outstanding q := by
  have h : (m.setObj o v).obj? q = (m.obj? q).map (fun x => if q = o then v else x) :=
    lookup_set m.objects o q v
  unfold Machine.outstanding
  rw [h]
  by_cases he : q = o
  · subst q
    simp [ho]
  · simp [he]

private theorem set_same (hm : ReleaseTrace m) {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob)
    (v : Obj) (hv : v.handles = ob.handles) : ReleaseTrace (m.setObj o v) := by
  refine ⟨hm.1, fun q => ?_, hm.2.2⟩
  rw [outstanding_set ho]
  split
  · subst q
    have h := hm.2.1 o
    simp only [Machine.outstanding, ho, Option.map_some, Option.getD_some] at h
    rw [hv]
    exact h
  · exact hm.2.1 q

/-- Every object already in the table predates the next creation. -/
private def bounded (m : Machine P) : Prop :=
  ∀ o ob, (o, ob) ∈ m.objects → o.2 < (m.counts o.1).creations

private theorem note_claims (as : List Access) (hm : ReleaseTrace m) (hb : bounded m) :
    ReleaseTrace (m.noteClaims as) ∧ bounded (m.noteClaims as) := by
  induction as generalizing m with
  | nil => exact ⟨hm, hb⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    · split <;> (try split) <;> first | exact hm | exact set_same hm (by assumption) _ rfl
    · split <;> (try split) <;> try exact hb
      intro o ob h
      obtain ⟨⟨q, v⟩, hq, he⟩ := List.mem_map.mp h
      split at he <;> cases he <;> exact hb _ _ hq

private theorem lookup_new (xs : List (ObjId × Obj)) (o q : ObjId) (v : Obj)
    (hf : ∀ ob, (o, ob) ∉ xs) :
    ((xs ++ [(o, v)]).find? (·.1 == q)).map (·.2) =
      if q = o then some v else (xs.find? (·.1 == q)).map (·.2) := by
  induction xs with
  | nil =>
    by_cases h : q = o
    · simp [h]
    · simp [h, Ne.symm h]
  | cons pair xs ih =>
    obtain ⟨i, x⟩ := pair
    have hne : i ≠ o := by intro h; subst i; exact hf x (by simp)
    have ht := ih (fun ob h => hf ob (List.mem_cons_of_mem _ h))
    by_cases h : i = q
    · subst i
      simp [hne]
    · simp [h, ht]

end ReleaseTrace
end Kernel
