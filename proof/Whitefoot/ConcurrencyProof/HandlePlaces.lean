import Whitefoot.ConcurrencyProof.HandleWitness
import Whitefoot.ConcurrencyProof.MemberHandles
import Whitefoot.ConcurrencyProof.ObjectRoots
import Whitefoot.ConcurrencyProof.RaceFree
import Whitefoot.ConcurrencyProof.StorePut

/-! # The places that hold a handle, and the creation of an object (#1931)

`HoldersKeepOrder` speaks of the exact place that holds a handle, while a row
reads any place above it. `handle_place` finds the one below the other. A
holder counts, so an object without a handle has none (`no_holder`).

The rest is about where an event of a trace came from: the start, whose events
come before every later one (`start_first`), or the step that made it
(`locate`); the record a creation leaves (`created`), and the event right
after a creation, which every later order out of the creation passes
(`before_from_creation`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace HandlePlaces

/-! ## A handle inside a value -/

mutual
theorem owned_path {o : ObjId} : ∀ v : Owned, o ∈ v.handles → ∃ path, v.at? path = some (.handle o)
  | .handle _, h => ⟨[], by rw [List.mem_singleton.mp h]; rfl⟩
  | .agg _ _ ps, h => by
    obtain ⟨i, w, part, path, found⟩ := parts_path ps h
    exact ⟨i :: path, by simp only [Owned.at?, part]; exact found⟩
  | .keyed s, h => by
    obtain ⟨i, w, part, path, found⟩ := sparse_path s h
    exact ⟨i :: path, by simp only [Owned.at?, part]; exact found⟩
  | .int _ _ _, h => by simp [Owned.handles] at h
  | .float _ _, h => by simp [Owned.handles] at h
  | .unit, h => by simp [Owned.handles] at h

theorem parts_path {o : ObjId} : ∀ ps : Parts, o ∈ ps.handles →
    ∃ i w, ps.get? i = some (some w) ∧ ∃ path, w.at? path = some (.handle o)
  | .nil, h => by simp [Parts.handles] at h
  | .vacant r, h => by
    obtain ⟨i, w, part, rest⟩ := parts_path r h
    exact ⟨i + 1, w, part, rest⟩
  | .full v r, h => by
    rcases List.mem_append.mp h with h | h
    · exact ⟨0, v, rfl, owned_path v h⟩
    · obtain ⟨i, w, part, rest⟩ := parts_path r h
      exact ⟨i + 1, w, part, rest⟩

theorem sparse_path {o : ObjId} : ∀ s : Sparse, o ∈ s.handles →
    ∃ i w, s.get i = some w ∧ ∃ path, w.at? path = some (.handle o)
  | .nil, h => by simp [Sparse.handles] at h
  | .cell k ps tail, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, w, part, path, found⟩ := parts_path ps h
      refine ⟨k, .agg false 1 ps, ?_, i :: path, by simp only [Owned.at?, part]; exact found⟩
      have here : (Sparse.cell k ps tail).find? k = some ps := by simp [Sparse.find?]
      unfold Sparse.get
      rw [here]
      cases ps with
      | nil => cases part
      | vacant _ => rfl
      | full _ _ => rfl
    · obtain ⟨i, w, part, rest⟩ := sparse_path tail h
      refine ⟨i + (k + 1), w, ?_, rest⟩
      have here : (Sparse.cell k ps tail).find? (i + (k + 1)) = tail.find? i := by
        simp only [Sparse.find?]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
      unfold Sparse.get at part ⊢
      rw [here]
      exact part
end

section
variable {P : Type} {m n : Machine P} {p : Place} {o : ObjId} {h : Held}

/-- A place whose value holds a handle of `o` covers one that is the handle. -/
theorem handle_place (get : m.store.get? p = some h) (has : o ∈ h.handleList) :
    ∃ q, p.covers q = true ∧ m.heldAt o (.place q) = true := by
  cases h with
  | owned v =>
    obtain ⟨d, found⟩ := owned_path v has
    refine ⟨⟨p.root, p.path ++ d⟩, by simp [Place.covers, List.isPrefixOf_iff_prefix], ?_⟩
    refine decide_eq_true ?_
    rw [StorePut.get?_append, get]
    cases d with
    | nil =>
      obtain rfl : v = .handle o := by simpa [Owned.at?] using found
      rfl
    | cons i d =>
      show (v.at? (i :: d)).map Held.owned = _
      rw [found]
      rfl
  | ref _ _ => exact absurd has List.not_mem_nil
  | range _ _ _ => exact absurd has List.not_mem_nil

/-- A holder of a machine that runs counts. -/
theorem held_pos {x : HandleHolder} (runs : m.ended = none) (held : m.heldAt o x = true) :
    0 < handlesHeld m o := by
  unfold handlesHeld
  cases x with
  | place p =>
    have value : m.store.get? p = some (.owned (.handle o)) := of_decide_eq_true held
    obtain ⟨w, stored, has⟩ := Store.handleAtRoot value
      (show o ∈ Held.handleList (.owned (.handle o)) from List.mem_singleton.mpr rfl)
    have count : 0 < (m.store.roots.flatMap fun r => r.2.handleList).count o :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(p.root, w), stored, has⟩)
    omega
  | result s =>
    simp only [Machine.heldAt, Bool.and_eq_true] at held
    obtain ⟨later, held⟩ := held
    cases look : m.strand? s with
    | none => simp [look] at held
    | some st =>
      simp only [look, Option.any_some] at held
      cases res : st.result with
      | none => simp [res] at held
      | some v =>
        have has : o ∈ v.handleList := by simpa [res] using held
        have id : st.id = s := StepWalk.found_id look
        have mem : st ∈ m.strands.filter fun st => m.joinsLater st.id :=
          List.mem_filter.mpr ⟨List.mem_of_find?_eq_some look, by rw [id]; exact later⟩
        have count : 0 < ((m.strands.filter fun st => m.joinsLater st.id).flatMap fun st =>
            st.result.toList.flatMap Held.handleList).count o :=
          List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨st, mem, by
            rw [res]
            exact List.mem_flatMap.mpr ⟨v, List.mem_singleton.mpr rfl, has⟩⟩)
        omega
  | statement s =>
    simp only [Machine.heldAt] at held
    cases look : m.strand? s with
    | none => simp [look] at held
    | some st =>
      simp only [look, Option.any_some] at held
      have := List.length_pos_of_mem (List.mem_filter.mpr
        ⟨List.mem_of_find?_eq_some look, held⟩ :
          st ∈ m.strands.filter fun st => st.holding.contains o || st.mode.begun o)
      omega
  | status => simp [Machine.heldAt, runs] at held

/-- No holder has a handle of a live object whose count is zero. -/
theorem no_holder {ob : Obj} (counted : HandlesCountedIn m) (runs : m.ended = none)
    (found : m.obj? o = some ob) (live : ob.live = true) (zero : ob.handles = 0) (x : HandleHolder) :
    m.heldAt o x = false := by
  cases held : m.heldAt o x with
  | false => rfl
  | true =>
    have := held_pos runs held
    have := counted o ob found live
    omega

end

/-! ## Uses -/

theorem use_of_object {k : EvKind} {o : ObjId} (h : k.usesObject o = true) : k.isUse = true := by
  cases k <;> first
    | rfl
    | (simp [EvKind.usesObject, EvKind.objectUse] at h)

/-! ## The event right after a creation -/

section
variable {t : Array Event} {i j : Nat} {a b e : Event} {o : ObjId}

/-- A direct order out of a creation holds of each other event of its strand
too. -/
theorem direct_from_creation (made : a.kind = .create o) (same : a.strand = e.strand)
    (h : directE a b = true) : directE e b = true := by
  obtain ⟨s, ak, ao, ah⟩ := a
  obtain ⟨s', bk, bo, bh⟩ := b
  simp only at made same
  subst made same
  cases bk <;> simp_all [directE, Event.shared]
  all_goals
    rcases h with h | h <;> simp [h]

/-- What a creation happens before is the next event, of the same strand, or
comes after that one too. -/
theorem before_from_creation (hi : t[i]? = some a) (next : t[i + 1]? = some e) (made : a.kind = .create o)
    (same : a.strand = e.strand) (h : HappensBefore t i j) : j = i + 1 ∨ HappensBefore t (i + 1) j := by
  have g := (hb_iff_transGen t i j).mp h
  clear h
  induction g with
  | @single b hd =>
    by_cases eq : b = i + 1
    · exact .inl eq
    · have lt := direct_lt hd
      have hb : t[b]? = some t[b] := Array.getElem?_eq_getElem lt.2
      refine .inr ((hb_iff_transGen t _ _).mpr (.single ?_))
      refine (direct_eq_directE next hb (by omega)).trans ?_
      exact direct_from_creation made same ((direct_eq_directE hi hb lt.1).symm.trans hd)
  | tail _ hd ih =>
    rcases ih with rfl | ih
    · exact .inr ((hb_iff_transGen t _ _).mpr (.single hd))
    · exact .inr ((hb_iff_transGen t _ _).mpr (.tail ((hb_iff_transGen t _ _).mp ih) hd))

/-- A handle's end happens before the object's end of life after it. -/
theorem end_before_life {r : Bool} (hi : t[i]? = some a) (hj : t[j]? = some b) (lt : i < j)
    (ends : a.kind = .handleEnd o) (life : b.kind = .endOfLife o r) : HappensBefore t i j :=
  (hb_iff_transGen t i j).mpr (.single ((direct_eq_directE hi hj lt).trans (by
    simp [directE, ends, life])))

end

/-! ## Where an event came from -/

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {m m' m₀ m₁ u : Machine P} {src : StepSource} {i j : Nat} {e : Event} {o : ObjId}

/-- Every event of a reached machine that is not the start's was made by one
step of its execution. -/
theorem locate (reach : Reaches c env (Machine.start c) m) :
    ∀ i e, (Machine.start c : Machine P).trace.size ≤ i → m.trace[i]? = some e →
      ∃ m₀ m₁ s, StepOn c env m m₀ m₁ s ∧ m₀.trace.size ≤ i ∧ m₁.trace[i]? = some e := by
  refine reaches_invariant (fun x : Machine P => ∀ i e, (Machine.start c : Machine P).trace.size ≤ i →
    x.trace[i]? = some e →
      ∃ m₀ m₁ s, StepOn c env x m₀ m₁ s ∧ m₀.trace.size ≤ i ∧ m₁.trace[i]? = some e) ?_ ?_ reach
  · intro i e first h
    exact absurd (StrandTrace.inside h) (Nat.not_lt.mpr first)
  · intro a b src before ih step i e first h
    by_cases old : i < a.trace.size
    · have pre := prefix_of_reaches before (.step _ _ _ _ step (.refl _))
      obtain ⟨m₀, m₁, s, on, low, there⟩ := ih i e first ((getElem?_of_prefix pre old).symm.trans h)
      exact ⟨m₀, m₁, s, HandleOrder.StepOn.next on step, low, there⟩
    · exact ⟨a, b, src, ⟨before, step, .refl _⟩, Nat.le_of_not_lt old, h⟩

/-! ### The events of the start -/

theorem start_pre (reach : Reaches c env (Machine.start c) m) :
    (Machine.start c : Machine P).trace.toList <+: m.trace.toList :=
  prefix_of_reaches (.refl _) reach

theorem start_size (reach : Reaches c env (Machine.start c) m) :
    (Machine.start c : Machine P).trace.size ≤ m.trace.size := by
  simpa using (start_pre reach).length_le

theorem at_start (reach : Reaches c env (Machine.start c) m) (less : i < (Machine.start c : Machine P).trace.size)
    (hi : m.trace[i]? = some e) : (Machine.start c : Machine P).trace[i]? = some e :=
  (getElem?_of_prefix (start_pre reach) less).symm.trans hi

theorem start_mem (reach : Reaches c env (Machine.start c) m) (less : i < (Machine.start c : Machine P).trace.size)
    (hi : m.trace[i]? = some e) : e ∈ (Machine.start c : Machine P).trace.toList :=
  List.mem_of_getElem? (Array.getElem?_toList.trans (at_start reach less hi))

/-- An event of a kind the start has none of comes after the start's. -/
theorem of_step (reach : Reaches c env (Machine.start c) m) (hi : m.trace[i]? = some e)
    (no : ∀ d ∈ (Machine.start c : Machine P).trace.toList, d.kind ≠ e.kind) :
    (Machine.start c : Machine P).trace.size ≤ i :=
  Nat.le_of_not_lt fun less => no e (start_mem reach less hi) rfl

/-- An object an event of the start names has a record there. -/
theorem start_names {g : Bool} (mem : e ∈ (Machine.start c : Machine P).trace.toList)
    (named : e.kind.objectUse = some (o, g)) : (Machine.start c : Machine P).obj? o ≠ none := by
  obtain ⟨_, _, _, ⟨n, x, get, kind | kind⟩ | ⟨_, _, _, _, _, kind⟩⟩ := Machine.start_event mem
  · rw [kind] at named
    cases named
    rw [Machine.start_obj?_of_get get]
    simp
  · rw [kind] at named
    cases named
    rw [Machine.start_obj?_of_get get]
    simp
  · rw [kind] at named
    cases named

/-- An object the start creates has a record there. -/
theorem start_there (mem : e ∈ (Machine.start c : Machine P).trace.toList) (made : e.kind = .create o) :
    (Machine.start c : Machine P).obj? o ≠ none :=
  start_names (g := false) mem (by rw [made]; rfl)

theorem bind_not_create {act : ActId} {args : List (String × Held)} {k : EvKind}
    (mem : k ∈ bindEvents act args) : k ≠ .create o := by
  obtain ⟨_, _, hk⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hk
  intro eq
  cases eq

/-- No event of the start that names an object comes before a creation of it. -/
theorem startEvents_creates (s : EntryStart) :
    (startEvents s).Pairwise fun a b => ∀ o g, a.objectUse = some (o, g) → b ≠ .create o := by
  have own {n k : Nat} {o : ObjId} {g : Bool} {a : EvKind}
      (h : a ∈ EvKind.create ([], k) :: List.replicate n (.share ([], k)))
      (named : a.objectUse = some (o, g)) : o = ([], k) := by
    rcases List.mem_cons.mp h with h | h
    · rw [h] at named
      cases named
      rfl
    · rw [List.eq_of_mem_replicate h] at named
      cases named
      rfl
  have keys : s.objects.zipIdx.Pairwise fun a b => a.2 ≠ b.2 := by
    have nd : (s.objects.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    exact List.pairwise_map.mp nd
  refine List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr ⟨fun _ _ => ?_, keys.imp ?_⟩, ?_, ?_⟩
  · refine List.pairwise_cons.mpr ⟨fun _ hb _ _ _ eq => ?_, List.pairwise_replicate.mpr (.inr fun _ _ _ eq => ?_)⟩
    · cases (List.eq_of_mem_replicate hb).symm.trans eq
    · cases eq
  · intro x y ne a ha b hb o g named made
    have again : b.objectUse = some (o, false) := congrArg EvKind.objectUse made
    exact ne (Prod.mk.inj ((own ha named).symm.trans (own hb again))).2
  · exact List.pairwise_iff_getElem.mpr fun _ _ _ hj _ _ _ _ => bind_not_create (List.getElem_mem hj)
  · exact fun _ _ _ hb _ _ _ => bind_not_create hb

/-- The start creates an object before each of its other events that names it,
and once. -/
theorem start_creates_first {e' : Event} {g : Bool} (lt : i < j)
    (hi : (Machine.start c : Machine P).trace[i]? = some e)
    (hj : (Machine.start c : Machine P).trace[j]? = some e') (named : e.kind.objectUse = some (o, g))
    (made : e'.kind = .create o) : False := by
  have tr : (Machine.start c : Machine P).trace.toList =
      (startEvents (Code.entryStart c)).map fun k => ({ strand := [], kind := k, origin := [] } : Event) := rfl
  rw [← Array.getElem?_toList, tr, List.getElem?_map] at hi hj
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hj
  obtain ⟨la, ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lb, eb⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.pairwise_iff_getElem.mp (startEvents_creates (Code.entryStart c)) i j la lb lt o g
    ((congrArg EvKind.objectUse ea).trans named) (eb.trans made)

/-- The start creates an object once. -/
theorem start_creates_once {e' : Event} (lt : i < j) (hi : (Machine.start c : Machine P).trace[i]? = some e)
    (hj : (Machine.start c : Machine P).trace[j]? = some e') (made : e.kind = .create o)
    (again : e'.kind = .create o) : False :=
  start_creates_first (g := false) lt hi hj (by rw [made]; rfl) again

/-- Each event of the start happens before every later one: the start's are the
root context's, and every other strand is started after them. -/
theorem start_first (reach : Reaches c env (Machine.start c) m)
    (less : i < (Machine.start c : Machine P).trace.size) (hi : m.trace[i]? = some e) (size : Nat) :
    ∀ (j : Nat) (e' : Event), e'.strand.length ≤ size → (Machine.start c : Machine P).trace.size ≤ j →
      m.trace[j]? = some e' → HappensBefore m.trace i j := by
  have root : e.strand = [] := (Machine.start_event (start_mem reach less hi)).1
  have log := StrandTrace.logged reach
  induction size with
  | zero =>
    intro j e' short low hj
    have nil : e'.strand = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp short)
    exact StrandOrder.same_hb (Nat.lt_of_lt_of_le less low) hi hj (root.trans nil.symm)
  | succ size ih =>
    intro j e' short low hj
    by_cases nil : e'.strand = []
    · exact StrandOrder.same_hb (Nat.lt_of_lt_of_le less low) hi hj (root.trans nil.symm)
    · obtain ⟨st, look⟩ := log.known j e' hj
      obtain ⟨k, d, b⟩ := log.begun _ st look nil
      obtain ⟨q, id⟩ := b.child
      have own := log.homes k d b.here fun v h => by
        rw [b.kind] at h
        cases h
      have shorter : d.strand.length < e'.strand.length := by
        have := own.under.length_le
        have := congrArg List.length id
        simp at this
        omega
      have later : (Machine.start c : Machine P).trace.size ≤ k := of_step reach b.here fun _ mem eq => by
        rw [b.kind] at eq
        obtain ⟨_, _, _, ⟨_, _, _, kind | kind⟩ | ⟨_, _, _, _, _, kind⟩⟩ := Machine.start_event mem <;>
          cases kind.symm.trans eq
      exact StrandOrder.hb_trans (ih k d (by omega) later b.here)
        (StrandOrder.start_hb (b.later j e' hj rfl) b.here hj b.kind rfl)

/-! ### Steps and objects -/

/-- The premises of a step hold of each earlier step of the execution. -/
theorem _root_.Kernel.HandleOrder.Turn.earlier (t : HandleOrder.Turn c env J V den m m' src)
    {s : StepSource} (on : StepOn c env m m₀ m₁ s) : HandleOrder.Turn c env J V den m₀ m₁ s where
  sound := t.sound
  permitted := t.permitted
  values := t.values
  reach := on.before
  step := on.step
  faithful := MemberRestriction.faithful ⟨on.before.tail on.step, on.after⟩ t.before
  free := fun race => t.free (race_of_prefix race (prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)))
  order := handlesInOrder_of_reaches on.before (.step _ _ _ _ on.step on.after) t.order

/-- An object with a record keeps one. -/
theorem stays (start : Reaches c env (Machine.start c) u) (path : Reaches c env u m)
    (there : u.obj? o ≠ none) : m.obj? o ≠ none := by
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have ok := (ObjectPlaces.reachedFacts law start).2 o (.frozen o) (Or.inl rfl)
  exact (ObjectPlaces.life_ne m o).mp
    ((ObjectPlaces.along law ok path).2.2.1 ((ObjectPlaces.life_ne u o).mpr there))

/-- An object with a record has its creation in the trace. -/
theorem creation_of (reach : Reaches c env (Machine.start c) m) (there : m.obj? o ≠ none) :
    ∃ (i : Nat) (e : Event), m.trace[i]? = some e ∧ e.kind = .create o := by
  have ok := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) reach).2 o (.frozen o) (Or.inl rfl)
  obtain ⟨e, mem, kind, _⟩ := ok.creation ((ObjectPlaces.life_ne m o).mpr there)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  exact ⟨i, e, by rw [← Array.getElem?_toList]; exact hi, kind⟩

end

end HandlePlaces
end Kernel
