module

public import Whitefoot.ConcurrencyProof.HandlePlaces
public import Whitefoot.ConcurrencyProof.HandleWitness
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.ReplayMatch
public import Whitefoot.ConcurrencyProof.StepHistory
public import Whitefoot.Reachability
public import Whitefoot.ConcurrencyProof.StepUses

/-!
# The orders on handles, frozen values and words (#1931)

Proves `HandlesOrdered` and `FrozenWordsOrdered`, each as `x_of (h₁ : S₁) … :
X` with `X` open in `open/` until its premises are proved.
`RaceFree.lean` names the premises each may take.

Each use of an object in a step has a source (`StepUses.Src`). A use of the
program reaches the object through a handle that the same step read or took,
or that the strand's atomic statement stands for. An object the start brings was
created before every later event (`start_first`). `HoldersKeepOrder` puts the
creation of any other before the use that put the handle there, and the step's
read or taking of it comes after that use (`HandleWitness.lean`). At the end
of an object's life no handle is left, so `HoldersKeepOrder` puts each use
before the end of a handle.

An access to a frozen value or a word is the write that creates it, a read or
claim of the program while the object lives, or the release after its end of
life (`Class`). `HandlesOrdered` orders the three kinds.
-/

@[expose] public section


namespace Kernel
namespace HandleOrder

open HandlePlaces StepUses StepHistory
open StrandTrace (inside mem_events)
open StrandOrder (hb_trans same_hb)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {m m' m₀ m₁ : Machine P} {src : StepSource} {i j k l N : Nat} {d e e' : Event} {a a' : Access}
  {p : Place} {o : ObjId}

/-- The statements the two orders rest on. -/
structure Premises : Prop where
  uses : StatementUsesOrdered
  moves : HandlesMove
  keeps : HoldersKeepOrder

/-! ## Uses and their objects -/

/-- An access uses the object whose frozen value or word it is under. -/
theorem access_uses (root : a.place.root = .frozen o ∨ a.place.root = .word o) :
    (EvKind.access a).usesObject o = true := by
  rcases root with r | r <;> simp [EvKind.usesObject, r]

theorem root_of_use (h : (EvKind.access a).usesObject o = true) :
    a.place.root = .frozen o ∨ a.place.root = .word o := by
  unfold EvKind.usesObject at h
  cases r : a.place.root <;> simp [r] at h
  · exact .inl (by rw [h])
  · exact .inr (by rw [h])

theorem object_root {x : ObjId} {kind : ObjKind} (h : kind.root x = .frozen o ∨ kind.root x = .word o) :
    x = o := by
  cases kind <;> simp [ObjKind.root] at h <;> exact h

theorem live_of_root {r : Root} (h : m.liveRoot o r = true) : m.liveAt o = true := by
  unfold Machine.liveRoot at h
  unfold Machine.liveAt
  cases found : m.obj? o with
  | none => simp [found] at h
  | some ob =>
    simp only [found, Option.any_some, Bool.and_eq_true] at h ⊢
    exact h.1.2

theorem there_of_live (h : m.liveAt o = true) : ∃ ob, m.obj? o = some ob ∧ ob.live = true := by
  unfold Machine.liveAt at h
  cases found : m.obj? o with
  | none => simp [found] at h
  | some ob => exact ⟨ob, rfl, by simpa [found] using h⟩

theorem live_of_there {ob : Obj} (found : m.obj? o = some ob) (live : ob.live = true) :
    m.liveAt o = true := by simp [Machine.liveAt, found, live]

/-- An event of a step has an index, no older than the step. -/
theorem step_index (mem : e ∈ stepEvents m m') : ∃ i, m.trace.size ≤ i ∧ m'.trace[i]? = some e := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  unfold stepEvents at hi
  rw [List.getElem?_drop, Array.getElem?_toList] at hi
  exact ⟨m.trace.size + i, Nat.le_add_right _ _, hi⟩

/-- An object that had a record before a step and lives after it lived before
it. -/
theorem live_before (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (live : m'.liveAt o = true) (there : m.obj? o ≠ none) : m.liveAt o = true := by
  cases found : m.obj? o with
  | none => exact absurd found there
  | some ob =>
    cases lives : ob.live with
    | true => exact live_of_there found lives
    | false =>
      obtain ⟨ob', later, dead⟩ := OtherStep.deadStays_step reach step o ob found lives
      obtain ⟨ob'', later', alive⟩ := there_of_live live
      cases Option.some.inj (later.symm.trans later')
      rw [dead] at alive
      cases alive

/-! ## Where a use comes from -/

/-- The source of an event of a step that uses an object. -/
theorem origin (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e) (uses : e.kind.usesObject o = true) :
    ∃ s x before, src = .strand s ∧ m.strand? s = some x ∧
      At c m x (fun o => FirstHandle m' o) before e.kind ∧
      (∀ k ∈ before, ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < j ∧ m'.trace[l]? = some d ∧
        d.kind = k) ∧
      (∀ (l : Nat) (d : Event), m.trace.size ≤ l → l < j → m'.trace[l]? = some d → d.kind ∈ before) ∧
      ∀ pre k, before = pre ++ [k] → ∃ (l : Nat) (d : Event), j = l + 1 ∧ m.trace.size ≤ l ∧
        m'.trace[l]? = some d ∧ d.kind = k := by
  rcases sources reach step with ⟨s, x, eq, look, path⟩ | ⟨_, _, es, tr, each⟩
  · obtain ⟨before, here, rest⟩ := eventAt path low hj
    exact ⟨s, x, before, eq, look, here, rest⟩
  · have mem := mem_events low hj
    rw [StepCounts.stepEvents_append tr] at mem
    have := (each e mem).1 o
    rw [uses] at this
    cases this

theorem create_uses (o : ObjId) : (EvKind.create o).usesObject o = true := by
  simp [EvKind.usesObject, EvKind.objectUse]

theorem life_uses (o : ObjId) (b : Bool) : (EvKind.endOfLife o b).usesObject o = true := by
  simp [EvKind.usesObject, EvKind.objectUse]

/-- A step creates an object that has no record, and leaves it one handle, at a
place. -/
theorem create_born (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e) (made : e.kind = .create o) :
    m.obj? o = none ∧ FirstHandle m' o := by
  obtain ⟨_, _, _, _, _, here, _⟩ := origin (o := o) reach step low hj (by rw [made]; exact create_uses o)
  have from' := here.src
  rw [made] at from'
  cases from' with
  | idle h => exact absurd rfl (idle_not_create h o)
  | create fresh there => exact ⟨fresh, there⟩

/-- A step creates an object that has no record, and leaves it one. -/
theorem create_new (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e) (made : e.kind = .create o) :
    m.obj? o = none ∧ m'.obj? o ≠ none :=
  (create_born reach step low hj made).imp id FirstHandle.there

/-- A statement's completion makes, for each object it completes on in turn,
its completion and the end of its handle. -/
theorem complete_kinds {s : StrandId} : ∀ {os : List ObjId} {u v : Machine P} {ps : List Pending}, u.record = true →
    completeStatement u s os = .ok (v, ps) →
    ∃ es : List Event, v.trace.toList = u.trace.toList ++ es ∧ (∀ e ∈ es, e.strand = s) ∧
      es.map (·.kind) = os.flatMap fun o => [.atomicEnd o, .handleEnd o]
  | [], u, v, ps, _, ok => by
    cases ok
    exact ⟨[], by simp, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | o :: os, u, v, ps, recs, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i w qs first
    split at ok <;> try contradiction
    rename_i v' qs' rest
    cases ok
    have recs' : (u.emit s [.atomicEnd o]).record = true := (Machine.emit_record _ _ _).trans recs
    have one : w.record = true ∧ w.trace.toList = (u.emit s [.atomicEnd o]).trace.toList ++
        [{ strand := s, kind := .handleEnd o, origin := (u.emit s [.atomicEnd o]).originOf s }] := by
      generalize u.emit s [.atomicEnd o] = y at first recs'
      simp only [endHandle] at first
      repeat' split at first
      all_goals first
        | contradiction
        | (cases first
           exact ⟨(Machine.emit_record _ _ _).trans recs', PlaceFrame.emit_trace (Machine.setObj y o _) s [.handleEnd o] recs'⟩)
    obtain ⟨es, tr, strands, kinds⟩ := complete_kinds one.1 rest
    refine ⟨{ strand := s, kind := .atomicEnd o, origin := u.originOf s } ::
      { strand := s, kind := .handleEnd o, origin := (u.emit s [.atomicEnd o]).originOf s } :: es, ?_, ?_, ?_⟩
    · rw [tr, one.2, PlaceFrame.emit_trace u s _ recs]
      simp
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · exact strands e mem
    · simp only [List.map_cons, kinds, List.flatMap_cons, List.cons_append, List.nil_append]

/-- The events of a step that completes a statement: those of its row, none of
which completes one, then for each object the statement holds the completion
and the end of its handle. -/
theorem ending_step (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ k) (hk : m'.trace[k]? = some d) (kind : d.kind = .atomicEnd o) :
    ∃ (rows es : List Event) (os : List ObjId) (s : StrandId),
      m'.trace.toList = m.trace.toList ++ (rows ++ es) ∧ (∀ e ∈ rows, ∀ o', e.kind ≠ .atomicEnd o') ∧
      (∀ e ∈ es, e.strand = s) ∧ es.map (·.kind) = os.flatMap fun o => [.atomicEnd o, .handleEnd o] := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have uses : d.kind.usesObject o = true := by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse]
  obtain ⟨s, x, before, rfl, look, here, _⟩ := origin reach step low hk uses
  have from' := here.src
  rw [kind] at from' uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | @complete _ f callers store evs next held ran =>
    obtain ⟨b, es, control, eq⟩ :=
      ReplaySteps.rowNextOf (step : stepBy c env m s = some m') look ran.owes ran.mode ran.frames ran.row
    subst eq
    obtain ⟨rows, tr₀, kinds⟩ := row_lists recs x.id store evs (RowEvent.accesses evs)
    change (ReplaySteps.rowMachine m x.id store evs).trace.toList = _ at tr₀
    have recs₀ : (ReplaySteps.rowMachine m x.id store evs).record = true := by
      unfold ReplaySteps.rowMachine
      rw [Machine.noteClaims_record, Machine.emit_record]
      exact recs
    generalize ReplaySteps.rowMachine m x.id store evs = u at control tr₀ recs₀
    simp only [applyControl] at control
    split at control
    · rename_i v ps done
      cases control
      obtain ⟨es, tr, strands, kinds'⟩ := complete_kinds recs₀ done
      refine ⟨rows, es, x.holding, x.id, ?_, fun e mem o' eq => ?_, strands, kinds'⟩
      · show v.trace.toList = _
        rw [tr, tr₀, List.append_assoc]
      · have there : e.kind ∈ evs.map RowEvent.toEvKind := kinds ▸ List.mem_map_of_mem mem
        obtain ⟨ev, _, is⟩ := List.mem_map.mp there
        rw [eq] at is
        cases ev <;> cases is
    · cases control

/-- After a completion on one object a step only completes on others and ends
handles. -/
theorem ended_tail (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ k) (hk : m'.trace[k]? = some d) (kind : d.kind = .atomicEnd o) (less : k < j)
    (hj : m'.trace[j]? = some e) : (∃ o, e.kind = .atomicEnd o) ∨ ∃ o, e.kind = .handleEnd o := by
  obtain ⟨rows, es, os, s, tr, none, _, kinds⟩ := ending_step reach step low hk kind
  obtain ⟨q, rfl⟩ : ∃ q, k = m.trace.size + q := ⟨k - m.trace.size, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, j = m.trace.size + r := ⟨j - m.trace.size, by omega⟩
  rw [StrandTrace.at_append tr] at hk hj
  have past : rows.length ≤ q := Nat.le_of_not_lt fun lt => by
    rw [List.getElem?_append_left lt] at hk
    exact none d (List.mem_of_getElem? hk) o kind
  rw [List.getElem?_append_right (by omega)] at hj
  have mem : e.kind ∈ os.flatMap fun o => [EvKind.atomicEnd o, .handleEnd o] :=
    kinds ▸ List.mem_map_of_mem (List.mem_of_getElem? hj)
  obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp mem with eq | mem
  · exact .inl ⟨i, eq⟩
  · exact .inr ⟨i, List.mem_singleton.mp mem⟩

theorem end_after : ∀ (os : List ObjId) (q : Nat),
    (os.flatMap fun o => [EvKind.atomicEnd o, .handleEnd o])[q]? = some (.atomicEnd o) →
    (os.flatMap fun o => [EvKind.atomicEnd o, .handleEnd o])[q + 1]? = some (.handleEnd o)
  | [], q, h => by simp at h
  | i :: os, 0, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      Option.some.injEq, EvKind.atomicEnd.injEq] at h
    subst h
    rfl
  | i :: os, 1, h => by
    simp [List.flatMap_cons] at h
  | i :: os, q + 2, h => end_after os q h

/-- The end of a handle follows each completion of a statement on an
object. -/
theorem ended_next (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ k) (hk : m'.trace[k]? = some d) (kind : d.kind = .atomicEnd o) :
    ∃ w, m'.trace[k + 1]? = some w ∧ w.kind = .handleEnd o ∧ w.strand = d.strand := by
  obtain ⟨rows, es, os, s, tr, none, strands, kinds⟩ := ending_step reach step low hk kind
  obtain ⟨q, rfl⟩ : ∃ q, k = m.trace.size + q := ⟨k - m.trace.size, by omega⟩
  rw [Nat.add_assoc]
  rw [StrandTrace.at_append tr] at hk ⊢
  have past : rows.length ≤ q := Nat.le_of_not_lt fun lt => by
    rw [List.getElem?_append_left lt] at hk
    exact none d (List.mem_of_getElem? hk) o kind
  rw [List.getElem?_append_right past] at hk
  rw [List.getElem?_append_right (by omega), show q + 1 - rows.length = q - rows.length + 1 by omega]
  have at_ : (es.map (·.kind))[q - rows.length]? = some (.atomicEnd o) := by
    rw [List.getElem?_map, hk, Option.map_some, kind]
  rw [kinds] at at_
  have next := end_after os _ at_
  rw [← kinds, List.getElem?_map] at next
  obtain ⟨w, hw, is⟩ := Option.map_eq_some_iff.mp next
  exact ⟨w, hw, is, (strands w (List.mem_of_getElem? hw)).trans (strands d (List.mem_of_getElem? hk)).symm⟩

/-- No event of its step creates an object or completes a statement before a
creation, and a creation is a leading use. -/
theorem leading_create (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e) (made : e.kind = .create o) :
    LeadingUse m m' j := by
  obtain ⟨_, _, before, _, _, here, _, all, _⟩ :=
    origin (o := o) reach step low hj (by rw [made]; exact create_uses o)
  refine ⟨low, e, hj, by rw [made]; rfl, (fun _ eq => by rw [made] at eq; cases eq), ?_⟩
  intro l d low' less hd o'
  refine ⟨fun kind => ?_, fun kind => ?_⟩
  rotate_left
  · rcases ended_tail reach step low' hd kind less hj with ⟨_, is⟩ | ⟨_, is⟩ <;>
      · rw [made] at is
        cases is
  have mem := all l d low' less hd
  rw [kind] at mem
  have tidy := here.tidy
  rw [made] at tidy
  rcases tidy with idle | clean | ⟨_, _, _, _, _, eq⟩
  · exact idle_not_create idle o rfl
  · exact clean o' mem
  · cases eq

/-- A use is a leading one, or ends a handle, or completes a statement, or is
the event after the creation of its object. -/
theorem leading_cases (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e) (uses : e.kind.usesObject o = true) :
    LeadingUse m m' j ∨ e.kind = .handleEnd o ∨ e.kind = .atomicEnd o ∨
      ∃ l d, j = l + 1 ∧ m.trace.size ≤ l ∧ m'.trace[l]? = some d ∧ d.kind = .create o := by
  obtain ⟨_, _, before, _, _, here, _, all, last⟩ := origin (o := o) reach step low hj uses
  by_cases ends : ∃ o', e.kind = .handleEnd o'
  · obtain ⟨o', eq⟩ := ends
    rw [eq] at uses
    obtain rfl : o' = o := by simpa [EvKind.usesObject, EvKind.objectUse] using uses
    exact .inr (.inl eq)
  by_cases completes : ∃ o', e.kind = .atomicEnd o'
  · obtain ⟨o', eq⟩ := completes
    rw [eq] at uses
    obtain rfl : o' = o := by simpa [EvKind.usesObject, EvKind.objectUse] using uses
    exact .inr (.inr (.inl eq))
  · rcases here.tidy with idle | clean | ⟨o', kind, pre, eq, _, eq'⟩
    · rw [idle o] at uses
      cases uses
    · exact .inl ⟨low, e, hj, use_of_object uses, fun o' eq => ends ⟨o', eq⟩,
        fun l d low' less hd o' => ⟨fun kind => clean o' (kind ▸ all l d low' less hd),
          fun kind => (ended_tail reach step low' hd kind less hj).elim completes ends⟩⟩
    · rw [eq'] at uses
      obtain rfl : o' = o := object_root (root_of_use uses)
      obtain ⟨l, d, at_, low', hd, kind'⟩ := last pre _ eq
      exact .inr (.inr (.inr ⟨l, d, at_, low', hd, kind'⟩))

/-- A strand ends an object's life as a step it owes, while the object lives. -/
theorem life_new (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e) {b : Bool} (ends : e.kind = .endOfLife o b) :
    ∃ s x r rest ob, src = .strand s ∧ m.strand? s = some x ∧ x.pending = .endOfLife o r :: rest ∧
      m.obj? o = some ob ∧ ob.live = true := by
  have uses : e.kind.usesObject o = true := by rw [ends]; exact life_uses o b
  obtain ⟨s, x, before, eq, look, here, _⟩ := origin (o := o) reach step low hj uses
  have from' := here.src
  rw [ends] at from'
  cases from' with
  | idle h =>
    have := h o
    rw [life_uses] at this
    cases this
  | life owes found live => exact ⟨s, x, _, _, _, eq, look, owes, found, live⟩

/-! ## The one creation of an object -/

theorem create_old (reach : Reaches c env (Machine.start c) m) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) : m.obj? o ≠ none := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with less | first
  · exact stays (.refl _) reach (start_there (start_mem reach less hi) made)
  obtain ⟨m₀, m₁, s, on, low, there⟩ := locate reach i e first hi
  exact stays (on.before.tail on.step) on.after (create_new on.before on.step low there made).2

/-- The start ends no life. -/
theorem life_late (reach : Reaches c env (Machine.start c) m) (hi : m.trace[i]? = some e) {b : Bool}
    (ends : e.kind = .endOfLife o b) : (Machine.start c : Machine P).trace.size ≤ i :=
  of_step reach hi fun _ mem eq => Machine.start_event_keeps mem o b (eq.trans ends)

theorem life_old (reach : Reaches c env (Machine.start c) m) (hi : m.trace[i]? = some e) {b : Bool}
    (ends : e.kind = .endOfLife o b) : m.obj? o ≠ none := by
  obtain ⟨m₀, m₁, s, on, low, there⟩ := locate reach i e (life_late reach hi ends) hi
  obtain ⟨_, _, _, _, _, _, _, _, found, _⟩ := life_new on.before on.step low there ends
  exact stays on.before (.step _ _ _ _ on.step on.after) (by rw [found]; simp)

/-- An event at an earlier machine is the later machine's at its index. -/
theorem at_earlier {s : StepSource} (on : StepOn c env m m₀ m₁ s) (hi : m.trace[i]? = some e)
    (less : i < m₀.trace.size) : m₀.trace[i]? = some e :=
  (getElem?_of_prefix (prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)) less).symm.trans hi

theorem at_made {s : StepSource} (on : StepOn c env m m₀ m₁ s) (hi : m.trace[i]? = some e)
    (less : i < m₁.trace.size) : m₁.trace[i]? = some e :=
  (getElem?_of_prefix (StepOn.pre on) less).symm.trans hi

theorem create_not_twice (reach : Reaches c env (Machine.start c) m) (lt : i < j)
    (hi : m.trace[i]? = some e) (hj : m.trace[j]? = some e') (made : e.kind = .create o)
    (again : e'.kind = .create o) : False := by
  rcases Nat.lt_or_ge j (Machine.start c : Machine P).trace.size with less | first
  · exact start_creates_once lt (at_start reach (Nat.lt_trans lt less) hi) (at_start reach less hj) made again
  obtain ⟨m₀, m₁, s, on, low, there⟩ := locate reach j e' first hj
  by_cases old : i < m₀.trace.size
  · exact create_old on.before (at_earlier on hi old) made (create_new on.before on.step low there again).1
  · obtain ⟨_, _, _, _, _, first⟩ := leading_create on.before on.step low there again
    exact first i e (Nat.le_of_not_lt old) lt (at_made on hi (Nat.lt_trans lt (inside there))) o |>.1 made

theorem create_once (reach : Reaches c env (Machine.start c) m) (hi : m.trace[i]? = some e)
    (hj : m.trace[j]? = some e') (made : e.kind = .create o) (again : e'.kind = .create o) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | lt
  · exact (create_not_twice reach lt hi hj made again).elim
  · exact eq
  · exact (create_not_twice reach lt hj hi again made).elim

/-- An object is created before its life ends. -/
theorem create_first (reach : Reaches c env (Machine.start c) m) (hi : m.trace[i]? = some e)
    (hk : m.trace[k]? = some d) (made : e.kind = .create o) {b : Bool} (ends : d.kind = .endOfLife o b) :
    i < k := by
  refine Classical.byContradiction fun no => ?_
  have ne : k ≠ i := by
    rintro rfl
    cases Option.some.inj (hi.symm.trans hk)
    rw [made] at ends
    cases ends
  have less : k < i := by omega
  obtain ⟨m₀, m₁, s, on, low, there⟩ :=
    locate reach i e (Nat.le_trans (life_late reach hk ends) (Nat.le_of_lt less)) hi
  have fresh := (create_new on.before on.step low there made).1
  by_cases old : k < m₀.trace.size
  · exact life_old on.before (at_earlier on hk old) ends fresh
  · obtain ⟨_, _, _, _, _, _, _, _, found, _⟩ := life_new on.before on.step (Nat.le_of_not_lt old)
      (at_made on hk (Nat.lt_trans less (inside there))) ends
    rw [fresh] at found
    cases found

/-! ## From a handle a step reads to the step's later uses -/

/-- An event of the start happens before each event of a later step. -/
theorem early (t : Turn c env J V den m m' src) (less : i < (Machine.start c : Machine P).trace.size)
    (hi : m.trace[i]? = some e) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') :
    HappensBefore m'.trace i j :=
  start_first t.next less (at_longer t.pre hi) _ j e' (Nat.le_refl _) (Nat.le_trans (start_size t.reach) low) hj

/-- What `HoldersKeepOrder` says of the creation. -/
theorem settled (g : Premises) (t : Turn c env J V den m m' src) (live : m.liveAt o = true)
    (first : (Machine.start c : Machine P).trace.size ≤ i)
    (hi : m.trace[i]? = some e) (made : e.kind = .create o) {h : HandleHolder} (held : m.heldAt o h = true) :
    SettledFor c env m i h :=
  (g.keeps C P Q c env J V den m t.sound t.permitted t.values t.reach t.before t.free t.order t.running o
    live).1 i e first hi made h held

/-- Two uses of one step are in order. -/
theorem own_before (t : Turn c env J V den m m' src) (low : m.trace.size ≤ l)
    (hl : m'.trace[l]? = some d) (ul : d.kind.isUse = true) (hj : m'.trace[j]? = some e')
    (uj : e'.kind.isUse = true) (lt : l < j) : HappensBefore m'.trace l j :=
  same_hb lt hl hj ((own_use t.step low hl ul).1.trans
    (own_use t.step (Nat.le_trans low (Nat.le_of_lt lt)) hj uj).1.symm)

/-- The frozen objects a row or a test reads under are live. -/
theorem links_of {st : Strand P} {f : Frame P} {accs : List Access} {words : List Place}
    (h : HandleSources m st f accs words) :
    ∀ p t', ReadIn accs p → p.root = .frozen t' → m.liveAt t' = true := by
  intro p t' mem root
  obtain ⟨prior, rest, split⟩ := List.append_of_mem mem
  have here := h.1 prior _ rest split
  simp only [HandleSource, root] at here
  exact live_of_root here.2

/-- Where the reads of `source` select a handle of `o`, the creation of `o`
happens before one of them. -/
theorem select_then (g : Premises) (t : Turn c env J V den m m' src) {st : Strand P} {f : Frame P}
    {source : Place → Prop} (sel : SelectsHandle m.store st f source o)
    (seen : ∀ p, source p → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < N ∧ m'.trace[l]? = some d ∧
      d.kind = .access { kind := .read, place := p })
    (links : ∀ p t', source p → p.root = .frozen t' → m.liveAt t' = true) :
    m.liveAt o = true → ∀ i e, m.trace[i]? = some e → e.kind = .create o →
      ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < N ∧ m'.trace[l]? = some d ∧ d.kind.isUse = true ∧
        HappensBefore m'.trace i l := by
  induction sel with
  | @selected p h o from' _ get has root =>
    intro live i e hi made
    obtain ⟨q, cov, held⟩ := handle_place get has
    obtain ⟨l, d, low, less, hl, kl⟩ := seen p from'
    have eq := covers_root cov
    have changeable : Changeable q := by
      rcases root with ⟨act, name, r⟩ | ⟨s, r, _⟩
      · exact .inl ⟨act, name, eq.trans r⟩
      · exact .inr ⟨s, eq.trans r⟩
    refine ⟨l, d, low, less, hl, use_of_access kl, ?_⟩
    rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
    · exact early t old hi low hl
    · exact settled_then g.uses t changeable
        (settled g t live first hi made held) low hl kl (by simp [Place.overlaps, cov])
  | @frozen t' p h o _ from' root get has ih =>
    intro live i e hi made
    obtain ⟨q, cov, held⟩ := handle_place get has
    have eq : q.root = .frozen t' := (covers_root cov).trans root
    have there := links p t' from' root
    rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
    · obtain ⟨ob, found, _⟩ := there_of_live there
      obtain ⟨k, e', hk, made'⟩ := creation_of t.reach (by rw [found]; simp : m.obj? t' ≠ none)
      obtain ⟨l, d, low, less, hl, use, _⟩ := ih there k e' hk made'
      exact ⟨l, d, low, less, hl, use, early t old hi low hl⟩
    have w := settled g t live first hi made held
    simp only [SettledFor, eq] at w
    obtain ⟨k, e', hk, made', before⟩ := w
    obtain ⟨l, d, low, less, hl, use, order⟩ := ih there k e' hk made'
    exact ⟨l, d, low, less, hl, use, (before.longer t.pre).to order⟩

theorem select_before (g : Premises) (t : Turn c env J V den m m' src) {st : Strand P} {f : Frame P}
    {source : Place → Prop} (sel : SelectsHandle m.store st f source o)
    (seen : ∀ p, source p → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < j ∧ m'.trace[l]? = some d ∧
      d.kind = .access { kind := .read, place := p })
    (links : ∀ p t', source p → p.root = .frozen t' → m.liveAt t' = true) (live : m.liveAt o = true)
    (hi : m.trace[i]? = some e) (made : e.kind = .create o) (hj : m'.trace[j]? = some e')
    (use : e'.kind.isUse = true) : HappensBefore m'.trace i j := by
  obtain ⟨l, d, low, less, hl, ul, order⟩ := select_then g t sel seen links live i e hi made
  exact hb_trans order (own_before t low hl ul hj use less)

/-! ## The end of an object's life -/

/-- No holder is left where a strand owes the end of an object's life. -/
theorem none_at_life (t : Turn c env J V den m m' src) {s : StrandId} {x : Strand P}
    (look : m.strand? s = some x) {r : Option Place} {rest : List Pending}
    (owes : x.pending = .endOfLife o r :: rest) {ob : Obj} (found : m.obj? o = some ob)
    (live : ob.live = true) (h : HandleHolder) : m.heldAt o h = false := by
  have inv : OtherStep.Inv m := OtherStep.Inv.path t.reach (OtherStep.Inv.start c)
  obtain ⟨b, hb, zero⟩ : OtherStep.Zero m o :=
    inv.owes x (List.mem_of_find?_eq_some look) (.endOfLife o r) (by rw [owes]; exact List.mem_cons_self)
  cases Option.some.inj (found.symm.trans hb)
  exact no_holder (t.before.counted m ⟨t.reach, .refl _⟩) t.running found live zero h

/-- At the end of life, the count rules out even a holder with no
corresponding read in the trace. -/
theorem life_of_holder_or_end (t : Turn c env J V den m m' src)
    (keep : m.liveAt o = true → (∃ h, m.heldAt o h = true) ∨
      ∃ (k : Nat) (d : Event), m.trace[k]? = some d ∧ d.kind = .handleEnd o ∧ AtOrBefore m.trace i k)
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') {b : Bool} (ends : e'.kind = .endOfLife o b) :
    HappensBefore m'.trace i j := by
  obtain ⟨s', x, r, rest, ob, _, look, owes, found, live⟩ := life_new t.reach t.step low hj ends
  rcases keep (live_of_there found live) with ⟨h, held⟩ | ⟨k, d, hk, kind, before⟩
  · rw [none_at_life t look owes found live h] at held
    cases held
  · exact (before.longer t.pre).to
      (end_before_life (at_longer t.pre hk) hj (Nat.lt_of_lt_of_le (inside hk) low) kind ends)

/-- What is seen at the holders of an object, or comes before the end of a
handle, happens before the end of the object's life, when no holder is left. -/
theorem life_from (t : Turn c env J V den m m' src)
    (keep : m.liveAt o = true → (∃ h, m.heldAt o h = true ∧ SeenAt c env m o i h) ∨
      ∃ (k : Nat) (d : Event), m.trace[k]? = some d ∧ d.kind = .handleEnd o ∧ AtOrBefore m.trace i k)
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') {b : Bool} (ends : e'.kind = .endOfLife o b) :
    HappensBefore m'.trace i j := by
  exact life_of_holder_or_end t (fun live => (keep live).imp
    (fun ⟨h, held, _⟩ => ⟨h, held⟩) id) low hj ends

/-- A leading use of a step that used an object happens before the later end
of the object's life. -/
theorem leading_life (g : Premises) (t : Turn c env J V den m m' src) {s : StepSource}
    (on : StepOn c env m m₀ m₁ s) (lead : LeadingUse m₀ m₁ i)
    (uses : ∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject o = true) (low : m.trace.size ≤ j)
    (hj : m'.trace[j]? = some e') {b : Bool} (ends : e'.kind = .endOfLife o b) :
    HappensBefore m'.trace i j := by
  exact life_from t (fun live => (g.keeps C P Q c env J V den m t.sound t.permitted t.values t.reach t.before t.free
    t.order t.running o live).2 m₀ m₁ s i on uses lead) low hj ends

/-- The creation of an object happens before the end of its life. -/
theorem create_life (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') {b : Bool}
    (ends : e'.kind = .endOfLife o b) : HappensBefore m'.trace i j := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
  · exact early t old hi low hj
  obtain ⟨m₀, m₁, s, on, low₀, there⟩ := locate t.reach i e first hi
  exact leading_life g t on (leading_create on.before on.step low₀ there made)
    ⟨e, mem_events low₀ there, by rw [made]; exact create_uses o⟩ low hj ends

/-- Each use of an object happens before the end of its life. -/
theorem use_life (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (uses : e.kind.usesObject o = true) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') {b : Bool}
    (ends : e'.kind = .endOfLife o b) : HappensBefore m'.trace i j := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
  · exact early t old hi low hj
  obtain ⟨m₀, m₁, s, on, low₀, there⟩ := locate t.reach i e first hi
  have hi' := at_longer t.pre hi
  have lt : i < j := Nat.lt_of_lt_of_le (inside hi) low
  rcases leading_cases on.before on.step low₀ there uses with
    lead | kind | kind | ⟨l, d, eq, low₁, hl, made⟩
  · exact leading_life g t on lead ⟨e, mem_events low₀ there, uses⟩ low hj ends
  · exact end_before_life hi' hj lt kind ends
  · obtain ⟨w, hw, closes, same⟩ := ended_next on.before on.step low₀ there kind
    have hw' := at_longer (StepOn.pre on) hw
    have hw'' := at_longer t.pre hw'
    exact hb_trans (same_hb (Nat.lt_succ_self i) hi' hw'' same.symm)
      (end_before_life hw'' hj (Nat.lt_of_lt_of_le (inside hw') low) closes ends)
  · subst eq
    have hl' := at_longer (StepOn.pre on) hl
    have same : d.strand = e.strand :=
      (own_use on.step low₁ hl (by rw [made]; rfl)).1.trans
        (own_use on.step low₀ there (use_of_object uses)).1.symm
    rcases before_from_creation (at_longer t.pre hl') hi' made same (create_life g t hl' made low hj ends) with
      eq | order
    · omega
    · exact order

/-! ## The guard's read of a word -/

/-- The accesses of a row that begins a statement are events of its step. -/
theorem row_in {s : StrandId} {x : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m (.strand s) = some m') (look : m.strand? s = some x)
    (ran : Ran c m x f callers store evs ctl)
    (made : ∀ kind walk value dest next, ctl ≠ .create kind walk value dest next) :
    ∀ a ∈ RowEvent.accesses evs, ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ m'.trace[l]? = some d ∧
      d.kind = .access a := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some m')
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨hend, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (look.symm.trans look')
  rw [stepStrand_row hend look active room ran.owes ran.mode] at raw
  unfold rowStep at raw
  split at raw
  · cases raw
  rename_i f' callers' frames
  obtain ⟨rfl, rfl⟩ := List.cons.inj (ran.frames.symm.trans frames)
  split at raw
  · cases raw
  rename_i store' evs' ctl' row
  cases ran.row.symm.trans row
  dsimp only at raw
  obtain ⟨es₀, tr₀, kinds⟩ := row_lists recs x.id store evs (RowEvent.accesses evs)
  obtain ⟨es₁, tr₁, _⟩ := controls made raw
  intro a mem
  obtain ⟨d, hd, kind⟩ := List.mem_map.mp (kinds ▸ row_seen mem : EvKind.access a ∈ es₀.map (·.kind))
  obtain ⟨q, hq⟩ := List.getElem?_of_mem hd
  refine ⟨m.trace.size + q, d, Nat.le_add_right _ _, ?_, kind⟩
  show b.trace[m.trace.size + q]? = some d
  have less := (List.getElem?_eq_some_iff.mp hq).1
  rw [← Array.getElem?_toList, tr₁, tr₀, List.append_assoc,
    List.getElem?_append_right (by rw [Array.length_toList]; omega), Array.length_toList,
    Nat.add_sub_cancel_left, List.getElem?_append_left less]
  exact hq

/-- The creation of a word happens before each read of it by a guard. The row
that began the statement read its handle. -/
theorem create_word (g : Premises) {s : StrandId} (t : Turn c env J V den m m' (.strand s)) {x : Strand P}
    (look : m.strand? s = some x) {o' : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : x.mode = .atomic o' h seen next) (here : h.words[seen.length]? = some p) (root : p.root = .word o)
    (hi : m.trace[i]? = some e) (made : e.kind = .create o) (low : m.trace.size ≤ j)
    (hj : m'.trace[j]? = some e') (use : e'.kind.isUse = true) : HappensBefore m'.trace i j := by
  obtain ⟨_, m₀, m₁, y, f, callers, store, evs, on, look₀, ran, _⟩ :=
    beganAt t.reach s x o' h seen next look mode
  have T := t.earlier on
  have id : y.id = s := StepWalk.found_id look₀
  have rows := T.faithful.stayLocal.1 m₀ y f callers store evs _
    (by rw [id]; exact ⟨on.before, m₁, on.step, .refl _⟩) (List.mem_of_find?_eq_some look₀) ran.mode ran.owes
    ran.frames ran.row
  have sources := rows.2.2.1
  have word := sources.2 p (List.mem_of_getElem? here)
  simp only [HandleSource, root] at word
  have live := live_of_root word.2
  obtain ⟨ob, found, _⟩ := there_of_live live
  obtain ⟨i₀, e₀, hi₀, made₀⟩ := creation_of on.before (by rw [found]; simp : m₀.obj? o ≠ none)
  have pre₀ := prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)
  obtain rfl := create_once t.reach hi (at_longer pre₀ hi₀) made made₀
  obtain ⟨l, d, low', _, hl, ul, order⟩ := select_then (N := m₁.trace.size) g T word.1 (fun q mem => by
    obtain ⟨l, d, low, hl, kind⟩ := row_in on.before on.step look₀ ran (fun _ _ _ _ _ eq => by cases eq) _ mem
    exact ⟨l, d, low, inside hl, hl, kind⟩) (links_of sources) live _ _ hi₀ made₀
  have hl' := at_longer (StepOn.pre on) hl
  refine hb_trans (before_longer t.pre (before_longer (StepOn.pre on) order)) ?_
  exact same_hb (Nat.lt_of_lt_of_le (inside hl') low) (at_longer t.pre hl') hj
    ((own_use on.step low' hl ul).1.trans (own_use t.step low hj use).1.symm)

/-! ## The creation before each use -/

/-- The creation of an object happens before each later access to its frozen
value or word. -/
theorem create_access (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (kind : e'.kind = .access a) (root : a.place.root = .frozen o ∨ a.place.root = .word o) :
    HappensBefore m'.trace i j := by
  have uses : e'.kind.usesObject o = true := by rw [kind]; exact access_uses root
  have use := use_of_object uses
  have there := create_old t.reach hi made
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := origin t.reach t.step low hj uses
  have id : x.id = s := StepWalk.found_id look
  have mem := List.mem_of_find?_eq_some look
  have taken : StepTaken c env m' m x.id := by
    rw [id]
    exact ⟨t.reach, m', t.step, .refl _⟩
  have reads {prior : List Access} (all : ∀ b ∈ prior, .access b ∈ before) (q : Place) (h : ReadIn prior q) :
      ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < j ∧ m'.trace[l]? = some d ∧
        d.kind = .access { kind := .read, place := q } := seen _ (all _ h)
  have from' := here.src
  rw [kind] at from' uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row ran split all =>
    have sources := (t.faithful.stayLocal.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).2.2.1
    have here := sources.1 _ _ _ split
    have links := links_of sources
    rcases root with r | r <;>
      · simp only [HandleSource, r] at here
        exact select_before g t here.1 (reads all) (fun q t' h r => links q t'
          (by unfold ReadIn at h ⊢; rw [split]; exact List.mem_append_left _ h) r) (live_of_root here.2) hi made
          hj use
  | made kind' after =>
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ after
    obtain rfl := object_root root
    exact absurd (create_new t.reach t.step low' hd dk).1 there
  | @word o' h seen' next p w owes mode at_ root' =>
    obtain rfl : w = o := by
      rcases root with r | r
      · cases root'.symm.trans r
      · exact Root.word.inj (root'.symm.trans r)
    exact create_word g t look mode at_ root' hi made low hj use
  | @test o' h seen' next reads' prior _ rest owes mode all tested split sn =>
    obtain ⟨le, _, _, _, f, callers, _, _, _, _, _, frames⟩ := beganAt t.reach s x _ _ _ _ look mode
    have size : seen'.length = h.words.length := Nat.le_antisymm le (List.getElem?_eq_none_iff.mp all)
    have sources := (t.faithful.stayLocal.2.2.2 m x f callers o' h seen' next true reads'
      ⟨t.reach, .step _ _ _ _ t.step (.refl _)⟩ mem mode frames size tested).1 taken
    have here := sources.1 _ _ _ split
    have links := links_of sources
    rcases root with r | r <;>
      · simp only [HandleSource, r] at here
        exact select_before g t here.1 (reads sn) (fun q t' h r => links q t'
          (by unfold ReadIn at h ⊢; rw [split]; exact List.mem_append_left _ h) r) (live_of_root here.2) hi made
          hj use
  | @release p walk rest owes =>
    obtain ⟨e₂, mem₂, strand, b, ends⟩ := lifeEnded t.reach x mem p walk (by rw [owes]; exact List.mem_cons_self)
      o root
    obtain ⟨k, hk⟩ := List.getElem?_of_mem mem₂
    rw [Array.getElem?_toList] at hk
    have lt := create_first t.reach hi hk made ends
    refine hb_trans (before_longer t.pre ((t.order o i k e e₂ lt hi hk).1 made
      (by rw [ends]; exact life_uses o b))) ?_
    exact same_hb (Nat.lt_of_lt_of_le (inside hk) low) (at_longer t.pre hk) hj
      ((strand.trans id).trans (own_use t.step low hj use).1.symm)
  | @emptied o' b ob found after =>
    obtain ⟨l, d, low', less, hd, dk⟩ := seen _ after
    obtain rfl := object_root root
    exact hb_trans (create_life g t hi made low' hd dk)
      (own_before t low' hd (by rw [dk]; rfl) hj use less)

/-- The creation of an object happens before a later end or close of one of
its handles. -/
theorem create_end (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (kind : e'.kind = .handleEnd o ∨ e'.kind = .close o) : HappensBefore m'.trace i j := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
  · exact early t old hi low hj
  have use : e'.kind.isUse = true := by rcases kind with k | k <;> (rw [k]; rfl)
  obtain ⟨live, held⟩ := (g.moves C P c env m m' src t.reach t.step (t.before.counted m ⟨t.reach, .refl _⟩)
    (t.faithful.counted m' ⟨t.next, .refl _⟩) o).2.2.2.2 (create_old t.reach hi made) j e' low hj kind
  rcases held with held | ⟨p, l, d, a, held, low', less, hl, dk, _, cov⟩
  · obtain ⟨k, d, hk, strand, _, before⟩ := settled g t live first hi made held
    exact (before.longer t.pre).to (same_hb (Nat.lt_of_lt_of_le (inside hk) low) (at_longer t.pre hk) hj
      (strand.trans (own_use t.step low hj use).1.symm))
  · have w := settled g t live first hi made held
    refine hb_trans ?_ (own_before t low' hl (use_of_access dk) hj use less)
    have eq := covers_root cov
    have over : p.overlaps a.place = true := by simp [Place.overlaps, cov]
    have under {k : Nat} {e₂ : Event} {t' : ObjId} (hk : m.trace[k]? = some e₂) (made' : e₂.kind = .create t')
        (before : AtOrBefore m.trace i k) (r : a.place.root = .frozen t' ∨ a.place.root = .word t') :
        HappensBefore m'.trace i l :=
      (before.longer t.pre).to (create_access g t hk made' low' hl dk r)
    have direct (changeable : Changeable p) : HappensBefore m'.trace i l :=
      settled_then g.uses t changeable w low' hl dk over
    cases r : p.root with
    | binding act name => exact direct (.inl ⟨act, name, r⟩)
    | state s => exact direct (.inr ⟨s, r⟩)
    | constant name => simp only [SettledFor, r] at w
    | frozen t' =>
      simp only [SettledFor, r] at w
      obtain ⟨k, e₂, hk, made', before⟩ := w
      exact under hk made' before (.inl (eq.symm.trans r))
    | word t' =>
      simp only [SettledFor, r] at w
      obtain ⟨k, e₂, hk, made', before⟩ := w
      exact under hk made' before (.inr (eq.symm.trans r))

/-- The creation of an object happens before a later use through the strand's
atomic statement on it. -/
theorem create_statement (g : Premises) {s : StrandId} (t : Turn c env J V den m m' (.strand s)) {x : Strand P}
    (look : m.strand? s = some x) (holds : HeldLive.Holds x o) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (use : e'.kind.isUse = true) : HappensBefore m'.trace i j := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
  · exact early t old hi low hj
  obtain ⟨ob, found, live⟩ := HeldLive.All.passed t.before.counted ⟨t.reach, .refl _⟩ x
    (List.mem_of_find?_eq_some look) o holds
  have held : m.heldAt o (.statement s) = true := by
    simp only [Machine.heldAt, look, Option.any_some]
    simpa using holds
  obtain ⟨k, d, hk, strand, _, before⟩ := settled g t (live_of_there found live) first hi made held
  exact (before.longer t.pre).to (same_hb (Nat.lt_of_lt_of_le (inside hk) low) (at_longer t.pre hk) hj
    (strand.trans (own_use t.step low hj use).1.symm))

/-- The creation of an object happens before each later use of it. -/
theorem create_use (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (uses : e'.kind.usesObject o = true) : HappensBefore m'.trace i j := by
  have use := use_of_object uses
  by_cases acc : ∃ a, e'.kind = .access a
  · obtain ⟨a, kind⟩ := acc
    exact create_access g t hi made low hj kind (root_of_use (kind ▸ uses))
  have there := create_old t.reach hi made
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := origin t.reach t.step low hj uses
  have id : x.id = s := StepWalk.found_id look
  have mem := List.mem_of_find?_eq_some look
  have taken : StepTaken c env m' m x.id := by
    rw [id]
    exact ⟨t.reach, m', t.step, .refl _⟩
  have from' := here.src
  generalize kind : e'.kind = ks at from' uses acc
  have named {x : ObjId} {b : Bool} (h : ks.objectUse = some (x, b)) (no : ∀ a, ks ≠ .access a) : x = o := by
    unfold EvKind.usesObject at uses
    split at uses
    · exact absurd rfl (no _)
    · simpa [h] using uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row | made | word | test | release | emptied => exact absurd ⟨_, rfl⟩ acc
  | share ran counted all =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    have rows := t.faithful.stayLocal.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    obtain ⟨ob, found, pos⟩ := counted
    have inv : OtherStep.Inv m := OtherStep.Inv.path t.reach (OtherStep.Inv.start c)
    have live : ob.live = true := by
      cases h : ob.live
      · exact absurd (inv.dead _ ob found h) pos
      · rfl
    exact select_before g t rows.2.2.2.1 (fun q h => seen _ (all _ h)) (links_of rows.2.2.1)
      (live_of_there found live) hi made hj use
  | begin ran selected all =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    have rows := t.faithful.stayLocal.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    have picks := rows.2.2.2.1 _ selected
    exact select_before g t picks.1 (fun q h => seen _ (all _ h)) (links_of rows.2.2.1)
      (live_of_root picks.2) hi made hj use
  | create fresh =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact absurd fresh there
  | effect mode selected =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_statement g t look (.inr (by rw [mode]; exact List.contains_iff_mem.mpr selected)) hi made low hj use
  | complete held =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_statement g t look (.inl held) hi made low hj use
  | close o' =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_end g t hi made low hj (.inr kind)
  | handleEnd o' =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_end g t hi made low hj (.inl kind)
  | life owes found live =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_life g t hi made low hj kind

/-- Every object's uses are in order after a step. -/
theorem order_next (g : Premises) (t : Turn c env J V den m m' src) : HandlesInOrder m' := by
  intro o i j e e' lt hi hj
  by_cases old : j < m.trace.size
  · have hi' := (getElem?_of_prefix t.pre (Nat.lt_trans lt old)).symm.trans hi
    have hj' := (getElem?_of_prefix t.pre old).symm.trans hj
    have w := t.order o i j e e' lt hi' hj'
    exact ⟨fun a b => before_longer t.pre (w.1 a b), fun a b => before_longer t.pre (w.2 a b)⟩
  have low : m.trace.size ≤ j := Nat.le_of_not_lt old
  by_cases first : i < m.trace.size
  · have hi' := (getElem?_of_prefix t.pre first).symm.trans hi
    exact ⟨fun made uses => create_use g t hi' made low hj uses,
      fun uses ⟨_, ends⟩ => use_life g t hi' uses low hj ends⟩
  · have low' : m.trace.size ≤ i := Nat.le_of_not_lt first
    exact ⟨fun made uses => own_before t low' hi (by rw [made]; rfl) hj (use_of_object uses) lt,
      fun uses ⟨_, ends⟩ => own_before t low' hi (use_of_object uses) hj (by rw [ends]; rfl) lt⟩

/-! ## The accesses to a frozen value or a word -/

/-- What an access at index `p` to the value or word of `o` is: the write that
follows the creation; a read or a claim of the program while `o` lives; or the
release that follows the end of life. -/
inductive Class (m : Machine P) (o : ObjId) (p : Nat) (e : Event) (a : Access) : Prop
  | made {q : Nat} {d : Event} (next : p = q + 1) (hq : m.trace[q]? = some d) (kind : d.kind = .create o)
      (same : d.strand = e.strand)
  | read (word : a.place.root = .word o → a.shared = true) (frozen : a.place.root = .frozen o → a.writes = false)
      (born : ∃ (q : Nat) (d : Event), q < p ∧ m.trace[q]? = some d ∧ d.kind = .create o)
      (lives : ∀ (q : Nat) (d : Event) (b : Bool), q < p → m.trace[q]? = some d → d.kind ≠ .endOfLife o b)
  | clean {q : Nat} {d : Event} {b : Bool} (less : q < p) (hq : m.trace[q]? = some d)
      (kind : d.kind = .endOfLife o b) (same : d.strand = e.strand)

/-- A test of a guard only reads. -/
theorem test_kind {hs : List ObjId} (T : Test) : ∀ {s : Store} {acc : List Access} {b : Bool}
    {reads : List Access}, evalTest hs T s acc = .ok (b, reads) → (∀ x ∈ acc, x.kind = .read) →
    ∀ x ∈ reads, x.kind = .read := by
  induction T with
  | read p k ih =>
    intro s acc b reads ok before
    simp only [evalTest] at ok
    split at ok
    · cases ok
    · refine ih _ ok fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact before x hx
      · rw [List.mem_singleton.mp hx]
    · cases ok
  | result b =>
    intro s acc b' reads ok before
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.2]
    exact before
  | outside why =>
    intro s acc b reads ok
    cases ok

/-- An object that lives has no end of life in the trace. -/
theorem no_end (reach : Reaches c env (Machine.start c) m) (live : m.liveAt o = true) {q : Nat}
    (hq : m.trace[q]? = some d) {b : Bool} (ends : d.kind = .endOfLife o b) : False := by
  obtain ⟨ob, found, alive⟩ := there_of_live live
  have bound := ((Reachability.reached reach).balance o).1
  rw [found] at bound
  simp only [Reachability.dead, alive, ↓reduceIte] at bound
  have pos : 0 < Reachability.ended m.trace.toList o := by
    refine List.length_pos_of_mem (a := d) (List.mem_filter.mpr ⟨mem_trace hq, ?_⟩)
    simp [ends]
  omega

/-- Every access to a frozen value or a word is of one of the three kinds. -/
theorem classify (reach : Reaches c env (Machine.start c) m)
    (faith : RowsStayLocalIn c env m) {p : Nat} (hp : m.trace[p]? = some e) (kind : e.kind = .access a)
    (root : a.place.root = .frozen o ∨ a.place.root = .word o) : Class m o p e a := by
  obtain ⟨m₀, m₁, src, on, low, there⟩ :=
    locate reach p e (of_step reach hp fun _ mem eq => Machine.start_event_access mem a (eq.trans kind)) hp
  have uses : e.kind.usesObject o = true := by rw [kind]; exact access_uses root
  have use := use_of_object uses
  have pre₀ := prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)
  have pre₁ := StepOn.pre on
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := origin on.before on.step low there uses
  have id : x.id = s := StepWalk.found_id look
  have mem := List.mem_of_find?_eq_some look
  have taken : StepTaken c env m m₀ x.id := by
    rw [id]
    exact ⟨on.before, m₁, on.step, on.after⟩
  -- A read or claim while the object lives, by a strand that owes nothing.
  have reading (live : m₀.liveAt o = true) (owes : x.pending = [])
      (word : a.place.root = .word o → a.shared = true) (frozen : a.place.root = .frozen o → a.writes = false) :
      Class m o p e a := by
    refine .read word frozen ?_ ?_
    · obtain ⟨ob, found, _⟩ := there_of_live live
      obtain ⟨q, d, hq, born⟩ := creation_of on.before (by rw [found]; simp : m₀.obj? o ≠ none)
      exact ⟨q, d, Nat.lt_of_lt_of_le (inside hq) low, at_longer pre₀ hq, born⟩
    · intro q d b less hq ends
      by_cases old : q < m₀.trace.size
      · exact no_end on.before live (at_earlier on hq old) ends
      · obtain ⟨s', x', _, _, _, eq, look', owes', _⟩ := life_new on.before on.step (Nat.le_of_not_lt old)
          (at_made on hq (Nat.lt_trans less (inside there))) ends
        cases eq
        cases Option.some.inj (look.symm.trans look')
        rw [owes] at owes'
        cases owes'
  have plain (k : a.kind = .read) : (a.place.root = .word o → a.shared = true) ∧
      (a.place.root = .frozen o → a.writes = false) :=
    ⟨fun r => by simp [Access.shared, r, k], fun _ => by simp [Access.writes, k]⟩
  have from' := here.src
  rw [kind] at from' uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row ran split all =>
    have sources := (faith.1 m₀ x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).2.2.1
    have here := sources.1 _ _ _ split
    have live : m₀.liveAt o = true := by
      rcases root with r | r <;>
        · simp only [HandleSource, r] at here
          exact live_of_root here.2
    have adm := ReplayMatch.rowAdmittedFrom x.reach _ ran.row (by simp [RowEvent.accesses]) a
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    refine reading live ran.owes (fun r => ReplayMatch.word_shared adm r) fun r => ?_
    simp only [Access.admitted, r, beq_iff_eq] at adm
    simp [Access.writes, adm]
  | made kind' after =>
    obtain ⟨l, d, low', less, hd, dk⟩ := seen _ after
    obtain rfl := object_root root
    rcases leading_cases on.before on.step low there (by rw [kind]; exact access_uses root) with
      ⟨_, _, _, _, _, first⟩ | ends | ends | ⟨q, d', next, low'', hq, born⟩
    · exact absurd dk (first l d low' less hd _).1
    · rw [kind] at ends
      cases ends
    · rw [kind] at ends
      cases ends
    · exact .made next (at_longer pre₁ hq) born
        ((own_use on.step low'' hq (by rw [born]; rfl)).1.trans (own_use on.step low there use).1.symm)
  | @word o' h seen' next p w owes mode at_ root' =>
    obtain rfl : w = o := by
      rcases root with r | r
      · cases root'.symm.trans r
      · exact Root.word.inj (root'.symm.trans r)
    obtain ⟨_, _, _, _, f, callers, _, _, _, _, _, frames⟩ := beganAt on.before s x _ _ _ _ look mode
    have source := faith.2.2.1 m₀ x f callers _ _ _ _ _ taken mem mode owes frames at_
    simp only [Machine.guardWordSource, root', Bool.and_eq_true] at source
    exact reading (live_of_root source.1) owes (plain rfl).1 (plain rfl).2
  | @test o' h seen' next reads' prior _ rest owes mode all tested split sn =>
    obtain ⟨le, _, _, _, f, callers, _, _, _, _, _, frames⟩ := beganAt on.before s x _ _ _ _ look mode
    have size : seen'.length = h.words.length := Nat.le_antisymm le (List.getElem?_eq_none_iff.mp all)
    have sources := (faith.2.2.2 m₀ x f callers o' h seen' next true reads'
      ⟨on.before, .step _ _ _ _ on.step on.after⟩ mem mode frames size tested).1 taken
    have here := sources.1 _ _ _ split
    have live : m₀.liveAt o = true := by
      rcases root with r | r <;>
        · simp only [HandleSource, r] at here
          exact live_of_root here.2
    have k := test_kind _ tested (fun _ h => absurd h List.not_mem_nil) a
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    exact reading live owes (plain k).1 (plain k).2
  | @release p walk rest owes =>
    obtain ⟨d, mem', strand, b, ends⟩ := lifeEnded on.before x mem p walk
      (by rw [owes]; exact List.mem_cons_self) o root
    obtain ⟨q, hq⟩ := List.getElem?_of_mem mem'
    rw [Array.getElem?_toList] at hq
    exact .clean (Nat.lt_of_lt_of_le (inside hq) low) (at_longer pre₀ hq) ends
      ((strand.trans id).trans (own_use on.step low there use).1.symm)
  | @emptied o' b ob found after =>
    obtain ⟨l, d, low', less, hd, dk⟩ := seen _ after
    obtain rfl := object_root root
    exact .clean less (at_longer pre₁ hd) dk
      ((own_use on.step low' hd (by rw [dk]; rfl)).1.trans (own_use on.step low there use).1.symm)

/-- A list with two entries that pass a test does not have at most one. -/
theorem twice {α : Type} {t : List α} {test : α → Bool} {x y : α} (lt : i < j) (hi : t[i]? = some x)
    (hj : t[j]? = some y) (px : test x = true) (py : test y = true) (once : (t.filter test).length ≤ 1) :
    False := by
  have one : x ∈ t.take j :=
    List.mem_of_getElem? (i := i) (by rw [List.getElem?_take, ite_eq_left lt]; exact hi)
  have two : y ∈ t.drop j :=
    List.mem_of_getElem? (i := 0) (by rw [List.getElem?_drop, Nat.add_zero]; exact hj)
  rw [← List.take_append_drop j t, List.filter_append, List.length_append] at once
  have p₁ := List.length_pos_of_mem (List.mem_filter.mpr ⟨one, px⟩)
  have p₂ := List.length_pos_of_mem (List.mem_filter.mpr ⟨two, py⟩)
  omega

/-- The life of an object ends once. -/
theorem life_once (reach : Reaches c env (Machine.start c) m) (hi : m.trace[i]? = some e)
    (hj : m.trace[j]? = some e') {b b' : Bool} (ends : e.kind = .endOfLife o b)
    (again : e'.kind = .endOfLife o b') : i = j := by
  have wlog : ∀ {i j : Nat} {e e' : Event} {b b' : Bool}, i < j → m.trace[i]? = some e →
      m.trace[j]? = some e' → e.kind = .endOfLife o b → e'.kind = .endOfLife o b' → False := by
    intro i j e e' b b' lt hi hj ends again
    obtain ⟨m₀, m₁, s, on, low, there⟩ := locate reach j e' (life_late reach hj again) hj
    by_cases old : i < m₀.trace.size
    · obtain ⟨_, _, _, _, _, _, _, _, found, live⟩ := life_new on.before on.step low there again
      exact no_end on.before (live_of_there found live) (at_earlier on hi old) ends
    · have next := on.before.tail on.step
      have once := endOfLifeOnce C P c env m₁ next o
      have hi' := at_made on hi (Nat.lt_trans lt (inside there))
      rw [← Array.getElem?_toList] at hi' there
      exact twice lt hi' there (by simp [ends]) (by simp [again]) once
  rcases Nat.lt_trichotomy i j with lt | eq | lt
  · exact (wlog lt hi hj ends again).elim
  · exact eq
  · exact (wlog lt hj hi again ends).elim

/-- Two conflicting accesses to a frozen value or a word are in order. -/
theorem classes_ordered (reach : Reaches c env (Machine.start c) m) (order : HandlesInOrder m) (lt : i < j)
    (hi : m.trace[i]? = some e) (hj : m.trace[j]? = some e') (ki : e.kind = .access a)
    (kj : e'.kind = .access a') (rooti : a.place.root = .frozen o ∨ a.place.root = .word o)
    (same : a.place.root = a'.place.root) (other : e.strand ≠ e'.strand)
    (writes : (a.writes || a'.writes) = true) (x : Class m o i e a) (y : Class m o j e' a') :
    HappensBefore m.trace i j := by
  have ui : e.kind.usesObject o = true := by rw [ki]; exact access_uses rooti
  have uj : e'.kind.usesObject o = true := by rw [kj]; exact access_uses (same ▸ rooti)
  -- The earlier access follows the creation of the object.
  have born : ∃ (q : Nat) (d : Event), q < i ∧ m.trace[q]? = some d ∧ d.kind = .create o := by
    cases x with
    | made next hq kind _ => exact ⟨_, _, by omega, hq, kind⟩
    | read _ _ born _ => exact born
    | clean less hq kind _ =>
      obtain ⟨q', d', hq', made⟩ := creation_of reach (life_old reach hq kind)
      exact ⟨q', d', Nat.lt_trans (create_first reach hq' hq made kind) less, hq', made⟩
  obtain ⟨q₀, d₀, less₀, hq₀, made₀⟩ := born
  cases y with
  | made next hq kind _ =>
    have := create_once reach hq₀ hq made₀ kind
    omega
  | @clean q d b less hq kind strand =>
    rcases Nat.lt_trichotomy i q with before | eq | after
    · exact hb_trans ((order o i q e d before hi hq).2 ui ⟨b, kind⟩) (same_hb less hq hj strand)
    · subst eq
      cases Option.some.inj (hi.symm.trans hq)
      rw [ki] at kind
      cases kind
    · cases x with
      | @made q' d' next hq' made _ =>
        have := create_first reach hq' hq made kind
        omega
      | read _ _ _ lives => exact absurd kind (lives q d b after hq)
      | clean _ hq' kind' strand' =>
        obtain rfl := life_once reach hq hq' kind kind'
        cases Option.some.inj (hq.symm.trans hq')
        exact absurd (strand'.symm.trans strand) other
  | read word frozen _ lives =>
    cases x with
    | clean less hq kind _ => exact absurd kind (lives _ _ _ (Nat.lt_trans less lt) hq)
    | @made q d next hq made strand =>
      subst next
      have first : q < j := by omega
      rcases before_from_creation hq hi made strand ((order o q j d e' first hq hj).1 made uj) with eq | after
      · omega
      · exact after
    | read word' frozen' _ _ =>
      rcases rooti with r | r
      · rw [frozen' r, frozen (same.symm.trans r)] at writes
        cases writes
      · refine (hb_iff_transGen _ i j).mpr (.single ((direct_eq_directE hi hj lt).trans ?_))
        have si : e.shared = true := by unfold Event.shared; rw [ki]; exact word' r
        have sj : e'.shared = true := by unfold Event.shared; rw [kj]; exact word (same.symm.trans r)
        simp [directE, si, sj]

/-! ## The two statements -/

end HandleOrder

open HandleOrder in
/-- An object is created before it is used and used before its life ends,
however its handles move. -/
theorem handlesOrdered_of (uses : StatementUsesOrdered) (moves : HandlesMove) (keeps : HoldersKeepOrder) :
    HandlesOrdered := by
  intro C P Q _ c env J V den m m' src sound permitted values reach step faithful free order
  exact order_next ⟨uses, moves, keeps⟩
    ⟨sound, permitted, values, reach, step, faithful, free, order⟩

open HandleOrder in
/-- Two conflicting accesses to a frozen value or a one-word cell are in
order. -/
theorem frozenWordsOrdered_of (handles : HandlesOrdered) : FrozenWordsOrdered := by
  intro C P Q _ c env J V den m m' src sound permitted values reach step faithful free order
  intro i j e a lt _ hi ki root clash
  have next := reach.tail step
  have order' := handles C P Q c env J V den m m' src sound permitted values reach step faithful free order
  obtain ⟨e', a', hj, kj, other, over⟩ := conflict_elim clash hi ki
  have writes : (a.writes || a'.writes) = true := by
    rw [conflict_eq_conflictE hi hj] at clash
    unfold conflictE at clash
    rw [ki, kj] at clash
    simp only [Bool.and_eq_true] at clash
    exact clash.2
  obtain ⟨o, rooti⟩ : ∃ o, a.place.root = .frozen o ∨ a.place.root = .word o := by
    cases r : a.place.root with
    | frozen o => exact ⟨o, .inl rfl⟩
    | word o => exact ⟨o, .inr rfl⟩
    | binding _ _ => rw [r] at root; exact root.elim
    | state _ => rw [r] at root; exact root.elim
    | constant _ => rw [r] at root; exact root.elim
  have same := roots_eq over
  exact classes_ordered next order' lt hi hj ki kj rooti same other writes
    (classify next faithful.stayLocal hi ki rooti)
    (classify next faithful.stayLocal hj kj (same ▸ rooti))

end Kernel
