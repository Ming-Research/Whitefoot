module

public import Whitefoot.RaceByEvents
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# Race freedom from the orders of one step (#831)

Proves `ChapterTwelveRaceFree` from four statements of one step, by induction
on the execution (`chapterTwelveRaceFree_of`). A conflict's two places have
one root, and each statement orders the conflicts under a class of roots. The
induction carries, beside the absence of a race, that each object's uses lie
between its creation and its end (`HandlesInOrder`), which the statements
assume of the machine before the step.

Each statement's own proof may take as premises only what this table names, so
that no chain of premises leads back to its start:

| Statement | Item and file | May take as premises |
| --- | --- | --- |
| `StrandsOrdered` | #1930, `StrandOrder.lean` | nothing; proved |
| `ActivationsOrdered` | #1930, `StrandOrder.lean` | nothing; proved |
| `BindingsOrdered` | #1930, `StrandOrder.lean` | nothing; proved |
| `StatementUsesOrdered` | #1932, `StateAccesses.lean` | nothing; proved |
| `StatesOrdered` | #1932, `StateAccesses.lean` | nothing; proved |
| `HandlesMove` | #1949, `HandleMoves.lean` | nothing; proved |
| `HoldersKeepOrder` | #1950, `HandlesOrdered.lean` | nothing; proved |
| `HandlesOrdered` | #1931, `HandlesOrdered.lean` | `StatementUsesOrdered`, `HandlesMove`, `HoldersKeepOrder` |
| `FrozenWordsOrdered` | #1931, `HandlesOrdered.lean` | `HandlesOrdered` |

Every statement the theorem check reports as proved may be used as well,
`StartedStrandIsolated`, `PermissionSeparates` (both in `Separation.lean`) and
`AtomicExclusive` (`Holding.lean`) among them. What each statement gives the
others' arguments is in
`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-! ## The order of handles along an execution -/

/-- An execution starts with events of the root context alone, which happen in
the order they are in, so with every object's uses in order. -/
theorem handlesInOrder_start (c : C) : HandlesInOrder (Machine.start c : Machine P) := by
  intro o i j e e' hij hi hj
  have first : e.strand = [] :=
    (Machine.start_event (List.mem_of_getElem? ((Array.getElem?_toList).trans hi))).1
  have second : e'.strand = [] :=
    (Machine.start_event (List.mem_of_getElem? ((Array.getElem?_toList).trans hj))).1
  have before : HappensBefore (Machine.start c : Machine P).trace i j := by
    refine (hb_iff_transGen _ i j).mpr (.single ?_)
    unfold direct
    simp [hi, hj, first, second, hij]
  exact ⟨fun _ _ => before, fun _ _ => before⟩

/-- The uses of each object are in order at every machine passed on the way to
one at which they are. -/
theorem handlesInOrder_of_reaches {m n : Machine P} (start : Reaches c env (Machine.start c) m)
    (path : Reaches c env m n) (h : HandlesInOrder n) : HandlesInOrder m := by
  have pre := prefix_of_reaches start path
  intro o i j e e' hij hi hj
  have ltj : j < m.trace.size := (Array.getElem?_eq_some_iff.mp hj).1
  have lti : i < m.trace.size := Nat.lt_trans hij ltj
  have back : HappensBefore n.trace i j → HappensBefore m.trace i j := fun w =>
    (hb_iff_transGen _ i j).mpr (transGen_of_prefix pre ((hb_iff_transGen _ i j).mp w) ltj)
  have w := h o i j e e' hij ((getElem?_of_prefix pre lti).trans hi) ((getElem?_of_prefix pre ltj).trans hj)
  exact ⟨fun a b => back (w.1 a b), fun a b => back (w.2 a b)⟩

/-! ## The composition -/

/-- A step leaves no race where it orders the conflicts under each class of
roots and the trace before it has none. -/
theorem raceFree_step {m m' : Machine P} (pre : m.trace.toList <+: m'.trace.toList)
    (free : ¬ Race m.trace) (bindings : ConflictsOrdered Root.ofNoObject m m')
    (states : ConflictsOrdered Root.ofState m m')
    (frozenWords : ConflictsOrdered Root.ofFrozenOrWord m m') : ¬ Race m'.trace := by
  intro race
  obtain ⟨i, j, hij, hj, hc, hn⟩ := races_elim race
  by_cases old : j < m.trace.size
  · have lti : i < m.trace.size := Nat.lt_trans hij old
    have same : conflict m'.trace i j = conflict m.trace i j :=
      conflict_congr (getElem?_of_prefix pre lti) (getElem?_of_prefix pre old)
    exact free (races_intro hij old (same.symm.trans hc) fun w => hn (transGen_of_extension pre w))
  · have new : m.trace.size ≤ j := Nat.le_of_not_lt old
    have ordered : HappensBefore m'.trace i j → False := fun w => hn ((hb_iff_transGen _ i j).mp w)
    obtain ⟨e, hi⟩ : ∃ e, m'.trace[i]? = some e :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_trans hij hj)⟩
    obtain ⟨e', hj'⟩ : ∃ e', m'.trace[j]? = some e' := ⟨_, Array.getElem?_eq_getElem hj⟩
    obtain ⟨a, ha⟩ : ∃ a, e.kind = .access a := by
      have w := (conflict_eq_conflictE hi hj').symm.trans hc
      unfold conflictE at w
      split at w
      · exact ⟨_, by assumption⟩
      · cases w
    cases hr : a.place.root with
    | binding act name => exact ordered (bindings i j e a hij new hi ha (by simp [hr, Root.ofNoObject]) hc)
    | constant name => exact ordered (bindings i j e a hij new hi ha (by simp [hr, Root.ofNoObject]) hc)
    | state o => exact ordered (states i j e a hij new hi ha (by simp [hr, Root.ofState]) hc)
    | frozen o => exact ordered (frozenWords i j e a hij new hi ha (by simp [hr, Root.ofFrozenOrWord]) hc)
    | word o => exact ordered (frozenWords i j e a hij new hi ha (by simp [hr, Root.ofFrozenOrWord]) hc)

/-- A single faithful step preserves both parts of the race induction. -/
theorem raceFreeAndOrdered_step (bindings : BindingsOrdered) (states : StatesOrdered)
    (handles : HandlesOrdered) (frozenWords : FrozenWordsOrdered)
    {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {u m : Machine P} {s : StepSource}
    (sound : SeparationSound J V den) (choice : PermittedChoice J V env) (values : StartArgsAreValues c)
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u s = some m)
    (faith : StepsFaithful c env J V den m) (free : ¬ Race u.trace) (order : HandlesInOrder u) :
    ¬ Race m.trace ∧ HandlesInOrder m := by
  have pre := prefix_of_reaches reach (.step _ _ _ s step (.refl _))
  exact ⟨raceFree_step pre free
    (bindings C P Q c env J V den u m s sound choice values reach step faith free order)
    (states C P Q c env J V den u m s sound choice values reach step faith free order)
    (frozenWords C P Q c env J V den u m s sound choice values reach step faith free order),
    handles C P Q c env J V den u m s sound choice values reach step faith free order⟩

open MemberRestriction in
/-- An execution whose steps each order the conflicts under every class of
roots, and keep each object's uses between its creation and its end, has no
race. -/
theorem chapterTwelveRaceFree_of (bindings : BindingsOrdered) (states : StatesOrdered)
    (handles : HandlesOrdered) (frozenWords : FrozenWordsOrdered) : ChapterTwelveRaceFree := by
  intro C P Q _ c env J V den m sound permitted values reach whole
  have key : ∀ {u n : Machine P}, Reaches c env u n → Reaches c env (Machine.start c) u →
      StepsFaithful c env J V den n → ¬ Race u.trace ∧ HandlesInOrder u →
      ¬ Race n.trace ∧ HandlesInOrder n := by
    intro u n path
    induction path with
    | refl => intro _ _ h; exact h
    | step u w n src first rest ih =>
      intro start faith h
      have next : Reaches c env (Machine.start c) w := start.tail first
      have here : StepsFaithful c env J V den w := faithful ⟨next, rest⟩ faith
      exact ih next faith (raceFreeAndOrdered_step bindings states handles frozenWords
        sound permitted values start first here h.1 h.2)
  exact (key reach (.refl _) whole ⟨start_raceFree c, handlesInOrder_start c⟩).1

end Kernel
