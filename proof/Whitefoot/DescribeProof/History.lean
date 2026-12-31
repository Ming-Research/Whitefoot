module

public import Whitefoot.DescribeStatements
public import Whitefoot.OwnProofs.OtherSteps
public import Whitefoot.OwnProofs.RowLastBinding

/-!
# The trace after a write is the history an act asks (part L8)

`ActTaken` asks of the history after a change of the store, and after a root
leaves scope, which references it counts as valid (`historyAfter`,
`historyLeft`). `historyAfter_write`, `historyAfter_consume` and
`historyLeft_of_trace` prove that the trace with the events of that change is
such a history, where the setting reads the trace (`ReadsTrace`) and the references
the state's roots hold are the last the trace bound there (`BoundLast`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open OtherSteps

variable {σ : StateSetting}

/-- A reference a root of the state holds stands in a whole binding, and where
it is valid the trace's last reference there is that one. -/
def BoundLast (st : State σ) (a : ArrivalAt σ) (t : History) : Prop :=
  ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held → held.targets.isNone = false →
    q.path = [] ∧ (∃ act x, q.root = .binding act x) ∧
      (Kernel.refValid t q.root = true →
        ∃ i, lastBind t q.root = some (i, held.targets.getD [], held.support))

section Trace

variable {t : History} {r : Root} {e : Event}

theorem valid_before (same : lastBind (t.push e) r = lastBind t r) (valid : refValid (t.push e) r = true) :
    refValid t r = true := by
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  rw [same] at last
  simp only [refValid, refValidWith, same, last, List.all_eq_true, List.mem_filter, List.mem_range,
    Array.size_push] at valid ⊢
  intro k hk
  have old := valid k ⟨Nat.lt_succ_of_lt hk.1, hk.2⟩
  rw [Creation.get_old t e hk.1] at old
  exact old

/-- A change of the store leaves a reference valid that was and that it does
not end. -/
theorem valid_after_change {held : Held} {ev : InvEv Place Root}
    (last : refValid t r = true → ∃ i, lastBind t r = some (i, held.targets.getD [], held.support))
    (kind : invEvOf (fun _ => none) e (some (r, held.targets.getD [], held.support)) = some ev) (quiet : Unbinding e)
    (stays : (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false) :
    refValid (t.push e) r = (refValid t r && !held.endedBy ev) := by
  have same : lastBind (t.push e) r = lastBind t r := last_unbinding quiet
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro valid
    have old := valid_before same valid
    obtain ⟨i, last⟩ := last old
    obtain ⟨targets, support, _⟩ := (valid_of_push last quiet valid).2.1 ev kind
    refine ⟨old, ?_⟩
    simp only [Held.endedBy, targets, support, Bool.or_false]
  · rintro ⟨valid, spared⟩
    obtain ⟨i, last⟩ := last valid
    simp only [Held.endedBy, Bool.or_eq_false_iff] at spared
    refine Creation.valid_push last valid e same (fun ev' h => ?_)
      (Creation.completes_none fun o ends => by simp [invEvOf, ends] at kind)
    rw [kind] at h
    cases h
    refine ⟨spared.1, spared.2, ?_⟩
    cases ev <;> exact stays

/-- An event that binds nothing, is no event of REF-2 and completes no atomic
statement leaves every reference as it was. -/
theorem valid_after_quiet (quiet : Unbinding e) (none_ : invEvOf (fun _ => none) e = none)
    (calm : ∀ o, e.kind ≠ .atomicEnd o) : refValid (t.push e) r = refValid t r := by
  have same : lastBind (t.push e) r = lastBind t r := last_unbinding quiet
  rw [Bool.eq_iff_iff]
  constructor
  · exact valid_before same
  · intro valid
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    refine Creation.valid_push last valid e same (fun ev h => ?_) (Creation.completes_none calm)
    rw [Creation.inv_none none_] at h
    cases h

/-- A reference put into one root leaves those of the others as they were. -/
theorem valid_after_bind {q : Root} {ts : List Place} {b : RefSupport} (kind : e.kind = .refBind q ts b)
    (other : q ≠ r) : refValid (t.push e) r = refValid t r := by
  have same : lastBind (t.push e) r = lastBind t r := by
    rw [Creation.last_push, kind]
    simp [other]
  have none_ : invEvOf (fun _ => none) e = none := by
    simp [invEvOf, kind]
  rw [Bool.eq_iff_iff]
  constructor
  · exact valid_before same
  · intro valid
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    refine Creation.valid_push last valid e same (fun ev h => ?_)
      (Creation.completes_none fun o ends => by simp [kind] at ends)
    rw [Creation.inv_none none_] at h
    cases h

end Trace

/-- A reference valid after events that put none into its root was valid before
them, and no event among them that binds nothing ends it. -/
theorem valid_since {r : Root} : ∀ (new : List Event) (t : History),
    (∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b → q ≠ r) → refValid (t ++ new.toArray) r = true →
      refValid t r = true ∧ ∀ i ts base, lastBind t r = some (i, ts, base) → ∀ e ∈ new, Unbinding e →
        Spares r ts base e ∧ completesState r ts base e = false
  | [], t, _, valid => ⟨by simpa using valid, fun _ _ _ _ _ mem => by cases mem⟩
  | e :: new, t, apart, valid => by
    rw [ConsumeKeeps.append_cons_toArray] at valid
    obtain ⟨old, rest⟩ := valid_since new (t.push e) (fun x hx => apart x (List.mem_cons_of_mem _ hx)) valid
    by_cases quiet : Unbinding e
    · have same : lastBind (t.push e) r = lastBind t r := last_unbinding quiet
      obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid old
      have before := same.symm.trans last
      obtain ⟨valid', spares⟩ := valid_of_push before quiet old
      refine ⟨valid', fun j us c last' x hx plain => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [before] at last'
        cases last'
        exact spares
      · exact rest j us c (same.trans last') x hx plain
    · have binds : ∃ q ts b, e.kind = .refBind q ts b :=
        Classical.byContradiction fun none_ => quiet fun q ts b kind => none_ ⟨q, ts, b, kind⟩
      obtain ⟨q, us, c, kind⟩ := binds
      have other := apart e List.mem_cons_self q us c kind
      have same : lastBind (t.push e) r = lastBind t r := by
        rw [Creation.last_push, kind]
        simp [other]
      refine ⟨(valid_after_bind kind other).symm.trans old, fun j vs d last' x hx plain => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (quiet plain).elim
      · exact rest j vs d (same.trans last') x hx plain

/-- Which references are valid after the event of a change of the store at
`p`, and after that of the reference it puts there, if any. What the change does
to a reference may be shown from what the store holds. -/
theorem historyAfter_of_held {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {st : State σ}
    {a a' : ArrivalAt σ} {t : History} (before : a.history = hist t) (tied : BoundLast st a t) {p : Place}
    {h : Option Held} {ev : InvEv Place Root} {t' : History} (after : a'.history = hist t')
    (others : ∀ (q : Place) (held : Held) (act : ActId) (x : String), q ≠ p → a.store.get? q = some held →
      held.targets.isNone = false → q.path = [] → q.root = .binding act x →
      (refValid t q.root = true → ∃ i, lastBind t q.root = some (i, held.targets.getD [], held.support)) →
      refValid t' q.root = (refValid t q.root && !held.endedBy ev))
    (here : ∀ held, h = some held → held.targets.isNone = false → p.path = [] →
      (∃ act x, p.root = .binding act x) ∧ refValid t' p.root = true) :
    historyAfter st a a' p h ev = true := by
  simp only [historyAfter, validAfter, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  refine ⟨fun r hr q hq => ?_, ?_⟩
  · by_cases same : q = p
    · exact .inl same
    refine .inr fun held there => ?_
    cases owned : held.targets.isNone with
    | true => exact .inl rfl
    | false =>
      obtain ⟨whole, ⟨act, x, root⟩, last⟩ := tied r hr q hq held there owned
      refine .inr ?_
      have now := others q held act x same there owned whole root last
      rw [root] at now ⊢
      rw [before, after, (reads t (.binding act x)).1, (reads t' (.binding act x)).1, now]
  · cases path : p.path.isEmpty with
    | false => exact .inl rfl
    | true =>
      refine .inr fun held is => ?_
      cases owned : held.targets.isNone with
      | true => exact .inl rfl
      | false =>
        obtain ⟨⟨act, x, root⟩, valid⟩ := here held is owned (List.isEmpty_iff.mp path)
        refine .inr ?_
        rw [root] at valid ⊢
        rw [after, (reads t' (.binding act x)).1, valid]

/-- The same where what the change does to a reference does not depend on the
store. -/
theorem historyAfter_of_trace {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {st : State σ}
    {a a' : ArrivalAt σ} {t : History} (before : a.history = hist t) (tied : BoundLast st a t) {p : Place}
    {h : Option Held} {ev : InvEv Place Root} {t' : History} (after : a'.history = hist t')
    (others : ∀ (q : Place) (held : Held) (act : ActId) (x : String), q ≠ p → q.path = [] → q.root = .binding act x →
      (refValid t q.root = true → ∃ i, lastBind t q.root = some (i, held.targets.getD [], held.support)) →
      refValid t' q.root = (refValid t q.root && !held.endedBy ev))
    (here : ∀ held, h = some held → held.targets.isNone = false → p.path = [] →
      (∃ act x, p.root = .binding act x) ∧ refValid t' p.root = true) :
    historyAfter st a a' p h ev = true :=
  historyAfter_of_held reads before tied after (fun q held act x ne _ _ => others q held act x ne) here

/-- The trace after a write of `v` at `p`, by a strand. -/
theorem historyAfter_write {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {st : State σ}
    {a a' : ArrivalAt σ} {t : History} (before : a.history = hist t) (tied : BoundLast st a t) {p : Place} {v : Held}
    {c : Access} (write : c.kind = .write) (place : c.place = p) (s o : StrandId)
    (root : v.targets.isNone = false → p.path = [] → ∃ act x, p.root = .binding act x)
    (after : a'.history = hist (Creation.appendEvents t s o ((RowEvent.ofWrite c p v).map RowEvent.toEvKind))) :
    historyAfter st a a' p (some v) (.write p) = true := by
  have kind : ∀ subject, invEvOf (fun _ => none) (⟨s, .access c, o, false⟩ : Event) subject = some (.write p) := by
    simp [invEvOf, write, place]
  have quiet : Unbinding (⟨s, .access c, o, false⟩ : Event) := fun _ _ _ h => nomatch h
  refine historyAfter_of_trace reads before tied after ?_ ?_
  · intro q held act x ne whole _ last
    unfold RowEvent.ofWrite
    split
    · rename_i ts at_ _
      have apart : p.root ≠ q.root := by
        intro same
        apply ne
        cases p
        cases q
        simp_all
      simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, Creation.append_cons, Creation.append_nil]
      rw [valid_after_bind rfl apart]
      exact valid_after_change last (kind _) quiet rfl
    · simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, Creation.append_cons, Creation.append_nil]
      exact valid_after_change last (kind _) quiet rfl
  · intro held is refers whole
    cases is
    refine ⟨root refers whole, ?_⟩
    cases targets : v.targets with
    | none => simp [targets] at refers
    | some ts =>
      simp only [RowEvent.ofWrite, whole, targets, List.map_cons, List.map_nil, RowEvent.toEvKind,
        Creation.append_cons, Creation.append_nil]
      exact refValid_push_bind _ _ rfl

/-- The trace after a consumption at `p`, by a strand. -/
theorem historyAfter_consume {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {st : State σ}
    {a a' : ArrivalAt σ} {t : History} (before : a.history = hist t) (tied : BoundLast st a t) {p : Place}
    {c : Access} (consume : c.kind = .consume) (plain : c.updateTarget = false) (immediate : c.deferred = []) (place : c.place = p) (s o : StrandId)
    (after : a'.history = hist (Creation.appendEvents t s o [.access c])) :
    historyAfter st a a' p none (.consume p) = true := by
  have kind : ∀ subject, invEvOf (fun _ => none) (⟨s, .access c, o, false⟩ : Event) subject = some (.consume p) := by
    intro subject
    cases subject <;> simp [invEvOf, consume, plain, immediate, place]
  refine historyAfter_of_trace reads before tied after ?_ fun _ h => nomatch h
  intro q held act x _ _ _ last
  rw [Creation.append_cons, Creation.append_nil]
  exact valid_after_change last (kind _) (fun _ _ _ h => nomatch h) rfl

/-- The trace after the end of the scope of the binding `root` stands for. -/
theorem historyLeft_of_trace {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {st : State σ}
    {a a' : ArrivalAt σ} {t : History} (before : a.history = hist t) (tied : BoundLast st a t) {root : String}
    {act : ActId} {x : String} (place : a.place root = some ⟨.binding act x, []⟩)
    (apart : ∀ r ∈ st.roots, r.1 ≠ root → ∀ q, a.place r.1 = some q → q.path = [] → q.root ≠ .binding act x)
    (s o : StrandId) (after : a'.history = hist (t.push ⟨s, .scopeEnd [.binding act x], o, false⟩)) :
    historyLeft st a a' root = true := by
  simp only [historyLeft, validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro r hr q hq
  by_cases same : r.1 = root
  · exact .inl same
  refine .inr fun held there => ?_
  cases owned : held.targets.isNone with
  | true => exact .inl rfl
  | false =>
    obtain ⟨whole, ⟨act', y, at_⟩, last⟩ := tied r hr q hq held there owned
    have other := apart r hr same q hq whole
    refine .inr ?_
    have kind : ∀ subject, invEvOf (fun _ => none) (⟨s, .scopeEnd [.binding act x], o, false⟩ : Event) subject =
        some (.scopeEnd (a.leaving root)) := by
      simp [invEvOf, ArrivalAt.leaving, place]
    have now := valid_after_change last (kind _) (fun _ _ _ h => nomatch h)
      (by simp [ArrivalAt.leaving, place]; first | exact other | exact fun e => other e.symm)
    rw [at_] at now ⊢
    rw [before, after, (reads t (.binding act' y)).1, (reads _ (.binding act' y)).1, now]

end DescribeProof
end Kernel
