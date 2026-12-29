import Whitefoot.SafetyProof.MemberControl
import Whitefoot.SafetyProof.MemberControlOrder
import Whitefoot.ConcurrencyProof.StepEvents

namespace Kernel.MemberEntry
open StepUses SerialMemberCalls SerialRowShared CallProof ReplaySides

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {y : StrandId}
  {st : Strand P} {f : Frame P} {ctl : Control P} {accs : List Access} {eff es : List Effect}

/-- A call binds its parameters, a nested site binds its in-order
members, and a first-frame return has no result writes. -/
private theorem silentControl (first : f.act = (st.id, 0))
    (ready : ControlReady env m st f ctl) (other : goesOn ctl = none)
    (ok : applyControl env.solo m st f [] ctl accs eff = .next n es) :
    Adds Still m n := by
  have h := Adds.refl (R := Still) m
  cases ctl
  case call =>
    simp only [applyControl] at ok
    cases ok
    exact (((h.store _).emit (bindEvents_still _ _)).counts _ _).set _
  case ret =>
    obtain ⟨children, dest, held, free⟩ := ready
    simp [applyControl, children, dest, held, free, Machine.lastReturn_first first] at ok
    split at ok
    · cases ok
      exact Adds.emit (h.finish _) fun k hk => still_one hk ⟨fun _ e => nomatch e, fun _ e => nomatch e⟩
    · cases ok
      exact h.set _
  case overlap =>
    simp only [applyControl, Env.solo, Env.unordered, Env.inOrder, Bool.false_eq_true, ↓reduceIte] at ok
    cases ok
    refine Adds.set (Adds.same (u := Machine.noteLaunch _ _ _ _) (Adds.emit ?_ ?_) rfl) _
    · refine Adds.same h ?_
      exact (inOrderTrace _ _ _ _ _).trans rfl
    · intro k hk
      obtain ⟨⟨g, entry, args⟩, _, member⟩ := List.mem_flatMap.mp hk
      exact bindEvents_still _ _ _ member
  case host _ _ waits => cases waits <;> first | cases other | cases ready
  all_goals first | cases other | cases ready

/-- The ordinal counts only accesses, unlike the absolute trace position. -/
def ordinal (m n : Machine P) (i : Nat) : Nat :=
  (accessesOf ((stepEvents m n).take (i - m.trace.size))).length

private theorem atOrdinal {xs : List Event} {i : Nat} {e : Event} {a : Access}
    (seen : xs[i]? = some e) (kind : e.kind = .access a) :
    (accessesOf xs)[(accessesOf (xs.take i)).length]? = some a := by
  induction xs generalizing i with
  | nil => simp at seen
  | cons x xs ih =>
    cases i with
    | zero =>
      obtain rfl : x = e := Option.some.inj seen
      simp [accessesOf, kind, access?]
    | succ i =>
      have rest := ih (i := i) seen
      unfold accessesOf at *
      cases h : access? x.kind <;> simp [List.filterMap_cons, h, rest]

/-- The creation's first write installs the new root directly. Every
other destination is relocated from the operand at the very same index. -/
def relocate (st : Strand P) (ctl : Control P) (i : Nat) (p : Place) : Place :=
  match ctl, i with
  | .create .., 0 => p
  | _, _ => st.reached p

theorem originalWrite {o : StrandId} {count : Counts} {i : Nat} {x : Place × Held}
    (here : (SerialRowStore.writes env st.reached o count ctl)[i]? = some x) :
    ∃ p, (SerialRowStore.writes env id o count ctl)[i]? = some (p, x.2) ∧ x.1 = relocate st ctl i p := by
  cases ctl
  case create =>
    cases i with
    | zero => cases here; exact ⟨_, rfl, rfl⟩
    | succ i =>
      cases i <;> cases here
      exact ⟨_, rfl, rfl⟩
  case host fn args waits d ds next =>
    let change := fun z : Place × Held => (st.reached z.1, z.2)
    have eq : SerialRowStore.writes env st.reached o count (.host fn args waits d ds next) =
        (SerialRowStore.writes env id o count (.host fn args waits d ds next)).map change := by
      simp [SerialRowStore.writes, List.zip_map_left, change]
    rw [eq, List.getElem?_map] at here
    obtain ⟨⟨p, v⟩, at_i, rfl⟩ := Option.map_eq_some_iff.mp here
    exact ⟨p, at_i, rfl⟩
  case input | share =>
    cases i <;> cases here
    exact ⟨_, rfl, rfl⟩
  all_goals simp [SerialRowStore.writes] at here

def instruction : Row P → Option Place
  | .read p _ | .consume p _ _ | .write p _ _ | .claim p _ _ => some p
  | _ => none

theorem operand {r : StrandReach} {row next : Row P} {s t : Store} {added : List RowEvent} {a : Access}
    (move : RowAdvance r row s a added next t) :
    ∃ p, instruction row = some p ∧ a.place = p.redirectBy r.redirect := by
  cases move <;> subst a <;> exact ⟨_, rfl, rfl⟩

/-- One specific instruction, including every preceding record and the
store on each side of this instruction. -/
def RowCause (r : StrandReach) (start : Row P) (initial : Store) (evs : List RowEvent)
    (i : Nat) (a : Access) : Prop :=
  ∃ row s acc added next t rest p,
    RowPrefix r start initial row s acc ∧ RowAdvance r row s a added next t ∧
    (RowEvent.accesses acc).length = i ∧ evs = (acc ++ added) ++ rest ∧
    instruction row = some p ∧ a.place = p.redirectBy r.redirect

/-- A control's writes start at the post-row machine. Both the unredirected
and physical lists are indexed before inspecting any place. -/
def ControlCause (env : Env) (m n : Machine P) (st : Strand P) (f : Frame P)
    (ctl : Control P) (i : Nat) (a : Access) : Prop :=
  let ws := SerialRowStore.writes env st.reached f.origin (m.counts f.origin) ctl
  ∃ p x u v, ws[i]? = some x ∧
    (SerialRowStore.writes env id f.origin (m.counts f.origin) ctl)[i]? = some (p, x.2) ∧
    x.1 = relocate st ctl i p ∧ a = writeAt x.1 ∧
    Puts m.store (ws.take i) u ∧ u.placeExists x.1 = true ∧
    u.put x.1 (some x.2) = some v ∧ Puts v (ws.drop (i+1)) n.store

theorem ordered {s : Store} {evs : List RowEvent} {start : Row P} {r : StrandReach}
    {initial : Store} {i : Nat} {a : Access}
    (path : RowPrefix r start initial (.finish ctl) s evs)
    (first : f.act = (st.id, 0)) (record : m.record = true)
    (ready : ControlReady env m st f ctl)
    (ok : applyControl env.solo m st f [] ctl accs eff = .next n es) :
    ∃ ks, Lists m n ks ∧
      ((RowEvent.accesses evs ++ ks.filterMap access?)[i]? = some a →
        RowCause r start initial evs i a ∨
        ((RowEvent.accesses evs).length ≤ i ∧
          ControlCause env.solo m n st f ctl (i - (RowEvent.accesses evs).length) a)) := by
  have early (here : (RowEvent.accesses evs)[i]? = some a) : RowCause r start initial evs i a := by
    obtain ⟨row, u, acc, b, added, next, v, rest, pre, move, idx, eq⟩ :=
      CutRow.cut_at path (List.getElem?_eq_some_iff.mp here).1
    have got := (CutRow.access_made move eq).1
    rw [idx, here] at got
    cases got
    obtain ⟨p, ins, place⟩ := operand move
    exact ⟨_, _, _, _, _, _, _, p, pre, move, idx, eq, ins, place⟩
  cases goes : goesOn ctl with
  | none =>
    obtain ⟨xs, tr, still⟩ := silentControl first ready goes ok
    have empty : (xs.map (·.kind)).filterMap access? = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro k hk
      obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hk
      have no := (still e mem).access
      cases h : e.kind <;> first | rfl | exact (no _ h).elim
    refine ⟨_, ⟨xs, tr, rfl⟩, fun here => .inl (early ?_)⟩
    rwa [empty, List.append_nil] at here
  | some next =>
    obtain ⟨k, rel⟩ := next
    obtain ⟨ks, events, eq⟩ := controlOrder goes record ok
    refine ⟨ks, events, fun here => ?_⟩
    by_cases lt : i < (RowEvent.accesses evs).length
    · rw [List.getElem?_append_left lt] at here
      exact .inl (early here)
    have le := Nat.le_of_not_gt lt
    rw [List.getElem?_append_right le, eq, List.getElem?_map] at here
    obtain ⟨x, hit, rfl⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨p, raw, loc⟩ := originalWrite hit
    obtain ⟨u, v, pre, live, put, post⟩ := (SerialRowStore.control_wrote goes record ok).puts.atIndex hit
    exact .inr ⟨le, p, x, u, v, hit, raw, loc, rfl, pre, live, put, post⟩

end Kernel.MemberEntry
