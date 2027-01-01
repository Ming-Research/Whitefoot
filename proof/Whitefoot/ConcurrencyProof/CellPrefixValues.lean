module

public import Whitefoot.DescribeProof.Forms.Holding
public import Whitefoot.ConcurrencyProof.CellTransfer

/-! # Type each edit using only the earlier instructions [PAR-4]

An operand is checked against the old value in the store immediately
before this put. The last value of the row is never used as an input.
-/

@[expose] public section


namespace Kernel.CellWriteValues

open Varied FrameStep

variable {P : Type} {r : StrandReach} {start row : Row P} {initial s final : Store}
  {acc events : List RowEvent} {ctl : Control P}
  {q : Place} {F : Family} {T : Owned → Prop} {w : Option Held}

/-- Only the information needed for type preservation. An existential
operand here does not identify a source expression. Retain the stronger
`Delivery` alongside this projection for comparison of executions. -/
def Supplied (F : Family) (T : Owned → Prop) (old w : Option Held) : Prop :=
  match F with
  | .mark v => w = some (.owned v)
  | .op _ op => ∃ u d v left spelling, old = some (.owned u) ∧
      Combines left (tableOperation spelling []) op T ∧
      tableOperation spelling [] (pairOf left u d) = .ok v ∧ w = some (.owned v)

/-- Project a source operation at its exact write index. The evaluation
is the same one that supplied the operand, in its original order. -/
theorem suppliedAtEdit {i : Nat} {left : Bool} {eval : List Owned → Except String Owned}
    {E : Row Held} {old temp : Place} {u d identity : Owned} {op : Owned → Owned → Owned}
    {mid saved : Store} {es : List RowEvent} {spelling : String}
    {a : CellDelivery.Assignment}
    (instruction : a.Matches r start ctl left eval E old q temp)
    (delivery : CellDelivery.Delivery r initial final events left eval E old q temp
      u d op T mid saved es)
    (edit : At r start initial final events ctl i q w)
    (rule : Combines left eval op T)
    (table : eval = tableOperation spelling []) :
    Supplied (.op identity op) T (saved.get? q) w := by
  subst eval
  exact ⟨u, d, op u d, left, spelling, delivery.unchanged, rule, delivery.result,
    (delivery.atEdit instruction edit).2.1⟩

def Classifies (r : StrandReach) (start : Row P) (initial : Store)
    (q : Place) (F : Family) (T : Owned → Prop) : Prop :=
  ∀ {row s acc a added next t}, RowPrefix r start initial row s acc →
    RowAdvance r row s a added next t → a.writes = true → a.place.overlaps q = true →
    a.place = q ∧ a.kind ≠ .consume ∧
      ∀ w, Installs row s a w → Supplied F T (s.get? q) w

private theorem prefixLookup (path : RowPrefix r start initial row s acc)
    (quiet : ∀ a ∈ RowEvent.accesses acc, a.writes = true → a.place.overlaps q = false) :
    s.get? q = initial.get? q := by
  induction path with
  | entry => rfl
  | @step row s acc a added next t prior move ih =>
    rw [RowEvent.accesses_append, move.one_access] at quiet
    have before := ih fun b hb => quiet b (List.mem_append_left _ hb)
    rcases effect move with rfl | ⟨_, _, put, write, _⟩
    · exact before
    exact (get?_put_apart put (quiet a (by simp) write)).trans before

private theorem installedPut {a : Access} {added : List RowEvent} {next : Row P} {t : Store}
    (move : RowAdvance r row s a added next t) (inst : Installs row s a w) :
    s.put a.place w = some t ∧ (w = none → a.kind = .consume) := by
  cases move with
  | read => cases inst
  | consume ha _ _ put =>
    change w = none at inst
    exact ⟨by rwa [inst], fun _ => by rw [ha]⟩
  | @write _ v _ _ _ _ _ _ put =>
    change w = some v at inst
    subst w
    exact ⟨put, nofun⟩
  | claim _ _ get update put =>
    obtain ⟨_, v, old, supplied, rfl⟩ := inst
    cases get.symm.trans old
    cases update.symm.trans supplied
    exact ⟨put, nofun⟩

/-- A successful row fixes every earlier instruction. Locate the final
write by its event index before using the initial value as its operand. -/
theorem classifyFinal (run : execRow r start initial [] = .ok final events ctl)
    (last : CellDelivery.FinalWrite q events)
    (supply : ∀ i w, At r start initial final events ctl i q w →
      Supplied F T (initial.get? q) w) :
    Classifies r start initial q F T := by
  intro row s acc a added next t path move write hit
  have tail := (FormsProof.prefix_runs (RowPrefix.step path move)).symm.trans run
  have mem := ReplayRows.mem_of_run (x := a) tail (by rw [move.one_access]; simp)
  obtain ⟨place, kind⟩ := last.exact a mem write hit
  refine ⟨place, kind, ?_⟩
  intro w inst
  obtain ⟨put, clear⟩ := installedPut move inst
  rw [place] at put
  have edit : At r start initial final events ctl acc.length q w :=
    ⟨row, s, acc, a, added, next, t, path, rfl, move, tail, place, inst, put, write, clear⟩
  obtain ⟨prior, log, quiet⟩ := last
  obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ tail
  obtain ⟨v, rest, first⟩ := move.starts
  have lower : prior.length ≤ acc.length := by
    apply Nat.le_of_not_gt
    intro early
    have seen : events[acc.length]? = some (.access a v) := by
      rw [eq, first, List.append_assoc]
      simp
    rw [log, List.getElem?_append_left early] at seen
    cases (quiet a (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? seen, rfl⟩) write).symm.trans hit
  rw [List.append_assoc] at eq
  have size := congrArg List.length (eq.symm.trans log)
  simp only [first, List.length_append, List.length_cons, List.length_nil] at size
  have same := List.append_inj_left (eq.symm.trans log) (by omega)
  rw [prefixLookup (q := q) path (by rw [same]; exact quiet)]
  exact supply _ _ edit

theorem classifyMark {v : Owned} (run : execRow r start initial [] = .ok final events ctl)
    (last : CellDelivery.FinalWrite q events) (value : final.get? q = some (.owned v)) :
    Classifies r start initial q (.mark v) T :=
  classifyFinal (F := .mark v) (T := T) run last fun _ _ edit => (last.installed edit).trans value

theorem classifyOperation {left : Bool} {eval : List Owned → Except String Owned}
    {E : Row Held} {old temp : Place} {u d identity : Owned} {op : Owned → Owned → Owned}
    {mid saved : Store} {es : List RowEvent} {spelling : String}
    (run : execRow r start initial [] = .ok final events ctl)
    {a : CellDelivery.Assignment}
    (instruction : a.Matches r start ctl left eval E old q temp)
    (delivery : CellDelivery.Delivery r initial final events left eval E old q temp
      u d op T mid saved es)
    (get : initial.get? q = some (.owned u)) (rule : Combines left eval op T)
    (table : eval = tableOperation spelling []) :
    Classifies r start initial q (.op identity op) T := by
  apply classifyFinal run delivery.finalWrite
  intro i w edit
  rw [get, ← delivery.unchanged]
  exact suppliedAtEdit instruction delivery edit rule table

theorem suppliedValue {old : Option Held} (law : F.Lawful T)
    (mark : ∀ v, F = .mark v → T v) (held : F.Holds T old) (src : Supplied F T old w) :
    ∃ v, w = some (.owned v) ∧ T v := by
  cases F with
  | mark v => exact ⟨v, src, mark v rfl⟩
  | op e op =>
    obtain ⟨u, d, v, _, _, rfl, rule, result, eq⟩ := src
    have td := rule.operand u d v held result
    cases result.symm.trans (rule.value u d held td)
    exact ⟨_, eq, law.2.1 u d held td⟩

theorem prefixHolds (law : F.Lawful T) (mark : ∀ v, F = .mark v → T v)
    (first : F.Holds T (initial.get? q)) (source : Classifies r start initial q F T)
    (path : RowPrefix r start initial row s acc) : F.Holds T (s.get? q) := by
  induction path with
  | entry => exact first
  | @step row s acc a added next t prior move ih =>
    rcases effect move with rfl | ⟨w, installed, put, write, _⟩
    · exact ih
    cases hit : a.place.overlaps q with
    | false => rwa [get?_put_apart put hit]
    | true =>
      obtain ⟨eq, _, supplied⟩ := source prior move write hit
      obtain ⟨v, rfl, typed⟩ := suppliedValue law mark ih (supplied w installed)
      rw [eq] at put
      rw [StateProof.get?_put_self put]
      cases F with
      | mark => exact True.intro
      | op => exact typed

/-- Classify the put before considering the control that follows the row.
This also applies to a row returning results to a caller. -/
theorem At.overlap {i : Nat} {p : Place}
    (edit : At r start initial final events ctl i p w)
    (law : F.Lawful T) (mark : ∀ v, F = .mark v → T v)
    (first : F.Holds T (initial.get? q)) (source : Classifies r start initial q F T)
    (hit : p.overlaps q = true) :
    p = q ∧ ∃ v, w = some (.owned v) ∧ T v := by
  obtain ⟨_, _, _, b, _, _, _, prior, _, move, _, eq, installed, _, writes, _⟩ := edit
  rw [← eq] at hit
  obtain ⟨place, _, supply⟩ := source prior move writes hit
  exact ⟨eq.symm.trans place, suppliedValue law mark (prefixHolds law mark first source prior)
    (supply w installed)⟩

/-- Retain the occurrence in the step even when other writes have exactly
the same access record. -/
theorem At.typed {i : Nat} {logEvents : List Event}
    (edit : At r start initial final events ctl i q w)
    (log : Logged events logEvents) (law : F.Lawful T) (mark : ∀ v, F = .mark v → T v)
    (first : F.Holds T (initial.get? q)) (source : Classifies r start initial q F T) :
    ∃ e a v, logEvents[i]? = some e ∧ e.kind = .access a ∧ a.place = q ∧
      a.writes = true ∧ w = some (.owned v) ∧ T v := by
  obtain ⟨e, a, found, kind, place, write, _⟩ := edit.logged log
  have hit : q.overlaps q = true := by rw [Place.overlaps, ov_covers_refl]; rfl
  obtain ⟨_, v, value, typed⟩ := edit.overlap law mark first source hit
  exact ⟨e, a, v, found, kind, place, write, value, typed⟩

theorem repeatedEdits {logEvents : List Event}
    (run : execRow r start initial [] = .ok final events ctl)
    (log : Logged events logEvents) (law : F.Lawful T) (mark : ∀ v, F = .mark v → T v)
    (first : F.Holds T (initial.get? q)) (source : Classifies r start initial q F T) :
    Edits (fun p w => FrameStep.WrittenAt logEvents p w ∧ (p = q → ∃ v, w = some (.owned v) ∧ T v))
      q.root initial final := by
  apply typedEdits run q T logEvents log
  intro i value edit
  obtain ⟨_, _, v, _, _, _, _, eq, typed⟩ := edit.typed log law mark first source
  exact ⟨v, eq, typed⟩

/-- Check accesses independently of edits, including a claim which
recorded a write but did not replace its operand. -/
theorem exactAccesses (run : execRow r start initial [] = .ok final events ctl)
    (source : Classifies r start initial q F T) : CellDelivery.Exact q events := by
  refine execRow_induction r start initial final events ctl run
    (fun _ es => CellDelivery.Exact q es) (by simp [CellDelivery.Exact, RowEvent.accesses]) ?_
  intro instr u before access added next t prior move _ ih a mem write hit
  rw [RowEvent.accesses_append, move.one_access] at mem
  rcases List.mem_append.mp mem with earlier | last
  · exact ih a earlier write hit
  cases List.mem_singleton.mp last
  obtain ⟨place, kind, _⟩ := source prior move write hit
  exact ⟨place, kind⟩

theorem repeatedStep {C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    {y : StrandId} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    (reach : Reaches c env (Machine.start c) m)
    (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (idle : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (run : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok final events ctl)
    (transfer : Transfers ctl) (law : F.Lawful T) (mark : ∀ v, F = .mark v → T v)
    (first : F.Holds T (m.store.get? q))
    (source : Classifies st.reach (Code.rowAt c f.point f.act) m.store q F T) :
    (∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps q = true → a.place = q ∧ a.kind ≠ .consume) ∧
    (∀ i w, At st.reach (Code.rowAt c f.point f.act) m.store final events ctl i q w →
      ∃ e a v, (stepEvents m n)[i]? = some e ∧ e.kind = .access a ∧ a.place = q ∧
        a.writes = true ∧ w = some (.owned v) ∧ T v) ∧
    Edits (fun p w => FrameStep.WrittenAt (stepEvents m n) p w ∧
      (p = q → ∃ u, w = some (.owned u) ∧ T u)) q.root m.store n.store := by
  obtain ⟨store, log, accesses⟩ := CellDelivery.transferStep reach step look idle mode frames run transfer
  refine ⟨fun e he a ha => (exactAccesses run source).recorded (accesses e he a ha),
    fun _ _ edit => edit.typed log law mark first source, ?_⟩
  rw [store]
  exact repeatedEdits run log law mark first source

#print axioms classifyMark
#print axioms classifyOperation
#print axioms suppliedAtEdit
#print axioms repeatedStep
#print axioms At.typed
#print axioms repeatedEdits

end Kernel.CellWriteValues
