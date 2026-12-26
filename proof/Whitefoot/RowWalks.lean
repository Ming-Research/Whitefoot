import Whitefoot.SafetyPremises
import Whitefoot.RowPrefix
import Whitefoot.OwnProofs.Store

/-!
# A part of a row, and the call a row makes in place (part L8)

A row evaluates an expression or finds a place by a walk (`Walks`). Where the
expression of a statement is a call that enters no body, its walk is the whole
of the call: the operands are read, the operation gives its result, and the
row goes on to what the statement does with it, which can read more places and
write one [SET-1]. `CalledInPlace` names the moment between the two, with the
store and the records of the walk alone. What the arguments of such a call
gave, the machine in which it ended and the acts that follow it are all said of
that moment (`ArgumentsGiven`, `CallEnds`, `EdgeFrom`).
-/

namespace Kernel

/-- How a walk ends: it gives a value, with the store and the events by then,
or the row stops in it. -/
inductive WalkEnd (α : Type) where
  | gives (store : Store) (events : List RowEvent) (x : α)
  | stops (why : String)

/-- A part `W` of a row, which goes on with the value it finds, ends as `e`
says from the store `s`, whatever the row does after it. -/
def Walks {α Q : Type} (r : StrandReach) (s : Store) (W : (α → Row Q) → Row Q) : WalkEnd α → Prop
  | .gives s' events x => ∀ k acc, execRow r (W k) s acc = execRow r (k x) s' (acc ++ events)
  | .stops why => ∀ k acc, execRow r (W k) s acc = .stuck why

/-- The references of the state's roots that are valid at the arrival are
exactly those valid after the records `acc` of the strand's row. -/
def ValidAs {P : Type} {σ : StateSetting} (m : Machine P) (s : StrandId) (act : ActId) (acc : List RowEvent)
    (st : State σ) (a : ArrivalAt σ) : Prop :=
  ∀ r ∈ st.roots, σ.refValid a.history (.binding act r.1) =
    Kernel.refValid (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding act r.1)

/-- What the row of a statement evaluates at a point (`sourceRowWith`): the
statement, or the one over held values where it moved a part first, with the
names its places are found by and the fuel of its walks. -/
def statementRead (f : SourceFn) (pt : SourcePt) : Option (Tree × List (String × String) × Nat) :=
  (posInfo f pt.pos).map fun pi =>
    match partMove? pi.scope pi.stmt with
    | none => (pi.stmt, pi.scope, pi.fuel)
    | some m => (m.stmt, m.names pt.pos ++ pi.scope, pi.fuel)

/-- The row of frame `f`, executed in the machine `m` by strand `s`, begins
with a call of `callee` that enters no body, and evaluated from there alone the
call gives `r`, the store `store` and the records `events`. The call is the
first expression of the statement at the frame's point. The row then goes on
from that store and after those records, which are the first of its own
(`CalledInPlace.first`). -/
def CalledInPlace (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (callee : String) (store : Store) (events : List RowEvent) (r : Owned) : Prop :=
  ∃ strand fn stmt scope fuel e k,
    m.strand? s = some strand ∧ (R.source src).fn? f.point.fn = some fn ∧
    statementRead fn f.point = some (stmt, scope, fuel) ∧ (rowExprs stmt).head? = some e ∧
    (∃ dc, declaredCall? (R.params src) (R.stateParams src) (R.source src) e = some dc ∧ dc.enters = false ∧
      dc.callee = callee) ∧
    Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct scope fuel e k ∧
    Walks (Q := SourcePt) strand.reach m.store (withExpr (R.params src) (R.source src) f.readAct scope fuel e)
      (.gives store events (.owned r))

/-- A walk ends in one way. -/
theorem Walks.gives_same {α Q : Type} {r : StrandReach} {s : Store} {W : (α → Row Q) → Row Q} {mark : α → Control Q}
    (names : ∀ x y, mark x = mark y → x = y) {t t' : Store} {ev ev' : List RowEvent} {x x' : α}
    (one : Walks r s W (.gives t ev x)) (two : Walks r s W (.gives t' ev' x')) : t = t' ∧ ev = ev' ∧ x = x' := by
  have one := one (fun x => .finish (mark x)) []
  have two := two (fun x => .finish (mark x)) []
  rw [one] at two
  simp only [execRow, List.nil_append, RowResult.ok.injEq] at two
  exact ⟨two.1, two.2.1, names _ _ two.2.2⟩

section Called

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {callee : String} {store : Store} {events : List RowEvent} {r : Owned}

/-- A row makes one call in place, which ends in one way. -/
theorem CalledInPlace.same (h : CalledInPlace R src m s f callee store events r) {callee' : String} {store' : Store}
    {events' : List RowEvent} {r' : Owned} (h' : CalledInPlace R src m s f callee' store' events' r') :
    callee = callee' ∧ store = store' ∧ events = events' ∧ r = r' := by
  obtain ⟨strand, fn, stmt, scope, fuel, e, k, at_, fn_, read, first, ⟨dc, declared, _, rfl⟩, _, walk⟩ := h
  obtain ⟨_, _, _, _, _, _, _, at_', fn_', read', first', ⟨dc', declared', _, rfl⟩, _, walk'⟩ := h'
  cases at_.symm.trans at_'
  cases fn_.symm.trans fn_'
  cases read.symm.trans read'
  cases first.symm.trans first'
  cases declared.symm.trans declared'
  obtain ⟨one, two, three⟩ := walk.gives_same (mark := fun h => .endExecution "" [] h)
    (fun x y eq => by simpa only [Control.endExecution.injEq, true_and, and_true] using eq) walk'
  exact ⟨rfl, one, two, by cases three; rfl⟩

/-- The records of a call made in place are the first of its row's. -/
theorem CalledInPlace.first (h : CalledInPlace R src m s f callee store events r) {strand : Strand SourcePt}
    (at_ : m.strand? s = some strand) {store' : Store} {events' : List RowEvent} {c : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store' events' c) :
    events <+: events' := by
  obtain ⟨_, _, _, _, _, _, k, at_', _, _, _, _, eq, walk⟩ := h
  cases at_.symm.trans at_'
  have walk := walk k []
  rw [eq, walk] at row
  obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ row
  exact ⟨more, by rw [eq, List.nil_append]⟩

end Called

end Kernel
