import Whitefoot.ConcurrencyProof.CellRows
import Whitefoot.CellStatements

/-! # The row of a statement that accumulates a cell

The first row of an assignment that `cellWrite?` reads as an accumulation of its
target: of one by an operation, the old value and the operand in the order they
are written in, the operation, and the end of an assignment over a held value
(`accumulating_row`); of a mark, the write of the marked value alone
(`marking_row`). A member runs the same row with its names moved to the
activations they belong to (`row_accRow`).

An assignment that no statement follows has no end to go to. Its row never
finishes (`Dead`), so a step that is taken is not one of it.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L2's rows for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

namespace Kernel
namespace Varied

open Operand

variable {Q : Type}

/-! ## Rows that never finish -/

/-- A row that reaches no control, whatever it reads. -/
def Dead : Row Q → Prop
  | .read _ k => ∀ h, Dead (k h)
  | .consume _ k _ => ∀ h, Dead (k h)
  | .write _ _ n => Dead n
  | .claim _ _ k => ∀ h, Dead (k h)
  | .outside _ => True
  | .finish _ => False

theorem Dead.no {r : StrandReach} {R : Row Q} (dead : Dead R) {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control Q} : execRow r R s acc ≠ .ok s' evs ctl := by
  induction R generalizing s acc with
  | read p k ih =>
    intro ok
    simp only [execRow] at ok
    split at ok <;> try contradiction
    exact ih _ (dead _) ok
  | consume p k mark ih =>
    intro ok
    simp only [execRow] at ok
    split at ok <;> try contradiction
    exact ih _ (dead _) ok
  | write p v n ih =>
    intro ok
    simp only [execRow] at ok
    split at ok <;> try contradiction
    exact ih dead ok
  | claim p u k ih =>
    intro ok
    simp only [execRow] at ok
    split at ok <;> try contradiction
    split at ok
    · exact ih _ (dead _) ok
    · split at ok <;> try contradiction
      exact ih _ (dead _) ok
  | outside why =>
    intro ok
    cases ok
  | finish c => exact dead.elim

theorem Dead.graft {k : Held → Row Q} (dead : ∀ h, Dead (k h)) : ∀ R : Row Held, Dead (Operand.graft k R)
  | .read _ g => fun h => Dead.graft dead (g h)
  | .consume _ g _ => fun h => Dead.graft dead (g h)
  | .write _ _ n => Dead.graft dead n
  | .claim _ _ g => fun h => Dead.graft dead (g h)
  | .outside _ => True.intro
  | .finish (.goto h) => dead h
  | .finish (.call ..) => True.intro
  | .finish (.ret ..) => True.intro
  | .finish (.tail ..) => True.intro
  | .finish (.start ..) => True.intro
  | .finish (.join ..) => True.intro
  | .finish (.joinOne ..) => True.intro
  | .finish (.overlap ..) => True.intro
  | .finish (.create ..) => True.intro
  | .finish (.share ..) => True.intro
  | .finish (.close ..) => True.intro
  | .finish (.scopeExit ..) => True.intro
  | .finish (.atomicBegin ..) => True.intro
  | .finish (.atomicEnd ..) => True.intro
  | .finish (.host ..) => True.intro
  | .finish (.input ..) => True.intro
  | .finish (.endExecution ..) => True.intro

theorem Dead.operated {left : Bool} {eval : List Owned → Except String Owned} {k : Held → Row Q}
    (dead : ∀ v, Dead (k (.owned v))) (o h : Held) : Dead (operated left eval k o h) := by
  unfold Varied.operated
  split
  · unfold fromResult
    split
    · exact dead _
    · exact True.intro
  · exact True.intro

theorem Dead.accRow {left : Bool} {eval : List Owned → Except String Owned} {T : Place} {E : Row Held}
    {k : Held → Row Q} (dead : ∀ v, Dead (k (.owned v))) : Dead (accRow left eval T E k) := by
  unfold Varied.accRow
  split
  · exact fun o => Dead.graft (fun h => Dead.operated dead o h) E
  · exact Dead.graft (k := fun h => .read T fun o => Varied.operated false eval k o h)
      (fun h o => Dead.operated dead o h) E

/-! ## The row of a member -/

theorem operated_congr {left : Bool} {eval : List Owned → Except String Owned} {k k' : Held → Row Q}
    (same : ∀ v, k (.owned v) = k' (.owned v)) (o h : Held) :
    operated left eval k o h = operated left eval k' o h := by
  unfold operated
  split
  · unfold fromResult
    split
    · exact same _
    · rfl
  · rfl

theorem accRow_congr {left : Bool} {eval : List Owned → Except String Owned} {T : Place} {E : Row Held}
    {k k' : Held → Row Q} (same : ∀ v, k (.owned v) = k' (.owned v)) :
    accRow left eval T E k = accRow left eval T E k' := by
  unfold accRow
  rw [funext fun o => funext fun h => operated_congr (left := true) (eval := eval) same o h,
    funext fun o => funext fun h => operated_congr (left := false) (eval := eval) same o h]

theorem row_operated (w : MemberAt) (own : ActId) {left : Bool} {eval : List Owned → Except String Owned}
    {k : Held → Row SourcePt} (o h : Held) :
    w.row own (operated left eval k o h) = operated left eval (fun h => w.row own (k h)) o h := by
  unfold operated
  split
  · unfold fromResult
    split <;> rfl
  · rfl

theorem row_accRow (w : MemberAt) (own : ActId) {left : Bool} {eval : List Owned → Except String Owned} {T : Place}
    {E : Row Held} {k : Held → Row SourcePt} :
    w.row own (accRow left eval T E k) =
      accRow left eval (w.place own T) (w.operand own E) fun h => w.row own (k h) := by
  cases left with
  | true =>
    simp only [accRow, ↓reduceIte, MemberAt.row, row_graft, row_operated]
  | false =>
    simp only [accRow, Bool.false_eq_true, ↓reduceIte, row_graft, MemberAt.row, row_operated]

/-- The end of an assignment over a held value, in a member. -/
theorem row_displace (w : MemberAt) (own : ActId) {T O : Place} {C : Control SourcePt} (v : Owned)
    (transfer : ∀ e as rel, C ≠ .tail e as rel) :
    w.row own (displace id T O C (.owned v)) =
      displace (w.held own) (w.place own T) (w.place own O) (w.control own C) (.owned v) := by
  have last : w.row own (.finish C) = .finish (w.control own C) := by
    cases C with
    | tail e as rel => exact absurd rfl (transfer e as rel)
    | _ => rfl
  simp only [displace, MemberAt.row, last, id]
  rfl

/-! ## The row of the source -/

section Source

variable {prm : RowParams} {src : Source} {info : PosLookup} {mk : SourcePt → List Passed → Q} {act : ActId}
  {scope : List (String × String)}

/-- The assignment `wholeSet?` reads. -/
theorem wholeSet_some {s : Tree} {x : String} {e : Tree} (h : wholeSet? s = some (x, e)) :
    s.prod = "set_stmt" ∧ e.prod = "expr" ∧
      ∃ t : Tok, t.text = x ∧ s.kids.find? (·.prod == "place") = some (.node "place" [.node "pbase" [.leaf t]]) ∧
        s.kids.find? (·.prod == "expr") = some e := by
  unfold wholeSet? at h
  split at h
  · rename_i t rest
    obtain ⟨e', found, same⟩ := Option.map_eq_some_iff.mp h
    cases same
    refine ⟨rfl, by simpa using List.find?_some found, t, rfl, ?_, ?_⟩
    · simp [Tree.kids, Tree.prod]
    · simpa [Tree.kids, Tree.prod, List.find?_cons] using found
  · cases h

theorem wholeName_some {a : Tree} {x : String} (h : wholeName? a = some x) :
    ∃ t : Tok, t.text = x ∧ a = .node "atom" [.node "place" [.node "pbase" [.leaf t]]] := by
  unfold wholeName? at h
  split at h
  · cases h
    exact ⟨_, rfl, rfl⟩
  · cases h

/-- The place that is a whole binding. -/
theorem withPlace_whole {t : Tok} {r : String} (n : Nat) (found : scope.lookup t.text = some r) (k : KeyedPlace → Row Q) :
    withPlace prm src act scope (n + 2) (.node "place" [.node "pbase" [.leaf t]]) k = k { place := Place.binding act r } := by
  rw [withPlace]
  simp only [Tree.kids, found]
  rw [withSteps]

/-- The atom that reads a whole binding. -/
theorem withAtom_whole {a : Tree} {x r : String} (n : Nat) (h : wholeName? a = some x)
    (found : scope.lookup x = some r) (k : Held → Row Q) :
    withAtom prm src act scope (n + 3) a k = .read (.binding act r) k := by
  obtain ⟨t, rfl, rfl⟩ := wholeName_some h
  rw [withAtom]
  simp only [Tree.kids]
  exact withPlace_whole n found (fun q => .read q.place k)

/-- An expression that is one operation over two atoms enters no function and
makes no object. -/
theorem binaryRow_some {caller : String} {e a b : Tree} {row : String} (h : binaryRow? prm src e = some (row, a, b)) :
    callOf prm src e = none ∧ objectOf prm src e = none ∧ instanceOf? prm src caller none e = none ∧
      ∀ (fuel : Nat) (k : Held → Row Q), withExpr prm src act scope fuel e k =
        withAtom prm src act scope fuel a fun x => withAtom prm src act scope fuel b fun y =>
          match ownedAll [x, y] with
          | some vs => fromResult (prm.operation row [] vs) k
          | none => .outside "an operation on a reference" := by
  cases e with
  | leaf t => cases h
  | node p ks =>
  unfold binaryRow? at h
  simp only [Tree.kids] at h
  split at h
  · cases h
    exact ⟨by simp only [callOf, Tree.kids], by simp only [objectOf, Tree.kids], by simp only [instanceOf?, Tree.kids],
      fun fuel k => rfl⟩
  · split at h
    · rename_i two
      cases h
      refine ⟨rfl, rfl, rfl, fun fuel k => ?_⟩
      simp only [withExpr, Tree.kids, two]
      rfl
    · cases h
  · split at h
    · rename_i ck _ _ _ _ _ _ callee args targs
      cases h
      refine ⟨?_, ?_, ?_, fun fuel k => ?_⟩
      · unfold callOf
        simp only [Tree.kids, callee, ite_self]
      · unfold objectOf
        simp only [Tree.kids, callee, ite_self]
      · unfold instanceOf?
        simp only [Tree.kids, callee, ite_self]
      · simp only [withExpr, Tree.kids, callee, args, targs]
        rfl
    · cases h
  · cases h

/-- An expression that reads no storage enters no function and makes no object. -/
theorem constant_some {caller : String} {e : Tree} {v : Owned} (h : constant? prm src e = some v) :
    callOf prm src e = none ∧ objectOf prm src e = none ∧ instanceOf? prm src caller none e = none ∧
      ∀ (n : Nat) (k : Held → Row Q), withExpr prm src act scope (n + 1) e k = k (.owned v) := by
  cases e with
  | leaf t => cases h
  | node p ks =>
  unfold constant? at h
  simp only [Tree.kids] at h
  split at h
  · rename_i t
    refine ⟨rfl, rfl, rfl, fun n k => ?_⟩
    simp only [withExpr, Tree.kids]
    rw [withAtom]
    simp only [Tree.kids]
    cases value : literalValue t with
    | error why =>
      rw [value] at h
      cases h
    | ok u =>
      rw [value] at h
      cases h
      rfl
  · split at h
    · rename_i ck _ _ tag callee args
      cases h
      refine ⟨?_, ?_, ?_, fun n k => ?_⟩
      · unfold callOf
        simp only [Tree.kids, callee, ite_self]
      · unfold objectOf
        simp only [Tree.kids, callee, ite_self]
      · unfold instanceOf?
        simp only [Tree.kids, callee, ite_self]
      · simp only [withExpr, Tree.kids, callee, args]
        rfl
    · cases h
  · cases h

private theorem exit_cases (ends : List String) (rel : List (Place × (Owned → List ObjId))) (next : Q) :
    ∃ C : Control Q, (match ends, rel with
        | [], [] => Row.finish (.goto next)
        | _, rel => .finish (.scopeExit ends rel next)) = .finish C ∧
      ((rel = [] ∧ C = .goto next) ∨ C = .scopeExit ends rel next) := by
  cases ends <;> cases rel
  · exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  all_goals exact ⟨_, rfl, .inr rfl⟩

/-- The end of an assignment, which releases what it displaced: a scope exit, or
none where no statement follows. -/
theorem edge_transfers {f : SourceFn} {pos : SPos} {phase : Nat} {established : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} :
    (∃ why, edge mk prm info f act pos phase established target first = .outside why) ∨
      ∃ C : Control Q, edge mk prm info f act pos phase established target first = .finish C ∧
        ((first = [] ∧ ∃ q, C = .goto q) ∨ ∃ ends more q, C = .scopeExit ends (first ++ more) q) := by
  unfold edge
  cases target.map (throughCompletion f.body pos phase) with
  | none => exact .inl ⟨_, rfl⟩
  | some arrival =>
    obtain ⟨⟨q, ph⟩, passed⟩ := arrival
    let gone := leavingRootsBy info f pos phase q ph established
    obtain ⟨C, eq, kind⟩ := exit_cases gone
      (first ++ prm.release { fn := f.name, pos := pos, phase := phase } act gone)
      (mk { fn := f.name, pos := q, phase := ph } passed)
    refine .inr ⟨C, eq, ?_⟩
    rcases kind with ⟨none_, rfl⟩ | rfl
    · exact .inl ⟨(List.append_eq_nil_iff.mp none_).1, _, rfl⟩
    · exact .inr ⟨_, _, _, rfl⟩

/-- The row an assignment to a whole binding ends in, once it has its value. -/
def assignedRow (prm : RowParams) (src : Source) (info : PosLookup) (mk : SourcePt → List Passed → Q) (pt : SourcePt)
    (act : ActId) (f : SourceFn) (pi : PosInfo) (r : String) (h : Held) : Row Q :=
  let last := fun rel => edge mk prm info f act pt.pos pt.phase [] pi.next rel
  match prm.displaced src pt act with
  | none => .outside "whether an assignment's target holds a value waits for part L4"
  | some .vacant => .write (.binding act r) h (last [])
  | some (.held walk) =>
    .read (.binding act r) fun o => .write (.binding act displacedName) o
      (.write (.binding act r) h (last [(.binding act displacedName, walk)]))

set_option maxHeartbeats 1000000 in
/-- The first row of an assignment to a whole binding whose right side enters no
function and makes no object. -/
theorem set_row {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {x r : String} {e : Tree} {n : Nat}
    (set_ : wholeSet? pi.stmt = some (x, e)) (first : pt.phase = 0) (found : pi.scope.lookup x = some r)
    (fuel : pi.fuel = n + 2) (call : callOf prm src e = none) (object : objectOf prm src e = none)
    (instance_ : instanceOf? prm src pt.fn none e = none) :
    stmtRow mk prm src info pt act f pi =
      withExpr prm src act pi.scope pi.fuel e (assignedRow prm src info mk pt act f pi r) := by
  obtain ⟨prod, _, t, rfl, place, expr⟩ := wholeSet_some set_
  have update : updateOf prm src pi.stmt = none := by
    unfold updateOf
    rw [expr]
    simp only [Option.bind_some, call]
  have target : targetUpdateOf? prm src pt.fn pi.stmt = none := by
    unfold targetUpdateOf?
    rw [expr]
    simp only [Option.bind_some, instance_]
  simp only [stmtRow, first, prod, update, target, place, expr, call, object, instance_, beq_self_eq_true, ↓reduceIte,
    show ¬ leavePhase 0 ≤ 0 from by decide, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true]
  refine congrArg (withExpr prm src act pi.scope pi.fuel e) (funext fun h => ?_)
  rw [fuel, withPlace_whole n found]
  unfold assignedRow
  rw [first]
  cases prm.displaced src pt act with
  | none => rfl
  | some holds => cases holds <;> rfl

/-- The first row of a statement that accumulates its target by an operation. -/
theorem accumulating_row {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {x r : String} {e atom : Tree} {n : Nat} {o : Op}
    {t t' : CellTy} (set_ : wholeSet? pi.stmt = some (x, e)) (first : pt.phase = 0)
    (found : pi.scope.lookup x = some r) (fuel : pi.fuel = n + 3)
    (write : cellWrite? prm src t x e = some (.op o t', some atom)) :
    ∃ left row, OpFamily.ofSpelling? row = some (.op o) ∧ t' = t ∧
      stmtRow mk prm src info pt act f pi =
        accRow left (prm.operation row []) (.binding act r) (withAtom prm src act pi.scope pi.fuel atom back)
          (assignedRow prm src info mk pt act f pi r) := by
  unfold cellWrite? at write
  split at write
  · cases write
  · obtain ⟨⟨row, a, b⟩, binary, write⟩ := Option.bind_eq_some_iff.mp write
    dsimp only at write
    split at write
    · rename_i spelled
      obtain ⟨call, object, instance_, runs⟩ :=
        binaryRow_some (Q := Q) (act := act) (scope := pi.scope) (caller := pt.fn) binary
      have whole := set_row (mk := mk) (info := info) (act := act) (f := f) set_ first found (n := n + 1) fuel call
        object instance_
      rw [whole, runs]
      split at write
      · rename_i old
        cases write
        refine ⟨true, row, spelled, rfl, ?_⟩
        refine (?_ : _ = Row.read (.binding act r) fun o => graft (operated true (prm.operation row [])
          (assignedRow prm src info mk pt act f pi r) o) (withAtom prm src act pi.scope pi.fuel _ back))
        rw [fuel]
        exact (withAtom_whole n (beq_iff_eq.mp old) found _).trans
          (congrArg _ (funext fun o => withAtom_graft _ _ _))
      · split at write
        · rename_i old
          cases write
          refine ⟨false, row, spelled, rfl, ?_⟩
          refine (withAtom_graft _ _ _).trans (congrArg (fun k => graft k _) (funext fun h => ?_))
          rw [fuel]
          exact withAtom_whole n (beq_iff_eq.mp old) found _
        · cases write
    · cases write

/-- The first row of a statement that marks its target. -/
theorem marking_row {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {x r : String} {e : Tree} {n : Nat} {v : Owned}
    {t : CellTy} {more : Option Tree} (set_ : wholeSet? pi.stmt = some (x, e)) (first : pt.phase = 0)
    (found : pi.scope.lookup x = some r) (fuel : pi.fuel = n + 3)
    (write : cellWrite? prm src t x e = some (.mark v, more)) :
    stmtRow mk prm src info pt act f pi = assignedRow prm src info mk pt act f pi r (.owned v) := by
  unfold cellWrite? at write
  split at write
  · rename_i constant
    cases write
    obtain ⟨call, object, instance_, runs⟩ :=
      constant_some (Q := Q) (act := act) (scope := pi.scope) (caller := pt.fn) constant
    rw [set_row (n := n + 1) set_ first found fuel call object instance_, fuel]
    exact runs _ _
  · obtain ⟨⟨row, a, b⟩, _, write⟩ := Option.bind_eq_some_iff.mp write
    dsimp only at write
    repeat' split at write
    all_goals cases write

end Source

end Varied
end Kernel
