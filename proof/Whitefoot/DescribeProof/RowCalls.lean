module

public import Whitefoot.SuppliedSites
public import Whitefoot.ConcurrencyProof.OwedRows
public import Whitefoot.DescribeProof.DeclaredCalls

/-!
# The call a source's row makes (part L8, #1992)

The row of a statement that enters a function of the source evaluates one of
the statement's expressions that calls it (`stmtRow_called`), which `RowCall`
lists by the statement's form, and enters it at its first point; a start
evaluates the marked call of a binding or an expression statement
(`RowStart`). A call or a start of a supplied definition is one of such an
expression too, whose callee names an instance of a function with no source body
(`Enters`), and so is a call of the host (`CallsHost`). A phase at which the statement goes
on, after its first row, makes no call (`stmtRow_quiet`), and neither does the
row that ends a part's owner (`holdRow_quiet`). A self-tail transfer is the
row of a return whose expression is the marked call (`Transfers`). A row joins a started call only
at the phase of a join.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof

open OwedRows

/-- `args` are the bindings of a call of the instance `t` on some arguments
(`withPassed`). -/
def _root_.Kernel.CallTarget.Binds (t : CallTarget) (args : List (String × Held)) : Prop :=
  ∃ hs xs, passArgs t.params hs = .ok xs ∧ args = boundArgs (referencesOf t.params) xs

/-- The expression `e` of the function `caller` is a call, a starting one where
`marked`, that enters the first point of the function its callee resolves to, or
the entry of the library definition the call names, where `args` are the
bindings of the instance (`CallTarget.Binds`). A call that starts nothing is no
self-tail transfer. -/
def Enters (prm : RowParams) (src : Source) (caller : String) (marked : Bool) (e : Tree) (entry : SourcePt)
    (args : List (String × Held)) : Prop :=
  ∃ ck, e.kids = [.node "call" ck] ∧ (hasLeaf ck "spawn" = marked ∧ (marked = false → hasLeaf ck "musttail" = false)) ∧
    ((∃ n g, resolveCall prm src (.node "call" ck) = .function n ∧ src.fn? n = some g ∧ entry = entryOf g) ∨
      ∃ n t, resolveCall prm src (.node "call" ck) = .external n ∧ instanceAt prm caller (.node "call" ck) = some t ∧
        t.kind = .supplied entry ∧ t.Binds args)

/-- The expression `e` of the function `caller` is a call of the host function
`fn`. -/
def CallsHost (prm : RowParams) (src : Source) (caller : String) (e : Tree) (fn : HostFn) : Prop :=
  ∃ ck n t writes ends, e.kids = [.node "call" ck] ∧ hasLeaf ck "spawn" = false ∧
    resolveCall prm src (.node "call" ck) = .external n ∧ instanceAt prm caller (.node "call" ck) = some t ∧
      t.kind = .host fn writes ends

/-- The expression `e` of the function `caller` is a call, a starting one where
`marked`, of the function or the instance `name`. -/
def Names (prm : RowParams) (src : Source) (caller : String) (marked : Bool) (e : Tree) (name : String) : Prop :=
  ∃ ck, e.kids = [.node "call" ck] ∧ hasLeaf ck "spawn" = marked ∧
    (resolveCall prm src (.node "call" ck) = .function name ∨
      ∃ n t, resolveCall prm src (.node "call" ck) = .external n ∧ instanceAt prm caller (.node "call" ck) = some t ∧
        t.name = name)

/-- The callee `name` of a call in the function `caller` is entered at `entry`: a
function of the source at its first point, or a library definition a call there
names at its own. -/
def EntryOf (prm : RowParams) (src : Source) (caller : String) (entry : SourcePt) (name : String) : Prop :=
  (∃ g ∈ src.fns, entry = entryOf g ∧ g.name = name) ∨
    ∃ offset t, prm.target caller offset = some t ∧ t.kind = .supplied entry ∧ t.name = name

theorem Enters.names {prm : RowParams} {src : Source} {caller : String} {marked : Bool} {e : Tree} {entry : SourcePt}
    {args : List (String × Held)} (h : Enters prm src caller marked e entry args) :
    ∃ name, Names prm src caller marked e name ∧ EntryOf prm src caller entry name := by
  obtain ⟨ck, kids, ⟨mark, _⟩, ⟨n, g, callee, found, at_⟩ | ⟨n, t, callee, inst, kind, _⟩⟩ := h
  · have named : g.name = n := by simpa using List.find?_some found
    exact ⟨n, ⟨ck, kids, mark, .inl callee⟩, .inl ⟨g, List.mem_of_find?_eq_some found, at_, named⟩⟩
  · obtain ⟨tok, _, there⟩ := Option.bind_eq_some_iff.1 inst
    exact ⟨t.name, ⟨ck, kids, mark, .inr ⟨n, t, callee, inst, rfl⟩⟩, .inr ⟨tok.start, t, there, kind, rfl⟩⟩

theorem CallsHost.names {prm : RowParams} {src : Source} {caller : String} {e : Tree} {fn : HostFn}
    (h : CallsHost prm src caller e fn) : ∃ name, Names prm src caller false e name := by
  obtain ⟨ck, n, t, _, _, kids, mark, callee, inst, _⟩ := h
  exact ⟨t.name, ck, kids, mark, .inr ⟨n, t, callee, inst, rfl⟩⟩

/-- A row that enters a function of the source is at its first point. One that
enters a library definition binds what the instance it names declares. -/
theorem Enters.bound {prm : RowParams} {src : Source} {caller : String} {marked : Bool} {e : Tree} {entry : SourcePt}
    {args : List (String × Held)} (h : Enters prm src caller marked e entry args) :
    (∃ g ∈ src.fns, entry = entryOf g) ∨
      ∃ offset t, prm.target caller offset = some t ∧ t.kind = .supplied entry ∧ t.Binds args := by
  obtain ⟨_, _, _, ⟨_, g, _, found, at_⟩ | ⟨_, t, _, inst, kind, binds⟩⟩ := h
  · exact .inl ⟨g, List.mem_of_find?_eq_some found, at_⟩
  · obtain ⟨tok, _, there⟩ := Option.bind_eq_some_iff.1 inst
    exact .inr ⟨tok.start, t, there, kind, binds⟩

/-- The expression `e` is a call marked as a self-tail transfer, whose callee
resolves to the enclosing function [FN-10]. -/
def Transfers (prm : RowParams) (src : Source) (n : String) (e : Tree) : Prop :=
  ∃ ck, e.kids = [.node "call" ck] ∧ hasLeaf ck "musttail" = true ∧
    resolveCall prm src (.node "call" ck) = .function n

theorem Enters.plain {prm : RowParams} {src : Source} {caller n : String} {e : Tree} {entry : SourcePt}
    {args : List (String × Held)} (h : Enters prm src caller false e entry args) : ¬ Transfers prm src n e := by
  obtain ⟨ck, kids, ⟨_, plain⟩, _⟩ := h
  rintro ⟨ck', kids', marked, _⟩
  obtain rfl : ck = ck' := by simpa using kids.symm.trans kids'
  rw [plain rfl] at marked
  cases marked

theorem CallsHost.plain {prm : RowParams} {src : Source} {caller n : String} {e : Tree} {fn : HostFn}
    (h : CallsHost prm src caller e fn) : ¬ Transfers prm src n e := by
  obtain ⟨ck, _, _, _, _, kids, _, callee, _⟩ := h
  rintro ⟨ck', kids', _, own⟩
  obtain rfl : ck = ck' := by simpa using kids.symm.trans kids'
  rw [callee] at own
  cases own

/-- A call that passes the operands of a self-tail transfer is one. -/
theorem tail_transfers {prm : RowParams} {src : Source} {f : SourceFn} {e : Tree} {as : List Tree}
    (h : tailArgs prm src f e = some as) : Transfers prm src f.name e := by
  unfold tailArgs at h
  split at h
  · rename_i ck kids
    split at h
    · rename_i marked
      split at h
      · rename_i n callee
        split at h
        · rename_i same
          exact ⟨ck, kids, marked, by rw [callee, eq_of_beq same]⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The instance supplying a host control, including the flag copied into
a normal call and the termination bit of a call with no continuation. -/
def HostRow (prm : RowParams) (src : Source) (caller : String) (e : Tree) (fn : HostFn)
    (waits ends : Bool) : Prop :=
  ∃ t ts writes, instanceOf? prm src caller none e = some (t, ts) ∧
    t.kind = .host fn writes ends ∧ (ends = false → t.waits = waits)

/-- Syntax that can return from the enclosing function before its normal
continuation, including the failure edge of a propagating binding. -/
def CanReturn (s : Tree) : Prop :=
  s.prod = "return_stmt" ∨ s.prod = "let_stmt" ∧ (s.kids.find? (·.prod == "propagate_let_rhs")).isSome = true

/-- The expression `e` is the guard of the atomic statement `s`, whose call the
row at `ph` makes (`guardCallPhase`). -/
def GuardCall (ph : Nat) (s e : Tree) : Prop :=
  ph = guardCallPhase ∧ s.prod = "atomic_stmt" ∧ atomicGuard? s = some e ∧ e.prod = "expr"

/-- The expression `e` is one whose call the row at `ph` of the statement `s`
makes. -/
def CallAt (ph : Nat) (s e : Tree) : Prop := RowCall s e ∨ GuardCall ph s e

/-- No statement whose first row makes a call is an atomic one. -/
theorem rowCall_plain {s e : Tree} (h : RowCall s e) : s.prod ≠ "atomic_stmt" := by
  intro atomic
  cases h with
  | tested kind _ => rw [atomic] at kind; exact absurd kind (by decide)
  | tuple kind | value kind | bound kind | passed kind | assigned kind | given kind | alone kind | returned kind =>
    exact absurd (atomic.symm.trans kind) (by decide)

theorem guardTest_call {g : Tree} (kind : g.prod = "expr") : RowCall (guardTest g) g :=
  .tested (.inl rfl) (show ([g] : List Tree).find? (·.prod == "expr") = some g by simp [kind])

theorem guardTest_only {g e : Tree} (h : RowCall (guardTest g) e) : e = g ∧ g.prod = "expr" := by
  cases h with
  | tested _ expr =>
    have same : e = g := List.mem_singleton.1 (List.mem_of_find?_eq_some expr)
    have kind : e.prod = "expr" := eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == "expr") expr)
    exact ⟨same, same ▸ kind⟩
  | tuple kind | value kind | bound kind | passed kind | assigned kind | given kind | alone kind | returned kind =>
    exact absurd (show ("if_stmt" : String) = _ from kind) (by decide)

/-- At another point than a guard's call a row makes that of its
statement. -/
theorem CallAt.row {ph : Nat} {s e : Tree} (h : CallAt ph s e) (other : ph ≠ guardCallPhase) : RowCall s e :=
  h.resolve_right fun guard => other guard.1

/-- A row's end that begins an activation or calls the host evaluates the call,
the start or the transfer one of the statement's expressions is, and one that joins a
started call is at the phase `ph` of a join. A transfer is past the join of the
calls its function starts as whole statements. -/
def Called (prm : RowParams) (src : Source) (owner : SourceFn) (caller : String) (ph : Nat) (s : Tree) : Control SourcePt → Prop
  | .call entry args _ _ => ∃ e, CallAt ph s e ∧ Enters prm src caller false e entry args
  | .start entry args _ _ _ => ∃ e, RowStart s e ∧ Enters prm src caller true e entry args
  | .host fn _ waits .. => ∃ e, CallAt ph s e ∧ HostRow prm src caller e fn waits false
  | .endExecution fn .. => ∃ e, CallAt ph s e ∧ HostRow prm src caller e fn true true
  | .join .. => ph = 14 ∨ CanReturn s
  | .atomicBegin .. => s.prod = "atomic_stmt"
  | .close .. | .input .. | .overlap .. => False
  | .tail entry .. => entry = entryOf owner ∧ s.prod = "return_stmt" ∧
      ∃ e, RowCall s e ∧ (ph = 16 ∨ ¬ startsWhole owner.body = true) ∧ Transfers prm src owner.name e
  | .joinOne .. => ph = 5
  | _ => True

/-- A row's end that begins no activation and calls no host, and joins a
started call only where the phase `ph` is a join's. -/
def BeginsNone (ph : Nat) : Control SourcePt → Prop
  | .call .. | .start .. | .host .. | .endExecution .. | .tail .. => False
  | .joinOne .. => ph = 5
  | _ => True

section Parts

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel ph : Nat} {s e : Tree}
  {caller : String} {owner g : SourceFn} {as : List (String × Tree)}

theorem enters_call (h : callOf prm src e = some (g, as)) {entry : SourcePt} (at_ : entry = entryOf g)
    {args : List (String × Held)} : Enters prm src caller false e entry args := by
  unfold callOf at h
  split at h
  · rename_i ck kids
    split at h
    · cases h
    · rename_i marks
      split at h
      · rename_i n callee
        obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        have marks : hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false := by simpa using marks
        exact ⟨ck, kids, ⟨marks.2, fun _ => marks.1⟩, .inl ⟨n, _, callee, found, at_⟩⟩
      · cases h
  · cases h

theorem enters_start (h : spawnOf prm src e = some (g, as)) {entry : SourcePt} (at_ : entry = entryOf g)
    {args : List (String × Held)} : Enters prm src caller true e entry args := by
  unfold spawnOf at h
  split at h
  · rename_i ck call
    obtain ⟨kids, marked⟩ := SourceStarts.spawnCall_shape call
    split at h
    · rename_i n callee
      obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact ⟨ck, kids, ⟨marked, fun no => by cases no⟩, .inl ⟨n, _, callee, found, at_⟩⟩
    · cases h
  · cases h

theorem enters_instance {t : CallTarget} {ts : List Tree} (h : instanceOf? prm src caller none e = some (t, ts))
    {entry : SourcePt} (kind : t.kind = .supplied entry) {args : List (String × Held)} (binds : t.Binds args) :
    Enters prm src caller false e entry args := by
  obtain ⟨ck, n, kids, mark, callee, inst⟩ := instance_shape h
  exact ⟨ck, kids, ⟨mark, fun _ => instance_unmarked h kids⟩, .inr ⟨n, t, callee, inst, kind, binds⟩⟩

theorem calls_host {t : CallTarget} {ts : List Tree} (h : instanceOf? prm src caller none e = some (t, ts))
    {fn : HostFn} {writes : List String} {ends : Bool} (kind : t.kind = .host fn writes ends) :
    CallsHost prm src caller e fn := by
  obtain ⟨ck, n, kids, mark, callee, inst⟩ := instance_shape h
  exact ⟨ck, n, t, writes, ends, kids, mark, callee, inst, kind⟩

theorem HostRow.calls {fn : HostFn} {waits ends : Bool} (h : HostRow prm src caller e fn waits ends) :
    CallsHost prm src caller e fn := by
  obtain ⟨_, _, _, found, kind, _⟩ := h
  exact calls_host found kind

theorem enters_startInstance {t : CallTarget} {ts : List Tree}
    (h : instanceOf? prm src caller (some "spawn") e = some (t, ts)) {entry : SourcePt}
    (kind : t.kind = .supplied entry) {args : List (String × Held)} (binds : t.Binds args) :
    Enters prm src caller true e entry args := by
  obtain ⟨ck, n, kids, mark, callee, inst⟩ := startInstance_shape h
  exact ⟨ck, kids, ⟨mark, fun no => by cases no⟩, .inr ⟨n, t, callee, inst, kind, binds⟩⟩

theorem called_guardRow (at_ : CallAt ph s e) (h : callOf prm src e = some (g, as)) {args : List (String × Tree)}
    {dests : List Place} {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (callRow (fun q _ => q) prm src act scope fuel g args dests resume) :=
  callRow_ends_at fun _ _ _ _ entry _ => ⟨e, at_, enters_call h (by rw [entryOf, entry])⟩

theorem called_callRow (at_ : RowCall s e) (h : callOf prm src e = some (g, as)) {args : List (String × Tree)}
    {dests : List Place} {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (callRow (fun q _ => q) prm src act scope fuel g args dests resume) :=
  called_guardRow (Or.inl at_) h

theorem called_started (at_ : RowStart s e) (h : spawnOf prm src e = some (g, as)) {q r : SourcePt}
    {ps : List Passed} (entry : entryWith g = (q, ps)) {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} : Called prm src owner caller ph s (.start q args dest r walk) :=
  ⟨e, at_, enters_start h (by rw [entryOf, entry])⟩

theorem called_tailRow (kind : s.prod = "return_stmt") (at_ : RowCall s e) {f : SourceFn} {ts : List Tree}
    (h : tailArgs prm src f e = some ts) (joined : ph = 16 ∨ ¬ startsWhole f.body = true) {info : PosLookup}
    {pt : SourcePt} :
    RowFinishes (Called prm src f caller ph s) (tailRow (fun q _ => q) prm src info pt act scope fuel f ts) :=
  RowFinishes.of_tailRow fun _ _ => ⟨rfl, kind, e, at_, joined, tail_transfers h⟩

/-- The expression an in-place update's statement assigns calls the update's
function. -/
theorem updateOf_call {u : UpdateCall} (h : updateOf prm src s = some u) :
    ∃ e a, s.kids.find? (·.prod == "expr") = some e ∧ callOf prm src e = some (u.fn, (u.param, a) :: u.rest) ∧
      updatedPlace? a = some (u.place, u.moves) := by
  unfold updateOf at h
  split at h
  · rename_i found
    obtain ⟨e, expr, call⟩ := Option.bind_eq_some_iff.1 found
    split at h
    · obtain ⟨⟨_, _⟩, place, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact ⟨e, _, expr, call, place⟩
    · cases h
  · cases h

theorem called_updateRow {u : UpdateCall} (kind : s.prod = "set_stmt") (h : updateOf prm src s = some u)
    {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  obtain ⟨e, a, expr, call, _⟩ := updateOf_call h
  cases entry : entryWith u.fn with
  | mk q ps =>
    unfold updateRow takeUpdated
    apply RowFinishes.of_withPlace
    intro p
    cases resume with
    | none =>
      dsimp only
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
    | some r =>
      have ends : ∀ args dests, RowFinishes (Called prm src owner caller ph s) (.finish (.call q args dests r)) := fun _ _ =>
        .finish _ ⟨e, Or.inl (.assigned kind expr), enters_call call (by rw [entryOf, entry])⟩
      simp only [entry]
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _

/-- A call of an instance goes on with its bindings (`CallTarget.Binds`). -/
theorem finishes_passed {Q : Control SourcePt → Prop} {t : CallTarget} {hs : List Held}
    {k : List (String × Held) → Row SourcePt} (hk : ∀ args, t.Binds args → RowFinishes Q (k args)) :
    RowFinishes Q (withPassed t.params hs k) := by
  unfold withPassed
  split
  · rename_i xs passed
    exact hk _ ⟨hs, xs, passed, rfl⟩
  · exact .outside _

theorem called_enterTarget {t : CallTarget} {ts : List Tree}
    (found : instanceOf? prm src caller none e = some (t, ts)) (at_ : CallAt ph s e) {hs : List Held} {dest : Place}
    {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine finishes_passed fun args binds => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    cases kind : t.kind with
    | supplied entry => exact .finish _ ⟨e, at_, enters_instance found kind binds⟩
    | host fn writes ends =>
      cases ends with
      | false => exact .finish _ ⟨e, at_, t, ts, writes, found, kind, fun _ => rfl⟩
      | true =>
        simp only [↓reduceIte]
        split
        · exact .finish _ ⟨e, at_, t, ts, writes, found, kind, by simp⟩
        · exact .outside _

theorem called_guardTarget {t : CallTarget} (at_ : CallAt ph s e)
    {ts : List Tree} (found : instanceOf? prm src caller none e = some (t, ts)) {dest : Place}
    {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (targetRow (fun q _ => q) prm src act scope fuel t ts dest resume) :=
  RowFinishes.of_withAtoms fun _ => called_enterTarget found at_

theorem called_targetRow {t : CallTarget} (at_ : RowCall s e)
    {ts : List Tree} (found : instanceOf? prm src caller none e = some (t, ts)) {dest : Place}
    {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (targetRow (fun q _ => q) prm src act scope fuel t ts dest resume) :=
  called_guardTarget (Or.inl at_) found

/-- The instance a binding of a result list calls. -/
theorem called_boundTarget {t : CallTarget} (kind : s.prod = "let_stmt")
    (form : (formOf s).map (·.2) = some "tuple") {ts : List Tree}
    (found : ((s.kids.find? (·.prod == "call")).bind fun c => instanceOf? prm src caller none (.node "expr" [c])) =
      some (t, ts)) {dest : Place} {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (targetRow (fun q _ => q) prm src act scope fuel t ts dest resume) := by
  obtain ⟨c, call, found⟩ := Option.bind_eq_some_iff.1 found
  exact called_targetRow (.tuple kind form call) found

theorem called_targetUpdateRow {u : TargetUpdate} (kind : s.prod = "set_stmt")
    (found : targetUpdateOf? prm src caller s = some u) {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  obtain ⟨e, ts, expr, called⟩ : ∃ e ts, s.kids.find? (·.prod == "expr") = some e ∧
      instanceOf? prm src caller none e = some (u.target, ts) := by
    unfold targetUpdateOf? at found
    split at found
    · rename_i called
      obtain ⟨e, expr, called⟩ := Option.bind_eq_some_iff.1 called
      split at found
      · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 found
        cases eq
        exact ⟨e, _, expr, called⟩
      · cases found
    · cases found
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => RowFinishes.of_withAtoms fun _ => called_enterTarget called (Or.inl (.assigned kind expr))
  · exact .read _ _ fun _ => RowFinishes.of_withAtoms fun _ => called_enterTarget called (Or.inl (.assigned kind expr))

theorem called_startTargetRow {t : CallTarget} (at_ : RowStart s e) {ts : List Tree}
    (found : instanceOf? prm src caller (some "spawn") e = some (t, ts)) {dest : Option Place}
    {resume : Option SourcePt} :
    RowFinishes (Called prm src owner caller ph s) (startTargetRow (fun q _ => q) prm src act scope fuel t ts dest resume) := by
  unfold startTargetRow
  refine RowFinishes.of_withAtoms fun hs => finishes_passed fun args binds => ?_
  split
  · exact .outside _
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _
      | some r => exact .finish _ ⟨e, at_, enters_startInstance found kind binds⟩
    | host fn writes ends => cases resume <;> exact .outside _

theorem finishes_apply {Q : Control SourcePt → Prop} {op : ObjectOp} {h : Held} {dest : Place} {n : SourcePt}
    (create : ∀ kind walk v, Q (.create kind walk v dest n)) (share : ∀ o, Q (.share o dest n)) :
    RowFinishes Q (op.apply h dest n) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _
    | exact .finish _ (create _ _ _)
    | exact .finish _ (share _)
    | (apply RowFinishes.read; intro)
    | split

end Parts

section Rows

variable {prm : RowParams} {src : Source} {info : PosLookup} {pt : SourcePt} {act : ActId} {f : SourceFn}
  {pi : PosInfo}

set_option maxHeartbeats 8000000 in
/-- A row of a statement begins an activation only by the call or the start of
one of its expressions. -/
theorem stmtRow_called :
    RowFinishes (Called prm src f pt.fn pt.phase pi.stmt) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes (Called prm src f pt.fn pt.phase pi.stmt)
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  have guard : ∀ {g : Tree}, pi.stmt.prod = "atomic_stmt" → pt.phase = 2 →
      guardCall? prm src pt.fn pi.stmt = some g → CallAt pt.phase pi.stmt g :=
    fun kind two found => Or.inr ⟨two, kind, (guardCall_facts found).1, (guardCall_facts found).2.1⟩
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun _ => jump) (fun _ => ?_)
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact jump
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withHandles; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact called_callRow (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (by assumption)
         | exact called_callRow (.value (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.bound (by assumption) (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact called_callRow (.tested (.inl (by assumption)) (by assumption)) (by assumption)
         | exact called_callRow (.tested (.inr (.inl (by assumption))) (by assumption)) (by assumption)
         | exact called_callRow (.tested (.inr (.inr (.inl (by assumption)))) (by assumption)) (by assumption)
         | exact called_callRow (.assigned (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.given (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.alone (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.returned (by assumption) (by assumption)) (by assumption)
         | exact called_guardRow (guard (by assumption) (by assumption) (by assumption)) (by assumption))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact called_targetRow (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (by assumption)
         | exact called_targetRow (.value (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact called_targetRow (.bound (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact called_targetRow (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact called_targetRow (.tested (.inl (by assumption)) (by assumption)) (by assumption)
         | exact called_targetRow (.tested (.inr (.inl (by assumption))) (by assumption)) (by assumption)
         | exact called_targetRow (.tested (.inr (.inr (.inl (by assumption)))) (by assumption)) (by assumption)
         | exact called_targetRow (.assigned (by assumption) (by assumption)) (by assumption)
         | exact called_targetRow (.given (by assumption) (by assumption)) (by assumption)
         | exact called_targetRow (.alone (by assumption) (by assumption)) (by assumption)
         | exact called_targetRow (.returned (by assumption) (by assumption)) (by assumption)
         | exact called_guardTarget (guard (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact called_boundTarget (by assumption) (by simp only [*, Option.map_some]) (by assumption))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact called_targetUpdateRow (by assumption) (by assumption))
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact called_startTargetRow (.bound (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact called_startTargetRow (.alone (by assumption) (by assumption)) (by assumption))
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact called_tailRow (by assumption) (.returned (by assumption) (by assumption)) (by assumption)
         (tail_phase (by assumption) (by assumption) (by first | rfl | assumption)))
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact called_updateRow (by assumption) (by assumption))
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro)
    | (with_reducible refine .finish _ ?_
       first
         | exact True.intro
         | (show pt.phase = 5
            assumption)
         | (show pi.stmt.prod = "atomic_stmt"; assumption)
         | (show pt.phase = 14 ∨ CanReturn pi.stmt
            first
              | exact .inl (by assumption)
              | exact .inr (.inl (by assumption))
              | exact .inr (.inr ⟨by assumption, Option.isSome_iff_exists.mpr ⟨_, by assumption⟩⟩))
         | exact called_started (.bound (by assumption) (by assumption) (by assumption) (by assumption)) (by assumption)
             (by first | assumption | rfl)
         | exact called_started (.alone (by assumption) (by assumption)) (by assumption)
             (by first | assumption | rfl))
    | dsimp only
    | split

/-! ## The phases after the first row -/

/-- The phases at which a statement of the production `k` goes on after its
first row. -/
def laterAt (k : String) (ph : Nat) : Bool :=
  ph == 1 || (4 ≤ ph && ph ≤ 9) || ph == 12 || ph == 14 || 20 ≤ ph ||
    (ph == 13 && ["return_stmt", "let_stmt", "give_stmt", "break_stmt", "continue_stmt"].contains k) ||
    (ph == 3 && ["expr_stmt", "for_stmt", "atomic_stmt"].contains k) || (ph == 2 && k == "for_stmt") ||
    (ph == 15 && k == "expr_stmt") || (ph == 17 && k == "return_stmt")

theorem later_zero {k : String} {ph : Nat} (later : laterAt k ph = true) (h : (ph == 0) = true) : False := by
  obtain rfl := eq_of_beq h
  simp [laterAt] at later

theorem later_listed {k : String} {ph : Nat} (later : laterAt k ph = true) (h : (ph == 0 || ph == 16) = true) :
    False := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact later_zero later h
  · obtain rfl := eq_of_beq h
    simp [laterAt] at later

set_option maxHeartbeats 8000000 in
/-- A statement calls and starts nothing at a phase after its first row. -/
theorem stmtRow_quiet (later : laterAt pi.stmt.prod pt.phase = true) :
    RowFinishes (BeginsNone pt.phase) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes (BeginsNone pt.phase)
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun _ => jump) (fun low => ?_)
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact jump
    | exact (later_zero later (by assumption)).elim
    | exact (later_listed later (by assumption)).elim
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withHandles; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro)
    | (with_reducible refine .finish _ ?_
       first
         | exact True.intro
         | (show pt.phase = 5
            assumption))
    | (first
         | with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
         | with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
         | with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
         | with_reducible show RowFinishes _ (withArgs _ _ _ _ _ _ _)
       exfalso
       clear jump
       have after : ¬ 20 ≤ pt.phase := low
       grind [laterAt])
    | dsimp only
    | split

theorem holdRow_scope {m : PartMove} {second : Nat} {Q : Control SourcePt → Prop}
    (scope : ∀ rest, Q (.scopeExit [] rest { pt with phase := second })) :
    RowFinishes Q (holdRow (fun q _ => q) prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ (scope _)
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

/-- The row that ends a part's owner begins no activation. -/
theorem holdRow_quiet {m : PartMove} {second ph : Nat} :
    RowFinishes (BeginsNone ph) (holdRow (fun q _ => q) prm src pt act pi m second) :=
  holdRow_scope fun _ => True.intro

/-! ## The rows of a result list -/

/-- The row of a result list's stage begins an activation or calls the host
only by the call its expression is, and starts, joins and transfers nothing. -/
def ListCalled (prm : RowParams) (src : Source) (caller : String) (scope : List (String × String)) (es : List Tree) (i : Nat)
    (second : Bool) (act : ActId) (next : SourcePt) : Control SourcePt → Prop
  | .call entry args dests resume => ∃ e, listedExpr scope es i second = some e ∧
      Enters prm src caller false e entry args ∧ dests = [listSlot act i] ∧ resume = next
  | .host fn _ waits dest _ resume => ∃ e, listedExpr scope es i second = some e ∧
      HostRow prm src caller e fn waits false ∧ dest = listSlot act i ∧ resume = next
  | .endExecution fn .. => ∃ e, listedExpr scope es i second = some e ∧ HostRow prm src caller e fn true true
  | .join .. | .atomicBegin .. | .close .. | .input .. | .overlap .. => False
  | .start .. | .joinOne .. | .tail .. => False
  | _ => True

theorem listRow_called {es : List Tree} {i : Nat} {second : Bool} :
    RowFinishes (ListCalled prm src pt.fn pi.scope es i second act { pt with phase := afterListed es.length i })
      (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .outside _
  · rename_i e there
    have value : ∀ (scope : List (String × String)) (e' : Tree) (next : SourcePt),
        listedExpr pi.scope es i second = some e' → RowFinishes (ListCalled prm src pt.fn pi.scope es i second act next)
          (match callOf prm src e' with
          | some (g, as) => callRow (fun q _ => q) prm src act scope pi.fuel g as [listSlot act i] (some next)
          | none =>
            match instanceOf? prm src pt.fn none e' with
            | some (t, as) => targetRow (fun q _ => q) prm src act scope pi.fuel t as (listSlot act i) (some next)
            | none =>
              match objectOf prm src e' with
              | some (op, [a]) => withAtom prm src act scope pi.fuel a fun h => op.apply h (listSlot act i) next
              | some _ => .outside "an object's creation or share with other than one argument"
              | none => withExpr prm src act scope pi.fuel e' fun h =>
                  .write (listSlot act i) h (.finish (.goto next))) := by
      intro scope e' next listed
      split
      · rename_i g as call
        exact callRow_ends_at fun _ _ _ _ entry go =>
          ⟨e', listed, enters_call call (by rw [entryOf, entry]), rfl, (Option.some.inj go).symm⟩
      · split
        · rename_i t as found
          refine RowFinishes.of_withAtoms fun hs => ?_
          unfold enterTarget
          refine finishes_passed fun args binds => ?_
          cases kind : t.kind with
          | supplied entry => exact .finish _ ⟨e', listed, enters_instance found kind binds, rfl, rfl⟩
          | host fn writes ends =>
            cases ends with
            | false => exact .finish _ ⟨e', listed, ⟨t, as, writes, found, kind, fun _ => rfl⟩, rfl, rfl⟩
            | true =>
              simp only [↓reduceIte]
              split
              · exact .finish _ ⟨e', listed, t, as, writes, found, kind, by simp⟩
              · exact .outside _
        · split
          · exact RowFinishes.of_withAtom fun h =>
              finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro
          · exact .outside _
          · exact RowFinishes.of_withExpr fun h => .write _ _ _ (.finish _ True.intro)
    dsimp only
    split
    · rename_i whole
      exact value pi.scope e _ (by simp only [listedExpr, there, Option.bind_some, whole])
    · rename_i m whole
      split
      · rename_i second_
        exact value _ _ _ (by simp only [listedExpr, there, Option.bind_some, whole, second_, ↓reduceIte])
      · exact holdRow_scope fun _ => True.intro

end Rows

end DescribeProof

end Kernel
