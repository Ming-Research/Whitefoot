import Whitefoot.ConcurrencyProof.WaitCalls
import Whitefoot.DescribeProof.EntryCalls
import Whitefoot.RowReasons

/-! # Waiting at a call, after the row has selected its expression

A part move may replace operands before a call. The occurrence in the
original statement still has the same marker, resolution and instance. -/

namespace Kernel.WaitCalls

open DescribeProof

variable {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos} {s e : Tree}

/-- The call in an expression selected by the row occurs in the statement. -/
def Occurs (s e : Tree) : Prop :=
  ∀ {ck}, e.kids = [.node "call" ck] →
    ∃ ck0, Tree.node "call" ck0 ∈ s.stmt.own ∧ SourceStarts.SameCall ck ck0

private theorem resolved {a b : List Tree} (h : SourceStarts.SameCall a b) :
    resolveCall prm src (.node "call" a) = resolveCall prm src (.node "call" b) := by
  simp only [resolveCall, Tree.kids, h.2]

theorem host_reason {fn : HostFn} {ends : Bool} (calls : CallsDeclareWaits prm src = true)
    (hf : f ∈ src.fns) (at' : stmtAt f.body pos = some s) (own : Occurs s e)
    (host : HostRow prm src f.name e fn true ends) : Reason prm src f pos := by
  obtain ⟨t, _, writes, found, kind, normal⟩ := host
  obtain ⟨ck, n, kids, _, callee, inst⟩ := instance_shape found
  obtain ⟨ck0, mem, same⟩ := own kids
  have target : instanceAt prm f.name (.node "call" ck0) = some t := (same.target (prm := prm) (caller := f.name)).symm.trans inst
  have external_ : resolveCall prm src (.node "call" ck0) = .external n := (resolved (prm := prm) (src := src) same).symm.trans callee
  have wait : t.waits = true := by
    cases ends with
    | false => exact normal rfl
    | true =>
      have declared := (checked calls hf at' mem rfl).2
      simpa [endsDeclared, external_, target, kind] using declared
  exact ⟨s, at', .inr ⟨_, mem, rfl, by simp [callWaits, external_, target, wait]⟩⟩

/-- A start waits at once. An ordinary call carries the callee's declaration
back to this statement. Supplied entries are outside the source. -/
theorem entry_reason {entry : SourcePt} {marked : Bool} (texts : ReaderTexts prm src)
    (at' : stmtAt f.body pos = some s) (own : Occurs s e)
    (enters : Enters prm src f.name marked e entry) :
    entry.caller = none ∧ entry.phase = 0 ∧
      (marked = true ∨ (src.fn? entry.fn).any (·.waits) = true → Reason prm src f pos) := by
  obtain ⟨ck, kids, mark, target⟩ := enters
  obtain ⟨ck0, mem, same⟩ := own kids
  have spawn : hasLeaf ck0 "spawn" = marked := same.1.symm.trans mark
  have started : marked = true → Reason prm src f pos := fun h =>
    ⟨s, at', .inr ⟨_, mem, rfl, by simp [callWaits, Tree.kids, spawn, h]⟩⟩
  rcases target with ⟨n, g, callee, found, rfl⟩ | ⟨_, t, _, inst, kind⟩
  · obtain ⟨name, phase, caller, _⟩ := OwedRows.entry_shape (g := g) (e := (entryWith g).1) (ps := (entryWith g).2) rfl
    refine ⟨caller, phase, ?_⟩
    rintro (h | wait)
    · exact started h
    · change (src.fn? (entryWith g).1.fn).any (·.waits) = true at wait
      rw [name, OwedRows.fn_self found] at wait
      have external_ : resolveCall prm src (.node "call" ck0) = .function n := (resolved (prm := prm) (src := src) same).symm.trans callee
      exact ⟨s, at', .inr ⟨_, mem, rfl, by
        unfold callWaits
        rw [external_, found]
        exact Bool.or_eq_true_iff.mpr (.inr wait)⟩⟩
  · obtain ⟨tok, _, there⟩ := Option.bind_eq_some_iff.1 inst
    obtain ⟨caller, phase, absent⟩ := texts.supplied _ tok.start t entry there kind
    refine ⟨caller, phase, ?_⟩
    rintro (h | wait)
    · exact started h
    · simp [absent] at wait

end Kernel.WaitCalls
