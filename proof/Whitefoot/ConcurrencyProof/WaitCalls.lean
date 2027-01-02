module

public import Whitefoot.SourceSitesFormed
public import Whitefoot.SourceGuards

/-! # Calls and atomic statements that require a waiting function

The caller reads the declaration of the function or resolved instance.
A terminating host call must itself be declared waiting because its control
ends the execution even when the host returns no value. -/

@[expose] public section


namespace Kernel

namespace WaitCalls

def callWaits (prm : RowParams) (src : Source) (caller : String) (n : Tree) : Bool :=
  hasLeaf n.kids "spawn" ||
    match resolveCall prm src n with
    | .function g => (src.fn? g).any (·.waits)
    | .external _ => (instanceAt prm caller n).any (·.waits)
    | _ => false

def endsDeclared (prm : RowParams) (src : Source) (caller : String) (n : Tree) : Bool :=
  match resolveCall prm src n with
  | .external _ => (instanceAt prm caller n).all fun t =>
    match t.kind with
    | .host _ _ true => t.waits
    | _ => true
  | _ => true

/-- Whether every call a function makes agrees with the declarations. -/
def declaredIn (prm : RowParams) (src : Source) (f : SourceFn) : Bool :=
  f.positions.all fun pos => (stmtAt f.body pos).all fun s =>
    s.stmt.own.all fun n => n.prod != "call" ||
      ((f.waits || !callWaits prm src f.name n) && endsDeclared prm src f.name n)

end WaitCalls

/-- The WAIT-1 call check on the source resolution used by rows, including
starts, and the declaration of a host call that ends execution. -/
def CallsDeclareWaits (prm : RowParams) (src : Source) : Bool :=
  src.fns.all (WaitCalls.declaredIn prm src)

namespace WaitCalls

variable {prm : RowParams} {src : Source} {ty : SourceTyping} {f : SourceFn} {pos : SPos} {t n : Tree}

/-- A reason for waiting at a position, before taking any row. -/
def Reason (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) : Prop :=
  ∃ t, stmtAt f.body pos = some t ∧
    (t.stmt.prod = "atomic_stmt" ∨ ∃ n ∈ t.stmt.own, n.prod = "call" ∧ callWaits prm src f.name n = true)

theorem checked (calls : CallsDeclareWaits prm src = true) (hf : f ∈ src.fns)
    (at' : stmtAt f.body pos = some t) (own : n ∈ t.stmt.own) (kind : n.prod = "call") :
    (callWaits prm src f.name n = true → f.waits = true) ∧ endsDeclared prm src f.name n = true := by
  have all := List.all_eq_true.mp (show f.positions.all _ = true from List.all_eq_true.mp calls f hf) pos (mem_bodyPositions at')
  rw [at'] at all
  have one := List.all_eq_true.mp (show t.stmt.own.all _ = true from all) n own
  simp only [kind, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at one
  exact ⟨fun w => by simpa [w] using one.1, one.2⟩

theorem Reason.declared (w : Reason prm src f pos) (calls : CallsDeclareWaits prm src = true)
    (accepts : sourceRejections prm src ty = []) (hf : f ∈ src.fns) : f.waits = true := by
  obtain ⟨s, found, kind | ⟨_, own, kind, wait⟩⟩ := w
  · obtain ⟨a, view, same⟩ : ∃ a, atomicStmtAt prm src ty f pos = some a ∧ a.functionWaits = f.waits := by
      unfold atomicStmtAt
      simp only [found, kind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
    have ok := SourceGuards.atomic_of_accepted accepts hf found view
    cases eq : f.waits with
    | true => rfl
    | false => simp [atomicRejection, atomicInWaitingFunction, same, eq] at ok
  · exact (checked calls hf found own kind).1 wait

theorem Reason.marked (w : Reason prm src f pos) {m : SoloMember} (inside : m.region <+: pos)
    (outer : List SoloMember) : (MemberCtx.of prm src f outer m).waits = true := by
  obtain ⟨s, found, why⟩ := w
  let c := MemberCtx.of prm src f outer m
  have node : ∀ n ∈ s.stmt.own, (pos,n) ∈ c.nodes := by
    intro n hn
    have at' : pos ∈ m.positions f :=
      List.mem_filter.mpr ⟨mem_bodyPositions found, List.isPrefixOf_iff_prefix.mpr inside⟩
    refine List.mem_flatMap.mpr ⟨pos, at', ?_⟩
    change (pos,n) ∈ (match (stmtAt f.body pos).map (·.stmt) with
      | some t => t.own.map (pos, ·)
      | none => [])
    rw [found]
    exact List.mem_map.mpr ⟨n, hn, rfl⟩
  change c.waits = true
  apply Bool.or_eq_true_iff.mpr
  left
  apply List.any_eq_true.mpr
  rcases why with kind | ⟨n, own, kind, wait⟩
  · have self : s.stmt ∈ s.stmt.own := SourceStarts.own_self s.stmt
    exact ⟨_, node _ self, by simp [kind]⟩
  · refine ⟨_, node _ own, ?_⟩
    change (n.prod == "atomic_stmt" || (n.prod == "call" && (hasLeaf n.kids "spawn" ||
      match resolveCall prm src n with
      | .function g => judgedWaits prm f.name n ((src.fn? g).any (·.waits))
      | .external _ => judgedWaits prm f.name n ((instanceAt prm f.name n).all (·.waits))
      | _ => false))) = true
    unfold callWaits at wait
    cases target : resolveCall prm src n <;> simp [kind, target, judgedWaits] at wait ⊢
    all_goals first
      | exact wait
      | exact wait.imp id Or.inl
      | (cases h : instanceAt prm f.name n <;> simp [h] at wait ⊢ <;>
          first | assumption | exact wait.imp id Or.inl)

end WaitCalls
end Kernel
