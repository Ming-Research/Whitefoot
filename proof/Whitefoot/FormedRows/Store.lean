import Whitefoot.FormedRows.Updates

/-! # Assignment rows and shared control phases -/

namespace Kernel.FormedRows

variable {prm : RowParams} {src : Source} {act : ActId} {f : SourceFn} {pos : SPos} {ph : Nat}
  {pi : PosInfo} {tail : Prop} {info : PosLookup} {target : Option Arrival}

theorem Arrivals.resume (h : Arrivals prm src f target) :
    ∀ q, target.map ((fun a : Arrival => ({ fn := f.name, pos := a.1.1, phase := a.1.2 } : SourcePt)) ∘
      stmtContinuation info f pos) = some q → Next prm src f q := by
  intro q found
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨rfl, rfl, h.continuation _ (Option.map_eq_some_iff.mpr ⟨a, ha, rfl⟩)⟩

theorem next_one : Next prm src f {fn := f.name, pos := pos, phase := 1} :=
  ⟨rfl, rfl, Phase.low⟩

theorem resume_one : ∀ q, some ({fn := f.name, pos := pos, phase := 1} : SourcePt) = some q →
    Next prm src f q := by
  intro q eq
  cases eq
  exact next_one

theorem flow_if {c : Prop} [Decidable c] {a b : Row SourcePt} {next : SourcePt → Prop}
    (yes : Flows src tail next a) (no : Flows src tail next b) :
    Flows src tail next (if c then a else b) := by
  split
  · exact yes
  · exact no

macro "commonPhase " arrival:ident : tactic =>
  `(tactic| first
    | (with_reducible refine .outside _ ?_; decide +kernel)
    | (with_reducible refine .finish _ ?_
       first
         | exact True.intro
         | exact ⟨rfl, rfl, Phase.low⟩)
    | with_reducible exact edge_ends $arrival
    | with_reducible exact edge_ends (Arrivals.test $arrival)
    | with_reducible exact edge_ends join_ok
    | with_reducible refine .write _ _ _ ?_
    | (with_reducible refine .read _ _ ?_; intro)
    | (with_reducible refine take_ends ?_; intro)
    | (with_reducible refine one_ends ?_; intro))

set_option maxHeartbeats 4000000 in
theorem store_ends (formed : SourceFormed prm src) (kind : pi.stmt.prod = "set_stmt")
    (assign : Assignment pi.fuel pi.stmt) (arrival : Arrivals prm src f pi.next) :
    Flows src tail (Next prm src f)
      (stmtRow (fun q _ => q) prm src info {fn := f.name, pos := pos, phase := ph} act f pi) := by
  obtain ⟨t, left, path⟩ := assign.left
  obtain ⟨e, right, expr⟩ := assign.right
  simp only [stmtRow, kind, left, right]
  refine flow_if (edge_ends arrival.test) ?_
  split
  all_goals repeat' first
    | commonPhase arrival
    | with_reducible exact assign.source (by assumption) arrival.resume
    | with_reducible exact assign.external formed (by assumption) arrival.resume
    | (with_reducible refine Path.ends path ?_; intro)
    | (with_reducible refine Expression.ends formed expr ?_; intro)
    | (with_reducible refine SourceCall.ends ?_ resume_one
       exact expr.call_of (by assumption))
    | (with_reducible refine Supplied.ends ?_ ?_ resume_one
       all_goals first
         | exact (expr.instance_of formed (caller := f.name) (marker := none) (by assumption)).2
         | exact (expr.instance_of formed (caller := f.name) (marker := none) (by assumption)).1)
    | (with_reducible refine Operand.ends ?_ ?_
       · exact expr.object_of (by assumption) _ List.mem_cons_self
       · intro)
    | with_reducible exact object_ends next_one
    | dsimp only
    | split

end Kernel.FormedRows
