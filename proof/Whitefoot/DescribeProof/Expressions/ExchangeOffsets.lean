module

public import Whitefoot.DescribeProof.Expressions.AtomForms
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Expressions.RunWalks
public import Whitefoot.DescribeProof.Expressions.StepWalks

/-!
# Moves in the offsets and endpoints of an exchange [OP-11, REF-4]

A consumption record carries no old value. Recover it from the walk
at the move, then use the continuation that demanded the integer.
-/

@[expose] public section


namespace Kernel.DescribeProof

variable {Q : Type} {reach : StrandReach} {s t : Store} {acc events : List RowEvent}
  {prm : RowParams} {src : Source} {act : ActId} {names : List (String × String)}
  {fuel : Nat} {rest : List Tree} {h : Held} {c : Control Q}

/-- An ordinary subscript requires an integer before any further steps. -/
theorem exchange_offset_word {p : KeyedPlace} {step : Tree} {k : KeyedPlace → Row Q}
    (ok : execRow reach (afterOffset prm src act names fuel p step rest h k) s acc =
      .ok t events c) : ∃ n, h = .owned (.int 64 false n) := by
  unfold afterOffset at ok
  split at ok
  · exact ⟨_, rfl⟩
  · cases ok

/-- The subscript following a range or a run reference has the same demand. -/
theorem exchange_element_word {run : Held} {k : KeyedPlace → Row Q}
    (ok : execRow reach (afterElement prm src act names fuel run rest h k) s acc =
      .ok t events c) : ∃ n, h = .owned (.int 64 false n) := by
  unfold afterElement at ok
  split at ok
  · exact ⟨_, rfl⟩
  · cases ok

/-- The lower value survives the evaluation of the upper endpoint. -/
theorem exchange_endpoint_words {sub : Option Subscript} {base lo hi : Held} {k : Held → Row Q}
    (ok : execRow reach (withRun sub base lo hi k) s acc = .ok t events c) :
    ∃ l u, lo = .owned (.int 64 false l) ∧ hi = .owned (.int 64 false u) := by
  unfold withRun at ok
  split at ok
  · exact ⟨_, _, rfl, rfl⟩
  · cases ok

/-- Match the pair of acts to the same consumption, with independent
fuel for the symbolic translation and the machine. -/
theorem exchange_moved_atom {σ : StateSetting} {rd : ActReads σ} {name x : String}
    {o : Tok} {p : Tree} {acts : List (Act σ)} {depth : Nat}
    (made : atomActs rd name depth (.node "atom" [.leaf o, p]) = some (acts, x))
    (plain : reach.redirect = [])
    (walk : Walks (Q := Q) reach s (withAtom prm src act rd.names fuel (.node "atom" [.leaf o, p]))
      (.gives t events h)) :
    ∃ root, acts = [.read name root [], .write root [] .consumed (name ++ " consumed")] ∧
      x = name ∧ s.root? (.binding act root) = some h ∧
      s.put (Place.binding act root) none = some t ∧
      events = [.access { kind := .consume, place := Place.binding act root } none] := by
  obtain ⟨pr, token, root, n, rfl, rfl, scope⟩ := moved_name made
  have kids : (Tree.node "atom" [.leaf o, .node pr [.node "pbase" [.leaf token]]]).kids =
      [.leaf o, .node pr [.node "pbase" [.leaf token]]] := rfl
  rw [atomActs, kids] at made
  simp [placeActs_name scope] at made
  refine ⟨root, made.1.symm, made.2.symm, ?_⟩
  have ends := walk (fun _ => .finish (.ret [])) []
  match fuel with
  | 0 => simp [withAtom, execRow] at ends
  | 1 => simp [withAtom, Tree.kids, withPlace, execRow] at ends
  | 2 => simp [withAtom, Tree.kids, withPlace, scope, withSteps, execRow] at ends
  | m + 3 =>
    have shape : (withAtom prm src act rd.names (m + 3) (.node "atom" [.leaf o,
        .node pr [.node "pbase" [.leaf token]]]) : (Held → Row Q) → Row Q) =
        fun k => .consume (Place.binding act root) k := by
      funext k
      rw [withAtom_move kids, withPlace_name scope]
    rw [shape] at walk
    rcases walks_consume (P := Q) reach s (Place.binding act root) with
      ⟨value, final, read, put, took⟩ | ⟨_, _, stop⟩
    · rw [plain] at read put took
      cases Walks.unique walk took
      exact ⟨read, put, rfl⟩
    · cases Walks.unique walk stop

end Kernel.DescribeProof
