module

public import Whitefoot.DescribeProof.Forms.SecondOperands
public import Whitefoot.DescribeProof.Forms.Destructured

/-!
# The expression evaluated on a part move's second row (#2122)

A call with a moved part cannot exchange two places. Both arguments
would have to name places by reference, and restoring a reference
operand cannot produce a move. The remaining compound expressions
that complete all deliver owned results.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof.RootTypes

private theorem referred_not_moved {a p : Tree} (move : PartMove) (atom : a.prod = "atom")
    (bare : ∀ k, a = .node "atom" [k] → move.written (.node "atom" [k]) = .node "atom" [move.written k])
    (refers : referredPlace? a = some p) : movedPart? (move.written a) = none := by
  obtain ⟨ks, rfl⟩ := node_of atom (by decide)
  unfold referredPlace? at refers
  simp only [Tree.kids] at refers
  split at refers
  · rw [bare _ rfl]
    rfl
  · rw [bare _ rfl]
    rfl
  · cases refers

theorem second_no_exchange {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} {tag : String} {result : List (Act σ) × String}
    {s e value : Tree} {scope : List (String × String)} {move : PartMove}
    (moves : partMove? scope s = some move) (kids : RowKids e s) (W : DescribeProof.RootTypes.Written e)
    (mem : value ∈ rowExprs move.stmt)
    (gives : exprActs prm sp src rd truth fuel tag value = some result)
    {ck : List Tree} (call : value.kids = [.node "call" ck]) :
    resolveCall prm src (.node "call" ck) ≠ .exchange := by
  intro exchange
  obtain ⟨_, same, ⟨a, part, moved⟩, _⟩ := restated_moved prm src moves kids W mem call
  rw [← same.args] at part
  obtain ⟨b, there, rfl⟩ := List.mem_map.1 part
  have atom := same.atoms b there
  unfold exprActs at gives
  simp only [call, exchange] at gives
  obtain ⟨_, places, _⟩ := Option.bind_eq_some_iff.1 gives
  unfold exchangedPlaces at places
  split at places
  · next p q found =>
    obtain ⟨zs, eq, _, each⟩ := mapM_zip found
    unfold argumentsOf at there
    rw [eq, List.map_map] at there
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 there
    rw [referred_not_moved move atom (fun k eq => same.bare k (eq ▸ there)) (each z hz)] at moved
    cases moved
  · cases places

section Execution

variable {P : Type} {r : StrandReach} {k : Held → Row P} {act : ActId}
  {scope : List (String × String)} {prm : RowParams} {src : Source} {fuel : Nat} {x y : String}

/-- Saving an owned value records an access and binds no reference. -/
theorem quiet_owned_write (p : Place) (w : Owned) {next : Row P} (quiet : Quiet r next) :
    Quiet r (.write p (.owned w) next) := by
  intro s acc t events c ran
  rw [execRow] at ran
  dsimp only at ran
  split at ran
  · obtain ⟨more, eq, silent⟩ := quiet _ _ _ _ _ ran
    have single (a : Access) : RowEvent.ofWrite a a.place (.owned w) = [.access a none] := by
      unfold RowEvent.ofWrite
      cases a.place.path <;> rfl
    rw [single, List.append_assoc] at eq
    refine ⟨_, eq, fun ev mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | later
    · exact id
    · exact silent ev later
  · cases ran

private theorem quiet_result (rest : ∀ w, Quiet r (k (.owned w))) (hs : List Held) (op : List Owned → Except String Owned) :
    Quiet r (match ownedAll hs with
      | some vs => fromResult (op vs) k
      | none => .outside "an operation on a reference") := by
  split
  · unfold fromResult
    split
    · exact rest _
    · exact quiet_outside _
  · exact quiet_outside _

theorem spends_expression {value : Tree}
    (straight : r.redirect = []) (there : scope.lookup x = some y)
    (used : ∃ a ∈ operandsOf value, UsesSlot x a)
    (noExchange : ∀ ck, value.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) ≠ .exchange)
    (rest : ∀ w, Quiet r (k (.owned w)))
    (atom : ∀ ak, value.kids = [.node "atom" ak] →
      Spends r (.binding act y) (withAtom prm src act scope fuel (.node "atom" ak) k)) :
    Spends r (.binding act y) (withExpr prm src act scope fuel value k) := by
  unfold withExpr
  dsimp only
  unfold operandsOf at used
  split
  · next a op b kids =>
    rw [kids] at used
    exact spends_slots straight there used fun hs => quiet_result rest hs
      (prm.operation (String.join (op.tokens.map Tok.text)) [])
  · next ak kids => exact atom ak kids
  · next row tail kids =>
    rw [kids] at used
    exact spends_slots straight there used fun hs => quiet_result rest hs
      (prm.operation (String.join (row.tokens.map Tok.text)) [])
  · next ck kids =>
    rw [kids] at used
    split
    · next row _ => exact spends_slots straight there used fun hs => quiet_result rest hs (prm.operation row (callTargs ck))
    · refine spends_slots straight there used fun hs => ?_
      split
      · exact quiet_outside _
      · split
        · exact rest _
        · exact quiet_outside _
    · exact absurd (by assumption) (noExchange ck kids)
    all_goals exact (stops_outside _).spends _
  · exact (stops_outside _).spends _

end Execution

end Kernel.FormsProof
