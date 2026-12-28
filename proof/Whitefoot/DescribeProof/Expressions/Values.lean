import Whitefoot.DescribeProof.Expressions.Borrows
import Whitefoot.DescribeProof.Expressions.Constructions
import Whitefoot.DescribeProof.Forms.Simple

/-!
# The end of an expression (part L8, #2182)

An atom may hand a reference on to another walk. The user of a borrow
supplies its target in the store at that handoff (`BorrowPresent`).
Operations and constructions already have this condition for their operands
from the reading. Only an exchange has writes after its operands. Its case
is supplied by the walker.
-/

namespace Kernel.DescribeProof

open RootTypes

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- A name in scope belongs to the activation. The alternative in
`RootsPlaced` for the state held by an atomic statement concerns the
referent, never the binding. -/
theorem OperandPremises.namesPlaced (given : OperandPremises env start received m prior s f K fn rd q written)
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {acc : List RowEvent} {acts : List (Act (R.setting src))}
    (row : InRow R src m prior s f acc acts st b held) : NamesPlaced rd.names f.readAct st b held := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  intro v holds covers x r scope
  have own := (row.1.named h.accepts h.reads h.laws given.fn_ listed scope).2
  exact ((row.2.2 v holds covers r).resolve_right fun other => other.1 own).trans (FormsProof.reading_place own)

/-- A borrow of one place names a place in the store when the walk gives
the reference, and a whole root holds an owned value then. A run has its own formation step. -/
def BorrowPresent {σ : StateSetting} {act : ActId} (K : Walking σ Q act E) (e : Tree)
    (W : (Held → Row Q) → Row Q) (initial : Store) : Prop :=
  borrowedOutright e ≠ none →
    ∀ t events p keys, K.Ends initial W (.gives t events (.ref p keys)) → t.borrowedThere p = true

/-- One atom, with the continuation that will use its value. -/
theorem atom_evaluated (atoms : ∀ n, AtomsTo K fn rd q written n)
    {a : Tree} (is : a.prod = "atom") (typed : (q, written (atomExpr a)) ∈ typedExprs fn)
    {fuel fuel' : Nat} {name x : String} {acts : List (Act (R.setting src))}
    (gives : atomActs rd name fuel' a = some (acts, x))
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {acc : List RowEvent} {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a k) acc st b)
    (present : BorrowPresent K (atomExpr a)
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) b.store) :
    Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) k acts
      (fun st _ v h => StandsFor rd st (atomExpr a) x v h) (Alike E) [] acc st b held := by
  refine (atoms fuel fuel (Nat.le_refl _) a is typed fuel' name acts x gives later st b held acc k edge placed
    row).resolve_left ?_
  rintro ⟨borrow, t, events, p, keys, walk, missing⟩
  cases missing.symm.trans (present borrow t events p keys walk)

/-- Every expression with acts has one of the four evaluations. -/
theorem expression_form {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (is : e.prod = "expr") (gives : exprActs prm sp source rd truth fuel name e = some (acts, x)) :
    (∃ ak, e = atomExpr (.node "atom" ak)) ∨
    (∃ r args, rowApplied prm source e = some (r, args)) ∨
    (∃ ck tag fields, e.kids = [.node "call" ck] ∧
      resolveCall prm source (.node "call" ck) = .construction tag fields) ∨
    (∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm source (.node "call" ck) = .exchange) := by
  unfold exprActs at gives
  dsimp only at gives
  split at gives
  · next a op b kids =>
    refine .inr (.inl ⟨rowKeyOf (String.join (op.tokens.map (·.text))) [], [a, b], ?_⟩)
    unfold rowApplied
    rw [kids] <;> rfl
  · next ak kids =>
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    have eq : l = [.node "atom" ak] := kids
    exact .inl ⟨ak, by rw [eq]; rfl⟩
  · next row rest kids =>
    refine .inr (.inl ⟨rowKeyOf (String.join (row.tokens.map (·.text))) [], rest.filter (·.prod == "atom"), ?_⟩)
    unfold rowApplied
    rw [kids] <;> rfl
  · next ck kids =>
    cases target : resolveCall prm source (.node "call" ck) with
    | operation row =>
      refine .inr (.inl ⟨rowKeyOf row (callTargs ck), (callArgs ck).map (·.2), ?_⟩)
      unfold rowApplied
      dsimp only
      rw [kids]
      show (match resolveCall prm source (.node "call" ck) with
        | .operation r => some (rowKeyOf r (callTargs ck), (callArgs ck).map Prod.snd)
        | _ => none) = _
      rw [target] <;> rfl
    | construction tag fields => exact .inr (.inr (.inl ⟨ck, tag, fields, kids, target⟩))
    | exchange => exact .inr (.inr (.inr ⟨ck, kids, target⟩))
    | _ => rw [target] at gives; cases gives
  · cases gives

/-- The common evaluation of a row's expression and a guard. The only case
left to the caller is the one that exchanges two places. -/
theorem expression_taken (given : OperandPremises env start received m prior s f K fn rd q written)
    (atoms : ∀ n, AtomsTo K fn rd q written n) {e : Tree} (typed : (q, written e) ∈ typedExprs fn)
    {fuel fuel' : Nat} {name x : String} {acts : List (Act (R.setting src))}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) {later : List (Act (R.setting src))} {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {acc : List RowEvent} {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc st b)
    (present : BorrowPresent K e (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) b.store)
    (exchange : ∀ ck, e.kids = [.node "call" ck] →
      resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange →
      EndsTaken K (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) acts
        (fun st _ v h => StandsFor rd st e x v h) acc st b held) :
    EndsTaken K (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) acts
      (fun st _ v h => StandsFor rd st e x v h) acc st b held := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  obtain ⟨_, held_, back, _, _⟩ := reading_written h.reads (List.mem_of_find?_eq_some given.fn_) listed
  have is : e.prod = "expr" := by
    rw [back] at typed
    exact (written_prod held_ e).symm.trans (typed_prod _ typed)
  rcases expression_form is gives with
    ⟨ak, rfl⟩ | ⟨r, args, applied⟩ | ⟨ck, tag, fields, kids, target⟩ | ⟨ck, kids, target⟩
  · rw [exprActs_atom] at gives
    exact (atom_evaluated atoms (a := .node "atom" ak) (fuel := fuel) (k := k) rfl typed gives edge placed row
      present).taken
  · exact operation_taken given atoms applied typed gives edge placed row
  · exact construction_taken given atoms kids target typed gives edge placed row
  · exact exchange ck kids target

end Kernel.DescribeProof
