import Fixtures.RowActsInstances
import Whitefoot.StateJudgments
import Whitefoot.StateProof.Growing
import Whitefoot.DescribeProof.Expressions.Constructions

/-!
# The conditions of an undefined operation or subscript

`AcceptedOperationsDefined` says that an accepted program reaches no site that
is undefined (`Whitefoot/DescribeStatements.lean`). Each program point here is
a state that covers an arrival at which an operation or a subscript has no
result, while the judgment of it refuses nothing under a sound derivation. A
site without the condition the point fails would make the statement false:

- the operand holds a value of the type the state gives it (`IllTypedOffset`):
  no frame the state describes has a root that holds the value, so a sound
  derivation may answer anything of a name bound to it;
- the reference is to a run by what the state records (`PlainTarget`): the
  judgment asks the length of the place it is recorded to refer to. A run that
  the state records as a place has no content there, so no such point is a site;
- a row of the operation table is outside its Domain (`RowWithoutResult`):
  the judgment asks for the Domain, not for a result;
- the last act before the site gives the base or the offset
  (`OffsetNotGiven`): the judgment asks in the state after the last act that
  does, and an offset made since has no value there.
-/

namespace OperationSites

open Kernel RelProbe StateProbe StateCounter

/-! ## What a subscript of a run comes to -/

/-- Whether the state records a run where a subscript goes first, whether the
offset holds a value of its type, and whether it is past the run's elements. -/
structure Offset where
  run : Bool
  typed : Bool
  past : Bool
  deriving BEq, Repr

def offsetOf {σ : StateSetting} (st : State σ) (v : SValuation) (act : Act σ) : Option Offset := do
  let p ← act.place?
  let .index i :: _ := p.path | none
  let es ← runElements st (evalAll σ v st) p.base
  let some (.owned (.int 64 false z)) := contentIn (evalAll σ v st) (st.canon i) | none
  return {
    run := st.startsInRun p.base
    typed := (st.tyOf (st.canon i)).any (typedHeld σ (.owned (.int 64 false z)))
    past := decide ((es.length : Int) ≤ z) }

/-- Whether the last of the acts before an act gives the base or the offset of
its first subscript. -/
def lastGives {σ : StateSetting} (pre : List (Act σ)) (act : Act σ) : Bool :=
  act.place?.any fun p => pre.getLast?.any fun last => (p.namesTo 1).any last.gives

/-- Whether the judgment of an act's subscripts refuses nothing after the acts
`pre`, `st` being the state before them. -/
def subscriptsPass {σ : StateSetting} (derives : State σ → Obligation → Bool) (st : State σ) (pre : List (Act σ))
    (act : Act σ) : Bool :=
  act.place?.any fun p => !p.path.isEmpty && (judgeSubscripts derives st pre p).isEmpty

/-! ## Derivations of names no frame holds -/

/-- A name the frame's obligation reads is the name of a root of the frame,
where the setting has no constant of the name. -/
theorem root_of_read {f : RelFrame cx.toRelSetting} (hb : f.bound = []) {x : String} (hc : cx.constant x = none)
    (hr : readHolds cx.toRelSetting f (.name x) = true) : ∃ e ∈ f.roots, e.name = x := by
  cases he : f.lookup x with
  | some e =>
    unfold RelFrame.lookup at he
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩
  | none =>
    simp [readHolds, readAt, evalVal, constRead, hb, he, hc] at hr

theorem reads_left {f : RelFrame cx.toRelSetting} {x y : String}
    (h : frameReads cx f (Obligation.rootReads (.entails [] (.rel (.cmp .lt (.name x) (.name y))))) = true) :
    readHolds cx.toRelSetting f (.name x) = true := by
  refine List.all_eq_true.1 h _ ?_
  have e : Obligation.rootReads (.entails [] (.rel (.cmp .lt (.name x) (.name y)))) = [.name x, .name y] := rfl
  rw [e]
  exact List.mem_cons_self

/-- Answers of a comparison whose left side is a name the state does not have. -/
def unbound (st : Cx) : Obligation → Bool
  | .entails [] (.rel (.cmp .lt (.name x) (.name _))) =>
    (st.names.lookup x).isNone && (cx.constant x).isNone
  | _ => false

theorem unbound_sound : DerivesSound cx unbound := by
  intro st o f _ h hm hr _ _
  unfold unbound at h
  split at h
  · rename_i x y
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨_, hb, roots, _⟩ := hm
    obtain ⟨e, he, rfl⟩ := root_of_read hb h.2 (reads_left hr)
    obtain ⟨r, _, hn, _⟩ := roots e he
    rw [h.1] at hn
    cases hn
  · cases h

/-- Answers of a comparison whose left side is a name bound to the length of a
run where the state gives it the type of a pair. -/
def lengthAsPair (st : Cx) : Obligation → Bool
  | .entails [] (.rel (.cmp .lt (.name x) (.name _))) =>
    st.WellFormed && (cx.constant x).isNone &&
      ((st.names.lookup x).bind (st.roots.lookup ·)).any fun ver =>
        (st.tyOf ver).any (asT · == T.pair) && st.nodes.any fun n => n.name == ver &&
          match n.kind with
          | .ver (.value j) => st.nodes.any fun m => m.name == j &&
              match m.kind with
              | .val (.extent _) => true
              | _ => false
          | _ => false
  | _ => false

theorem lengthAsPair_sound : DerivesSound cx lengthAsPair := by
  intro st o f v h hm hr _ _
  unfold lengthAsPair at h
  split at h
  · rename_i x y
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hw, hc⟩, h⟩ := h
    obtain ⟨_, hb, roots, typed, _⟩ := hm
    obtain ⟨e, he, rfl⟩ := root_of_read hb hc (reads_left hr)
    obtain ⟨r, ver, hn, hroot, content, ty⟩ := roots e he
    rw [hn, Option.bind_some, hroot, Option.any_some, ty, Option.any_some] at h
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨pair, n, hnode, name, h⟩ := h
    split at h
    · rename_i j kind
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨m, hm, mname, h⟩ := h
      split at h
      · rename_i ref mkind
        have c1 := StateProof.Growing.node_content hw v hnode
        rw [name, content] at c1
        unfold evalNode nodeContent at c1
        rw [kind] at c1
        dsimp only at c1
        rw [← mname] at c1
        have c2 := StateProof.Growing.val_content hw hm mkind c1.symm
        unfold nodeContent at c2
        rw [mkind] at c2
        have t := typed e he
        obtain ⟨k, hk⟩ : ∃ k : Int, e.held = .owned (.int 64 false k) := by
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at c2
          obtain ⟨_, _, c2⟩ := c2
          split at c2
          · exact ⟨_, (Option.some.inj c2).symm⟩
          · cases c2
        have pair' : e.ty = (T.pair : cx.Ty) := pair
        rw [hk, pair'] at t
        cases t
      · cases h
    · cases h
  · cases h

/-! ## An offset that holds no value of its type -/

namespace IllTypedOffset

open RowActsInstances

/-- The entry of a function with a run `p`, and a value of the type of a pair
that is the length of the run. -/
def st : Cx := (stateAtEntry cx Subscripts.sig).addNode "j" (.val (.extent "&p")) T.pair

def pre : List (Act cx) := [.read "r" "p" []]
def act : Act cx := .readThrough "z" "r" [.index "j"]

#guard st.has "&p"
#guard (StatementInstances.takeActs (Subscripts.valuation 0 1) st pre (Subscripts.arrival 0 1)
  (Subscripts.valuation 0 1)).any fun (a, v) =>
    StatementInstances.coversB (st.applyAll pre) a v &&
      offsetOf (st.applyAll pre) v act == some { run := true, typed := false, past := true }
#guard lastGives pre act
#guard subscriptsPass lengthAsPair st pre act

end IllTypedOffset

/-! ## An offset the judgment's state does not have -/

namespace OffsetNotGiven

open RowActsInstances

def st : Cx := stateAtEntry cx Subscripts.sig

/-- The second act makes the value `length f`, the two elements of `b`, beside
the reference it gives a name. -/
def pre : List (Act cx) := [.read "r" "p" [], .form "f" "b" [] (T.ref (T.arr u64)) (some (.lit 64 false 2))]
def act : Act cx := .readThrough "z" "r" [.index "length f"]

#guard StatementInstances.coversB (st.applyAll pre) (Subscripts.arrival 0 1) (Subscripts.valuation 0 1)
#guard offsetOf (st.applyAll pre) (Subscripts.valuation 0 1) act ==
  some { run := true, typed := true, past := true }
#guard !lastGives pre act
#guard subscriptsPass unbound st pre act

end OffsetNotGiven

/-! ## A reference that is to no run by what the state records -/

namespace PlainTarget

/-- The probes' setting, with four elements in each array. -/
def fours : StateSetting :=
  { cx with
    measureFacts := fun ty m _ r => match asT ty, m with
      | .arr _, "len" => [.cmp .eq r (.lit 64 false 4)]
      | _, _ => [] }

/-- Answers of a comparison of two literals that is true. -/
def literals (_ : State fours) : Obligation → Bool
  | .entails [] (.rel (.cmp .lt (.lit _ _ a) (.lit _ _ b))) => decide (a < b)
  | _ => false

theorem literals_sound : DerivesSound fours literals := by
  intro st o f _ h _ _ _ _
  unfold literals at h
  split at h
  · intro _
    exact congrArg some h
  · cases h

def words : Owned := OwnFixture.storage 4 4 0 [some (u 1), some (u 2), some (u 3), some (u 4)]

/-- `b` is an array, and `ref` is recorded to refer to it. -/
def st : State fours :=
  ((stateAtEntry fours
      { fn := "f", params := [], ctx := {},
        contract := { params := [], result := "result", requires := [], ensures := [] } }).applyAll
    [.lit "words" words (T.arr u64), .declare "b" "b" "words" "b0"]).addNode "ref"
      (.val (.summary [{ cond := [], root := "b", ver := "b0", path := [] }])) (T.ref (T.arr u64))

def a : ArrivalAt fours :=
  { store := storeOf [("b", .owned words)], entry := storeOf [("b", .owned words)], history := ([] : List Root),
    place := fun r => some (pl r), took := fun _ => none }

/-- `ref` holds a run of two elements of `b`. -/
def v : SValuation :=
  { base := fun _ => none, took := a.took, place := a.place
    own := fun x => if x == "ref" then
        some (.range (pl "b").run [(pl "b").below [Layout.slots, 0], (pl "b").below [Layout.slots, 1]] [])
      else none }

def pre : List (Act fours) := [.lit "i" (u 3) u64]
def act : Act fours := .readThrough "z" "ref" [.index "i"]

#guard StatementInstances.coversB (st.applyAll pre) a v
#guard (contentIn (evalAll fours v (st.applyAll pre)) "ref").isNone && offsetOf (st.applyAll pre) v act == none
#guard lastGives pre act
#guard subscriptsPass literals st pre act

end PlainTarget

/-! ## A row of the operation table with no result inside its Domain -/

namespace RowWithoutResult

def ownTy (t : cx.Ty) : Option Ty :=
  match asT t with
  | .int b s => some (.int b s)
  | _ => none

def sp : SourceStateParams cx :=
  { entry := fun _ => none, declared := fun _ => none, litTy := fun _ => none, exprTy := fun _ _ _ => none
    refOf := fun _ => none, stateOf := fun _ => none, headerInvariants := fun _ _ => []
    localInvariant := fun _ _ => none
    separation := fun _ _ => none
    rowReading := fun st r args => (readOccurrence ownTy st r args).map (.occurrence (Inventory.of []) [] ·) }

def st : Cx := (stateAtEntry cx (sigOf [])).applyAll [.lit "a" (u 1) u64, .lit "b" (u 2) u64]
def a : ArrivalAt cx := arriveCx []
def v : SValuation := val a []
def row : String := "+wrap"

#guard covers st a v
#guard ["a", "b"].all fun x => (contentIn (evalAll cx v st) (st.canon x)).any fun h =>
  (st.tyOf (st.canon x)).any (typedHeld cx h)
#guard (cx.apply row [u 1, u 2]).isNone
#guard match OpFamily.ofSpelling? (rowKeyParts row).1 with
  | some (.op o) => o.domainAt [] [u 1, u 2] == some true
  | _ => false
#guard (judgeRowAct sp never st row ["a", "b"]).isEmpty

/-- Even a missing result and the right types do not suffice. The
operand contents force the one pair at which the Domain is true. -/
theorem inside_domain : ¬ SiteUndefined cx st v (.row "c" row ["a", "b"] u64) := by
  rintro (⟨_, _, _, _, ws, eq, len, holds, _, outside⟩ | past | ⟨_, _, _, _, _, interval, _⟩)
  · cases eq
    rcases ws with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · cases len
    · cases len
    have left : some (Held.owned (u 1)) = some (.owned x) :=
      (holds "a" x List.mem_cons_self).1
    have right : some (Held.owned (u 2)) = some (.owned y) :=
      (holds "b" y (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have tail : rest = [] := by
      cases rest with
      | nil => rfl
      | cons => cases len
    subst rest
    cases left
    cases right
    have bad := outside .addWrap [] (by decide +kernel) rfl
    exact absurd bad (by decide +kernel)
  · exact past
  · cases interval

end RowWithoutResult

namespace Expressions

open RowWithoutResult Kernel.DescribeProof

private def reads : ActReads cx :=
  { names := [], litTy := fun _ => some u64, exprTy := fun _ => some u64 }

private def sum := st.applyRow "c" "+" ["a", "b"] u64

theorem table_sum : tableOperation "+" [] [u 1, u 2] = .ok (u 3) := rfl

theorem addition (e : Tree) : StandsFor reads sum e "c" v (.owned (u 3)) := by
  refine ⟨rfl, ?_⟩
  intro t eq
  cases eq
  rfl

theorem wrong_sum (e : Tree) : ¬ StandsFor reads sum e "c" v (.owned (u 4)) := by
  intro named
  have bad : some (Held.owned (u 3)) = some (.owned (u 4)) := named.1
  cases bad

/-- Unsigned subtraction of two from one stops after the two operands. -/
theorem underflow : SiteUndefined cx st v (.row "c" "-" ["a", "b"] u64) := by
  refine .inl ⟨"c", "-", ["a", "b"], u64, [u 1, u 2], rfl, rfl, ?_, rfl, ?_⟩
  · intro x w mem
    change (x, w) ∈ [("a", u 1), ("b", u 2)] at mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact ⟨rfl, u64, rfl, rfl⟩
    · cases List.mem_singleton.mp tail
      exact ⟨rfl, u64, rfl, rfl⟩
  · exact table_undefined (row := "-") (targs := []) (why := domainFailureText "-")
      (ws := [u 1, u 2]) rfl (by decide +kernel)

/-- The arguments arrived in reverse field order. -/
theorem fields (k : Held → Row SourcePt) :
    constructed [some "b", some "a"] 0 ["a", "b"] [.owned (u 2), .owned (u 1)] k =
      k (.owned (.agg false 0 (.full (u 1) (.full (u 2) .nil)))) := rfl

theorem empty_variant (k : Held → Row SourcePt) :
    constructed [] 1 [] [] k = k (.owned (.agg false 1 .nil)) := rfl

end Expressions

end OperationSites
