import Fixtures.EntryPositions
import Fixtures.WritePremises
import Whitefoot.DescribeProof.EntryArguments

/-!
# What the premises of a function's entry admit, and what they refuse

`entryArgumentsApart` rests on what a function's entry says of the positions a caller
compares (`EntryPositionsRead`), on the paths chapter 9 lists of its row and contract
(`EntryRegionsListed`), and on the type of what each reference parameter leads to
(`ParametersTyped`). Each has an instance here that meets it and one that does not.
-/

namespace EntryPremises

open Kernel Probe.Calls RelProbe StateProbe
open RegionReads

/-! ## A position a requirement names by a term

`requires a^[i + 1_u64] == 9_u64`, called with the window `7, 8, 9` and with `i` at `1`. -/
namespace Positions

open EntryPositions (setting element sig store params frame)

def next : Term := .add (.name "i") (lit 1)

def requirement : Stated := .rel (.cmp .eq (element "a" next) (lit 9))

/-- Chapter 9's declaration of the function. -/
def own : Boundary FTy RelClause :=
  { params := [refP "a", refP "b", valP "i"], results := [], row := [], waits := false,
    requires := [{ requirement := true, stated := requirement }], ensures := [], supplied := false }

/-- Every position is the symbol `0`. -/
def answers : OverlapAt FTy :=
  { overlapAt [] with
    resolve := fun p => some (.path ⟨p.root, p.steps.map fun s => match s with
      | .index _ => .index .u64 (.at 0)
      | s => stepOf s⟩) }

/-- The names and symbols two steps have at one position. -/
def pairsOf : RStep → StepR FTy → List (String × Sym)
  | .index n, .index _ s => [(n, s)]
  | .index n, .segment _ s => [(n, s)]
  | .page n, .page _ s => [(n, s)]
  | .range n m, .range _ lo hi => [(n, lo), (m, hi)]
  | _, _ => []

theorem paired {r : RStep} {t : StepR FTy} {n : String} {s : Sym} (h : (n, s) ∈ pairsOf r t) : PositionPair r t n s := by
  unfold pairsOf at h
  split at h
  · cases List.mem_singleton.1 h
    exact .index _ _ _
  · cases List.mem_singleton.1 h
    exact .segment _ _ _
  · cases List.mem_singleton.1 h
    exact .page _ _ _
  · rcases List.mem_cons.1 h with e | h
    · cases e
      exact .lower _ _ _ _ _
    · cases List.mem_singleton.1 h
      exact .upper _ _ _ _ _
  · cases h

/-- Whether each term has the value of the symbol at the position it names. -/
def agree (terms : List Term) (eval : Term → Option Int) (val : Valuation) : Bool :=
  (comparedCovers own).all fun x => match answers.resolve x.2 with
    | some (.path p) => (x.2.steps.zip p.steps).all fun y => (pairsOf y.1 y.2).all fun z =>
        terms.all fun e => !(ownKey own e == z.1) ||
          (decide (eval e.norm = some ((val z.2 : Nat) : Int)) && decide (eval e = some ((val z.2 : Nat) : Int)))
    | _ => true

/-- Whether some term has another offset than the symbol at the position it names. -/
def differ (terms : List Term) (eval : Term → Option Int) (val : Valuation) : Bool :=
  (comparedCovers own).any fun x => match answers.resolve x.2 with
    | some (.path p) => (x.2.steps.zip p.steps).any fun y => (pairsOf y.1 y.2).any fun z =>
        terms.any fun e => ownKey own e == z.1 && match eval e.norm with
          | some (.ofNat k) => !(val z.2 == k)
          | _ => false
    | _ => false

theorem read_of_agree {terms : List Term} {eval : Term → Option Int} {val : Valuation}
    (h : agree terms eval val = true) : CoversRead own answers terms eval val := by
  intro w c p mem res i r t n s hr ht pair e he key
  have one := List.all_eq_true.1 h _ mem
  simp only [res] at one
  have both := List.all_eq_true.1 one (r, t) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hr, ht⟩))
  have listed : (n, s) ∈ pairsOf r t := by cases pair <;> simp [pairsOf]
  have ok := List.all_eq_true.1 (List.all_eq_true.1 both _ listed) e he
  simp only [key, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨fun _ => by rw [ok.1]; rfl, fun k hk => Int.ofNat.inj (Option.some.inj (ok.1.symm.trans hk)), fun _ _ => ok.2⟩

theorem not_read_of_differ {terms : List Term} {eval : Term → Option Int} {val : Valuation}
    (h : differ terms eval val = true) : ¬ CoversRead own answers terms eval val := by
  intro read
  obtain ⟨⟨w, c⟩, mem, h⟩ := List.any_eq_true.1 h
  dsimp only at h
  split at h
  · rename_i p res
    obtain ⟨⟨r, t⟩, both, h⟩ := List.any_eq_true.1 h
    obtain ⟨i, at_⟩ := List.getElem?_of_mem both
    obtain ⟨hr, ht⟩ := List.getElem?_zip_eq_some.1 at_
    obtain ⟨⟨n, s⟩, listed, h⟩ := List.any_eq_true.1 h
    obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
    obtain ⟨key, h⟩ := Bool.and_eq_true_iff.1 h
    dsimp only at h
    split at h
    · rename_i k value
      have same : val s = k := (read w c p mem res i r t n s hr ht (paired listed) e he (beq_iff_eq.1 key)).2.1 k value
      simp [same] at h
    · cases h
  · cases h

abbrev signature : EntrySig setting := sig requirement

/-- The value the entry reads each term at. -/
abbrev index (d : FormalReads) : Term → Option Int := entryIndex setting signature (store []) params d

-- The requirement holds of these arguments, and its position is `2`.
#guard decideStated setting.toRelSetting (frame []) requirement
#guard (entryRoots setting signature).known.length == 2
#guard (positionTerms setting (formalReads setting signature "a")).length == 1

/-- The symbol of the position stands for `i + 1`. -/
theorem holds : EntryPositionsRead setting own answers (fun _ => 2) signature params (store []) where
  positions := by
    intro r d known
    have all : ((entryRoots setting signature).known.all fun x =>
        agree (positionTerms setting x.2) (index x.2) (fun _ => 2)) = true := by decide +kernel
    exact read_of_agree (List.all_eq_true.1 all _ known)
  counted := by
    intro r d known row mem
    have all : ((entryRoots setting signature).known.all fun x => x.2.rows.isEmpty) = true := by decide +kernel
    rw [List.isEmpty_iff.1 (List.all_eq_true.1 all _ known)] at mem
    cases mem
  known := by
    intro r d known region mem missing
    have all : ((entryRoots setting signature).known.all fun x =>
        ((clausesOf x.2).regions setting (index x.2) true).all fun g => g.all fun
          | .missing => false
          | _ => true) = true := by decide +kernel
    exact Bool.false_ne_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 all _ known) _ mem) _ missing)

/-- The symbol stands for the element after it. -/
theorem refused : ¬ EntryPositionsRead setting own answers (fun _ => 3) signature params (store []) := by
  intro h
  have some_ : ((entryRoots setting signature).known.any fun x =>
      differ (positionTerms setting x.2) (index x.2) (fun _ => 3)) = true := by decide +kernel
  obtain ⟨⟨r, d⟩, known, other⟩ := List.any_eq_true.1 some_
  exact not_read_of_differ other (h.positions r d known)

end Positions

/-! ## The regions of a parameter at the entry

`f(b: &Pair)` has the row `writes(b.hi)`. -/
namespace Regions

open WritePremises WritePremises.Regions

abbrev signature : EntrySig fields := one fields (T.ref T.pair)

theorem referent : fields.referent (T.ref T.pair) = some T.pair := same_of (α := Option T) (by decide +kernel)

theorem mode : (formalReads fields signature "b").mode = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
theorem reads : (formalReads fields signature "b").reads = [] := List.isEmpty_iff.1 (by decide +kernel)
theorem writes : (formalReads fields signature "b").writes = [hi] := by decide +kernel
theorem requirements : (formalReads fields signature "b").requirements = [] := List.isEmpty_iff.1 (by decide +kernel)
theorem postconditions : (formalReads fields signature "b").postconditions = [] :=
  List.isEmpty_iff.1 (by decide +kernel)

theorem listed_of {d : FormalReads} (name : d.parameter = "b") (mode : d.mode = none) (reads : d.reads = [])
    (writes : d.writes = [hi]) (requirements : d.requirements = []) (postconditions : d.postconditions = []) :
    EntryListed fields cells (grow "hi").boundary answers d T.pair .record where
  rows := by
    intro eval val _ row mem
    obtain rfl : row = hi := by simpa [FormalReads.rows, reads, writes] using mem
    refine ⟨ent .writes "b" [.field "hi"], List.mem_singleton_self _, name.symm, fun _ => rfl, by decide +kernel,
      [.field 1], ?_, goes mode _ _, fun _ => ⟨goes mode _ _, fun _ => ⟨rfl, by simp, by simp [RowRegion.region, hi], ?_⟩,
        fun no => by cases no⟩⟩
    · rw [name]
      exact resolved_hi
    · intro i z b s step
      have step : ([.field "hi"] : ObservationPath)[i]? = some (.index z) := step
      cases i <;> simp at step
  contracts := by
    intro eval val _ r mem
    simp [clausesOf, FormalReads.regions, FormalReads.rows, requirements, postconditions] at mem
  selects := by
    intro row mem
    obtain rfl : row = hi := by simpa [FormalReads.rows, reads, writes] using mem
    exact RowRegion.selects_plain rfl rfl rfl _
  ranges := by
    intro ranged
    rw [mode] at ranged
    cases ranged

/-- The regions of the entry are listed where chapter 9's row is `writes(b.f)`. -/
def Listed (f : String) : Prop :=
  EntryRegionsListed fields cells [(point, signature)] (fun _ => some (0, 0)) [owned] [grow f] (fun _ _ => answers) names

theorem holds : Listed "hi" := by
  intro p sig mem fn j node body f b n o isBody view x ty rty param refers _
  cases List.mem_singleton.1 mem
  cases node
  cases isBody
  rw [viewed] at view
  cases view
  cases List.mem_singleton.1 param
  obtain rfl : T.pair = rty := Option.some.inj (referent.symm.trans refers)
  exact ⟨.record, List.mem_singleton_self _, listed_of rfl mode reads writes requirements postconditions⟩

/-- Chapter 9's row has no entry by the path the state counts as written. -/
theorem refused : ¬ Listed "lo" := by
  intro h
  obtain ⟨_, _, listed⟩ := h point signature (List.mem_singleton_self _) 0 0 rfl owned (grow "lo") (oneNode []) 0
    answers rfl (viewed "lo") "b" (T.ref T.pair) T.pair (List.mem_singleton_self _) referent
    (by simp [SelectionsEnd, FormalReads.rows, reads, writes, hi])
  have none_ : positionTerms fields (formalReads fields signature "b") = [] := List.isEmpty_iff.1 (by decide +kernel)
  obtain ⟨e, mem, -, -, written, -⟩ := listed.rows (fun _ => none) (fun _ => 0)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ e he => by rw [none_] at he; cases he) hi
    (by simp [FormalReads.rows, reads, writes])
  have mem : e ∈ [ent .writes "b" [.field "lo"]] := mem
  cases List.mem_singleton.1 mem
  exact absurd written (by decide +kernel)

/-- The answers of `answers` cut before the first step of each path. -/
def cut : OverlapAt FTy := { answers with resolve := fun p => some (.path ⟨p.root, []⟩) }

/-- `b.hi` goes the way of the cut path as far as that leads, so each entry has a
declared path of its own there. -/
theorem cut_goes {d : FormalReads} (name : d.parameter = "b") (mode : d.mode = none) (reads : d.reads = [])
    (writes : d.writes = [hi]) (eval : Term → Option Int) (val : Valuation) :
    ∀ row ∈ d.rows, ∃ e ∈ (grow "hi").boundary.row, e.root = d.parameter ∧ (row ∈ d.writes → (e.cat == .writes) = true) ∧
      writtenAs row e.steps = true ∧
      ∃ ts, cut.resolve ⟨.refParam d.parameter, e.steps⟩ = some (.path ⟨.refParam d.parameter, ts⟩) ∧
        Goes fields cells d (fun x => eval (.name x)) val T.pair .record (row.region eval) ts := by
  intro row mem
  obtain rfl : row = hi := by simpa [FormalReads.rows, reads, writes] using mem
  refine ⟨ent .writes "b" [.field "hi"], List.mem_singleton_self _, name.symm, fun _ => rfl, by decide +kernel, [], rfl, ?_⟩
  exact (sibling d mode eval val).1

/-- The path is not the whole of the written region (`CountedRow`), which alone
refuses these answers. -/
theorem cut_refused : ¬ EntryListed fields cells (grow "hi").boundary cut (formalReads fields signature "b") T.pair .record := by
  intro listed
  have none_ : positionTerms fields (formalReads fields signature "b") = [] := List.isEmpty_iff.1 (by decide +kernel)
  have written : hi ∈ (formalReads fields signature "b").writes := by simp [writes]
  obtain ⟨e, -, -, -, -, ts, resolved, -, counted⟩ := listed.rows (fun _ => none) (fun _ => 0)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ e he => by rw [none_] at he; cases he) hi
    (by simp [FormalReads.rows, reads, writes])
  have resolved : some (Loc.path (⟨.refParam (formalReads fields signature "b").parameter, []⟩ : RPlace FTy)) =
      some (.path ⟨.refParam (formalReads fields signature "b").parameter, ts⟩) := resolved
  injection resolved with resolved
  injection resolved with resolved
  injection resolved with _ steps
  subst steps
  have length := ((counted written).2.1 rfl).1
  simp [RowRegion.region, hi] at length

end Regions

/-! ## What a parameter leads to

`x: &u64` refers to the word `w`. -/
namespace Leads

def cells : TypeCells FTy := { callCells with primitive := fun t => t == .u64 }

def act : ActId := ([], 0)

def word : Place := ⟨.binding act "w", []⟩

def store (v : Owned) : Store :=
  { roots := [(.binding act "w", .owned v), (.binding act (entryName "x"), .ref word)] }

def types : Root → Option FTy := fun r => if r == .binding act "w" then some .u64 else none

theorem leads {v : Owned} (h : (store v).root? (.binding act (entryName "x")) = some (.ref word)) :
    rootSel (store v) act (.refParam "x") = some (.one word) := by
  simp only [rootSel, h]

/-- A typed place at or below the word is the word. -/
theorem below_word {v : Owned} {b : FTy} {c : Place} (h : word.covers c = true)
    (type : RowEdit.addressTy cells (store v) types c = some b) : c = word := by
  obtain ⟨r, p⟩ := c
  have root : r = word.root := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).1
  subst root
  cases p with
  | nil => rfl
  | cons i rest =>
    have at_ : types word.root = some .u64 := by decide +kernel
    simp only [RowEdit.addressTy, at_, Option.bind_some] at type
    cases type

theorem holds : ParametersTyped cells types (store (.int 64 false 3)) act [("x", .u64, .ref)] := by
  intro y t mem x sel
  cases List.mem_singleton.1 mem
  rw [leads (by decide +kernel)] at sel
  cases sel
  have typed : RowEdit.addressTy cells (store (.int 64 false 3)) types word = some .u64 := by decide +kernel
  refine ⟨.u64, rfl, fun q hq => ?_⟩
  cases List.mem_singleton.1 hq
  refine ⟨.inl typed, fun c b v covers type value => ?_⟩
  obtain rfl := below_word covers type
  have there : ownedAt (store (.int 64 false 3)) word = some (.int 64 false 3) := by decide +kernel
  cases typed.symm.trans type
  cases there.symm.trans value
  exact ⟨1, by decide +kernel⟩

/-- The word holds no `u64`. -/
theorem refused : ¬ ParametersTyped cells types (store .unit) act [("x", .u64, .ref)] := by
  intro h
  obtain ⟨_, _, below⟩ := h "x" .u64 (List.mem_singleton_self _) _ (leads (by decide +kernel))
  obtain ⟨k, fits⟩ := (below word (List.mem_singleton_self _)).2 word .u64 .unit (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  cases k with
  | zero => simp [fitsF] at fits
  | succ k => simp [fitsF, cells, callCells, Owned.isInt] at fits

end Leads

#print axioms Kernel.entryArgumentsApart

end EntryPremises
