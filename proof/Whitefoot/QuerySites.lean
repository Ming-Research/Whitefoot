import Whitefoot.QueryMeasures
import Whitefoot.StateProof.HeaderAnswers

/-! # Positive answers at the asking node

A reader supplies the typed occurrences of comparisons and bounds. The
row supplies storage observations for its operands before any question
is considered. Neither is supplied by the Boolean answer function.
-/

namespace Kernel.ArrivalValues

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}
  {T : Type} {b : Body T} {j : Nat} {act : ActId} {val v : Valuation} {tc : TypeCells T}

/-- A page operand identifies the type on the actual step, even though
the translation to a term uses only the type of the base. -/
def PageStep (b : Body T) (j : Nat) (tag : T) (i : Sym) : Prop :=
  ∃ node e p, b.nodes[j]? = some node ∧ node.evs.head? = some e ∧
    p ∈ e.places ∧ StepR.page tag i ∈ p.steps

/-- A reader's node-local inventory of operand positions. The base is
the entry path used for the bound (after resolving the site's operand).
The function and node indices are fixed before looking up a question. -/
structure Sites (tc : TypeCells T) (b : Body T) (j : Nat) (st : State σ) where
  compare : Cmp → Sym → Sym → Prop
  bound : Cmp → Sym → RPlace T → Prop
  page : T → Sym → RPlace T → Prop
  offset : Sym → Prop
  typed : ∀ i, offset i → OffsetAt b j st i
  lengths : ∀ p ty, Base tc b j st p ty → Prop
  windows : ∀ p ty, Base tc b j st p ty → Prop
  lengthBase : ∀ op i p, bound op i p → Σ ty, Base tc b j st p ty
  lengthPosition : ∀ op i p h, lengths p (lengthBase op i p h).1 (lengthBase op i p h).2
  lengthCell : ∀ op i p h, LengthCell σ (lengthBase op i p h).1
  pageBase : ∀ tag i p, page tag i p → Σ ty, Base tc b j st p ty
  pagePosition : ∀ tag i p h, windows p (pageBase tag i p h).1 (pageBase tag i p h).2
  pageCell : ∀ tag i p h, PageStep b j tag i → PageCell σ (pageBase tag i p h).1 tc tag

def Sites.listed (sites : Sites tc b j st) : Query T → Prop
  | .ne x y => sites.compare .ne x y ∧ sites.offset x ∧ sites.offset y
  | .lt x y => sites.compare .lt x y ∧ sites.offset x ∧ sites.offset y
  | .le x y => sites.compare .le x y ∧ sites.offset x ∧ sites.offset y
  | .ltLen i p => sites.bound .lt i p ∧ sites.offset i
  | .leLen i p => sites.bound .le i p ∧ sites.offset i
  | .ltPageCount tag i p => sites.page tag i p ∧ sites.offset i ∧ PageStep b j tag i
  | _ => False

/-- The physical reads of the row's listed operands at the node. -/
structure RowReads (sites : Sites tc b j st) (a : ArrivalAt σ) (act : ActId) (val : Valuation) : Prop where
  formation : Formation b j st a act val
  lengths : ∀ p ty base, sites.lengths p ty base → ∃ sel, Visit base a act val sel ∧ Extent σ ty a.store sel
  pages : ∀ p ty base, sites.windows p ty base → ∃ q w n, Visit base a act val (.one q) ∧
    StorageWord σ ty a.store q w n

theorem checkedAt (pt : AtPoint st a u) {sites : Sites tc b j st} (row : RowReads sites a act val)
    {q : Query T} (listed : sites.listed q) {o : Obligation} (tr : q.toObligation b j st = some o)
    (keys : KeyVals val v) : Checked st a u o (q.holds tc v a.store act = true) := by
  cases q with
  | ne x y =>
    refine twoOffsets pt row.formation keys (op := .ne) (sites.typed x listed.2.1)
      (sites.typed y listed.2.2) tr ?_
    intro h
    simp only [Query.holds, bne_iff_ne]
    intro eq
    exact (of_decide_eq_true h) (by rw [eq])
  | lt x y =>
    refine twoOffsets pt row.formation keys (op := .lt) (sites.typed x listed.2.1)
      (sites.typed y listed.2.2) tr ?_
    intro h
    simpa [Query.holds, Cmp.eval] using h
  | le x y =>
    refine twoOffsets pt row.formation keys (op := .le) (sites.typed x listed.2.1)
      (sites.typed y listed.2.2) tr ?_
    intro h
    simpa [Query.holds, Cmp.eval] using h
  | ltLen i p =>
    obtain ⟨sel, visit, extent⟩ := row.lengths _ _ _ (sites.lengthPosition .lt i p listed.1)
    refine lengthComparison pt row.formation keys (op := .lt) (sites.typed i listed.2)
      visit (sites.lengthCell .lt i p listed.1) extent tr ?_
    intro n read h
    simpa [Query.holds, read, Cmp.eval] using h
  | leLen i p =>
    obtain ⟨sel, visit, extent⟩ := row.lengths _ _ _ (sites.lengthPosition .le i p listed.1)
    refine lengthComparison pt row.formation keys (op := .le) (sites.typed i listed.2)
      visit (sites.lengthCell .le i p listed.1) extent tr ?_
    intro n read h
    simpa [Query.holds, read, Cmp.eval] using h
  | ltPageCount tag i p =>
    obtain ⟨q, w, n, visit, word⟩ := row.pages _ _ _ (sites.pagePosition tag i p listed.1)
    exact pageComparison pt row.formation keys (sites.typed i listed.2.1)
      visit (sites.pageCell tag i p listed.1 listed.2.2) word tr
  | _ => cases tr

/-- Static provenance of the reader's affirmative obligation answers.
The header branch and the row's apart answers have separate sources. -/
structure Questions (tc : TypeCells T) (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool)
    (fn j : Nat) (st : State σ) where
  sites : ∀ b, prog[fn]? = some b → Sites tc b j st
  listed : ∀ b h q o, pr fn j q = true → q.toObligation b j st = some o → (sites b h).listed q

/-- Inputs to the other branch, for the same frame and valuation. -/
def HeaderInputs (tc : TypeCells T) (prog : OwnProgram T) (heads : Nat → Nat → Option String)
    (pr : Nat → Nat → Query T → Bool) (fn j : Nat) (st : State σ) (a : ArrivalAt σ)
    (u : SValuation) (act : ActId) (val : Valuation) : Prop :=
  ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
    q.toValues (heads fn) b j st = some clause → ∀ v, KeyVals val v →
    (∀ i ∈ q.compared.1, ∀ x, symValue (heads fn) b j st i = some x →
      ∃ z, contentIndex (evalAll σ u st) x = some z ∧ 0 ≤ z ∧ v i = z.toNat) ∧
    (∀ p, q.compared.2 = some p → ∀ x, rangeLength (heads fn) st p = some x →
      ∃ z, contentIndex (evalAll σ u st) x = some z ∧ 0 ≤ z ∧ lenOf tc v a.store act p = some z.toNat)

variable {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool} {fn : Nat}
  {heads : Nat → Nat → Option String} {derive : State σ → Obligation → Bool}

theorem lawsAt [DecidableEq T] {P : Type} {m : Machine P} {f : Frame P} (store : a.store = m.store)
    (pt : AtPoint st a u) (sound : DerivesSound σ derive)
    (questions : Questions tc prog pr fn j st)
    (rows : ∀ b h, RowReads (questions.sites b h) a f.act val)
    (header : HeaderInputs tc prog heads pr fn j st a u f.act val) :
    AnswerLaws tc prog derive heads pr m f fn j st a u val where
  sound b q o hb yes tr derived _ :=
    (checkedAt pt (rows b hb) (questions.listed b hb q o yes tr) tr
      (v := val) (fun _ _ => rfl)).sound sound pt derived
  agree b q o hb yes tr holds v keys := by
    rw [← store]
    exact (checkedAt pt (rows b hb) (questions.listed b hb q o yes tr) tr keys).agree holds
  values _ _ clause _ _ _ _ hd cover :=
    valueDerivationSound σ st [] [] [] [] clause u a.entry a.store a.history pt.laws hd
      pt.wf cover.2.2.1 cover.2.2.2.2 (StateProof.constantsInStore_stores pt.folds rfl rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  headers b q clause hb yes none_ tr holds v keys := by
    obtain ⟨syms, len⟩ := header b q clause hb yes none_ tr v keys
    rw [← store]
    exact StateProof.Identities.headAnswersAgree σ T tc (heads fn) b j st u a.entry a.store a.history
      v f.act q clause pt.wf tr syms len holds

end Kernel.ArrivalValues
