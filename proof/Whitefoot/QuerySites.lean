module

public import Whitefoot.QueryMeasures
public import Whitefoot.StateProof.HeaderAnswers
public import Whitefoot.ArrivalValues

/-! # Positive answers at the asking node

A reader supplies the typed occurrences of comparisons and bounds. The
row supplies storage observations for its operands before any question
is considered. Neither is supplied by the Boolean answer function.
-/

@[expose] public section


namespace Kernel.ArrivalValues

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}
  {T : Type} {b : Body T} {j : Nat} {act : ActId} {val v : Valuation} {tc : TypeCells T}

/-- What makes a translated question say what its answer means: the value of
each offset the question compares, and the storage it reads. It
names the term the translation chose, so finding a term is no evidence. -/
def Evidence (tc : TypeCells T) (b : Body T) (j : Nat) (st : State σ) (a : ArrivalAt σ) (act : ActId)
    (val v : Valuation) (term : Sym → Option Term) : Query T → Prop
  | .ne x y | .lt x y | .le x y => OffsetValue st a (term x) (v x) ∧ OffsetValue st a (term y) (v y)
  | .ltLen i p | .leLen i p => OffsetValue st a (term i) (v i) ∧
      ∃ (ty : σ.Ty) (base : Base tc b j st p ty) (sel : Sel),
        Visit base a act val sel ∧ LengthCell σ ty ∧ Extent σ ty a.store sel
  | .ltPageCount tag i p => OffsetValue st a (term i) (v i) ∧
      ∃ (ty : σ.Ty) (base : Base tc b j st p ty) (q : Place) (w : Owned) (n : Nat),
        Visit base a act val (.one q) ∧ PageCell σ ty tc tag ∧ StorageWord σ ty a.store q w n
  | .variant p _ => ∃ (ty : σ.Ty) (base : Base tc b j st p ty) (q : Place) (w : Owned),
      Visit base a act val (.one q) ∧ a.store.get? q = some (.owned w)
  | _ => True

/-- A positive tag test reads the aggregate at the visited place. The
visit supplies the location and the store supplies the value independently
of the ordinal the question asks for. -/
theorem variantComparison (pt : AtPoint st a u) (formation : Formation b j st a act val)
    (keys : KeyVals val v) {path : RPlace T} {ty : σ.Ty} {base : Base tc b j st path ty}
    {q w k} (visit : Visit base a act val (.one q)) (get : a.store.get? q = some (.owned w))
    {o : Obligation} (tr : variantObligation σ k (placeTerm b j st path) = some o) :
    Checked st a u o ((Query.variant path k).holds tc v a.store act = true) := by
  cases hp : placeTerm b j st path with
  | none => simp [hp, variantObligation] at tr
  | some pair =>
    obtain ⟨t, ot⟩ := pair
    obtain ⟨sameType, read, selected⟩ := Base.read pt.cover formation keys visit hp
    subst ot
    cases hv : σ.variants ty with
    | none => simp [hp, variantObligation, hv] at tr
    | some vs =>
      cases hn : vs[k]? with
      | none => simp [hp, variantObligation, hv, hn] at tr
      | some name =>
        simp only [hp, variantObligation, hv, hn] at tr
        split at tr
        · next test =>
          cases tr
          obtain ⟨reads, sources⟩ := relationReads pt (.isV t false name)
            ⟨read.operand.now, fun _ _ => trivial⟩ read.operand.rooted
          refine ⟨reads, sources, fun holds => ?_⟩
          obtain ⟨c, atTerm, loc⟩ := read.cursor
          have tag := holds (by simp)
          have value := loc.valueAt get
          simp [Holds, evalRel, variantOperand, test.1, atTerm, value, holdsVariant, hv, test.2] at tag
          cases w <;> simp [Owned.tag?] at tag
          simpa [Query.holds, selected, get] using tag
        · cases tr

/-- One analysis of the questions serves every choice of terms. -/
theorem checkedBy (pt : AtPoint st a u) (formation : Formation b j st a act val) (keys : KeyVals val v)
    {term : Sym → Option Term} {q : Query T} (evidence : Evidence tc b j st a act val v term q)
    {o : Obligation} (tr : q.translate term b j st = some o) :
    Checked st a u o (q.holds tc v a.store act = true) := by
  cases q with
  | ne x y =>
    refine twoOffsets pt (op := .ne) evidence.1 evidence.2 tr ?_
    intro h
    simp only [Query.holds, bne_iff_ne]
    intro eq
    exact (of_decide_eq_true h) (by rw [eq])
  | lt x y =>
    refine twoOffsets pt (op := .lt) evidence.1 evidence.2 tr ?_
    intro h
    simpa [Query.holds, Cmp.eval] using h
  | le x y =>
    refine twoOffsets pt (op := .le) evidence.1 evidence.2 tr ?_
    intro h
    simpa [Query.holds, Cmp.eval] using h
  | ltLen i p =>
    obtain ⟨offset, _, _, _, visit, cell, extent⟩ := evidence
    refine lengthComparison pt formation keys (op := .lt) offset visit cell extent tr ?_
    intro n read h
    simpa [Query.holds, read, Cmp.eval] using h
  | leLen i p =>
    obtain ⟨offset, _, _, _, visit, cell, extent⟩ := evidence
    refine lengthComparison pt formation keys (op := .le) offset visit cell extent tr ?_
    intro n read h
    simpa [Query.holds, read, Cmp.eval] using h
  | ltPageCount tag i p =>
    obtain ⟨offset, _, _, _, _, _, visit, cell, word⟩ := evidence
    exact pageComparison pt formation keys offset visit cell word tr
  | variant p k =>
    obtain ⟨_, _, _, _, visit, get⟩ := evidence
    exact variantComparison pt formation keys visit get tr
  | _ => cases tr

/-- As in Ev.capturesSymbol, a substituted effect is not an operand. -/
def writtenOperands (e : Ev T) : List (RPlace T) :=
  e.writtenEvent.places

variable [DecidableEq T]

/-- Reject exactly q. On a written operand boundedIn then fails precisely
for a step generating q, including its full prefix and any page tag.
A reference binding changes the meaning of that prefix without recording
a write. Only the operand's own holder needs to keep its entry binding. -/
def directBound (before : List (Ev T)) (e : Ev T) (q : Query T) : Bool :=
  (writtenOperands e).any fun p =>
    let rebound := match p.root, p.steps with
      | .binding r, .deref :: _ => before.any fun prev => prev.boundRefs.contains r
      | _, _ => false
    let without := fun r => decide (r ≠ q)
    !rebound && (!boundedIn without p || !variantsProved without p)

/-- A written prefix by itself gives an entry bound only before writes. -/
def beforeWrites (tc : TypeCells T) (pr : Nat → Query T → Bool) (b : Body T) (j : Nat)
    (before : List (Ev T)) : Bool :=
  before.isEmpty || ((analyzeBody tc pr b).pass.ins[j]?.join).any fun entry =>
    (passEvents (ctxAt tc pr b j) entry before).1.boundWrites.isEmpty

/-- Another sufficient witness is an actual use by the ownership judgment.
Fix the entering state and the preceding events before withdrawing the
single answer. In particular indexAtFormationRejection resolves the step's
prefix through boundAtFormation using the original captures and writes. -/
def usedAt (tc : TypeCells T) (pr : Nat → Query T → Bool) (b : Body T) (j : Nat)
    (before : List (Ev T)) (e : Ev T) (q : Query T) : Bool :=
  let c := ctxAt tc pr b j
  let without : Nat → Query T → Bool := fun n r => if n = j ∧ r = q then false else pr n r
  ((analyzeBody tc pr b).pass.ins[j]?.join).any fun entry =>
    let st := (passEvents c entry before).1
    let reduced := { c with pr := without }
    decide (evStep c st e ≠ evStep reduced st e) ||
      decide (laterArgumentRejections c st e ≠ laterArgumentRejections reduced st e)

/-- The asking event need not be the first event capturing the symbol.
A page bound at entry uses the written prefix directly. A changed subject
requires earlier events and the page step on this event's own operand. -/
def generated (tc : TypeCells T) (pr : Nat → Query T → Bool) (b : Body T) (j : Nat)
    (q : Query T) : Bool :=
  b.nodes[j]?.any fun node =>
    node.evs.zipIdx.any fun (e, k) =>
      let before := node.evs.take k
      (directBound before e q && beforeWrites tc pr b j before) ||
        (match q with
        | .ltPageCount tag i _ => k != 0 && (writtenOperands e).any fun p =>
            p.steps.contains (.page tag i)
        | _ => true) && usedAt tc pr b j before e q

/-- Typed positions for the exact questions generated by this body. -/
structure Sites (tc : TypeCells T) (b : Body T) (j : Nat) (st : State σ)
    (pr : Nat → Query T → Bool) where
  offset : Sym → Prop
  typed : ∀ i, offset i → OffsetAt b j st i
  lengths : ∀ p ty, Base tc b j st p ty → Prop
  windows : ∀ p ty, Base tc b j st p ty → Prop
  position : Query T → Prop
  lengthBase : ∀ i p (strict : Bool),
    position (if strict then .ltLen i p else .leLen i p) → Σ ty, Base tc b j st p ty
  lengthPosition : ∀ i p s h, lengths p (lengthBase i p s h).1 (lengthBase i p s h).2
  lengthCell : ∀ i p s h, LengthCell σ (lengthBase i p s h).1
  pageBase : ∀ tag i p, position (.ltPageCount tag i p) → Σ ty, Base tc b j st p ty
  pagePosition : ∀ tag i p h, windows p (pageBase tag i p h).1 (pageBase tag i p h).2
  pageCell : ∀ tag i p h, PageCell σ (pageBase tag i p h).1 tc tag
  variantBase : ∀ p k, position (.variant p k) → Σ ty, Base tc b j st p ty

variable {answers : Nat → Query T → Bool}

def Sites.listed (sites : Sites tc b j st answers) (q : Query T) : Prop :=
  generated tc answers b j q = true ∧ sites.position q ∧
    match q with
    | .ne x y | .lt x y | .le x y => sites.offset x ∧ sites.offset y
    | .ltLen i _ | .leLen i _ | .ltPageCount _ i _ => sites.offset i
    | .variant .. => True
    | _ => False

/-- The physical reads of the row's listed operands at the node. -/
structure RowReads (sites : Sites tc b j st answers) (a : ArrivalAt σ) (act : ActId) (val : Valuation) : Prop where
  formation : Formation b j st a act val
  lengths : ∀ p ty base, sites.lengths p ty base → ∃ sel, Visit base a act val sel ∧ Extent σ ty a.store sel
  pages : ∀ p ty base, sites.windows p ty base → ∃ q w n, Visit base a act val (.one q) ∧
    StorageWord σ ty a.store q w n
  variants : ∀ p k h, ∃ q w, Visit (sites.variantBase p k h).2 a act val (.one q) ∧
    a.store.get? q = some (.owned w)

theorem checkedAt (pt : AtPoint st a u) {sites : Sites tc b j st answers} (row : RowReads sites a act val)
    {q : Query T} (listed : sites.listed q) {o : Obligation} (tr : q.toObligation b j st = some o)
    (keys : KeyVals val v) : Checked st a u o (q.holds tc v a.store act = true) := by
  obtain ⟨_, pos, offsets⟩ := listed
  have offset (i : Sym) (h : sites.offset i) : OffsetValue st a (symTerm b j st i) (v i) :=
    offsetValue pt.cover row.formation (sites.typed i h) keys
  cases q with
  | ne x y =>
    refine checkedBy pt row.formation keys ?_ tr
    exact ⟨offset x offsets.1, offset y offsets.2⟩
  | lt x y =>
    refine checkedBy pt row.formation keys ?_ tr
    exact ⟨offset x offsets.1, offset y offsets.2⟩
  | le x y =>
    refine checkedBy pt row.formation keys ?_ tr
    exact ⟨offset x offsets.1, offset y offsets.2⟩
  | ltLen i p =>
    refine checkedBy pt row.formation keys ?_ tr
    obtain ⟨sel, visit, extent⟩ := row.lengths _ _ _ (sites.lengthPosition i p true pos)
    exact ⟨offset i offsets, _, _, sel, visit, sites.lengthCell i p true pos, extent⟩
  | leLen i p =>
    refine checkedBy pt row.formation keys ?_ tr
    obtain ⟨sel, visit, extent⟩ := row.lengths _ _ _ (sites.lengthPosition i p false pos)
    exact ⟨offset i offsets, _, _, sel, visit, sites.lengthCell i p false pos, extent⟩
  | ltPageCount tag i p =>
    refine checkedBy pt row.formation keys ?_ tr
    obtain ⟨q, w, n, visit, word⟩ := row.pages _ _ _ (sites.pagePosition tag i p pos)
    exact ⟨offset i offsets, _, _, q, w, n, visit, sites.pageCell tag i p pos, word⟩
  | variant p k =>
    refine checkedBy pt row.formation keys ?_ tr
    obtain ⟨q, w, visit, get⟩ := row.variants p k pos
    exact ⟨_, _, q, w, visit, get⟩
  | _ => cases tr

/-- Static provenance of the reader's affirmative obligation answers.
The header branch and the row's apart answers have separate sources. -/
structure Questions (tc : TypeCells T) (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool)
    (fn j : Nat) (st : State σ) where
  sites : ∀ b, prog[fn]? = some b → Sites tc b j st (pr fn)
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

theorem lawsAt {P : Type} {m : Machine P} {f : Frame P} (store : a.store = m.store)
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
