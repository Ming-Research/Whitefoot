module

public import Whitefoot.QuotientPublication
public import Whitefoot.StateProof.JudgedViews
public import Whitefoot.StateProof.Values

/-! # The actual producers of quotient clauses [OP-17]

Follow the scalar row's facts and the extra facts from singleton
operands separately. Recover the whole original family, including the
substitution performed by a remainder or shift before publication. -/

@[expose] public section


namespace Kernel.QuotientProof

def familyFlag : ResultFact → Bool
  | .plain _ => false
  | .family _ => true
  | .whenC _ f | .whenG _ f | .onOk f => familyFlag f

/-- A fact a family stands in is one. -/
theorem flagged {fact : ResultFact} {ok out : Bool} {make : Nat → ResultFact}
    (path : FamilyAt fact ok make out) : familyFlag fact = true := by
  induction path with
  | leaf => rfl
  | enabled _ ih | guarded _ _ ih | success _ _ ih => exact ih

private theorem flag_subst (m : List (String × Term)) (f : ResultFact) :
    familyFlag (f.substMany m) = familyFlag f := by
  induction f <;> simp only [ResultFact.substMany, familyFlag] <;> assumption

private theorem no_interval {t : IntTy} {lo hi : Int} {f : ResultFact}
    (mem : f ∈ itvFacts t lo hi) : familyFlag f = false := by
  unfold itvFacts at mem
  split at mem
  · rcases List.mem_cons.mp mem with rfl | rest
    · rfl
    · obtain rfl := List.mem_singleton.mp rest
      rfl
  · cases mem

private theorem no_hull {t : IntTy} {itv : Option Itv} {f : ResultFact}
    (mem : f ∈ hullFacts t itv) : familyFlag f = false := by
  cases itv with
  | none => cases mem
  | some i => exact no_interval (t := t) (lo := i.lo) (hi := i.hi) mem

private theorem no_value {v : Owned} {f : ResultFact} (mem : f ∈ valueFacts v) :
    familyFlag f = false := by
  unfold valueFacts at mem
  split at mem
  · split at mem
    · split at mem
      · exact no_interval mem
      · cases mem
    · cases mem
  · cases mem

private theorem no_single {row : ScalarRow} {op : Op} {ctx : FactCtx} {f : ResultFact}
    (mem : f ∈ row.singleFacts op ctx) : familyFlag f = false := by
  unfold ScalarRow.singleFacts at mem
  cases h : ctx.singlesFrom 0 ctx.tys with
  | none => rw [h] at mem; cases mem
  | some vs =>
    rw [h] at mem
    cases eval : row.eval op ctx.targs vs with
    | none => simp [eval] at mem
    | some v =>
      simp only [eval, Option.map_some, Option.getD_some] at mem
      unfold resultFacts at mem
      split at mem
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
        show familyFlag g = false
        exact no_value hg
      · exact no_value mem

private theorem original {row : ScalarRow} {op : Op} {ctx : FactCtx} {occ : Occurrence}
    {v : String} {args : List Term} {c : RangeClause} {route : Option (String × String)}
    (mem : (Stated.range c, route) ∈ (row.stepFacts op ctx).flatMap
      (resultClauses occ v args [] false)) (bound : c.binders ≠ []) :
    ∃ f ∈ row.facts op ctx, familyFlag f = true ∧
      (Stated.range c, route) ∈ resultClauses occ v args [] false f := by
  obtain ⟨f, inList, hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, _, path, _⟩ := result_origin occ v args [] false f hit bound
  have yes := flagged path
  rcases List.mem_append.mp inList with fact | extra
  · exact ⟨f, fact, yes, hit⟩
  · cases yes.symm.trans (no_single extra)

private theorem from_div {ctx : FactCtx} {f : ResultFact} (mem : f ∈ divFacts ctx)
    (yes : familyFlag f = true) : f = .family division := by
  unfold divFacts at mem
  rcases List.mem_cons.mp mem with rfl | rest
  · cases yes
  unfold atIntTy at rest
  split at rest
  · rcases List.mem_append.mp rest with hull | body
    · cases yes.symm.trans (no_hull hull)
    split at body
    · cases body
    rcases List.mem_append.mp body with main | const
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at main
      rcases main with rfl | rfl | rfl
      · cases yes
      · cases yes
      · rfl
    split at const
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at const
      rcases const with rfl | rfl <;> cases yes
    · cases const
  · cases rest

def remFamily : ResultFact :=
  (ResultFact.family division).substMany [("r", quotient (tOpd 0) (tOpd 1))]

private theorem from_rem {ctx : FactCtx} {f : ResultFact} (mem : f ∈ remFacts ctx)
    (yes : familyFlag f = true) : f = remFamily := by
  unfold remFacts at mem
  rcases List.mem_append.mp mem with guards | rest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at guards
    rcases guards with rfl | rfl | rfl <;> cases yes
  unfold atIntTy at rest
  split at rest
  · rcases List.mem_append.mp rest with interval | body
    · cases yes.symm.trans (no_interval interval)
    split at body
    · rcases List.mem_cons.mp body with rfl | facts
      · cases yes
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp facts
      rw [flag_subst] at yes
      rw [from_div hg yes]
      rfl
    · cases body
  · cases rest

private theorem no_left_shift {ctx : FactCtx} {f : ResultFact}
    (mem : f ∈ shlFacts ctx) : familyFlag f = false := by
  unfold shlFacts atIntTy at mem
  split at mem
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
    show familyFlag g = false
    exact no_hull hg
  · cases mem

def shiftFamily (t : IntTy) : ResultFact :=
  (ResultFact.family division).substMany
    [("r", quotient (tOpd 0) (power t (tOpd 1))), ("b", power t (tOpd 1))]

private theorem from_shift {ctx : FactCtx} {f : ResultFact} (mem : f ∈ shrFacts ctx)
    (yes : familyFlag f = true) :
    ∃ t, ctx.intTy? = some t ∧ t.signed = false ∧ f = shiftFamily t := by
  unfold shrFacts at mem
  rcases List.mem_cons.mp mem with rfl | rest
  · cases yes
  unfold atIntTy at rest
  cases ty : ctx.intTy? with
  | none => rw [ty] at rest; cases rest
  | some t =>
    rw [ty] at rest
    rcases List.mem_append.mp rest with hull | body
    · cases yes.symm.trans (no_hull hull)
    split at body
    · cases body
    rename_i unsigned
    rcases List.mem_cons.mp body with rfl | more
    · cases yes
    rcases List.mem_append.mp more with divisionFacts | powerFacts
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp divisionFacts
      rw [flag_subst] at yes
      refine ⟨t, rfl, by simpa using unsigned, ?_⟩
      rw [from_div hg yes]
      rfl
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp powerFacts
      rw [flag_subst, no_left_shift hg] at yes
      cases yes

private theorem from_checked {op : Op} {ctx : FactCtx} {f : ResultFact}
    (mem : f ∈ checkedFacts op ctx) (yes : familyFlag f = true) :
    ∃ g ∈ exactFacts ctx op.exactOf, familyFlag g = true ∧ f = .onOk g := by
  rcases List.mem_cons.mp mem with rfl | more
  · cases yes
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp more
  exact ⟨g, hg, yes, rfl⟩

variable {c : RangeClause} {route : Option (String × String)}

theorem division_source (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (mem : (Stated.range c, route) ∈ (rowDiv.stepFacts .div ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    .family division ∈ rowDiv.stepFacts .div ctx ∧
      c = clause a b (.name v) ∧ route = none := by
  obtain ⟨f, hf, yes, hit⟩ := original mem bound
  rw [from_div (ctx := ctx) hf yes] at hit hf
  change (Stated.range c, route) ∈ [(Stated.range (clause a b (.name v)), none)] at hit
  exact ⟨List.mem_append_left _ hf, by simpa using List.mem_singleton.mp hit⟩

theorem remainder_source (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (mem : (Stated.range c, route) ∈ (rowRem.stepFacts .rem ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    remFamily ∈ rowRem.stepFacts .rem ctx ∧
      c = clause a b (quotient a b) ∧ route = none := by
  obtain ⟨f, hf, yes, hit⟩ := original mem bound
  rw [from_rem (ctx := ctx) hf yes] at hit hf
  unfold remFamily at hit
  rw [remainder_clauses] at hit
  exact ⟨List.mem_append_left _ hf, by simpa using List.mem_singleton.mp hit⟩

theorem checked_division_source (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (mem : (Stated.range c, route) ∈ (rowCheckedDiv.stepFacts .divChecked ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    .onOk (.family division) ∈ rowCheckedDiv.stepFacts .divChecked ctx ∧
      c = clause a b (.payload (.name v) "Ok" "value") ∧ route = some (v, "Ok") := by
  obtain ⟨f, hf, yes, hit⟩ := original mem bound
  obtain ⟨g, hg, flag, rfl⟩ := from_checked (op := .divChecked) (ctx := ctx) hf yes
  rw [from_div (ctx := ctx) hg flag] at hit hf
  change (Stated.range c, route) ∈
    [(Stated.range (clause a b (.payload (.name v) "Ok" "value")), some (v, "Ok"))] at hit
  exact ⟨List.mem_append_left _ hf, by simpa using List.mem_singleton.mp hit⟩

theorem checked_remainder_source (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (mem : (Stated.range c, route) ∈ (rowCheckedDiv.stepFacts .remChecked ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    .onOk remFamily ∈ rowCheckedDiv.stepFacts .remChecked ctx ∧
    c = clause a b (quotient a b) ∧ route = some (v, "Ok") := by
  obtain ⟨f, hf, yes, hit⟩ := original mem bound
  obtain ⟨g, hg, flag, rfl⟩ := from_checked (op := .remChecked) (ctx := ctx) hf yes
  rw [from_rem (ctx := ctx) hg flag] at hit hf
  refine ⟨List.mem_append_left _ hf, ?_⟩
  change (Stated.range c, route) ∈ [(Stated.range (clause a b (quotient a b)), some (v, "Ok"))] at hit
  simpa using List.mem_singleton.mp hit

theorem checked_remainder (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (mem : (Stated.range c, route) ∈ (rowCheckedDiv.stepFacts .remChecked ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    c = clause a b (quotient a b) ∧ route = some (v, "Ok") :=
  (checked_remainder_source occ ctx v a b mem bound).2

theorem shifted_source (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (mem : (Stated.range c, route) ∈ (rowIshr.stepFacts .ishr ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    ∃ t, ctx.intTy? = some t ∧ t.signed = false ∧
      shiftFamily t ∈ rowIshr.stepFacts .ishr ctx ∧
      c = clause a (power t b) (quotient a (power t b)) ∧ route = none := by
  obtain ⟨f, hf, yes, hit⟩ := original mem bound
  obtain ⟨t, ty, unsigned, rfl⟩ := from_shift (ctx := ctx) hf yes
  unfold shiftFamily at hit
  rw [shift_clauses] at hit
  exact ⟨t, ty, unsigned, List.mem_append_left _ hf, by simpa using List.mem_singleton.mp hit⟩

theorem shifted (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (mem : (Stated.range c, route) ∈ (rowIshr.stepFacts .ishr ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    ∃ t, ctx.intTy? = some t ∧ t.signed = false ∧
      c = clause a (power t b) (quotient a (power t b)) ∧ route = none := by
  obtain ⟨t, ty, unsigned, _, rest⟩ := shifted_source occ ctx v a b mem bound
  exact ⟨t, ty, unsigned, rest⟩

#print axioms checked_remainder
#print axioms shifted

end Kernel.QuotientProof

namespace Kernel.QuotientProof

private theorem one_row {op : Op} {row expected : ScalarRow} {result : Ty} {ts tys : List Ty}
    (selected : op.select? (Inventory.of []) [] ts tys = some (row, result))
    (only : op.rows = [expected]) : row = expected := by
  unfold Op.select? at selected
  obtain ⟨actual, mem, picked⟩ := List.exists_of_findSome?_eq_some selected
  rw [only] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp picked
  exact (Prod.mk.inj eq).1.symm

theorem term_argument {σ : StateSetting} (st : State σ) (x : String)
    (fresh : st.canon x ≠ "%quotient bound") : Argument (st.termOf x) := by
  unfold State.termOf
  split
  · exact .literal _ _ _
  · exact .named fresh

/-- Only payload bases and the typed operands of nested rows need
freshness for substitution. Evaluation under a binder has separate
agreement obligations. -/
inductive BinaryPositions (a b : Term) (v : String) : Op → Prop where
  | division : BinaryPositions a b v .div
  | remainder : Argument a → Argument b → BinaryPositions a b v .rem
  | shift : Argument a → Argument b → BinaryPositions a b v .ishr
  | checkedDivision : v ≠ "%quotient bound" → BinaryPositions a b v .divChecked
  | checkedRemainder : Argument a → Argument b → BinaryPositions a b v .remChecked

private theorem term_position {σ : StateSetting} (st : State σ) (x : String) :
    CertSubstOk ["%quotient bound"] (st.termOf x) := by
  unfold State.termOf
  split <;> exact trivial

private theorem shapes (op : Op) (occ : Occurrence) (ctx : FactCtx) (v : String)
    (a b : Term) (hb : CertSubstOk ["%quotient bound"] b)
    {row : ScalarRow} {result : Ty} {ts tys : List Ty}
    (selected : op.select? (Inventory.of []) [] ts tys = some (row, result))
    (positions : BinaryPositions a b v op)
    {c : RangeClause} {route : Option (String × String)}
    (mem : (Stated.range c, route) ∈ (row.stepFacts op ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    ∃ d q, CertSubstOk ["%quotient bound"] d ∧ CertSubstOk ["%quotient bound"] q ∧
      c = clause a d q := by
  cases positions with
  | division =>
    rw [one_row (expected := rowDiv) selected rfl] at mem
    exact ⟨b, .name v, hb, trivial, (division_source occ ctx v a b mem bound).2.1⟩
  | remainder left right =>
    rw [one_row (expected := rowRem) selected rfl] at mem
    exact ⟨b, quotient a b, hb, (Argument.binary (op := "/") left right).subst_ok,
      (remainder_source occ ctx v a b mem bound).2.1⟩
  | shift left right =>
    rw [one_row (expected := rowIshr) selected rfl] at mem
    obtain ⟨t, _, _, eq, _⟩ := shifted occ ctx v a b mem bound
    have p : Argument (power t b) := .binary (.literal _ _ _) right
    exact ⟨power t b, quotient a (power t b), p.subst_ok,
      (Argument.binary (op := "/") left p).subst_ok, eq⟩
  | checkedDivision fresh =>
    rw [one_row (expected := rowCheckedDiv) selected rfl] at mem
    exact ⟨b, .payload (.name v) "Ok" "value", hb, (Argument.payload fresh).subst_ok,
      (checked_division_source occ ctx v a b mem bound).2.1⟩
  | checkedRemainder left right =>
    rw [one_row (expected := rowCheckedDiv) selected rfl] at mem
    exact ⟨b, quotient a b, hb, (Argument.binary (op := "/") left right).subst_ok,
      (checked_remainder occ ctx v a b mem bound).1⟩

/-- A single new record needs no publication hypothesis on the input. -/
theorem published_new_binary {src : Source} (st : SiteState src) (name r a b : String)
    (ty : (siteStateSetting src).Ty) {f : Fact}
    (hit : f ∈ (siteAct st (.row name r [a,b] ty)).facts) (old : f ∉ st.facts)
    (positions : ∀ occ, readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r [a,b] = some occ →
      BinaryPositions (st.termOf a) (st.termOf b) ((st.perform (.row name r [a,b] ty)).canon name) occ.op) :
    Published [f] := by
  intro g mem c x q found
  have same : g = f := List.mem_singleton.mp mem
  subst g
  obtain ⟨source, shape⟩ := recognized found
  have bound : c.binders ≠ [] := by
    intro empty
    simp [rowFamily, source, shape, empty] at found
  obtain ⟨occ, row, result, read, selected, newRow, newOwn⟩ :=
    row_introduced st name r [a,b] ty f c source shape hit old
  obtain ⟨_, entry, _⟩ :=
    row_origin st name r [a,b] ty occ row result read selected f c shape hit newRow newOwn
  let enriched := allIntervals st [a,b] occ
  let v := (st.perform (.row name r [a,b] ty)).canon name
  obtain ⟨d, resultTerm, hd, hq, eq⟩ := shapes occ.op enriched enriched.ctx v _ _ (term_position st b)
    selected (positions occ read) (route := f.route) (c := c) (List.mem_of_getElem? entry) bound
  rw [eq] at shape
  unfold rowFamily at found
  rw [source, shape] at found
  change some (clause (st.termOf a) d resultTerm, "%quotient bound", resultTerm) = some (c, x, q) at found
  cases found
  exact ⟨rfl, clause_positions (term_position st a) hd hq⟩

#print axioms published_new_binary

open StateProof StateProof.Growing StateProof.ValueActs in
theorem result_name {σ : StateSetting} (st : State σ)
    (name r : String) (args : List String) (ty : σ.Ty)
    (wf : st.WellFormed = true) (free : st.has "%quotient bound" = false)
    (named : name ≠ "%quotient bound") (fresh : st.fresh name = true) :
    (st.applyRow name r args ty).canon name ≠ "%quotient bound" := by
  obtain ⟨new, unaliased, _, _⟩ := fresh_parts fresh
  obtain ⟨T, eq⟩ : ∃ T, T = st.applyRow name r args ty := ⟨_, rfl⟩
  rw [← eq]
  unfold State.applyRow at eq
  dsimp only at eq
  split at eq
  · rename_i m found
    have mem := List.mem_of_find?_eq_some found
    rw [eq, alias_canon_self new (fun e => not_named new mem e.symm) (wf_canon wf m mem)]
    exact not_named free mem
  · have rels : ∃ l, RelsAdded (st.addValue name (.row r (args.map st.canon)) ty) l .row T := by
      rw [eq]
      exact ⟨_, foldl_relsAdded (src := .row) (fun s r i => ⟨_, rfl⟩) _ _⟩
    obtain ⟨_, added⟩ := rels
    unfold State.canon
    rw [added.aliases, addValue_aliases, Option.isNone_iff_eq_none.mp unaliased]
    exact named

/-- Formation supplies operand nodes, including the targets of aliases.
The binder must be absent from the input nodes and distinct from the
written result. These conditions also protect evaluation under binding. -/
theorem formed_arguments {σ : StateSetting} (st : State σ) (name r a b : String) (ty : σ.Ty)
    (wf : st.WellFormed = true) (free : st.has "%quotient bound" = false)
    (named : name ≠ "%quotient bound")
    (formed : (Act.row name r [a,b] ty).formedIn st = true) :
    Argument (st.termOf a) ∧ Argument (st.termOf b) ∧
      (st.perform (.row name r [a,b] ty)).canon name ≠ "%quotient bound" := by
  have parts : (st.fresh name && [a,b].all st.readsVal &&
      st.operandTypes r ([a,b].map st.canon)) = true := formed
  simp only [Bool.and_eq_true, List.all_eq_true] at parts
  have operand (x : String) (mem : x ∈ [a,b]) : Argument (st.termOf x) := by
    have read : st.isVal (st.canon x) = true := parts.1.2 x mem
    obtain ⟨n, node, eq, _⟩ := StateProof.isVal_mem read
    exact term_argument st x (fun h => StateProof.ValueActs.not_named free node (eq.trans h))
  exact ⟨operand a List.mem_cons_self, operand b (by simp),
    result_name st name r [a,b] ty wf free named parts.1.1⟩

theorem published_formed_binary {src : Source} (st : SiteState src) (name r a b : String)
    (ty : (siteStateSetting src).Ty) (wf : st.WellFormed = true)
    (free : st.has "%quotient bound" = false) (named : name ≠ "%quotient bound")
    (formed : (Act.row name r [a,b] ty).formedIn st = true)
    (key : (rowKeyParts r).1 ∈ ["/", "%", "ishr", "/checked", "%checked"])
    {f : Fact} (hit : f ∈ (siteAct st (.row name r [a,b] ty)).facts) (newFact : f ∉ st.facts) :
    Published [f] := by
  obtain ⟨left, right, result⟩ := formed_arguments st name r a b ty wf free named formed
  refine published_new_binary st name r a b ty hit newFact ?_
  intro occ read
  have spell := (readOccurrence_spec read).1
  have useOp (o : Op) (h : OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o)) :
      occ.op = o := by
    exact OpFamily.op.inj (Option.some.inj (spell.symm.trans h))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at key
  rcases key with k | k | k | k | k
  · rw [useOp .div (by rw [k]; decide +kernel)]
    exact .division
  · rw [useOp .rem (by rw [k]; decide +kernel)]
    exact .remainder left right
  · rw [useOp .ishr (by rw [k]; decide +kernel)]
    exact .shift left right
  · rw [useOp .divChecked (by rw [k]; decide +kernel)]
    exact .checkedDivision result
  · rw [useOp .remChecked (by rw [k]; decide +kernel)]
    exact .checkedRemainder left right

#print axioms published_formed_binary

private theorem shift_key (ts : List String) :
    (rowKeyParts (rowKeyOf "ishr" ts)).1 = "ishr" := by
  cases ts with
  | nil =>
    have key : rowKeyOf "ishr" [] = "ishr" := by simp [rowKeyOf]
    rw [key]
    unfold rowKeyParts
    rw [show "ishr".toList = ['i','s','h','r'] by decide]
    rfl
  | cons t ts =>
    have nonempty (xs : List Char) : splitAtSpaces xs ≠ [] := by
      cases xs with
      | nil => simp [splitAtSpaces]
      | cons c cs =>
        cases h : splitAtSpaces cs with
        | nil => simp [splitAtSpaces, h]
        | cons w ws =>
          by_cases space : c = ' ' <;> simp [splitAtSpaces, h, space]
    unfold rowKeyParts rowKeyOf
    simp only [String.intercalate_cons_cons, String.toList_append,
      show "ishr".toList = ['i','s','h','r'] by decide, show " ".toList = [' '] by decide,
      List.cons_append, List.nil_append]
    have head (tail : List Char) :
        ∃ rest, splitAtSpaces ('i' :: 's' :: 'h' :: 'r' :: ' ' :: tail) =
          ['i','s','h','r'] :: rest := by
      cases eq : splitAtSpaces tail with
      | nil => exact False.elim (nonempty tail eq)
      | cons w ws =>
        exact ⟨w :: ws, by simp only [splitAtSpaces, eq] <;> rfl⟩
    obtain ⟨rest, eq⟩ := head (" ".intercalate (t :: ts)).toList
    rw [eq]
    rfl

/-- Only a newly introduced family requires a successful lookup. The
shift row then supplies the arity of the symbolic operand list. -/
theorem published_shift_row {src : Source} (st : SiteState src) (name : String)
    (ts args : List String) (ty : (siteStateSetting src).Ty)
    (wf : st.WellFormed = true) (free : st.has "%quotient bound" = false)
    (named : name ≠ "%quotient bound")
    (formed : (Act.row name (rowKeyOf "ishr" ts) args ty).formedIn st = true)
    (prior : Published st.facts) :
    Published (siteAct st (.row name (rowKeyOf "ishr" ts) args ty)).facts := by
  intro f hit c x q family
  by_cases old : f ∈ st.facts
  · exact prior f old c x q family
  obtain ⟨source, shape⟩ := recognized family
  obtain ⟨occ, row, result, read, selected, _, _⟩ :=
    row_introduced st name (rowKeyOf "ishr" ts) args ty f c source shape hit old
  obtain ⟨spell, _, types, _⟩ := readOccurrence_spec read
  rw [shift_key] at spell
  have op : occ.op = .ishr := OpFamily.op.inj (Option.some.inj (spell.symm.trans
    (show OpFamily.ofSpelling? "ishr" = some (.op .ishr) by decide +kernel)))
  rw [op] at selected
  have arity : occ.tys.length = 2 := by
    unfold Op.select? at selected
    obtain ⟨chosen, mem, picked⟩ := List.exists_of_findSome?_eq_some selected
    have only : Op.ishr.rows = [rowIshr] := rfl
    rw [only] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨t, admitted, _⟩ := Option.map_eq_some_iff.mp picked
    change admitsShift id (Inventory.of []) [] .ishr occ.targs occ.tys = some t at admitted
    generalize occ.tys = tys at admitted ⊢
    cases tys with
    | nil => cases admitted
    | cons _ rest =>
      cases rest with
      | nil => cases admitted
      | cons _ tail =>
        cases tail with
        | nil => rfl
        | cons => cases admitted
  have len := (DomainAtom.mapM_length types).symm.trans arity
  obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a,b] := by
    cases args with
    | nil => cases len
    | cons a rest =>
      cases rest with
      | nil => cases len
      | cons b tail =>
        have empty : tail = [] := by simpa using len
        exact ⟨a, b, by rw [empty]⟩
  have key : (rowKeyParts (rowKeyOf "ishr" ts)).1 ∈ ["/", "%", "ishr", "/checked", "%checked"] := by
    rw [shift_key]
    decide
  exact published_formed_binary st name _ a b ty wf free named formed key hit old
    f List.mem_cons_self c x q family

#print axioms published_shift_row

/-- At a single binary step the absence of a matching predecessor in
RowPath.first supplies freshness of the fact. The operand restrictions
refer to the state at that exact prefix. -/
theorem published_binary_step {src : Source} (code : SrcCode (siteStateSetting src))
    (derive : SiteState src → Obligation → Bool) (pre : List SPt) (point d : SPt)
    (name r a b : String) (ty : (siteStateSetting src).Ty) {raw : SiteState src} {f : Fact}
    (edge : SymCode.into code point = .step d [.row name r [a,b] ty])
    (made : siteTransferRule derive (fun q => (SoloTable.prefixTable code derive pre).lookup q)
      (SymCode.into code point) = some raw)
    (hit : f ∈ raw.facts) (fresh : ¬ EarlierRow code derive pre point f)
    (named : name ≠ "%quotient bound")
    (key : (rowKeyParts r).1 ∈ ["/", "%", "ishr", "/checked", "%checked"])
    (input : ∀ st, (SoloTable.prefixTable code derive pre).lookup d = some st →
      st.WellFormed = true ∧ st.has "%quotient bound" = false ∧
        (Act.row name r [a,b] ty).formedIn st = true) :
    Published [f] := by
  rw [edge] at made
  change ((SoloTable.prefixTable code derive pre).lookup d).map
    (fun st => siteAct st (.row name r [a,b] ty)) = some raw at made
  obtain ⟨st, lookup, rfl⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨wf, free, formed⟩ := input st lookup
  refine published_formed_binary st name r a b ty wf free named formed key hit ?_
  intro old
  exact fresh ⟨d, by rw [edge]; exact List.mem_cons_self, st, lookup, f, old, [], rfl⟩

#print axioms published_binary_step

/-- Only the canonical operand and result names need freshness at this
step. The row lookup and the range of substitution follow from the
action itself, including on a reused result or a withheld operation. -/
theorem published_binary {src : Source} (st : SiteState src) (name r a b : String)
    (ty : (siteStateSetting src).Ty) (prior : Published st.facts)
    (fresh : (st.perform (.row name r [a,b] ty)).canon name ≠ "%quotient bound")
    (left : st.canon a ≠ "%quotient bound") (right : st.canon b ≠ "%quotient bound")
    (kind : ∀ occ, readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r [a,b] = some occ →
      occ.op = .div ∨ occ.op = .rem ∨ occ.op = .ishr ∨ occ.op = .divChecked ∨ occ.op = .remChecked) :
    Published (siteAct st (.row name r [a,b] ty)).facts := by
  intro f hit c x q found
  by_cases old : f ∈ st.facts
  · exact prior f old c x q found
  refine published_new_binary st name r a b ty hit old ?_ f List.mem_cons_self c x q found
  intro occ read
  have ha := term_argument st a left
  have hb := term_argument st b right
  rcases kind occ read with h | h | h | h | h <;> rw [h]
  · exact .division
  · exact .remainder ha hb
  · exact .shift ha hb
  · exact .checkedDivision fresh
  · exact .checkedRemainder ha hb

#print axioms published_binary

end Kernel.QuotientProof
