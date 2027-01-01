module

import all Init.Data.String.Defs
public import Whitefoot.DescribeProof.Expressions.AtomForms
public import Whitefoot.DescribeProof.Expressions.AtomShapes
public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.DescribeProof.Expressions.OperandTrees
public import Whitefoot.DescribeProof.Expressions.OperationRow
public import Whitefoot.DescribeProof.Expressions.RowsRan

/-!
# An expression that applies an operation (part L8, #2182)

An expression that applies a row of the operation table evaluates its operands
in order, each an atom, and computes the row at their values. Its acts do the
same: those of the operands, then the row's. Whatever walks it (`Walking`), each
operand's name stands for the operand's value after the acts of the others
(`operands_evaluated`), and the row's act is taken with the value the row
computes, or is undefined where the row stops for a reason of an operation's:
the operands' values are then outside the row's Domain [OP-17] (`row_ends`).
`operation_taken` puts the two together.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs RootTypes
open DescribeProof.Formed (Rootless rootless_flat atom_rootless expr_rootless)

/-! ## A walk whose value nothing of it follows -/

section Ends

variable {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {α β : Type} {st : State σ}
  {a : ArrivalAt σ} {held : SValuation → Prop} {acc : List RowEvent}

/-- The walk ends, and its end is what `WalkTaken` asks where no act after the
walk uses a place it was to find. -/
def EndsTaken (K : Walking σ Q act E) (W : (α → Row Q) → Row Q) (acts : List (Act σ)) (says : Says σ α)
    (acc : List RowEvent) (st : State σ) (a : ArrivalAt σ) (held : SValuation → Prop) : Prop :=
  ∃ fin, K.Ends a.store W fin ∧
    WalkTaken st acts a held (fun events b => K.Left acc events st a (st.applyAll acts) b) (says (st.applyAll acts)) []
      fin

/-- More may be said of the value by what is known of the run. -/
theorem EndsTaken.adds {W : (α → Row Q) → Row Q} {acts : List (Act σ)} {says says' : Says σ α}
    (h : EndsTaken K W acts says acc st a held)
    (more : ∀ b out, ActsTaken σ st acts a b held out → ∀ v, out v → CoversUnder σ (st.applyAll acts) b v →
      ∀ x, says (st.applyAll acts) b v x → says' (st.applyAll acts) b v x) :
    EndsTaken K W acts says' acc st a held := by
  obtain ⟨fin, walk, taken⟩ := h
  refine ⟨fin, walk, ?_⟩
  cases fin with
  | gives s evs x =>
    obtain ⟨b, out, run, same, left, value⟩ := taken
    exact ⟨b, out, run, same, left, fun v holds covers => more b out run v holds covers x (value v holds covers)⟩
  | stops why => exact taken

/-- A walk that finds a value, and then the last one. -/
theorem Evaluated.then_ends {W : (α → Row Q) → Row Q} {V : α → (β → Row Q) → Row Q} {j : α → Row Q}
    {xs ys : List (Act σ)} {says : Says σ α} {says' : Says σ β} {like : α → α → Prop}
    (first : Evaluated K W j xs says like [] acc st a held)
    (second : ∀ events x y b out, ActsTaken σ st xs a b held out → K.Left acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder σ (st.applyAll xs) b v → says (st.applyAll xs) b v x) → like x y →
      K.Stands (j y) (acc ++ events) (st.applyAll xs) b →
      EndsTaken K (V x) ys says' (acc ++ events) (st.applyAll xs) b out) :
    EndsTaken K (fun k => W fun x => V x k) (xs ++ ys) says' acc st a held := by
  cases first with
  | stops why walk undefined => exact ⟨_, K.bind_stops walk, undefined.stops_append ys _ _ _⟩
  | gives events x y b out walk taken left value alike row =>
    obtain ⟨fin, walk', taken'⟩ := second events x y b out taken left value alike row
    refine ⟨_, K.bind (V := V) walk walk', WalkTaken.after events taken ?_⟩
    rw [State.applyAll_append]
    cases fin with
    | stops why => exact taken'
    | gives t evs z =>
      obtain ⟨c, last, more, store, left', value'⟩ := taken'
      exact ⟨c, last, more, store, K.left_after left left', value'⟩

/-- What a walk's value is, by what its acts leave. -/
theorem Evaluated.adds {W : (α → Row Q) → Row Q} {k : α → Row Q} {acts : List (Act σ)} {says says' : Says σ α}
    {like : α → α → Prop} {target : List ActPath} (h : Evaluated K W k acts says like target acc st a held)
    (more : ∀ b out, ActsTaken σ st acts a b held out → ∀ v, out v → CoversUnder σ (st.applyAll acts) b v →
      ∀ x, says (st.applyAll acts) b v x → says' (st.applyAll acts) b v x) :
    Evaluated K W k acts says' like target acc st a held := by
  cases h with
  | stops why walk undefined => exact .stops why walk undefined
  | gives events x y b out walk taken left value alike row =>
    exact .gives events x y b out walk taken left (fun v o covers => more b out taken v o covers x (value v o covers))
      alike row

end Ends

/-! ## What the operands' names stand for -/

section Stand

variable {σ : StateSetting} {rd : ActReads σ} {st : State σ} {a : ArrivalAt σ} {held : SValuation → Prop}

/-- The operand `n`, named `x`, is the value `h`, of the type the reading gives
it, which is the type of its name's node. -/
def OperandStands (rd : ActReads σ) (st : State σ) (v : SValuation) (n : Tree) (x : String) (h : Held) : Prop :=
  ∃ t, rd.exprTy (atomExpr n) = some t ∧ st.tyOf (st.canon x) = some t ∧
    contentIn (evalAll σ v st) (st.canon x) = some h ∧ typedHeld σ h t = true

/-- The same of each operand, in order. -/
inductive OperandsStand (rd : ActReads σ) (st : State σ) (v : SValuation) : List Tree → List String → List Held → Prop
  | nil : OperandsStand rd st v [] [] []
  | cons {n : Tree} {ns : List Tree} {x : String} {xs : List String} {h : Held} {hs : List Held} :
      OperandStands rd st v n x h → OperandsStand rd st v ns xs hs → OperandsStand rd st v (n :: ns) (x :: xs) (h :: hs)

/-- The acts that evaluate each operand, with the name they give it. -/
inductive PartsOf (rd : ActReads σ) (fuel : Nat) : List Tree → List (List (Act σ) × String) → Prop
  | nil : PartsOf rd fuel [] []
  | cons {n : Tree} {ns : List Tree} {p : List (Act σ) × String} {ps : List (List (Act σ) × String)} (name : String) :
      atomActs rd name fuel n = some p → PartsOf rd fuel ns ps → PartsOf rd fuel (n :: ns) (p :: ps)

theorem parts_of {fuel : Nat} {name : String} : ∀ (ns : List Tree) (i : Nat) (ps : List (List (Act σ) × String)),
    ((ns.zipIdx i).mapM fun (n, i) => atomActs rd s!"{name} operand {i}" fuel n) = some ps → PartsOf rd fuel ns ps
  | [], _, _, h => by
    rw [List.zipIdx_nil, List.mapM_nil] at h
    cases h
    exact .nil
  | n :: ns, i, ps, h => by
    rw [List.zipIdx_cons, List.mapM_cons] at h
    obtain ⟨p, one, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, more, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .cons _ one (parts_of ns (i + 1) rest more)

theorem PartsOf.rootless {fuel : Nat} {ns : List Tree} {ps : List (List (Act σ) × String)}
    (made : PartsOf rd fuel ns ps) : Rootless (ps.flatMap (·.1)) := by
  refine rootless_flat fun y hy => ?_
  induction made with
  | nil => cases hy
  | @cons _ _ p _ _ one _ ih =>
    rcases List.mem_cons.1 hy with is | hy
    · rw [is]
      exact atom_rootless (x := p.2) one
    · exact ih hy

theorem PartsOf.rowFree {fuel : Nat} {ns : List Tree} {ps : List (List (Act σ) × String)}
    (made : PartsOf rd fuel ns ps) : RowFree (ps.flatMap (·.1)) := by
  induction made with
  | nil => exact fun _ mem => by cases mem
  | @cons _ _ p _ _ one _ ih =>
    rw [List.flatMap_cons]
    exact rowFree_append (rowFree_argument ((DescribeProof.Formed.argument_walks rd fuel).atom _ _ p one)) ih

/-- The names of operands before others stand for what they did after the acts
of those. -/
theorem operand_kept (laws : StateLaws σ) {acts : List (Act σ)} {b : ArrivalAt σ} {out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b held out) (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (rootless : Rootless acts) {n : Tree} {x : String} {h : Held}
    (stands : ∀ v, held v → CoversUnder σ st a v → OperandStands rd st v n x h) :
    ∀ v, out v → CoversUnder σ (st.applyAll acts) b v → OperandStands rd (st.applyAll acts) v n x h := by
  intro v holds covers
  obtain ⟨⟨u, before, covered⟩, _⟩ := FormsProof.acts_back taken ⟨v, holds, covers⟩
  obtain ⟨t, given, node, _, typed⟩ := stands u before covered
  refine ⟨t, given, FormsProof.type_kept laws wf formed rootless node, ?_, typed⟩
  refine FormsProof.rootless_kept laws taken wf formed rootless (fun u before covered => ?_) v holds covers
  obtain ⟨_, _, _, content, _⟩ := stands u before covered
  exact content

/-- What an act's inputs keep is what each name stands for. -/
theorem content_of_inputs {u v : SValuation} (keeps : KeepsInputs st u v) {x : String} {h : Held}
    (content : contentIn (evalAll σ u st) x = some h) : contentIn (evalAll σ v st) x = some h := by
  obtain ⟨n, mem, rfl⟩ := node_of_content content
  rw [← keeps n mem]
  exact content

/-- Operands that are all owned values are values of the types the reading gives
them. -/
theorem OperandsStand.owned {v : SValuation} {ns : List Tree} {xs : List String} {hs : List Held}
    (stands : OperandsStand rd st v ns xs hs) : ∀ {ws : List Owned}, ownedAll hs = some ws →
      xs.length = ws.length ∧ (∀ x w, (x, w) ∈ xs.zip ws → OperandHolds σ st v x (.owned w)) ∧
        ∃ ts : List σ.Ty, ns.map (fun n => rd.exprTy (atomExpr n)) = ts.map some ∧ TypedAs σ ts ws := by
  induction stands with
  | nil =>
    intro ws is
    have is : some [] = some ws := is
    cases is
    exact ⟨rfl, fun _ _ mem => (by cases mem), [], rfl, rfl, fun _ mem => by cases mem⟩
  | @cons n ns x xs h hs here _ ih =>
    intro ws is
    cases h with
    | owned w =>
      have is : (ownedAll hs).map (w :: ·) = some ws := is
      obtain ⟨ws, rest, rfl⟩ := Option.map_eq_some_iff.1 is
      obtain ⟨len, holds, ts, given, same, typed⟩ := ih rest
      obtain ⟨t, given', node, content, here⟩ := here
      refine ⟨congrArg (· + 1) len, fun y u mem => ?_, t :: ts, ?_, congrArg (· + 1) same, fun p mem => ?_⟩
      · rw [List.zip_cons_cons] at mem
        rcases List.mem_cons.1 mem with is | mem
        · cases is
          exact ⟨content, t, node, here⟩
        · exact holds y u mem
      · rw [List.map_cons, List.map_cons, given, given']
      · rw [List.zip_cons_cons] at mem
        rcases List.mem_cons.1 mem with rfl | mem
        · exact (Bool.and_eq_true_iff.1 here).2
        · exact typed p mem
    | ref _ _ => simp [ownedAll] at is
    | range _ _ _ => simp [ownedAll] at is

end Stand

/-! ## The stops of a row -/

/-- The first character of each text of a reason. -/
def ReasonText.opens : ReasonText → Option Char
  | .exact t => t.toList.head?
  | .around b _ => b.toList.head?

theorem operations_open : ∀ x ∈ stopTable, x.1 = .operations → ∀ r ∈ x.2, ReasonText.opens r ≠ some 'n' ∧
    ReasonText.opens r ≠ none := by
  decide +kernel

/-- No reason of an operation's begins as the one for operands that no row
takes. -/
theorem operations_begin {why : String} (owner : stuckOwner why = some .operations) : why.toList.head? ≠ some 'n' := by
  intro head
  unfold stuckOwner at owner
  split at owner
  · cases owner
  · obtain ⟨x, hx, is⟩ := Option.map_eq_some_iff.1 owner
    have some_ := List.find?_some hx
    obtain ⟨r, hr, matched⟩ := List.any_eq_true.1 some_
    obtain ⟨other, begun⟩ := operations_open x (List.mem_of_find?_eq_some hx) is r hr
    cases r with
    | exact t =>
      have same : why = t := eq_of_beq matched
      rw [same] at head
      exact other head
    | around b c =>
      have front := (Bool.and_eq_true_iff.1 matched).1
      obtain ⟨rest, is⟩ := List.isPrefixOf_iff_prefix.1 front
      cases shape : b.toList with
      | nil =>
        refine begun ?_
        show b.toList.head? = none
        rw [shape] <;> rfl
      | cons c cs =>
        refine other ?_
        show b.toList.head? = some 'n'
        rw [← is, shape] at head
        rw [shape]
        exact head

/-- An operation of the table that stops for a reason of an operation's is
outside its Domain. -/
theorem table_undefined {row why : String} {targs : List String} {ws : List Owned}
    (stop : tableOperation row targs ws = .error why) (owner : stuckOwner why = some .operations) :
    ∀ o ts, OpFamily.ofSpelling? row = some (.op o) → targs.mapM numTyNamed? = some ts →
      o.domainAt ts ws = some false := by
  intro o ts spelled types
  unfold tableOperation at stop
  rw [spelled] at stop
  dsimp only at stop
  rw [types] at stop
  dsimp only at stop
  split at stop
  · cases stop
  · assumption
  · cases stop
    refine absurd ?_ (operations_begin owner)
    show ("no row of " ++ row ++ " takes these operands").toList.head? = some 'n'
    rw [String.toList_append, String.toList_append, show "no row of ".toList = 'n' :: "o row of ".toList by decide]
      <;> rfl

/-! ## The row -/

section TheRow

variable {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {st : State σ}
  {a : ArrivalAt σ} {held : SValuation → Prop} {acc : List RowEvent} {rd : ActReads σ} {prm : RowParams}

/-- What a row does with the values of an operation's operands. -/
def operated {Q : Type} (prm : RowParams) (row : String) (targs : List String) (hs : List Held) (k : Held → Row Q) :
    Row Q :=
  match ownedAll hs with
  | some ws => fromResult (prm.operation row targs ws) k
  | none => .outside "an operation on a reference"

theorem applyRow_roots (st : State σ) (name r : String) (args : List String) (ty : σ.Ty) :
    (st.applyRow name r args ty).roots = st.roots := by
  obtain ⟨T, is⟩ : ∃ T, T = st.applyRow name r args ty := ⟨_, rfl⟩
  rw [← is]
  unfold State.applyRow at is
  dsimp only at is
  split at is
  · rw [is]
    exact alias_roots _ _ _
  · have rels : ∃ l, RelsAdded (st.addValue name (.row r (args.map st.canon)) ty) l .row T := by
      rw [is]
      exact ⟨_, foldl_relsAdded (src := .row) (fun s r i => ⟨_, rfl⟩) _ _⟩
    obtain ⟨_, rels⟩ := rels
    exact rels.kept.roots.trans (addValue_roots _ _ _ _)

/-- A row's act gives its name a node of the act's type. -/
theorem applyRow_type (laws : StateLaws σ) (wf : st.WellFormed = true) {name r : String} {args : List String}
    {ty : σ.Ty} (formed : (Act.row name r args ty).formedIn st = true) :
    (st.applyRow name r args ty).tyOf ((st.applyRow name r args ty).canon name) = some ty := by
  have fresh : st.fresh name = true := by
    have parts : (st.fresh name && args.all st.readsVal && st.operandTypes r (args.map st.canon)) = true := formed
    simp only [Bool.and_eq_true] at parts
    exact parts.1.1
  have wf' : (st.applyRow name r args ty).WellFormed = true := (perform_wf transfersExtend laws wf formed).2
  obtain ⟨m, ys, found⟩ := applyRow_found laws wf fresh r args ty
  rw [← found.called]
  exact (tyOf_of_mem (wf_parts wf').1 found.mem).trans (congrArg some found.type)

/-- The row of an operation ends as its act is taken: with the value the row
computes, which the act names, or, for a reason of an operation's, where the
act is undefined. -/
theorem row_ends {source : Source} {sp : SourceStateParams σ} {bound : List (String × Owned)}
    (reading : StateReading source prm sp bound) (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name r row : String} {targs xs : List String} {ty : σ.Ty}
    (formed : (Act.row name r xs ty).formedIn st = true) (key : rowKeyParts r = (row, targs)) {ns : List Tree}
    {hs : List Held} (stands : ∀ v, held v → CoversUnder σ st a v → OperandsStand rd st v ns xs hs)
    (result : ∀ (ts : List σ.Ty) (ws : List Owned) (w : Owned),
      ns.map (fun n => rd.exprTy (atomExpr n)) = ts.map some → TypedAs σ ts ws → σ.apply r ws = some w →
        σ.typed w ty = true)
    {says : Says σ Held}
    (value : ∀ v h,
      contentIn (evalAll σ v (st.applyRow name r xs ty)) ((st.applyRow name r xs ty).canon name) = some h →
        TypeHolds (st.applyRow name r xs ty) name h → RowsRan st [.row name r xs ty] v →
          says (st.applyRow name r xs ty) a v h)
    {next : Row Q} (stand : K.Stands next acc st a) :
    EndsTaken K (operated prm row targs hs) [.row name r xs ty] says acc st a held := by
  cases owned : ownedAll hs with
  | none =>
    have walk : (operated prm row targs hs : (Held → Row Q) → Row Q) =
        fun _ => .outside "an operation on a reference" := by
      funext k
      unfold operated
      rw [owned] <;> rfl
    rw [walk]
    exact ⟨_, K.outside _ _, fun owner => absurd owner (by decide +kernel)⟩
  | some ws =>
    have applies : σ.apply r ws = (prm.operation row targs ws).toOption := by
      rw [reading.operation, key] <;> rfl
    cases computed : prm.operation row targs ws with
    | ok w =>
      have walk : (operated prm row targs hs : (Held → Row Q) → Row Q) = fun k => k (.owned w) := by
        funext k
        unfold operated
        rw [owned]
        dsimp only
        rw [computed]
        rfl
      have applies : σ.apply r ws = some w := by
        rw [applies, computed]
        rfl
      rw [walk]
      obtain ⟨taken, holds⟩ := named_after (st := st) (act := .row name r xs ty) (name := name) (a := a)
        (prior := held) (h := .owned w) fun v ⟨u, before, covered, keeps⟩ _ => by
          obtain ⟨len, values, ts, given, typed⟩ := (stands u before covered).owned owned
          have typed := result ts ws w given typed applies
          exact row_named laws wf formed a len (fun x y mem => ⟨content_of_inputs keeps (values x y mem).1, (values x y mem).2⟩) applies
            (Bool.and_eq_true_iff.2 ⟨inTypeRange_of_typed laws typed, typed⟩)
      refine ⟨WalkEnd.gives a.store [] (Held.owned w), K.here a.store (Held.owned w), a, _, taken, rfl,
        K.left_kept stand (applyRow_roots _ _ _ _ _), fun v out covers =>
          value v _ (holds v out).1 (holds v out).2 ?_⟩
      have formed' : st.actsFormed [.row name r xs ty] = true := by
        simp only [State.actsFormed, Bool.and_eq_true]
        exact ⟨formed, trivial⟩
      obtain ⟨u, before, covered, keeps⟩ := acts_from laws taken wf formed' v out covers
      obtain ⟨len, values, _⟩ := (stands u before covered).owned owned
      intro pre act post eq
      cases pre with
      | cons _ pre =>
        have no := (List.cons.inj eq).2
        cases pre <;> cases no
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj eq
        intro name' r' args' ty' is
        cases is
        exact ⟨ws, w, len, fun x y mem => ⟨content_of_inputs keeps (values x y mem).1, (values x y mem).2⟩, applies,
          (holds v out).1⟩
    | error why =>
      have walk : (operated prm row targs hs : (Held → Row Q) → Row Q) = fun _ => .outside why := by
        funext k
        unfold operated
        rw [owned]
        dsimp only
        rw [computed]
        rfl
      have none_ : σ.apply r ws = none := by
        rw [applies, computed]
        rfl
      rw [walk]
      refine ⟨_, K.outside _ _, fun owner => .inl ⟨[], [], _, [], a, held, rfl, .nil _ _ _, fun v before covered => ?_⟩⟩
      obtain ⟨len, values, _⟩ := (stands v before covered).owned owned
      refine .inl ⟨rfl, .inl ⟨name, r, xs, ty, ws, rfl, len, values, none_, fun o ts spelled types => ?_⟩⟩
      rw [key] at spelled types
      rw [reading.table row targs ws o spelled] at computed
      exact table_undefined computed owner o ts spelled types

end TheRow

/-! ## The expression -/

section TheExpression

variable {R : Reader} {src : SourceProgram} {W : EdgeSource (R.setting src)}
  {f : Frame SourcePt} {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

theorem origin_operands {e : Tree} (origin : RowOrigin R src f fn rd q written e) :
    ∀ n ∈ operandsOf e, RowOrigin R src f fn rd q written n :=
  operand_fit (P := StepOrigin R src f fn rd q written) (e := e) origin

/-- The reference given by a direct borrow names a place at that moment.
The next operand starts in exactly the store left by its predecessor. -/
def OperandsPresent {σ : StateSetting} {act : ActId} (K : Walking σ Q act E) (prm : RowParams)
    (source : Source) (names : List (String × String)) (fuel : Nat) : List Tree → Store → Prop
  | [], _ => True
  | n :: ns, s =>
    BorrowPresent K (atomExpr n) (withAtom prm source act names fuel n) s ∧
      ∀ t events x, K.Ends s (withAtom prm source act names fuel n) (.gives t events x) →
        OperandsPresent K prm source names fuel ns t

theorem OperandsPresent.of_values {σ : StateSetting} {act : ActId} {K : Walking σ Q act E}
    {prm : RowParams} {source : Source} {names : List (String × String)} {fuel : Nat} {ns : List Tree}
    (values : ∀ n ∈ ns, borrowedOutright (atomExpr n) = none) (s : Store) :
    OperandsPresent K prm source names fuel ns s := by
  induction ns generalizing s with
  | nil => trivial
  | cons n ns ih =>
    exact ⟨fun borrow => absurd (values n List.mem_cons_self) borrow,
      fun t _ _ _ => ih (s := t) (fun x hx => values x (List.mem_cons_of_mem _ hx))⟩

/-- The same walk evaluates operands of an operation and arguments of a call.
A call may also supply references. -/
theorem operands_with_borrows (given : EdgePremises W K fn rd q written)
    (atoms : ∀ n, AtomsTo K fn rd q written n) {fuel fuel' : Nat} {ns : List Tree}
    {ps : List (List (Act (R.setting src)) × String)} (made : PartsOf rd fuel' ns ps)
    (typed : ∀ n ∈ ns, n.prod = "atom" ∧ (q, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ ns, RowOrigin R src f fn rd q written n) :
    ∀ {later st b held acc} {k : List Held → Row Q}, K.Edge (ps.flatMap (·.1) ++ later) st b held →
      NamesPlaced rd.names f.readAct st b held →
      K.Stands (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel ns k) acc st b →
      OperandsPresent K (R.params src) (R.source src) rd.names fuel ns b.store →
      Evaluated K (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel ns) k (ps.flatMap (·.1))
        (fun st _ v hs => OperandsStand rd st v ns (ps.map (·.2)) hs) (fun _ _ => True) [] acc st b held := by
  have h := given.facts.toEdgeTyping
  obtain ⟨tree, top, listed⟩ := given.reads
  induction made with
  | nil =>
    intro later st b held acc k _ _ row _
    exact .here (K := K) (x := []) (y := []) row trivial (.nil _ _ _) rfl fun _ _ _ => .nil
  | @cons n ns p ps name one more ih =>
    intro later st b held acc k edge placed row present
    have walk : (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel (n :: ns) :
        (List Held → Row Q) → Row Q) = fun k =>
          withAtom (R.params src) (R.source src) f.readAct rd.names fuel n fun x =>
          withAtoms (R.params src) (R.source src) f.readAct rd.names fuel ns fun xs => k (x :: xs) := by
      funext k
      rw [withAtoms]
    rw [walk] at row ⊢
    obtain ⟨atom, reads⟩ := typed n List.mem_cons_self
    have edge : K.Edge (p.1 ++ (ps.flatMap (·.1) ++ later)) st b held := by
      rw [← List.append_assoc]
      exact edge
    have rootless : Rootless p.1 := atom_rootless (x := p.2) one
    have others : Rootless (ps.flatMap (·.1)) := more.rootless
    have first := atom_evaluated atoms (fuel := fuel) (acts := p.1) (x := p.2) atom reads (origins n List.mem_cons_self) one (k :=
      (fun x => withAtoms (R.params src) (R.source src) f.readAct rd.names fuel ns fun xs => k (x :: xs))) edge
      placed row present.1
    refine first.bind_walk (V := fun x k => withAtoms (R.params src) (R.source src) f.readAct rd.names fuel ns fun xs =>
      k (x :: xs)) (.inl rfl) fun events x y c out walkOne taken _ value _ row' => ?_
    obtain ⟨ak, rfl⟩ := node_of atom (by decide)
    obtain ⟨t, is, node⟩ := (given.edge edge).next.given h listed reads
      (exprActs_atom.trans one)
    have edge' := K.edge_after rootless (atom_rowFree (x := p.2) one) edge taken
    obtain ⟨wf, formed⟩ := (given.edge edge').next.formed h
    have here : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll p.1) c v →
        OperandStands rd (st.applyAll p.1) v (.node "atom" ak) p.2 x := fun v holds covers =>
      ⟨t, is, node, (value v holds covers).1, (value v holds covers).2 t is⟩
    have rest := ih (fun n hn => typed n (List.mem_cons_of_mem _ hn)) (fun n hn => origins n (List.mem_cons_of_mem _ hn))
      edge' (placed.after taken rootless) row' (present.2 _ _ _ walkOne)
    exact (rest.adds (says' := fun st _ v xs => OperandsStand rd st v (.node "atom" ak :: ns) (p.2 :: ps.map Prod.snd)
      (x :: xs)) fun c' out' taken' v holds covers xs stands =>
        .cons (operand_kept h.laws taken' wf formed others here v holds covers) stands).map
      (k := k) (g := (x :: ·)) (g' := (y :: ·)) (fun _ _ _ _ stands => stands) fun _ _ _ => trivial

/-- The operands of an expression, in order, none of which borrows a place: from an
arrival the walker stands beside, their acts, the next of the edge, are taken, and after them each name
stands for its operand's value. -/
theorem operands_evaluated (given : EdgePremises W K fn rd q written)
    (atoms : ∀ n, AtomsTo K fn rd q written n) {fuel fuel' : Nat} {ns : List Tree}
    {ps : List (List (Act (R.setting src)) × String)} (made : PartsOf rd fuel' ns ps)
    (typed : ∀ n ∈ ns, n.prod = "atom" ∧ (q, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ ns, RowOrigin R src f fn rd q written n)
    (values : ∀ n ∈ ns, borrowedOutright (atomExpr n) = none) :
    ∀ {later st b held acc} {k : List Held → Row Q}, K.Edge (ps.flatMap (·.1) ++ later) st b held →
      NamesPlaced rd.names f.readAct st b held →
      K.Stands (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel ns k) acc st b →
      Evaluated K (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel ns) k (ps.flatMap (·.1))
        (fun st _ v hs => OperandsStand rd st v ns (ps.map (·.2)) hs) (fun _ _ => True) [] acc st b held := by
  intro later st b held acc k edge placed row
  exact operands_with_borrows given atoms made typed origins edge placed row (.of_values values _)

/-- An expression that applies a row walks its operands and then the row, and
its acts are those of the operands and then the row's. -/
theorem operation_shape {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {rd : ActReads σ} {truth : σ.Ty} {fuel' : Nat} {name x r : String} {e : Tree} {args : List Tree}
    {acts : List (Act σ)} (applied : rowApplied prm source e = some (r, args))
    (gives : exprActs prm sp source rd truth fuel' name e = some (acts, x)) (Q : Type) (act : ActId)
    (names : List (String × String)) (fuel : Nat) :
    ∃ row targs ps ty, r = rowKeyOf row targs ∧
      (∀ k : Held → Row Q, withExpr prm source act names fuel e k =
        withAtoms prm source act names fuel args fun hs => operated prm row targs hs k) ∧
      PartsOf rd fuel' args ps ∧ acts = ps.flatMap (·.1) ++ [.row name r (ps.map (·.2)) ty] ∧ x = name ∧
      (targs = [] ∧ (∀ ck, e.kids ≠ [.node "call" ck]) ∨
        ∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm source (.node "call" ck) = .operation row ∧
          callTargs ck = targs) := by
  unfold rowApplied at applied
  unfold exprActs at gives
  dsimp only at applied gives
  split at gives
  · next a op b hk =>
    rw [hk] at applied
    have applied : some (rowKeyOf (String.join (op.tokens.map (·.text))) [], [a, b]) = some (r, args) := applied
    cases applied
    obtain ⟨⟨as, xa⟩, one, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain ⟨⟨bs, xb⟩, two, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain ⟨ty, _, gives⟩ := Option.bind_eq_some_iff.1 gives
    cases Option.some.inj gives
    refine ⟨_, [], [(as, xa), (bs, xb)], ty, rfl, fun k => ?_, .cons _ one (.cons _ two .nil), by simp, rfl,
      .inl ⟨rfl, fun ck is => ?_⟩⟩
    · unfold withExpr
      rw [hk] <;> rfl
    · rw [hk] at is
      cases is
  · next ak hk =>
    rw [hk] at applied
    have applied : none = some (r, args) := applied
    cases applied
  · next row rest hk =>
    rw [hk] at applied
    have applied : some (rowKeyOf (String.join (row.tokens.map (·.text))) [], rest.filter (·.prod == "atom")) =
      some (r, args) := applied
    cases applied
    obtain ⟨ps, parts, gives⟩ := Option.bind_eq_some_iff.1 gives
    cases Option.some.inj gives
    refine ⟨_, [], ps, truth, rfl, fun k => ?_, parts_of _ 0 _ parts, rfl, rfl, .inl ⟨rfl, fun ck is => ?_⟩⟩
    · unfold withExpr
      rw [hk] <;> rfl
    · rw [hk] at is
      simp at is
  · next ck hk =>
    rw [hk] at applied
    have applied : (match resolveCall prm source (.node "call" ck) with
        | .operation row => some (rowKeyOf row (callTargs ck), (callArgs ck).map Prod.snd)
        | _ => none) = some (r, args) := applied
    cases target : resolveCall prm source (.node "call" ck) with
    | operation row =>
      rw [target] at applied gives
      have applied : some (rowKeyOf row (callTargs ck), (callArgs ck).map Prod.snd) = some (r, args) := applied
      cases applied
      try dsimp only at gives
      split at gives
      · cases gives
      · obtain ⟨ps, parts, gives⟩ := Option.bind_eq_some_iff.1 gives
        obtain ⟨ty, _, gives⟩ := Option.bind_eq_some_iff.1 gives
        cases Option.some.inj gives
        refine ⟨row, _, ps, ty, rfl, fun k => ?_, parts_of _ 0 _ parts, rfl, rfl, .inr ⟨ck, hk, target, rfl⟩⟩
        unfold withExpr
        dsimp only
        split
        · next is =>
          rw [hk] at is
          simp at is
        · next is =>
          rw [hk] at is
          simp at is
        · next is =>
          rw [hk] at is
          simp at is
        · next ck' is =>
          have same : ck' = ck := by
            rw [hk] at is
            cases is
            rfl
          rw [same, target] <;> rfl
        · next other => exact absurd hk (other ck)
    | _ =>
      rw [target] at applied
      have applied : none = some (r, args) := applied
      cases applied
  · cases gives

/-- **An operation.** An expression that applies a row of the operation table is
evaluated as its acts are taken, whatever walks it: its name stands for the
row's value at its operands' values, or it stops where an act is undefined. The run
knows those values (`RowsRan`). -/
theorem operation_ran (given : EdgePremises W K fn rd q written)
    (atoms : ∀ n, AtomsTo K fn rd q written n) {e : Tree} {r : String} {args : List Tree}
    (applied : rowApplied (R.params src) (R.source src) e = some (r, args)) (typed : (q, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written e)
    {fuel fuel' : Nat} {name x : String} {acts : List (Act (R.setting src))}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) {later : List (Act (R.setting src))} {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {acc : List RowEvent} {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc st b) :
    EndsTaken K (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) acts
      (fun st' _ v h => StandsFor rd st' e x v h ∧ RowsRan st acts v) acc st b held := by
  have h := given.facts.toEdgeTyping
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.facts.fn_
  obtain ⟨t, is, node⟩ := (given.edge edge).next.given h listed typed gives
  have reading := reading_written h.reads hf listed
  obtain ⟨operands, result, spelled, key, plain⟩ := applied_typed h.reads hf reading typed applied
  obtain ⟨mv, held_, back, _, _⟩ := reading
  have values : ∀ n ∈ args, borrowedOutright (atomExpr n) = none := fun n hn =>
    outright_back h.reads hf held_ (by rw [← back]; exact (operands n hn).2) (by rw [← back]; exact plain n hn)
  have args_ : operandsOf e = args := by
    unfold rowApplied at applied
    dsimp only at applied
    split at applied
    · next hk => cases applied; simp only [operandsOf, hk]
    · next hk => cases applied; simp only [operandsOf, hk]
    · next hk =>
      split at applied
      · cases applied
        simp only [operandsOf, hk]
      · cases applied
    · cases applied
  obtain ⟨spelling, targs, ps, ty, rfl, walk, made, rfl, rfl, call⟩ :=
    operation_shape applied gives Q f.readAct rd.names fuel
  have key : rowKeyParts (rowKeyOf spelling targs) = (spelling, targs) := by
    rcases call with ⟨rfl, other⟩ | ⟨ck, kids, target, rfl⟩
    · rcases spelled with ⟨ck, kids⟩ | key
      · exact absurd kids (other ck)
      · exact key
    · exact key ck spelling kids target
  rw [funext walk]
  rw [walk] at row
  rw [List.append_assoc] at edge
  have first := operands_evaluated given atoms (fuel := fuel) made operands
    (fun n hn => origin_operands origin n (by rw [args_]; exact hn)) values edge placed row
  refine first.then_ends (V := fun hs => operated (R.params src) spelling targs hs)
    fun events hs _ c out taken _ value _ stand => ?_
  have rootless : Rootless (ps.flatMap (·.1)) := fun act mem =>
    expr_rootless gives act (List.mem_append_left _ mem)
  have free : RowFree (ps.flatMap (·.1)) := made.rowFree
  obtain ⟨wf, formed⟩ := (given.edge (K.edge_after rootless free edge taken)).next.formed h
  have formed : (Act.row x (rowKeyOf spelling targs) (ps.map (·.2)) ty).formedIn
      (st.applyAll (ps.flatMap (·.1))) = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  rw [State.applyAll_append] at node
  have node : ((st.applyAll (ps.flatMap (·.1))).applyRow x (rowKeyOf spelling targs) (ps.map (·.2)) ty).tyOf
      (((st.applyAll (ps.flatMap (·.1))).applyRow x (rowKeyOf spelling targs) (ps.map (·.2)) ty).canon x) =
        some t := node
  cases (applyRow_type h.laws wf formed).symm.trans node
  refine row_ends h.reads h.laws wf formed key value (fun ts ws w => result t ts ws w is)
    (fun v z content holds ran => ?_) stand
  refine ⟨⟨content, fun t' given' => ?_⟩, (RowFree.ran free st v).append ran⟩
  cases is.symm.trans given'
  obtain ⟨ty', is', holds⟩ := holds
  cases node.symm.trans is'
  exact holds

/-- The same, of the value alone. -/
theorem operation_taken (given : EdgePremises W K fn rd q written)
    (atoms : ∀ n, AtomsTo K fn rd q written n) {e : Tree} {r : String} {args : List Tree}
    (applied : rowApplied (R.params src) (R.source src) e = some (r, args)) (typed : (q, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written e)
    {fuel fuel' : Nat} {name x : String} {acts : List (Act (R.setting src))}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) {later : List (Act (R.setting src))} {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {acc : List RowEvent} {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc st b) :
    EndsTaken K (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) acts
      (fun st _ v h => StandsFor rd st e x v h) acc st b held :=
  (operation_ran given atoms applied typed origin gives edge placed row).adds fun _ _ _ _ _ _ _ says => says.1

end TheExpression

end DescribeProof
end Kernel
