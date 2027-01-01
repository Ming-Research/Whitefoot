module

public import Whitefoot.DescribeProof.RootTypes.Trees
public import Whitefoot.CellStatements
public import Whitefoot.CalleeSelection
public import Whitefoot.ConcurrencyProof.CalleeAccumulates

/-! # Independent operand reads before the program step -/

@[expose] public section


namespace Kernel.IndependentOperand

variable {c : SiteCode} {q : SourcePt} {act : ActId} {pi : PosInfo}
  {st : Strand SourcePt} {s out : Store} {events : List RowEvent} {ctl : Control Held}

/-- An operand is evaluated by the physical top frame. Only ordinary
member rows rename the places of that evaluation. -/
def home (q : SourcePt) (act : ActId) (p : Place) : Place :=
  match q.caller with
  | some (.member w) => w.place act p
  | _ => p

def readAt (st : Strand SourcePt) (q : SourcePt) (act : ActId) (p : Place) : Access :=
  { kind := .read, place := st.reached (home q act p) }

def finish (v : Held) : Row Held := .finish (.goto v)

private theorem last_read {p : Place} {before : List RowEvent}
    (ran : execRow st.reach (.read p finish) s before = .ok out events ctl) :
    ∃ v, s.get? (st.reached p) = some v ∧ out = s ∧
      events = before ++ [.access { kind := .read, place := st.reached p } none] ∧ ctl = .goto v := by
  rw [execRow] at ran
  dsimp only at ran
  split at ran
  · rename_i valid held
    rw [finish, execRow] at ran
    cases ran
    exact ⟨_, held, rfl, rfl, rfl⟩
  · cases ran

/-- The literal has no independent access, even inside a wrapper. -/
theorem literal {t : Tok} {v : Owned} {n : Nat} (fuel : pi.fuel = n + 1)
    (value : literalValue t = .ok v)
    (ran : execRow st.reach (c.operandRow q act pi (.node "atom" [.leaf t])) s [] = .ok out events ctl) :
    out = s ∧ events = [] ∧ ctl = .goto (.owned v) := by
  have row : c.operandRow q act pi (.node "atom" [.leaf t]) = finish (.owned v) := by
    unfold SiteCode.operandRow
    rw [fuel, withAtom]
    simp only [Tree.kids, value]
    cases q.caller with
    | none => rfl
    | some caller => cases caller <;> rfl
  rw [row, finish, execRow] at ran
  cases ran
  exact ⟨rfl, rfl, rfl⟩

/-- A named value reads the binding after member renaming and redirection. -/
theorem named {t : Tok} {r : String} {n : Nat} (fuel : pi.fuel = n + 3)
    (found : pi.scope.lookup t.text = some r)
    (ran : execRow st.reach (c.operandRow q act pi (Varied.named t)) s [] = .ok out events ctl) :
    let a := readAt st q act (.binding act r)
    ∃ v, s.get? a.place = some v ∧ out = s ∧ events = [.access a none] ∧ ctl = .goto v := by
  have row : c.operandRow q act pi (Varied.named t) = .read (home q act (.binding act r)) finish := by
    unfold SiteCode.operandRow home
    rw [fuel, Varied.withAtom_named n found]
    cases q.caller with
    | none => rfl
    | some caller => cases caller <;> rfl
  rw [row] at ran
  exact last_read (st := st) (p := home q act (.binding act r)) ran

/-- Reading a whole referent first reads the holder. The second place
comes from the value actually read, including its saved key dependencies. -/
theorem through {t star : Tok} {step : Tree} {r : String} {n : Nat}
    (fuel : pi.fuel = n + 4) (found : pi.scope.lookup t.text = some r)
    (whole : step.kids = [.leaf star])
    (ran : execRow st.reach
      (c.operandRow q act pi (.node "atom" [Varied.referent t step])) s [] = .ok out events ctl) :
    let a := readAt st q act (.binding act r)
    ∃ p keys v, s.get? a.place = some (.ref p keys) ∧
      s.get? (readAt st q act p).place = some v ∧ out = s ∧
      events = [.access a none, .access (readAt st q act p) none] ∧ ctl = .goto v := by
  have row : c.operandRow q act pi (.node "atom" [Varied.referent t step]) =
      .read (home q act (.binding act r)) (Varied.through fun p => .read (home q act p) finish) := by
    unfold SiteCode.operandRow home
    rw [fuel, Varied.withAtom_through n found whole]
    cases q.caller with
    | none => rfl
    | some caller =>
      cases caller with
      | member w =>
        show Row.read (w.place act (.binding act r))
            (fun h => w.operand act (Varied.through (fun p => .read p finish) h)) =
          Row.read (w.place act (.binding act r)) (Varied.through fun p => .read (w.place act p) finish)
        refine congrArg (Row.read (w.place act (.binding act r))) (funext fun h => ?_)
        cases h <;> rfl
      | _ => rfl
  rw [row, execRow] at ran
  dsimp only at ran
  split at ran
  · rename_i h valid held
    cases h with
    | ref p keys =>
      obtain ⟨v, lookup, same, trace, result⟩ := last_read (st := st) (p := home q act p) ran
      exact ⟨p, keys, v, held, lookup, same, trace, result⟩
    | owned v => cases ran
    | range b es ks => cases ran
  · cases ran

section Listing

variable {x : MemberCtx} {p : SPos} {t atom : Tree}

/-- Preserve the exact operand and state chosen by the analysis.
Both orders of the binary operation require independence of the other atom. -/
theorem operand_source (mem : atom ∈ x.operandsAt p t) :
    ∃ i σ entry r e over z, i < x.cells.length ∧ x.stateAt i p = some σ ∧
      x.accumulatesCell p t i = some entry ∧ x.assigned? p t = some (r, e) ∧
      x.rowOver? i σ p e = some over ∧ binaryRow? x.prm x.src e = some z ∧
      (atom = z.2.1 ∨ atom = z.2.2) ∧ x.independent i σ p atom = true := by
  obtain ⟨i, bound, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨entry, how, next⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨σ, state, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨root, e⟩, dest, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨over, row, rfl⟩ := Option.map_eq_some_iff.mp next
  have original := row
  unfold MemberCtx.rowOver? at row
  obtain ⟨⟨op, a, b⟩, binary, result⟩ := Option.bind_eq_some_iff.mp row
  refine ⟨i, σ, entry, root, e, over, _, List.mem_range.mp bound, state, how, dest,
    original, binary, ?_⟩
  dsimp only at result
  split at result
  · split at result
    · cases result
    · split at result
      · rename_i left
        cases result
        exact ⟨.inr rfl, (Bool.and_eq_true_iff.mp left).2⟩
      · split at result
        · rename_i right
          cases result
          exact ⟨.inl rfl, (Bool.and_eq_true_iff.mp right).2⟩
        · cases result
  · cases result

theorem independent_of_operand (mem : atom ∈ x.operandsAt p t) :
    ∃ i σ entry, i < x.cells.length ∧ x.stateAt i p = some σ ∧
      x.accumulatesCell p t i = some entry ∧ x.independent i σ p atom = true := by
  obtain ⟨i, σ, entry, _, _, _, _, bound, state, acc, _, _, _, _, clean⟩ := operand_source mem
  exact ⟨i, σ, entry, bound, state, acc, clean⟩

/-- An expression that calls no function is tested as a whole, at each
name and at each place it evaluates. -/
private theorem whole_test {i : Nat} {σ : HeldState} {e : Tree}
    (whole : ∀ ck name, e = .node "expr" [.node "call" ck] →
      resolveCall x.prm x.src (.node "call" ck) ≠ .function name)
    (clean : x.independent i σ p e = true) :
    (((x.namedIn p e).all fun y => σ.held y == .clean && (x.through || x.cells[i]? != some y)) &&
      (ownNodes true ((e.tokens.length + 1) * 128) e).all fun n =>
        n.prod != "place" || (!(x.placesAt p n true).isEmpty &&
          (x.placesAt p n true).all fun target =>
            target.any fun q => x.heldBy i σ q.place.root == .clean)) = true := by
  have single : ∀ test : Tree → Bool, [e].all test = true → test e = true := by
    intro test h
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using h
  unfold MemberCtx.independent at clean
  dsimp only at clean
  split at clean
  · split at clean
    · rename_i call
      exact absurd call (whole _ _ rfl)
    · exact single _ clean
  · exact single _ clean

private theorem whole_excludes {i : Nat} {σ : HeldState} {e node : Tree} {d : ResolvedPlace}
    (whole : ∀ ck name, e = .node "expr" [.node "call" ck] →
      resolveCall x.prm x.src (.node "call" ck) ≠ .function name)
    (clean : x.independent i σ p e = true)
    (atNode : node ∈ ownNodes true ((e.tokens.length + 1) * 128) e)
    (place : node.prod = "place") (target : some d ∈ x.placesAt p node true) :
    x.cellOf d ≠ some i := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (whole_test whole clean)).2 node atNode
  simp only [place, bne_self_eq_false, Bool.false_or] at hit
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hit).2 (some d) target
  intro cell
  have same : x.isCell d.place.root = some i := cell
  simp [MemberCtx.heldBy, same] at checked

/-- Independence checks every name of the expression too. -/
private theorem whole_named {i : Nat} {σ : HeldState} {e : Tree} {y : Tok} {r : String}
    (whole : ∀ ck name, e = .node "expr" [.node "call" ck] →
      resolveCall x.prm x.src (.node "call" ck) ≠ .function name)
    (clean : x.independent i σ p e = true) (bindings : x.through = false)
    (atNode : Tree.node "pbase" [.leaf y] ∈ ownNodes true ((e.tokens.length + 1) * 128) e)
    (found : List.lookup y.text (scopeAt x.f p) = some r) : x.cells[i]? ≠ some r := by
  have named : r ∈ x.namedIn p e := by
    unfold MemberCtx.namedIn ownBases
    exact List.mem_filterMap.mpr ⟨y.text, List.mem_filterMap.mpr ⟨_, atNode, by simp [Tree.prod, Tree.kids]⟩, found⟩
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (whole_test whole clean)).1 r named
  intro same
  simp [bindings, same] at hit

/-- Independence checks every evaluated place of the atom, including
the places used to compute its subscripts. Preserve the cell index. -/
theorem excludes_cell {i : Nat} {σ : HeldState} {kids : List Tree} {node : Tree} {d : ResolvedPlace}
    (clean : x.independent i σ p (.node "atom" kids) = true)
    (atNode : node ∈ ownNodes true (((Tree.node "atom" kids).tokens.length + 1) * 128) (.node "atom" kids))
    (place : node.prod = "place") (target : some d ∈ x.placesAt p node true) :
    x.cellOf d ≠ some i :=
  whole_excludes (fun _ _ shape => by simp at shape) clean atNode place target

/-- The reading resolves every place of the operand. -/
theorem operand_resolved {kids : List Tree} {node : Tree} (mem : Tree.node "atom" kids ∈ x.operandsAt p t)
    (atNode : node ∈ ownNodes true (((Tree.node "atom" kids).tokens.length + 1) * 128) (.node "atom" kids))
    (place : node.prod = "place") : none ∉ x.placesAt p node true := by
  obtain ⟨_, _, _, _, _, _, clean⟩ := independent_of_operand mem
  have hit := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (whole_test (fun _ _ shape => by simp at shape) clean)).2 node atNode
  simp only [place, bne_self_eq_false, Bool.false_or] at hit
  intro no
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hit).2 none no
  cases checked

/-- A misuse contributes a read which no retelling can mark as an
old value. This uses the derived site's judgment even in source order. -/
theorem no_misuse {prm : RowParams} {src : Source} {s : SourceSite}
    (site : s ∈ sitesOf prm src) {f : SourceFn} (fn : src.fn? s.fn = some f)
    {m : SoloMember} (member : m ∈ s.solo) (pos : p ∈ m.positions f)
    (ctx : x = s.ctx prm src f m) (stmt : x.stmt? p = some t)
    {i : Nat} (bound : i < x.cells.length) : x.misuses p t i = false := by
  have distinct : x.cells.Nodup := by rw [ctx]; exact s.cells_distinct prm src
  have bindings : x.through = false := by rw [ctx]; rfl
  have listed : i < (s.cells prm src).length := by
    rw [ctx] at bound
    change i < ((s.cells prm src).map (·.root)).length at bound
    rwa [List.length_map] at bound
  have ok := sitesOf_accumulates site fn member listed
  rw [← ctx] at ok
  cases bad : x.misuses p t i with
  | false => rfl
  | true =>
    have least : x.cells.findIdx? (· == x.cells[i]) = some i := by
      refine List.findIdx?_eq_some_iff_getElem.mpr ⟨bound, beq_self_eq_true _, fun j lt => ?_⟩
      intro same
      exact List.pairwise_iff_getElem.mp distinct j i _ bound lt (beq_iff_eq.mp same)
    have cell : x.cellOf (x.cellPlace x.cells[i]) = some i := by
      unfold MemberCtx.cellOf MemberCtx.cellPlace MemberCtx.cellRoot
      simp only [bindings, Bool.false_eq_true, ite_false]
      exact least
    have use : (x.otherRead x.cells[i]).use = .cellRead i false := by
      show ((x.cellOf (x.cellPlace x.cells[i])).map fun j => MemberCtx.otherUse j Use.read).getD Use.read = _
      rw [cell]
      rfl
    have atPos : p ∈ x.member.positions x.f := by rw [ctx]; exact pos
    have read : x.otherRead x.cells[i] ∈ x.statementAccesses p := by
      unfold MemberCtx.statementAccesses
      rw [stmt]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(x.cells[i], i),
        List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound), bad⟩, rfl⟩))
    have acc := ok (x.otherRead x.cells[i])
      (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, atPos, read⟩))) (by rw [use]; rfl)
    rw [use] at acc
    cases acc

/-- The result case checks the whole right side against every other
cell, including when the destination is a temporary. Keep the state
computed for that cell, which can differ from the first cell's state. -/
theorem other_independent {i j : Nat} {σ : HeldState} {r : SRoot} {e : Tree} {how : CellBy}
    {z : String × Tree × Tree} (binary : binaryRow? x.prm x.src e = some z)
    (proper : x.misuses p t i = false) (state : x.stateAt i p = some σ)
    (dest : x.assigned? p t = some (r, e)) (result : x.valueAt i σ p e = some (.result how))
    (bound : j < x.cells.length) (other : j ≠ i) :
    ∃ τ, x.stateAt j p = some τ ∧ x.independent j τ p e = true := by
  have clean : (x.accumulatesCell p t i).any (·.clean) = true := by
    cases h : (x.accumulatesCell p t i).any (·.clean) with
    | true => rfl
    | false => simp [MemberCtx.misuses, state, dest, result, h] at proper
  let test := fun k => k == i || (x.stateAt k p).any fun τ => x.independent k τ p e
  have all : (List.range x.cells.length).all test = true := by
    unfold MemberCtx.accumulatesCell at clean
    simp only [state, Option.bind, dest, result, Varied.constant_of_binary binary] at clean
    split at clean
    · split at clean
      · cases clean
      · exact clean
    · cases r with
      | binding name =>
        dsimp only at clean
        split at clean
        · exact clean
        · cases clean
      | refParam | constant | state => cases clean
  have checked := List.all_eq_true.mp all j (List.mem_range.mpr bound)
  rcases Bool.or_eq_true_iff.mp checked with same | check
  · exact (other (beq_iff_eq.mp same)).elim
  · exact (Option.any_eq_true _ _).mp check

#print axioms no_misuse
#print axioms other_independent

/-- A binary operation spelled as a call is still evaluated as a
whole expression. Only function calls switch to the argument list. -/
private theorem binary_excludes {i : Nat} {σ : HeldState} {e node : Tree}
    {d : ResolvedPlace} {z : String × Tree × Tree}
    (binary : binaryRow? x.prm x.src e = some z)
    (clean : x.independent i σ p e = true)
    (atNode : node ∈ ownNodes true ((e.tokens.length + 1) * 128) e)
    (place : node.prod = "place") (target : some d ∈ x.placesAt p node true) :
    x.cellOf d ≠ some i := by
  refine whole_excludes (fun ck name shape call => ?_) clean atNode place target
  rw [shape] at binary
  simp [binaryRow?, Tree.kids, call] at binary

/-- A selected binary row cannot have been recognized as a mark or
as a copy of a single atom. The result branch therefore applies to
temporaries as well as direct assignments. -/
private theorem row_result {i : Nat} {σ : HeldState} {r : SRoot} {e : Tree}
    {over : MemberCtx.RowOver} {entry : MemberCtx.Accumulation} {z : String × Tree × Tree}
    (state : x.stateAt i p = some σ) (dest : x.assigned? p t = some (r, e))
    (acc : x.accumulatesCell p t i = some entry)
    (binary : binaryRow? x.prm x.src e = some z) (row : x.rowOver? i σ p e = some over) :
    x.valueAt i σ p e = some (.result over.how) := by
  unfold MemberCtx.valueAt
  split
  · rename_i independent
    have value : x.valueAt i σ p e = some .clean := by simp [MemberCtx.valueAt, independent]
    cases r <;> simp [MemberCtx.accumulatesCell, state, dest,
      Varied.constant_of_binary binary, value] at acc
  · split
    · rename_i kids
      simp [binaryRow?, kids] at binary
    · rw [row]; rfl

section OperandPath

open DescribeProof.Listed

/-- The syntax-size bound lets the enclosing expression use its own
fuel, independent of the fuel used for the atom. -/
private theorem own_bounded {a node : Tree} {k n : Nat}
    (seen : node ∈ ownNodes true k a) (fit : a.size ≤ n) :
    node ∈ ownNodes true n a := by
  induction k generalizing a n with
  | zero => simp [ownNodes] at seen
  | succ k ih =>
    cases n with
    | zero => exact (Nat.not_le_of_gt (DeliveryProof.size_pos a) fit).elim
    | succ n =>
      cases a with
      | leaf tok => simpa only [ownNodes] using seen
      | node prod kids =>
        obtain ⟨live, top | ⟨child, mem, nested, below⟩⟩ := mem_own.mp seen
        · exact mem_own.mpr ⟨live, .inl top⟩
        · change DeliveryProof.size (.node prod kids) ≤ n + 1 at fit
          rw [DeliveryProof.size_node] at fit
          have small : child.size ≤ n :=
            Nat.le_trans (DeliveryProof.size_le_sizeL mem) (Nat.le_of_succ_le_succ fit)
          exact mem_own.mpr ⟨live, .inr ⟨child, mem, nested, ih below small⟩⟩

def Below (node a : Tree) : Prop := ∃ k, node ∈ ownNodes true k a

theorem Below.up {node child parent : Tree} (seen : Below node child)
    (mem : child ∈ parent.kids) (live : erased true parent.prod = false)
    (ordinary : child.prod ≠ "stmt") (plain : parent.prod ≠ "if_stmt" ∧ parent.prod ≠ "value_if") :
    Below node parent := by
  obtain ⟨n, h⟩ := seen
  exact ⟨n + 1, own_kid mem live (by simp [nestedIn, ordinary, plain.1, plain.2]) h⟩

private theorem call_below {node a : Tree} {ck : List Tree} {label : Option String}
    (arg : (label, a) ∈ callArgs ck) (atom : a.prod = "atom") (seen : Below node a) :
    Below node (.node "call" ck) := by
  unfold callArgs at arg
  split at arg
  · next as found =>
    obtain ⟨b, mem, eq⟩ := List.mem_map.mp arg
    cases eq
    have list : Below node (.node "atom_list" as) :=
      seen.up (List.mem_filter.mp mem).1 (by simp only [Tree.prod]; decide) (by rw [atom]; decide) (by simp only [Tree.prod]; decide)
    exact list.up (List.mem_of_find?_eq_some found) (by simp only [Tree.prod]; decide) (by simp only [Tree.prod]; decide) (by simp only [Tree.prod]; decide)
  · next pr fs _ found =>
    have hit := List.find?_some (p := fun k : Tree => k.prod == "atom_list" || k.prod == "fieldinit_list") found
    have kind : pr = "atom_list" ∨ pr = "fieldinit_list" := by
      rcases Bool.or_eq_true_iff.mp hit with h | h
      · exact .inl (eq_of_beq h)
      · exact .inr (eq_of_beq h)
    obtain ⟨field, mem, got⟩ := List.mem_filterMap.mp arg
    obtain ⟨inside, tag⟩ := List.mem_filter.mp mem
    have name := eq_of_beq tag
    split at got
    · next n c b kids =>
      cases got
      have init : Below node field :=
        seen.up (by rw [kids]; simp) (by rw [name]; decide) (by rw [atom]; decide) (by rw [name]; decide)
      have list : Below node (.node pr fs) :=
        init.up inside (by rcases kind with rfl | rfl <;> simp only [Tree.prod] <;> decide) (by rw [name]; decide)
          (by rcases kind with rfl | rfl <;> simp only [Tree.prod] <;> decide)
      exact list.up (List.mem_of_find?_eq_some found) (by simp only [Tree.prod]; decide)
        (by rcases kind with rfl | rfl <;> simp only [Tree.prod] <;> decide) (by simp only [Tree.prod]; decide)
    · cases got
  · cases arg

private theorem binary_below {node a e : Tree} {z : String × Tree × Tree}
    (expr : e.prod = "expr") (binary : binaryRow? x.prm x.src e = some z)
    (side : a = z.2.1 ∨ a = z.2.2) (atom : a.prod = "atom") (seen : Below node a) :
    Below node e := by
  have up : ∀ {k : Tree}, k ∈ e.kids → k.prod ≠ "stmt" → Below node k → Below node e :=
    fun mem ordinary h => h.up mem (by rw [expr]; decide) ordinary (by rw [expr]; decide)
  unfold binaryRow? at binary
  split at binary
  · next l op r kids =>
    cases binary
    change a = l ∨ a = r at side
    rcases side with left | right
    · exact up (k := a) (by rw [kids, left]; exact List.mem_cons_self) (by rw [atom]; decide) seen
    · subst r
      have tail : Below node (.node "infix_tail" [op, a]) :=
        seen.up (by simp [Tree.kids]) (by simp only [Tree.prod]; decide) (by rw [atom]; decide) (by simp only [Tree.prod]; decide)
      exact up (k := .node "infix_tail" [op, a]) (by rw [kids]; simp) (by simp only [Tree.prod]; decide) tail
  · next row rest kids =>
    split at binary
    · next l r two =>
      cases binary
      have filtered : a ∈ rest.filter (·.prod == "atom") := by
        rw [two]
        simpa using side
      have mem := (List.mem_filter.mp filtered).1
      have args : Below node (.node "truth_apply" (row :: rest)) :=
        seen.up (List.mem_cons_of_mem _ mem) (by simp only [Tree.prod]; decide) (by rw [atom]; decide) (by simp only [Tree.prod]; decide)
      exact up (k := .node "truth_apply" (row :: rest)) (by rw [kids]; exact List.mem_cons_self) (by simp only [Tree.prod]; decide) args
    · cases binary
  · next ck kids =>
    split at binary
    · rename_i args _
      cases binary
      apply up (k := .node "call" ck) (by rw [kids]; exact List.mem_cons_self) (by simp only [Tree.prod]; decide)
      have mem : a ∈ (callArgs ck).map (·.2) := by rw [args]; simpa using side
      obtain ⟨⟨label, value⟩, got, eq⟩ := List.mem_map.mp mem
      change value = a at eq
      subst value
      exact call_below got atom seen
    · cases binary
  · cases binary

private theorem assigned_expr {r : SRoot} {e : Tree}
    (formed : DescribeProof.RootTypes.Each DescribeProof.RootTypes.Derived t)
    (dest : x.assigned? p t = some (r, e)) :
    e.prod = "expr" ∧ e.size ≤ (e.tokens.length + 1) * 128 := by
  have bound : ∀ u, DeliveryProof.Bnd u → u.size ≤ (u.tokens.length + 1) * 128 := by
    intro u h
    have rank := DeliveryProof.rk_le u
    unfold DeliveryProof.Bnd DeliveryProof.size at h
    omega
  unfold MemberCtx.assigned? at dest
  split at dest
  · obtain ⟨v, found, got⟩ := Option.bind_eq_some_iff.mp dest
    obtain ⟨root, _, eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    exact ⟨DescribeProof.RootTypes.found_prod found, bound _ (formed.self.bounded _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found))))⟩
  · rename_i rhs last
    have inner : DescribeProof.RootTypes.Each DescribeProof.RootTypes.Derived
        (.node "ordinary_let_rhs" [rhs, .leaf last]) :=
      formed.kid (by simp [Tree.kids])
    split at dest
    · split at dest
      · rename_i expr
        cases dest
        exact ⟨eq_of_beq expr, bound _ (inner.self.bounded _ List.mem_cons_self)⟩
      · cases dest
    · cases dest
  · cases dest

end OperandPath

/-- The same evaluated place is checked in the operand and in the
right side containing it. No step, overlap choice or row success is
required to exclude every listed cell. -/
theorem member_noncell {prm : RowParams} {src : Source} {s : SourceSite}
    (site : s ∈ sitesOf prm src) {f : SourceFn} (fn : src.fn? s.fn = some f)
    {m : SoloMember} (member : m ∈ s.solo) (pos : p ∈ m.positions f)
    (ctx : x = s.ctx prm src f m) (stmt : x.stmt? p = some t)
    {kids : List Tree} {node : Tree} {d : ResolvedPlace}
    (mem : Tree.node "atom" kids ∈ x.operandsAt p t)
    (atNode : node ∈ ownNodes true (((Tree.node "atom" kids).tokens.length + 1) * 128) (.node "atom" kids))
    (formed : DescribeProof.RootTypes.Each DescribeProof.RootTypes.Derived t)
    (place : node.prod = "place") (target : some d ∈ x.placesAt p node true) :
    x.cellOf d = none := by
  obtain ⟨i, σ, entry, r, e, over, z, bound, state, acc, dest, row, binary, side, independent⟩ :=
    operand_source mem
  cases cell : x.cellOf d with
  | none => rfl
  | some j =>
    by_cases same : j = i
    · subst j
      exact (excludes_cell independent atNode place target cell).elim
    have bindings : x.through = false := by rw [ctx]; rfl
    have lt : j < x.cells.length := by
      unfold MemberCtx.cellOf at cell
      rw [bindings] at cell
      split at cell
      · rename_i name _
        have h : x.cells.findIdx? (· == name) = some j := cell
        exact (List.findIdx?_eq_some_iff_getElem.mp h).1
      · cases cell
      · cases cell
    have proper := no_misuse site fn member pos ctx stmt bound
    have result := row_result state dest acc binary row
    obtain ⟨τ, _, clean⟩ := other_independent binary proper state dest result lt same
    obtain ⟨expr, fit⟩ := assigned_expr formed dest
    obtain ⟨_, seen⟩ := binary_below expr binary side rfl ⟨_, atNode⟩
    exact (binary_excludes binary clean (own_bounded seen fit) place target cell).elim

#print axioms member_noncell

/-- No name in the operand is one of a cell: the reference variable of a
place and the bindings of its offsets are none. -/
theorem member_named {prm : RowParams} {src : Source} {s : SourceSite}
    (site : s ∈ sitesOf prm src) {f : SourceFn} (fn : src.fn? s.fn = some f)
    {m : SoloMember} (member : m ∈ s.solo) (pos : p ∈ m.positions f)
    (ctx : x = s.ctx prm src f m) (stmt : x.stmt? p = some t)
    {kids : List Tree} {y : Tok} {r : String} {d : ResolvedPlace}
    (mem : Tree.node "atom" kids ∈ x.operandsAt p t)
    (atNode : Tree.node "pbase" [.leaf y] ∈
      ownNodes true (((Tree.node "atom" kids).tokens.length + 1) * 128) (.node "atom" kids))
    (formed : DescribeProof.RootTypes.Each DescribeProof.RootTypes.Derived t)
    (found : List.lookup y.text (scopeAt x.f p) = some r) (root : d.place.root = .binding r) :
    x.cellOf d = none := by
  obtain ⟨i, σ, entry, r', e, over, z, bound, state, acc, dest, row, binary, side, independent⟩ :=
    operand_source mem
  have bindings : x.through = false := by rw [ctx]; rfl
  cases cell : x.cellOf d with
  | none => rfl
  | some j =>
    have least : x.cells.findIdx? (· == r) = some j := by
      unfold MemberCtx.cellOf at cell
      rw [root, bindings] at cell
      exact cell
    obtain ⟨lt, is, _⟩ := List.findIdx?_eq_some_iff_getElem.mp least
    have at_ : x.cells[j]? = some r := by
      rw [List.getElem?_eq_getElem lt]
      exact congrArg some (eq_of_beq is)
    by_cases same : j = i
    · subst j
      exact (whole_named (fun _ _ shape => by simp at shape) independent bindings atNode found at_).elim
    have proper := no_misuse site fn member pos ctx stmt bound
    have result := row_result state dest acc binary row
    obtain ⟨τ, _, clean⟩ := other_independent binary proper state dest result lt same
    obtain ⟨expr, fit⟩ := assigned_expr formed dest
    obtain ⟨_, seen⟩ := binary_below expr binary side rfl ⟨_, atNode⟩
    refine (whole_named (fun ck name shape call => ?_) clean bindings (own_bounded seen fit) found at_).elim
    rw [shape] at binary
    simp [binaryRow?, Tree.kids, call] at binary

#print axioms member_named

/-- A body is read once per reference parameter. In that reading
there is only one cell to exclude. -/
theorem body_noncell {kids : List Tree} {node : Tree} {d : ResolvedPlace}
    {r : String} (one : x.cells = [r]) (refs : x.through = true)
    (mem : Tree.node "atom" kids ∈ x.operandsAt p t)
    (atNode : node ∈ ownNodes true (((Tree.node "atom" kids).tokens.length + 1) * 128) (.node "atom" kids))
    (place : node.prod = "place") (target : some d ∈ x.placesAt p node true) :
    x.cellOf d = none := by
  obtain ⟨i, σ, entry, bound, _, _, clean⟩ := independent_of_operand mem
  have excluded := excludes_cell clean atNode place target
  rw [one, List.length_singleton] at bound
  have zero : i = 0 := by omega
  subst i
  cases cell : x.cellOf d with
  | none => rfl
  | some j =>
    have lt : j < x.cells.length := by
      unfold MemberCtx.cellOf at cell
      rw [refs] at cell
      split at cell
      · cases cell
      · rename_i name _
        have h : x.cells.findIdx? (· == name) = some j := cell
        exact (List.findIdx?_eq_some_iff_getElem.mp h).1
      · cases cell
    rw [one, List.length_singleton] at lt
    have zero : j = 0 := by omega
    subst j
    exact (excluded cell).elim

#print axioms body_noncell

/-- Retelling leaves a non-cell access completely unchanged, including
its mode and ownership. This direction starts from the syntax tree. -/
theorem noncell_kept {u : FootAccess SitePlace} (stmt : x.stmt? p = some t)
    (listed : u ∈ x.plainAccesses p t) (plain : u.use.cell? = none) :
    u ∈ x.statementAccesses p := by
  unfold MemberCtx.statementAccesses
  rw [stmt]
  apply List.mem_append_left
  suffices kept : ∀ (ys : List MemberCtx.Accumulation) (xs : List (FootAccess SitePlace)),
      u ∈ xs → u ∈ ys.foldl (fun l y => l.map y.tell) xs from
    kept _ _ listed
  intro ys
  induction ys with
  | nil => exact fun _ h => h
  | cons y ys ih =>
    intro xs h
    apply ih
    refine List.mem_map.mpr ⟨u, h, ?_⟩
    rcases y.tell_cases u with same | cell
    · exact same
    · rw [plain] at cell
      contradiction

/-- Check the plain read against the original target. The physical
access remains the one returned by the operand evaluation. -/
theorem told_reads {R : PlaceReading SitePlace} {i : Nat} {m : Machine SourcePt}
    {own : Root → Prop} {accs : List Access} (stmt : x.stmt? p = some t)
    (reads : ∀ a ∈ accs, a.writes = false)
    (listed : ∀ a ∈ accs, ¬ own (m.standsFor a.place).root →
      (m.standsFor a.place).root.immutableB = false →
      ∃ d, x.access p .read d ∈ x.plainAccesses p t ∧ x.cellOf d = none ∧
        (x.access p .read d).own = false ∧
        ∃ z, R i (x.name p d) z ∧ z.covers (m.standsFor a.place) = true) :
    OperandTold x R i m own p accs := by
  intro a mem
  by_cases private_ : own (m.standsFor a.place).root
  · exact .inl private_
  right
  unfold ExternalAccess
  cases imm : (m.standsFor a.place).root.immutableB with
  | true => exact reads a mem
  | false =>
    obtain ⟨d, tree, clean, external, z, selected, covers⟩ := listed a mem private_ imm
    have plain : (x.access p .read d).use.cell? = none := by
      simp [MemberCtx.access, clean, Use.cell?]
    have loc : (x.access p .read d).place = some (x.name p d) := by
      simp [MemberCtx.access, clean]
    have read : (m.asCell a).writes = false := reads a mem
    exact ⟨_, noncell_kept stmt tree plain, plain, external, by simp [read],
      .inr (.inl ⟨_, z, loc, selected, covers⟩)⟩

end Listing

#print axioms literal
#print axioms named
#print axioms through
#print axioms independent_of_operand
#print axioms noncell_kept
#print axioms told_reads

end Kernel.IndependentOperand
