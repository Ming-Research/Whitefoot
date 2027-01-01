module

public import Whitefoot.GuardProgress
public import Whitefoot.PlaceAccesses
public import Whitefoot.IndependentOperand

/-!
# The reads of an accumulating statement's operand (PAR-1, PAR-4)

`OperandTold` asks that each access which evaluates the operand beside a cell's
value is told by an entry of the statement that is of no cell. `operand_reads`
gives the accesses of a successful evaluation of an operand that reads a place:
they are reads, and each is of a place that an entry of the statement selects
(`Reads`), where the entry is of no cell. What an entry selects where the launch reads its offsets is for the
site's reading to say.
-/

@[expose] public section


namespace Kernel.PlaceWalk

open IndependentOperand (finish operand_source operand_resolved)
open CallProof (passesThrough evaluatedChildren Evaluated)

/-! ## From the run of an operand to its reads -/

section Run

variable {c : SiteCode} {q : SourcePt} {act : ActId} {pi : PosInfo} {atom : Tree} {st : Strand SourcePt}
  {s out : Store} {events : List RowEvent} {ctl : Control Held}

/-- What the strand finds at a place that the source's row of an operand names. -/
def seenBy (st : Strand SourcePt) (s : Store) (q : SourcePt) (act : ActId) (p : Place) : Option Held :=
  s.get? (st.reached (IndependentOperand.home q act p))

theorem operand_goes
    (ran : execRow st.reach (c.operandRow q act pi atom) s [] = .ok out events ctl) :
    Goes (seenBy st s q act) (withAtom c.marking.base.params c.base.source act pi.scope pi.fuel atom finish) := by
  have go := goes_of_ok ran
  revert go
  unfold SiteCode.operandRow
  delta seenBy IndependentOperand.home
  cases q.caller with
  | none => exact id
  | some caller =>
    cases caller with
    | member w => exact goes_operand (get := through st.reach s)
    | _ => exact id

theorem operand_seen {ps : List Place} {v : Held}
    (seen : Seen (seenBy st s q act)
      (withAtom c.marking.base.params c.base.source act pi.scope pi.fuel atom finish) ps (finish v)) :
    Seen (through st.reach s) (c.operandRow q act pi atom) (ps.map (IndependentOperand.home q act)) (finish v) := by
  have same : ∀ {row : Row Held}, Seen (through st.reach s) row ps (finish v) →
      Seen (through st.reach s) row (ps.map fun p => p) (finish v) := by
    intro row h
    rw [List.map_id']
    exact h
  revert seen
  unfold SiteCode.operandRow
  delta seenBy IndependentOperand.home
  cases q.caller with
  | none => exact same
  | some caller =>
    cases caller with
    | member w => exact Seen.operand (get := through st.reach s)
    | _ => exact same

/-- The evaluation makes the reads its row passes and nothing else. -/
theorem operand_events {ps : List Place} {v : Held}
    (ran : execRow st.reach (c.operandRow q act pi atom) s [] = .ok out events ctl)
    (seen : Seen (seenBy st s q act)
      (withAtom c.marking.base.params c.base.source act pi.scope pi.fuel atom finish) ps (finish v)) :
    out = s ∧ RowEvent.accesses events = ps.map (IndependentOperand.readAt st q act) ∧ ctl = .goto v := by
  have last := (operand_seen seen).exec ran
  rw [finish, execRow] at last
  cases last
  refine ⟨rfl, ?_, rfl⟩
  rw [List.nil_append]
  clear ran seen
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons (IndependentOperand.readAt st q act p)) ih

end Run

/-! ## The operand within its statement -/

section Listing

variable {x : MemberCtx} {p : SPos} {t a : Tree}

theorem evaluated_kid {prod : String} {kids : List Tree} {k : Tree} {n : Nat} (passes : passesThrough prod = true)
    (mem : k ∈ kids) (same : isNested prod k = false) (below : Evaluated x p a n k) :
    Evaluated x p a (n + 1) (.node prod kids) := by
  refine .child ?_ same below
  unfold evaluatedChildren
  rw [passes]
  exact mem

theorem atom_ordinary (atom : a.prod = "atom") (prod : String) : isNested prod a = false := by
  unfold isNested
  rw [atom]
  simp

theorem argument_evaluated {ck : List Tree} {label : Option String} (arg : (label, a) ∈ callArgs ck)
    (atom : a.prod = "atom") : ∃ l ∈ ck, isNested "call" l = false ∧ ∃ n ≤ 2, Evaluated x p a n l := by
  unfold callArgs at arg
  split at arg
  · next as found =>
    obtain ⟨b, mem, eq⟩ := List.mem_map.mp arg
    cases eq
    exact ⟨_, List.mem_of_find?_eq_some found, rfl, 1, by omega,
      evaluated_kid (by decide +kernel) (List.mem_filter.mp mem).1 (atom_ordinary atom _) .here⟩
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
      cases field with
      | leaf => cases kids
      | node prod fk =>
        cases (name : prod = "fieldinit")
        cases (kids : fk = _)
        have init : Evaluated x p a 1 (.node "fieldinit" [.leaf n, c, a]) :=
          evaluated_kid (by decide +kernel) (by simp) (atom_ordinary atom _) .here
        refine ⟨_, List.mem_of_find?_eq_some found, ?_, 2, by omega, ?_⟩
        · rcases kind with rfl | rfl <;> rfl
        · rcases kind with rfl | rfl
          · exact evaluated_kid (by decide +kernel) inside rfl init
          · exact evaluated_kid (by decide +kernel) inside rfl init
    · cases got
  · cases arg

/-- Both operands of a binary row are evaluated within its expression. -/
theorem binary_evaluated {e : Tree} {z : String × Tree × Tree} (expr : e.prod = "expr")
    (binary : binaryRow? x.prm x.src e = some z) (side : a = z.2.1 ∨ a = z.2.2) (atom : a.prod = "atom") :
    ∃ n ≤ 4, Evaluated x p a n e := by
  cases e with
  | leaf => simp [binaryRow?, Tree.kids] at binary
  | node prod ks =>
    cases (expr : prod = "expr")
    have passes : passesThrough "expr" = true := by decide +kernel
    unfold binaryRow? at binary
    split at binary
    · next l op r kids =>
      cases binary
      change a = l ∨ a = r at side
      cases (kids : ks = _)
      rcases side with rfl | rfl
      · exact ⟨1, by omega, evaluated_kid passes List.mem_cons_self (atom_ordinary atom _) .here⟩
      · have tail : Evaluated x p a 1 (.node "infix_tail" [op, a]) :=
          evaluated_kid (by decide +kernel) (by simp) (atom_ordinary atom _) .here
        exact ⟨2, by omega, evaluated_kid passes (by simp) rfl tail⟩
    · next row rest kids =>
      cases (kids : ks = _)
      split at binary
      · next l r two =>
        cases binary
        have mem : a ∈ rest := (List.mem_filter.mp (by rw [two]; simpa using side)).1
        have args : Evaluated x p a 1 (.node "truth_apply" (row :: rest)) :=
          evaluated_kid (by decide +kernel) (List.mem_cons_of_mem _ mem) (atom_ordinary atom _) .here
        exact ⟨2, by omega, evaluated_kid passes List.mem_cons_self rfl args⟩
      · cases binary
    · next ck kids =>
      cases (kids : ks = _)
      split at binary
      · rename_i callee args _
        cases binary
        have mem : a ∈ (callArgs ck).map (·.2) := by rw [args]; simpa using side
        obtain ⟨⟨label, value⟩, got, eq⟩ := List.mem_map.mp mem
        change value = a at eq
        subst value
        obtain ⟨l, inside, same, n, le, below⟩ := argument_evaluated (x := x) (p := p) got atom
        have call : Evaluated x p a (n + 1) (.node "call" ck) := by
          refine .child ?_ same below
          unfold evaluatedChildren
          simp only [show passesThrough "call" = false from by decide +kernel,
            show ("call" == "ordinary_let_rhs") = false from rfl, show ("call" == "set_stmt") = false from rfl,
            beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, callee]
          exact inside
        exact ⟨n + 2, by omega, evaluated_kid passes List.mem_cons_self rfl call⟩
      · cases binary
    · cases binary

/-- The expression that a statement assigns is evaluated within it. -/
theorem assigned_evaluated {r : SRoot} {e : Tree} {n : Nat} (dest : x.assigned? p t = some (r, e))
    (below : Evaluated x p a n e) : e.prod = "expr" ∧ ∃ m ≤ n + 2, Evaluated x p a m t := by
  have plain : ∀ {prod : String}, e.prod = "expr" → (prod == "if_stmt" || prod == "value_if") = false →
      isNested prod e = false := by
    intro prod expr no
    unfold isNested
    rw [expr, no]
    rfl
  unfold MemberCtx.assigned? at dest
  split at dest
  · rename_i o target rest
    obtain ⟨v, found, got⟩ := Option.bind_eq_some_iff.mp dest
    obtain ⟨root, _, eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    have expr : e.prod = "expr" := DescribeProof.RootTypes.found_prod found
    refine ⟨expr, n + 1, by omega, .child ?_ (plain expr rfl) below⟩
    unfold evaluatedChildren
    simp only [show passesThrough "set_stmt" = false from by decide +kernel,
      show ("set_stmt" == "ordinary_let_rhs") = false from rfl, beq_self_eq_true, Bool.false_eq_true, ite_false,
      ite_true]
    exact List.mem_of_find?_eq_some found
  · rename_i rhs last
    split at dest
    · split at dest
      · rename_i expr
        cases dest
        have expr := eq_of_beq expr
        have inner : Evaluated x p a (n + 1) (.node "ordinary_let_rhs" [e, .leaf last]) := by
          refine .child ?_ (plain expr rfl) below
          unfold evaluatedChildren
          simp only [show passesThrough "ordinary_let_rhs" = false from by decide +kernel, beq_self_eq_true,
            Bool.false_eq_true, ite_false, ite_true]
          exact List.mem_cons_self
        exact ⟨expr, n + 2, by omega, evaluated_kid (by decide +kernel) (by simp) rfl inner⟩
      · cases dest
    · cases dest
  · cases dest

/-- What the operand of an accumulating statement adds to the footprint is
among the statement's accesses. -/
theorem operand_listed (mem : a ∈ x.operandsAt p t) (atom : a.prod = "atom") (expr : ∀ r e, x.assigned? p t = some (r, e) →
      e.prod = "expr") :
    ∃ n, ∀ u ∈ x.treeAccesses p (n + 4) true a, u ∈ x.plainAccesses p t := by
  obtain ⟨_, _, _, r, e, _, _, _, _, _, dest, _, binary, side, _⟩ := operand_source mem
  obtain ⟨n, le, inner⟩ := binary_evaluated (x := x) (p := p) (expr r e dest) binary side atom
  obtain ⟨_, m, le', path⟩ := assigned_evaluated dest inner
  refine ⟨(t.tokens.length + 1) * 128 - m - 4, fun u listed => ?_⟩
  have all := path.mem listed
  unfold MemberCtx.plainAccesses
  rwa [show (t.tokens.length + 1) * 128 - m - 4 + 4 + m = (t.tokens.length + 1) * 128 by omega] at all

end Listing

/-! ## The reads of the operand, each by an entry of no cell -/

/-- The place `d` is what the resolved place `r` of the statement stands for
where the row reads it: a binding, or the place it selects. -/
inductive Reads (get : Place → Option Held) (x : MemberCtx) (p : SPos) (act : ActId)
    (now : String → Option TargetPlace) (t : Tree) (d : Place) : ResolvedPlace → Prop
  | binding (r : String) (found : ∃ y, List.lookup y (scopeAt x.f p) = some r) (is : d = Place.binding act r) :
      Reads get x p act now t d (whole x.toFnReads r)
  | selected (target : Option TargetPlace) (r : ResolvedPlace)
      (at_ : ∀ b, through? x.f p t = some b → target = now b) (read : x.readFrom p t target true = some r)
      (selected : Nonempty (Selected get x.toFnReads p act t target r d)) : Reads get x p act now t d r

section Operand

variable {c : SiteCode} {q : SourcePt} {act : ActId} {pi : PosInfo} {st : Strand SourcePt}
  {s out : Store} {events : List RowEvent} {ctl : Control Held} {x : MemberCtx} {t : Tree} {ks : List Tree}
  {now : String → Option TargetPlace}

/-- **The accesses of a place operand.** `names` and `places` are what
`member_named` and `member_noncell` give of a member's statement. -/
theorem operand_reads (mem : Tree.node "atom" [.node "place" ks] ∈ x.operandsAt q.pos t)
    (expr : ∀ r e, x.assigned? q.pos t = some (r, e) → e.prod = "expr")
    (names : ∀ (y : Tok) (r : String) (d : ResolvedPlace), Based 7 (.node "atom" [.node "place" ks]) y →
      List.lookup y.text (scopeAt x.f q.pos) = some r → d.place.root = .binding r → x.cellOf d = none)
    (places : ∀ d, some d ∈ x.placesAt q.pos (.node "place" ks) true → x.cellOf d = none)
    (prm : x.prm = c.base.params) (src : x.src = c.base.source) (scope : pi.scope = scopeAt x.f q.pos)
    (plain : measured? x.prm x.src (.node "place" ks) = none) (written : Written (.node "place" ks))
    (agree : PlaceAgrees x.toFnReads q.pos (.node "place" ks))
    (among : ∀ b, through? x.f q.pos (.node "place" ks) = some b → now b ∈ x.targetsAt (q.pos, 0) b)
    (unkeyed : ∀ y b es keys, through? x.f q.pos (.node "place" ks) = some y →
      seenBy st s q act (Place.binding act y) = some (.range b es keys) → b.keyed = false)
    (ran : execRow st.reach (c.operandRow q act pi (.node "atom" [.node "place" ks])) s [] = .ok out events ctl) :
    ∃ ds : List Place, RowEvent.accesses events = ds.map (IndependentOperand.readAt st q act) ∧
      ∀ d ∈ ds, ∃ r, x.access q.pos .read r ∈ x.plainAccesses q.pos t ∧ x.cellOf r = none ∧
        Reads (seenBy st s q act) x q.pos act now (.node "place" ks) d r := by
  obtain ⟨n, listed⟩ := operand_listed mem rfl expr
  have node : Tree.node "place" ks ∈
      ownNodes true (((Tree.node "atom" [.node "place" ks]).tokens.length + 1) * 128)
        (.node "atom" [.node "place" ks]) :=
    DescribeProof.Listed.own_near (n := 2)
      (DescribeProof.Listed.own_kid List.mem_cons_self rfl rfl (DescribeProof.Listed.own_self rfl)) (by omega)
  have go := operand_goes ran
  have marks := (RowProgress.marked (Q := Held) c act pi.scope pi.fuel).1
  rw [marks, ← prm, ← src, scope] at go
  rcases operand_told (entry := true) (n := n) plain written agree among unkeyed go with
    no | ⟨h, ps, seen, _, told⟩
  · exact (operand_resolved mem node rfl no).elim
  rw [prm, src, ← scope, ← marks] at seen
  refine ⟨ps, (operand_events ran seen).2.1, fun d from_ => ?_⟩
  cases told d from_ with
  | binding r y found named entry is => exact ⟨_, listed _ entry, names y r _ named found rfl, .binding r ⟨_, found⟩ is⟩
  | selected target r candidate at_ read selected entry =>
    exact ⟨r, listed _ entry, places r candidate, .selected target r at_ read selected⟩

/-- **The operand is told**, where what each entry stands for covers the place
the row read through it. -/
theorem operand_covered {R : PlaceReading SitePlace} {i : Nat} {m : Machine SourcePt} {own : Root → Prop}
    (stmt : x.stmt? q.pos = some t)
    (reads : ∃ ds : List Place, RowEvent.accesses events = ds.map (IndependentOperand.readAt st q act) ∧
      ∀ d ∈ ds, ∃ r, x.access q.pos .read r ∈ x.plainAccesses q.pos t ∧ x.cellOf r = none ∧
        Reads (seenBy st s q act) x q.pos act now (.node "place" ks) d r)
    (covers : ∀ d r, x.access q.pos .read r ∈ x.plainAccesses q.pos t → x.cellOf r = none →
      Reads (seenBy st s q act) x q.pos act now (.node "place" ks) d r →
      let a := m.standsFor (IndependentOperand.readAt st q act d).place
      ¬ own a.root → a.root.immutableB = false →
      (x.access q.pos .read r).own = false ∧ ∃ z, R i (x.name q.pos r) z ∧ z.covers a = true) :
    OperandTold x R i m own q.pos (RowEvent.accesses events) := by
  obtain ⟨ds, eq, each⟩ := reads
  rw [eq]
  refine IndependentOperand.told_reads stmt ?_ ?_
  · intro a mem
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
    rfl
  · intro a mem outside writable
    obtain ⟨d, from_, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, listed, clean, told⟩ := each d from_
    obtain ⟨external, z, stands, over⟩ := covers d r listed clean told outside writable
    exact ⟨r, listed, clean, external, z, stands, over⟩

end Operand

#print axioms operand_events
#print axioms operand_listed
#print axioms operand_reads
#print axioms operand_covered

end Kernel.PlaceWalk
