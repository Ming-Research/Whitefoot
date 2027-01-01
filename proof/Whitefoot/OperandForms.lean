module

public import Whitefoot.OperandReads

/-!
# The operand of a source's accumulating statement (GRAM-5, PAR-4)

`operand_reads` takes what the grammar and the reading of a member give of the
operand as premises. Here they are derived: a derived place has the form its
walk asks (`written_of_derived`), and the statement is one of a member of a site
of the source (`ctx_site`). `member_operand_reads` is the result for such a
statement. What is left concerns the reading of types (`PlaceAgrees`), the
reference that the place goes through, and that the operand ends in no measure.
-/

@[expose] public section


namespace Kernel.PlaceWalk

open DeliveryProof (Desc)
open DescribeProof.RootTypes (Each)
open DescribeProof.RootTypes renaming Derived → GrammarTree
open IndependentOperand (operand_source assigned_expr binary_below member_noncell member_named)

/-! ## The form of a derived place -/

/-- What a suffix writes between brackets first is an atom. -/
theorem suffix_atom {ks more : List Tree} {o : Tok} {a : Tree} (derived : GrammarTree (.node "psuffix" ks))
    (kids : ks = .leaf o :: a :: more) (long : more.length = 1 ∨ hasNode more "range_tail" = true) :
    a.prod = "atom" := by
  obtain ⟨p, made, shape⟩ := derived
  have rhs : p.rhs = .alt [.seq [.k ".", .term .ident], .seq [.k ".", .term .typeid, .k ".", .term .ident],
      .seq [.k "[", .r "atom", .opt (.r "range_tail"), .k "]"], .k "^"] :=
    DeliveryProof.rhs_of (n := "psuffix") (by decide +kernel) made
  rw [rhs] at shape
  have leaf : ∀ {x : Terminal} {l : List Tree}, Shapes (.term x) l → ∃ t, l = [.leaf t] :=
    fun h => by cases h with | term _ => exact ⟨_, rfl⟩
  have cons : ∀ {x : Ebnf} {xs : List Ebnf} {l : List Tree}, Shapes (.seq (x :: xs)) l →
      ∃ a b, l = a ++ b ∧ Shapes x a ∧ Shapes (.seq xs) b :=
    fun h => by cases h with | seqCons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  have nil : ∀ {l : List Tree}, Shapes (.seq []) l → l = [] := fun h => by cases h; rfl
  cases shape with
  | alt mem shape =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · obtain ⟨_, _, rfl, h1, h⟩ := cons shape
      obtain ⟨_, _, rfl, h2, h⟩ := cons h
      cases nil h
      obtain ⟨_, rfl⟩ := leaf h1
      obtain ⟨_, rfl⟩ := leaf h2
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at kids
      obtain ⟨_, _, rfl⟩ := kids
      simp [hasNode] at long
    · obtain ⟨_, _, rfl, h1, h⟩ := cons shape
      obtain ⟨_, _, rfl, h2, h⟩ := cons h
      obtain ⟨_, _, rfl, h3, h⟩ := cons h
      obtain ⟨_, _, rfl, h4, h⟩ := cons h
      cases nil h
      obtain ⟨_, rfl⟩ := leaf h1
      obtain ⟨_, rfl⟩ := leaf h2
      obtain ⟨_, rfl⟩ := leaf h3
      obtain ⟨_, rfl⟩ := leaf h4
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at kids
      obtain ⟨_, _, rfl⟩ := kids
      simp [hasNode, Tree.prod] at long
    · obtain ⟨_, _, rfl, h1, h⟩ := cons shape
      obtain ⟨_, _, rfl, h2, h⟩ := cons h
      obtain ⟨_, rfl⟩ := leaf h1
      cases h2 with
      | ref _ _ =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at kids
        obtain ⟨_, rfl, _⟩ := kids
        rfl
    · obtain ⟨_, rfl⟩ := leaf shape
      cases kids

theorem tail_atom {b hi : Tree} (derived : GrammarTree (.node "range_tail" [b, hi])) : hi.prod = "atom" := by
  obtain ⟨p, made, shape⟩ := derived
  have rhs : p.rhs = .seq [.k "..", .r "atom"] := DeliveryProof.rhs_of (n := "range_tail") (by decide +kernel) made
  rw [rhs] at shape
  generalize eq : [b, hi] = ks at shape
  cases shape with
  | seqCons one more =>
    cases one with
    | term _ =>
      cases more with
      | seqCons two none_ =>
        cases none_
        cases two with
        | ref _ _ =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at eq
          rw [eq.2]
          rfl

/-- A place the grammar derives has the form its walk asks. -/
theorem written_of_derived {ks : List Tree} (formed : Each GrammarTree (.node "place" ks)) :
    Written (.node "place" ks) := by
  intro s mem
  obtain ⟨p, made, shape⟩ := formed.self
  have suffix : s.prod = "psuffix" := DescribeProof.RootTypes.place_steps made shape s mem
  have below : Each GrammarTree s := formed.kid (List.mem_of_mem_drop mem)
  refine ⟨suffix, fun a offset => ?_⟩
  cases s with
  | leaf t =>
    have no : ("" : String) = "psuffix" := suffix
    exact absurd no (by decide +kernel)
  | node prod sk =>
    cases (suffix : prod = "psuffix")
    cases offset with
    | index kids => exact suffix_atom below.self (kids : sk = _) (.inl rfl)
    | low ends =>
      obtain ⟨_, _, kids, tail⟩ := range_kids ends
      exact suffix_atom below.self (kids : sk = _) (.inr tail)
    | high ends =>
      unfold rangeEnds? at ends
      split at ends
      · rename_i o lo rest kids
        split at ends
        · rename_i pr b top found
          cases ends
          have named : pr = "range_tail" := eq_of_beq (by have is := List.find?_some found; exact is)
          subst named
          have inner : Each GrammarTree (.node "range_tail" [b, a]) :=
            below.kid (by
              rw [kids]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found)))
          exact tail_atom inner.self
        · cases ends
      · cases ends

/-! ## The operand is a tree of its statement -/

theorem assigned_desc {x : MemberCtx} {p : SPos} {t e : Tree} {r : SRoot} (dest : x.assigned? p t = some (r, e)) :
    Desc e t := by
  unfold MemberCtx.assigned? at dest
  split at dest
  · obtain ⟨v, found, got⟩ := Option.bind_eq_some_iff.mp dest
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    exact .kid (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found))) (.refl _)
  · split at dest
    · split at dest
      · cases dest
        exact .kid (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (.kid List.mem_cons_self (.refl _))
      · cases dest
    · cases dest
  · cases dest

theorem operand_desc {x : MemberCtx} {p : SPos} {t : Tree} {ks : List Tree} (mem : Tree.node "atom" ks ∈ x.operandsAt p t)
    (formed : Each GrammarTree t) : Desc (.node "atom" ks) t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, dest, _, binary, side, _⟩ := operand_source mem
  obtain ⟨_, below⟩ := binary_below (assigned_expr formed dest).1 binary side rfl
    ⟨1, DescribeProof.Listed.own_self rfl⟩
  exact (DescribeProof.RootTypes.own_desc below).trans (assigned_desc dest)

/-! ## The member whose statement it is -/

/-- The reading of a member is that of a member of a site of the code. -/
theorem ctx_site {c : SiteCode} {fn : String} {region : SPos} {x : MemberCtx} (read : c.memberCtx? fn region = some x) :
    ∃ s ∈ c.sites, ∃ f, c.base.source.fn? s.fn = some f ∧ s.fn = fn ∧ ∃ m ∈ s.solo, m.region = region ∧
      x = s.ctx c.base.params c.base.source f m := by
  unfold SiteCode.memberCtx? at read
  obtain ⟨f, found, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨s, mem, read⟩ := List.exists_of_findSome?_eq_some read
  split at read
  · rename_i same
    have same := eq_of_beq same
    obtain ⟨m, hit, eq⟩ := Option.map_eq_some_iff.mp read
    exact ⟨s, mem, f, by rw [same]; exact found, same, m, List.mem_of_find?_eq_some hit,
      by simpa using List.find?_some hit, eq.symm⟩
  · cases read

section Member

variable {base : SourceCodeK} {q : SourcePt} {act : ActId} {pi : PosInfo} {st : Strand SourcePt} {s out : Store}
  {events : List RowEvent} {ctl : Control Held} {x : MemberCtx} {t : Tree} {ks : List Tree}
  {now : String → Option TargetPlace} {σ : SourceSite} {f : SourceFn} {m : SoloMember}

/-- **The reads of a place operand of a member's statement.** -/
theorem member_operand_reads (site : σ ∈ (siteCodeOf base).sites) (fn : base.source.fn? σ.fn = some f)
    (member : m ∈ σ.solo) (pos : q.pos ∈ m.positions f) (ctx : x = σ.ctx base.params base.source f m)
    (stmt : x.stmt? q.pos = some t) (formed : Each GrammarTree t) (info : posInfo x.f q.pos = some pi)
    (mem : Tree.node "atom" [.node "place" ks] ∈ x.operandsAt q.pos t)
    (plain : measured? x.prm x.src (.node "place" ks) = none)
    (agree : PlaceAgrees x.toFnReads q.pos (.node "place" ks))
    (among : ∀ b, through? x.f q.pos (.node "place" ks) = some b → now b ∈ x.targetsAt (q.pos, 0) b)
    (unkeyed : ∀ y b es keys, through? x.f q.pos (.node "place" ks) = some y →
      seenBy st s q act (Place.binding act y) = some (.range b es keys) → b.keyed = false)
    (ran : execRow st.reach ((siteCodeOf base).operandRow q act pi (.node "atom" [.node "place" ks])) s [] =
      .ok out events ctl) :
    ∃ ds : List Place, RowEvent.accesses events = ds.map (IndependentOperand.readAt st q act) ∧
      ∀ d ∈ ds, ∃ r, x.access q.pos .read r ∈ x.plainAccesses q.pos t ∧ x.cellOf r = none ∧
        Reads (seenBy st s q act) x q.pos act now (.node "place" ks) d r := by
  have whole : Each GrammarTree (.node "place" ks) :=
    (formed.below (operand_desc mem formed)).kid List.mem_cons_self
  have node : Tree.node "place" ks ∈
      ownNodes true (((Tree.node "atom" [.node "place" ks]).tokens.length + 1) * 128)
        (.node "atom" [.node "place" ks]) :=
    DescribeProof.Listed.own_near (n := 2)
      (DescribeProof.Listed.own_kid List.mem_cons_self rfl rfl (DescribeProof.Listed.own_self rfl)) (by omega)
  refine operand_reads mem (fun r e dest => (assigned_expr formed dest).1) ?_ ?_ ?_ ?_ ?_ plain
    (written_of_derived whole) agree among unkeyed ran
  · intro y r d named found root
    exact member_named site fn member pos ctx stmt mem
      (named.more (m := ((Tree.node "atom" [.node "place" ks]).tokens.length + 1) * 128) (by omega)) formed found root
  · exact fun d target => member_noncell site fn member pos ctx stmt mem node formed rfl target
  · rw [ctx]
    rfl
  · rw [ctx]
    rfl
  · unfold posInfo at info
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp info
    rfl

end Member

#print axioms written_of_derived
#print axioms ctx_site
#print axioms member_operand_reads

end Kernel.PlaceWalk
