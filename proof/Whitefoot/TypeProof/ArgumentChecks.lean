module

public import Whitefoot.TypeProof.WrittenUses

/-! # Conditional composition of the FN-2 and FN-3 checks -/

@[expose] public section


namespace Kernel
namespace L3

/-- A recovered argument list consists of written items at one point.
An argument has no reference wrapper to remove. The concatenation keeps
the order and the width of every group, including empty groups. -/
theorem WrittenExpansions.list {sc : NameScope} (written : WrittenExpansions sc)
    (pt : Point) (s : Modules.Site) (ws : List Modules.TyW)
    (items : ∀ w ∈ ws, WrittenItem sc pt s w ∧ referentItems sc pt s w = [w]) :
    ∃ xs, Expands sc pt s ws xs := by
  induction ws with
  | nil => exact ⟨[], .nil ..⟩
  | cons w ws ih =>
    obtain ⟨item, body⟩ := items w (List.mem_cons_self ..)
    obtain ⟨xs, head, _⟩ := written pt s w item
    rw [body] at head
    obtain ⟨ys, tail⟩ := ih (fun y hy => items y (List.mem_cons_of_mem _ hy))
    exact ⟨xs ++ ys, .append _ _ _ _ _ _ _ head tail⟩

/-- The widths of earlier items fix the source token and the ordinal
within it, even if distinct items give equal results. -/
theorem Picks.unique {sc pt s tok ws j off w k off' w' k'}
    (p : Picks sc pt s tok ws j off w k) (p' : Picks sc pt s tok ws j off' w' k') :
    off = off' ∧ w = w' ∧ k = k' := by
  induction p generalizing off' w' k' with
  | first tok w ws xs j ex lt =>
    cases p' with
    | first => exact ⟨rfl, rfl, rfl⟩
    | later =>
      rename_i ey _
      rw [expands_functional ex ey] at lt
      omega
  | later tok w ws xs j off it k ex _ ih =>
    generalize eq : xs.length + j = n at p'
    cases p' with
    | first =>
      rename_i ey lt
      rw [expands_functional ex ey] at eq
      omega
    | later =>
      rename_i ey tail
      rw [expands_functional ex ey] at eq
      cases Nat.add_left_cancel eq
      exact ih tail

/-- Reading a bare type name with no group target ends the trace at
the selected token. -/
theorem SuppliesNominal.written_eq {out o s ws j tok q}
    (h : SuppliesNominal out o s ws j [])
    (pick : Picks o.sc o.pt s o.tok ws j tok [.name q 0] 0)
    (plain : groupTarget o.sc o.pt o.parent q = none) : out = o.atToken tok := by
  cases h with
  | written =>
    rename_i eq p
    rw [(pick.unique p).1]
    exact eq
  | binding | entry =>
    rename_i hop p _
    cases (pick.unique p).2.1
    cases plain.symm.trans hop.target
  | member => cases (pick.unique ‹Picks ..›).2.1

/-- An ordinal inside the application list cannot be supplied by an
entry or a different binding with the same expansion. -/
theorem SuppliesNominal.in_args {out o s ws j path tok q k r b src target args xs}
    (h : SuppliesNominal out o s ws j path)
    (pick : Picks o.sc o.pt s o.tok ws j tok [.name q 0] k)
    (bind : BindingHop (o.atToken tok) q r b src)
    (head : b.bindsTo = some (target, args))
    (read : Expands src none (b.sitesAt 0 0 b.site).argument args xs) (lt : k < xs.length) :
    SuppliesNominal out ⟨src, none, b.site, 0, 1⟩ (b.sitesAt 0 0 b.site).argument args k path := by
  cases h with
  | written =>
    rename_i plain _ p
    cases (pick.unique p).2.1
    cases plain.symm.trans bind.target
  | child =>
    rename_i role _ p
    cases (pick.unique p).2.1
    rcases role with ⟨q', eq, plain⟩ | ⟨q', k, a, _, eq⟩
    · injection eq with same _
      subst q'
      cases plain.symm.trans bind.target
    · cases eq
  | binding =>
    rename_i hd _ _ _ hop p supply
    obtain ⟨_, eq, rfl⟩ := pick.unique p
    cases eq
    cases bind.target.symm.trans hop.target
    cases bind.scope.symm.trans hop.scope
    cases head.symm.trans hd
    exact supply
  | entry =>
    rename_i hd _ ex _ hop p _
    obtain ⟨_, eq, index⟩ := pick.unique p
    cases eq
    cases bind.target.symm.trans hop.target
    cases bind.scope.symm.trans hop.scope
    cases head.symm.trans hd
    rw [expands_functional read ex] at lt
    omega
  | member => cases (pick.unique ‹Picks ..›).2.1

private theorem noChild {out o s items i path}
    (splitItems : takeItems 1 (List.length items) [] = some (items, []))
    (inner : SuppliesNominal out o s items i path) : False := by
  cases items with
  | nil => cases inner <;> cases ‹Picks ..›
  | cons => cases splitItems

/-- An unapplied member has no written children at the forwarding
site. Its entire child path belongs to the selected entry. -/
theorem SuppliesNominal.in_member {out o s ws j path tok q r b i src e}
    (h : SuppliesNominal out o s ws j path)
    (pick : Picks o.sc o.pt s o.tok ws j tok [.fnArg q 0] 0)
    (hop : MemberHop (o.atToken tok) q r b i src e) :
    SuppliesNominal out ⟨src, none, e.site, entryRoot b i, 0⟩ e.site [entryItem e] 0 path := by
  cases h with
  | written | binding | entry =>
    cases (pick.unique ‹Picks ..›).2.1
  | child =>
    rename_i splitItems _ inner p
    cases (pick.unique p).2.1
    exact False.elim (noChild splitItems inner)
  | member =>
    rename_i _ _ inner
    have other := ‹MemberHop ..›
    obtain ⟨rfl, eq, _⟩ := pick.unique ‹Picks ..›
    cases eq
    cases hop.target.symm.trans other.target
    cases hop.scope.symm.trans other.scope
    cases hop.entry.symm.trans other.entry
    exact inner

/-- A function with its own arguments must enter those arguments
at the selected token, even if another entry supplies the same value. -/
theorem SuppliesNominal.in_function {out o s ws j tok q n rest items i path}
    (h : SuppliesNominal out o s ws j (i :: path))
    (pick : Picks o.sc o.pt s o.tok ws j tok (.fnArg q n :: rest) 0)
    (pos : n ≠ 0)
    (read : takeItems (rest.length + 1) n rest = some (items, [])) :
    SuppliesNominal out (o.atToken (tok + 1)) s items i path := by
  cases h with
  | binding | entry => cases (pick.unique ‹Picks ..›).2.1
  | member =>
    have eq := (pick.unique ‹Picks ..›).2.1
    cases eq
    contradiction
  | child =>
    rename_i splitItems role p inner
    obtain ⟨rfl, eq, _⟩ := pick.unique p
    cases eq
    rcases role with ⟨_, eq, _⟩ | ⟨_, _, _, len, eq⟩
    · cases eq
    · cases eq
      rw [len, Nat.zero_add] at splitItems
      cases splitItems.symm.trans read
      exact inner

theorem applicationChecks_of {sc : NameScope}
    (reports : ApplicationReports sc)
    (expand : ArgumentsPass sc.pr sc.l3 sc.p → CompleteRecords sc.p → ExpansionWitnesses sc)
    (kinds : ArgumentsPass sc.pr sc.l3 sc.p → KindChecks sc) : ApplicationChecks sc := by
  refine ⟨reports, kinds, ?_⟩
  intro args records
  have lists := expand args records
  have checks := kinds args
  refine ⟨lists.written, ?_, ?_⟩
  · intro q items binding
    obtain ⟨dst, xs, read⟩ := lists.binding q items binding
    exact ⟨dst, xs, read, checks.binding q items binding dst xs read⟩
  · intro c mem
    obtain ⟨id, xs, read⟩ := lists.initializer c mem
    exact ⟨id, xs, read, checks.initializer c mem id xs read⟩

end L3

theorem expandedArguments_of (cycles : BindingCycleChecks) (reports : ApplicationReportChecks)
    (expand : ArgumentExpansionExists) (kinds : ArgumentKindsAndScope)
    (numbering : ArgumentNumbering) (origins : ParameterOrigins)
    (subst : ArgumentSubstitution) (arity : InstantiationArity) (encoding : ArgumentEncoding) :
    ExpandedArguments := by
  refine ⟨?_, numbering, origins, subst, arity, encoding⟩
  intro pr l3 p m hm clean
  refine ⟨cycles pr l3 p m hm clean, ?_⟩
  intro file d mem
  exact L3.applicationChecks_of (reports pr l3 p m hm clean file d mem)
    (expand pr l3 p m hm clean file d mem) (kinds pr l3 p m hm clean file d mem)

end Kernel
