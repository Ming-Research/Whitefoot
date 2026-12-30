import Whitefoot.SiteStates

/-! # Lookups in a member's rewritten transfer table [PAR-1, PAR-2]

The backwards pass marks the inputs of each needed transfer. Keep
agreement only on those inputs as the two forward walks proceed. -/

namespace Kernel.SoloTable

variable {src : Source} (c : SrcCode (siteStateSetting src))
    (derives : SiteState src → Obligation → Bool)

theorem transfer_eq {left right : SPt → Option (SiteState src)}
    {edge : Into (siteStateSetting src) SPt}
    (same : ∀ p ∈ edge.deps, left p = right p) :
    siteTransfer derives left edge = siteTransfer derives right edge := by
  cases edge with
  | entry => rfl
  | step p _ | header p _ _ | continuation p _ _ _ | invariant p _ _ _ =>
    simp only [siteTransfer, same p List.mem_cons_self]
  | join j fork inputs =>
    have walk : ∀ xs : List (SPt × List (Act (siteStateSetting src))),
        (∀ x ∈ xs, left x.1 = right x.1) →
        xs.mapM (fun (p, acts) => (left p).map fun st => siteActs st acts) =
        xs.mapM (fun (p, acts) => (right p).map fun st => siteActs st acts) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro each
        simp only [List.mapM_cons, each x List.mem_cons_self,
          ih fun y h => each y (List.mem_cons_of_mem _ h)]
    have arms := walk inputs fun x h => same x.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
    simp only [siteTransfer, same fork List.mem_cons_self, arms]

private abbrev Table (src : Source) := List (SPt × SiteState src)

private def add (acc : Table src) (p : SPt) : Table src :=
  match siteTransfer derives (fun q => acc.lookup q) (SymCode.into c p) with
  | some st => (p, st) :: acc
  | none => acc

private def mark (seen : List SPt) (p : SPt) :=
  if seen.contains p then (SymCode.into c p).deps ++ seen else seen

private theorem keeps (seen : List SPt) (p : SPt) {d : SPt} (mem : d ∈ seen) :
    d ∈ mark c seen p := by
  unfold mark
  split
  · exact List.mem_append_right _ mem
  · exact mem

private theorem add_eq (p : SPt) (seen : List SPt) (acc small : Table src)
    (filter : SPt → Bool) (included : ∀ d ∈ mark c seen p, filter d = true)
    (agree : ∀ d ∈ mark c seen p, acc.lookup d = small.lookup d) :
    ∀ d ∈ seen, (add c derives acc p).lookup d =
      (if filter p then add c derives small p else small).lookup d := by
  intro d mem
  have prev := agree d (keeps c seen p mem)
  by_cases eq : d = p
  · subst d
    have used := List.contains_iff_mem.mpr mem
    have take := included p (keeps c seen p mem)
    have deps : ∀ q ∈ (SymCode.into c p).deps, acc.lookup q = small.lookup q := by
      intro q h
      apply agree
      simp only [mark, used, ↓reduceIte]
      exact List.mem_append_left _ h
    rw [ite_eq_left take]
    unfold add
    rw [transfer_eq derives (left := fun q => acc.lookup q) (right := fun q => small.lookup q)
      (edge := SymCode.into c p) deps]
    split <;> simp [List.lookup, prev]
  · have skip (t : Table src) : (add c derives t p).lookup d = t.lookup d := by
      unfold add
      split
      · have ne : (d == p) = false := by simpa using eq
        simp [List.lookup, ne]
      · rfl
    rw [skip]
    split <;> simp only [skip, prev]

private theorem walk (order seen : List SPt) (filter : SPt → Bool) (acc small : Table src)
    (included : ∀ d ∈ order.reverse.foldl (mark c) seen, filter d = true)
    (agree : ∀ d ∈ order.reverse.foldl (mark c) seen, acc.lookup d = small.lookup d) :
    ∀ d ∈ seen, (order.foldl (add c derives) acc).lookup d =
      ((order.filter filter).foldl (add c derives) small).lookup d := by
  induction order generalizing acc small with
  | nil => exact agree
  | cons p rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at included agree
    let needed := rest.reverse.foldl (mark c) seen
    have tail := ih (add c derives acc p) (if filter p then add c derives small p else small)
      (fun d mem => included d (keeps c needed p mem))
      (add_eq c derives p needed acc small filter included agree)
    cases h : filter p <;> simpa only [List.filter_cons, h, Bool.false_eq_true,
      ↓reduceIte, List.foldl_cons] using tail

/-- No uniqueness or completeness premise is needed for this lookup
equality. Both walks use the same derivation, including its products. -/
theorem slice_eq (point : SPt) :
    siteStateAt c derives point = (siteStatesOf c derives).lookup point := by
  let needed := c.order.reverse.foldl (mark c) [point]
  exact (walk c derives c.order [point] needed.contains [] []
    (fun _ h => List.contains_iff_mem.mpr h) (fun _ _ => rfl) point List.mem_cons_self).symm

#print axioms slice_eq

end Kernel.SoloTable
