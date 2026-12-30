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

private theorem untouched (xs : List SPt) (acc : Table src) (d : SPt) (absent : d ∉ xs) :
    (xs.foldl (add c derives) acc).lookup d = acc.lookup d := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rw [List.mem_cons, not_or] at absent
    rw [List.foldl_cons, ih _ absent.2]
    unfold add
    split
    · have ne : (d == p) = false := by simpa using absent.1
      simp [List.lookup, ne]
    · rfl

/-- At an ordered point the final table gives the inputs of the transfer
that built it. This also covers a transfer that returned no state. -/
theorem at_point (ordered : SymCode.Ordered c) {p : SPt} (mem : p ∈ c.order) :
    (siteStatesOf c derives).lookup p =
      siteTransfer derives (fun d => (siteStatesOf c derives).lookup d) (SymCode.into c p) := by
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  have unique : c.order.Nodup := ordered.1
  rw [eq, List.nodup_append] at unique
  let acc := pre.foldl (add c derives) []
  have whole : siteStatesOf c derives = (p :: post).foldl (add c derives) acc := by
    change c.order.foldl (add c derives) [] = _
    rw [eq, List.foldl_append]
  have same : ∀ d ∈ (SymCode.into c p).deps, (siteStatesOf c derives).lookup d = acc.lookup d := by
    intro d dep
    rw [whole]
    exact untouched c derives _ _ d fun h =>
      unique.2.2 d (ordered.2.1 pre p post eq d dep) d h rfl
  have fresh : acc.lookup p = none :=
    untouched c derives pre [] p fun h => unique.2.2 p h p List.mem_cons_self rfl
  rw [transfer_eq derives (edge := SymCode.into c p)
    (left := fun d => (siteStatesOf c derives).lookup d) (right := fun d => acc.lookup d) same,
    whole, List.foldl_cons, untouched c derives post _ p (List.nodup_cons.mp unique.2.1).1]
  unfold add
  cases siteTransfer derives (fun d => acc.lookup d) (SymCode.into c p) <;>
    simp [List.lookup, fresh]

/-- Induct over successful insertions. A skipped transfer publishes
nothing. No closure or uniqueness of the point list is needed. -/
theorem lookup_induction (P : SPt → SiteState src → Prop)
    (step : ∀ p ∈ c.order, ∀ (lookup : SPt → Option (SiteState src)) st,
      (∀ d ∈ (SymCode.into c p).deps, ∀ s, lookup d = some s → P d s) →
      siteTransfer derives lookup (SymCode.into c p) = some st → P p st)
    {q : SPt} {s : SiteState src} (hit : siteStateAt c derives q = some s) : P q s := by
  have walk' (xs : List SPt) (acc : Table src) (sub : ∀ p ∈ xs, p ∈ c.order)
      (old : ∀ d t, acc.lookup d = some t → P d t) :
      ∀ d t, (xs.foldl (add c derives) acc).lookup d = some t → P d t := by
    induction xs generalizing acc with
    | nil => exact old
    | cons p rest ih =>
      apply ih (add c derives acc p) (fun d h => sub d (List.mem_cons_of_mem _ h))
      unfold add
      split
      · rename_i t h
        intro d u found
        by_cases e : d = p
        · subst d
          have eq : t = u := by simpa [List.lookup] using found
          subst u
          exact step p (sub p List.mem_cons_self) (fun i => acc.lookup i) t (fun i _ => old i) h
        · have ne : (d == p) = false := by simpa using e
          exact old d u (by simpa [List.lookup, ne] using found)
      · exact old
  rw [slice_eq] at hit
  exact walk' c.order [] (fun _ h => h) (by simp [List.lookup]) q s hit

#print axioms at_point
#print axioms lookup_induction

private def Redirect (p first : SPt) (code : SrcCode (siteStateSetting src)) : Prop :=
  p ∈ code.order ∧ code.table.find? (·.1 == p) = some (p, .step first [])

private theorem Redirect.without {p first : SPt} (h : Redirect p first c)
    (dropped : List (SPt × Nat)) : Redirect p first (c.without dropped) := by
  unfold SrcCode.without
  split
  · exact h
  · refine ⟨h.1, ?_⟩
    simp only [List.find?_map, Function.comp_def, h.2]
    <;> rfl

private theorem Redirect.withholding {p first : SPt} (h : Redirect p first c)
    (w : Withheld) : Redirect p first (c.withholding w) := by
  unfold SrcCode.withholding
  split
  · exact h
  · have keep := Redirect.without c h w.headers
    refine ⟨keep.1, ?_⟩
    simp only [List.find?_map, Function.comp_def, keep.2]
    <;> rfl

private theorem redirect_entry (fn : String) (first here : SPos) (different : first ≠ here)
    (present : ({ fn, pos := here } : SPt) ∈ c.order)
    (edge : ∃ i, c.table.find? (·.1 == ({ fn, pos := here } : SPt)) =
      some ({ fn, pos := here }, i)) :
    Redirect { fn, pos := here } { fn, pos := first }
      (enterAlone src fn c (.statement first here)) := by
  obtain ⟨i, found⟩ := edge
  have base : Redirect { fn, pos := here } { fn, pos := first }
      ((SoloMember.statement first here).code fn c) := by
    have ne : (first == here) = false := by simpa using different
    simp only [SoloMember.code, ne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨present, ?_⟩
    simp only [List.find?_map, Function.comp_def, found, Option.map_some, beq_self_eq_true,
      ↓reduceIte]
  unfold enterAlone
  split
  · exact base
  · exact Redirect.without _ base _

/-- On a later sibling's empty edge the only remaining operation is
reading measures. Both lookups use the final member's own derivation. -/
theorem later (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (w : Withheld) (first here : SPos) (different : first ≠ here)
    (ordered : SymCode.Ordered (withheldCode prm src f (outer ++ [.statement first here]) w))
    (present : ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order)
    (edge : ∃ i, (soloCode prm src f outer).table.find?
      (·.1 == ({ fn := f.name, pos := here } : SPt)) = some ({ fn := f.name, pos := here }, i)) :
    let code := withheldCode prm src f (outer ++ [.statement first here]) w
    let states := siteStatesOf code (siteDerivationFor src code)
    states.lookup { fn := f.name, pos := here } =
      (states.lookup { fn := f.name, pos := first }).map State.readMeasures := by
  intro code states
  let p : SPt := { fn := f.name, pos := here }
  let start : SPt := { fn := f.name, pos := first }
  have redirected : Redirect p start code := by
    unfold code withheldCode soloCode
    rw [List.foldl_append]
    exact Redirect.withholding _ (redirect_entry (soloCode prm src f outer) f.name first here
      different present edge) w
  have into : SymCode.into code p = .step start [] := by
    change ((code.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = _
    rw [redirected.2]
    rfl
  change states.lookup p = _
  unfold states
  rw [at_point code _ ordered redirected.1, into]
  change ((states.lookup start).map (fun st => siteActs st [])).map State.readMeasures =
    (states.lookup start).map State.readMeasures
  cases states.lookup start <;> rfl

#print axioms later

end Kernel.SoloTable
