module

public import Whitefoot.DescribeProof.Formed.Order
public import Whitefoot.SiteStates

/-! # Lookups in a member's rewritten transfer table [PAR-1, PAR-2]

The backwards pass marks the inputs of each needed transfer. Keep
agreement only on those inputs as the two forward walks proceed. -/

@[expose] public section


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
    simp only [siteTransfer, siteTransferRule, same p List.mem_cons_self]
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
    simp only [siteTransfer, siteTransferRule, same fork List.mem_cons_self, arms]

abbrev Table (src : Source) := List (SPt × SiteState src)

def add (acc : Table src) (p : SPt) : Table src :=
  match siteTransfer derives (fun q => acc.lookup q) (SymCode.into c p) with
  | some st => (p, st) :: acc
  | none => acc

def mark (seen : List SPt) (p : SPt) :=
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

/-- Points added later leave the lookup of another as it was. -/
theorem untouched (xs : List SPt) (acc : Table src) (d : SPt) (absent : d ∉ xs) :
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

/-- Each point of the order is listed once and has an entry in the table. -/
structure Listed {σ : StateSetting} (c : SrcCode σ) : Prop where
  once : c.order.Nodup
  known : ∀ p ∈ c.order, p ∈ c.table.map (·.1)

/-- A transfer gives a state only where each point it takes one from has one. -/
theorem transfer_deps {look : SPt → Option (SiteState src)} {into : Into (siteStateSetting src) SPt}
    {st : SiteState src} (made : siteTransfer derives look into = some st) :
    ∀ d ∈ into.deps, ∃ s, look d = some s := by
  unfold siteTransfer at made
  obtain ⟨t, ruled, _⟩ := Option.map_eq_some_iff.1 made
  unfold siteTransferRule at ruled
  dsimp only at ruled
  intro d dep
  cases into with
  | entry sig => cases dep
  | step q _ =>
    obtain ⟨s, at_, _⟩ := Option.map_eq_some_iff.1 ruled
    rw [List.mem_singleton.1 dep]
    exact ⟨s, at_⟩
  | header q _ _ | continuation q _ _ _ | invariant q _ _ _ =>
    obtain ⟨_, ruled, _⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, at_, _⟩ := Option.map_eq_some_iff.1 ruled
    rw [List.mem_singleton.1 dep]
    exact ⟨s, at_⟩
  | join j fork inputs =>
    obtain ⟨fs, atFork, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    obtain ⟨sts, arms, _⟩ := Option.bind_eq_some_iff.1 ruled
    rcases List.mem_cons.1 dep with same | dep
    · rw [same]
      exact ⟨fs, atFork⟩
    · obtain ⟨⟨q, acts⟩, mem, same⟩ := List.mem_map.1 dep
      obtain ⟨s, arm⟩ := DescribeProof.Formed.mapM_some _ inputs sts arms (q, acts) mem
      obtain ⟨t, at_, _⟩ := Option.map_eq_some_iff.1 arm
      rw [← same]
      exact ⟨t, at_⟩

/-- **A state is what the transfer into its point makes of the final table**, and each point that
transfer takes a state from has one and comes before. Of the order it asks only that no point is
listed twice: a point whose inputs come later, or never, has no state. -/
theorem stated_at (once : c.order.Nodup) {p : SPt} {st : SiteState src}
    (look : (siteStatesOf c derives).lookup p = some st) :
    p ∈ c.order ∧
      siteTransfer derives (fun d => (siteStatesOf c derives).lookup d) (SymCode.into c p) = some st ∧
      ∀ pre post, c.order = pre ++ p :: post → ∀ d ∈ (SymCode.into c p).deps,
        d ∈ pre ∧ ∃ s, (siteStatesOf c derives).lookup d = some s := by
  have mem : p ∈ c.order := by
    refine Classical.byContradiction fun out => ?_
    have none_ : (siteStatesOf c derives).lookup p = none := untouched c derives c.order [] p out
    rw [none_] at look
    cases look
  have key : ∀ pre post, c.order = pre ++ p :: post →
      siteTransfer derives (fun d => (siteStatesOf c derives).lookup d) (SymCode.into c p) = some st ∧
        ∀ d ∈ (SymCode.into c p).deps, d ∈ pre ∧ ∃ s, (siteStatesOf c derives).lookup d = some s := by
    intro pre post eq
    have unique := once
    rw [eq, List.nodup_append] at unique
    let acc := pre.foldl (add c derives) []
    have whole : siteStatesOf c derives = (p :: post).foldl (add c derives) acc := by
      change c.order.foldl (add c derives) [] = _
      rw [eq, List.foldl_append]
    have fresh : acc.lookup p = none :=
      untouched c derives pre [] p fun h => unique.2.2 p h p List.mem_cons_self rfl
    have made : siteTransfer derives (fun d => acc.lookup d) (SymCode.into c p) = some st := by
      have here := look
      rw [whole, List.foldl_cons, untouched c derives post _ p (List.nodup_cons.mp unique.2.1).1] at here
      unfold add at here
      cases made : siteTransfer derives (fun d => acc.lookup d) (SymCode.into c p) with
      | none =>
        rw [made] at here
        exact absurd (fresh.symm.trans here) (by simp)
      | some s =>
        rw [made] at here
        have here : List.lookup p ((p, s) :: acc) = some st := here
        simpa [List.lookup] using here
    have before : ∀ d ∈ (SymCode.into c p).deps, d ∈ pre ∧ ∃ s, acc.lookup d = some s := by
      intro d dep
      obtain ⟨s, at_⟩ := transfer_deps derives made d dep
      refine ⟨Classical.byContradiction fun out => ?_, s, at_⟩
      have none_ : acc.lookup d = none := untouched c derives pre [] d out
      exact absurd (none_.symm.trans at_) (by simp)
    have same : ∀ d ∈ (SymCode.into c p).deps, (siteStatesOf c derives).lookup d = acc.lookup d := by
      intro d dep
      rw [whole]
      exact untouched c derives _ _ d fun h => unique.2.2 d (before d dep).1 d h rfl
    refine ⟨(transfer_eq derives (left := fun d => (siteStatesOf c derives).lookup d)
      (right := fun d => acc.lookup d) same).trans made, fun d dep => ⟨(before d dep).1, ?_⟩⟩
    obtain ⟨_, s, at_⟩ := before d dep
    exact ⟨s, (same d dep).trans at_⟩
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  exact ⟨mem, (key pre post eq).1, fun pre post eq => (key pre post eq).2⟩

#print axioms stated_at

/-- The table just before the next point, including earlier insertions
at repeated points and skipping precisely the failed transfers. -/
def prefixTable (pre : List SPt) : List (SPt × SiteState src) :=
  pre.foldl (add c derives) []

/-- Track the exact prefix at which a lookup is used. An old proof
can advance past a different point or a failed transfer only. -/
theorem indexed_induction (P : List SPt → SPt → SiteState src → Prop)
    (keep : ∀ pre p d t, P pre d t →
      (d ≠ p ∨ siteTransfer derives (fun q => (prefixTable c derives pre).lookup q)
        (SymCode.into c p) = none) → P (pre ++ [p]) d t)
    (step : ∀ pre p rest, c.order = pre ++ p :: rest → ∀ st,
      let lookup := fun q => (prefixTable c derives pre).lookup q
      (∀ d ∈ (SymCode.into c p).deps, ∀ s, lookup d = some s → P pre d s) →
      siteTransfer derives lookup (SymCode.into c p) = some st → P (pre ++ [p]) p st)
    {q : SPt} {s : SiteState src} (hit : (siteStatesOf c derives).lookup q = some s) : P c.order q s := by
  have walk' (xs pre : List SPt) (acc : Table src) (order : c.order = pre ++ xs)
      (built : acc = prefixTable c derives pre)
      (old : ∀ d t, acc.lookup d = some t → P pre d t) :
      ∀ d t, (xs.foldl (add c derives) acc).lookup d = some t → P c.order d t := by
    induction xs generalizing pre acc with
    | nil =>
      rw [List.append_nil] at order
      rw [order]
      exact old
    | cons p rest ih =>
      apply ih (pre ++ [p]) (add c derives acc p) (by simpa only [List.append_assoc, List.singleton_append] using order)
        (by rw [built]; simp only [prefixTable, List.foldl_append, List.foldl_cons, List.foldl_nil])
      unfold add
      split
      · rename_i t h
        intro d u found
        by_cases e : d = p
        · subst d
          have eq : t = u := by simpa [List.lookup] using found
          subst u
          subst acc
          exact step pre p rest order t (fun i _ => old i) h
        · have ne : (d == p) = false := by simpa using e
          exact keep pre p d u (old d u (by simpa [List.lookup, ne] using found)) (.inl e)
      · rename_i failed
        intro d u found
        apply keep pre p d u (old d u found)
        subst acc
        exact .inr failed
  exact walk' c.order [] [] rfl rfl (by simp [List.lookup]) q s hit

theorem prefix_induction (P : SPt → SiteState src → Prop)
    (step : ∀ pre p rest, c.order = pre ++ p :: rest → ∀ st,
      let lookup := fun q => (prefixTable c derives pre).lookup q
      (∀ d ∈ (SymCode.into c p).deps, ∀ s, lookup d = some s → P d s) →
      siteTransfer derives lookup (SymCode.into c p) = some st → P p st)
    {q : SPt} {s : SiteState src} (hit : (siteStatesOf c derives).lookup q = some s) : P q s := by
  exact indexed_induction c derives (fun _ => P) (fun _ _ _ _ h _ => h) step hit

/-- Induct over successful insertions. A skipped transfer publishes
nothing. No closure or uniqueness of the point list is needed. -/
theorem lookup_induction (P : SPt → SiteState src → Prop)
    (step : ∀ p ∈ c.order, ∀ (lookup : SPt → Option (SiteState src)) st,
      (∀ d ∈ (SymCode.into c p).deps, ∀ s, lookup d = some s → P d s) →
      siteTransfer derives lookup (SymCode.into c p) = some st → P p st)
    {q : SPt} {s : SiteState src} (hit : siteStateAt c derives q = some s) : P q s := by
  rw [slice_eq] at hit
  refine prefix_induction c derives P ?_ hit
  intro pre p rest order st lookup ih made
  exact step p (by rw [order]; simp) lookup st ih made

#print axioms at_point
#print axioms lookup_induction

/-- A property kept by leaving out header candidates holds on entry. -/
theorem enterAlone_cases {src : Source} {fn : String} {c : SrcCode (siteStateSetting src)} {m : SoloMember}
    (P : SrcCode (siteStateSetting src) → Prop) (base : P (m.code fn c))
    (drop : ∀ d, P ((m.code fn c).without d)) : P (enterAlone src fn c m) := by
  unfold enterAlone
  dsimp only
  split
  · exact base
  · exact drop _

theorem without_points {σ : StateSetting} (c : SrcCode σ) (d : List (SPt × Nat)) :
    (c.without d).order = c.order := by
  unfold SrcCode.without
  split <;> rfl

def Redirect (p first : SPt) (code : SrcCode (siteStateSetting src)) : Prop :=
  p ∈ code.order ∧ code.table.find? (·.1 == p) = some (p, .step first [])

theorem Redirect.without {p first : SPt} (h : Redirect p first c)
    (dropped : List (SPt × Nat)) : Redirect p first (c.without dropped) := by
  unfold SrcCode.without
  split
  · exact h
  · refine ⟨h.1, ?_⟩
    simp only [List.find?_map, Function.comp_def, h.2]
    <;> rfl

theorem Redirect.withholding {p first : SPt} (h : Redirect p first c)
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
  exact enterAlone_cases (fun k => Redirect { fn, pos := here } { fn, pos := first } k) base
    fun d => Redirect.without _ base d

/-- A later sibling is entered by an empty edge from where the run is. -/
private theorem later_into (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (w : Withheld) (first here : SPos) (different : first ≠ here)
    (present : ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order)
    (edge : ∃ i, (soloCode prm src f outer).table.find?
      (·.1 == ({ fn := f.name, pos := here } : SPt)) = some ({ fn := f.name, pos := here }, i)) :
    let code := withheldCode prm src f (outer ++ [.statement first here]) w
    ({ fn := f.name, pos := here } : SPt) ∈ code.order ∧
      SymCode.into code ({ fn := f.name, pos := here } : SPt) = .step { fn := f.name, pos := first } [] := by
  intro code
  have redirected : Redirect { fn := f.name, pos := here } { fn := f.name, pos := first } code := by
    unfold code withheldCode soloCode
    rw [List.foldl_append]
    exact Redirect.withholding _ (redirect_entry (soloCode prm src f outer) f.name first here
      different present edge) w
  refine ⟨redirected.1, ?_⟩
  change ((code.table.find? (·.1 == ({ fn := f.name, pos := here } : SPt))).map (·.2)).getD
    (.step { fn := f.name, pos := here } []) = _
  rw [redirected.2]
  rfl

/-- The empty edge used when a launched statement is not the first
one in the group. The lookup and the order are those before that layer. -/
theorem later_solo (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (first here : SPos) (different : first ≠ here)
    (present : ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order)
    (edge : ∃ i, (soloCode prm src f outer).table.find?
      (·.1 == ({ fn := f.name, pos := here } : SPt)) = some ({ fn := f.name, pos := here }, i)) :
    SymCode.into (soloCode prm src f (outer ++ [.statement first here])) ({ fn := f.name, pos := here } : SPt) =
      .step { fn := f.name, pos := first } [] := by
  simpa only [withheldCode, SrcCode.withholding, ite_true] using
    (later_into prm src f outer {} first here different present edge).2

#print axioms later_solo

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
  let start : SPt := { fn := f.name, pos := first }
  obtain ⟨listed, into⟩ : ({ fn := f.name, pos := here } : SPt) ∈ code.order ∧
      SymCode.into code ({ fn := f.name, pos := here } : SPt) = .step start [] :=
    later_into prm src f outer w first here different present edge
  unfold states
  rw [at_point code _ ordered listed, into]
  change ((states.lookup start).map (fun st => siteActs st [])).map State.readMeasures =
    (states.lookup start).map State.readMeasures
  cases states.lookup start <;> rfl

/-- So where it has a state, the run's first statement has one, and the two are alike but for
the measures read. -/
theorem later_stated (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (w : Withheld) (first here : SPos) (different : first ≠ here)
    (once : (withheldCode prm src f (outer ++ [.statement first here]) w).order.Nodup)
    (present : ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order)
    (edge : ∃ i, (soloCode prm src f outer).table.find?
      (·.1 == ({ fn := f.name, pos := here } : SPt)) = some ({ fn := f.name, pos := here }, i))
    {start : SiteState src} (look :
      (siteStatesOf (withheldCode prm src f (outer ++ [.statement first here]) w)
        (siteDerivationFor src (withheldCode prm src f (outer ++ [.statement first here]) w))).lookup
          { fn := f.name, pos := here } = some start) :
    ∃ s, (siteStatesOf (withheldCode prm src f (outer ++ [.statement first here]) w)
      (siteDerivationFor src (withheldCode prm src f (outer ++ [.statement first here]) w))).lookup
        { fn := f.name, pos := first } = some s ∧ start = s.readMeasures := by
  have made := (stated_at _ _ once look).2.1
  rw [(later_into prm src f outer w first here different present edge).2] at made
  obtain ⟨t, ruled, eq⟩ := Option.map_eq_some_iff.1 made
  obtain ⟨s, at_, same⟩ := Option.map_eq_some_iff.1 ruled
  exact ⟨s, at_, eq.symm.trans (congrArg State.readMeasures same.symm)⟩

#print axioms later

end Kernel.SoloTable

namespace Kernel.SoloTable

variable {σ : StateSetting}

/-- Only a redirection to an earlier sibling introduces a new dependency.
The original point order must put the first sibling before that member. -/
def Entrance (fn : String) (order : List SPt) : SoloMember → Prop
  | .iteration _ => True
  | .statement first here => first ≠ here →
    ({ fn, pos := here } : SPt) ∈ order ∧
    ∀ pre post, order = pre ++ { fn, pos := here } :: post →
      ({ fn, pos := first } : SPt) ∈ pre

def Fits (order : List SPt) (p : SPt) (i : Into σ SPt) : Prop :=
  (∀ pre post, order = pre ++ p :: post → ∀ d ∈ i.deps, d ∈ pre) ∧
  ((i.deps = [] ∨ ∃ d ∈ i.incoming, d ∈ order) → p ∈ order)

private theorem same_inputs {order : List SPt} {p : SPt} {i j : Into σ SPt}
    (deps : j.deps = i.deps) (incoming : j.incoming = i.incoming)
    (old : Fits order p i) : Fits order p j := by
  unfold Fits
  rw [deps, incoming]
  exact old

def InOrder (order : List SPt) (table : List (SPt × Into σ SPt)) : Prop :=
  order.Nodup ∧ ∀ p, Fits order p (((table.find? (·.1 == p)).map (·.2)).getD (.step p []))

private theorem inOrder_iff (c : SrcCode σ) : SymCode.Ordered c ↔ InOrder c.order c.table := by
  constructor
  · intro h
    exact ⟨h.1, fun p => ⟨fun pre post => h.2.1 pre p post, h.2.2 p⟩⟩
  · intro h
    exact ⟨h.1, fun pre p post => (h.2 p).1 pre post, fun p => (h.2 p).2⟩

private theorem remap {order : List SPt} {t : List (SPt × Into σ SPt)}
    (F : SPt × Into σ SPt → SPt × Into σ SPt) (old : InOrder order t) (key : ∀ x, (F x).1 = x.1)
    (keep : ∀ x, Fits order x.1 x.2 → Fits order x.1 (F x).2) :
    InOrder order (t.map F) := by
  refine ⟨old.1, fun p => ?_⟩
  have h := old.2 p
  have same : ((fun x : SPt × Into σ SPt => x.1 == p) ∘ F) = fun x => x.1 == p := by
    funext x
    simp only [Function.comp_apply, key]
  rw [List.find?_map, same]
  cases found : t.find? (fun x => x.1 == p) with
  | none => rw [found] at h; exact h
  | some x =>
    have at_ : x.1 = p := by simpa using List.find?_some found
    rw [found] at h
    subst at_
    exact keep x h

private theorem without_order {c : SrcCode σ} (old : SymCode.Ordered c)
    (dropped : List (SPt × Nat)) : SymCode.Ordered (c.without dropped) := by
  unfold SrcCode.without
  split
  · exact old
  rw [inOrder_iff]
  change InOrder c.order (c.table.map _)
  refine remap _ ((inOrder_iff c).mp old) ?_ ?_
  · intro ⟨_, _⟩; rfl
  intro ⟨p, i⟩ h
  cases i <;> refine same_inputs ?_ ?_ h <;> rfl

theorem withholding_order {c : SrcCode σ} (old : SymCode.Ordered c) (w : Withheld) :
    SymCode.Ordered (c.withholding w) := by
  unfold SrcCode.withholding
  split
  · exact old
  rw [inOrder_iff]
  change InOrder (c.without w.headers).order ((c.without w.headers).table.map _)
  refine remap _ ((inOrder_iff _).mp (without_order old w.headers)) ?_ ?_
  · intro ⟨_, _⟩; rfl
  intro ⟨p, i⟩ h
  cases i <;> refine same_inputs ?_ ?_ h <;>
    first | rfl | simp [Into.incoming, Into.deps, Function.comp_def]

private theorem member_order {c : SrcCode σ} (fn : String) (m : SoloMember)
    (old : SymCode.Ordered c) (start : Entrance fn c.order m) :
    (m.code fn c).order = c.order ∧ SymCode.Ordered (m.code fn c) := by
  cases m with
  | iteration q =>
    refine ⟨rfl, (inOrder_iff _).mpr ?_⟩
    change InOrder c.order (c.table.map _)
    refine remap _ ((inOrder_iff c).mp old) ?_ ?_
    · intro ⟨_, _⟩; rfl
    intro ⟨p, i⟩ h
    cases i with
    | header e acts info =>
      dsimp only
      split <;> refine same_inputs ?_ ?_ h <;> rfl
    | _ => exact h
  | statement first here =>
    by_cases same : first = here
    · have eq : (SoloMember.statement first here).code fn c = c := by
        simp [SoloMember.code, same]
      rw [eq]
      exact ⟨rfl, old⟩
    have early := start same
    have ne : (first == here) = false := by simpa using same
    have eq : (SoloMember.statement first here).code fn c =
        { c with table := c.table.map fun (p, i) =>
            (p, if p == ({ fn, pos := here } : SPt) then .step { fn, pos := first } [] else i) } := by
      simp only [SoloMember.code, ne, Bool.false_eq_true, ↓reduceIte] <;> rfl
    rw [eq]
    refine ⟨rfl, (inOrder_iff _).mpr ?_⟩
    change InOrder c.order (c.table.map _)
    refine remap _ ((inOrder_iff c).mp old) ?_ ?_
    · intro ⟨_, _⟩; rfl
    intro ⟨p, i⟩ h
    dsimp only
    split
    · rename_i hit
      have eq := eq_of_beq hit
      subst p
      refine ⟨?_, fun _ => early.1⟩
      intro pre post cut d dep
      obtain rfl := List.mem_singleton.mp dep
      exact early.2 pre post cut
    · exact h

theorem ordered_path (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (w : Withheld) (old : SymCode.Ordered (siteSym prm src f))
    (start : ∀ m ∈ path, Entrance f.name (siteSym prm src f).order m) :
    SymCode.Ordered (withheldCode prm src f path w) := by
  have walkOrder (ms : List SoloMember) (c : SrcCode (siteStateSetting src))
      (ok : SymCode.Ordered c) (each : ∀ m ∈ ms, Entrance f.name c.order m) :
      SymCode.Ordered (ms.foldl (enterAlone src f.name) c) := by
    induction ms generalizing c with
    | nil => exact ok
    | cons m rest ih =>
      obtain ⟨eq, ordered⟩ := member_order f.name m ok (each m List.mem_cons_self)
      have tail : ∀ n ∈ rest, Entrance f.name (m.code f.name c).order n := by
        rw [eq]
        exact fun n mem => each n (List.mem_cons_of_mem _ mem)
      rw [List.foldl_cons]
      apply ih
      · exact enterAlone_cases SymCode.Ordered ordered fun d => without_order ordered d
      · refine enterAlone_cases (fun k => ∀ n ∈ rest, Entrance f.name k.order n) tail fun d => ?_
        rw [without_points]
        exact tail
  exact withholding_order (walkOrder path _ old start) w

#print axioms ordered_path

end Kernel.SoloTable

namespace Kernel.SoloTable

variable {σ : StateSetting}

def PrivateHeader (c : SrcCode σ) (p e : SPt) (acts : List (Act σ)) (h : HeaderInfo) : Prop :=
  c.table.find? (·.1 == p) =
    some (p, .header e acts { h with writes := [], summaries := [], invariants := [] }) ∧
  ∀ x ∈ c.nexts, x.1 ≠ p

theorem PrivateHeader.without {c : SrcCode σ} {p e : SPt} {acts : List (Act σ)}
    {h : HeaderInfo} (base : PrivateHeader c p e acts h) (drop : List (SPt × Nat)) :
    PrivateHeader (c.without drop) p e acts h := by
  unfold SrcCode.without
  split
  · exact base
  refine ⟨?_, base.2⟩
  simp only [List.find?_map, Function.comp_def, base.1]
  <;> rfl

theorem PrivateHeader.withholding {c : SrcCode σ} {p e : SPt} {acts : List (Act σ)}
    {h : HeaderInfo} (base : PrivateHeader c p e acts h) (w : Withheld) :
    PrivateHeader (c.withholding w) p e (acts.map (Act.withholding w.rows)) h := by
  unfold SrcCode.withholding
  split
  · rename_i empty
    subst w
    have same : Act.withholding (σ := σ) [] = id := by
      funext a
      cases a <;> rfl
    change PrivateHeader c p e (acts.map (Act.withholding [])) h
    rw [same, List.map_id]
    exact base
  have prev := base.without w.headers
  constructor
  · simp only [List.find?_map, Function.comp_def, prev.1]
    <;> rfl
  · intro x hx
    obtain ⟨⟨q, ins⟩, mem, rfl⟩ := List.mem_map.mp hx
    exact prev.2 (q, ins) mem

private theorem no_next {α : Type} (xs : List (SPt × α)) (p : SPt)
    (away : ∀ x ∈ xs, x.1 ≠ p) : xs.lookup p = none := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have ne : (p == x.1) = false := by simpa using (away x List.mem_cons_self).symm
    have tail := ih fun y mem => away y (List.mem_cons_of_mem _ mem)
    cases x
    simp [List.lookup, ne, tail]

/-- Remove the enclosing loop's carried evidence while retaining its
preheader input, counted binder and original action order. -/
theorem iteration_entry {src : Source} (c : SrcCode (siteStateSetting src)) (fn : String)
    (q : SPos) (w : Withheld) (e : SPt) (acts : List (Act (siteStateSetting src))) (h : HeaderInfo)
    (found : c.table.find? (·.1 == ({ fn, pos := q, tag := "header" } : SPt)) =
      some ({ fn, pos := q, tag := "header" }, .header e acts h)) :
    let p : SPt := { fn, pos := q, tag := "header" }
    let code := (enterAlone src fn c (.iteration q)).withholding w
    SymCode.into code p = .header e (acts.map (Act.withholding w.rows))
      { h with writes := [], summaries := [], invariants := [] } ∧
    SymCode.nextInputs code p = [] := by
  intro p code
  have base : PrivateHeader ((SoloMember.iteration q).code fn c) p e acts h := by
    constructor
    · simp only [SoloMember.code, p, List.find?_map, Function.comp_def, found,
        Option.map_some, beq_self_eq_true, ↓reduceIte]
    · intro x hx
      exact bne_iff_ne.mp (List.mem_filter.mp hx).2
  have entered : PrivateHeader (enterAlone src fn c (.iteration q)) p e acts h :=
    enterAlone_cases (fun k => PrivateHeader k p e acts h) base fun d => base.without d
  have final := entered.withholding w
  constructor
  · change ((code.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = _
    rw [final.1]
    rfl
  · change (code.nexts.lookup p).getD [] = []
    rw [no_next code.nexts p final.2]
    rfl

#print axioms iteration_entry

end Kernel.SoloTable
