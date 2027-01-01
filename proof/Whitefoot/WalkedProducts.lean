module

public import Whitefoot.ProductHistories
public import Whitefoot.SiteRunProducts

/-!
# The products a member's certificates use are those of its table [PRF-1, PAR-1]

A certificate that scales a step asks for the products the walk of the code
recorded at its point (`productWalk`). What a run of the member shows is about a
table that gives each point what comes of the products before it
(`ProductTable`). The walk makes such a table (`walked_table`): it takes the
points in an order in which each comes after the points its products come from,
and it never takes a point twice, so what it read at a point is what the whole
walk has of it (`walked_at`).

It is said of a walk whose states are those of the table. Those of a member with
a scaled step are (`member_states`), so what its certificates use holds along its
runs (`run_valid`).
-/

@[expose] public section


namespace Kernel.SiteWithdrawal

open SiteProductProof SoloTable

variable {src : Source} {fn : String} {m : SoloMember} {c d : SrcCode (siteStateSetting src)}
  {final : List (SPt × Nat)}

/-! ## What one point reads -/

/-- What comes of the products before one edge into a point. -/
def edgeProducts (states : List (SPt × SiteState src)) (available : List (SPt × HeldProducts))
    (into : Into (siteStateSetting src) SPt) : SPt × List (Act (siteStateSetting src)) → HeldProducts :=
  fun (q, acts) =>
    match states.lookup q with
    | none => []
    | some st =>
      let made := productsAfter src st acts ((available.lookup q).getD [])
      match into with
      | .continuation _ _ info after =>
        productsAfter src (callContinuation _ (siteActs st acts) info) after made
      | _ => made

/-- The products of the first edge that each other edge has too. -/
def onEvery (incoming : List HeldProducts) : HeldProducts :=
  match incoming with
  | [] => []
  | first :: rest => first.filter fun (x, y, _) => rest.all fun arm => HeldProducts.hasPair arm x y

theorem products_edges (states : List (SPt × SiteState src)) (available : List (SPt × HeldProducts))
    (into : Into (siteStateSetting src) SPt) :
    productsInto src states available into = onEvery (into.edges.map (edgeProducts states available into)) := rfl

theorem edge_source {i : Into (siteStateSetting src) SPt} {e : SPt × List (Act (siteStateSetting src))}
    (mem : e ∈ i.edges) : e.1 ∈ i.deps := by
  cases i with
  | entry sig => cases mem
  | join j fork inputs => exact List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
  | step p acts =>
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_singleton.mpr rfl
  | header p acts info =>
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_singleton.mpr rfl
  | continuation p before info after =>
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_singleton.mpr rfl
  | invariant p acts inv site =>
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_singleton.mpr rfl

/-- The products into a point depend on the points before it alone. -/
theorem products_same {states states' : List (SPt × SiteState src)} {available available' : List (SPt × HeldProducts)}
    {i : Into (siteStateSetting src) SPt} (one : ∀ q ∈ i.deps, states.lookup q = states'.lookup q)
    (two : ∀ q ∈ i.deps, available.lookup q = available'.lookup q) :
    productsInto src states available i = productsInto src states' available' i := by
  rw [products_edges, products_edges]
  refine congrArg onEvery (List.map_congr_left fun ⟨q, acts⟩ mem => ?_)
  have dep : q ∈ i.deps := edge_source mem
  unfold edgeProducts
  dsimp only
  rw [one q dep, two q dep]

/-! ## The walk never changes what it has of a point -/

/-- A point whose transfer gives a state gets that state and the products before
it. -/
theorem productStep_some {w : ProductWalk src} {p : SPt} {st : SiteState src}
    (made : siteTransfer (derivesWith src (productsInto src w.1 w.2.1 (SymCode.into d p))) (fun q => w.1.lookup q)
      (SymCode.into d p) = some st) :
    productStep d w p = ((p, st) :: w.1, (p, productsInto src w.1 w.2.1 (SymCode.into d p)) :: w.2.1,
      askedAt d w p ++ w.2.2) := by
  unfold productStep
  rw [made]

theorem productStep_none {w : ProductWalk src} {p : SPt}
    (made : siteTransfer (derivesWith src (productsInto src w.1 w.2.1 (SymCode.into d p))) (fun q => w.1.lookup q)
      (SymCode.into d p) = none) : productStep d w p = (w.1, w.2.1, askedAt d w p ++ w.2.2) := by
  unfold productStep
  rw [made]

private theorem lookup_past {α : Type} {p q : SPt} (ne : q ≠ p) (a : α) (l : List (SPt × α)) :
    ((p, a) :: l).lookup q = l.lookup q := by
  have no : (q == p) = false := by simpa using ne
  simp [List.lookup, no]

private theorem lookup_here {α : Type} (p : SPt) (a : α) (l : List (SPt × α)) :
    ((p, a) :: l).lookup p = some a := by
  simp [List.lookup]

/-- Points walked later leave what there is of another. -/
theorem walked_past {q : SPt} : ∀ (xs : List SPt) (w : ProductWalk src), q ∉ xs →
    (xs.foldl (productStep d) w).1.lookup q = w.1.lookup q ∧
      (xs.foldl (productStep d) w).2.1.lookup q = w.2.1.lookup q
  | [], _, _ => ⟨rfl, rfl⟩
  | p :: xs, w, absent => by
    rw [List.mem_cons, not_or] at absent
    obtain ⟨one, two⟩ := walked_past xs (productStep d w p) absent.2
    rw [List.foldl_cons, one, two]
    cases made : siteTransfer (derivesWith src (productsInto src w.1 w.2.1 (SymCode.into d p)))
        (fun q => w.1.lookup q) (SymCode.into d p) with
    | none =>
      rw [productStep_none made]
      exact ⟨rfl, rfl⟩
    | some st =>
      rw [productStep_some made]
      exact ⟨lookup_past absent.1 _ _, lookup_past absent.1 _ _⟩

/-- **What the whole walk has of a point with a state is what came of the products
when it was walked.** -/
theorem walked_at {before after : List SPt} {p : SPt} {st : SiteState src} (once : d.order.Nodup)
    (order : d.order = before ++ p :: after) (look : (productWalk d d.order).1.lookup p = some st) :
    savedAt (productWalk d d.order).2.1 p =
      productsInto src (productWalk d before).1 (productWalk d before).2.1 (SymCode.into d p) := by
  rw [order, List.nodup_append] at once
  have whole : productWalk d d.order = after.foldl (productStep d) (productStep d (productWalk d before) p) := by
    rw [order]
    unfold productWalk
    rw [List.foldl_append, List.foldl_cons]
  have past := walked_past (d := d) after (productStep d (productWalk d before) p) (List.nodup_cons.mp once.2.1).1
  unfold savedAt
  rw [whole] at look ⊢
  rw [past.1] at look
  rw [past.2]
  cases made : siteTransfer (derivesWith src (productsInto src (productWalk d before).1 (productWalk d before).2.1
      (SymCode.into d p))) (fun q => (productWalk d before).1.lookup q) (SymCode.into d p) with
  | none =>
    rw [productStep_none made] at look
    have fresh := (walked_past (d := d) (q := p) before ([], [], [])
      fun mem => once.2.2 p mem p List.mem_cons_self rfl).1
    have look : (before.foldl (productStep d) ([], [], [])).1.lookup p = some st := look
    cases (show (none : Option (SiteState src)) = some st from fresh.symm.trans look)
  | some st' =>
    rw [productStep_some made]
    exact congrArg (fun o : Option HeldProducts => o.getD []) (lookup_here p _ _)

/-- What the walk had of a point before this one is what it has in the end. -/
theorem walked_before {before after : List SPt} {p q : SPt} (once : d.order.Nodup)
    (order : d.order = before ++ p :: after) (mem : q ∈ before) :
    (productWalk d before).1.lookup q = (productWalk d d.order).1.lookup q ∧
      (productWalk d before).2.1.lookup q = (productWalk d d.order).2.1.lookup q := by
  rw [order, List.nodup_append] at once
  have whole : productWalk d d.order = (p :: after).foldl (productStep d) (productWalk d before) := by
    rw [order]
    unfold productWalk
    rw [List.foldl_append]
  have past := walked_past (d := d) (q := q) (p :: after) (productWalk d before)
    fun later => once.2.2 q mem q later rfl
  rw [whole]
  exact ⟨past.1.symm, past.2.symm⟩

/-! ## It makes the table -/

/-- **The walk's products are a table of the code**, where its states are those of
the code's table. -/
theorem walked_table (ordered : SymCode.Ordered d)
    (same : (productWalk d d.order).1 = siteStatesOf d (siteDerivationFor src d)) :
    ProductTable d (siteDerivationFor src d) (productWalk d d.order).2.1 := by
  intro p mem st look
  obtain ⟨before, after, order⟩ := List.append_of_mem mem
  have once : d.order.Nodup := ordered.1
  have here : (productWalk d d.order).1.lookup p = some st := by
    rw [same]
    exact look
  rw [walked_at once order here, ← same]
  have earlier := ordered.2.1 before p after order
  exact products_same (fun q dep => (walked_before once order (earlier q dep)).1)
    fun q dep => (walked_before once order (earlier q dep)).2

/-- What a local invariant's certificate is asked with is what the table has at
its point. -/
theorem asked_saved {before after : List SPt} {p : SPt} {st : SiteState src} (once : d.order.Nodup)
    (order : d.order = before ++ p :: after) (look : (productWalk d d.order).1.lookup p = some st)
    {x : (List String × List (String × String) × List String) × HeldProducts}
    (mem : x ∈ askedAt d (productWalk d before) p) : x.2 = savedAt (productWalk d d.order).2.1 p := by
  rw [walked_at once order look]
  unfold askedAt at mem
  generalize (SymCode.into d p : Into (siteStateSetting src) SPt) = into at mem ⊢
  cases into with
  | invariant q acts inv site =>
    dsimp only at mem
    cases found : (productWalk d before).1.lookup q with
    | none =>
      rw [found] at mem
      exact absurd mem List.not_mem_nil
    | some s =>
      rw [found] at mem
      exact congrArg Prod.snd (List.mem_singleton.mp mem)
  | _ => exact absurd mem List.not_mem_nil

/-! ## For a member -/

/-- The walk of the products makes the table's states, in a member with a scaled
step. -/
theorem member_states (stable : underived src fn m c final = final) (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (agree : ProductsAgree src fn m c final) (scaled : scaledCode c = true) :
    (productWalk (c.without final) (c.without final).order).1 =
      siteStatesOf (c.without final) (siteDerivationFor src (c.without final)) := by
  obtain ⟨alike, _⟩ := walks_alike (before := []) (xs := c.order) (after := []) stable mine scaled (by simp)
    ⟨rfl, rfl⟩
  rw [List.nil_append] at alike
  rw [without_order, ← alike]
  exact walk_whole stable mine agree

/-- **The products a member's certificates use are a table of its code.** -/
theorem member_table (stable : underived src fn m c final = final) (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (agree : ProductsAgree src fn m c final) (scaled : scaledCode c = true)
    (ordered : SymCode.Ordered (c.without final)) :
    ProductTable (c.without final) (siteDerivationFor src (c.without final))
      (productWalk (c.without final) (c.without final).order).2.1 :=
  walked_table ordered (member_states stable mine agree scaled)

#print axioms walked_table
#print axioms asked_saved
#print axioms member_table

end Kernel.SiteWithdrawal
