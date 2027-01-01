module

public import Whitefoot.HeaderBatches

/-!
# What is left of the two product computations of a member [PRF-1, PAR-1]

A member's invariants are kept by a walk that derives each local invariant with
the products saved at its own point. The member's table derives it from the state
alone: it takes the products of every point of the code with the history of that
state (`productHistory`). That the two answer alike (`ProductsAgree`) is two
statements about the code.

- Two local invariants with one history have the same products saved
  (`HistoriesTell`). No derivation is in it.
- A certificate with no scaled step is judged alike with the saved products bound
  and without them (`UnscaledAlike`): none of its steps reads one.

The walk of the table's products makes the same states and products as the
member's own walk (`walks_alike`), so every invariant finds the products of its
own point among those the table takes (`products_agree`).
-/

@[expose] public section


namespace Kernel.SiteWithdrawal

variable {src : Source} {fn : String} {m : SoloMember} {c d : SrcCode (siteStateSetting src)}
  {final : List (SPt × Nat)}

/-! ## The table's walk over the products -/

/-- The products saved at the local invariants passed, each with the history
there. -/
abbrev Histories := List ((List String × List (String × String) × List String) × HeldProducts)

/-- The states and the products of the points passed, and those of the local
invariants. -/
abbrev ProductWalk (src : Source) := List (SPt × SiteState src) × List (SPt × HeldProducts) × Histories

/-- What a local invariant at `p` adds. -/
def askedAt (d : SrcCode (siteStateSetting src)) (w : ProductWalk src) (p : SPt) : Histories :=
  match (SymCode.into d p : Into (siteStateSetting src) SPt) with
  | .invariant q acts inv site =>
    match w.1.lookup q with
    | some st => [(productHistory (siteActs st acts), productsInto src w.1 w.2.1 (.invariant q acts inv site))]
    | none => []
  | _ => []

def productStep (d : SrcCode (siteStateSetting src)) (w : ProductWalk src) (p : SPt) : ProductWalk src :=
  match siteTransfer (derivesWith src (productsInto src w.1 w.2.1 (SymCode.into d p))) (fun q => w.1.lookup q)
      (SymCode.into d p) with
  | some st => ((p, st) :: w.1, (p, productsInto src w.1 w.2.1 (SymCode.into d p)) :: w.2.1, askedAt d w p ++ w.2.2)
  | none => (w.1, w.2.1, askedAt d w p ++ w.2.2)

def productWalk (d : SrcCode (siteStateSetting src)) (order : List SPt) : ProductWalk src :=
  order.foldl (productStep d) ([], [], [])

private theorem forIn_steps {α β : Type} (g : β → α → β) (f : α → β → Id (ForInStep β))
    (each : ∀ a b, f a b = ForInStep.yield (g b a)) : ∀ (l : List α) (b : β),
    (forIn (m := Id) l b f : Id β) = l.foldl g b
  | [], _ => by
    rw [List.forIn_nil]
    rfl
  | a :: l, b => by
    rw [List.forIn_cons, each a b]
    exact forIn_steps g f each l (g b a)

private theorem thunk_get {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

/-- The walk is the one the code's derivation takes its products from. -/
theorem products_get (src : Source) (d : SrcCode (siteStateSetting src)) :
    (siteProducts src d).get = (productWalk d d.order).2.2 := by
  unfold siteProducts
  rw [thunk_get]
  dsimp only [Id.run, pure, bind]
  rw [forIn_steps (productStep d)]
  · rfl
  · rintro p ⟨states, available, asked⟩
    unfold productStep askedAt
    dsimp only
    generalize (SymCode.into d p : Into (siteStateSetting src) SPt) = into
    generalize siteTransfer (derivesWith src (productsInto src states available into)) (fun q => states.lookup q)
      into = sent
    cases into with
    | invariant q acts inv site =>
      dsimp only
      cases states.lookup q <;> cases sent <;> rfl
    | _ => cases sent <;> rfl

theorem productStep_asked (w : ProductWalk src) (p : SPt) : (productStep d w p).2.2 = askedAt d w p ++ w.2.2 := by
  unfold productStep
  split <;> rfl

theorem productWalk_snoc (before : List SPt) (p : SPt) :
    productWalk d (before ++ [p]) = productStep d (productWalk d before) p := by
  unfold productWalk
  rw [List.foldl_append]
  rfl

/-- What is saved at the invariants is what each has after the points before it. -/
theorem asked_iff {x : (List String × List (String × String) × List String) × HeldProducts} :
    ∀ (xs before : List SPt), x ∈ (productWalk d (before ++ xs)).2.2 ↔
      x ∈ (productWalk d before).2.2 ∨
        ∃ middle p after, xs = middle ++ p :: after ∧ x ∈ askedAt d (productWalk d (before ++ middle)) p
  | [], before => by
    rw [List.append_nil]
    refine ⟨.inl, fun h => h.elim id ?_⟩
    rintro ⟨middle, p, after, eq, _⟩
    cases middle <;> cases eq
  | a :: xs, before => by
    have rest : x ∈ (productWalk d (before ++ [a] ++ xs)).2.2 ↔ _ := asked_iff xs (before ++ [a])
    rw [show before ++ [a] ++ xs = before ++ a :: xs by simp, productWalk_snoc, productStep_asked,
      List.mem_append] at rest
    rw [rest]
    constructor
    · rintro ((here | old) | ⟨middle, p, after, rfl, mem⟩)
      · exact .inr ⟨[], a, xs, rfl, by rw [List.append_nil]; exact here⟩
      · exact .inl old
      · refine .inr ⟨a :: middle, p, after, rfl, ?_⟩
        rw [show before ++ a :: middle = before ++ [a] ++ middle by simp]
        exact mem
    · rintro (old | ⟨middle, p, after, eq, mem⟩)
      · exact .inl (.inr old)
      · cases middle with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj eq
          rw [List.append_nil] at mem
          exact .inl (.inl mem)
        | cons b middle =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj eq
          refine .inr ⟨middle, p, after, rfl, ?_⟩
          rw [show before ++ [a] ++ middle = before ++ a :: middle by simp]
          exact mem

/-! ## It is the member's own walk -/

/-- Both have the same states and products of the points passed. -/
def Alike (s : HeaderWalkState src) (w : ProductWalk src) : Prop := s.1 = w.1 ∧ s.2.1 = w.2.1

private theorem step_alike {s : HeaderWalkState src} {w : ProductWalk src} {p : SPt} {lost : List (SPt × Nat)}
    (scaled : scaledCode c = true)
    (base : headerBase (src := src) fn m (siteDerivationFor src c) s.1 s.2.2 p (SymCode.into c p) =
      (SymCode.into d p, lost)) (h : Alike s w) : Alike (headerWalker src fn m c s p) (productStep d w p) := by
  obtain ⟨states, available, failed⟩ := s
  obtain ⟨states', available', asked⟩ := w
  obtain ⟨one, two⟩ := h
  dsimp only at one two base
  subst one two
  unfold Alike productStep
  simp only [headerWalker]
  rw [base]
  dsimp only
  rw [scaled_any, scaled]
  · simp only [↓reduceIte]
    generalize siteTransfer (derivesWith src (productsInto src states available (SymCode.into d p)))
      (fun q => states.lookup q) (SymCode.into d p) = sent
    cases sent <;> exact ⟨rfl, rfl⟩
  · rintro ⟨q, i⟩
    cases i with
    | invariant _ _ inv _ =>
      exact congrArg (List.any (inv.certificate.getD [])) (funext fun u => by cases u <;> rfl)
    | _ => rfl

/-- With a scaled step in the code, the member's last round and the table's walk
over its products make the same states and save the same products. -/
theorem walks_alike (stable : underived src fn m c final = final) (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (scaled : scaledCode c = true) : ∀ (xs before after : List SPt), c.order = before ++ (xs ++ after) →
      Alike (siteHeaderWalk src fn m c final before) (productWalk (c.without final) before) →
      Alike (siteHeaderWalk src fn m c final (before ++ xs)) (productWalk (c.without final) (before ++ xs))
  | [], before, _, _, h => by
    rw [List.append_nil]
    exact h
  | p :: xs, before, after, order, h => by
    have failed := walk_failed stable order
    have next := walk_failed (before := before ++ [p]) (after := xs ++ after) stable (order.trans (by simp))
    rw [walk_snoc, failures, failed] at next
    have base : headerBase (src := src) fn m (siteDerivationFor src c) (siteHeaderWalk src fn m c final before).1
        (siteHeaderWalk src fn m c final before).2.2 p (SymCode.into c p) =
          (SymCode.into (c.without final) p, final) := by
      rw [failed]
      exact Prod.ext ((base_into mine next).trans (without_into c final p).symm) next
    have one : Alike (siteHeaderWalk src fn m c final (before ++ [p]))
        (productWalk (c.without final) (before ++ [p])) := by
      rw [walk_snoc, productWalk_snoc]
      exact step_alike scaled base h
    have rest := walks_alike stable mine scaled xs (before ++ [p]) after (order.trans (by simp)) one
    rw [show before ++ [p] ++ xs = before ++ p :: xs by simp] at rest
    exact rest

/-! ## What the agreement comes to -/

/-- **Two local invariants of a code with one history have the same products
saved.** -/
def HistoriesTell (d : SrcCode (siteStateSetting src)) : Prop :=
  ∀ x ∈ (productWalk d d.order).2.2, ∀ y ∈ (productWalk d d.order).2.2, x.1 = y.1 → x.2 = y.2

/-- **A certificate with no scaled step is judged alike with the products saved at
its point bound and without them.** -/
def UnscaledAlike (d : SrcCode (siteStateSetting src)) : Prop :=
  ∀ before p after q acts inv site st steps, d.order = before ++ p :: after →
    SymCode.into d p = .invariant q acts inv site → (productWalk d before).1.lookup q = some st →
    inv.certificate = some steps → steps.any (fun | .scaled .. => true | _ => false) = false →
    derivesWith src (productsInto src (productWalk d before).1 (productWalk d before).2.1 (.invariant q acts inv site))
        (siteActs st acts) (.holds .localInvariant 0 (.rel inv.rel) (some steps)) =
      siteDerives src (siteActs st acts) (.holds .localInvariant 0 (.rel inv.rel) (some steps))

/-- A question asked of every value of a list with one value is asked of that value. -/
private theorem all_same {α γ : Type} (f : α → Bool) {l : List (γ × α)} {k : γ} {made : α} (listed : (k, made) ∈ l)
    (same : ∀ x ∈ l, x.2 = made) : f made = (!l.isEmpty && l.all fun x => f x.2) := by
  have some_ : l.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem listed
  rw [some_, Bool.not_false, Bool.true_and]
  refine Bool.eq_iff_iff.mpr ⟨fun yes => List.all_eq_true.mpr fun x mem => ?_, fun all => ?_⟩
  · rw [same x mem]
    exact yes
  · have last := List.all_eq_true.mp all _ listed
    exact last

/-- **The two product computations of a member answer alike** where the histories
of its code tell the products and the certificates with no scaled step read
none. -/
theorem products_agree (stable : underived src fn m c final = final) (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (tell : HistoriesTell (c.without final)) (plain : UnscaledAlike (c.without final)) :
    ProductsAgree src fn m c final := by
  intro before p after q acts inv site st steps order edge look cert
  cases scaled : scaledCode c with
  | false => exact unscaled_agree scaled before p after q acts inv site st steps order edge look cert
  | true =>
  obtain ⟨one, two⟩ := walks_alike (before := []) (xs := before) (after := p :: after) stable mine scaled order
    ⟨rfl, rfl⟩
  rw [List.nil_append] at one two
  have order' : (c.without final).order = before ++ p :: after := (without_order c final).trans order
  rw [one] at look
  unfold walkMade
  rw [scaled, ite_eq_left rfl, one, two]
  unfold siteDerivationFor
  dsimp only
  split
  · rw [products_get]
    have own : (productHistory (siteActs st acts), productsInto src (productWalk (c.without final) before).1
        (productWalk (c.without final) before).2.1 (.invariant q acts inv site)) ∈
          (productWalk (c.without final) (c.without final).order).2.2 := by
      rw [order']
      refine (asked_iff (before ++ p :: after) []).mpr (.inr ⟨before, p, after, rfl, ?_⟩)
      rw [List.nil_append]
      unfold askedAt
      rw [edge]
      dsimp only
      rw [look]
      exact List.mem_singleton.mpr rfl
    generalize productsInto src (productWalk (c.without final) before).1 (productWalk (c.without final) before).2.1
      (.invariant q acts inv site) = made at own ⊢
    have listed := List.mem_filter (p := fun x => x.1 == productHistory (siteActs st acts)).mpr
      ⟨own, beq_self_eq_true (productHistory (siteActs st acts))⟩
    have same : ∀ x ∈ (productWalk (c.without final) (c.without final).order).2.2.filter
        (fun x => x.1 == productHistory (siteActs st acts)), x.2 = made := by
      intro x mem
      obtain ⟨inside, key⟩ := List.mem_filter.mp mem
      exact tell x inside _ own (eq_of_beq key)
    exact all_same (fun made => derivesWith src made (siteActs st acts) (.holds .localInvariant 0 (.rel inv.rel)
      (some steps))) listed same
  · rename_i none_
    exact plain before p after q acts inv site st steps order' edge look cert (Bool.eq_false_iff.mpr none_)

#print axioms products_get
#print axioms products_agree

end Kernel.SiteWithdrawal
