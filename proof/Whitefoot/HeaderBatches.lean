module

public import Whitefoot.SiteWithdrawal
public import Whitefoot.SoloTable

/-!
# The header invariants a member keeps are derived in its own table [PAR-1, REL-6]

A member is judged on a code that leaves out each header invariant it does not
derive by itself. The rounds that find them walk the code with the products held
at each point (`siteHeaderWalk`), while the member's table is made afterwards,
of the code without those invariants, under the derivation of that code
(`siteDerivationFor`). Once a round finds no more, the walk leaves out the same
invariants at every header (`base_into`), so the two make the same states as far
as the two derivations agree at the local invariants with a certificate
(`ProductsAgree`, `walk_table`). Every invariant kept is then derived in the
state on entering the loop and in each next-header input of the table itself
(`kept_batches`), which is what a visit of the header asks (`kept_accepted`).

Without a scaled step in the code neither derivation reads a product, and the two
agree (`unscaled_agree`).
-/

@[expose] public section


namespace Kernel.SiteWithdrawal

open SoloTable (add untouched)

variable {σ : StateSetting} {src : Source} {fn : String} {m : SoloMember} {c : SrcCode (siteStateSetting src)}
  {final : List (SPt × Nat)} {before after : List SPt} {p : SPt}

/-! ## What the rounds leave out -/

theorem undrawn_adds (fuel : Nat) (dropped : List (SPt × Nat)) :
    Adds (candidates fn m c) dropped (undrawn src fn m c fuel dropped) := by
  induction fuel generalizing dropped with
  | zero => exact .refl _ _
  | succ fuel ih =>
    rw [undrawn]
    split
    · exact .refl _ _
    · exact (round_adds (fn := fn) (m := m) (c := c) dropped).trans (ih _)

theorem candidates_hold {x : SPt × Nat} (h : x ∈ candidates fn m c) : m.holds fn x.1 = true := by
  obtain ⟨⟨q, i⟩, _, h⟩ := List.mem_flatMap.mp h
  cases i with
  | header e acts info =>
    dsimp only at h
    split at h
    · rename_i mine
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact mine
    · cases h
  | _ => cases h

/-- A header without the invariants left out. -/
def cut (final : List (SPt × Nat)) (p : SPt) (i : Into σ SPt) : Into σ SPt :=
  match i with
  | .header e acts h => .header e acts { h with
      invariants := (h.invariants.zipIdx.filter fun x => !final.contains (p, x.2)).map (·.1) }
  | i => i

private theorem cut_all {e : SPt} {acts : List (Act σ)} {h : HeaderInfo}
    (none_ : ∀ x ∈ h.invariants.zipIdx, final.contains (p, x.2) = false) :
    Into.header e acts h = cut final p (.header e acts h) := by
  have all : (h.invariants.zipIdx.filter fun x => !final.contains (p, x.2)) = h.invariants.zipIdx :=
    List.filter_eq_self.mpr fun x mem => by rw [none_ x mem]; rfl
  have back : (h.invariants.zipIdx.filter fun x => !final.contains (p, x.2)).map (·.1) = h.invariants := by
    rw [all]
    exact List.zipIdx_map_fst 0 _
  exact (congrArg (fun xs => Into.header e acts { h with invariants := xs }) back).symm

private theorem find_mapped (G : Into σ SPt → Into σ SPt) (F : SPt × Into σ SPt → SPt × Into σ SPt)
    (key : ∀ x, (F x).1 = x.1) (each : ∀ i, (F (p, i)).2 = G i) (rest : G (.step p []) = .step p []) :
    ∀ table : List (SPt × Into σ SPt),
      (((table.map F).find? (·.1 == p)).map (·.2)).getD (.step p []) =
        G (((table.find? (·.1 == p)).map (·.2)).getD (.step p []))
  | [] => rest.symm
  | (q, i) :: table => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, key (q, i)]
    cases hit : q == p with
    | false => exact find_mapped G F key each rest table
    | true =>
      obtain rfl := eq_of_beq hit
      exact each i

theorem without_into (c : SrcCode σ) (final : List (SPt × Nat)) (p : SPt) :
    SymCode.into (c.without final) p = cut final p (SymCode.into c p) := by
  change (((c.without final).table.find? (·.1 == p)).map (·.2)).getD (.step p []) =
    cut final p (((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []))
  unfold SrcCode.without
  split
  · rename_i empty
    obtain rfl := List.isEmpty_iff.mp empty
    generalize ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = i
    cases i with
    | header e acts h => exact cut_all fun _ _ => rfl
    | _ => rfl
  · refine Eq.trans (congrArg (fun rows : List (SPt × Into σ SPt) =>
        ((rows.find? (·.1 == p)).map (·.2)).getD (.step p []))
      (List.map_congr_left (g := fun x : SPt × Into σ SPt => (x.1, cut final x.1 x.2)) ?_))
      (find_mapped (cut final p) (fun x => (x.1, cut final x.1 x.2)) (fun _ => rfl) (fun _ => rfl) rfl c.table)
    rintro ⟨q, i⟩ _
    cases i <;> rfl

theorem without_order (c : SrcCode σ) (final : List (SPt × Nat)) : (c.without final).order = c.order := by
  unfold SrcCode.without
  split <;> rfl

theorem without_nexts (c : SrcCode σ) (final : List (SPt × Nat)) : (c.without final).nexts = c.nexts := by
  unfold SrcCode.without
  split <;> rfl

/-! ## The walk of a round that finds no more -/

/-- On the way through such a round nothing more is left out. -/
theorem walk_failed (stable : underived src fn m c final = final) (order : c.order = before ++ after) :
    (siteHeaderWalk src fn m c final before).2.2 = final := by
  obtain ⟨xs, first, _⟩ := walk_adds (fn := fn) (m := m) (c := c) before ([], [], final)
  obtain ⟨ys, second, _⟩ := walk_adds (fn := fn) (m := m) (c := c) after (siteHeaderWalk src fn m c final before)
  have whole : after.foldl (headerWalker src fn m c) (siteHeaderWalk src fn m c final before) =
      siteHeaderWalk src fn m c final c.order := by
    unfold siteHeaderWalk
    rw [order, List.foldl_append]
  rw [whole] at second
  change (siteHeaderWalk src fn m c final before).2.2 = final ++ xs at first
  obtain ⟨zs, third⟩ : ∃ zs, underived src fn m c final = (siteHeaderWalk src fn m c final c.order).2.2 ++ zs :=
    ⟨_, rfl⟩
  rw [stable, second, first] at third
  have size := congrArg List.length third
  simp only [List.length_append] at size
  have none_ : xs = [] := List.length_eq_zero_iff.mp (by omega)
  rw [first, none_, List.append_nil]

/-- Where a header's base leaves out nothing more, it has the invariants of the
code without those left out. -/
theorem base_into {derives : SiteState src → Obligation → Bool} {states : List (SPt × SiteState src)}
    {i : Into (siteStateSetting src) SPt} (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (kept : (headerBase (src := src) fn m derives states final p i).2 = final) :
    (headerBase (src := src) fn m derives states final p i).1 = cut final p i := by
  cases i with
  | header e acts h =>
    unfold headerBase at kept ⊢
    dsimp only at kept ⊢
    split
    · rename_i idle
      refine cut_all fun x mem => ?_
      rcases Bool.or_eq_true_iff.mp idle with out | none_
      · cases found : final.contains (p, x.2) with
        | false => rfl
        | true =>
          have inside := mine _ (List.contains_iff_mem.mp found)
          rw [show m.holds fn p = true from inside] at out
          cases out
      · rw [List.isEmpty_iff.mp none_] at mem
        cases mem
    · rename_i active
      rw [ite_eq_right active, List.partition_eq_filter_filter] at kept
      rw [List.partition_eq_filter_filter]
      dsimp only at kept ⊢
      have none_ := List.eq_nil_iff_forall_not_mem.mp
        (List.append_cancel_left (kept.trans (List.append_nil final).symm))
      refine congrArg (fun xs : List (HeaderInvariant × Nat) =>
          Into.header e acts { h with invariants := xs.map (·.1) })
        (List.filter_congr fun x mem => ?_)
      obtain ⟨inv, k⟩ := x
      dsimp only
      cases gone : final.contains (p, k) with
      | true => rfl
      | false =>
        refine Classical.byContradiction fun bad => none_ (p, k) ?_
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(inv, k), List.mem_filter.mpr ⟨mem, ?_⟩, rfl⟩, by
          simp only [gone, Bool.not_false]⟩
        simp only [Function.comp_apply, gone, Bool.not_false, Bool.true_and] at bad ⊢
        rw [Bool.not_eq_true] at bad
        simp only [bad, Bool.not_false]
  | _ => rfl

/-! ## The two derivations -/

/-- An obligation that carries no certificate. -/
def Plain (o : Obligation) : Prop := ∀ k i s steps, o ≠ .holds k i s (some steps)

theorem with_plain (made : HeldProducts) (st : SiteState src) {o : Obligation} (plain : Plain o) :
    derivesWith src made st o = rowDerives st o := by
  cases o with
  | holds k i s steps =>
    cases steps with
    | none => rfl
    | some steps => exact absurd rfl (plain k i s steps)
  | _ => rfl

theorem site_plain (c : SrcCode (siteStateSetting src)) (st : SiteState src) {o : Obligation} (plain : Plain o) :
    siteDerivationFor src c st o = rowDerives st o := by
  cases o with
  | holds k i s steps =>
    cases steps with
    | none => rfl
    | some steps => exact absurd rfl (plain k i s steps)
  | _ => rfl

theorem selection_plain (k : PlaceKind) (i : Nat) (r : ScopedRead) : Plain (r.obligation k i) := by
  unfold ScopedRead.obligation
  split <;> exact nofun

/-- An obligation of a batch is one the invariant owes alone, but for its number. -/
theorem owed_alone {k : PlaceKind} {o : Obligation} : ∀ {ss : List Stated} {n : Nat}, o ∈ owedFrom k n ss →
    ∃ s ∈ ss, ∃ o' ∈ owedFrom k 0 [s], Plain o ∧ Plain o' ∧ ∀ st : SiteState src, rowDerives st o = rowDerives st o'
  | [], _, mem => by cases mem
  | s :: ss, n, mem => by
    rcases List.mem_append.1 mem with here | later
    · rcases List.mem_append.1 here with sel | last
      · obtain ⟨r, from_, rfl⟩ := List.mem_map.1 sel
        refine ⟨s, List.mem_cons_self, r.obligation k 0, List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨r, from_, rfl⟩)), selection_plain _ _ r, selection_plain _ _ r, fun st => ?_⟩
        unfold ScopedRead.obligation
        split <;> rfl
      · obtain rfl := List.mem_singleton.1 last
        exact ⟨s, List.mem_cons_self, .holds k 0 s none,
          List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), nofun, nofun, fun _ => rfl⟩
    · obtain ⟨s', among, rest⟩ := owed_alone later
      exact ⟨s', List.mem_cons_of_mem _ among, rest⟩

private theorem all_same {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: l, each => by
    rw [List.all_cons, List.all_cons, each x List.mem_cons_self,
      all_same fun y mem => each y (List.mem_cons_of_mem _ mem)]

/-- A transfer asks a derivation of an obligation with a certificate only at a
local invariant. -/
theorem transfer_agrees {derive derive' : SiteState src → Obligation → Bool} {lookup : SPt → Option (SiteState src)}
    {i : Into (siteStateSetting src) SPt} (plain : ∀ st o, Plain o → derive st o = derive' st o)
    (here : ∀ q acts inv site st steps, i = .invariant q acts inv site → lookup q = some st →
      inv.certificate = some steps →
      derive (siteActs st acts) (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps)) =
        derive' (siteActs st acts) (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps))) :
    siteTransfer derive lookup i = siteTransfer derive' lookup i := by
  cases i with
  | header q acts h =>
    have ends : ∀ (st : SiteState src) (x y : String),
        derive st (.holds .headerInvariant 0 (.rel (.cmp .le (.name x) (.name y))) none) =
          derive' st (.holds .headerInvariant 0 (.rel (.cmp .le (.name x) (.name y))) none) :=
      fun st x y => plain st _ nofun
    have batch : ∀ st : SiteState src, h.batch.all (derive st) = h.batch.all (derive' st) := fun st =>
      all_same fun o mem => by
        obtain ⟨_, _, _, _, owes, _⟩ := owed_alone (src := src) mem
        exact plain st o owes
    have same : ∀ st : SiteState src, header _ derive st h = header _ derive' st h := by
      intro st
      unfold header headerValues
      simp only [ends, batch]
    simp only [siteTransfer, siteTransferRule, same]
  | invariant q acts inv site =>
    cases found : lookup q with
    | none => simp only [siteTransfer, siteTransferRule, found, Option.map_none]
    | some st =>
      have all : (owedAtInvariant inv).all (derive (siteActs st acts)) =
          (owedAtInvariant inv).all (derive' (siteActs st acts)) := by
        refine all_same fun o mem => ?_
        rcases List.mem_append.1 mem with sel | last
        · obtain ⟨r, _, rfl⟩ := List.mem_map.1 sel
          exact plain _ _ (selection_plain _ _ r)
        · obtain rfl := List.mem_singleton.1 last
          cases cert : inv.certificate with
          | none => exact plain _ _ nofun
          | some steps => exact here q acts inv site st steps rfl found cert
      simp only [siteTransfer, siteTransferRule, found, Option.map_some, State.localInvariant, all]
  | _ => rfl

/-- Whether a row is a local invariant with a scaled step. -/
def scaledRow (x : SPt × Into σ SPt) : Bool :=
  match x.2 with
  | .invariant _ _ inv _ => (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false)
  | _ => false

/-- Whether a local invariant of the code has a scaled step. -/
def scaledCode (c : SrcCode σ) : Bool := c.table.any scaledRow

private theorem scaled_any {c : SrcCode σ} {f : SPt × Into σ SPt → Bool} (each : ∀ x, f x = scaledRow x) :
    c.table.any f = scaledCode c :=
  congrArg c.table.any (funext each)

/-- The products the walk of a round has at a point. -/
def walkMade (c : SrcCode (siteStateSetting src)) (states : List (SPt × SiteState src))
    (available : List (SPt × HeldProducts)) (i : Into (siteStateSetting src) SPt) : HeldProducts :=
  if scaledCode c then productsInto src states available i else []

/-- At each local invariant with a certificate, the derivation with the products
the walk has there answers as the derivation of the code does. The latter asks
it with the products of every point that has the same history, and where no step
is scaled with none. -/
def ProductsAgree (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src))
    (final : List (SPt × Nat)) : Prop :=
  ∀ before p after q acts inv site st steps, c.order = before ++ p :: after →
    SymCode.into (c.without final) p = .invariant q acts inv site →
    (siteHeaderWalk src fn m c final before).1.lookup q = some st → inv.certificate = some steps →
    derivesWith src (walkMade c (siteHeaderWalk src fn m c final before).1
        (siteHeaderWalk src fn m c final before).2.1 (.invariant q acts inv site)) (siteActs st acts)
        (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps)) =
      siteDerivationFor src (c.without final) (siteActs st acts)
        (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps))

private theorem listed_invariant {c : SrcCode σ} {q : SPt} {acts : List (Act σ)} {inv : LocalInvariant} {site : String}
    (edge : SymCode.into c p = .invariant q acts inv site) : (p, Into.invariant q acts inv site) ∈ c.table := by
  change ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = _ at edge
  cases found : c.table.find? (·.1 == p) with
  | none =>
    rw [found] at edge
    cases edge
  | some pair =>
    obtain ⟨r, i⟩ := pair
    have key : (r == p) = true := List.find?_some (p := fun x : SPt × Into σ SPt => x.1 == p) found
    obtain rfl := eq_of_beq key
    rw [found] at edge
    change i = _ at edge
    subst edge
    exact List.mem_of_find?_eq_some found

/-- Without a scaled step no derivation reads a product. -/
theorem unscaled_agree (none_ : scaledCode c = false) : ProductsAgree src fn m c final := by
  intro before p after q acts inv site st steps order edge look cert
  have edge' : SymCode.into c p = .invariant q acts inv site := by
    rw [without_into] at edge
    cases eq : SymCode.into c p with
    | invariant q' acts' inv' site' =>
      rw [eq] at edge
      exact edge
    | _ =>
      rw [eq] at edge
      cases edge
  have no : steps.any (fun | .scaled .. => true | _ => false) = false := by
    have one := List.any_eq_false.mp none_ _ (listed_invariant edge')
    change ¬ (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true at one
    rw [cert] at one
    exact Bool.eq_false_iff.mpr one
  unfold walkMade
  rw [none_, ite_eq_right Bool.false_ne_true]
  unfold siteDerivationFor
  dsimp only
  split
  · rename_i yes
    exact absurd (yes.symm.trans no) (by decide)
  · rfl

/-! ## The walk makes the member's table -/

theorem walk_snoc : siteHeaderWalk src fn m c final (before ++ [p]) =
    headerWalker src fn m c (siteHeaderWalk src fn m c final before) p := by
  unfold siteHeaderWalk
  rw [List.foldl_append]
  rfl

private theorem walker_some {s : HeaderWalkState src} {into : Into (siteStateSetting src) SPt}
    {lost : List (SPt × Nat)} {st : SiteState src}
    (base : headerBase (src := src) fn m (siteDerivationFor src c) s.1 s.2.2 p (SymCode.into c p) = (into, lost))
    (made : siteTransfer (derivesWith src (walkMade c s.1 s.2.1 into)) (fun q => s.1.lookup q) into = some st) :
    (headerWalker src fn m c s p).1 = (p, st) :: s.1 := by
  obtain ⟨states, available, failed⟩ := s
  dsimp only at base made
  unfold walkMade at made
  simp only [headerWalker]
  rw [base]
  dsimp only
  rw [scaled_any]
  · simp only [made]
  · rintro ⟨q, i⟩
    cases i with
    | invariant _ _ inv _ =>
      exact congrArg (List.any (inv.certificate.getD [])) (funext fun u => by cases u <;> rfl)
    | _ => rfl

private theorem walker_none {s : HeaderWalkState src} {into : Into (siteStateSetting src) SPt}
    {lost : List (SPt × Nat)}
    (base : headerBase (src := src) fn m (siteDerivationFor src c) s.1 s.2.2 p (SymCode.into c p) = (into, lost))
    (made : siteTransfer (derivesWith src (walkMade c s.1 s.2.1 into)) (fun q => s.1.lookup q) into = none) :
    (headerWalker src fn m c s p).1 = s.1 := by
  obtain ⟨states, available, failed⟩ := s
  dsimp only at base made
  unfold walkMade at made
  simp only [headerWalker]
  rw [base]
  dsimp only
  rw [scaled_any]
  · simp only [made]
  · rintro ⟨q, i⟩
    cases i with
    | invariant _ _ inv _ =>
      exact congrArg (List.any (inv.certificate.getD [])) (funext fun u => by cases u <;> rfl)
    | _ => rfl

private theorem step_same (s : HeaderWalkState src) (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (failed : s.2.2 = final)
    (next : (headerBase (src := src) fn m (siteDerivationFor src c) s.1 final p (SymCode.into c p)).2 = final)
    (here : ∀ q acts inv site st steps, SymCode.into (c.without final) p = .invariant q acts inv site →
      s.1.lookup q = some st → inv.certificate = some steps →
      derivesWith src (walkMade c s.1 s.2.1 (.invariant q acts inv site)) (siteActs st acts)
          (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps)) =
        siteDerivationFor src (c.without final) (siteActs st acts)
          (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps))) :
    (headerWalker src fn m c s p).1 = add (c.without final) (siteDerivationFor src (c.without final)) s.1 p := by
  have base : headerBase (src := src) fn m (siteDerivationFor src c) s.1 s.2.2 p (SymCode.into c p) =
      (SymCode.into (c.without final) p, final) := by
    rw [failed]
    exact Prod.ext ((base_into mine next).trans (without_into c final p).symm) next
  have same := transfer_agrees
    (derive := derivesWith src (walkMade c s.1 s.2.1 (SymCode.into (c.without final) p)))
    (derive' := siteDerivationFor src (c.without final)) (lookup := fun q => s.1.lookup q)
    (i := SymCode.into (c.without final) p)
    (fun st o plain => (with_plain _ st plain).trans (site_plain _ st plain).symm)
    (fun q acts inv site st steps edge look cert => by
      rw [edge]
      exact here q acts inv site st steps edge look cert)
  cases made : siteTransfer (siteDerivationFor src (c.without final)) (fun q => s.1.lookup q)
      (SymCode.into (c.without final) p) with
  | none =>
    rw [walker_none base (same.trans made)]
    unfold add
    rw [made]
  | some st =>
    rw [walker_some base (same.trans made)]
    unfold add
    rw [made]

private theorem walk_step (stable : underived src fn m c final = final)
    (mine : ∀ x ∈ final, m.holds fn x.1 = true) (agree : ProductsAgree src fn m c final)
    (order : c.order = before ++ p :: after) :
    (headerWalker src fn m c (siteHeaderWalk src fn m c final before) p).1 =
      add (c.without final) (siteDerivationFor src (c.without final)) (siteHeaderWalk src fn m c final before).1 p := by
  have failed := walk_failed stable order
  have next := walk_failed (before := before ++ [p]) (after := after) stable (order.trans (by simp))
  rw [walk_snoc, failures, failed] at next
  exact step_same _ mine failed next fun q acts inv site st steps => agree before p after q acts inv site st steps order

/-- The walk over some points makes the states that the table of the code without
those left out has of them. -/
theorem walk_table (stable : underived src fn m c final = final) (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (agree : ProductsAgree src fn m c final) : ∀ (xs before after : List SPt), c.order = before ++ (xs ++ after) →
      (siteHeaderWalk src fn m c final (before ++ xs)).1 =
        xs.foldl (add (c.without final) (siteDerivationFor src (c.without final)))
          (siteHeaderWalk src fn m c final before).1
  | [], before, after, _ => by
    rw [List.append_nil]
    rfl
  | p :: xs, before, after, order => by
    have rest := walk_table stable mine agree xs (before ++ [p]) after (by rw [order]; simp)
    rw [show before ++ [p] ++ xs = before ++ p :: xs by simp] at rest
    rw [rest, List.foldl_cons, walk_snoc, walk_step stable mine agree (after := xs ++ after) order]

/-- The whole walk makes the whole table. -/
theorem walk_whole (stable : underived src fn m c final = final) (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (agree : ProductsAgree src fn m c final) :
    (siteHeaderWalk src fn m c final c.order).1 =
      siteStatesOf (c.without final) (siteDerivationFor src (c.without final)) := by
  have whole := walk_table stable mine agree c.order [] [] (by simp)
  rw [List.nil_append] at whole
  rw [whole]
  change _ = (c.without final).order.foldl (add (c.without final) _) []
  rw [without_order]
  rfl

/-! ## What the table gives of the invariants kept -/

/-- **Each invariant a header keeps is derived in the table itself**, in the
state on entering the loop and in each next-header input. -/
theorem kept_batches {e : SPt} {acts : List (Act (siteStateSetting src))} {h info : HeaderInfo}
    (stable : underived src fn m c final = final) (mine : ∀ x ∈ final, m.holds fn x.1 = true)
    (agree : ProductsAgree src fn m c final) (ordered : SymCode.Ordered (c.without final))
    (inside : p ∈ c.order) (here : m.holds fn p = true) (edge : SymCode.into c p = .header e acts h)
    (kept : SymCode.into (c.without final) p = .header e acts info) :
    (∀ st, (siteStatesOf (c.without final) (siteDerivationFor src (c.without final))).lookup e = some st →
      ∀ o ∈ info.batch, siteDerivationFor src (c.without final) (baseBatchState (siteActs st acts) info) o = true) ∧
    ∀ q back, (q, back) ∈ SymCode.nextInputs (c.without final) p → ∀ st,
      (siteStatesOf (c.without final) (siteDerivationFor src (c.without final))).lookup q = some st →
      ∀ o ∈ info.batch, siteDerivationFor src (c.without final) (nextBatchState (siteActs st back) info) o = true := by
  obtain ⟨before, after, order⟩ := List.append_of_mem inside
  have whole := walk_whole stable mine agree
  have early : (siteHeaderWalk src fn m c final before).1.lookup e =
      (siteStatesOf (c.without final) (siteDerivationFor src (c.without final))).lookup e := by
    have order' : SymCode.order (c.without final) = before ++ p :: after := (without_order c final).trans order
    have unique := ordered.1
    have dep : e ∈ before := ordered.2.1 before p after order' e (by rw [kept]; exact List.mem_cons_self)
    rw [order', List.nodup_append] at unique
    have rest := walk_table stable mine agree (p :: after) before [] (by rw [order, List.append_nil])
    rw [← order, whole] at rest
    rw [rest]
    exact (untouched _ _ (p :: after) _ e fun mem => unique.2.2 e dep e mem rfl).symm
  rw [without_into, edge] at kept
  have shape : info = { h with
      invariants := (h.invariants.zipIdx.filter fun x => !final.contains (p, x.2)).map (·.1) } := by
    cases kept
    rfl
  have each : ∀ o ∈ info.batch, ∃ inv k, (inv, k) ∈ h.invariants.zipIdx ∧ (p, k) ∉ underived src fn m c final ∧
      ∃ o' ∈ ({ h with invariants := [inv] } : HeaderInfo).batch, Plain o ∧ Plain o' ∧
        ∀ st : SiteState src, rowDerives st o = rowDerives st o' := by
    intro o mem
    obtain ⟨s, among, o', owed, rest⟩ := owed_alone (src := src) mem
    obtain ⟨inv, listed, rfl⟩ := List.mem_map.1 among
    rw [shape] at listed
    obtain ⟨⟨inv', k⟩, one, rfl⟩ := List.mem_map.1 listed
    obtain ⟨item, left_⟩ := List.mem_filter.1 one
    refine ⟨inv', k, item, ?_, o', owed, rest⟩
    rw [stable]
    intro gone
    rw [List.contains_iff_mem.mpr gone] at left_
    cases left_
  have counted : info.counted = h.counted := by rw [shape]
  have base_ : ∀ s : SiteState src, baseBatchState s info = baseBatchState s h := by
    intro s
    rw [shape]
    rfl
  have next_ : ∀ s : SiteState src, nextBatchState s info = nextBatchState s h := by
    intro s
    rw [shape]
    rfl
  constructor
  · intro st look o mem
    obtain ⟨inv, k, item, left_, o', owed, plain, plain', same⟩ := each o mem
    obtain ⟨st', found, derived⟩ := base_checked order edge here item left_
    rw [early, look] at found
    obtain rfl := Option.some.inj found
    have one := List.all_eq_true.1 derived o' owed
    rw [site_plain _ _ plain'] at one
    rw [site_plain _ _ plain, base_, same]
    exact one
  · intro q back mem_ st look o mem
    obtain ⟨inv, k, item, left_, o', owed, plain, plain', same⟩ := each o mem
    have from_ : (q, back) ∈ (c.nexts.lookup p).getD [] := by
      rw [← without_nexts c final]
      exact mem_
    obtain ⟨st', found, derived⟩ := next_checked (listed_header edge) here item left_ from_
    rw [whole, look] at found
    obtain rfl := Option.some.inj found
    have one := List.all_eq_true.1 derived o' owed
    rw [site_plain _ _ plain'] at one
    rw [site_plain _ _ plain, next_, same]
    exact one

/-- Where every obligation of the batch is derived at each input, none is
rejected. -/
theorem accepted_of {σ : StateSetting} {derive : State σ → Obligation → Bool} {info : HeaderInfo}
    {enter : State σ} {nexts : List (State σ)}
    (base : ∀ o ∈ info.batch, derive (baseBatchState enter info) o = true)
    (next : ∀ s ∈ nexts, ∀ o ∈ info.batch, derive (nextBatchState s info) o = true) :
    headerRejection derive info enter nexts = none := by
  unfold headerRejection
  dsimp only
  refine List.findSome?_eq_none_iff.mpr fun s mem => ?_
  have all : ∀ o ∈ info.batch, derive s o = true := by
    rcases List.mem_cons.1 mem with rfl | mem
    · exact base
    · obtain ⟨t, among, rfl⟩ := List.mem_map.1 mem
      exact next t among
  have found : info.batch.find? (fun o => !derive s o) = none :=
    List.find?_eq_none.mpr fun o mem => by rw [all o mem]; exact Bool.false_ne_true
  change (info.batch.find? fun o => !derive s o).map _ = none
  rw [found]
  rfl

/-! ## The code a member is entered in -/

/-- The code of a member entered alone leaves out what its rounds end with. -/
theorem entered_without (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src)) :
    enterAlone src fn c m = (m.code fn c).without
      (undrawn src fn m (m.code fn c) (innerInvariants fn m (m.code fn c) + 1) []) := by
  unfold enterAlone
  dsimp only
  cases count : innerInvariants fn m (m.code fn c) with
  | zero =>
    obtain ⟨extra, eq, valid⟩ := undrawn_adds (src := src) (fn := fn) (m := m) (c := m.code fn c) 1 []
    have none_ : candidates fn m (m.code fn c) = [] := List.length_eq_zero_iff.mp (count_candidates.trans count)
    have empty : extra = [] := List.eq_nil_iff_forall_not_mem.mpr fun x mem => by
      have inside := (valid x mem).1
      rw [none_] at inside
      cases inside
    change _ = (m.code fn c).without (undrawn src fn m (m.code fn c) 1 [])
    rw [eq, empty]
    rfl
  | succ n => rfl

private theorem dropped_inside (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src)) :
    ∀ x ∈ undrawn src fn m (m.code fn c) (innerInvariants fn m (m.code fn c) + 1) [],
      m.holds fn x.1 = true := by
    intro x mem
    obtain ⟨extra, eq, valid⟩ := undrawn_adds (src := src) (fn := fn) (m := m) (c := m.code fn c)
      (innerInvariants fn m (m.code fn c) + 1) []
    rw [eq, List.nil_append] at mem
    exact candidates_hold (valid x mem).1

/-- The statement redirects only its own entry. Its rounds can drop
invariants only at headers inside that statement. -/
theorem statement_before (src : Source) (fn : String) (c : SrcCode (siteStateSetting src))
    (first here : SPos) (q : SPt) (before : first ≠ here → q ≠ { fn, pos := here })
    (outside : ∀ e acts h, SymCode.into c q = .header e acts h →
      (SoloMember.statement first here).holds fn q = false) :
    let d := enterAlone src fn c (.statement first here)
    d.order = c.order ∧ SymCode.into d q = SymCode.into c q := by
  let m := SoloMember.statement first here
  have base : (m.code fn c).order = c.order ∧ SymCode.into (m.code fn c) q = SymCode.into c q := by
    by_cases different : first = here
    · simp [m, SoloMember.code, different]
    · have ne := before different
      simp only [m, SoloMember.code, beq_eq_false_iff_ne.mpr different, Bool.false_eq_true, ↓reduceIte]
      refine ⟨True.intro, ?_⟩
      let edit := fun x : SPt × Into (siteStateSetting src) SPt =>
        (x.1, if x.1 == ({ fn, pos := here } : SPt) then Into.step { fn, pos := first } [] else x.2)
      exact find_mapped (p := q) id edit (fun _ => rfl)
        (fun i => by simp [edit, ne]) rfl c.table
  change (enterAlone src fn c m).order = c.order ∧ SymCode.into (enterAlone src fn c m) q = _
  rw [entered_without, without_order, without_into, base.1, base.2]
  refine ⟨rfl, ?_⟩
  cases eq : SymCode.into c q with
  | header e acts h =>
    apply Eq.symm
    apply cut_all
    intro x _
    apply Bool.eq_false_iff.mpr
    intro hit
    have inside := dropped_inside src fn m c (q, x.2) (List.contains_iff_mem.mp hit)
    exact Bool.false_ne_true ((outside e acts h eq).symm.trans inside)
  | _ => rfl

#print axioms statement_before

/-- **A header inside a member rejects nothing it keeps.** The states are those
of the member's own table. -/
theorem kept_accepted {c : SrcCode (siteStateSetting src)} {e : SPt} {acts : List (Act (siteStateSetting src))}
    {info : HeaderInfo} {st : SiteState src} {nexts : List (SiteState src)}
    (agree : ProductsAgree src fn m (m.code fn c)
      (undrawn src fn m (m.code fn c) (innerInvariants fn m (m.code fn c) + 1) []))
    (ordered : SymCode.Ordered (enterAlone src fn c m)) (inside : p ∈ (enterAlone src fn c m).order)
    (here : m.holds fn p = true) (edge : SymCode.into (enterAlone src fn c m) p = .header e acts info)
    (at_ : (siteStatesOf (enterAlone src fn c m) (siteDerivationFor src (enterAlone src fn c m))).lookup e = some st)
    (from_ : ∀ s ∈ nexts, ∃ q back t, (q, back) ∈ SymCode.nextInputs (enterAlone src fn c m) p ∧
      (siteStatesOf (enterAlone src fn c m) (siteDerivationFor src (enterAlone src fn c m))).lookup q = some t ∧
      s = siteActs t back) :
    headerRejection (siteDerivationFor src (enterAlone src fn c m)) info (siteActs st acts) nexts = none := by
  rw [entered_without] at ordered inside edge at_ from_ ⊢
  have stable := headers_stable src fn m (m.code fn c) []
  have mine := dropped_inside src fn m c
  obtain ⟨h, raw⟩ : ∃ h, SymCode.into (m.code fn c) p = .header e acts h := by
    have whole := edge
    rw [without_into] at whole
    cases eq : SymCode.into (m.code fn c) p with
    | header e' acts' h' =>
      rw [eq] at whole
      cases whole
      exact ⟨h', rfl⟩
    | _ =>
      rw [eq] at whole
      cases whole
  rw [without_order] at inside
  have batches := kept_batches stable mine agree ordered inside here raw edge
  refine accepted_of (batches.1 st at_) fun s mem => ?_
  obtain ⟨q, back, t, listed, found, rfl⟩ := from_ s mem
  exact batches.2 q back listed t found

#print axioms walk_whole
#print axioms kept_accepted

end Kernel.SiteWithdrawal
