import Whitefoot.SyntaxProof.DeliveryTrees
import Whitefoot.DescribeProof.Expressions.Guards
import Whitefoot.DescribeProof.KnownReferents.AtomicSyntax

/-!
# A guard belongs to the inner reading (#2225)

The first statement in a block shares its position with the enclosing
guard. Separate occurrences by their source tokens, including when their
names and expressions have identical spelling.
-/

namespace Kernel.DescribeProof
namespace GuardTokens

open RootTypes StatementNodes

private def segment (kind : RecordKind) (bs : Bytes) (p : Nat × Nat) :=
  judgeSegment kind p.1 ((bs.drop p.1).take (p.2 - p.1))

private theorem ordered (kind : RecordKind) (bs : Bytes) (ss : List (Nat × Nat))
    (pass : ∀ r ∈ ss.map (segment kind bs), r.1 = [])
    (link : ∀ i, i + 1 < ss.length → (ss.getD i (0, 0)).2 = (ss.getD (i + 1) (0, 0)).1)
    (width : ∀ p ∈ ss, p.1 ≤ p.2) (lo : Nat) (first : ∀ p, ss.head? = some p → lo ≤ p.1) :
    let ts := (ss.map (segment kind bs)).flatMap (·.2)
    (∀ t ∈ ts, lo ≤ t.start ∧ t.start < t.stop) ∧ ts.Nodup := by
  induction ss generalizing lo with
  | nil => simp
  | cons p ps ih =>
    have ok := pass _ (List.mem_map_of_mem List.mem_cons_self)
    have formed := (RenderInv.judgeSegment_pass (kind := kind) (pos := p.1)
      (bs := (bs.drop p.1).take (p.2 - p.1)) ok).1
    obtain ⟨placed, sorted, _⟩ := lexLossless _ _ _ formed
    have after : ∀ q, ps.head? = some q → p.2 ≤ q.1 := by
      intro q eq
      cases ps with
      | nil => cases eq
      | cons r rs =>
        cases eq
        exact Nat.le_of_eq (link 0 (by simp))
    obtain ⟨later, distinct⟩ := ih (fun r hr => pass r (List.mem_cons_of_mem _ hr))
      (fun i hi => link (i+1) (by simpa using hi)) (fun r hr => width r (List.mem_cons_of_mem _ hr)) p.2 after
    have bounds : ∀ t ∈ (segment kind bs p).2, lo ≤ t.start ∧ t.start < t.stop ∧ t.stop ≤ p.2 := by
      intro t ht
      obtain ⟨start, pos, stop, _⟩ := placed t ht
      have lower := first p rfl
      have w := width p List.mem_cons_self
      rw [List.length_take] at stop
      omega
    have uniq : (segment kind bs p).2.Nodup := by
      have aux : ∀ l : List Tok, (∀ t ∈ l, t.start < t.stop) →
          l.Pairwise (fun a b => a.stop ≤ b.start) → l.Nodup := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          intro pos order
          obtain ⟨before, rest⟩ := List.pairwise_cons.mp order
          exact List.nodup_cons.mpr ⟨fun h => Nat.not_le_of_gt (pos t List.mem_cons_self) (before t h),
            ih (fun x hx => pos x (List.mem_cons_of_mem _ hx)) rest⟩
      exact aux _ (fun t ht => (bounds t ht).2.1) sorted
    simp only [List.map_cons, List.flatMap_cons]
    constructor
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact ⟨(bounds t h).1, (bounds t h).2.1⟩
      · exact ⟨Nat.le_trans (first p rfl) (Nat.le_trans (width p List.mem_cons_self) (later t h).1), (later t h).2⟩
    · rw [List.Nodup, List.pairwise_append]
      refine ⟨uniq, distinct, ?_⟩
      intro t ht u hu same
      subst u
      exact Nat.not_le_of_gt (bounds t ht).2.1 (Nat.le_trans (bounds t ht).2.2 (later t hu).1)

def Unique (s : Tree) := s.tokens.Nodup ∧ ∀ t ∈ s.tokens, t.start < t.stop

theorem down : Down Unique := by
  intro n k h hk
  cases n with
  | leaf => cases hk
  | node name ks =>
    have part : k.tokens.Sublist (Tree.tokensList ks) := by
      obtain ⟨as, bs, rfl⟩ := List.append_of_mem hk
      rw [Tree.tokensList_append, Tree.tokensList]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    exact ⟨h.1.sublist part, fun t ht => h.2 t (part.subset ht)⟩

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {s g : Tree}

theorem unique (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (hs : stmtAt f.body q = some s) : Unique s.stmt := by
  obtain ⟨d, hd, _, rfl⟩ := reads.functions f hf
  obtain ⟨kind, bs, tree, toks, judged, item, hi, hdi⟩ := reads.derived d hd
  obtain ⟨all, flat, derived⟩ := RenderInv.judgeRecord_derived judged
  have same := ((recognitionExact kind.start toks).1 (RenderInv.start_isSome kind) tree derived).2
  obtain ⟨_, _, _, link, strict⟩ := segmentsPartition kind bs
  have width : ∀ p ∈ segments kind bs, p.1 ≤ p.2 := by
    by_cases empty : bs = []
    · subst bs
      simp [segments]
    · exact fun p hp => Nat.le_of_lt (strict empty p hp)
  have ord := ordered kind bs (segments kind bs) all link width 0 (fun _ _ => Nat.zero_le _)
  have root : Unique tree := by
    unfold Unique
    rw [same, ← flat]
    exact ⟨ord.2, fun t ht => (ord.1 t ht).2⟩
  have decl := down _ _ (down _ _ root hi) hdi
  refine down_stmt down (down_stmtAt down ?_ hs)
  intro x hx
  exact down_first down decl (List.mem_filter.mp hx).1

private theorem subset {p : Tree} {ks : List Tree} (h : ks ⊆ p.kids) {t : Tok}
    (mem : t ∈ Tree.tokensList ks) : t ∈ p.tokens := by
  obtain ⟨k, hk, ht⟩ := DeliveryProof.mem_tokensList.mp mem
  cases p with
  | leaf => exact False.elim (List.not_mem_nil (h hk))
  | node => exact DeliveryProof.mem_tokensList.mpr ⟨k, h hk, ht⟩

/-- The synthetic ampersand of a run borrow has zero width. -/
theorem original_source {e : Tree} (mem : e ∈ sourceTrees g) {t : Tok} (pos : t.start < t.stop)
    (hit : t ∈ e.tokens) : t ∈ g.tokens := by
  let ns := ownNodes true ((g.tokens.length + 1) * 128) g
  have formed : ∀ w ∈ (ns.filter (·.prod == "place")).flatMap runsWithin, t ∈ w.tokens → t ∈ g.tokens := by
    intro w hw ht
    obtain ⟨p, hp, runs⟩ := List.mem_flatMap.mp hw
    unfold runsWithin at runs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp runs
    exact desc_tokens (own_desc (List.mem_filter.mp hp).1) (subset (List.take_sublist _ _).subset ht)
  have atom : ∀ a ∈ (ns.filter fun n => n.prod == "atom" || n.prod == "call").map atomExpr ++
      ((ns.filter (·.prod == "place")).flatMap runsWithin).map borrowOf, t ∈ a.tokens → t ∈ g.tokens := by
    intro a ha ht
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
      exact desc_tokens (own_desc (List.mem_filter.mp hn).1) (by simpa [atomExpr, Tree.tokens, Tree.tokensList] using ht)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      simp only [borrowOf, Tree.tokens, Tree.tokensList, List.append_nil] at ht
      change t ∈ { shape := Shape.lower, text := "&", start := 0, stop := 0 } :: w.tokens at ht
      rcases List.mem_cons.mp ht with rfl | tail
      · exact absurd pos (by decide)
      · exact formed w hw tail
  unfold sourceTrees statementParts at mem
  dsimp only at mem
  simp only [List.mem_append] at mem
  rcases mem with (((h | h) | h) | h) | h
  · exact desc_tokens (own_desc (List.mem_filter.mp h).1) hit
  · exact atom _ (List.mem_append_left _ h) hit
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact desc_tokens (own_desc (List.mem_filter.mp hp).1) (by simpa [placeExpr, Tree.tokens, Tree.tokensList] using hit)
  · exact atom _ (List.mem_append_right _ h) hit
  · obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp h
    obtain ⟨run, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold borrowedRun at hr
    split at hr
    · next _ p kids =>
      rw [run_base hr] at hit
      have base : t ∈ p.tokens := subset (List.dropLast_sublist _).subset (by
        simpa [placeExpr, Tree.tokens, Tree.tokensList] using hit)
      apply atom a ha
      cases a with
      | leaf => cases kids
      | node name ks =>
        change ks = _ at kids
        subst ks
        simp [Tree.tokens, Tree.tokensList, base]
    · cases hr

theorem original {e : Tree} (mem : e ∈ typedTrees g) {t : Tok} (pos : t.start < t.stop)
    (hit : t ∈ e.tokens) : t ∈ g.tokens := by
  rcases typedTrees_cases mem with h | ⟨p, rfl, _, _, hp⟩
  · exact original_source h pos hit
  · simp only [borrowOf, Tree.tokens, Tree.tokensList, List.append_nil] at hit
    change t ∈ { shape := Shape.lower, text := "&", start := 0, stop := 0 } :: p.tokens at hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact absurd pos (by decide)
    · exact original_source hp pos (by simpa [placeExpr, Tree.tokens, Tree.tokensList] using tail)

private theorem firstChild : ∀ (pos : SPos) (body : List Tree) {u v : Tree},
    stmtAt body pos = some u → stmtAt body (pos ++ [0, 0]) = some v →
    ∃ b ∈ blocksOf u, v ∈ b
  | [], _, _, _, h, _ => by cases h
  | [i], body, u, v, h, child => by
    change body[i]? = some u at h
    simp only [List.cons_append, List.nil_append, stmtAt, h] at child
    split at child
    · next b hb => exact ⟨b, List.mem_of_getElem? hb, List.mem_of_getElem? child⟩
    · cases child
  | i :: j :: rest, body, u, v, h, child => by
    simp only [List.cons_append, stmtAt] at h child
    split at h
    · next x hx =>
      rw [hx] at child
      split at h
      · next b hb =>
        simp only [hb] at child
        exact firstChild rest b h child
      · cases h
    · cases h

private theorem siblings {ks : List Tree} {a b : Tree} {t : Tok}
    (nd : (Tree.tokensList ks).Nodup) (ha : a ∈ ks) (hb : b ∈ ks)
    (ta : t ∈ a.tokens) (tb : t ∈ b.tokens) : a = b := by
  induction ks with
  | nil => cases ha
  | cons k ks ih =>
    rw [Tree.tokensList, List.Nodup, List.pairwise_append] at nd
    rcases List.mem_cons.mp ha with rfl | left <;> rcases List.mem_cons.mp hb with rfl | right
    · rfl
    · exact (nd.2.2 t ta t (DeliveryProof.mem_tokensList.mpr ⟨_, right, tb⟩) rfl).elim
    · exact (nd.2.2 t tb t (DeliveryProof.mem_tokensList.mpr ⟨_, left, ta⟩) rfl).elim
    · exact ih nd.2.1 left right

theorem apart (nd : Unique s.stmt) (found : atomicGuard? s = some g)
    {t : Tok} (hit : t ∈ g.tokens) : t ∉ (beforeGuard s).tokens := by
  let test := fun k : Tree => !k.isLeafOf "when"
  have cut : (Tree.tokensList (s.stmt.kids.takeWhile test) ++
      Tree.tokensList (s.stmt.kids.dropWhile test)).Nodup := by
    rw [← Tree.tokensList_append, List.takeWhile_append_dropWhile]
    have all := nd.1
    generalize s.stmt = tree at all ⊢
    cases tree with
    | leaf => simp [Tree.kids, Tree.tokensList]
    | node => exact all
  have mem : g ∈ s.stmt.kids.dropWhile test := by
    unfold atomicGuard? at found
    split at found
    · next eq =>
      cases found
      unfold test
      rw [eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · cases found
  exact fun h => (List.pairwise_append.mp cut).2.2 t h t
    (DeliveryProof.mem_tokensList.mpr ⟨_, mem, hit⟩) rfl

theorem positions (reads : StateReading src prm sp bound) : GuardPositions src := by
  intro fn hf pos stmt hs kind e found outside
  have test : atomicGuard? stmt = some e := by
    unfold atomicGuard? at found ⊢
    rw [stmt_same (s := stmt.stmt) (by rw [kind]; decide)] at found
    exact found
  obtain ⟨seen, prod⟩ := KnownReferents.guard_seen reads hf hs kind found
  have nonempty : e.tokens ≠ [] := by
    obtain ⟨ks, rfl⟩ := node_of prod (by decide)
    obtain ⟨pr, hp, shape⟩ := seen.derived.self
    intro nil
    have empty := DeliveryProof.null_of (.ref hp shape) (by
      change Tree.tokens _ ++ [] = []
      rw [nil, List.append_nil])
    exact absurd empty (by decide)
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ nonempty
  have nd := unique reads hf hs
  have hit := desc_tokens (show DeliveryProof.Desc e stmt.stmt from by
    have mem := guard_kid test
    generalize stmt.stmt = tree at mem ⊢
    cases tree with
    | leaf => cases mem
    | node => exact .kid mem (.refl _)) ht
  have positive := nd.2 t hit
  unfold typedExprs statementsOf at outside
  obtain ⟨⟨q, s⟩, mem, outer⟩ := List.mem_flatMap.mp outside
  obtain ⟨_, _, at_⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, at_, eq⟩ := Option.map_eq_some_iff.mp at_
  cases eq
  rcases List.mem_append.mp outer with outer | outer
  · obtain ⟨_, typed, same⟩ := List.mem_map.mp outer
    cases same
    have eq := Option.some.inj (at_.symm.trans hs)
    subst stmt
    exact apart nd test ht (original typed positive ht)
  · obtain ⟨parent, hg, outer⟩ := List.mem_flatMap.mp outer
    obtain ⟨_, typed, same⟩ := List.mem_map.mp outer
    cases same
    have guard := Option.mem_toList.mp hg
    obtain ⟨b, hb, child⟩ := firstChild _ _ at_ hs
    have atomic : s.stmt.prod = "atomic_stmt" := by
      have member : s.stmt.prod ∈ guardNames := by
        apply Classical.byContradiction
        intro no
        have gone : (s.stmt.kids ++ []).dropWhile (fun k : Tree => !k.isLeafOf "when") =
            [].dropWhile (fun k : Tree => !k.isLeafOf "when") :=
          List.dropWhile_append_of_pos (fun k hk => by simp [no_when (stmt_derived reads hf at_) no k hk])
        rw [List.append_nil, List.dropWhile_nil] at gone
        unfold atomicGuard? at guard
        rw [gone] at guard
        cases guard
      simp only [guardNames, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with yes | bad | bad
      · exact yes
      all_goals simp [blocksOf, valueForm?, formBlocks, bad] at hb
    have inside : stmt ∈ s.stmt.kids := by
      have one : blocksOf s = [(bracedBlocks s.stmt.kids).headD []] := by
        simp [blocksOf, valueForm?, formBlocks, atomic]
      rw [one] at hb
      cases List.mem_singleton.mp hb
      cases eq : bracedBlocks s.stmt.kids with
      | nil => rw [eq] at child; cases child
      | cons l ls =>
        rw [eq] at child
        exact DeliveryProof.mem_bracedBlocks (by rw [eq]; exact List.mem_cons_self) child
    have other : atomicGuard? s.stmt = some parent := by
      unfold atomicGuard? at guard ⊢
      rw [stmt_same (s := s.stmt) (by rw [atomic]; decide)]
      exact guard
    have name := (KnownReferents.guard_seen reads hf at_ atomic other).2
    have nodup : (Tree.tokensList s.stmt.kids).Nodup := by
      have all := (unique reads hf at_).1
      obtain ⟨ks, k⟩ := node_of atomic (by decide)
      rw [k] at all ⊢
      exact all
    have token : t ∈ stmt.tokens :=
      down_stmt (C := fun a => ∀ x ∈ a.tokens, x ∈ stmt.tokens)
        (fun a k h hk x hx => h x (subset (p := a) (ks := [k]) (by simpa using hk)
          (DeliveryProof.mem_tokensList.mpr ⟨_, List.mem_cons_self, hx⟩))) (n := stmt) (fun _ h => h) t hit
    have equal := siblings nodup inside (guard_kid guard) token (original typed positive ht)
    rw [equal, stmt_same (s := parent) (by rw [name]; decide), name] at kind
    contradiction

private theorem body_not_place {a p : Tree} (D : Each RootTypes.Derived a)
    (kind : a.prod = "atomic_stmt") {b : List Tree} (hb : b ∈ bracedBlocks a.kids)
    (hp : p ∈ b) : p.prod ≠ "place" := by
  intro place
  obtain ⟨ks, rfl⟩ := node_of kind (by decide)
  obtain ⟨pr, hpr, shape⟩ := D.self
  rw [DeliveryProof.rhs_of DeliveryProof.chk_atomic hpr] at shape
  obtain ⟨head, body, rfl, pre, tail⟩ := DeliveryProof.inv_seqApp shape
  have skip : DeliveryProof.NoOpen head := by
    intro k hk t eq
    subst k
    exact shapes_spell DeliveryProof.sat_brace pre (by decide) t hk
      (D.kid (k := .leaf t) (List.mem_append_left _ hk)).self
  change b ∈ bracedBlocks (head ++ body) at hb
  rw [DeliveryProof.bracedBlocks_eq, DeliveryProof.bbFrom_skip _ _ skip,
    ← DeliveryProof.bracedBlocks_eq] at hb
  obtain ⟨_, rfl⟩ := node_of place (by decide)
  exact absurd (DeliveryProof.kid_ref tail (DeliveryProof.mem_bracedBlocks hb hp)) (by decide)

/-- The map and the key set a place ends in are written within it. -/
private theorem placed_tokens {whole map step set p : Tree} (last : placedLast? whole = some (map, step, set))
    (part : p = map ∨ p = set) {t : Tok} (hit : t ∈ p.tokens) : t ∈ (placeExpr whole).tokens := by
  suffices t ∈ whole.tokens by simpa [placeExpr, Tree.tokens, Tree.tokensList] using this
  unfold placedLast? at last
  split at last
  · rename_i s end_
    split at last
    · rename_i ks _ kids
      simp only [Option.some.injEq, Prod.mk.injEq] at last
      obtain ⟨one, _, two⟩ := last
      rcases part with eq | eq
      · rw [eq, ← one] at hit
        exact subset (List.dropLast_sublist _).subset hit
      · rw [eq, ← two] at hit
        have inner : t ∈ s.tokens := by
          refine subset (ks := [.node "atom" [.node "place" ks]]) ?_
            (by simpa [Tree.tokens, Tree.tokensList] using hit)
          rw [kids]
          intro k hk
          rw [List.mem_singleton.mp hk]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        refine subset (ks := [s]) ?_ (by simpa [Tree.tokensList] using inner)
        intro k hk
        rw [List.mem_singleton.mp hk]
        exact List.mem_of_getLast? end_
    · cases last
  · cases last

/-- The inner position includes the first statement as well as the guard.
Neither can contribute a typed expression that holds the original handle. -/
private theorem holder_not_inner (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (hs : stmtAt f.body q = some s) (kind : s.stmt.prod = "atomic_stmt")
    {p e : Tree} (target : p ∈ (atomicTargets s.stmt).map (·.2))
    (holds : ∀ t ∈ p.tokens, t ∈ e.tokens) : (q ++ [0, 0], e) ∉ typedExprs f := by
  obtain ⟨inside, place⟩ := KnownReferents.target_place target
  rw [stmt_same (s := s.stmt) (by rw [kind]; decide)] at inside
  have seen := (KnownReferents.handle_seen reads hf hs kind target).1
  have nonempty : p.tokens ≠ [] := by
    obtain ⟨ks, rfl⟩ := node_of place (by decide)
    obtain ⟨pr, hp, shape⟩ := seen.derived.self
    intro nil
    have empty := DeliveryProof.null_of (.ref hp shape) (by
      change Tree.tokens _ ++ [] = []
      rw [nil, List.append_nil])
    exact absurd empty (by decide)
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ nonempty
  have nd := unique reads hf hs
  have positive := (down _ _ nd inside).2 t ht
  have hit : t ∈ e.tokens := holds t ht
  have nodup : (Tree.tokensList s.stmt.kids).Nodup := by
    have all := nd.1
    obtain ⟨ks, k⟩ := node_of kind (by decide)
    rw [k] at all ⊢
    exact all
  intro inner
  unfold typedExprs statementsOf at inner
  obtain ⟨⟨pos, child⟩, mem, expr⟩ := List.mem_flatMap.mp inner
  obtain ⟨_, _, at_⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, at_, eq⟩ := Option.map_eq_some_iff.mp at_
  cases eq
  rcases List.mem_append.mp expr with expr | expr
  · obtain ⟨_, typed, same⟩ := List.mem_map.mp expr
    cases same
    obtain ⟨b, hb, member⟩ := firstChild _ _ hs at_
    have block : b ∈ bracedBlocks s.stmt.kids := by
      have one : blocksOf s = [(bracedBlocks s.stmt.kids).headD []] := by
        simp [blocksOf, valueForm?, formBlocks, kind]
      rw [one] at hb
      cases List.mem_singleton.mp hb
      cases eq : bracedBlocks s.stmt.kids with
      | nil => rw [eq] at member; cases member
      | cons l ls => exact List.mem_cons_self
    have tok : t ∈ child.stmt.tokens :=
      subset (List.takeWhile_sublist _).subset (original typed positive hit)
    have token : t ∈ child.tokens :=
      down_stmt (C := fun a => ∀ x ∈ a.tokens, x ∈ child.tokens)
        (fun a k h hk x hx => h x (subset (p := a) (ks := [k]) (by simpa using hk)
          (DeliveryProof.mem_tokensList.mpr ⟨_, List.mem_cons_self, hx⟩))) (n := child) (fun _ h => h) t tok
    have equal := siblings nodup inside (DeliveryProof.mem_bracedBlocks block member) ht token
    exact body_not_place (stmt_derived reads hf hs) kind block member (equal ▸ place)
  · obtain ⟨g, hg, expr⟩ := List.mem_flatMap.mp expr
    obtain ⟨_, typed, same⟩ := List.mem_map.mp expr
    have guard := Option.mem_toList.mp hg
    have posEq : pos = q := List.append_cancel_right (congrArg Prod.fst same)
    subst pos
    have eq := Option.some.inj (at_.symm.trans hs)
    subst child
    have other : atomicGuard? s.stmt = some g := by
      unfold atomicGuard? at guard ⊢
      rw [stmt_same (s := s.stmt) (by rw [kind]; decide)]
      exact guard
    have name := (KnownReferents.guard_seen reads hf hs kind other).2
    cases same
    have equal := siblings nodup inside (guard_kid guard) ht (original typed positive hit)
    rw [equal, name] at place
    contradiction

/-- A handle the inner reading walks has no steps: it is no place typed there,
and neither the map nor the key set of one. -/
theorem target_not_inner (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (hs : stmtAt f.body q = some s) (kind : s.stmt.prod = "atomic_stmt")
    {p : Tree} (target : p ∈ (atomicTargets s.stmt).map (·.2)) (walk : Walked f (q ++ [0, 0]) id p) :
    barePlace p = true := by
  rcases walk with typed | bare | ⟨whole, step, set, typed, last⟩
  · exact (holder_not_inner reads hf hs kind target
      (fun t ht => by simpa [placeExpr, Tree.tokens, Tree.tokensList] using ht) typed).elim
  · exact bare
  · exact (holder_not_inner reads hf hs kind target (fun _ ht => placed_tokens last (.inl rfl) ht) typed).elim

end GuardTokens

theorem guardPositions_of_reads (R : Reader) (src : SourceProgram) (reads : R.Reads src) :
    GuardPositions (R.source src) := GuardTokens.positions reads

/-- The guard walk needs only the common expression hypotheses. -/
theorem guards_of_reads (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic) :
    EveryDescribed GuardsTake :=
  guards_taken places forms entries selections covered formed typed ways selects refs known led keys others guardPositions_of_reads

end Kernel.DescribeProof
