module

public import Whitefoot.BodyPositions
public import Whitefoot.DescribeProof.KnownReferents.Transfers
public import Whitefoot.DescribeProof.RootTypes.Backed
public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.DescribeProof.RootTypes.Roots

/-!
# Which bindings hold one reference, from the source (part L8, #2193)

`Points` forgets only the position at which `referentAt` finds a whole root.
`origin` recovers the parameter, atomic binding or ordinary declaration
that introduced the reference. Copies carry the same root, and following a
copy back to a parameter shows that the parameter itself is never rebound.
`sourceFixes` uses the unique statement that introduces a local binding to
give its version a single name, even when the statement runs in a loop.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet Introduces source_of empty_below stmt_same stmt_derived let_shape let_binds)
open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {r R : String} {q : SPos} {s : Tree}

/-! ## Following the chain of copies -/

def Points (f : SourceFn) (r R : String) : Prop := ∃ q, referentAt f q r = some R

def Stable (f : SourceFn) (r : String) : Prop := rebindsRoot f (fnPositions f) r = false

/-- An extra step allowed in following the source keeps every answer. -/
theorem within_more (f : SourceFn) : ∀ (n : Nat) (q : SPos) (r : String) (p : ReferentPlace),
    referentWithin f (fnPositions f) n q r = some p →
      referentWithin f (fnPositions f) (n + 1) q r = some p := by
  intro n
  induction n with
  | zero => intro q r p h; unfold referentWithin at h; cases h
  | succ n ih =>
    intro q r p h
    rw [referentWithin] at h ⊢
    obtain ⟨stable, h⟩ := RootTypes.guarded h
    rw [show (guard (!rebindsRoot f (fnPositions f) r) : Option Unit) = some () by simp [guard, stable]]
    simp only [Option.bind_eq_bind, Option.bind_some]
    split at h
    · exact h
    · obtain ⟨⟨pos, place, payload⟩, found, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [found, Option.bind_some]
      dsimp only at h
      split at h
      · next y steps kids =>
        obtain ⟨base, named, h⟩ := Option.bind_eq_some_iff.1 h
        simp only [named, Option.bind_some]
        cases steps with
        | nil => exact h
        | cons a rest =>
          dsimp only at h ⊢
          cases ref : isReferentStep a with
          | false =>
            rw [ref] at h
            exact h
          | true =>
            rw [ref, ite_eq_left rfl] at h
            rw [ite_eq_left rfl]
            obtain ⟨pair, got, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨above, earlier, rfl⟩ := Option.map_eq_some_iff.1 got
            simp only [ih _ _ _ earlier, Option.map_some, Option.bind_some]
            exact h
      · cases h

/-- A whole root found partway through the search is also the answer of the
full search at that position. -/
theorem within_points {n : Nat} {p : ReferentPlace} (le : n ≤ (fnPositions f).length + 1)
    (h : referentWithin f (fnPositions f) n q r = some p) (path : p.path = []) (run : p.run = false) :
    referentAt f q r = some p.root := by
  have more : ∀ m, n ≤ m → referentWithin f (fnPositions f) m q r = some p := by
    intro m hm
    induction hm with
    | refl => exact h
    | step _ ih => exact within_more f _ _ _ _ ih
  simp [referentAt, referentPlaceAt, more _ le, path, run]

/-- An atomic binding, named by the block in which it is in scope. -/
def AtomicAt (f : SourceFn) (r : String) (q : SPos) : Prop :=
  ∃ s, stmtAt f.body q = some s ∧ s.stmt.prod = "atomic_stmt" ∧
    ∃ x t, (x, t) ∈ atomicTargets s ∧ r = binderName x (q ++ [0])

theorem static_from {x : String} (h : (r, x) ∈ staticRefs f q) :
    x = referentName r ∧ (r ∈ f.refParams ∨ ∃ pos, AtomicAt f r pos) := by
  unfold staticRefs at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, mem, e⟩ := List.mem_map.1 h
    cases e
    exact ⟨rfl, .inl mem⟩
  · obtain ⟨pos, _, h⟩ := List.mem_flatMap.1 h
    split at h
    · next s hs =>
      split at h
      · next yes =>
        obtain ⟨⟨y, t⟩, mem, e⟩ := List.mem_map.1 h
        cases e
        exact ⟨rfl, .inr ⟨pos, s, hs, eq_of_beq (Bool.and_eq_true_iff.1 yes).1, y, t, mem, rfl⟩⟩
      · cases h
    · cases h

theorem AtomicAt.known (h : AtomicAt f r q) (stable : Stable f r) : knownReference f r = true := by
  obtain ⟨s, hs, is, x, t, mem, rfl⟩ := h
  unfold Stable at stable
  unfold knownReference
  dsimp only
  refine Bool.or_eq_true_iff.2 (.inl (Bool.and_eq_true_iff.2 ⟨?_, by simp [stable]⟩))
  refine List.any_eq_true.2 ⟨q, mem_bodyPositions hs, ?_⟩
  simp only [hs, Option.any, is, beq_self_eq_true, Bool.true_and]
  exact List.any_eq_true.2 ⟨(x, t), mem, beq_self_eq_true _⟩

/-- Stability does not depend on the reference naming the whole root. -/
theorem fixed_stable {p : ReferentPlace} (found : referentPlaceAt f q r = some p) :
    Stable f r := by
  unfold referentPlaceAt referentWithin at found
  simpa [Stable] using (RootTypes.guarded found).1

theorem Points.stable (h : Points f r R) : Stable f r := by
  obtain ⟨pos, h⟩ := h
  unfold referentAt at h
  obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.1 h
  exact fixed_stable found

theorem fixed_known {pos : SPos} {p : ReferentPlace} (found : referentPlaceAt f pos r = some p) :
    knownReference f r = true := by
  have stable := fixed_stable found
  cases eq : (staticRefs f pos).lookup r with
  | some root =>
    rcases (static_from (mem_of_lookup _ eq)).2 with param | ⟨q, a⟩
    · have mem : (r, referentName r) ∈ staticRefs f [] :=
        List.mem_append_left _ (List.mem_map.2 ⟨r, param, rfl⟩)
      obtain ⟨root, hit⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem mem)
      unfold Stable at stable
      simp [knownReference, referentPlaceAt, referentWithin, stable, hit, guard]
    · exact a.known stable
  | none =>
    have same : referentPlaceAt f [] r = some p := by
      unfold referentPlaceAt at found ⊢
      rw [referentWithin, eq] at found
      rw [referentWithin]
      cases other : (staticRefs f []).lookup r with
      | none => exact found
      | some root =>
        have mem : (r, root) ∈ staticRefs f [] := mem_of_lookup _ other
        have mem' : (r, root) ∈ staticRefs f pos :=
          List.mem_append_left _ (by simpa [staticRefs, enclosing] using mem)
        have yes := ExitProof.lookup_isSome_of_mem mem'
        rw [eq] at yes
        cases yes
    simp [knownReference, same]

theorem Points.known (h : Points f r R) : knownReference f r = true := by
  obtain ⟨pos, h⟩ := h
  unfold referentAt at h
  obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.1 h
  exact fixed_known found

/-- Two successful lookups of a fixed binding identify the same place.
Only the static lookup sees the use position. A static hit and a local
declaration are disjoint when the binding has a unique origin. -/
theorem fixed_same {p p' : ReferentPlace} {q' : SPos}
    (found : referentPlaceAt f q r = some p) (other : referentPlaceAt f q' r = some p')
    (separate : ∀ y pos, (r, y) ∈ staticRefs f pos → referenceSource f (fnPositions f) r = none) :
    p = p' := by
  unfold referentPlaceAt at found other
  rw [referentWithin] at found other
  obtain ⟨_, left⟩ := RootTypes.guarded found
  obtain ⟨_, right⟩ := RootTypes.guarded other
  cases a : (staticRefs f q).lookup r with
  | none =>
    rw [a] at left
    cases b : (staticRefs f q').lookup r with
    | none =>
      rw [b] at right
      exact Option.some.inj (left.symm.trans right)
    | some y =>
      obtain ⟨_, hit, _⟩ := Option.bind_eq_some_iff.1 left
      rw [separate y q' (mem_of_lookup _ b)] at hit
      cases hit
  | some x =>
    rw [a] at left
    cases b : (staticRefs f q').lookup r with
    | none =>
      rw [b] at right
      obtain ⟨_, hit, _⟩ := Option.bind_eq_some_iff.1 right
      rw [separate x q (mem_of_lookup _ a)] at hit
      cases hit
    | some y =>
      rw [b] at right
      have eq := (static_from (mem_of_lookup _ a)).1.trans (static_from (mem_of_lookup _ b)).1.symm
      subst y
      exact Option.some.inj (left.symm.trans right)

/-- A declaration either borrows a binding directly or uses the whole
referent of another fixed binding. The latter includes copying its name. -/
def Takes (f : SourceFn) (q : SPos) (p : Tree) (R : String) : Prop :=
  ∃ y : Tok, ∃ b, (scopeAt f q).lookup y.text = some b ∧
    ((p.kids = [.node "pbase" [.leaf y]] ∧ R = b) ∨
      ∃ step, p.kids = [.node "pbase" [.leaf y], step] ∧ isReferentStep step = true ∧ referentAt f q b = some R)

def Origin (f : SourceFn) (r R : String) : Prop :=
  (R = referentName r ∧ (r ∈ f.refParams ∨ ∃ q, AtomicAt f r q)) ∨
    ∃ q s p, stmtAt f.body q = some s ∧ FromLet s.stmt q r p ∧ Takes f q p R

def Destination (f : SourceFn) (R : String) : Prop :=
  R ∈ bindingRoots f ∨ ∃ y, R = referentName y ∧ Points f y R

/-- An arm binding adds a payload step and a range adds a run, so neither
can account for an answer naming a whole root. -/
theorem origin_within (f : SourceFn) : ∀ {n : Nat}, n ≤ (fnPositions f).length + 1 →
    ∀ pos r rp, referentWithin f (fnPositions f) n pos r = some rp → rp.path = [] → rp.run = false →
      Origin f r rp.root ∧ Destination f rp.root := by
  intro n
  induction n with
  | zero => intro _ pos r rp h; unfold referentWithin at h; cases h
  | succ n ih =>
    intro le pos r rp found path run
    have point : Points f r rp.root := ⟨pos, within_points le found path run⟩
    rw [referentWithin] at found
    obtain ⟨_, found⟩ := RootTypes.guarded found
    split at found
    · next root static =>
      cases found
      have how := static_from (mem_of_lookup _ static)
      exact ⟨.inl how, .inr ⟨r, how.1, point⟩⟩
    · obtain ⟨⟨q, p, payload⟩, source, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨here, s, hs, from_⟩ := source_of source
      have local_ : payload = [] → FromLet s.stmt q r p := fun none_ => by
        rcases from_ with ⟨let_, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩
        · exact let_
        · rw [none_] at e
          cases e
      dsimp only at found
      split at found
      · next y steps hk =>
        obtain ⟨b, hb, found⟩ := Option.bind_eq_some_iff.1 found
        cases steps with
        | nil =>
          obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
          cases start
          obtain ⟨_, wild, found⟩ := Option.bind_eq_some_iff.1 found
          cases found
          have no := (empty_below (above := { root := b }) (below := []) wild path run).2.1
          exact ⟨.inr ⟨q, s, p, hs, local_ no, y, b, hb, .inl ⟨hk, rfl⟩⟩, .inl (RootTypes.scope_root here hb)⟩
        | cons a rest =>
          dsimp only at found
          split at found
          · next ref =>
            obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
            obtain ⟨above, earlier, e⟩ := Option.map_eq_some_iff.1 start
            cases e
            obtain ⟨_, wild, found⟩ := Option.bind_eq_some_iff.1 found
            cases found
            obtain ⟨last, no, bare, whole⟩ := empty_below (above := above) (below := rest) wild path run
            subst last
            have le' := Nat.le_trans (Nat.le_succ n) le
            exact ⟨.inr ⟨q, s, p, hs, local_ no, y, b, hb,
              .inr ⟨a, hk, ref, within_points (p := above) le' earlier bare whole⟩⟩, (ih le' q b above earlier bare whole).2⟩
          · obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
            cases start
            obtain ⟨_, wild, found⟩ := Option.bind_eq_some_iff.1 found
            cases found
            cases (empty_below (above := { root := b }) (below := a :: rest) wild path run).1
      · cases found

theorem origin (h : Points f r R) : Origin f r R ∧ Destination f R := by
  obtain ⟨pos, h⟩ := h
  unfold referentAt referentPlaceAt at h
  obtain ⟨rp, found, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next whole =>
    cases h
    obtain ⟨empty, off⟩ := Bool.and_eq_true_iff.1 whole
    exact origin_within f (Nat.le_refl _) pos r rp found (List.isEmpty_iff.1 empty) (by simpa using off)
  · cases h

/-! ## A binding has one declaration -/

/-- The statement introducing a local, whether in its block or after it. -/
def AtStmt (f : SourceFn) (r : String) (q : SPos) : Prop :=
  ∃ s x, stmtAt f.body q = some s ∧ Introduces s q (x, r)

theorem AtStmt.bound (h : AtStmt f r q) : r ∈ bindingRoots f := by
  obtain ⟨s, x, hs, intro_⟩ := h
  exact RootTypes.introduced_root (e := (x, r)) (mem_bodyPositions hs) hs intro_

theorem AtomicAt.site (h : AtomicAt f r q) : AtStmt f r q := by
  obtain ⟨s, hs, is, x, t, mem, eq⟩ := h
  have blocks : 0 < (blocksOf s).length := by simp [blocksOf, valueForm?, formBlocks, is]
  refine ⟨s, x, hs, .inr ⟨0, blocks, ?_, eq⟩⟩
  have own : atomicTargets s.stmt = atomicTargets s := by
    unfold atomicTargets
    dsimp only
    rw [stmt_same (s := s.stmt) (by rw [is]; decide)]
  unfold bindsIn
  dsimp only
  rw [is, own]
  exact List.mem_map.2 ⟨(x, t), mem, rfl⟩

theorem flat_position {α β : Type} {g : α → List β} {r : β} {a b : α} :
    ∀ {l : List α}, (l.flatMap g).Nodup → a ∈ l → b ∈ l → r ∈ g a → r ∈ g b → a = b
  | [], _, h, _, _, _ => by cases h
  | _ :: _, keys, ha, hb, ra, rb => by
    rw [List.flatMap_cons, List.nodup_append] at keys
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact ha.trans hb.symm
    · subst a
      exact absurd rfl (keys.2.2 r ra r (List.mem_flatMap.2 ⟨b, hb, rb⟩))
    · subst b
      exact absurd rfl (keys.2.2 r rb r (List.mem_flatMap.2 ⟨a, ha, ra⟩))
    · exact flat_position keys.2.1 ha hb ra rb

theorem AtStmt.unique (keys : (bindingRoots f).Nodup) {p : SPos} (a : AtStmt f r p) (b : AtStmt f r q) : p = q := by
  obtain ⟨s, x, hs, hi⟩ := a
  obtain ⟨t, y, ht, hj⟩ := b
  unfold bindingRoots at keys
  refine flat_position (r := r) (List.nodup_append.1 keys).2.1 (mem_bodyPositions hs) (mem_bodyPositions ht) ?_ ?_
  · simp only [hs]
    rcases hi with ⟨after, eq⟩ | ⟨k, lt, inside, eq⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨x, after, eq.symm⟩))
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨k, List.mem_range.2 lt, List.mem_map.2 ⟨x, inside, eq.symm⟩⟩))
  · simp only [ht]
    rcases hj with ⟨after, eq⟩ | ⟨k, lt, inside, eq⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨y, after, eq.symm⟩))
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨k, List.mem_range.2 lt, List.mem_map.2 ⟨y, inside, eq.symm⟩⟩))

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)

include reads hf in
theorem AtStmt.localName (h : AtStmt f r q) : r ∉ f.params := by
  obtain ⟨s, x, _, intro_⟩ := h
  intro mem
  rcases intro_ with ⟨_, eq⟩ | ⟨k, _, _, eq⟩ <;> exact RootTypes.param_binder reads hf mem x _ eq

include reads hf in
theorem ref_param (h : r ∈ f.refParams) : r ∈ f.params := by
  obtain ⟨d, rfl, _⟩ := RootTypes.decl_derived reads hf
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.1 h
  split at h
  · exact List.mem_filterMap.2 ⟨p, hp, h⟩
  · cases h

include reads hf in
theorem let_site (hs : stmtAt f.body q = some s) {p : Tree} (h : FromLet s.stmt q r p) : AtStmt f r q := by
  obtain ⟨is, w, x, rest, rhs, _, _, hk, eq, right, _⟩ := h
  have D := stmt_derived reads hf hs
  obtain ⟨k, x', o, shape, low⟩ := let_shape D.self is right
  have same : x = x' := by
    rw [shape] at hk
    have e := (List.cons.inj (List.cons.inj hk).2).1
    cases e
    rfl
  subst x'
  have shaped : x.readable = true := (D.kid (k := .leaf x) (by rw [hk]; simp)).self
  refine ⟨s, x.text, hs, .inl ⟨?_, eq.symm⟩⟩
  rw [let_binds shape low shaped]
  exact List.mem_cons_self

include reads hf in
theorem Points.bound (h : Points f r R) : r ∈ bindingRoots f := by
  rcases (origin h).1 with ⟨_, param | ⟨q, a⟩⟩ | ⟨q, s, p, hs, local_, _⟩
  · exact List.mem_append_left _ (ref_param reads hf param)
  · exact a.site.bound
  · exact (let_site reads hf hs local_).bound

include reads hf in
theorem Points.param (h : Points f r R) (mem : r ∈ f.params) : r ∈ f.refParams ∧ R = referentName r := by
  rcases (origin h).1 with ⟨eq, param | ⟨q, a⟩⟩ | ⟨q, s, p, hs, local_, _⟩
  · exact ⟨param, eq⟩
  · exact absurd mem (a.site.localName reads hf)
  · exact absurd mem ((let_site reads hf hs local_).localName reads hf)

include reads hf in
theorem Points.localOrigin (h : Points f r R) (site : AtStmt f r q) (hs : stmtAt f.body q = some s) :
    (s.stmt.prod = "atomic_stmt" ∧ R = referentName r) ∨
    ∃ p, FromLet s.stmt q r p ∧ Takes f q p R := by
  rcases (origin h).1 with ⟨eq, param | ⟨p, a⟩⟩ | ⟨p, t, place, ht, local_, takes⟩
  · exact absurd (ref_param reads hf param) (site.localName reads hf)
  · have same := AtStmt.unique (reads.keys f hf) a.site site
    subst p
    obtain ⟨t, ht, is, _⟩ := a
    cases hs.symm.trans ht
    exact .inl ⟨is, eq⟩
  · have same := AtStmt.unique (reads.keys f hf) (let_site reads hf ht local_) site
    subst p
    cases hs.symm.trans ht
    exact .inr ⟨place, local_, takes⟩

/-! ## Instantiating the invariant -/

/-- The position of a handle in an atomic statement distinguishes its
binding from the other handles' bindings on the same edge. -/
def atomicTag (q : SPos) (i : Nat) (tag : String) : String :=
  s!"{q}.{0} {if i = 0 then tag else s!"{tag} {i}"}"

/-- A parameter enters once. Each declaration of a fixed local is on phase
zero of the one statement introducing it. -/
def Version (f : SourceFn) (r v : String) : Prop :=
  (r ∈ f.params ∧ v = entryVerName r) ∨
    ∃ q s, AtStmt f r q ∧ stmtAt f.body q = some s ∧
      v = (if s.stmt.prod == "atomic_stmt" then
        atomicTag q (((bindsIn s 0).map (binderName · (q ++ [0]))).idxOf r) "binding"
        else s!"{q}.{0} {"version"}")

/-- The information about a function used by the induction over the code.
The entry supplies the captures, while the source fixes the points-to relation
and the names of the versions. -/
def sourceFixes (sp : SourceStateParams σ) (f : SourceFn) : Fixes where
  refers := Points f
  version := Version f
  passed := fun y => y ∈ f.params ∧ Points f y (referentName y)
  stays := fun y => y ∈ f.params
  known := ((sp.entry f).map fun sig => (entryRoots σ sig).known).getD []

include reads hf in
theorem version_one (v w : String) (a : Version f r v) (b : Version f r w) : v = w := by
  rcases a with ⟨mem, rfl⟩ | ⟨p, s, site, hs, rfl⟩ <;>
    rcases b with ⟨mem', rfl⟩ | ⟨q, t, site', ht, rfl⟩
  · rfl
  · exact absurd mem (site'.localName reads hf)
  · exact absurd mem' (site.localName reads hf)
  · have same := AtStmt.unique (reads.keys f hf) site site'
    subst q
    cases hs.symm.trans ht
    rfl

include reads hf in
theorem no_referent (x : String) : ¬ (sourceFixes sp f).Whole (referentName x) := by
  rintro ⟨R, h⟩
  exact RootTypes.binding_no_referent reads hf (Points.bound reads hf h) x rfl

include reads hf in
theorem no_constant (k : String) : ¬ (sourceFixes sp f).Whole (State.constRootName k) := by
  rintro ⟨R, h⟩
  have own := RootTypes.binding_own reads hf (Points.bound reads hf h)
  rw [referentBinding_constant] at own
  cases own

include reads hf in
theorem no_counted (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "for_stmt") {x : String}
    (binds : bindsIn s 0 = [x]) : ¬ (sourceFixes sp f).Whole (binderName x (q ++ [0])) := by
  rintro ⟨R, h⟩
  have blocks : 0 < (blocksOf s).length := by simp [blocksOf, valueForm?, formBlocks, is]
  have site : AtStmt f (binderName x (q ++ [0])) q :=
    ⟨s, x, hs, .inr ⟨0, blocks, by rw [binds]; exact List.mem_cons_self, rfl⟩⟩
  rcases Points.localOrigin reads hf h site hs with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩, _⟩ <;> rw [is] at bad <;> exact absurd bad (by decide)

include reads hf in
theorem source_entry {sig : EntrySig σ} (entry : sp.entry f = some sig) : Enters (sourceFixes sp f) sig := by
  obtain ⟨sig', entry', _, params, refs⟩ := reads.entry f hf
  cases entry.symm.trans entry'
  refine ⟨by simp [sourceFixes, entry], fun p hp R h => ?_, fun y hy => ?_, fun p _ _ => no_referent reads hf p.1⟩
  · have mem : p.1 ∈ f.params := params ▸ List.mem_map.2 ⟨p, hp, rfl⟩
    obtain ⟨param, eq⟩ := Points.param reads hf h mem
    exact ⟨(refs p hp).trans (List.contains_iff_mem.2 param), eq, .inl ⟨mem, rfl⟩⟩
  · obtain ⟨mem, point⟩ : y ∈ f.params ∧ Points f y (referentName y) := hy
    rw [← params] at mem
    obtain ⟨⟨x, ty, ref⟩, hp, rfl⟩ := List.mem_map.1 mem
    have mem : x ∈ f.params := params ▸ List.mem_map.2 ⟨(x, ty, ref), hp, rfl⟩
    have is : ref = true := (refs _ hp).trans (List.contains_iff_mem.2 (Points.param reads hf point mem).1)
    subst ref
    exact ⟨ty, hp⟩

include reads hf in
theorem known_param {sig : EntrySig σ} (entry : sp.entry f = some sig) (formed : sig.formed = true) :
    ∀ e ∈ (sourceFixes sp f).known, e.2.parameter ∈ f.params ∧ e.1 = referentName e.2.parameter := by
  obtain ⟨sig', entry', _, params, _⟩ := reads.entry f hf
  cases entry.symm.trans entry'
  intro e he
  rw [(source_entry reads hf entry).known, (entryRoots_shape formed).known] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  exact ⟨params ▸ List.mem_map.2 ⟨p, List.mem_reverse.1 (List.mem_filter.1 hp).1, rfl⟩, rfl⟩

include reads hf in
theorem fixes_sound {sig : EntrySig σ} (entry : sp.entry f = some sig) (formed : sig.formed = true) :
    (sourceFixes sp f).Sound := by
  have names := known_param reads hf entry formed
  refine ⟨fun _ => version_one reads hf, fun y hy => ⟨referentName y, hy.2⟩, fun e he => ?_, fun r R d hr hd => ?_⟩
  · rw [(names e he).2]
    exact no_referent reads hf _
  · obtain ⟨mem, eq⟩ := names (R, d) hd
    have eq : R = referentName d.parameter := eq
    refine ⟨mem, ?_⟩
    rcases (origin hr).2 with root | ⟨y, hy, point⟩
    · exact absurd eq (RootTypes.binding_no_referent reads hf root _)
    · have same := referentName_inj (hy.symm.trans eq)
      rw [same, eq] at point
      exact point

/-- The invariant used by `good_states` and `good_along` is sound for every
function of an accepted program. -/
theorem source_sound {R : Reader} {prog : SourceProgram} (accepts : R.Accepts prog) (reads : R.Reads prog)
    (laws : StateLaws (R.setting prog)) (f : SourceFn) (hf : f ∈ (R.source prog).fns) :
    (sourceFixes (R.stateParams prog) f).Sound := by
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R prog accepts reads laws hf
  exact fixes_sound reads hf entry (RootTypes.entry_formed placed entry)

end Kernel.DescribeProof.KnownReferents
