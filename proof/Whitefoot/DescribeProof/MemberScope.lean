module

import all Init.Data.ToString.Extra
public import Whitefoot.DescribeProof.Forms.Returning.ScopeFrom
public import Whitefoot.DescribeProof.KnownReferents.Source
public import Whitefoot.FormedRows
public import Whitefoot.RowReach
public import Whitefoot.SafetyProof.MemberArguments

/-!
# The bindings a member's rows name are its own or in scope where it starts

A member is a statement of a run, or the block of a counted loop. Its launch
gives it private references to the bindings in scope where it starts
(`MemberAt.outer`), and it finds under which activation each binding outside it
stands (`namesOutside`). Here each name in scope at a point inside the member is
shown to be in scope where the member starts, or to be no binding outside the
member (`Inner`): what the scope gains between the two is bound inside the
member's region, and each binding has its position in its name. The names the
construct table makes for itself are no bindings outside the member either.

A `give` inside a member delivers to a statement of the member, since a member
leaves its statement at no other edge than its normal one, and no statement
inside a member starts a context or is atomic (`SitesFormed`,
`MembersStayInRegion`).
-/

@[expose] public section


namespace Kernel.MemberScope

open _root_.Kernel.DescribeProof
open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.DescribeProof.Scope
open _root_.Kernel.OwedJoins
open RowReaches

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {p q R z' : SPos} {S : List String} {s t : Tree} {n z : String}

/-- A name that, where it is one of a binding outside the region, is in the
scope where the region starts. -/
def Inner (f : SourceFn) (R : SPos) (S : List String) (n : String) : Prop := n ∈ namesOutside f R S → n ∈ S

/-- The region of a member: the statement at `p` itself, or its block, with the
bindings `S` in scope where the member starts. -/
structure Region (f : SourceFn) (p R : SPos) (S : List String) : Prop where
  shape : R = p ∨ R = p ++ [0]
  stands : ∃ s, stmtAt f.body p = some s
  outer : ∀ z ∈ rootsBefore f p, z ∈ S ∨ ∃ x, z = binderName x R
  quiet : ∀ q s, R <+: q ∨ q = p → stmtAt f.body q = some s → spawnBinding? s = none ∧ s.stmt.prod ≠ "atomic_stmt"
  gives : ∀ q s, R <+: q → stmtAt f.body q = some s → s.stmt.prod = "give_stmt" → ∀ q' x,
    enclosingInit f.body q = some (q', x) → R <+: q'

section Names

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

private theorem entry_plain {r : String} (hr : r ∈ f.refParams) : '@' ∉ (entryName r).toList := by
  intro mem
  rw [show entryName r = "$in" ++ r from rfl, String.toList_append,
    show "$in".toList = ['$', 'i', 'n'] by decide] at mem
  rcases List.mem_append.mp mem with mem | mem
  · simp at mem
  · exact RootTypes.param_char reads hf (KnownReferents.ref_param reads hf hr) (c := '@') (by decide) mem

/-- What a name outside a region is: one in scope where the region starts, a
binding made at a position outside the region, or what a reference parameter was
passed. -/
private theorem mem_outside (h : n ∈ namesOutside f R S) :
    n ∈ S ∨ (∃ y z, n = binderName y z ∧ ¬R <+: z ∧ RootTypes.Word y) ∨ ∃ r ∈ f.refParams, n = entryName r := by
  unfold namesOutside at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · unfold boundOutside at h
      obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
      split at h
      · cases h
      · rename_i s at_
        rcases List.mem_append.mp h with h | h
        · split at h
          · cases h
          · rename_i no
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
            exact .inr (.inl ⟨y, p, rfl, fun pre => no (List.isPrefixOf_iff_prefix.mpr pre),
              RootTypes.after_word reads hf at_ y hy⟩)
        · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
          split at h
          · cases h
          · rename_i no
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
            exact .inr (.inl ⟨y, p ++ [k], rfl, fun pre => no (List.isPrefixOf_iff_prefix.mpr pre),
              RootTypes.in_word reads hf at_ y hy⟩)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact .inr (.inr ⟨r, hr, rfl⟩)

/-- A binding made inside the region is none outside it. -/
theorem inner_binder {x : String} (under : R <+: z') : Inner f R S (binderName x z') := by
  intro h
  rcases mem_outside reads hf h with h | ⟨y, z, name, off, _⟩ | ⟨r, hr, name⟩
  · exact h
  · exact absurd (RootTypes.binder_position name ▸ under) off
  · refine absurd ?_ (entry_plain reads hf hr)
    rw [← name, RootTypes.binder_chars]
    exact List.mem_append_right _ List.mem_cons_self

private theorem inner_hash (h : n.toList.head? = some '#') : Inner f R S n := by
  intro mem
  rcases mem_outside reads hf mem with mem | ⟨y, z, rfl, _, word⟩ | ⟨r, _, rfl⟩
  · exact mem
  · rw [RootTypes.binder_chars] at h
    cases chars : y.toList with
    | nil =>
      rw [chars] at h
      simp at h
    | cons c cs =>
      rw [chars] at h
      exact absurd (by rw [chars]; exact h) word.1
  · rw [show entryName r = "$in" ++ r from rfl, String.toList_append,
      show "$in".toList = ['$', 'i', 'n'] by decide] at h
    simp at h

/-- A name the construct table makes for a statement is none outside the
region. -/
theorem inner_hidden (x : String) (pos : SPos) : Inner f R S (hiddenName x pos) := by
  refine inner_hash reads hf ?_
  unfold hiddenName
  rw [RootTypes.binder_chars, String.toList_append, show "#".toList = ['#'] by decide]
  rfl

theorem inner_slot (i : Nat) : Inner f R S s!"#list{i}" := by
  refine inner_hash reads hf ?_
  show (("#list" : String) ++ toString i).toList.head? = some '#'
  rw [String.toList_append, show "#list".toList = ['#', 'l', 'i', 's', 't'] by decide]
  rfl

theorem inner_displaced : Inner f R S displacedName := by
  intro mem
  have chars : displacedName.toList = ['$', 'o', 'l', 'd', '0'] := by decide
  rcases mem_outside reads hf mem with mem | ⟨y, z, name, _, _⟩ | ⟨r, _, name⟩
  · exact mem
  · have at_ : '@' ∈ displacedName.toList := by
      rw [name, RootTypes.binder_chars]
      exact List.mem_append_right _ List.mem_cons_self
    rw [chars] at at_
    simp at at_
  · have same := congrArg String.toList name
    rw [chars, show entryName r = "$in" ++ r from rfl, String.toList_append,
      show "$in".toList = ['$', 'i', 'n'] by decide] at same
    simp at same

private theorem inner_capture (h : z ∈ countedCaptures q) : Inner f R S z := by
  unfold countedCaptures at h
  rcases List.mem_cons.mp h with rfl | h
  · exact inner_hidden reads hf _ _
  · obtain rfl := List.mem_singleton.mp h
    exact inner_hidden reads hf _ _

end Names

/-! ## What the scope gains inside a region -/

private theorem bound_binder {k : Nat} (h : z ∈ (boundIn s k z').map (·.2)) : ∃ x, z = binderName x z' := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
  exact ⟨x, rfl⟩

private theorem own_binder (h : z ∈ own f q) : ∃ x, z = binderName x q := by
  unfold own at h
  split at h
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact ⟨x, rfl⟩
  · cases h

/-- A binding in scope inside block `k` of a statement is in scope at the
statement, or bound in that block, or a counted loop's capture. -/
private theorem before_inside {k : Nat} (at_ : stmtAt f.body p = some s) : ∀ (m : Nat) (rest : SPos) {t : Tree},
    rest.length ≤ m → stmtAt f.body (p ++ k :: rest) = some t → z ∈ rootsBefore f (p ++ k :: rest) →
      z ∈ rootsBefore f p ∨ (∃ x z', z = binderName x z' ∧ p ++ [k] <+: z') ∨ ∃ q, z ∈ countedCaptures q
  | 0, rest, t, le, stands, _ => by
    obtain rfl : rest = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp le)
    have oddP := stmtAt_length _ _ _ at_
    have oddQ := stmtAt_length _ _ _ stands
    simp only [List.length_append, List.length_singleton] at oddQ
    omega
  | m + 1, rest, t, le, stands, mem => by
    have oddP := stmtAt_length _ _ _ at_
    have oddQ := stmtAt_length _ _ _ stands
    rcases List.eq_nil_or_concat rest with rfl | ⟨b, j, rfl⟩
    · simp only [List.length_append, List.length_singleton] at oddQ
      omega
    rw [List.concat_eq_append] at le stands mem
    have shape : p ++ k :: (b ++ [j]) = (p ++ k :: b) ++ [j] := by simp
    rw [shape] at stands mem
    obtain ⟨_, even, ss, block⟩ := stands_in stands
    rw [List.dropLast_concat] at even block
    rcases (mem_before block).1 (show z ∈ before f (p ++ k :: b) j from mem) with first | ⟨i, _, x, _, _, _, rfl⟩
    · have inside : ∀ {q : SPos} {k' : Nat} {s : Tree}, p ++ k :: b = q ++ [k'] → stmtAt f.body q = some s →
          p ++ [k] <+: q ++ [k'] → (z ∈ rootsBefore f q → z ∈ rootsBefore f p ∨
            (∃ x z', z = binderName x z' ∧ p ++ [k] <+: z') ∨ ∃ q, z ∈ countedCaptures q) →
          z ∈ rootsBefore f p ∨ (∃ x z', z = binderName x z' ∧ p ++ [k] <+: z') ∨ ∃ q, z ∈ countedCaptures q := by
        intro q k' s eq there under outer
        rw [eq] at first block
        rw [blockAt_snoc, there, Option.bind_some] at block
        rcases (mem_inside there block).1 first with here | here | here
        · obtain ⟨x, rfl⟩ := bound_binder here
          exact .inr (.inl ⟨x, _, rfl, under⟩)
        · unfold captured at here
          split at here
          · exact .inr (.inr ⟨_, here⟩)
          · cases here
        · exact outer here
      rcases List.eq_nil_or_concat b with rfl | ⟨b, k', rfl⟩
      · exact inside rfl at_ (List.prefix_refl _) .inl
      · rw [List.concat_eq_append] at le block inside
        have shape' : p ++ k :: (b ++ [k']) = (p ++ k :: b) ++ [k'] := by simp
        have block' := block
        rw [shape', blockAt_snoc] at block'
        obtain ⟨t', there, _⟩ := Option.bind_eq_some_iff.1 block'
        refine inside shape' there ⟨b ++ [k'], by simp⟩ fun outer => before_inside at_ m b (t := t') ?_ there outer
        simp only [List.length_append, List.length_singleton] at le
        omega
    · exact .inr (.inl ⟨x, _, rfl, ⟨b ++ [i], by simp⟩⟩)

section Points

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (reg : Region f p R S)
include reads hf reg

private theorem inner_start (h : z ∈ rootsBefore f p) : Inner f R S z := by
  rcases reg.outer z h with h | ⟨x, rfl⟩
  · exact fun _ => h
  · exact inner_binder reads hf (List.prefix_refl R)

/-- What is in scope before a statement of the region is in scope where the
region starts, or no binding outside it. -/
theorem inner_roots (under : R <+: q) (stands : stmtAt f.body q = some t) (h : z ∈ rootsBefore f q) :
    Inner f R S z := by
  obtain ⟨s, at_⟩ := reg.stands
  have below : ∀ k rest, q = p ++ k :: rest → (R <+: p ++ [k]) → Inner f R S z := by
    intro k rest eq inside
    subst eq
    rcases before_inside at_ rest.length rest (Nat.le_refl _) stands h with h | ⟨x, z', rfl, low⟩ | ⟨_, h⟩
    · exact inner_start reads hf reg h
    · exact inner_binder reads hf (inside.trans low)
    · exact inner_capture reads hf h
  obtain ⟨rest, eq⟩ := under
  rcases reg.shape with same | same
  · cases rest with
    | nil =>
      rw [List.append_nil, same] at eq
      rw [← eq] at h
      exact inner_start reads hf reg h
    | cons k rest => exact below k rest (by rw [← eq, same]) (by rw [same]; exact List.prefix_append _ _)
  · exact below 0 rest (by rw [← eq, same]; simp) (by rw [same]; exact List.prefix_refl _)

omit reg in
private theorem inner_own (under : R <+: q) (h : z ∈ own f q) : Inner f R S z := by
  obtain ⟨x, rfl⟩ := own_binder h
  exact inner_binder reads hf under

private theorem inner_here (under : R <+: q) (stands : stmtAt f.body q = some t) (h : z ∈ scopeOfPoint f q 0) :
    Inner f R S z :=
  (mem_here stands h).elim (inner_own reads hf under) (inner_roots reads hf reg under stands)

private theorem inner_header (under : R <+: q) (stands : stmtAt f.body q = some t) (h : z ∈ scopeOfPoint f q 2) :
    Inner f R S z := by
  have block : z ∈ (boundIn t 0 (q ++ [0])).map (·.2) → Inner f R S z := fun h => by
    obtain ⟨x, rfl⟩ := bound_binder h
    exact inner_binder reads hf (under.trans (List.prefix_append _ _))
  rcases mem_header stands h with (h | h) | ⟨_, h | h⟩ | ⟨_, h⟩
  · exact inner_own reads hf under h
  · exact inner_roots reads hf reg under stands h
  · exact block h
  · unfold captured at h
    split at h
    · exact inner_capture reads hf h
    · cases h
  · exact block h

/-- An atomic statement around a point of the region is around the region. What
is in scope at it is in scope where the region starts. -/
private theorem inner_atomic {a : SPos} {phase : Nat} (under : R <+: q) (stands : stmtAt f.body q = some t)
    (around : atomicAround f.body q = some a) (two : phase = 0 ∨ phase = 2) (h : z ∈ scopeOfPoint f a phase) :
    Inner f R S z := by
  obtain ⟨kind, c, ne, eq⟩ := atomicAround_shape stands around
  obtain ⟨s, at_, prod⟩ := Option.map_eq_some_iff.mp kind
  have atomic : s.stmt.prod = "atomic_stmt" := prod
  have oddA := stmtAt_length _ _ _ at_
  obtain ⟨u, atP⟩ := reg.stands
  have oddP := stmtAt_length _ _ _ atP
  have offR : ¬R <+: a := fun low => (reg.quiet a s (.inl low) at_).2 atomic
  have offP : a ≠ p := fun same => (reg.quiet a s (.inr same) at_).2 atomic
  have lowA : a <+: q := ⟨0 :: c, eq.symm⟩
  have up : a <+: p := by
    have low := (List.prefix_or_prefix_of_prefix lowA under).resolve_right offR
    rcases reg.shape with same | same
    · rw [same] at low
      exact low
    · rw [same] at low
      rcases List.prefix_concat_iff.mp low with is | low
      · exact absurd (by rw [same, is]; exact List.prefix_refl _) offR
      · exact low
  have pq : p <+: q := by
    rcases reg.shape with same | same
    · rw [same] at under
      exact under
    · rw [same] at under
      exact (List.prefix_append p [0]).trans under
  obtain ⟨r, rfl⟩ := up
  cases r with
  | nil => exact absurd (List.append_nil a).symm offP
  | cons k r =>
    obtain ⟨m, tail⟩ := pq
    have first : k = 0 := by
      rw [eq, List.append_assoc] at tail
      exact (List.cons.inj (List.append_cancel_left tail)).1
    subst first
    have some_ : r ≠ [] := by
      rintro rfl
      rw [List.length_append, List.length_singleton] at oddP
      omega
    refine inner_start reads hf reg ?_
    have inside : z ∈ before f (a ++ [0]) 0 → z ∈ rootsBefore f (a ++ 0 :: r) := inside_before oddA some_ atP
    rcases two with rfl | rfl
    · rcases mem_here at_ h with h | h
      · rw [own_none at_ (by rw [atomic]; decide)] at h
        cases h
      · exact before_under (0 :: r) oddA atP z h
    · obtain ⟨ss, block⟩ := under_block a f.body 0 r u oddA atP
      rw [blockAt_snoc, at_, Option.bind_some] at block
      exact inside ((header_inside at_ (.inr atomic) block).1 h)

/-- What is in scope at a point of the region is in scope where the region
starts, or no binding outside it. -/
theorem inner_point (under : R <+: q) (stands : stmtAt f.body q = some t) (phase : Nat) :
    NamesOf (Inner f R S) (pointScopeBy posInfo f q phase) := by
  intro z hz
  obtain ⟨i, info, stmt, here, header, site⟩ := info_at stands
  have bare : t.stmt.stmt = t.stmt := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf stands)
  have unstarted : spawnBinding? t.stmt = none := by
    have none_ := (reg.quiet q t (.inl under) stands).1
    unfold spawnBinding? at none_ ⊢
    rw [bare]
    exact none_
  have site : i.site = [] := by rw [site, unstarted]
  have hereIn : z ∈ i.here → Inner f R S z := fun h => inner_here reads hf reg under stands (here ▸ h)
  have headerIn : z ∈ i.header → Inner f R S z := fun h => inner_header reads hf reg under stands (header ▸ h)
  unfold pointScopeBy at hz
  split at hz
  · rw [info] at hz
    dsimp only at hz
    split at hz
    · exact headerIn hz
    · rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨x, rfl⟩ := bound_binder hz
        exact inner_binder reads hf (under.trans (List.prefix_append _ _))
      · exact hereIn (List.mem_of_mem_drop hz)
  · cases found : (if [4, 9, 12, 13, 14].contains phase then atomicAround f.body q else none) with
    | some a =>
      rw [found] at hz
      dsimp only at hz
      have around : atomicAround f.body q = some a := by
        split at found
        · exact found
        · cases found
      obtain ⟨s, at_, _⟩ := Option.map_eq_some_iff.mp (atomicAround_shape stands around).1
      obtain ⟨j, infoA, _, hereA, headerA, _⟩ := info_at at_
      rw [infoA] at hz
      dsimp only at hz
      split at hz
      · exact inner_atomic reads hf reg under stands around (.inr rfl) (headerA ▸ hz)
      · exact inner_atomic reads hf reg under stands around (.inl rfl) (hereA ▸ hz)
    | none =>
      rw [found] at hz
      dsimp only at hz
      rw [info] at hz
      dsimp only at hz
      split at hz
      · rw [site] at hz
        cases hz
      · split at hz
        · exact headerIn hz
        · exact hereIn hz

/-- The names of a row at a point of a member's region are in scope where the
member starts, or no bindings outside it. -/
theorem region_names (under : R <+: q) (stands : stmtAt f.body q = some t) :
    PointNames (Inner f R S) f q where
  scope pi info e he := by
    unfold posInfo at info
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp info
    refine inner_roots reads hf reg under stands ?_
    unfold rootsBefore
    exact List.mem_map.mpr ⟨e, MemberEntry.scopeWithCaptures _ q f.body [] _ _ (fun _ h => h) he, rfl⟩
  point := inner_point reads hf reg under stands
  here _ _ := inner_binder reads hf under
  block _ _ _ := inner_binder reads hf (under.trans (List.prefix_append _ _))
  init pi info kind q' x found := by
    unfold posInfo at info
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.mp info
    exact inner_binder reads hf (reg.gives q s under at_ kind q' x found)

end Points

/-! ## The regions of a code's members -/

section Members

variable {c : SiteCode} {site : SourceSite} {m : SoloMember}

private theorem gives_stay (stays : m.leaves f = false) {x : String} (under : m.region <+: q)
    (stands : stmtAt f.body q = some s) (kind : s.stmt.prod = "give_stmt")
    (found : enclosingInit f.body q = some (z', x)) : m.region <+: z' := by
  have mem : q ∈ m.positions f :=
    List.mem_filter.mpr ⟨mem_bodyPositions stands, List.isPrefixOf_iff_prefix.mpr under⟩
  have node : (q, s.stmt) ∈ m.statementNodes f := by
    refine List.mem_flatMap.mpr ⟨q, mem, ?_⟩
    rw [stands]
    refine List.mem_map.mpr ⟨s.stmt, ?_, rfl⟩
    unfold Tree.own
    rw [Nat.add_mul, Nat.one_mul]
    exact SourceStarts.own_self _
  have quiet := List.any_eq_false.mp stays _ node
  simpa [kind, found] using quiet

/-- The region of a member that is a statement of a run. -/
theorem run_region (formed : SitesFormed c) (stays : MembersStayInRegion c) (hs : site ∈ c.sites)
    (fn : c.base.source.fn? site.fn = some f) (run : site.form = .run) (at_ : p ∈ site.positions)
    {pi : PosInfo} (info : posInfo f p = some pi) : Region f p p pi.here := by
  have mem : SoloMember.statement site.first p ∈ site.solo := by
    unfold SourceSite.solo
    rw [run]
    exact List.mem_map.mpr ⟨p, at_, rfl⟩
  obtain ⟨g, found, quiet, _⟩ := formed site hs
  cases found.symm.trans fn
  unfold posInfo at info
  obtain ⟨s, stands, rfl⟩ := Option.map_eq_some_iff.mp info
  refine ⟨.inl rfl, ⟨s, stands⟩, fun z h => .inl (here_mem h), fun q t low at' => ?_, ?_⟩
  · have low : (SoloMember.statement site.first p).region <+: q := by
      rcases low with low | rfl
      · exact low
      · exact List.prefix_refl _
    have := quiet _ mem q t low at'
    exact ⟨this.1.1, this.2⟩
  · intro q t low at' kind q' x init
    exact gives_stay (stays site hs f fn _ mem) low at' kind init

/-- The region of a member that is an iteration of a counted loop. -/
theorem loop_region (formed : SitesFormed c) (stays : MembersStayInRegion c) (hs : site ∈ c.sites)
    (fn : c.base.source.fn? site.fn = some f) (loop : site.form ≠ .run) {pi : PosInfo}
    (info : posInfo f site.first = some pi) :
    Region f site.first (site.first ++ [0]) (pi.header.filter (· != loopBinder pi.stmt site.first)) := by
  have mem : SoloMember.iteration site.first ∈ site.solo := by
    unfold SourceSite.solo
    split
    · rename_i run
      exact absurd run loop
    · exact List.mem_singleton.mpr rfl
  obtain ⟨g, found, quiet, shape⟩ := formed site hs
  cases found.symm.trans fn
  have kind : pi.stmt.prod = "for_stmt" := by
    split at shape
    · rename_i run
      exact absurd run loop
    · obtain ⟨pi', info', kind, _⟩ := shape
      cases info.symm.trans info'
      exact kind
  unfold posInfo at info
  obtain ⟨s, stands, rfl⟩ := Option.map_eq_some_iff.mp info
  have kind : s.stmt.prod = "for_stmt" := kind
  refine ⟨.inr rfl, ⟨s, stands⟩, fun z h => ?_, fun q t low at' => ?_, ?_⟩
  · by_cases binder : z = loopBinder s.stmt site.first
    · exact .inr ⟨_, binder⟩
    · exact .inl (List.mem_filter.mpr ⟨here_mem h, by simpa using binder⟩)
  · rcases low with low | same
    · have := quiet _ mem q t low at'
      exact ⟨this.1.1, this.2⟩
    · subst same
      cases stands.symm.trans at'
      refine ⟨?_, by rw [kind]; decide⟩
      unfold spawnBinding?
      simp [kind]
  · intro q t low at' kind q' x init
    exact gives_stay (stays site hs f fn _ mem) low at' kind init

end Members

#print axioms region_names
#print axioms run_region
#print axioms loop_region

end Kernel.MemberScope
