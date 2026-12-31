module

public import Whitefoot.DescribeProof.KnownReferents.Declared

/-!
# What the source fixes of a function's bindings (part L8, #2193)

`sourceFixes` uses the unique statement that introduces a local binding to
give its version a single name, even when the statement runs in a loop. The
`whole_*` theorems say what holds of every binding whose referent it fixes.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet source_of)
open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {r R : String} {q : SPos} {s : Tree}
  (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)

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
  part := fun _ => False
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

/-! ### What holds of every binding whose referent the source fixes -/

theorem whole_place (h : (sourceFixes sp f).Whole r) : ∃ q p, referentPlaceAt f q r = some p := by
  rcases h with ⟨R, q, h⟩ | part
  · unfold referentAt at h
    obtain ⟨p, found, _⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨q, p, found⟩
  · exact part.elim

theorem whole_known (h : (sourceFixes sp f).Whole r) : knownReference f r = true := by
  obtain ⟨_, _, found⟩ := whole_place h
  exact fixed_known found

theorem whole_stable (h : (sourceFixes sp f).Whole r) : Stable f r := by
  obtain ⟨_, _, found⟩ := whole_place h
  exact fixed_stable found

include reads hf in
theorem whole_bound (h : (sourceFixes sp f).Whole r) : r ∈ bindingRoots f := by
  obtain ⟨_, _, found⟩ := whole_place h
  exact known_bound reads hf found

include reads hf in
/-- The statement introducing such a binding is atomic, or a `let` of a reference,
or a match whose arm binds it. -/
theorem whole_local (h : (sourceFixes sp f).Whole r) (site : AtStmt f r q) (hs : stmtAt f.body q = some s) :
    s.stmt.prod = "atomic_stmt" ∨ (∃ p, FromLet s.stmt q r p) ∨
      ((RootTypes.matched s.stmt).prod = "match_stmt" ∨ (RootTypes.matched s.stmt).prod = "value_match") ∧
        ∃ b k, r = binderName b (q ++ [k]) := by
  obtain ⟨at_, p, found⟩ := whole_place h
  unfold referentPlaceAt referentWithin at found
  obtain ⟨_, found⟩ := RootTypes.guarded found
  split at found
  · next root static =>
    rcases (static_from (mem_of_lookup _ static)).2 with param | ⟨a, atomic⟩
    · exact absurd (ref_param reads hf param) (site.localName reads hf)
    · have same := AtStmt.unique (reads.keys f hf) atomic.site site
      subst a
      obtain ⟨t, ht, is, _⟩ := atomic
      cases hs.symm.trans ht
      exact .inl is
  · obtain ⟨⟨formed, p, payload⟩, source, _⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, t, ht, from_⟩ := source_of source
    have same := AtStmt.unique (reads.keys f hf) (declaration_site reads hf source).1 site
    subst formed
    cases hs.symm.trans ht
    rcases from_ with ⟨decl, _⟩ | arm
    · exact .inr (.inl ⟨p, decl⟩)
    · have kind := arm_kind reads hf hs arm
      obtain ⟨_, k, _, _, _, b, _, _, _, _, _, rfl, _⟩ := arm
      exact .inr (.inr ⟨kind, b, k, rfl⟩)

include reads hf in
theorem no_referent (x : String) : ¬ (sourceFixes sp f).Whole (referentName x) := fun h =>
  RootTypes.binding_no_referent reads hf (whole_bound reads hf h) x rfl

include reads hf in
theorem no_counted (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "for_stmt") {x : String}
    (binds : bindsIn s 0 = [x]) : ¬ (sourceFixes sp f).Whole (binderName x (q ++ [0])) := by
  intro h
  have blocks : 0 < (blocksOf s).length := by simp [blocksOf, valueForm?, formBlocks, is]
  have site : AtStmt f (binderName x (q ++ [0])) q :=
    ⟨s, x, hs, .inr ⟨0, blocks, by rw [binds]; exact List.mem_cons_self, rfl⟩⟩
  rcases whole_local reads hf h site hs with bad | ⟨_, bad, _⟩ | ⟨kind, _⟩
  · exact absurd (is.symm.trans bad) (by decide)
  · exact absurd (is.symm.trans bad) (by decide)
  · have whole : RootTypes.matched s.stmt = s.stmt := by simp [RootTypes.matched, valueForm?, is]
    rw [whole, is] at kind
    exact absurd kind (by decide)

include reads hf in
theorem source_entry {sig : EntrySig σ} (entry : sp.entry f = some sig) : Enters (sourceFixes sp f) sig := by
  obtain ⟨sig', entry', _, params, refs⟩ := reads.entry f hf
  cases entry.symm.trans entry'
  refine ⟨by simp [sourceFixes, entry], fun p hp R h => ?_, fun y hy => ?_, fun p _ _ => no_referent reads hf p.1,
    fun _ _ part => part.elim⟩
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
  refine ⟨fun _ => version_one reads hf, fun y hy => (sourceFixes sp f).whole_of hy.2, fun e he => ?_, fun r R d hr hd => ?_⟩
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
