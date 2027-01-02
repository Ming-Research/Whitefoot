module

public import Whitefoot.DescribeProof.KnownReferents.Projected

/-!
# What the source fixes of a function's bindings (part L8, #2193)

`sourceFixes` uses the unique statement that introduces a local binding to
give its version a single name, even when the statement runs in a loop: an atomic
statement, a `let` of a reference, or an arm that binds a payload. The
`whole_*` theorems say what holds of every binding whose referent it fixes.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet FromArm source_of)
open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {r R : String} {q : SPos} {s : Tree}
  (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)

/-! ## Instantiating the invariant -/

/-- The position of a handle in an atomic statement distinguishes its
binding from the other handles' bindings on the same edge. -/
def atomicTag (q : SPos) (i : Nat) (tag : String) : String :=
  s!"{q}.{0} {if i = 0 then tag else s!"{tag} {i}"}"

/-- The version of the payload that arm `k` of the match at `q` binds to `x`. -/
def armVersion (q : SPos) (k : Nat) (x : String) : String :=
  s!"{q}.{0} {s!"arm {k} {s!"version {x}"}"}"

/-- A parameter enters once. Each declaration of a fixed local is on phase
zero of the one statement introducing it. -/
def Version (f : SourceFn) (r v : String) : Prop :=
  (r ∈ f.params ∧ v = entryVerName r) ∨
    ∃ q s, AtStmt f r q ∧ stmtAt f.body q = some s ∧
      ((s.stmt.prod = "atomic_stmt" ∨ ∃ p, FromLet s.stmt q r p) ∧
          v = (if s.stmt.prod == "atomic_stmt" then
            atomicTag q (((bindsIn s 0).map (binderName · (q ++ [0]))).idxOf r) "binding"
            else s!"{q}.{0} {"version"}") ∨
        ∃ k x p payload, FromArm s.stmt q r p payload ∧ r = binderName x (q ++ [k]) ∧ v = armVersion q k x)

/-- What the state at a function's entry knows of its parameters' referents. -/
def entryKnown (sp : SourceStateParams σ) (f : SourceFn) : List (String × FormalReads) :=
  ((sp.entry f).map fun sig => (entryRoots σ sig).known).getD []

/-- The information about a function used by the induction over the code.
The entry supplies the captures, while the source fixes the points-to relation
and the names of the versions. -/
def sourceFixes (prm : RowParams) (src : Source) (sp : SourceStateParams σ) (f : SourceFn) : Fixes where
  refers := Points f
  spot := SpotOf (prm.storage src) f
  run := RunOf (prm.storage src) f
  version := Version f
  passed := fun y => y ∈ f.params ∧ Points f y (referentName y)
  stays := fun y => y ∈ f.params
  known := entryKnown sp f

include reads hf in
/-- No arm binds what an atomic statement or a `let` introduces. -/
theorem arm_apart (hs : stmtAt f.body q = some s) {p : Tree} {payload : SPath} (arm : FromArm s.stmt q r p payload) :
    ¬ (s.stmt.prod = "atomic_stmt" ∨ ∃ p, FromLet s.stmt q r p) := by
  rintro (atomic | ⟨_, let_⟩)
  · exact (arm_origin reads hf hs arm).2 atomic
  · obtain ⟨_, _, _, _, _, _, _, _, name, _⟩ := let_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, eq, _⟩ := arm
    exact absurd (RootTypes.binder_position (name.trans eq.symm)) (by simp)

include reads hf in
theorem version_one (v w : String) (a : Version f r v) (b : Version f r w) : v = w := by
  rcases a with ⟨mem, rfl⟩ | ⟨p, s, site, hs, a⟩ <;>
    rcases b with ⟨mem', rfl⟩ | ⟨q, t, site', ht, b⟩
  · rfl
  · exact absurd mem (site'.localName reads hf)
  · exact absurd mem' (site.localName reads hf)
  · have same := AtStmt.unique (reads.keys f hf) site site'
    subst q
    cases hs.symm.trans ht
    rcases a with ⟨own, rfl⟩ | ⟨k, x, _, _, arm, eq, rfl⟩ <;>
      rcases b with ⟨own', rfl⟩ | ⟨k', x', _, _, arm', eq', rfl⟩
    · rfl
    · exact absurd own (arm_apart reads hf hs arm')
    · exact absurd own' (arm_apart reads hf hs arm)
    · have same := eq.symm.trans eq'
      have name := RootTypes.binder_name same
      have block : k = k' := by simpa using RootTypes.binder_position same
      rw [name, block]

/-! ### What holds of every binding whose referent the source fixes -/

theorem whole_place (h : (sourceFixes prm src sp f).Whole r) : ∃ q p, referentPlaceAt f q r = some p := by
  rcases h with ⟨R, q, h⟩ | part | run
  · unfold referentAt at h
    obtain ⟨p, found, _⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨q, p, found⟩
  · obtain ⟨q, p, found, _⟩ := part_place (show PartOf (prm.storage src) f r from part)
    exact ⟨q, p, found⟩
  · obtain ⟨q, _, selected, _⟩ : RunOf (prm.storage src) f r := run
    obtain ⟨p, found, _⟩ := selected_parts selected
    exact ⟨q, p, found⟩

theorem whole_known (h : (sourceFixes prm src sp f).Whole r) : knownReference f r = true := by
  obtain ⟨_, _, found⟩ := whole_place h
  exact fixed_known found

theorem whole_stable (h : (sourceFixes prm src sp f).Whole r) : Stable f r := by
  obtain ⟨_, _, found⟩ := whole_place h
  exact fixed_stable found

include reads hf in
theorem whole_bound (h : (sourceFixes prm src sp f).Whole r) : r ∈ bindingRoots f := by
  obtain ⟨_, _, found⟩ := whole_place h
  exact known_bound reads hf found

include reads hf in
/-- The statement introducing such a binding is atomic, or a `let` of a reference,
or a match whose arm binds it. -/
theorem whole_local (h : (sourceFixes prm src sp f).Whole r) (site : AtStmt f r q) (hs : stmtAt f.body q = some s) :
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
/-- The statement that borrows such a binding's place introduces it. -/
theorem SourceOf.site {rp : ReferentPlace} {p : Tree} {payload : SPath} {y : Tok} {b : String} {steps : List Tree}
    (S : SourceOf (prm.storage src) f r rp q s p payload y b steps) : AtStmt f r q := by
  rcases S.from_ with ⟨decl, _⟩ | arm
  · exact let_site reads hf S.stmt decl
  · exact (arm_origin reads hf S.stmt arm).1

include reads hf in
/-- The statement that introduces a binding of a part or of a run is the one that borrows
its place. -/
theorem source_site {at_ : SPos} {rp : ReferentPlace} (selected : selectedReferent (prm.storage src) f at_ r = some rp)
    (known : rp.path.contains (.index "*") = false) (kind : rp.path ≠ [] ∨ rp.run = true) (site : AtStmt f r q)
    (hs : stmtAt f.body q = some s) :
    ∃ p payload y b steps, SourceOf (prm.storage src) f r rp q s p payload y b steps := by
  obtain ⟨q', t, p, payload, y, b, steps, S⟩ := selected_source reads hf selected known kind
  have same := AtStmt.unique (reads.keys f hf) (S.site reads hf) site
  subst q'
  obtain rfl : s = t := Option.some.inj (hs.symm.trans S.stmt)
  exact ⟨p, payload, y, b, steps, S⟩

include reads hf in
/-- The statement that binds a reference to a part is the one that introduces it. -/
theorem spot_site {path : SPath} (spot : SpotOf (prm.storage src) f r R path) (site : AtStmt f r q)
    (hs : stmtAt f.body q = some s) :
    ∃ rp p payload y b steps, SourceOf (prm.storage src) f r rp q s p payload y b steps ∧ rp.run = false ∧
      rp.path ≠ [] ∧ rp.root = R ∧ rp.path = path := by
  obtain ⟨_, rp, selected, off, below, known, root, is⟩ := spot
  obtain ⟨p, payload, y, b, steps, S⟩ := source_site reads hf selected known (.inl below) site hs
  exact ⟨rp, p, payload, y, b, steps, S, off, below, root, is⟩

include reads hf in
/-- And so is that of a run. -/
theorem run_site (run : RunOf (prm.storage src) f r) (site : AtStmt f r q) (hs : stmtAt f.body q = some s) :
    ∃ rp p payload y b steps, SourceOf (prm.storage src) f r rp q s p payload y b steps ∧ rp.run = true := by
  obtain ⟨_, rp, selected, on, known⟩ := run
  obtain ⟨p, payload, y, b, steps, S⟩ := source_site reads hf selected known (.inr on) site hs
  exact ⟨rp, p, payload, y, b, steps, S, on⟩

include reads hf in
theorem SourceOf.not_atomic {rp : ReferentPlace} {p : Tree} {payload : SPath} {y : Tok} {b : String} {steps : List Tree}
    (S : SourceOf (prm.storage src) f r rp q s p payload y b steps) : s.stmt.prod ≠ "atomic_stmt" := by
  rcases S.from_ with ⟨decl, _⟩ | arm
  · rw [decl.1]
    decide
  · exact (arm_origin reads hf S.stmt arm).2

include reads hf in
/-- An atomic statement binds references to whole states only. -/
theorem atomic_whole (site : AtStmt f r q) (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "atomic_stmt") :
    ¬ PartOf (prm.storage src) f r := by
  rintro ⟨_, _, spot⟩
  obtain ⟨_, _, _, _, _, _, S, _⟩ := spot_site reads hf spot site hs
  exact S.not_atomic reads hf is

include reads hf in
theorem atomic_run (site : AtStmt f r q) (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "atomic_stmt") :
    ¬ RunOf (prm.storage src) f r := by
  intro run
  obtain ⟨_, _, _, _, _, _, S, _⟩ := run_site reads hf run site hs
  exact S.not_atomic reads hf is

include reads hf in
/-- A parameter refers to the whole of what it is passed. -/
theorem param_whole (mem : r ∈ f.params) : ¬ PartOf (prm.storage src) f r := by
  rintro ⟨_, _, _, _, selected, _, below, known, _⟩
  obtain ⟨_, _, _, _, _, _, _, S⟩ := selected_source reads hf selected known (.inl below)
  exact (S.site reads hf).localName reads hf mem

include reads hf in
theorem param_run (mem : r ∈ f.params) : ¬ RunOf (prm.storage src) f r := by
  rintro ⟨_, _, selected, on, known⟩
  obtain ⟨_, _, _, _, _, _, _, S⟩ := selected_source reads hf selected known (.inr on)
  exact (S.site reads hf).localName reads hf mem

include reads hf in
/-- The acts know no root that a binding of a run refers to the whole of. -/
theorem run_no_root {b : String} (run : RunOf (prm.storage src) f b) (at_ : SPos) : referentAt f at_ b = none := by
  cases point : referentAt f at_ b with
  | none => rfl
  | some R => exact (RunOf.no_points reads hf run R ⟨at_, point⟩).elim

include reads hf in
/-- The place such a statement borrows is one the source names. -/
theorem SourceOf.names {rp : ReferentPlace} {p : Tree} {payload : SPath} {y : Tok} {b : String} {steps : List Tree}
    (S : SourceOf (prm.storage src) f r rp q s p payload y b steps)
    (none_ : formedDescriptor (prm.storage src) p payload = none) :
    PlaceFrom (sourceFixes prm src sp f) (RootTypes.scopeReads prm sp src f q) p b steps := by
  refine ⟨⟨y, S.kids, S.scope⟩, S.known none_, fun a rest eq ref => ?_⟩
  obtain ⟨rb, chosen, known, _⟩ := S.base a rest eq ref
  cases on : rb.run with
  | true =>
    have run : RunOf (prm.storage src) f b := ⟨q, rb, chosen, on, known⟩
    exact .inl ⟨run, run_no_root reads hf run q⟩
  | false =>
    refine .inr ⟨?_, rb, chosen, on, known⟩
    by_cases whole : rb.path = []
    · exact .inl ⟨rb.root, q, selected_whole chosen on whole⟩
    · exact .inr ⟨rb.root, rb.path, q, rb, chosen, on, whole, known, rfl, rfl⟩

include reads hf in
/-- The place the statement that introduces a binding of a run borrows leads into a run. -/
theorem SourceOf.inside {rp : ReferentPlace} {p : Tree} {payload : SPath} {y : Tok} {b : String} {steps : List Tree}
    (S : SourceOf (prm.storage src) f r rp q s p payload y b steps) (on : rp.run = true) :
    (formedDescriptor (prm.storage src) p payload).isSome = true ∨
      InRun (sourceFixes prm src sp f) (RootTypes.scopeReads prm sp src f q) b steps := by
  rcases S.on on with desc | range | ⟨a, rest, rb, eq, ref, chosen, run⟩
  · exact .inl desc
  · exact .inr (.inl range)
  · obtain ⟨rb', chosen', known, _⟩ := S.base a rest eq ref
    cases chosen.symm.trans chosen'
    have run : RunOf (prm.storage src) f b := ⟨q, rb, chosen, run, known⟩
    exact .inr (.inr ⟨a, rest, eq, ref, run, run_no_root reads hf run q⟩)

include reads hf in
theorem no_referent (x : String) : ¬ (sourceFixes prm src sp f).Whole (referentName x) := fun h =>
  RootTypes.binding_no_referent reads hf (whole_bound reads hf h) x rfl

include reads hf in
theorem no_counted (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "for_stmt") {x : String}
    (binds : bindsIn s 0 = [x]) : ¬ (sourceFixes prm src sp f).Whole (binderName x (q ++ [0])) := by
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
theorem source_entry {sig : EntrySig σ} (entry : sp.entry f = some sig) : Enters (sourceFixes prm src sp f) sig := by
  obtain ⟨sig', entry', _, params, refs⟩ := reads.entry f hf
  cases entry.symm.trans entry'
  refine ⟨by simp [sourceFixes, entryKnown, entry], fun p hp R h => ?_, fun y hy => ?_, fun p _ _ => no_referent reads hf p.1,
    fun p hp => param_whole reads hf (params ▸ List.mem_map.2 ⟨p, hp, rfl⟩),
    fun p hp => param_run reads hf (params ▸ List.mem_map.2 ⟨p, hp, rfl⟩)⟩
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
    ∀ e ∈ entryKnown sp f, e.2.parameter ∈ f.params ∧ e.1 = referentName e.2.parameter := by
  obtain ⟨sig', entry', _, params, _⟩ := reads.entry f hf
  cases entry.symm.trans entry'
  intro e he
  have he : e ∈ (sourceFixes prm src sp f).known := he
  rw [(source_entry reads hf entry).known, (entryRoots_shape formed).known] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  exact ⟨params ▸ List.mem_map.2 ⟨p, List.mem_reverse.1 (List.mem_filter.1 hp).1, rfl⟩, rfl⟩

include reads hf in
theorem fixes_sound {sig : EntrySig σ} (entry : sp.entry f = some sig) (formed : sig.formed = true) :
    (sourceFixes prm src sp f).Sound := by
  have names := known_param reads hf entry formed
  have passed : ∀ R d, Destination f R → (R, d) ∈ (sourceFixes prm src sp f).known →
      (sourceFixes prm src sp f).passed d.parameter := by
    intro R d to hd
    obtain ⟨mem, eq⟩ := names (R, d) hd
    have eq : R = referentName d.parameter := eq
    refine ⟨mem, ?_⟩
    rcases to with root | ⟨y, hy, point⟩
    · exact absurd eq (RootTypes.binding_no_referent reads hf root _)
    · have same := referentName_inj (hy.symm.trans eq)
      rw [same, eq] at point
      exact point
  refine ⟨fun _ => version_one reads hf, fun y hy => (sourceFixes prm src sp f).whole_of hy.2, fun e he => ?_,
    fun r R d hr => passed R d (origin hr).2, fun r R path d spot => passed R d ?_⟩
  · rw [(names e he).2]
    exact no_referent reads hf _
  · obtain ⟨_, rp, selected, off, _, _, rfl, _⟩ := spot
    obtain ⟨_, hit, _, _, _, same⟩ := selected_parts selected
    cases same off
    exact destination_within f (Nat.le_refl _) _ _ _ hit

/-- The invariant used by `good_states` and `good_along` is sound for every
function of an accepted program. -/
theorem source_sound {R : Reader} {prog : SourceProgram} (accepts : R.Accepts prog) (reads : R.Reads prog)
    (laws : StateLaws (R.setting prog)) (f : SourceFn) (hf : f ∈ (R.source prog).fns) :
    (sourceFixes (R.params prog) (R.source prog) (R.stateParams prog) f).Sound := by
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R prog accepts reads laws hf
  exact fixes_sound reads hf entry (RootTypes.entry_formed placed entry)

end Kernel.DescribeProof.KnownReferents
