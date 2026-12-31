module

public import Whitefoot.DescribeProof.Formed
public import Whitefoot.DescribeProof.Forms.Simple

/-!
# The root of a loop's counter (part L8)

The binder of a counted loop is a root of each iteration's state. Its name ends
with the binder's position, so it is no referent's (`header_own`): the source
names it so (`headerOf`), and the rounds that settle the headers' summaries
leave it. The entries of the code are those the source gives its functions
(`entry_own`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.HeaderCounters

variable {σ : StateSetting}

/-- The root of the loop's counter stands for no referent. -/
def OwnCounter (h : HeaderInfo) : Prop := ∀ b, h.counted = some b → referentBinding b.root = none

/-! ## The points that are headers or entries -/

/-- The point is neither a loop's header nor a function's entry. -/
def Passing : Into σ SPt → Prop
  | .entry _ | .header .. => False
  | _ => True

/-- None of the points is a loop's header or a function's entry. -/
def Plain (pts : List (SPt × Into σ SPt)) : Prop := ∀ x ∈ pts, Passing x.2

theorem Plain.one {q : SPt} {i : Into σ SPt} (plain : Passing i) : Plain [(q, i)] := by
  intro x mem
  obtain rfl := List.mem_singleton.1 mem
  exact plain

theorem passChain_plain (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      Plain pts → Plain (passChain f inv base label start passed j pts).1
  | [], _, _, _, plain => by
    unfold passChain
    exact plain
  | .header _ :: _, _, _, _, plain => by
    unfold passChain
    exact plain
  | .invariant ipos :: rest, start, j, pts, plain => by
    unfold passChain
    cases at' : inv ipos with
    | none => exact passChain_plain f inv base label rest start (j + 1) pts plain
    | some i =>
      refine passChain_plain f inv base label rest _ (j + 1) _ fun x mem => ?_
      rcases List.mem_append.1 mem with old | new
      · exact plain x old
      · obtain rfl := List.mem_singleton.1 new
        exact trivial

theorem chainOf_plain (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    Plain (chainOf f inv e).2.1 := by
  unfold chainOf
  cases e.call with
  | none => exact passChain_plain f inv _ _ _ _ _ _ fun _ mem => by cases mem
  | some c => exact passChain_plain f inv _ _ _ _ _ _ (.one trivial)

section Function

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

theorem joined_plain {chains : List (EdgeChain σ)} {t : SourcePt} {r} (h : joinedOf prm src f chains t = some r) :
    Passing r.1.2 := by
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact trivial
  · split at h
    · cases h
      exact trivial
    · cases h

theorem exit_plain {e : SymEdge σ} {r} (h : e.exitPoints = some r) : Plain r.1 := by
  unfold SymEdge.exitPoints at h
  cases ended : e.exit with
  | none =>
    rw [ended] at h
    cases h
  | some v =>
    rw [ended] at h
    obtain rfl := Option.some.inj h
    cases e.call with
    | none => exact .one trivial
    | some c =>
      intro x mem
      rcases List.mem_cons.1 mem with rfl | later
      · exact trivial
      · obtain rfl := List.mem_singleton.1 later
        exact trivial

/-! ## The counters the source gives -/

theorem opened_own {q : SPos} {head : SourcePt} {edges : List (SymEdge σ)} {o : OpenHeader σ}
    (h : headerOf prm sp src f q head edges = some o) : OwnCounter o.info := by
  unfold headerOf at h
  split at h
  · dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      intro b eq
      cases eq
    · split at h
      · split at h
        · obtain rfl := Option.some.inj h
          intro b eq
          obtain rfl := Option.some.inj eq
          exact FormsProof.binder_own _ _
        · cases h
      · cases h
  · cases h

/-- The header the source gives has its counter, and so has the one the table
has, where the settled ones do. -/
theorem part_own {settled : List (SPt × HeaderInfo)} (own : ∀ x ∈ settled, OwnCounter x.2) {q : SPos}
    {part : HeaderPart σ} (h : Formed.fnHeaderPart prm sp src f settled q = some part) :
    OwnCounter part.2.2.2.2.2.info ∧
      ∀ y i, (y, i) ∈ part.1 → Passing i ∨ ∃ p acts info, i = .header p acts info ∧ OwnCounter info := by
  unfold Formed.fnHeaderPart headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e _ _ _ rest _
    cases opened : headerOf prm sp src f q e.dst (Formed.liveEdges prm sp src f) with
    | none =>
      rw [opened] at h
      cases h
    | some o =>
      rw [opened] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      have given := opened_own opened
      refine ⟨given, fun y i mem => ?_⟩
      rcases List.mem_append.1 mem with mem | last
      · rcases List.mem_cons.1 mem with here | later
        · cases here
          refine .inr ⟨_, _, _, rfl, ?_⟩
          cases found : settled.lookup ({ fn := f.name, pos := q, tag := "header" } : SPt) with
          | none => exact given
          | some info => exact own _ (Formed.mem_of_lookup _ _ _ found)
        · exact .inl (passChain_plain f _ _ _ rest _ 0 [] (fun _ mem => by cases mem) _ later)
      · cases List.mem_singleton.1 last
        exact .inl trivial
  · cases h

theorem built_own {settled : List (SPt × HeaderInfo)} (own : ∀ x ∈ settled, OwnCounter x.2) :
    ∀ x ∈ (buildFn prm sp src f settled).headers, OwnCounter x.2.info := by
  intro x mem
  unfold buildFn at mem
  cases entry : sp.entry f with
  | none =>
    rw [entry] at mem
    exact absurd mem List.not_mem_nil
  | some sig =>
    rw [entry] at mem
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 mem
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    exact (part_own own found).1

/-- A function's table has one entry, the source's, and each of its headers has
its counter. -/
theorem table_own {settled : List (SPt × HeaderInfo)} (own : ∀ x ∈ settled, OwnCounter x.2) {sig : EntrySig σ}
    (entry : sp.entry f = some sig) {y : SPt} {i : Into σ SPt}
    (mem : (y, i) ∈ (buildFn prm sp src f settled).table) :
    Passing i ∨ i = .entry sig ∨ ∃ p acts info, i = .header p acts info ∧ OwnCounter info := by
  rw [Formed.buildFn_table prm sp src f settled entry] at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_append.1 mem with mem | mem
        · rcases List.mem_append.1 mem with mem | mem
          · rcases List.mem_cons.1 mem with here | later
            · cases here
              exact .inr (.inl rfl)
            · exact .inl (passChain_plain f _ _ _ _ _ 0 [] (fun _ mem => by cases mem) _ later)
          · cases List.mem_singleton.1 mem
            exact .inl trivial
        · rcases Formed.edge_row entry mem with ⟨e, _, he, _⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
          · exact .inl (chainOf_plain f _ e _ he)
          · change i = _ at eq
            rw [eq]
            exact .inl trivial
          · change i = _ at eq
            rw [eq]
            exact .inl trivial
      · obtain ⟨part, hp, mem⟩ := List.mem_flatMap.1 mem
        obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
        exact ((part_own own found).2 _ _ mem).imp id .inr
    · obtain ⟨r, hr, eq⟩ := List.mem_map.1 mem
      obtain ⟨t, _, found⟩ := List.mem_filterMap.1 hr
      have same : r.1.2 = i := congrArg Prod.snd eq
      exact .inl (by rw [← same]; exact joined_plain found)
  · obtain ⟨r, hr, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, _, found⟩ := List.mem_filterMap.1 hr
    exact .inl (exit_plain found _ mem)

/-! ## The rounds that settle the headers -/

theorem round_own {c : FnCode σ} {gone : List (SPt × String)} {hs : List (SPt × HeaderInfo)}
    (own : ∀ x ∈ hs, OwnCounter x.2) : ∀ x ∈ c.joinRound gone hs, OwnCounter x.2 := by
  intro x mem
  obtain ⟨⟨H, info⟩, hy, rfl⟩ := List.mem_map.1 mem
  exact own (H, info) hy

theorem rounds_own {c : FnCode σ} {gone : List (SPt × String)} : ∀ (n : Nat) (hs out : List (SPt × HeaderInfo)),
    c.rounds gone n hs = some out → (∀ x ∈ hs, OwnCounter x.2) → ∀ x ∈ out, OwnCounter x.2
  | 0, _, _, h, _ => by cases h
  | n + 1, hs, out, h, own => by
    unfold FnCode.rounds at h
    dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      exact own
    · exact rounds_own n _ out h (round_own own)

theorem settle_own {c : FnCode σ} {s : Nat} {hs : List (SPt × HeaderInfo)} (h : c.settle s = some hs)
    (own : ∀ x ∈ c.headers, OwnCounter x.2.info) : ∀ x ∈ hs, OwnCounter x.2 := by
  have start : ∀ x ∈ c.headers.map (fun (x : SPt × OpenHeader σ) => (x.1, x.2.header fun _ _ _ => none)),
      OwnCounter x.2 := by
    intro x mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
    exact own y hy
  unfold FnCode.settle at h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h
    exact start
  · obtain ⟨settled, found, rfl⟩ := Option.map_eq_some_iff.1 h
    have each : ∀ x ∈ settled, OwnCounter x.2 := by
      clear h
      revert found
      generalize (c.headers.map fun x => x.2.holders.length).sum + 1 = n
      generalize ([] : List (SPt × String)) = gone
      induction n generalizing gone with
      | zero =>
        intro found
        unfold FnCode.settle.go at found
        cases found
      | succ n ih =>
        intro found
        unfold FnCode.settle.go at found
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
        obtain ⟨out, rounds, rest⟩ := found
        split at rest
        · obtain rfl := Option.some.inj rest
          exact rounds_own _ _ _ rounds start
        · exact ih _ rest
    intro x mem
    obtain ⟨⟨H, info⟩, hy, rfl⟩ := List.mem_map.1 mem
    dsimp only
    split
    · rename_i o found
      exact own _ (Formed.mem_of_lookup _ _ _ found)
    · exact each (H, info) hy

end Function

variable {R : Reader} {src : SourceProgram}

/-- The entries of a source's symbolic code are those of its functions, and the
counter of each of its headers is at a root that stands for no referent. -/
theorem symbolic_own_named (reads : R.Reads src) {q : SPt} {i : Into (R.setting src) SPt}
    (mem : (q, i) ∈ (R.symbolic src).table) :
    Passing i ∨ (∃ f ∈ (R.source src).fns, q.fn = f.name ∧ ∃ sig, (R.stateParams src).entry f = some sig ∧ i = .entry sig) ∨
      ∃ p acts info, i = .header p acts info ∧ OwnCounter info := by
  rw [Formed.symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  obtain ⟨settled, own, table⟩ : ∃ settled : List (SPt × HeaderInfo), (∀ x ∈ settled, OwnCounter x.2) ∧
      (Formed.partOf R src f).table =
        (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table := by
    unfold Formed.partOf settledFn
    dsimp only
    split
    · exact ⟨[], fun _ h => (by cases h), rfl⟩
    · split
      · rename_i hs found
        exact ⟨hs, settle_own found (built_own fun _ h => (by cases h)), rfl⟩
      · exact ⟨[], fun _ h => (by cases h), rfl⟩
  have fn := Formed.part_named R src reads hf _ mem
  rw [table] at mem
  exact (table_own own entry mem).imp id (.imp (fun eq => ⟨f, hf, fn, sig, entry, eq⟩) id)

theorem symbolic_own (reads : R.Reads src) {q : SPt} {i : Into (R.setting src) SPt}
    (mem : (q, i) ∈ (R.symbolic src).table) :
    Passing i ∨ (∃ f ∈ (R.source src).fns, ∃ sig, (R.stateParams src).entry f = some sig ∧ i = .entry sig) ∨
      ∃ p acts info, i = .header p acts info ∧ OwnCounter info := by
  exact (symbolic_own_named reads mem).imp id (.imp
    (fun ⟨f, hf, _, sig, entry, eq⟩ => ⟨f, hf, sig, entry, eq⟩) id)

/-- What a point of the code is entered by, where that is not the empty step
of a point the code does not list, is in its table. -/
theorem into_mem {c : SrcCode σ} {p : SPt} {i : Into σ SPt} (into : SymCode.into c p = i) (listed : i ≠ .step p []) :
    (p, i) ∈ c.table := by
  change ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = i at into
  cases found : c.table.find? (·.1 == p) with
  | none =>
    rw [found] at into
    exact absurd into.symm listed
  | some x =>
    rw [found] at into
    have into : x.2 = i := into
    have key : (x.1 == p) = true := List.find?_some (p := fun y : SPt × Into σ SPt => y.1 == p) found
    rw [← into, ← eq_of_beq key]
    exact List.mem_of_find?_eq_some found

theorem header_own (reads : R.Reads src) {q p : SPt} {acts : List (Act (R.setting src))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header p acts h) : OwnCounter h := by
  rcases symbolic_own reads (into_mem into fun eq => by cases eq) with plain | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq, own⟩
  · exact plain.elim
  · cases eq
  · cases eq
    exact own

theorem entry_own (reads : R.Reads src) {q : SPt} {sig : EntrySig (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .entry sig) :
    ∃ f ∈ (R.source src).fns, (R.stateParams src).entry f = some sig := by
  rcases symbolic_own reads (into_mem into fun eq => by cases eq) with plain | ⟨f, hf, _, entry, eq⟩ | ⟨_, _, _, eq, _⟩
  · exact plain.elim
  · cases eq
    exact ⟨f, hf, entry⟩
  · cases eq

end DescribeProof.HeaderCounters
end Kernel
