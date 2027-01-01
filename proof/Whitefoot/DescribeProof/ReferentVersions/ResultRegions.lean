module

public import Whitefoot.DescribeProof.ReferentVersions.ResultStorage
public import Whitefoot.DescribeProof.CalleeEnds.ExitSources
public import Whitefoot.StateProof.EntryApart

/-! # Regions of a result destination at the caller's original arguments -/

@[expose] public section

namespace Kernel.ReferentVersions

open StateProof StateProof.WholeTyped RegionReads DescribeProof DescribeProof.RootsMade

variable {σ : StateSetting}

/-- Only direct positions in clauses need to be present. A row has its own
selection proof, including for the suffix of an unoccupied slot. -/
structure EntryOffsets (σ : StateSetting) (d : FormalReads) (eval : Term → Option Int) : Prop where
  counted : ∀ row ∈ d.rows, ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int)
  known : ∀ region ∈ (clausesOf d).regions σ eval false, ObservationStep.missing ∉ region

theorem EntryOffsets.selecting {d : FormalReads} {eval : Term → Option Int} {ty : σ.Ty}
    (offsets : EntryOffsets σ d eval) (rows : ∀ row ∈ d.rows, row.Selects σ ty) :
    ∀ o ∈ d.regions σ eval false, Selecting σ (fun x => eval (.name x)) o ty := by
  intro o mem
  have clause : o ∈ (clausesOf d).regions σ eval false → Selecting σ (fun x => eval (.name x)) o ty :=
    fun ho => plain_selecting _ _ (EntryApart.clause_plain o ho) (offsets.known o ho)
  unfold FormalReads.regions at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.1 mem
      exact row_selecting row (rows row hr) (offsets.counted row hr)
    · exact clause (List.mem_append_left _ (List.mem_append_right _ mem))
  · exact clause (List.mem_append_right _ mem)

/-- The entry comparison checks both snapshots. Write-back only
needs the regions that read the current one. -/
private theorem current_clause {d : FormalReads} {eval : Term → Option Int} {o : ObservationPath}
    (mem : o ∈ (clausesOf d).regions σ eval false) : o ∈ (clausesOf d).regions σ eval true := by
  rcases List.mem_append.mp mem with left | post
  · rcases List.mem_append.mp left with row | req
    · exact List.mem_append_left _ (List.mem_append_left _ row)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp req
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨(List.mem_filter.mp hu).1, rfl⟩, rfl⟩))
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp post
  exact List.mem_append_right _
    (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨(List.mem_filter.mp hu).1, rfl⟩, rfl⟩)

/-- A named integer in the entry memo is read independently of how
far the corresponding path can be followed in the captured storage. -/
theorem frozen_integer {st : State σ} {entry : Store} {memo : List (String × Option Held)}
    {d : FormalReads} {x : String} {ty : σ.Ty} {bits : Nat} {signed : Bool} {z : Int}
    (param : x ∈ d.params) (typed : st.tyOf (entryVerName x) = some ty)
    (value : contentIn memo (entryVerName x) = some (.owned (.int bits signed z))) :
    frozenIndex st entry memo d (.name x) = some z := by
  unfold frozenIndex
  dsimp only
  unfold evalInt
  simp only [evalVal, List.lookup_nil]
  split
  · next e found =>
    have name : e.name = x := by simpa using List.find?_some found
    obtain ⟨y, _, made⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
    split at made
    · next t h _ read =>
      cases made
      change y = x at name
      subst y
      cases Option.some.inj (read.symm.trans value)
      rfl
    · cases made
  · next absent =>
    let τ : RelSetting := { σ.toRelSetting with History := Unit, refValid := fun _ _ => true }
    let e : RootEntry τ := { name := x, root := .binding ([], 0) x, held := .owned (.int bits signed z), ty }
    apply False.elim
    apply List.find?_eq_none.mp absent e
    · exact List.mem_filterMap.mpr ⟨x, param, by rw [typed, value]⟩
    · exact beq_iff_eq.mpr rfl

/-- Read a position of the initial activation straight from the
argument supplied at entry, including positions in postconditions. -/
theorem entry_integer (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrival : EntryArrival σ sig a) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known) {x : String} {ty : σ.Ty}
    {p : Place} {bits : Nat} {signed : Bool} {z : Int}
    (param : (x, ty, false) ∈ sig.params) (placed : a.place x = some p)
    (held : a.store.get? p = some (.owned (.int bits signed z))) :
    entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name x) = some z := by
  obtain ⟨y, _, _, _, rfl⟩ := HeldReferences.entry_observed_of_mem arrival.1 known
  unfold entryIndex
  rw [← entry_frozenIndex laws arrival y]
  obtain ⟨value, typed⟩ := entry_param_content laws arrival param placed held
  exact frozen_integer (List.mem_map.mpr ⟨_, param, rfl⟩) typed value

/-- Declared bounds suffice for a by-value parameter. Preserve the
lower bound so a row can require a natural offset. -/
theorem entry_range (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrival : EntryArrival σ sig a) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known) {x : String} {ty : σ.Ty} {lo hi : Int}
    (param : (x, ty, false) ∈ sig.params) (bounds : σ.range ty = some (lo, hi)) :
    ∃ z, entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name x) = some z ∧ lo ≤ z ∧ z ≤ hi := by
  obtain ⟨p, h, placed, stored, typed, own, _⟩ := arrival.2.2.2.1 x ty false param
  obtain ⟨v, rfl⟩ := own rfl
  have fits : σ.typed v ty = true := (Bool.and_eq_true_iff.mp typed).2
  obtain ⟨b, s, z, rfl, low, high⟩ := laws.ranges v ty lo hi fits bounds
  exact ⟨z, entry_integer laws arrival known param placed stored, low, high⟩

/-- A word supplied as a row position counts even when its
parameter type has no explicit interval in the state setting. -/
theorem entry_word (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrival : EntryArrival σ sig a) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known) {x : String} {ty : σ.Ty} {p : Place} {z : Int}
    (param : (x, ty, false) ∈ sig.params) (placed : a.place x = some p)
    (held : a.store.get? p = some (.owned (.int 64 false z))) :
    ∃ k : Nat, entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name x) = some (k : Int) := by
  obtain ⟨q, h, place, get, typed, _⟩ := arrival.2.2.2.1 x ty false param
  cases Option.some.inj (place.symm.trans placed)
  cases Option.some.inj (get.symm.trans held)
  have fits : σ.typed (.int 64 false z) ty = true := (Bool.and_eq_true_iff.mp typed).2
  have nonneg := laws.count_words.counts z ty fits
  exact ⟨z.toNat, (entry_integer laws arrival known param placed held).trans
    (congrArg some (Int.toNat_of_nonneg nonneg).symm)⟩

/-- A named integer constant is read from its stored value when
present and from the declaration otherwise. Entry parameters cannot
shadow it in the frozen frame. -/
private theorem constant_position {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrival : EntryArrival σ sig a) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known) {x : String} {ty : σ.Ty} {z : Int}
    {k : Option Int} (decl : σ.constant x = some (ty, k))
    (value : k = some z ∨ ∃ bits signed, a.entry.get? ⟨.constant x, []⟩ = some (.owned (.int bits signed z))) :
    entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name x) = some z := by
  obtain ⟨_, _, _, _, rfl⟩ := HeldReferences.entry_observed_of_mem arrival.1 known
  unfold entryIndex frozenIndex
  dsimp only
  unfold evalInt
  simp only [evalVal, List.lookup_nil]
  split
  · next e found =>
    have name : e.name = x := by simpa using List.find?_some found
    obtain ⟨y, mem, made⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
    split at made
    · cases made
      change y = x at name
      subst y
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp (show x ∈ sig.params.map (·.1) from mem)
      have absent := ((params_apart arrival.1).2.2 p hp).1
      rw [eq, decl] at absent
      cases absent
    · cases made
  · rcases value with rfl | ⟨b, s, get⟩
    · have store := arrival.2.2.2.2.1 x ty (some z) decl
      cases get : a.entry.get? ⟨.constant x, []⟩ with
      | none => simp [constRead, decl, get, Val.asInt]
      | some h =>
        obtain ⟨b, s, rfl⟩ := store.2 z h rfl (store.1.symm.trans get)
        simp [constRead, decl, get, Cursor.value?, Val.ofOwned, Val.asInt]
    · simp [constRead, decl, get, Cursor.value?, Val.ofOwned, Val.asInt]

/-- A retained postcondition name without an entry value must
come from a parameter with no declared integer range or a constant
with no declared number. The result and bound variables do not
participate in this lookup. -/
theorem missing_post_name (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrival : EntryArrival σ sig a) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known) {u : ReadUse} {x : String}
    (keep : u.keepPosition σ d false (.name x) = true)
    (missing : entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name x) = none) :
    (∃ ty, (x, ty, false) ∈ sig.params ∧ σ.range ty = none) ∨
      ∃ ty, σ.constant x = some (ty, none) := by
  have kind := (Bool.and_eq_true_iff.mp keep).2
  simp only [Bool.false_or, Term.positionArithmetic, Bool.or_eq_true, List.contains_iff_mem] at kind
  rcases kind with byValue | constant
  · obtain ⟨_, _, _, _, rfl⟩ := HeldReferences.entry_observed_of_mem arrival.1 known
    change x ∈ (sig.params.filter fun p => !p.2.2).map (·.1) at byValue
    obtain ⟨⟨n, ty, ref⟩, mem, eq⟩ := List.mem_map.mp byValue
    change n = x at eq
    subst n
    obtain ⟨param, mode⟩ := List.mem_filter.mp mem
    cases ref with
    | true => cases mode
    | false =>
      cases bounds : σ.range ty with
      | none => exact .inl ⟨ty, param, bounds⟩
      | some pair =>
        obtain ⟨lo, hi⟩ := pair
        obtain ⟨z, found, _⟩ := entry_range laws arrival known param bounds
        cases missing.symm.trans found
  · obtain ⟨⟨ty, k⟩, decl⟩ := Option.isSome_iff_exists.mp constant
    cases k with
    | none => exact .inr ⟨ty, decl⟩
    | some z => cases missing.symm.trans (constant_position arrival known decl (.inl rfl))

/-- Offsets after the first selection. A missing first step is
rejected by the entry comparison itself. Expressions used as offsets
have separate observations for their own reads. -/
def pathOffsets : Term → List Term
  | .field t _ | .payload t .. | .measure t _ => pathOffsets t
  | .index t i => pathOffsets t ++ (match t with | .deref _ => [] | _ => [i])
  | _ => []

private theorem missing_first (pos : Term → ObservationStep) :
    ∀ t : Term, (∀ i ∈ pathOffsets t, pos i ≠ .missing) →
      .missing ∈ t.observation pos → ∃ rest, t.observation pos = .missing :: rest
  | .deref _ => fun _ mem => (List.not_mem_nil mem).elim
  | .lit .. | .flt .. | .name _ | .entry _ | .row .. | .add .. | .sub .. | .mul .. => fun _ _ => ⟨[], rfl⟩
  | .field t _ | .payload t .. | .measure t _ => by
    intro ok mem
    rw [Term.observation] at mem ⊢
    rcases List.mem_append.mp mem with earlier | last
    · obtain ⟨rest, eq⟩ := missing_first pos t ok earlier
      rw [eq]
      exact ⟨_, rfl⟩
    · cases List.mem_singleton.mp last
  | .index t i => by
    intro ok mem
    rw [Term.observation] at mem ⊢
    rcases List.mem_append.mp mem with earlier | last
    · obtain ⟨rest, eq⟩ := missing_first pos t (fun j hj => ok j (List.mem_append_left _ hj)) earlier
      rw [eq]
      exact ⟨_, rfl⟩
    · have eq := (List.mem_singleton.mp last).symm
      by_cases atRoot : ∃ x, t = .deref x
      · obtain ⟨x, rfl⟩ := atRoot
        rw [eq]
        exact ⟨[], rfl⟩
      apply False.elim
      refine ok i ?_ eq
      rw [pathOffsets]
      · apply List.mem_append_right
        cases t with
        | deref x => exact (atRoot ⟨x, rfl⟩).elim
        | _ => exact List.mem_cons_self
      · exact fun x eq => atRoot ⟨x, eq⟩

/-- Only a retained name needs an independent value. Literals
evaluate directly and an undefined compound offset gives index -1. -/
def ClauseNames (σ : StateSetting) (d : FormalReads) (eval : Term → Option Int) : Prop :=
  ∀ (req : Bool) (u : ReadUse), u ∈ (if req then d.requirements else d.postconditions) → u.selection = some false →
    ∀ x, Term.name x ∈ pathOffsets u.term → u.keepPosition σ d req (.name x) = true →
      ∃ z, eval (.name x) = some z

theorem entry_offsets {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrival : EntryArrival σ sig a) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known)
    (counted : ∀ row ∈ d.rows, ∀ n ∈ row.positions, ∃ k : Nat,
      entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name n) = some (k : Int))
    (names : ClauseNames σ d (entryIndex σ sig a.entry (entryFrame σ sig a).roots d)) :
    EntryOffsets σ d (entryIndex σ sig a.entry (entryFrame σ sig a).roots d) := by
  obtain ⟨x, ty, param, rfl, rfl⟩ := HeldReferences.entry_observed_of_mem arrival.1 known
  obtain ⟨p, h, placed, stored, _, _, ref⟩ := arrival.2.2.2.1 x ty true param
  obtain ⟨_, _, _, _, referent, _⟩ := ref rfl
  have checked := (compared_typed arrival.2.2.1 known
    (entryFrame_lookup arrival.1 param placed stored) referent).2
  let d := formalReads σ sig x
  let eval := entryIndex σ sig a.entry (entryFrame σ sig a).roots d
  refine ⟨counted, ?_⟩
  intro region member missing
  have valid := checked region (current_clause member)
  have clause : ∀ (req : Bool) (u : ReadUse), u ∈ (if req then d.requirements else d.postconditions) → u.selection = some false →
      region = u.region σ d req eval → False := by
    intro req u mem current eq
    let pos := fun t => if u.keepPosition σ d req t then keptStep eval t else ObservationStep.every
    change region = u.term.observation pos at eq
    have ok : ∀ i ∈ pathOffsets u.term, pos i ≠ .missing := by
      intro i hi
      unfold pos
      split
      · next keep =>
        unfold keptStep
        cases got : eval i.norm with
        | some z => simp
        | none =>
          cases i with
          | name n =>
            obtain ⟨z, found⟩ := names req u mem current n hi keep
            change eval (.name n) = none at got
            cases got.symm.trans found
          | lit b s z =>
            have lit : eval (Term.lit b s z).norm = some z := rfl
            rw [lit] at got
            contradiction
          | _ => simp [Term.direct]
      · simp
    rw [eq] at missing valid
    obtain ⟨rest, first⟩ := missing_first pos u.term ok missing
    dsimp only at valid
    rw [first, observe_missing] at valid
    cases valid
  rcases List.mem_append.mp member with left | post
  · rcases List.mem_append.mp left with row | req
    · exact List.not_mem_nil (show region ∈ ([] : List ObservationPath) from row)
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp req
    exact clause true u (List.mem_filter.mp hu).1
      (by simpa using (List.mem_filter.mp hu).2) eq.symm
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp post
  exact clause false u (List.mem_filter.mp hu).1
      (by simpa using (List.mem_filter.mp hu).2) eq.symm

/-- Cases left for a retained contract index after reading the
declared ranges, constant values and actual integer arguments. -/
structure UnresolvedName {σ : StateSetting} (sig : EntrySig σ) (a : ArrivalAt σ)
    (req : Bool) (x : String) : Prop where
  parameter : ∀ ty, (x, ty, false) ∈ sig.params → σ.range ty = none ∧
    ∀ p, a.place x = some p → ∀ bits signed z, a.store.get? p ≠ some (.owned (.int bits signed z))
  constant : ∀ ty z, σ.constant x ≠ some (ty, some z)
  stored : ∀ ty k, σ.constant x = some (ty, k) → ∀ bits signed z,
    a.entry.get? ⟨.constant x, []⟩ ≠ some (.owned (.int bits signed z))
  post : req = false → (∃ ty, (x, ty, false) ∈ sig.params ∧ σ.range ty = none) ∨
    ∃ ty, σ.constant x = some (ty, none)

theorem unresolved_name (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrival : EntryArrival σ sig a) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known) {u : ReadUse} {req : Bool} {x : String}
    (keep : u.keepPosition σ d req (.name x) = true)
    (missing : entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name x) = none) :
    UnresolvedName sig a req x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ty param
    constructor
    · cases bounds : σ.range ty with
      | none => rfl
      | some pair =>
        obtain ⟨lo, hi⟩ := pair
        obtain ⟨_, found, _⟩ := entry_range laws arrival known param bounds
        cases missing.symm.trans found
    · intro p at_ bits signed z stored
      cases missing.symm.trans (entry_integer laws arrival known param at_ stored)
  · intro ty z decl
    cases missing.symm.trans (constant_position arrival known decl (.inl rfl))
  · intro ty k decl bits signed z stored
    cases missing.symm.trans (constant_position arrival known decl (.inr ⟨bits, signed, stored⟩))
  · rintro rfl
    exact missing_post_name laws arrival known keep missing

/-- For a row, only positions without a counted word, nonnegative
integer argument, bounded unsigned parameter or natural constant
need another source of evidence. -/
structure UncountedPosition {σ : StateSetting} (sig : EntrySig σ) (a : ArrivalAt σ)
    (x : String) : Prop where
  parameter : ∀ ty, (x, ty, false) ∈ sig.params →
    (∀ lo hi, σ.range ty = some (lo, hi) → lo < 0) ∧
    ∀ p, a.place x = some p → ∀ bits signed z, a.store.get? p = some (.owned (.int bits signed z)) →
      z < 0 ∧ (bits = 64 → signed ≠ false)
  constant : ∀ ty z, σ.constant x = some (ty, some z) → z < 0
  stored : ∀ ty k, σ.constant x = some (ty, k) → ∀ bits signed z,
    a.entry.get? ⟨.constant x, []⟩ = some (.owned (.int bits signed z)) → z < 0

theorem uncounted_position (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrival : EntryArrival σ sig a) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known) {x : String}
    (missing : ¬ ∃ k : Nat, entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name x) = some (k : Int)) :
    UncountedPosition sig a x := by
  have negative : ∀ z, entryIndex σ sig a.entry (entryFrame σ sig a).roots d (.name x) = some z → z < 0 := by
    intro z read
    by_cases ok : 0 ≤ z
    · exact (missing ⟨z.toNat, read.trans (congrArg some (Int.toNat_of_nonneg ok).symm)⟩).elim
    omega
  refine ⟨?_, fun _ _ decl => negative _ (constant_position arrival known decl (.inl rfl)),
    fun _ _ decl b s _ get => negative _ (constant_position arrival known decl (.inr ⟨b, s, get⟩))⟩
  intro ty param
  constructor
  · intro lo hi bounds
    obtain ⟨z, found, low, _⟩ := entry_range laws arrival known param bounds
    exact Int.lt_of_le_of_lt low (negative z found)
  · intro p at_ bits signed z held
    refine ⟨negative z (entry_integer laws arrival known param at_ held), ?_⟩
    rintro rfl rfl
    exact missing (entry_word laws arrival known param at_ held)

/-- Read the entry versions at their original bindings, even when the
current version of a parameter holds a different value. -/
theorem frozen_at_start (laws : StateLaws σ) {sig : EntrySig σ} {a b : ArrivalAt σ} {T : State σ}
    (arrival : EntryArrival σ sig b) (entry : a.entry = b.entry)
    (places : ∀ p ∈ sig.params, a.place p.1 = b.place p.1)
    (wf : T.WellFormed = true) (nodes : ∀ n ∈ (entryRoots σ sig).nodes, n ∈ T.nodes) (x : String) :
    let d := formalReads σ sig x
    frozenIndex T a.entry (a.inputs d) d = entryIndex σ sig b.entry (entryFrame σ sig b).roots d := by
  intro d
  unfold entryIndex
  rw [← entry_frozenIndex laws arrival x, entry]
  apply frozenIndex_eq
  intro y hy
  obtain ⟨⟨z, t, ref⟩, hp, eq⟩ := List.mem_map.1 (show y ∈ sig.params.map (·.1) from hy)
  change z = y at eq
  subst y
  obtain ⟨p, h, at_, held, _⟩ := arrival.2.2.2.1 z t ref hp
  have read := (entry_param_content laws arrival hp at_ held).1
  refine ⟨(JoinCovered.within_tyOf wf nodes (Iterations.has_of_content read)).symm, ?_⟩
  have same : a.place z = b.place z := places _ hp
  rw [Iterations.inputs_content a d hy, same, at_, Option.bind_some, entry, arrival.2.1, held, read]

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {q : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
  {a1 a2 : ArrivalAt (R.setting src)}

/-- At a nested activation the entry comparison provides the positions.
The program's first activation has no calling row. -/
theorem result_regions (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (at_ : ArgumentsAt R src m prior s f q before info after st inputs a1 args)
    (entry : a2.entry = a1.entry) (place : a2.place = a1.place)
    (initial : ∀ first g, Execution (R.started src start received) env [first] → Ready first s g →
      ∀ fn ∈ (R.source src).fns, g.point = entryOf fn → ∀ sig, (R.stateParams src).entry fn = some sig →
        let b := R.reading src first [] s g
        EntryArrival (R.setting src) sig b → ∀ r d, (r, d) ∈ (entryRoots (R.setting src) sig).known →
          (∀ row ∈ d.rows, ∀ n ∈ row.positions, ¬ UncountedPosition sig b n) ∧
            ∀ (req : Bool) (u : ReadUse), u ∈ (if req then d.requirements else d.postconditions) → u.selection = some false →
              ∀ x, Term.name x ∈ pathOffsets u.term → u.keepPosition (R.setting src) d req (.name x) = true →
                ¬ UnresolvedName sig b req x) (r : String) :
    TargetRegions (callContinuation (R.setting src) (st.applyAll before) info) a2 r := by
  letI := R.bodyTypes src
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨⟨first, prev, g, e, began⟩, _⟩ := traced_places know h.accepts so.execution at_.traced (List.suffix_refl _)
  obtain ⟨sig, into⟩ := began.into
  obtain ⟨_, _, _, way⟩ := began.way
  obtain ⟨fn, hg, ename, sigEntry⟩ :
      ∃ fn ∈ (R.source src).fns, e.fn = fn.name ∧ (R.stateParams src).entry fn = some sig := by
    rcases HeaderCounters.symbolic_own_named h.reads (HeaderCounters.into_mem into (by intro h; cases h)) with
      bad | ⟨fn, hg, name, _, found, eq⟩ | ⟨_, _, _, bad, _⟩
    · exact bad.elim
    · cases eq
      exact ⟨_, hg, name, found⟩
    · cases bad
  have name := began.fn.trans ((way_fn h.reads way).symm.trans ename)
  obtain ⟨point, _, _, i, j, body, decl, view, n, o, K, _⟩ := began_row h covered free so began hg name
  have node : w.nodeOf.node (entryOf fn) = some (i, j) := by rw [← point]; exact K.node
  have arrival := began.arrival sig into
  have earlier : DescribedSoFar (R := R) src env start received first prev := by
    rcases List.suffix_cons_iff.1 began.sub with eq | sub
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact so
    · exact soFar_before so sub
  have record := CalleeEnds.exit_record h.accepts h.reads h.laws hg sigEntry arrival.1 at_.state name
  obtain ⟨_, good, call⟩ := call_transfer h.accepts h.reads at_.into at_.state
  obtain ⟨adds, wf⟩ := Identities.acts_ok h.laws before st record.wf good
  obtain ⟨_, _, _, _, calls, _⟩ := transfersExtend _ (R.derives src) h.laws
  have grows := calls _ _ wf call
  have once := (call_from h.laws wf call).once (acts_once h.laws (Extend.wellFormed_iff.1 record.wf) good
    (states_once h.accepts h.reads h.laws _ _ at_.state))
  intro old mem d formal ty typed
  have posted := post_listed at_.into at_.state
  obtain ⟨_, _, listed⟩ := listed_at_entry (pre := []) (post := after) h.static hg posted name node K.code K.view
    formal (once.listed_ver mem) typed
  have known : (r, d) ∈ (entryRoots (R.setting src) sig).known := by
    rw [← (KnownReferents.source_entry h.reads hg sigEntry).known]
    change (r, d) ∈ knownOf R src fn
    rw [← (known_along (pre := []) (post := after) h hg posted name).2]
    exact Growing.known_of_formal formal
  have offsets : EntryOffsets (R.setting src) d (entryIndex (R.setting src) sig first.store
      (entryFrame (R.setting src) sig (R.reading src first prev s g)).roots d) := by
    by_cases empty : prev = []
    · subst prev
      obtain ⟨counted, names⟩ := initial first g earlier.execution began.ready fn hg point sig sigEntry arrival r d known
      have offsets := entry_offsets arrival known (by
        intro row mem n pos
        apply Classical.byContradiction
        exact fun missing => counted row mem n pos (uncounted_position h.laws arrival known missing)) (by
        intro req u mem current x pos keep
        cases read : entryIndex (R.setting src) sig (R.reading src first [] s g).entry
            (entryFrame (R.setting src) sig (R.reading src first [] s g)).roots d (.name x) with
        | some z => exact ⟨z, rfl⟩
        | none => exact (names req u mem current x pos keep (unresolved_name h.laws arrival known keep read)).elim)
      rw [arrival.2.1] at offsets
      exact offsets
    · have pos := (h.entered free first prev earlier.execution earlier.inOrder empty s g began.ready began.arrives
        began.first fn hg point sig sigEntry i j body decl view n o K.node K.code K.view).1
      exact ⟨pos.counted r d known, fun o mem => pos.known r d known o (current_clause mem)⟩
  obtain ⟨x, _, _, _, rfl⟩ := HeldReferences.entry_observed_of_mem arrival.1 known
  have same := entry.trans (at_.entry.trans (began.entry.trans began.read.symm))
  have places : ∀ p ∈ sig.params, a2.place p.1 = (R.reading src first prev s g).place p.1 := by
    obtain ⟨_, found, _, names, _⟩ := h.reads.entry fn hg
    cases sigEntry.symm.trans found
    intro p hp
    have own := (FormsProof.params_own h.reads hg p.1 (by rw [← names]; exact List.mem_map_of_mem hp)).1
    rw [place, at_.place, FormsProof.reading_place own, FormsProof.reading_place own, began.act_]
  have index := frozen_at_start h.laws arrival same places grows.2
    (fun k hk => grows.1.1.1 k (adds k (record.nodes k hk))) x
  rw [began.read] at index
  rw [index]
  exact offsets.selecting listed.selects

end Kernel.ReferentVersions
