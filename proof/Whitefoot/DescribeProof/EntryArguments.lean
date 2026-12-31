module

public import Whitefoot.CallProof.Covers
public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.EntriesProof
public import Whitefoot.DescribeProof.EntryGiven
public import Whitefoot.DescribeProof.OwnWriteApart
public import Whitefoot.DescribeProof.PassedArguments
public import Whitefoot.DescribeProof.PassedRows
public import Whitefoot.DescribeProof.Returns.Compared
public import Whitefoot.DescribeProof.TakenFrom
public import Whitefoot.StateProof.EntryApart

/-!
# The arguments a row passes are apart at the entry of the function (part L8, #2165)

`entryArgumentsApart` proves `EntryArgumentsApart`. A caller compares the places the
row and the contract of the function it calls select from the arguments, and finds
them apart where one is written (`comparedApart`). For a signature with only value parameters, `values_only` gives an empty comparison.
For source functions the proof reads reference parameters where the
activation begins, at the node of the function's first point: what chapter 9 says
there of the function's own row holds in that machine's store (`NodeRow`), and
`StateProof.EntryApart.comparedApart_entry` takes it to the places the states compare.

For a supplied function, `incoming` recovers the actual declaration, the
caller's comparison and the arguments it passed. `direct_installed` derives
the observations there and transfers the list through evaluation and binding.
The reading owes the types, positions and operand paths at the call.
No site inside the library is used.

What it needs of each reference parameter is its `EntryAt`:

- the row that entered the function gave it a reference to values of its type
  (`passed_meets`), and binds the same reference again under the name chapter 9 reads
  (`entering_copies`);
- the regions of its row and its contract are paths chapter 9 compares
  (`DescribePremises.entries`), where no entry goes on after a selection of many
  elements (`entry_ends`);
- the positions of those regions have one value in both readings, and what it leads to
  has its type (`DescribePremises.entered`).

A position of a requirement that a read gives may have no value. The region then
selects no element, and the requirement says nothing of one [REL-4], so the proof
takes no premise that the read is defined.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.EntryArguments

open StateProof RootsLive _root_.Kernel.DescribeProof.Formed

/-! ## What the entered activation keeps of each reference -/

section Row

variable {Ty P : Type} [DecidableEq Ty]

theorem argsMatch_types {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId} {sa : AState Ty} :
    ∀ (tys : List Ty) (as : List (Arg Ty)) (hs : List Held),
      argsMatch c val store act sa tys as hs = true → hs.length = tys.length
  | [], [], [], _ => rfl
  | [], [], _ :: _, ok => by simp [argsMatch] at ok
  | [], .own _ :: _, hs, ok => by cases hs <;> simp [argsMatch] at ok
  | [], .ref _ :: _, hs, ok => by cases hs <;> simp [argsMatch] at ok
  | _ :: _, [], hs, ok => by cases hs <;> simp [argsMatch] at ok
  | _ :: _, .own _ :: _, [], ok => by simp [argsMatch] at ok
  | _ :: _, .ref _ :: _, [], ok => by simp [argsMatch] at ok
  | _ :: tys, .own _ :: as, _ :: hs, ok => by
    simp only [argsMatch, Bool.and_eq_true] at ok
    exact congrArg Nat.succ (argsMatch_types tys as hs ok.2)
  | _ :: tys, .ref _ :: as, _ :: hs, ok => by
    simp only [argsMatch, Bool.and_eq_true] at ok
    exact congrArg Nat.succ (argsMatch_types tys as hs ok.2)

/-- A row that enters a function binds each reference it passes twice: to the parameter,
and to the name that keeps what the parameter was given. A start passes none. -/
theorem entering_copies {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store} {act : ActId} {before : Nat → Option Store}
    {frames : List (Frame SourcePt)} {store : Store} {events : List RowEvent} {c : Control SourcePt} {entry : SourcePt}
    {args : List (String × Held)} (enters : EntryRows.Entering c entry args)
    (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store events c) = true) {i k : Nat}
    {body : Body Ty} (at_ : nodeOf entry = some (i, k)) (code : prog[i]? = some body) {x : String} {t : Ty}
    (param : (x, t, BindMode.ref) ∈ body.params) : ∃ v, (x, v) ∈ args ∧ (entryName x, v) ∈ args := by
  have paired : ∀ {f : Nat}, nodeOf entry = some (f, 0) →
      args.map (·.1) = ((prog[f]?).map Body.boundNames).getD [] → (match prog[f]? with
        | some cb => entryArgsMatch cb args
        | none => false) = true → ∃ v, (x, v) ∈ args ∧ (entryName x, v) ∈ args := by
    intro f here names copies
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans here))
    rw [code] at names copies
    have copies : entryArgsMatch body args = true := copies
    unfold entryArgsMatch at copies
    obtain ⟨v, one, two, -⟩ := entry_pair names (Bool.and_eq_true_iff.1 copies).2 param
    exact ⟨v, one, two⟩
  unfold stepRealizes stepRealizesAt at h
  split at h
  · cases h
  · rename_i c0 st1 node ctx
    simp only [Bool.and_eq_true] at h
    have acts := h.1.1
    have passed := (stepLeaves_parts h.1.2).callArgsMatch
    simp only [stepActs, Bool.and_eq_true] at acts
    have control := acts.2
    have matched := control
    unfold controlMatches at control
    generalize nodeReleases c0 st1 node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · dsimp only at control
      rw [Bool.and_eq_true] at control
      have control := control.2
      split at control
      · rename_i last
        simp only [Bool.and_eq_true, beq_iff_eq] at control
        unfold callArgsMatch at passed
        rw [last] at passed
        dsimp only at passed
        exact paired control.1.1.1 control.1.1.2 (Bool.and_eq_true_iff.1 passed).2
      · rename_i last
        simp only [Bool.and_eq_true, beq_iff_eq] at control
        unfold callArgsMatch at passed
        rw [last] at passed
        dsimp only at passed
        exact paired control.1.1.1 control.1.1.2 (Bool.and_eq_true_iff.1 passed).2
      · cases control
    · dsimp only at control
      rw [Bool.and_eq_true] at control
      have control := control.2
      split at control
      · rename_i last
        simp only [Bool.and_eq_true, beq_iff_eq] at control
        exfalso
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans control.1.1.1))
        have names := congrArg List.length control.1.1.2.1
        unfold callArgsMatch at passed
        rw [last] at passed
        dsimp only at passed
        have types := argsMatch_types _ _ _ passed
        have refs : 0 < (body.params.filter (·.2.2 == .ref)).length :=
          List.length_pos_of_mem (List.mem_filter.2 ⟨param, by simp⟩)
        rw [code] at names
        unfold paramTys at types
        rw [code] at types
        simp only [Option.map_some, Option.getD_some, Body.boundNames, List.length_map, List.length_append] at names types
        omega
      · cases control
    · obtain ⟨_, here, names, _⟩ := controlMatches_tail matched
      obtain ⟨b, hb, _, _, rfl⟩ := nodeAt?_some ctx
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans here))
      obtain rfl := Option.some.inj (code.symm.trans hb)
      simp only [callArgsMatch] at passed
      obtain ⟨_, _, holds⟩ := (Option.any_eq_true _ _).mp passed
      obtain ⟨v, one, two, _⟩ := entry_pair names (Bool.and_eq_true_iff.1 holds).2 param
      exact ⟨v, one, two⟩

end Row

/-! ## What an argument refers to -/

/-- A typed capture refers to values of its type. -/
theorem there_of_captured {σ : StateSetting} {s : Store} {h : Held} {rty : σ.Ty} {mode : Option RangeMode} {q : Place}
    (captured : captureTyped σ rty mode s q h = true) : ReferentThere σ s rty h := by
  cases h with
  | owned => cases captured
  | ref p ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at captured
    obtain ⟨⟨-, at_⟩, w, held, typed⟩ := captured
    rw [beq_iff_eq.1 at_] at held
    exact ⟨w, held, typed⟩
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at captured
    obtain ⟨⟨⟨-, apart⟩, -⟩, el, element, each⟩ := captured
    exact ⟨projectRange s es, rfl, placesApart_nodup apart, fun p hp => (each p hp).1, el, element,
      fun p hp => (each p hp).2⟩

/-- The parameters a function's entry knows are its reference parameters. -/
theorem known_param {σ : StateSetting} {sig : EntrySig σ} (formed : sig.formed = true) {r : String} {d : FormalReads}
    (known : (r, d) ∈ (entryRoots σ sig).known) :
    ∃ x ty rty, (x, ty, true) ∈ sig.params ∧ σ.referent ty = some rty ∧ d = formalReads σ sig x := by
  rw [(entryRoots_shape formed).known] at known
  obtain ⟨⟨x, ty, isRef⟩, listed, eq⟩ := List.mem_map.1 known
  obtain ⟨mem, isTrue⟩ := List.mem_filter.1 listed
  obtain rfl : isRef = true := isTrue
  cases eq
  have mem := List.mem_reverse.1 mem
  have refers : (σ.referent ty).isSome = true := ((params_apart formed).2.2 _ mem).2
  obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.1 refers
  exact ⟨x, ty, rty, mem, referent, rfl⟩

/-! ## Reading the actual declaration at the caller -/

section Supplied

open RegionReads EntryApart

variable {σ : StateSetting} {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)} {s : Store}

/-- A start has no reference observations, independently of what the
entry bindings are called and which other bindings the store contains. -/
theorem values_only (values : ∀ x ty, (x, ty, true) ∉ sig.params) :
    comparisonParts σ sig s params = some [] := by
  have keeps : ∀ (ps : List (String × σ.Ty × Bool)) (st : State σ), (∀ x ty, (x, ty, true) ∉ ps) →
      (ps.foldl (entryStep σ sig) st).known = st.known := by
    intro ps
    induction ps with
    | nil => intros; rfl
    | cons p ps ih =>
      rintro st noneRef
      obtain ⟨x, ty, flag⟩ := p
      cases flag with
      | true => exact absurd List.mem_cons_self (noneRef x ty)
      | false =>
        rw [List.foldl_cons, ih _ (fun y t h => noneRef y t (List.mem_cons_of_mem _ h))]
        exact Extend.addNode_known st (entryVerName x) (.ver .base) ty
  have empty : (entryRoots σ sig).known = [] := keeps sig.params {} values
  simp only [comparisonParts, empty, List.mapM_nil]
  rfl

/-- The declaration determines the regions and the caller supplies
typed operands and the valuation of the positions in those regions.
No state or program point of the supplied body occurs here. -/
theorem supplied_parts {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {tyOf : T → σ.Ty} {actual : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {rt : Root → Option T} (typed : ArgumentsTyped sig params actual o rt val s (targetOf (σ := σ) params))
    (lawful : LawfulCells o.tc)
    (formed : sig.formed = true) (regions : SuppliedRegions sig tyOf actual o)
    (positions : EntryPositionsRead σ actual o val sig params s)
    (captures : Captures sig s params)
    (operands : OperandTypes sig tyOf actual o rt s params) :
    ∃ parts, comparisonParts σ sig s params = some parts ∧
      ∀ a ∈ parts, EntryApart.ArgumentOrigin actual o val s (targetOf (σ := σ) params) a := by
  apply argument_parts (rt := rt) typed lawful
  intro r d known
  obtain ⟨x, ty, _, mem, _, rfl⟩ := known_param formed known
  obtain ⟨t, ⟨p, hp, name, rfl⟩, ref, listed⟩ := regions.listed x ty mem
  obtain ⟨e, y, q, found, eq, cap, sel⟩ := captures x ty mem _ ref
  obtain ⟨u, elem, keyed, fit, comes⟩ := operands x ty mem p hp name e y q found eq cap sel
  refine ⟨e, tyOf p.type, p.type, u, y, found, by rw [eq]; exact ref, listed, positions.positions _ _ known,
    positions.counted _ _ known, positions.known _ _ known, sel, ?_, ?_, elem, keyed, fit, comes,
    there_of_captured cap⟩
  · change targetOf (σ := σ) params x = some y
    rw [targetOf, found, Option.bind_some]
    exact sel
  · have mode := Writes.capture_mode cap
    revert mode
    cases e.held <;> exact id

section Paths

open CallProof ComparedCalls PlacesSeen

variable {T P : Type} [PointReading P] [DecidableEq T] {r : Realization T P} {m : Machine P} {fr : Frame P}
  {fn : String} {i : Nat} {o : OverlapAt T} {v : Valuation} {l : Loc T}
  {ts us : List (StepR T)} {u u' : Sel}

private theorem at_path {p : CodePath} {x : Sel} (res : (r.states fn i).resolve p = some l)
    (stands : LocStands (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) l x) :
    r.standsAt m fr fn i p = true ∧ r.selectedAt m fr fn i p = some x := by
  unfold Realization.standsAt Realization.selectedAt OverlapAt.selected
  rw [res]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨stands.held, stands.target⟩, stands.select⟩

/-- A resolved effect extending the operand by the declaration's steps
selects every part on that path. A range may reach only its initial
elements. A traversal may end before the final step. -/
theorem selection_of_path {a : ComparedPart} {e : CallEffect}
    (cells : o.tc = (r.states fn i).tc)
    (operand : LocStands (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) l u')
    (pre : u.IsPrefix u') (nd : .deref ∉ ts) (shapes : SameFrom l.endsMany ts us)
    (vals : SamePositions v (r.val m fr) ts us)
    (resolve : (r.states fn i).resolve e.access.path = some (l.extend us))
    (cuts : ∀ k, ∃ n, (r.states fn i).resolve (e.access.path.upTo n) = some (l.extend (us.take k)))
    (write : a.writes = true → a.support = false ∧ e.access.write = true)
    (lies : LiesOn o.tc v m.store u ts a.support a.place) : Selection r m fr fn i a e := by
  have roots : u.RootsIn fun R => m.store.root? R = m.store.root? R :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have go := argument_along (o := o) (og := r.states fn i) cells roots nd shapes vals
    operand.held operand.target operand.select pre
  rcases lies with ⟨support, k, atCut⟩ | ⟨y, selects, p, mem, covers⟩
  · obtain ⟨z, held, target, sel, begins⟩ := go k _ (ViewsProof.stepsFrom_of_held atCut.1 atCut.2)
    obtain ⟨n, res⟩ := cuts k
    obtain ⟨stands, selected⟩ := at_path (r := r) (m := m) (fr := fr) (x := z) res ⟨held, target, sel⟩
    exact ⟨write, fun _ => .inl ⟨n, z, stands, selected, (prefix_base begins).2.symm⟩,
      fun h => False.elim (Bool.false_ne_true (h.symm.trans support))⟩
  · suffices under : UnderEffect r m fr fn i e a.place from
      ⟨write, fun _ => .inr under, fun _ => under⟩
    rcases selects with stands | ⟨front, t, lo, hi, z, rfl, hz, cut⟩
    · have walk := ViewsProof.stepsFrom_of_held stands.1 stands.2
      obtain ⟨x, held, target, sel, begins⟩ := go ts.length y (by rw [List.take_length]; exact walk)
      rw [from_length shapes, List.take_length] at held target sel
      exact ⟨x, .inl (at_path resolve ⟨held, target, sel⟩), p, begins.places_subset mem, covers⟩
    · have walk := ViewsProof.stepsFrom_of_held hz.1 hz.2
      obtain ⟨z', held, target, sel, begins⟩ := go front.length z (by rw [List.take_left]; exact walk)
      have many : l.endsMany = true → ∃ b es, u = .elems b es := by
        intro h
        obtain ⟨b, es, rfl⟩ := location_many h operand.select
        cases u with
        | one => cases pre
        | elems b' es' => exact ⟨b', es', rfl⟩
      obtain ⟨us', t', lo', hi', rfl, len, elo, ehi, same, kept⟩ :=
        below_alike shapes vals many (fun h => nd (List.mem_append.mpr (.inl h))) roots walk
      obtain ⟨x, hx, sub⟩ := rangeBelow_alike same kept begins cut
      rw [elo, ehi, cells] at hx
      rw [← len, List.take_left] at held target sel
      refine ⟨x, .inr ?_, p, sub.places_subset mem, covers⟩
      rw [Realization.belowAt, resolve, Option.bind_some, ← extend_append]
      exact below_of ⟨held, target, sel⟩ hx

variable {K : Type} [TypeSys T] [ContractReads K] {actual : Boundary T K} {site : CallSite}
  {ch : String → CodePath} {targets : String → Option Sel}

/-- The derivation retains the resolved suffix of the particular observation.
A formal cover can stop part way along that same suffix. -/
def Located (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (o : OverlapAt T) (v : Valuation) (ch : String → CodePath) (targets : String → Option Sel)
    (a : ComparedPart) (e : CallEffect) : Prop :=
  ∃ (l : Loc T) (x y : Sel) (ts us : List (StepR T)), targets a.argument = some x ∧
    (r.states fn i).resolve (ch a.argument) = some l ∧
    LocStands (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) l y ∧
    x.IsPrefix y ∧ .deref ∉ ts ∧ SameFrom l.endsMany ts us ∧ SamePositions v (r.val m fr) ts us ∧
    (r.states fn i).resolve e.access.path = some (l.extend us) ∧
    (∀ k, ∃ n, (r.states fn i).resolve (e.access.path.upTo n) = some (l.extend (us.take k))) ∧
    (a.writes = true → a.support = false ∧ e.access.write = true) ∧
    LiesOn o.tc v m.store x ts a.support a.place

theorem located_effect (paths : DirectPaths r m fr fn i site actual o v ch targets)
    {a : ComparedPart} (origin : EntryApart.ArgumentOrigin actual o v m.store targets a)
    (ordinary : a.descriptor = false) : ∃ e, SuppliedComparison.Origin actual site.args a e ∧
      Located r m fr fn i o v ch targets a e := by
  obtain ⟨x, ss, w, c, hx, nd, mem, res, wr, lies, row⟩ := origin
  obtain ⟨ps, loc, y, arg, hl, held, pre⟩ := paths.operand a.argument x hx
  have root := paths.rooted c a.argument ss res
  have lies := lies.resolve_left (by simp [ordinary])
  cases clause : a.contractRead with
  | true =>
    obtain ⟨q, sub⟩ := (cover_compared mem).2 site.args ch
    obtain ⟨e, eq, write, ordinal, member⟩ := declared_effect sub root arg paths.chosenArg
    obtain ⟨us, shapes, vals, resolved, cuts⟩ := paths.suffix _ _ _ _ _ _ sub root res hl
    rw [← eq] at resolved cuts
    exact ⟨e, ⟨ordinal, (fun h => nomatch clause.symm.trans h), fun _ => member.imp_right And.right,
      fun h => write.trans (wr h).1⟩, loc, x, y, ss, us, hx, hl, held, pre, nd, shapes, vals, resolved, cuts,
      (fun h => ⟨(wr h).2, write.trans (wr h).1⟩), lies⟩
  | false =>
    obtain ⟨d, en, declared, listed, name, spelling, writes, rfl⟩ := row clause
    have passed := paths.chosenArg _ _ arg
    have sub := ComparedAs.row (callee := actual) (args := site.args) (ch := ch) en listed
    obtain ⟨us, shapes, vals, resolved, cuts⟩ := paths.suffix _ _ _ a.argument ss loc sub
      (congrArg SRoot.refParam name) (by rw [name]; exact res) hl
    unfold Boundary.argument at arg
    obtain ⟨j, found, given⟩ := Option.bind_eq_some_iff.mp arg
    let e : CallEffect := ⟨j, ⟨en.cat == .writes, { ch en.root with
      steps := (ch en.root).steps ++ en.steps.map (substStep actual site.args) }⟩, some en.steps⟩
    have member : e ∈ actual.substRow site.args := by
      unfold Boundary.substRow
      refine List.mem_flatMap.mpr ⟨en, listed, ?_⟩
      simp only [name, found, given]
      refine List.mem_map.mpr ⟨_, passed, ?_⟩
      simp only [e, name]
    exact ⟨e, ⟨found, fun _ => ⟨member, d, en.steps, declared, rfl, spelling⟩,
      (fun h => nomatch clause.symm.trans h), writes⟩, loc, x, y, ss, us, hx, hl, held, pre, nd, shapes, vals,
      resolved, cuts, (fun h => ⟨(wr h).2, writes h⟩), lies⟩

structure DirectEffect (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (site : CallSite) (actual : Boundary T K) (a : ComparedPart) (e : CallEffect) : Prop where
  arg : actual.params.findIdx? (·.name == a.argument) = some e.arg
  member : e ∈ callAccesses actual site.args ∨ e ∈ footprint actual site.args
  row : a.contractRead = false → e ∈ callAccesses actual site.args ∧
    ∃ d ss, a.declared = some d ∧ e.declared = some ss ∧ writtenAs d ss = true
  selected : Selection r m fr fn i a e

private theorem direct_effect (paths : DirectPaths r m fr fn i site actual o v ch targets)
    {a : ComparedPart} (origin : EntryApart.ArgumentOrigin actual o v m.store targets a)
    (ordinary : a.descriptor = false) : ∃ e, DirectEffect r m fr fn i site actual a e := by
  obtain ⟨e, src, _, _, _, _, _, _, _, held, pre, nd, shapes, vals, resolved, cuts, write, lies⟩ :=
    located_effect paths origin ordinary
  refine ⟨e, src.arg, ?_, fun h => ⟨List.mem_append_left _ (src.row h).1, (src.row h).2⟩,
    selection_of_path paths.cells held pre nd shapes vals resolved cuts write lies⟩
  cases c : a.contractRead with
  | false => exact .inl (List.mem_append_left _ (src.row c).1)
  | true => exact (src.clause c).imp_left (List.mem_append_left _)

/-- Compare the actual observations from the caller's judgment without
requiring an overlap state at the entry of the supplied definition. -/
theorem direct_apart {passed : List (String × Held)}
    (judged : ArgumentsApart r m fr fn i site actual passed)
    (paths : DirectPaths r m fr fn i site actual o v ch targets)
    (parts : ∃ ps, comparisonParts σ sig m.store params = some ps ∧
      ∀ a ∈ ps, EntryApart.ArgumentOrigin actual o v m.store targets a) :
    comparedApart σ sig m.store params = true := by
  obtain ⟨ps, eq, origins⟩ := parts
  unfold comparedApart
  rw [eq]
  show ComparedPart.separated (ps ++ []) = true
  rw [List.append_nil]
  apply separated_of
  intro a ha b hb
  unfold ComparedPart.compatible
  split
  · rfl
  rename_i writes
  split
  · rfl
  rename_i words
  split
  · rfl
  rename_i same
  have wr : a.writes = true ∨ b.writes = true := by
    cases wa : a.writes with
    | true => exact .inl rfl
    | false =>
      cases wb : b.writes with
      | true => exact .inr rfl
      | false => rw [wa, wb] at writes; exact absurd rfl writes
  have plain : a.descriptor = false ∧ b.descriptor = false := by simpa using words
  obtain ⟨e, ea⟩ := direct_effect paths (origins a ha) plain.1
  obtain ⟨f, fb⟩ := direct_effect paths (origins b hb) plain.2
  refine selected_apart judged ea.selected fb.selected ?_ wr
  by_cases eqArg : a.argument = b.argument
  · simp [eqArg] at same
    obtain ⟨he, d, p, hd, hp, wp⟩ := ea.row same.1.1
    obtain ⟨hf, d', q, hd', hq, wq⟩ := fb.row same.1.2
    have no := same.2
    rw [hd, hd'] at no
    exact own_compared he hf (.inr ⟨p, q, hp, hq, written_agree wp wq no⟩)
  · have diff : e.arg ≠ f.arg := by
      intro sameIndex
      have found := ea.arg
      rw [sameIndex] at found
      exact eqArg (index_name found fb.arg)
    rcases ea.member with he | he <;> rcases fb.member with hf | hf
    · exact own_compared he hf (.inl diff)
    · exact .inr (feet_compared hf he diff)
    · exact .inl (feet_compared he hf diff.symm)
    · rcases wr with wa | wb
      · exact absurd (ea.selected.writes wa).2 (by rw [footprint_reads he]; simp)
      · exact absurd (fb.selected.writes wb).2 (by rw [footprint_reads hf]; simp)

/-- A direct library entry, with the declaration interpreted at the caller.
The two equalities transfer the successful computation, including every
support and descriptor, through evaluation and installation. -/
theorem direct_installed {passed : List (String × Held)} {tyOf : T → σ.Ty}
    {rt : Root → Option T} {arrival : ArrivalAt σ} {evaluated : Store}
    (laws : StateLaws σ) (lawful : LawfulCells o.tc) (formed : sig.formed = true)
    (regions : SuppliedRegions sig tyOf actual o)
    (positions : EntryPositionsRead σ actual o v sig params m.store)
    (captures : Captures sig m.store params)
    (operands : OperandTypes sig tyOf actual o rt m.store params)
    (judged : ArgumentsApart r m fr fn i site actual passed)
    (paths : DirectPaths r m fr fn i site actual o v ch (targetOf (σ := σ) params))
    (moves : comparisonParts σ sig m.store params = comparisonParts σ sig evaluated params)
    (installed : comparisonParts σ sig evaluated params =
      comparisonParts σ sig arrival.entry (entryFrame σ sig arrival).roots) :
    comparedApart σ sig arrival.entry (entryFrame σ sig arrival).roots = true := by
  have parts := supplied_parts (σ := σ) (sig := sig) (params := params) (rt := rt)
    (argumentsTyped_of_laws laws) lawful formed regions positions captures operands
  have result := direct_apart (σ := σ) (sig := sig) (params := params) judged paths parts
  unfold comparedApart at result ⊢
  rw [← installed, ← moves]
  exact result

end Paths

end Supplied

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits}

open EntryRows

/-- Recover the actual instance from the expression that ran. In particular,
two bindings in one caller need not choose the same instance. -/
theorem supplied_token (accepts : R.Accepts src) (reads : R.Reads src)
    {p entry : SourcePt} (caller : p.caller = none) (outside : ¬ R.InSource src entry)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {act : ActId} {reach : StrandReach} {store store' : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow reach (Code.rowAt (R.code src) p act) store [] = .ok store' events ctl)
    (enters : Entering ctl entry args) :
    ∃ offset path t, EntryCalls.AtToken (R.params src) (R.source src) p offset path ∧
      (R.params src).target p.fn offset = some t ∧ t.kind = .supplied entry ∧ t.Binds args := by
  have begins : ¬ BeginsNone 0 ctl := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun no => no
  obtain ⟨f, hf, named, s, stands, fired⟩ :=
    EntryCalls.row_fired accepts reads caller state (source_begins caller begins ran)
  obtain ⟨_, e, entered, placed⟩ : ∃ marked e,
      Enters (R.params src) (R.source src) f.name marked e entry args ∧
        EntryCalls.Placed (R.params src) (R.source src) f p s e := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨e, h, pl⟩ := fired
      exact ⟨false, e, h, pl⟩
    · obtain ⟨e, h, s, rowed, start⟩ := fired
      exact ⟨true, e, h, .inl ⟨s, rowed, start.call⟩⟩
    · obtain ⟨eq, _⟩ := fired
      refine absurd ?_ outside
      show ((R.source src).fn? entry.fn).isSome = true
      rw [eq, (Formed.entry_point f).1]
      exact Option.isSome_iff_exists.2 ⟨f, Formed.found_fn reads hf⟩
  obtain ⟨ck, kids, -, ⟨_, g, -, found, eq⟩ | ⟨_, t, -, inst, kind, binds⟩⟩ := entered
  · exfalso
    apply outside
    show ((R.source src).fn? entry.fn).isSome = true
    rw [eq, (Formed.entry_point g).1]
    exact Option.isSome_iff_exists.2 ⟨g, Formed.found_fn reads (List.mem_of_find?_eq_some found)⟩
  obtain ⟨tok, head, lookup⟩ := Option.bind_eq_some_iff.1 inst
  obtain ⟨c, callee, first⟩ := Option.bind_eq_some_iff.1 head
  exact ⟨tok.start, _, t, ⟨f, s, e, ck, c, tok, by rw [named]; exact Formed.found_fn reads hf,
    stands, placed, kids, callee, first, rfl, rfl⟩, by rw [named]; exact lookup, kind, binds⟩

/-- The current chapter 9 control uses the written name for the entry
lookup, even at a start. This is specific to this realization of the
caller. A reading with distinct formal and actual lookups must use
the refinement proof instead. No node is needed at the marked point. -/
theorem realized_target (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    {pt entry : SourcePt} {act : ActId} {reach : StrandReach} {s store : Store}
    {events : List RowEvent} {ctl : Control SourcePt} {args : List (String × Held)}
    {fn name : String} {i : Nat} {f : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {site : CallSite}
    (loc : (R.layout src).site pt = some (fn, i)) (found : (R.functions src).fn? fn = some f)
    (code : f.body = some b) (call : (b.node i).callSite? = some site)
    (ran : execRow reach (Code.rowAt (R.code src) pt act) s [] = .ok store events ctl)
    (enters : Entering ctl entry args) (mark : (R.layout src).supplied entry = some name) :
    site.callee = name := by
  have node := (h.calls.realizes free).1 pt act fn i f b loc found code
  have passed := enters.passes
  unfold NodeRealized at node
  dsimp only at node
  split at node
  · change Code.rowAt (R.code src) pt act = _ at node
    rw [node] at ran
    have bad : (RowResult.stuck whyNormalExit : RowResult SourcePt) = .ok store events ctl := ran
    cases bad
  split at node
  · obtain ⟨_, _, takes⟩ := node
    rw [takes_pass_none takes ran] at passed
    cases passed
  cases n : b.node i with
  | tail =>
    -- A transfer enters a body, and a marked point is of no body.
    rw [n] at node
    obtain ⟨e, _, _, eq, atEntry⟩ := RowEnds.exec node ran
    have point : e = entry := by
      rw [eq] at enters
      rcases enters with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ | ⟨_, same⟩ <;> cases same <;> rfl
    have own : f.name = fn := by simpa using List.find?_some found
    rw [point, own] at atEntry
    have placed := h.calls.structural.2.1 _ _ _ entry found code atEntry
    have absent := h.base.supplied.1 entry (by simp [mark])
    cases absent.symm.trans placed
  | call site' _ =>
    rw [n] at node call
    have eq : site' = site := Option.some.inj call
    subst site
    dsimp only at node
    cases lookup : (R.functions src).fn? site'.callee with
    | none => rw [lookup] at node; exact False.elim node
    | some callee =>
      rw [lookup] at node
      cases host : callee.host with
      | true =>
        simp only [host, ite_true] at node
        rcases RowEnds.exec node ran with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ <;>
          rw [eq] at passed <;> cases passed
      | false =>
        simp only [host, Bool.false_eq_true, ite_false] at node
        obtain ⟨e, bindings, atEntry, ends⟩ := RowEnds.exec node ran
        have eq : e = entry := by
          rcases ends with ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ <;>
            rw [eq] at enters <;>
            rcases enters with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ | ⟨_, same⟩ <;> cases same <;> rfl
        subst e
        cases body : callee.body with
        | none =>
          exact Option.some.inj (((h.base.supplied.2 _ _ lookup body host).1 entry atEntry).symm.trans mark)
        | some body' =>
          have placed := h.calls.structural.2.1 _ _ _ entry lookup body atEntry
          have absent := h.base.supplied.1 entry (by simp [mark])
          cases absent.symm.trans placed
  | _ => rw [n] at call; simp [NodeView.callSite?] at call

/-- The caller compared the boundary at this occurrence. The entry marker
identifies the declaration of the actual, even at a renamed formal. -/
theorem supplied_comparison (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    (ordered : NoneTaken m) {sid : StrandId} {strand : Strand SourcePt} {fr : Frame SourcePt}
    (running : RunningFrame (R.started src entryStart received) env m sid strand fr)
    (caller : fr.point.caller = none) {entry : SourcePt} (outside : ¬ R.InSource src entry)
    {name : String} (mark : (R.layout src).supplied entry = some name)
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (decl : R.declaration src name = some (sig, ty, written))
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of fr.point) = some st)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : CallEdges.Given (R.stateParams src) before info)
    (owed : (SPt.of fr.point, before, info) ∈ (R.symbolic src).owedCalls)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow strand.reach (Code.rowAt (R.code src) fr.point fr.act) m.store [] = .ok store events ctl)
    (enters : Entering ctl entry args) :
    letI := R.bodyTypes src
    ∃ fn i, ∃ site : CallSite, ∃ actual formal path tyOf resolve,
      (R.layout src).site fr.point = some (fn, i) ∧ info.callee = name ∧
      sig.formed = true ∧ info.sig.params = sig.params ∧
      (∀ x ty mode, (x, ty, mode) ∈ sig.params → referentBinding x = none) ∧
      (∃ offset t, EntryCalls.AtToken (R.params src) (R.source src) fr.point offset path ∧
        (R.params src).target fr.point.fn offset = some t ∧ t.name = name ∧ t.kind = .supplied entry ∧ t.Binds args) ∧
      boundaryOf (R.functions src) name = some actual ∧
      boundaryOf (R.functions src) site.callee = some formal ∧
      SuppliedBinding path name site actual formal ∧ site.callee = name ∧
      SuppliedRegions sig tyOf actual { R.nodeStates src fn i with resolve := resolve } ∧
      (R.nodeStates src fn i).tc = R.cells src ∧
      SuppliedEvaluation w src env entryStart received fr.point entry name fn i site actual sig tyOf
        { R.nodeStates src fn i with resolve := resolve } ∧
      ArgumentsApart (w.realization src) m fr fn i site actual args := by
  letI := R.bodyTypes src
  obtain ⟨offset, path, t, token, lookup, kind, binds⟩ := supplied_token h.accepts h.reads caller outside state ran enters
  obtain ⟨_, _, _, d, foundDecl, symbolic, agrees⟩ := h.declarations fr.point.fn offset t lookup
  obtain rfl : t.name = name := Option.some.inj ((agrees.entered entry kind).2.1.symm.trans mark)
  rw [decl] at foundDecl
  cases foundDecl
  obtain ⟨tyOf, -, read⟩ := h.suppliedRead
  obtain ⟨fn, i, f, body, site, actual, formal, resolve, loc, found, code, call, named, selected, judged,
    binding, cells, regions, evaluation⟩ := read fr.point offset path t token lookup entry kind sig ty written decl before info owed
  have passed : ctl.passed = some args := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨_, declared, -, ctx, -⟩ := given.contract
  rw [named, symbolic] at declared
  cases declared
  have order : info.sig.params = sig.params := by
    show (info.ctx.params.map fun (x, ty) => (x, ty, ((R.setting src).referent ty).isSome)) = sig.params
    rw [ctx, agrees.types, List.map_map]
    conv => rhs; rw [← List.map_id sig.params]
    refine List.map_congr_left fun p hp => ?_
    show (p.1, p.2.1, ((R.setting src).referent p.2.1).isSome) = p
    rw [agrees.referents p hp]
  have plain : ∀ x ty mode, (x, ty, mode) ∈ sig.params → referentBinding x = none := fun x ty mode hp =>
    (agrees.plain x (by rw [← agrees.params.1]; exact List.mem_map.mpr ⟨_, hp, rfl⟩)).1
  have direct := realized_target h free loc found code call ran enters mark
  have same : formal = actual := by simpa only [SuppliedBinding, direct, ite_true] using binding
  subst formal
  exact ⟨fn, i, site, actual, actual, path, tyOf, resolve, loc, named, agrees.formed, order, plain,
    ⟨offset, t, token, lookup, rfl, kind, binds⟩,
    selected, judged, binding, direct, regions, cells, evaluation,
    h.compared free m ordered sid strand fr fn i site actual store events ctl args running loc
      ⟨f, body, found, code, call⟩ judged ran passed⟩

/-- Evaluation moves whole bindings. A place that still holds a captured
value afterwards therefore held that value before evaluation. Installation
only adds fresh bindings. Both equalities use the actual signature. -/
theorem supplied_stores (reads : R.Reads src)
    {m made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: made :: earlier))
    {s : StrandId} {f : Frame SourcePt} (arrives : Reader.Arrives (m :: made :: earlier) s f)
    (first : R.lastPoint src (made :: earlier) s f = none) (read : f.readAct = f.act)
    {store : Store} {args : List (String × Held)} (bound : EntryRows.Bound m store f.act args)
    {sig : EntrySig (R.setting src)} {info : CallInfo (R.setting src)}
    (signed : R.SignatureOf src f.point info.callee sig) (order : info.sig.params = sig.params)
    (plain : ∀ x ty mode, (x, ty, mode) ∈ sig.params → referentBinding x = none)
    {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    (argsFormed : info.argumentsFormed (st.applyAll before) = true)
    (initial : a.store = made.store) (given : CallEdges.Given (R.stateParams src) before info)
    (formed : st.actsFormed before = true)
    (whole : ∀ x ver p, Act.write x [] .consumed ver ∈ before → a.place x = some p → p.path = [])
    (taken : ActsTaken (R.setting src) st before a a1 inputs values)
    (passed : ArgumentsPassed R src st before info a inputs store f.point args a1 values)
    {v : SValuation} (hv : values v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (ordered : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (mem : ∀ e ∈ params, (e.name, e.held) ∈ args) :
    let arrival := R.reading src m (made :: earlier) s f
    Captures sig made.store params ∧
      comparisonParts (R.setting src) sig made.store params = comparisonParts (R.setting src) sig a1.store params ∧
      comparisonParts (R.setting src) sig a1.store params =
        comparisonParts (R.setting src) sig arrival.entry (entryFrame (R.setting src) sig arrival).roots := by
  have kept : ∀ e ∈ params, FramesAlike.HeldAgree made.store a1.store e.held ∧
      FramesAlike.HeldAgree a1.store m.store e.held := by
    intro e he
    rcases (ordered.2.2 e he).2 with ⟨_, _, _, own, _⟩ | ⟨r, ty, ref, content, tp, refers, _⟩
    · rw [own]
      constructor <;> intro q hq <;> cases hq
    obtain ⟨-, typed, same⟩ := passed.references v hv cov e.name r e.held e.ty ty ref content tp refers
    obtain ⟨_, cap⟩ := typed sig signed
    constructor
    · intro q hq
      obtain ⟨w, held⟩ := EntryFrame.captured_present cap q hq
      have after := (same q hq).trans held
      rw [← initial, after]
      exact PassedLive.operands_back given.evaluated.1 formed taken ⟨v, hv⟩ whole after
    · intro q hq
      obtain ⟨_, held⟩ := EntryFrame.captured_present cap q hq
      exact (same q hq).trans (bound.kept held)
  have constants : ∀ x ty k, (R.setting src).constant x = some (ty, k) →
      made.store.get? ⟨.constant x, []⟩ = a1.store.get? ⟨.constant x, []⟩ := by
    intro x ty k hk
    rw [← initial]
    exact (acts_keepConstants taken hv).2.2 x ty k hk
  obtain ⟨same, places⟩ := first_places ex arrives first
  constructor
  · intro x ty hp t ref
    rw [← order] at hp
    simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def] at hp
    obtain ⟨e, he, eq⟩ := List.mem_map.mp hp
    obtain rfl : e.name = x := congrArg Prod.fst eq
    obtain rfl : e.ty = ty := congrArg (fun a => a.2.1) eq
    obtain ⟨r, one⟩ := (EntryFrame.given argsFormed ordered).2 e he
    rcases one.kind with ⟨no, -⟩ | ⟨-, lookup, shape⟩
    · cases no.symm.trans ref
    obtain ⟨-, typed, same⟩ := passed.references v hv cov e.name r e.held e.ty t lookup one.content one.type ref
    obtain ⟨q, cap⟩ := typed sig signed
    have back := EntryFrame.captured_agree (s2 := made.store)
      (fun z hz => (((kept e he).1 z hz).trans (same z hz)).symm) cap
    obtain ⟨y, sel⟩ : ∃ y, e.held.sel? = some y := by
      rcases shape with ⟨_, _, isRef⟩ | ⟨_, _, _, isRef⟩ <;> rw [isRef] <;> exact ⟨_, rfl⟩
    refine ⟨e, y, q, ?_, rfl, back, sel⟩
    cases found : params.find? (fun a => a.name == e.name) with
    | none => exact absurd (by simp : (e.name == e.name) = true) (List.find?_eq_none.mp found e he)
    | some other =>
      have hit := List.find?_some found
      exact congrArg some (eq_of_name (·.name) (List.nodup_cons.mp ordered.2.1).2
        (List.mem_of_find?_eq_some found) he (eq_of_beq hit))
  refine ⟨Returns.comparison_same sig (fun e he => (kept e he).1) constants, ?_⟩
  apply Returns.comparison_installed same
  · rw [← order]
    simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def]
  · intro e he
    have listed : (e.name, e.ty, ((R.setting src).referent e.ty).isSome) ∈ sig.params := by
      rw [← order]
      simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    refine ⟨Place.binding f.act e.name, ?_, ?_⟩
    · rw [places, read]
      exact parameter_place (plain e.name e.ty _ listed)
    · change m.store.get? _ = _
      rw [bound.stored]
      exact bindArgs_lookup store f.act args bound.distinct (mem e he)
  · exact fun e he => (kept e he).2
  · intro x ty k hk
    obtain ⟨_, there, -⟩ := constant_there (env := env) (received := received) reads hk
    exact ((constants x ty k hk).symm.trans (there made (newest_reached (execution_tail ex).2))).trans
      (there m (newest_reached ex)).symm

/-- A reference parameter rules out a start by the actual control's
value-only arguments, and `keeps` a transfer. In a call every consumed operand is an ordinary
binding, even if the result will be put back at a different place. -/
theorem reference_operands (accepts : R.Accepts src) (reads : R.Reads src)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {sid : StrandId}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {entry : SourcePt} {args : List (String × Held)} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {inputs values : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)}
    (row : EntryRows.PassedTo R src made earlier sid g strand store events c entry args st before info inputs a1 values)
    (keeps : ∀ rel, c ≠ .tail entry args rel)
    (caller : g.point.caller = none) {v : SValuation} (hv : values v)
    (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (ordered : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (refs : ¬ ∀ x ty, (x, ty, true) ∉ info.sig.params) :
    (∃ dests resume, c = .call entry args dests resume) ∧
      ∀ x ver p, Act.write x [] .consumed ver ∈ before →
        (R.reading src made earlier sid g).place x = some p → p.path = [] := by
  have formed := owed_formed accepts row.owed row.state
  obtain ⟨e, he, ref⟩ : ∃ e ∈ params, ((R.setting src).referent e.ty).isSome = true := by
    apply Classical.byContradiction
    intro no
    apply refs
    intro x ty mem
    simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def] at mem
    obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
    exact no ⟨e, he, congrArg (fun t => t.2.2) eq⟩
  obtain ⟨y, one⟩ := (EntryFrame.given formed ordered).2 e he
  rcases one.kind with ⟨none_, -⟩ | ⟨-, lookup, -⟩
  · rw [none_] at ref
    cases ref
  obtain ⟨pt, dests, resume, ctl⟩ : ∃ pt dests resume, c = .call pt args dests resume := by
    rcases (reference_call row.ran row.enters.passes row.taken
      formed hv cov lookup one.content one.type).2.2.2 with there | ⟨pt, rel, ctl⟩
    · exact there
    have same := Entering.unique (.inr (.inr ⟨rel, ctl⟩)) row.enters
    rw [same] at ctl
    exact (keeps rel ctl).elim
  subst c
  obtain rfl : pt = entry := Entering.unique (.inl ⟨dests, resume, rfl⟩) row.enters
  obtain ⟨_, _, _, _, _, _, own, byCall⟩ := EntryCalls.call_given accepts reads caller row.state
    (show ¬ MovedRows.NoCall (.call pt args dests resume) from fun no => no)
    (source_begins (ph := 0) caller (by exact fun no => no) row.ran) row.owed
  refine ⟨⟨dests, resume, rfl⟩, ?_⟩
  intro x ver p mem at_
  obtain ⟨_, _, moves⟩ := byCall.2.2.1 x ⟨ver, mem⟩
  obtain ⟨_, inScope⟩ := moves.1.2.2.1
  have plain := (own _ (StateProof.mem_of_lookup _ inScope)).1
  have eq : p = Place.binding g.readAct x := Option.some.inj (at_.symm.trans (FormsProof.reading_place plain))
  rw [eq]
  rfl

/-- At first arrival recover the comparison at the actual calling row,
and the exact list it must establish in the caller's store. -/
theorem incoming (passes : RowsPassArguments) (covered : StepStaysCovered)
    (formed : AcceptedCodeFormed) (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m (made :: earlier))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: made :: earlier) s f)
    (first : R.lastPoint src (made :: earlier) s f = none) {sig : EntrySig (R.setting src)}
    {name : String} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (entry : (R.layout src).entry name = some f.point) (mark : (R.layout src).supplied f.point = some name)
    (decl : R.declaration src name = some (sig, ty, written))
    (refs : ¬ ∀ x ty, (x, ty, true) ∉ sig.params) :
    letI := R.bodyTypes src
    let arrival := R.reading src m (made :: earlier) s f
    ∃ sid g strand store events c args st before info inputs a1 values v params fn i,
    ∃ site : CallSite, ∃ actual formal path tyOf resolve,
      EntryRows.PassedTo R src made earlier sid g strand store events c f.point args st before info inputs a1 values ∧
      (∃ dests resume, c = .call f.point args dests resume) ∧
      ArgumentsPassed R src st before info (R.reading src made earlier sid g) inputs store f.point args a1 values ∧
      values v ∧ CoversUnder (R.setting src) (st.applyAll before) a1 v ∧
      ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
      (∀ e ∈ params, (e.name, e.held) ∈ args) ∧
      (R.layout src).site g.point = some (fn, i) ∧ info.callee = name ∧
      sig.formed = true ∧ info.sig.params = sig.params ∧
      (∃ offset t, EntryCalls.AtToken (R.params src) (R.source src) g.point offset path ∧
        (R.params src).target g.point.fn offset = some t ∧ t.name = name ∧ t.kind = .supplied f.point ∧ t.Binds args) ∧
      boundaryOf (R.functions src) name = some actual ∧
      boundaryOf (R.functions src) site.callee = some formal ∧
      SuppliedBinding path name site actual formal ∧ site.callee = name ∧
      SuppliedRegions sig tyOf actual { R.nodeStates src fn i with resolve := resolve } ∧
      LawfulCells (R.nodeStates src fn i).tc ∧
      Interpreted (w.realization src) made g fn i site actual sig tyOf
        { R.nodeStates src fn i with resolve := resolve } params ∧
      ArgumentsApart (w.realization src) made g fn i site actual args ∧
      Captures sig made.store params ∧
      comparisonParts (R.setting src) sig made.store params = comparisonParts (R.setting src) sig a1.store params ∧
      comparisonParts (R.setting src) sig a1.store params =
        comparisonParts (R.setting src) sig arrival.entry (entryFrame (R.setting src) sig arrival).roots := by
  letI := R.bodyTypes src
  have lands := h.lands free so.execution
  have prior := soFar_before so (List.suffix_refl _)
  have runs := h.runsAt free (newest_reached prior.execution)
  have calls := (rows covered formed typed others R w permits src env entryStart received h free made earlier prior).calls
  have outside := h.placed.supplied f.point (by rw [mark]; rfl)
  -- A transfer enters the source function whose row it is.
  have never : ∀ {n older sid st g callers store events args rel}, (n :: older) <:+ (made :: earlier) →
      ¬ RanRow (R.started src entryStart received) n sid st g callers store events (.tail f.point args rel) := by
    intro n older sid st g callers store events args rel sub row
    obtain ⟨g', hg, eq, _⟩ := transfer_entry (lands.earlier so.execution sub) covered (so.before _ sub) row
    refine absurd ?_ outside
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [eq, (Formed.entry_point g').1]
    exact Option.isSome_iff_exists.2 ⟨g', Formed.found_fn h.reads hg⟩
  have began := (first_origin lands so.execution ready first).resolve_right (by
    rintro ⟨y, _, path⟩
    obtain ⟨past, older, _, _, _, _, _, _, _, _, _, sub, row, _⟩ :=
      clearing_received path lands so.execution ready.1
    exact never sub row)
  obtain ⟨sid, g, strand, store, events, c, args, st, before, info, inputs, a1, values, bound, row⟩ :=
    began_with lands covered so calls (fun r _ => SiteCode.has_of_ran h.contexts.sites
      (Others.ready_plain runs r.ready) r.ran) began
  have caller := Others.ready_plain runs row.ready
  have run : RunningFrame (R.started src entryStart received) env made sid strand g := by
    obtain ⟨live, strand', found, _, pending, mode, frames⟩ := row.ready
    obtain rfl := Option.some.inj (found.symm.trans row.found)
    exact ⟨runs.reaches, live, found, pending, mode, frames⟩
  have keeps : ∀ rel, c ≠ .tail f.point args rel := by
    intro rel eq
    obtain ⟨_, _, _, _, _, callers, frames⟩ := run
    exact never (List.suffix_refl _) ⟨row.ready, row.found, frames, by rw [← eq]; exact row.ran⟩
  obtain ⟨fn, i, site, actual, formal, path, tyOf, resolve, loc, named, valid, order, plain, token,
    selected, compared, binding, direct, regions, cells, evaluation, judged⟩ :=
      supplied_comparison h free prior.inOrder run caller outside mark decl
      row.state row.given row.owed row.ran row.enters
  have gives := passes covered formed typed others rows R w permits src env entryStart received h free made earlier
    prior (so.before _ (List.suffix_refl _)) sid g strand row.ready row.found st before info inputs row.state row.owed
    row.traced store events c f.point args row.ran row.enters a1 values row.taken
  obtain ⟨v, hv, cov⟩ := row.covers
  obtain ⟨params, ordered, mem⟩ : ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
      ∀ e ∈ params, (e.name, e.held) ∈ args := by
    have taken := row.taken.2.2.2.2.2
    rcases row.enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact taken v hv cov
  obtain ⟨call, whole⟩ := reference_operands h.accepts h.reads row keeps caller hv cov ordered (by rwa [order])
  have signed : R.SignatureOf src f.point info.callee sig := by
    rw [named]
    exact .inr ⟨ty, written, entry, mark, decl⟩
  have acts := transfers_formed R src h.accepts h.reads _ _ _ (owed_transfer h.reads row.owed row.state)
  have stores := supplied_stores h.reads so.execution arrives first (Others.read_ready lands ready) bound
    signed order plain (owed_formed h.accepts row.owed row.state) rfl row.given acts whole row.taken.1
    gives hv cov ordered mem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, lawful⟩ := runs.source.1
  refine ⟨sid, g, strand, store, events, c, args, st, before, info, inputs, a1, values, v, params, fn, i, site, actual,
    formal, path, tyOf, resolve, row, call, gives, hv, cov, ordered, mem, loc, named, valid, order, token, selected,
    compared, binding, direct, regions, by rw [cells]; exact lawful, ?_, judged, stores⟩
  obtain ⟨dests, resume, rfl⟩ := call
  refine evaluation direct free made sid strand g prior.inOrder run rfl store events args dests resume row.ran
    params ?_ mem stores.1
  rw [← order]
  simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def]

/-! ## The entries of the function's row -/

/-- A way of one step that comes to another point begins with a step. -/
theorem way_begins {passes : SPt → ArrivalAt (R.setting src) → Prop} {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (way : R.StepWay src passes p a before q b after) :
    p = q ∨ ∃ r c out, SymStep (R.symbolic src) (R.derives src) p a before r c out := by
  cases way with
  | here => exact .inl rfl
  | last _ _ _ _ _ _ step _ => exact .inr ⟨_, _, _, step⟩
  | more _ _ _ _ _ _ _ _ _ step _ _ _ => exact .inr ⟨_, _, _, step⟩

/-- An edge from a function's entry is among the transfers. -/
theorem edge_listed (reads : R.Reads src) {p q : SPt} {sig : EntrySig (R.setting src)}
    (begins : SymCode.into (R.symbolic src) p = .entry sig) (edge : R.EdgeTo src p q) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) :
    ∃ acts, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) := by
  have listed : ∃ acts, Kernel.DescribeProof.Formed.Listed (R.symbolic src).table (R.symbolic src).nexts (p, acts) := by
    rcases edge with mem | ⟨acts, mem⟩
    · generalize is : SymCode.into (R.symbolic src) q = i at mem
      have there : (q, i) ∈ (R.symbolic src).table := into_listed reads is fun eq => by
        subst eq
        have same : p = q := List.mem_singleton.1 mem
        rw [← same, begins] at is
        cases is
      cases i with
      | entry => cases mem
      | step p' acts =>
        obtain rfl : p = p' := List.mem_singleton.1 mem
        exact ⟨acts, .inl ⟨_, there, List.mem_singleton.2 rfl⟩⟩
      | header p' acts =>
        obtain rfl : p = p' := List.mem_singleton.1 mem
        exact ⟨acts, .inl ⟨_, there, List.mem_singleton.2 rfl⟩⟩
      | invariant p' acts =>
        obtain rfl : p = p' := List.mem_singleton.1 mem
        exact ⟨acts, .inl ⟨_, there, List.mem_singleton.2 rfl⟩⟩
      | continuation p' acts =>
        obtain rfl : p = p' := List.mem_singleton.1 mem
        exact ⟨acts, .inl ⟨_, there, List.mem_singleton.2 rfl⟩⟩
      | join _ _ ins =>
        obtain ⟨⟨p', acts⟩, one, rfl⟩ := List.mem_map.1 mem
        exact ⟨acts, .inl ⟨_, there, one⟩⟩
    · have mem : (p, acts) ∈ ((R.symbolic src).nexts.lookup q).getD [] := mem
      cases found : (R.symbolic src).nexts.lookup q with
      | none =>
        rw [found] at mem
        cases mem
      | some l =>
        rw [found] at mem
        exact ⟨acts, .inr ⟨(q, l), Formed.mem_of_lookup _ _ _ found, mem⟩⟩
  obtain ⟨acts, listed⟩ := listed
  have one := listed_transfer (R.symbolic src) (R.derives src) listed
  rw [show (statesOf (R.symbolic src) (R.derives src)).lookup p = some st from state] at one
  exact ⟨acts, one⟩

/-- No entry of the row of a function that has a point goes on after a selection of many
elements, since none of a state's does (`AllSelectionsEnd`). -/
theorem entry_ends (h : StaticPremises w permits src env entryStart received) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    (formed : sig.formed = true) {passes : SPt → ArrivalAt (R.setting src) → Prop} {pt : SourcePt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : R.StepWay src passes (entryPt g) a before (SPt.of pt) b after) {x : String} {ty : (R.setting src).Ty}
    (mem : (x, ty, true) ∈ sig.params) : RegionReads.SelectionsEnd (formalReads (R.setting src) sig x) = true := by
  have tag : (entryPt g).tag ≠ (SPt.of pt).tag := by
    simp only [entryPt, SPt.of]
    split <;> simp
  rcases way_begins way with same | ⟨_, _, _, step⟩
  · exact absurd (congrArg SPt.tag same) tag
  · obtain ⟨st, state⟩ := symStep_state step
    have into := entry_into h.reads hg entry
    obtain ⟨acts, taken⟩ := edge_listed h.reads into (edge_of_step step) state
    have made := FormsProof.state_made (acceptedCodeFormed R src h.accepts h.reads).1 state
    rw [into] at made
    simp only [transfer, transferRule, Option.map_some, Option.some.injEq] at made
    have like : Extend.QuietWF (entryRoots (R.setting src) sig) st := made ▸ entry_state h.laws formed
    exact h.ends _ st [] acts taken _ _ ((like.1.formal? _).trans (entry_formal formed mem).2)

end Source

end DescribeProof.EntryArguments

open DescribeProof DescribeProof.EntryRows DescribeProof.EntryArguments DescribeProof.OwnWriteApart StateProof in
/-- Where a row entered a function of the source, the node its activation begins in reads
each parameter's regions as the state does, with the arguments the row passed. -/
theorem DescribeProof.EntryArguments.entry_node (passes : RowsPassArguments) (covered : StepStaysCovered)
    (formed : AcceptedCodeFormed) (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect) {R : Reader} {w : Witness R}
    {permits : HostPermits} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m (made :: earlier))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: made :: earlier) s f)
    (first : R.lastPoint src (made :: earlier) s f = none) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    (point : f.point = entryOf g) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig) :
    letI := R.bodyTypes src
    ∃ i j body fn b n o, NodeRow R w src m f i j body fn b n o ∧
      ∃ rt, ∀ r d, (r, d) ∈ (entryRoots (R.setting src) sig).known → ∃ e ty t u x,
        (entryFrame (R.setting src) sig (R.reading src m (made :: earlier) s f)).roots.find?
          (fun y => y.name == d.parameter) = some e ∧ (R.setting src).referent e.ty = some ty ∧
        StateProof.EntryApart.EntryAt (R.setting src) o.tc rt (w.callVal m f) fn.boundary o m.store f.act
          (RegionReads.entryIndex (R.setting src) sig m.store
            (entryFrame (R.setting src) sig (R.reading src m (made :: earlier) s f)).roots d) d ty t u e.held x := by
  letI := R.bodyTypes src
  have runs := h.runsAt free (newest_reached so.execution)
  obtain ⟨i, j, body, fn, b, n, o, K⟩ := nodeRow_of runs (h.rowsApart free so.inOrder) ready
  have source : R.InSource src f.point := by
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [point, (Formed.entry_point g).1]
    exact Option.isSome_iff_exists.2 ⟨g, DescribeProof.Formed.found_fn h.reads hg⟩
  obtain ⟨atRow, past, caller, k, strand, store, events, c, fn', args, st, acts, info, inputs, a1, values, sub, point', bound, passed⟩ :=
    EntryRows.entered runs.toLandsAt covered so (fun n prior sub =>
      (rows covered formed typed others R w permits src env entryStart received h free n prior
        (soFar_before so sub)).calls) ready source first
  have before := soFar_before so sub
  obtain rfl : fn' = g := Formed.function_same h.reads passed.mem hg (by
    have same := congrArg SourcePt.fn (point'.symm.trans point)
    rwa [(Formed.entry_point fn').1, (Formed.entry_point g).1] at same)
  have gives := passes covered formed typed others rows R w permits src env entryStart received h free atRow past
    before (so.before _ sub) caller k strand passed.ready passed.found st acts info inputs
    passed.state passed.owed passed.traced store events c (entryOf fn') args passed.ran passed.enters a1 values passed.taken
  have signed := source_signed h.accepts h.reads passed.mem entry passed.given passed.callee
  obtain ⟨given, -, -⟩ := passed_meets runs.toLandsAt so.execution sub
    (references covered formed ways R w permits src env entryStart received h free atRow past before) bound passed.toPassedTo
    gives ready arrives first signed
  have reach := newest_reached so.execution
  have read : f.readAct = f.act := Others.read_ready runs.toLandsAt ready
  obtain ⟨atEntry, places⟩ := first_places so.execution arrives first
  have signature := entry_formed h.accepts h.reads hg entry
  have entersAs := signed.entered
  -- The way from the entry, of which the states' premises speak.
  obtain ⟨_, _, ⟨_, _, _, way⟩, -⟩ := entry_way h.laws h.validity h.accepts h.reads hg entry signature so.execution
    first point atEntry (by
      rw [read]
      exact hidden_empty h.reads bound.bindings hg entry signature
        (fun b hb => by rw [← entersAs.named]; exact gives.names b hb) _ _)
  -- What the caller's row bound.
  obtain ⟨-, _, found, -, -, -, callers, frames⟩ := passed.ready
  obtain rfl := Option.some.inj (found.symm.trans passed.found)
  have row : RanRow (R.started src entryStart received) atRow caller _ k callers store events c :=
    ⟨passed.ready, found, frames, passed.ran⟩
  obtain ⟨_, _, _, real⟩ := row.realized (runs.toLandsAt.earlier so.execution sub)
  -- What chapters 7 and 9 say where the activation begins.
  obtain ⟨reads, rt, leads⟩ := h.entered free m (made :: earlier) so.execution so.inOrder
    (List.cons_ne_nil _ _) s f ready arrives first _ hg point sig entry i j body fn b n o K.node K.code K.view
  obtain ⟨sig', entry', -, names, -⟩ := h.reads.entry fn' hg
  rw [entry] at entry'
  cases entry'
  refine ⟨i, j, body, fn, b, n, o, K, rt, fun r d known => ?_⟩
  obtain ⟨x, ty, rty, mem, referent, rfl⟩ := known_param signature known
  obtain ⟨p, held, place, there, -, -, refs⟩ := given x ty true mem
  obtain ⟨-, _, rty', -, referent', captured⟩ := refs rfl
  obtain rfl := Option.some.inj (referent.symm.trans referent')
  rw [atEntry] at captured
  have inFrame := entryFrame_lookup signature mem place there
  obtain ⟨t, param, listed⟩ := h.entries f.point sig
    (List.mem_filterMap.2 ⟨fn', hg, by simp only [entry, Option.map_some, point]⟩) i j K.node body fn b n o K.code
    K.view x ty rty mem referent (entry_ends h.static hg entry signature way mem)
  obtain ⟨v, one, two⟩ := entering_copies (i := i) (k := j) passed.enters real
    (by rw [← point]; exact K.node) K.code param
  have copy : m.store.root? (.binding f.act (entryName x)) = some v := by
    exact bound.bindings.placed _ _ two
  obtain rfl : v = held := by
    have own : m.store.get? (Place.binding f.act x) = some v := by
      exact bound.bindings.placed _ _ one
    have plain := (h.reads.parameters fn' hg x (by rw [← names]; exact List.mem_map.2 ⟨_, mem, rfl⟩)).1
    rw [places, parameter_place plain, read] at place
    cases place
    exact Option.some.inj (own.symm.trans there)
  have mode : heldRange v = (formalReads (R.setting src) sig x).mode.isSome := by
    have mode := Writes.capture_mode captured
    cases v <;> exact mode
  obtain ⟨y, sel, root⟩ : ∃ y, v.sel? = some y ∧ rootSel m.store f.act (.refParam x) = some y := by
    cases v with
    | owned => cases captured
    | ref q ks => exact ⟨_, rfl, by simp only [rootSel, copy]⟩
    | range b es ks => exact ⟨_, rfl, by simp only [rootSel, copy]⟩
  obtain ⟨u, shape, below⟩ := leads x t param y root
  refine ⟨_, rty, t, u, y, inFrame, referent, ?_⟩
  rw [K.cells]
  refine ⟨listed, reads.positions _ _ known, reads.counted _ _ known, reads.known _ _ known, sel, root, mode, ?_, ?_,
    fun q hq => (below q hq).2, fun q hq => ?_, there_of_captured captured⟩
  · cases v with
    | owned => cases sel
    | ref q ks =>
      cases sel
      rw [← mode, ite_eq_right (show ¬ heldRange (.ref q ks) = true from Bool.false_ne_true)]
      exact shape
    | range b es ks =>
      cases sel
      rw [← mode, ite_eq_left (show heldRange (.range b es ks) = true from rfl)]
      exact shape.1
  · intro b es ks is
    have is : v = .range b es ks := is
    subst is
    cases sel
    exact shape.2
  · rcases (below q hq).1 with addr | leaf
    · exact .inl addr
    · exact .inr (.inr leaf)

open DescribeProof DescribeProof.EntryRows DescribeProof.EntryArguments DescribeProof.OwnWriteApart StateProof in
/-- The places the row and the contract of a function select from the arguments a row
passed it are apart where one is written. -/
theorem entryArgumentsApart : EntryArgumentsApart := by
  intro passes covered formed typed others rows ways references R w permits src env entryStart received h free m
    prior so more s f ready arrives first sig entered
  letI := R.bodyTypes src
  by_cases values : ∀ x ty, (x, ty, true) ∉ sig.params
  · unfold comparedApart
    rw [values_only values]
    rfl
  cases prior with
  | nil => exact absurd rfl more
  | cons made earlier =>
    rcases entered with ⟨g, hg, point, entry⟩ | ⟨name, ty, written, entry, mark, decl⟩
    · obtain ⟨_, _, _, _, _, _, _, K, _, each⟩ := entry_node passes covered formed typed others rows ways references
        h free so ready arrives first hg point entry
      rw [(first_places so.execution arrives first).1]
      exact EntryApart.comparedApart_entry h.laws (by rw [K.cells]; exact K.lawful) K.whole K.below K.own each
    · obtain ⟨sid, caller, strand, store, events, c, args, st, before, info, inputs, a1, vs, v, params,
        fn, i, site, actual, formal, path, tyOf, resolve, row, call, gives, hv, cov, ordered, mem, loc, named,
        valid, order, token, selected, compared, binding, direct, regions, lawful, ⟨rt, val, ch, positions,
        operands, paths⟩, judged, captures, moves, installed⟩ :=
          incoming passes covered formed typed others rows h free so ready arrives first entry mark decl values
      exact direct_installed (arrival := R.reading src m (made :: earlier) s f) (evaluated := a1.store)
        (o := { R.nodeStates src fn i with resolve := resolve }) (params := params) (rt := rt)
        h.laws lawful valid regions positions captures operands judged paths moves installed

/-- What entries and returns are, with both statements of the entries proved. -/
theorem DescribeProof.entriesAndReturns_of_passed (ways : WaysKept) (references : ReferencesSelect)
    (passed : RowsPassArguments) (entered : SuppliedEntriesMeet)
    (suppliedReads : SuppliedReturnsReadThere) (closed : ClosedStatesHold)
    (writes : CallWritesApart) (frames : FramesAgree) (reach : ParametersReachStorage)
    (led : CallPlacesLed) (transfer : Returns.SuppliedTableTransfer) (supplied : Returns.SuppliedCallsKept)
    (resolve : Returns.WrittenPartsResolve) (lengths : Returns.LengthsFollowed)
    (store : ReturnsKeepStore)
    (guarantees : ReturnsGiveGuarantees) (windows : CallsHoldWindows) (back : CallsWriteBack)
    (inPlace : InPlaceCallsDescribed)
    (started : StartedCallsPrecede) : EntriesAndReturns :=
  entriesAndReturns ways references passed entryArgumentsApart entered suppliedReads closed entriesDescribed writes frames
    reach led transfer supplied resolve lengths store guarantees windows back inPlace started

end Kernel
