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

/-! # Reading the places selected by the actual arguments at a call -/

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
theorem entering_reference {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store} {act : ActId} {before : Nat → Option Store}
    {frames : List (Frame SourcePt)} {store : Store} {events : List RowEvent} {c : Control SourcePt} {entry : SourcePt}
    {args : List (String × Held)} (enters : EntryRows.Entering c entry args)
    (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store events c) = true) {i k : Nat}
    {body : Body Ty} (at_ : nodeOf entry = some (i, k)) (code : prog[i]? = some body) {x : String} {t : Ty}
    (param : (x, t, BindMode.ref) ∈ body.params) :
    ((∃ dests resume, c = .call entry args dests resume) ∨ ∃ rel, c = .tail entry args rel) ∧
    ∃ v, (x, v) ∈ args ∧ (entryName x, v) ∈ args := by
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
        exact ⟨.inl ⟨_, _, rfl⟩, paired control.1.1.1 control.1.1.2 (Bool.and_eq_true_iff.1 passed).2⟩
      · rename_i last
        simp only [Bool.and_eq_true, beq_iff_eq] at control
        unfold callArgsMatch at passed
        rw [last] at passed
        dsimp only at passed
        exact ⟨.inl ⟨_, _, rfl⟩, paired control.1.1.1 control.1.1.2 (Bool.and_eq_true_iff.1 passed).2⟩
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
      exact ⟨.inr ⟨_, rfl⟩, v, one, two⟩

theorem entering_copies {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store} {act : ActId} {before : Nat → Option Store}
    {frames : List (Frame SourcePt)} {store : Store} {events : List RowEvent} {c : Control SourcePt} {entry : SourcePt}
    {args : List (String × Held)} (enters : EntryRows.Entering c entry args)
    (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store events c) = true) {i k : Nat}
    {body : Body Ty} (at_ : nodeOf entry = some (i, k)) (code : prog[i]? = some body) {x : String} {t : Ty}
    (param : (x, t, BindMode.ref) ∈ body.params) : ∃ v, (x, v) ∈ args ∧ (entryName x, v) ∈ args := by
  exact (entering_reference enters h at_ code param).2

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
theorem direct_apart (judged : ComparedPathsApart r m fr fn i site actual)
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

end Paths

end Supplied

end DescribeProof.EntryArguments
end Kernel
