module

public import Whitefoot.DescribeProof.ClauseReads.RootsToward
public import Whitefoot.DescribeProof.RootTypes.Arrive
public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.DescribeProof.RootTypes.Rowed
public import Whitefoot.SourceRootTypes
public import Whitefoot.StateProof.ExitView

/-!
# The roots of a state have the source's types (#2031)

What each edge of a function does to the types of the roots (`walk_ok`) is
what the walk over the function's code asks (`WalkOk`). So each state of the
code of an accepted program, and each on the way through the acts of an edge,
has the types its point wants (`Coded`), which are the source's
(`sourceRootsTyped`). Each root of such a state is one the source or the
machine names (`roots_named`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (entry_phase liveEdges exitEdges live_edge exit_edge fnPoints edge_at
  symEdges_fine buildFn_table same_of_nodup_map tagClass_empty)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ}
  {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-! ## The edges of a function -/

theorem at_position {e : SymEdge σ} (h : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f)) :
    e.src.pos ∈ fnPositions f := by
  obtain ⟨pt, mem, he⟩ := List.mem_flatMap.1 h
  have same : e.src = pt := ((symEdges_fine (f := f) (pt := pt) prm sp src).2.1 e he).1
  obtain ⟨pos, here, at_⟩ := List.mem_flatMap.1 mem
  obtain ⟨phase, _, at_⟩ := List.mem_map.1 at_
  rw [same, ← at_]
  exact here

theorem source_same {a b : SourcePt} (h1 : a.fn = b.fn) (h2 : a.pos = b.pos) (h3 : a.phase = b.phase)
    (h4 : a.caller = b.caller) : a = b := by
  obtain ⟨_, _, _, _⟩ := a
  obtain ⟨_, _, _, _⟩ := b
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

/-- No slot leaves at a statement's first row. -/
theorem leaving_first (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) :
    leavingSlots prm src f pos 0 = false := by
  unfold leavingSlots
  cases stmtAt f.body pos with
  | none => rfl
  | some s0 =>
    rw [Option.bind_some]
    cases h : listStage? prm src f.name s0.stmt 0 with
    | none => rfl
    | some x =>
      have first := (stage_return h).2.2 rfl
      show (false || x.2.2) = false
      rw [first] <;> rfl

/-- The sources of edges that go to phase 1 of a statement that takes a call's
result there are one point. -/
theorem one_source (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {e e' : SymEdge σ}
    (he : e ∈ liveEdges prm sp src f) (he' : e' ∈ liveEdges prm sp src f) (same : e.dst = e'.dst)
    (one : e.dst.phase = 1) {s0 : Tree} (hs : stmtAt f.body e.dst.pos = some s0)
    (taking : Taking (rowStmt f e.dst.pos s0)) : e.src = e'.src := by
  obtain ⟨mem, none_⟩ := live_edge he
  obtain ⟨mem', none'⟩ := live_edge he'
  obtain ⟨at_, fn, caller, _⟩ := edge_at prm sp src f mem
  obtain ⟨at', fn', caller', _⟩ := edge_at prm sp src f mem'
  obtain ⟨⟨here, first⟩, _⟩ := takes_back reads hf at_ none_ one hs taking
  rw [same] at one hs taking
  obtain ⟨⟨here', first'⟩, _⟩ := takes_back reads hf at' none' one hs taking
  have pos : e.src.pos = e'.src.pos := by rw [← here, ← here', same]
  exact source_same (fn.trans fn'.symm) pos (by rw [first, first', pos]) (caller.trans caller'.symm)

/-! ## What each edge does -/

/-- What the row of an edge's source does to the types of the roots, from a state
there. -/
theorem row_at (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) {e : SymEdge σ} (mem : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f))
    {st : State σ} (h : At (Want prm sp src f) (Reached prm sp src f) e.src.pos e.src.phase st) :
    RowGood (Want prm sp src f e.src.pos e.src.phase) (rowGone prm src f e e.src.pos e.src.phase) st e :=
  row_good reads laws hf map (at_position mem) h.wf h.typed h.res e (edge_at prm sp src f mem).1

/-- A live collection edge packs the result and ends the saved operands.
Later writes record releases but introduce no new roots. -/
theorem collection_shape {pt : SourcePt} {e : SymEdge σ}
    (collect : collectingAt prm src f pt.pos pt.phase = true)
    (edgeAt : e ∈ symEdgesOf prm sp src f pt) (live : e.exit = none) :
    e.passed = [] ∧ e.call = none ∧ ∃ pre tail,
      e.acts = (pre ++ leaving (listedEndsAt f pt.pos)) ++ tail ∧ Silent tail := by
  obtain ⟨phase, found⟩ := Bool.and_eq_true_iff.mp collect
  have pack : pt.phase = 17 := eq_of_beq phase
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨s, hs, stage⟩ := Option.bind_eq_some_iff.mp found
  have kind := (stage_return stage).1
  have test : testKind? s.stmt = none := by simp [testKind?, valueForm?, kind]
  have noStage : listStage? prm src f.name s.stmt pt.phase = none := by
    rw [pack, listStage?]
    cases stagedList? prm src f.name s.stmt <;> rfl
  unfold listStage? at stage
  obtain ⟨_, staged, _⟩ := Option.bind_eq_some_iff.mp stage
  have noMove : statementMove? prm src f.name (scopeAt f pt.pos) s.stmt = none := by
    simp [statementMove?, staged]
  unfold symEdgesOf at edgeAt
  simp only [hs, noStage, noMove] at edgeAt
  revert edgeAt
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have finish : ∀ pre, e ∈ returning 0 (pre ++ leaving (listedEndsAt f pt.pos)) →
      e.passed = [] ∧ e.call = none ∧ ∃ pre tail,
        e.acts = (pre ++ leaving (listedEndsAt f pt.pos)) ++ tail ∧ Silent tail := by
    intro pre he
    simp only [returning] at he
    split at he
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
      cases live
    · obtain ⟨⟨q, rest⟩, hq, mem⟩ := List.mem_flatMap.mp he
      simp only [returned, List.mem_map] at hq
      obtain ⟨p, _, eq⟩ := hq
      cases eq
      simp only [edge, mkEdge, Option.map_some, Formed.stays_here hs, Option.toList_some,
        List.map_cons, List.map_nil, List.mem_singleton] at mem
      subst e
      refine ⟨rfl, rfl, pre, _, List.append_assoc _ _ _, ?_⟩
      intro a ha st r ty g
      rcases List.mem_append.mp ha with h | h
      · split at h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
          exact g
        · cases h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact g
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone armSteps
  have early : ¬leavePhase 0 ≤ pt.phase := by rw [pack]; decide
  rw [ite_eq_right early, test, Option.getD_none, kind, pack]
  exact finish _

theorem collection_absent (laws : StateLaws σ) {st : State σ} (wf : WF st)
    {pre tail : List (Act σ)} {roots : List String} (quiet : Silent tail)
    (formed : st.actsFormed ((pre ++ leaving roots) ++ tail) = true) :
    ∀ r ∈ roots, (st.applyAll ((pre ++ leaving roots) ++ tail)).rootTyOf r = none := by
  intro r hr
  obtain ⟨first, last⟩ := formed_append formed
  have absent : Typed (fun x _ => x ≠ r) (st.applyAll (pre ++ leaving roots)) := by
    intro x ty has eq
    rw [eq, applyAll_append, rootTyOf_leaving, ite_eq_left hr] at has
    cases has
  have kept := Typed.applyAll laws (applyAll_wf laws wf first) last (silent_wanted quiet) absent
  rw [applyAll_append]
  exact Option.eq_none_iff_forall_ne_some.mpr fun ty has => kept r ty has rfl

/-- What the edges of a function do to the types of its roots. -/
theorem walk_ok (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (entry : sp.entry f = some sig) (formed : sig.formed = true)
    (counts : AllCount f settled) :
    WalkOk prm sp src f settled sig c derives (Want prm sp src f) (Want prm sp src f) (fun _ => Clean prm sp src f)
      (Reached prm sp src f) (fun e => goneOn prm src f e e.src.pos e.src.phase) := by
  have second : ∀ e ∈ liveEdges prm sp src f, leavingSlots prm src f e.dst.pos e.dst.phase = true →
      ∀ m ∈ heldMoves prm src f e.dst.pos e.dst.phase, MovesParts σ prm src f e.dst.pos m := fun e he leaves => by
    obtain ⟨mem, none_⟩ := live_edge he
    exact ((symEdges_land prm sp src e (edge_at prm sp src f mem).1 none_).second leaves).2
  refine { cleanEntry := fun r ty h => h.want _ _
           cleanHead := fun e _ q _ r ty h => h.want _ _
           wantWay := fun _ _ _ _ h => h
           stable := fun _ _ => reached_stable
           entry := fun r ty h => want_entry reads laws hf entry formed h
           resFirst := fun st => ?_
           resHeader := fun e he headed st => ⟨second e he, fun one s0 hs taking => ?_⟩
           resJoin := fun e he e' he' same apart st => ⟨second e he, fun one s0 hs taking => ?_⟩
           edge := fun e he st _ h => ?_
           left := fun e he r ty want off => ?_
           binder := fun e he q o b own headed opened counted => ?_ }
  · rw [entry_phase]
    exact ⟨fun leaves => absurd ((leaving_first prm src f _).symm.trans leaves) (by decide),
      fun one => absurd one (by decide)⟩
  · obtain ⟨mem, none_⟩ := live_edge he
    obtain ⟨_, passed, _⟩ := takes_back reads hf (edge_at prm sp src f mem).1 none_ one hs taking
    rw [passed] at headed
    exact absurd rfl headed
  · exact absurd (one_source reads hf he he' same one hs taking) apart
  · obtain ⟨mem, none_⟩ := live_edge he
    have at_ := (edge_at prm sp src f mem).1
    have R := row_at reads laws hf map mem h
    unfold goneOn
    split
    · next collecting =>
      obtain ⟨passed, call, pre, tail, acts, quiet⟩ := collection_shape collecting at_ none_
      refine ⟨fun _ => ?_, fun c called => by rw [call] at called; cases called,
        fun c called => by rw [call] at called; cases called⟩
      refine ⟨e.acts, [], by simp [leaving], fun ne => absurd passed ne,
        fun formed => ⟨(R.acts call).wanted formed, fun r hr => .inr ?_, second e he,
          fun one s0 hs taking => ?_⟩⟩
      · rw [acts] at formed ⊢
        exact collection_absent laws h.wf quiet formed r hr
      · obtain ⟨_, _, c, called, _⟩ := takes_back reads hf at_ none_ one hs taking
        cases call.symm.trans called
    refine ⟨fun called => ?_, fun c called _ => R.before c called, fun c called f1 f2 => ?_⟩
    · obtain ⟨core, rest, acts, plain, all, off⟩ := R.acts called
      refine ⟨core, rest, acts, plain, fun f1 => ⟨all f1, fun r hr => .inl (off r hr), second e he,
        fun one s0 hs taking => ?_⟩⟩
      obtain ⟨_, _, c, call, _⟩ := takes_back reads hf at_ none_ one hs taking
      cases called.symm.trans call
    · obtain ⟨core, rest, acts, plain, all, off⟩ := R.after c called f1 f2
      refine ⟨core, rest, acts, plain, fun f3 => ⟨all f3, fun r hr => .inl (off r hr), second e he,
        fun one s0 hs taking => ?_⟩⟩
      obtain ⟨_, _, c', call, name, gives⟩ := takes_back reads hf at_ none_ one hs taking
      cases called.symm.trans call
      have w := (call_typed laws h.wf h.typed f1 (R.before c called) f2).1
      have val := callContinuation_value laws (applyAll_wf laws h.wf f1) f2
      rw [name] at val
      exact gives _ ((keeps_acts laws w f3).value val)
  · obtain ⟨mem, none_⟩ := live_edge he
    have at_ := (edge_at prm sp src f mem).1
    cases idx : saveIndex prm src f e.src.pos e.src.phase with
    | some i =>
      obtain ⟨passed, _, next⟩ := stage_carried idx at_ want
      exact ⟨next, fun q headed => by rw [passed] at headed; cases headed⟩
    | none =>
      obtain ⟨active, out⟩ := outside_items (sp := sp) (ty := ty) idx off
      by_cases wait : (e.dst.phase == 16) = true
      · have wait := eq_of_beq wait
        obtain ⟨here, slots, index⟩ := slots_joined at_ none_ wait
        refine ⟨?_, fun q headed => ?_⟩
        · rw [here]
          refine ⟨want.binding, want.referent, want.kind, fun s => ?_⟩
          left
          unfold Current
          rw [index]
          obtain ⟨m, hm, rest⟩ := (want.slot s).resolve_right active
          exact ⟨m, by rw [slots]; exact slots_held hm, rest⟩
        · have loop := (Formed.live_arrives prm sp src f e he).1.1.symm.trans headed
          dsimp only at loop
          rw [wait, joined_unlooped] at loop
          cases loop
      rcases want_left want active (out (fun h => wait (beq_iff_eq.mpr h))) with clean | ⟨stays, some_⟩
      · exact ⟨clean.want _ _, fun _ _ => clean⟩
      · obtain ⟨passed, here, slots, index, _⟩ := slots_carried at_ (not_joined at_ none_) stays some_
        refine ⟨?_, fun q headed => by rw [passed] at headed; cases headed⟩
        rw [here]
        exact ⟨want.binding, want.referent, want.kind, fun s => .inl (by
          unfold Current
          rw [slots, index]
          exact (want.slot s).resolve_right active)⟩
  · obtain ⟨s0, x, hs, is, one, root, _⟩ := headerInfo_counts counts opened b counted
    unfold entersOwn at own
    rw [Bool.and_eq_true] at own
    have here : e.src.pos = q := eq_of_beq own.1
    have zero : e.src.phase = 0 := eq_of_beq own.2
    subst here
    have B := binder_bound reads hf hs is one zero (edge_at prm sp src f (live_edge he).1).1
      (fun none_ => by rw [none_] at headed; cases headed)
    refine ⟨B.1, ⟨[], B.2.1⟩, fun st _ h formed' => ?_⟩
    rw [root]
    exact B.typed laws h.wf formed'

/-- What the lists of acts of a function's code owe beside. -/
theorem lists_ok (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) : ListsOk prm sp src f c derives (Want prm sp src f)
      (fun _ => Clean prm sp src f) (Reached prm sp src f) := by
  refine ⟨fun _ _ _ h => h.want _ _, fun e he st _ h => ⟨fun hf' => ?_, fun c called s => ?_⟩,
    fun e he x hx st _ h _ => (row_at reads laws hf map (live_edge he).1 h).start x hx⟩
  · have R := row_at reads laws hf map (exit_edge he).1 h
    cases called : e.call with
    | none => exact (R.acts called).wanted hf'
    | some c => exact R.before c called
  · exact (row_at reads laws hf map (exit_edge he).1 h).exit (exit_edge he).2 c called s

/-! ## The program's code -/

/-- What an accepted program's code has of a function's roots: the types its
points want, in the state of each of its rows and in each state on the way
through a list of acts. -/
structure Coded (R : Reader) (src : SourceProgram) (f : SourceFn) : Prop where
  rows : ∀ pt : SourcePt, pt.fn = f.name → ∀ st, stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some st →
    pt.caller = none → WF st ∧ Typed (Want (R.params src) (R.stateParams src) (R.source src) f pt.pos pt.phase) st
  along : ∀ p st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) → p.fn = f.name →
    acts = pre ++ post → WF (st.applyAll pre) ∧
      Typed (Want (R.params src) (R.stateParams src) (R.source src) f p.pos p.phase) (st.applyAll pre)

/-- The same of a function's part of the code. -/
theorem part_coded (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    (∀ pt : SourcePt, pt.fn = f.name → ∀ st, stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some st →
      pt.caller = none → WF st ∧
        Typed (Want (R.params src) (R.stateParams src) (R.source src) f pt.pos pt.phase) st) ∧
    ∀ x, PartList R src f x → Fine f (Want (R.params src) (R.stateParams src) (R.source src) f) x := by
  obtain ⟨settled, sig, entry, counts, P, tables, nexts, starts⟩ := part_placed R src accepts reads laws hf
  obtain ⟨rootTy, pageTy, map⟩ := map_read reads hf
  have O := walk_ok (c := R.symbolic src) (derives := R.derives src) reads laws hf map entry (entry_formed P entry) counts
  obtain ⟨inTable, inNexts, inStarts⟩ := lists_typed laws P entry O (lists_ok reads laws hf map)
  refine ⟨fun pt fn st h own => ?_, ?_⟩
  · rw [SPt.of_plain own] at h
    have at_ := (base_all laws P entry O _ st h fn).1 (.inl tagClass_empty) st h
    exact ⟨at_.wf, at_.typed⟩
  · rintro x (⟨t, ht, hx⟩ | ⟨n, hn, y, hy, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact inTable t (tables ▸ ht) x hx
    · exact inNexts n (nexts ▸ hn) y hy
    · exact inStarts s (starts ▸ hs)

theorem coded (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) : Coded R src f := by
  refine ⟨(part_coded R src accepts reads laws hf).1, fun p st acts pre post mem fn eq => ?_⟩
  obtain ⟨g, hg, part⟩ := transfers_parts R src mem
  obtain ⟨here, along⟩ := (part_coded R src accepts reads laws hg).2 _ part
  have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf (here.symm.trans fn)
  subst same
  exact along st rfl (transfers_formed R src accepts reads p st acts mem) pre post eq

/-- `SourceRootsTyped` holds. -/
theorem sourceRootsTyped : SourceRootsTyped := by
  intro R src accepts reads laws f hf rootTy pageTy pages given p st acts pre post mem fn eq
  obtain ⟨w, typed⟩ := (coded R src accepts reads laws hf).along p st acts pre post mem fn eq
  exact roots_typed reads hf ⟨pages, given⟩ w typed

/-! ## The names of the roots -/

/-- A state root cannot be the binding at which the machine saves a
parameter's incoming reference. The lexer excludes the leading dollar sign
from source words, and the keys of binders and referents preserve that fact. -/
theorem off_entry (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    {r : String} (kind : Slot r ∨ Kinds f r) (x : String) : r ≠ entryName x := by
  have keyed : ∀ (y : String) q, y.toList.head? ≠ some '$' → (binderName y q).toList.head? ≠ some '$' := by
    intro y q free
    rw [binder_chars]
    cases eq : y.toList with
    | nil => exact (by decide : some '@' ≠ some '$')
    | cons c cs => rw [eq] at free; exact free
  have word : ∀ {s y}, Wrote s y → Each Derived s → y.toList.head? ≠ some '$' := by
    rintro s y ⟨u, below, t, ht, rfl⟩ d
    have token : t.readable = true := ((d.below below).kid ht).self
    rcases Bool.or_eq_true_iff.1 token with shaped | given
    · exact shaped_reserved shaped (.inr rfl)
    · rw [ReadTrees.given_head given]
      decide
  have binding : ∀ y ∈ bindingRoots f, y.toList.head? ≠ some '$' := by
    intro y mem
    rcases binding_root_by (P := fun z => z.toList.head? ≠ some '$') word reads hf mem with
      param | ⟨w, q, rfl, hw⟩
    · intro eq
      obtain ⟨_, head⟩ := List.head?_eq_some_iff.mp eq
      exact param_char reads hf param (c := '$') (by decide) (by rw [head]; exact List.mem_cons_self)
    · apply keyed
      rcases hw with free | capture
      · exact free
      · exact (show ∀ w ∈ captureWords, w.toList.head? ≠ some '$' by decide +kernel) w capture
  have free : r.toList.head? ≠ some '$' := by
    rcases kind with ⟨n, q, rfl⟩ | mem | ⟨y, mem, rfl⟩ | ⟨w, hw, q, rfl⟩
    · exact keyed _ _ (by rw [slotWord_chars]; exact (by decide : some '#' ≠ some '$'))
    · exact binding r mem
    · have first := binding y mem
      rw [referentName, String.toList_append]
      cases eq : y.toList with
      | nil => decide +kernel
      | cons c cs => rw [eq] at first; exact first
    · exact keyed _ _ (by rw [machine_first _ hw]; decide)
  intro eq
  apply free
  rw [eq]
  show ("$in" ++ x).toList.head? = _
  simp [show "$in".toList = ['$', 'i', 'n'] by decide]

/-- On either side of an act, the state has no saved entry binding as a root. -/
theorem transfer_off_entry (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {p : SPt} {st : State (R.setting src)}
    (pre post : List (Act (R.setting src)))
    (mem : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∀ r ∈ (st.applyAll pre).roots, ∀ x, r.1 ≠ entryName x := by
  obtain ⟨g, hg, part⟩ := transfers_parts R src mem
  obtain ⟨_, along⟩ := (part_coded R src accepts reads laws hg).2 _ part
  obtain ⟨wf, typed⟩ := along st rfl (transfers_formed R src accepts reads p st _ mem) pre post rfl
  intro r found x
  refine off_entry reads hg ?_ x
  by_cases slot : Slot r.1
  · exact .inl slot
  obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r.2) found)
  obtain ⟨ty, ht⟩ := Writes.version_typed wf (r := r.1) hv
  exact .inr ((typed r.1 ty (rootTyOf_some (st := st.applyAll pre) (r := r.1) hv ht)).kind slot)

/-- A root of a state at a point: a binding, a reference's referent, a root the
machine makes for itself, or the slot of a value a part move holds there. -/
def Named (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) (r : String) : Prop :=
  r ∈ bindingRoots f ∨ (∃ b, r = referentName b) ∨ (∃ w ∈ machineWords, ∃ q, r = binderName w q) ∨
    ∃ saved, ∃ m ∈ heldMoves prm src f pos saved, ∃ x ∈ m.held,
      r = binderName (saveKey (saveIndex prm src f pos saved) x.1) pos ∧
      (saved = phase ∨ phase = 17 ∨ ∃ i j, saveIndex prm src f pos phase = some i ∧ saveIndex prm src f pos saved = some j ∧ j < i)

theorem want_named {pos : SPos} {phase : Nat} {st : State σ} (w : WF st) (typed : Typed (Want prm sp src f pos phase) st) :
    ∀ r ver, st.rootVer r = some ver → Named prm src f pos phase r := by
  intro r ver hv
  obtain ⟨ty, ht⟩ := Writes.version_typed w hv
  have want := typed r ty (rootTyOf_some hv ht)
  by_cases slot : Slot r
  · refine .inr (.inr (.inr ?_))
    rcases want.slot slot with ⟨m, hm, x, hx, e, _⟩ | ⟨j, saved, idx, before, m, hm, x, hx, e, _⟩
    · exact ⟨phase, m, slots_held hm, x, hx, e, .inl rfl⟩
    · refine ⟨saved, m, hm, x, hx, by rw [idx]; exact e, .inr ?_⟩
      rcases before with pack | ⟨i, now, lt⟩
      · exact .inl pack
      · exact .inr ⟨i, j, now, idx, lt⟩
  · rcases want.kind slot with h | h | h
    · exact .inl h
    · obtain ⟨b, _, eq⟩ := h
      exact .inr (.inl ⟨b, eq⟩)
    · exact .inr (.inr (.inl h))

/-- Each root of the state before a row of an accepted program, and of each
state on the way through a list of acts, has one of these names. No row makes a
constant's root. -/
theorem roots_named (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    (∀ pt : SourcePt, pt.fn = f.name → pt.caller = none → ∀ st,
      stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some st →
      ∀ r ver, st.rootVer r = some ver → Named (R.params src) (R.source src) f pt.pos pt.phase r) ∧
    ∀ p st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) → p.fn = f.name →
      acts = pre ++ post →
      ∀ r ver, (st.applyAll pre).rootVer r = some ver → Named (R.params src) (R.source src) f p.pos p.phase r := by
  have C := coded R src accepts reads laws hf
  refine ⟨fun pt fn own st h => ?_, fun p st acts pre post mem fn eq => ?_⟩
  · obtain ⟨w, typed⟩ := C.rows pt fn st h own
    exact want_named w typed
  · obtain ⟨w, typed⟩ := C.along p st acts pre post mem fn eq
    exact want_named w typed

end Kernel.DescribeProof.RootTypes
