module

public import Whitefoot.CallProof.HandBackHomes
public import Whitefoot.CallProof.MemberSupplied
public import Whitefoot.CallProof.MemberExternal
public import Whitefoot.CallProof.MemberListed

/-! The exiting member names the binding. Each intervening member
supplies a write in its own view, at its own launch index. -/

@[expose] public section


namespace Kernel.CallProof

variable {T Q : Type} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {ms : Nat → Machine SourcePt} {p j t n : Nat} {s y : StrandId}
  {st : Strand SourcePt} {g : Frame SourcePt} {members : Launch.Entries SourcePt}
  {cells : List Cell} {next : SourcePt} {k : MemberKey} {x : ActId} {a : Access}

/-- The owner is older than the launch of every member below it.
The physical root therefore belongs to none of the siblings. -/
theorem PassedHandBack.receiverAt {d : ActId} {name : String}
    (back : PassedHandBack c r env ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (below : BegunFrom c env ms p (y, 0) x)
    (place : a.place = Place.binding d name) (outside : ¬ BegunFrom c env ms p (y, 0) d) :
    FrameStep.Allocated (ms j) d ∧ j < t ∧ HandBackPath c env ms t d g.act ∧
    ∀ v l, (v, l) ∈ (ms p).members → l.origin = k.origin → l.site = k.site →
      ¬ OwnRoot v a.place.root := by
  obtain ⟨_, _, _, owner, _, _, _, _, _, _, key, _, _, path, _, dest⟩ := back
  have target := (Root.binding.inj (congrArg Place.root (place.symm.trans dest))).1
  subst d
  obtain ⟨old, earlier, prior, _⟩ := path.atLaunch run lt below outside L.begins.begins L.begins.lt
  refine ⟨old, earlier, prior, ?_⟩
  intro v l mem origin site
  rw [dest]
  exact (L.group run mem origin site).not_old old key

/-- A regular function entry cannot carry a passed handback across
its boundary. The same beginning would have had to launch members. -/
theorem PassedHandBack.excludesCall {A : ActId} {z : StrandId}
    (back : PassedHandBack c r env ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) A) (jp : j < p)
    (below : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    {store events entry args dests cont}
    (called : execRow st.reach (Code.rowAt c g.point g.act) (ms j).store [] =
      .ok store events (.call entry args dests cont)) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, path, _, dest⟩ := back
  have outside := (path.receiver run lt below passed dest).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, row⟩ := path.atLaunch run lt below outside begins jp
  rw [called] at row
  cases row

/-- Follow the path back from the member that returns to the first
activation begun from `A`. Its starter is `A`, and it was launched. -/
theorem HandBackPath.first {A d : ActId} (path : HandBackPath c env ms t d x)
    (run : RunTo c env ms p) (lt : t < p) (below : BegunFrom c env ms p A x)
    (outside : ¬ BegunFrom c env ms p A d) (other : x ≠ A) :
    ∃ i z u f child entries cs pc, i < t ∧ BeginsAt c env (ms i) z u f (ms (i+1)) child ∧
      AtSite c (ms i) u f entries cs pc ∧ f.act = A := by
  revert below other
  induction path with
  | self => exact fun below _ => (outside below).elim
  | @launch _ _ _ f _ _ _ _ prior begins site earlier ih =>
    intro below other
    have above := (begun_pred run below begins (Nat.lt_trans earlier lt)).resolve_left other
    by_cases same : f.act = A
    · exact ⟨_, _, _, _, _, _, _, _, earlier, begins, site, same⟩
    · exact ih above same

private theorem stmtAt_below {s : Tree} (leaf : blocksOf s = []) :
    ∀ (pos rest : SPos) (ss : List Tree), stmtAt ss pos = some s → rest ≠ [] →
      stmtAt ss (pos ++ rest) = none
  | [], _, _, found, _ => by cases found
  | [i], rest, ss, found, some_ => by
    obtain ⟨b, tail, rfl⟩ := List.exists_cons_of_ne_nil some_
    have here : ss[i]? = some s := found
    show stmtAt ss (i :: b :: tail) = none
    rw [stmtAt, here]
    simp [leaf]
  | i :: b :: pos, rest, ss, found, some_ => by
    rw [stmtAt] at found
    show stmtAt ss (i :: b :: (pos ++ rest)) = none
    rw [stmtAt]
    cases here : ss[i]? with
    | none => rfl
    | some u =>
      simp only [here] at found ⊢
      cases block : (blocksOf u)[b]? with
      | none => rfl
      | some blk =>
        simp only [block] at found ⊢
        exact stmtAt_below leaf pos rest blk found some_

/-- An expression statement has no blocks and binds no name, so a member
that is one has nothing to hand back. -/
private theorem bindsNothing {f : SourceFn} {region : SPos} {s : Tree}
    (found : stmtAt f.body region = some s) (form : s.stmt.prod = "expr_stmt") (outside : List String) :
    boundRefs f region outside = [] := by
  have leaf : blocksOf s = [] := by simp [blocksOf, valueForm?, formBlocks, form]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name mem
  unfold boundRefs at mem
  obtain ⟨p, _, binding⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp (List.mem_filter.mp mem).1)
  by_cases under : region.isPrefixOf p = true
  · have absent : sourceBindingAt f p = none := by
      obtain ⟨rest, same⟩ := List.isPrefixOf_iff_prefix.mp under
      unfold sourceBindingAt
      by_cases last : rest = []
      · rw [last, List.append_nil] at same
        rw [← same, found]
        simp [form]
      · rw [← same, stmtAt_below leaf region rest f.body found last]
        rfl
    simp [guard, under, absent] at binding
  · simp [guard, under] at binding
    cases binding

/-- The region of a member that is a whole call statement, read from the
entry its launch gave it. -/
private theorem wholeCallBinds {code : SiteCode} {i : Nat} {hi : i < members.length}
    (form : SourceMember code g members i hi true) {w : MemberAt}
    (inside : (members[i]'hi).1.inside = some w) {f : SourceFn}
    (fn : code.base.source.fn? w.fn = some f) (outside : List String) :
    boundRefs f w.region outside = [] := by
  generalize flag : true = call at form
  cases form with
  | iteration => cases flag
  | statement s here run f' fn' within pi info entry =>
    rcases entry.member with ⟨_, point, _⟩ | ⟨pi', info', point, _⟩
    · rw [point] at inside
      cases inside
    · rw [point, DescribeProof.MemberStacks.next_inside] at inside
      obtain rfl := Option.some.inj inside
      obtain rfl : f' = f := Option.some.inj (fn'.symm.trans fn)
      unfold posInfo at info
      obtain ⟨s0, found, same⟩ := Option.map_eq_some_iff.mp info
      have whole := (Bool.and_eq_true_iff.mp flag.symm).1
      rw [← same] at whole
      exact bindsNothing found (beq_iff_eq.mp whole) outside

/-- `CallReturnsInside` follows from the source and the execution. The
member itself binds no reference. Each activation it begins comes from a
call, and no launch stands on a call's node, so no path leads back out. -/
theorem callReturnsInside {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {r : Realization T SourcePt} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms p) (laid : Laid prog c r)
    (paths : PathsResolveByStep prog r)
    (ends : ∀ t, t < p → ∀ s st fr name, RunningFrame c env (ms t) s st fr →
      r.memberEnd fr.point = some name → c.code.memberEnd fr.point = some name) :
    CallReturnsInside prog c env r ms p := by
  intro j st g members cells next y k L form calls t n s x a lt below back d name place
  apply Classical.byContradiction
  intro outside
  by_cases actor : x = (y, 0)
  · obtain ⟨_, _, w, f, names, _, _, _, _, _, fn, bound, _, mem, _, _,
      i, early, z, u, h, begins, _, entries, cs, pc, site, idx, e, index, named, inside⟩ :=
      HandBackHomes.receiverInitial inputs (run.before (Nat.le_of_lt lt))
        (fun _ _ _ _ _ _ _ _ _ _ _ h => HandBackHomes.identifyEnd (ends t lt) h) back place
    rw [actor] at begins named
    obtain ⟨time, strand, frame⟩ := begins_once run begins (Nat.lt_trans early lt) L.begins.begins L.begins.lt
    subst i z h
    obtain rfl := Option.some.inj (begins.running.2.2.1.symm.trans L.begins.begins.running.2.2.1)
    obtain ⟨_, _, _, _, _, _, row⟩ := site
    obtain ⟨_, _, _, _, _, _, row'⟩ := L.site
    have same : entries = members := by
      have eq := row.symm.trans row'
      cases eq
      rfl
    subst entries
    have at_ : idx = k.index := by
      have eq := (Prod.mk.inj named).1
      rw [L.id] at eq
      have eq := (List.cons.inj (List.append_cancel_left eq)).1
      omega
    subst idx
    obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp index
    rw [bound, wholeCallBinds form ((congrArg (fun v => v.1.inside) eq).trans inside) fn names] at mem
    cases mem
  · obtain ⟨_, _, _, owner, _, _, _, _, _, _, key, _, _, path, _, dest⟩ := back
    have target := (Root.binding.inj (congrArg Place.root (place.symm.trans dest))).1
    rw [target] at outside
    obtain ⟨q, z, u, f, child, _, _, _, qt, begins, site, own⟩ := path.first run lt below outside actor
    have qp := Nat.lt_trans qt lt
    obtain ⟨gn, i, gf, gb, node, reached⟩ := beginner run laid paths begins qp
    obtain ⟨_, _, _, _, _, _, row⟩ := site
    rcases (laid.ends f.act node.fn node.body node.site reached).exec row with
        ⟨_, _, _, _, _, ends⟩ | ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, eq, _⟩ | ⟨_, quiet⟩
    · rcases ends with ⟨_, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩⟩ | ⟨_, _, _, _, ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩⟩ <;>
        cases eq
    · cases eq
    · cases eq
    · exact calls q z u f child gn i gf gb qp begins own node quiet

#print axioms callReturnsInside

variable [DecidableEq T] {view : LaunchReading SourcePt Q T}

/-- Keep the unresolved case attached to an actual write entry.
For a resolved entry use the selected place after the view's renaming. -/
theorem ReceiverListing.ofSelection {ty : SourceTyping}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms p) (lt : t < p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (below : BegunFrom c env ms p (y, 0) x)
    (ends : ∀ s st fr name, RunningFrame c env (ms t) s st fr →
      r.memberEnd fr.point = some name → c.code.memberEnd fr.point = some name)
    (selection : PassedHandBack c r env ms t n s x a →
      ∀ z fr (w : MemberAt) f outside name,
      RunningFrame c env (ms t) s z fr → fr.act = x →
      fr.point.caller = some (.member w) → fr.point.phase = memberReturnPhase →
      c.code.hasMember w = true →
      c.code.base.source.fn? w.fn = some f → w.bound = boundRefs f w.region outside →
      name ∈ w.bound → a.place = Place.binding (w.owner x name) name →
      FrameStep.Allocated (ms j) (w.owner x name) → HandBackPath c env ms t (w.owner x name) g.act →
      ∃ u : FootAccess Q, u.use.writes = true ∧
        ((u ∈ ((view.views g.point).member k.index).accesses ∧ u.own = false ∧ u.place = none) ∨
          ∃ q loc v sel, ListedSelection view (ms j) g k.index u q loc v sel ∧
            ∃ z ∈ sel.reach, view.place g.point g.act z = Place.binding (w.owner x name) name)) :
    ReceiverListing c env r view ms p j t n g y k.index s x a := by
  intro back d name place outside
  obtain ⟨old, _, prior, _⟩ := back.receiverAt run lt L below place outside
  obtain ⟨z, fr, w, f, names, active, act, role, phase, placed, fn, bound, mem, owner⟩ :=
    HandBackHomes.receiver inputs (run.before (Nat.le_of_lt lt))
      (fun _ _ _ _ _ _ _ _ _ _ _ h => HandBackHomes.identifyEnd ends h) back place
  refine ⟨z, fr, w, f, names, active, act, role, phase, placed, fn, bound, mem, owner, ?_⟩
  rw [← owner] at place old prior
  obtain ⟨u, writes, ⟨listed, external, unresolved⟩ | ⟨q, loc, v, sel, listed, dest, hit, eq⟩⟩ :=
    selection back z fr w f names name active act role phase placed fn bound mem place old prior
  · exact ⟨u, listed, external, writes, .inl unresolved⟩
  · exact ⟨u, listed.mem, listed.external, writes,
      .inr ⟨q, _, listed.resolved, listed.place hit, by rw [eq]; exact ov_covers_refl _⟩⟩

#print axioms PassedHandBack.receiverAt
#print axioms PassedHandBack.excludesCall
#print axioms ReceiverListing.ofSelection

end Kernel.CallProof
