module

public import Whitefoot.DescribeProof.PassedRows
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.DescribeProof.Returns.LookupGround
public import Whitefoot.DescribeProof.Returns.ObservationPassage
public import Whitefoot.DescribeProof.Returns.ObservationSelectors
public import Whitefoot.DescribeProof.Returns.ObservationSubtree
public import Whitefoot.DescribeProof.Returns.ObservationWindow
public import Whitefoot.StateProof.RowTrail

/-! # Ground comparison for observations first made after a call -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites ReferentVersions CallProof

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {val : Valuation}
  {idx : String → Option Int} {ty : σ.Ty} {obs : ObservationPath}
  {part : ObservedPart} {contents : Option Owned} {z w : Place}

private theorem part_of_disjoint (off : z.overlaps w = false) : PartApart w z part := by
  have rev := (overlaps_comm w z).trans off
  unfold PartApart
  split
  · exact (Bool.or_eq_false_iff.mp rev).1
  · exact rev

private theorem below_prefix {base : Place} {xs ys : Path} (pre : xs <+: ys) :
    (base.below xs).covers (base.below ys) = true := by
  obtain ⟨tail, rfl⟩ := pre
  exact ov_covers_iff.mpr ⟨rfl, tail, List.append_assoc _ _ _⟩

/-- A physical read from a captured run must be below an element.
A read of the projected length has no such address. -/
private theorem run_cut_empty {steps : List RowStep} {ts : List (StepR T)}
    {b : RunBase} {es ks : List Place}
    (seen : RegionReads.RunSeen σ tc (RegionReads.Shaped tc) idx val ty obs ts)
    (pre : steps.map RowStep.toStepR <+: ts)
    (read : part ∈ observePath σ idx obs [] ty contents true)
    (loc : placeOf (.range b es ks) part.path = some z) : steps = [] := by
  cases seen with
  | measure =>
    rw [step_length, List.mem_singleton] at read
    subst part
    cases loc
  | cut => simpa using pre
  | index | interval =>
    cases steps with
    | nil => rfl
    | cons a rest =>
      obtain ⟨tail, eq⟩ := pre
      cases a <;> cases (List.cons.inj eq).1

private theorem ground_cut [DecidableEq T] {pr : Query T → Bool} {body : Body T}
    {st : Store} {act : ActId} {x y : String} {xs ts us : List (StepR T)}
    {reader start selected : Sel} {p : Place}
    (base : rootSel st act (.refParam x) = some reader)
    (nd : .deref ∉ ts) (reached : StepsReached ts us)
    (root : rootSel st act (.refParam y) = some start)
    (now : PlacesSeen.SelectsNow tc val st start us selected) (mem : p ∈ selected.places)
    (over : p.covers w = true)
    (ground : apartGround tc pr body val st act ⟨.refParam x, xs⟩ ⟨.refParam y, ts⟩ = true) :
    ∃ e ∈ body.row, e.path.param = x ∧ (e.path.place (Ty := T)).steps <+: xs ∧
      ∀ u, rowReach e.path.steps (some reader) = some u →
        ∀ r ∈ u.reach, r.overlaps w = false := by
  simp only [apartGround, Bool.and_eq_true, List.any_eq_true] at ground
  obtain ⟨_, _, e, he, cover, f, _, ⟨hf, _⟩, apart⟩ := ground
  obtain ⟨v, hv, q, hq, above⟩ := entry_above_selected hf nd reached root now mem
  obtain ⟨_, _, _, _, query, _⟩ := RowComparison.compared_places apart
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cover
  have cut : e.path.place = (⟨.refParam x, xs⟩ : RPlace T).take
      (e.path.place (Ty := T)).steps.length := ov_judge_same cover.2
  obtain ⟨key, pre⟩ := RowComparison.covered_steps (e := e) cut
  have hu : concretize tc val st act e.path.place = rowReach e.path.steps (some reader) := by
    change (e.path.place (Ty := T)).root = .refParam x at key
    rw [ov_conc_fold, key, base]
    exact fold_rowSteps _ _
  have off : ∀ u, rowReach e.path.steps (some reader) = some u →
      ∀ r ∈ u.reach, r.overlaps w = false := by
    intro u found r hr
    have sep := (RowComparison.query_apart query (hu.trans found) hv).1 r hr q hq
    exact ov_apart_of_covers sep (ov_covers_refl _) (ov_covers_trans above over)
  exact ⟨e, he, cover.1.1.1, pre, off⟩

private def rowIndex : StepR T → Nat
  | .field i | .payload _ i | .measure i => i
  | _ => 0

private theorem indices_prefix {e : RowEntry} {xs : List (StepR T)}
    (pre : (e.path.place (Ty := T)).steps <+: xs) :
    e.path.steps.map RowStep.part <+: xs.map rowIndex := by
  obtain ⟨rest, rfl⟩ := pre
  have eq : rowIndex (T := T) ∘ RowStep.toStepR = RowStep.part := by
    funext t
    cases t <;> rfl
  change _ <+: (e.path.steps.map RowStep.toStepR ++ rest).map rowIndex
  rw [List.map_append, List.map_map, eq]
  exact List.prefix_append _ _

private theorem comparable_cut {a : Place} {p q r : Path}
    (left : p <+: r) (right : q <+: r) (apart : (a.below q).overlaps w = false) :
    w.covers (a.below p) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have bad := overlaps_of_common (below_prefix (base := a) right)
    (ov_covers_trans hit (below_prefix left))
  exact Bool.false_ne_true (apart.symm.trans bad)

/-- A row comparison already separates the writer from the reader's
static prefix. Below that prefix any returned value is allowed. A
failed walk above it observes only the shape. Auxiliary measure words
may lie beside the compared word, so retain the exact cut for them. -/
theorem observation_of_ground [DecidableEq T] {pr : Query T → Bool} {body : Body T}
    {st : Store} {act : ActId} {x y : String} {xs ts us : List (StepR T)}
    {h : Held} {reader start selected : Sel} {p : Place}
    (sel : h.sel? = some reader) (base : rootSel st act (.refParam x) = some reader)
    (seen : UnderRow.SeenFrom σ tc (RegionReads.Shaped tc) idx val ty obs xs h)
    (read : part ∈ observePath σ idx obs [] ty contents (heldRange h))
    (loc : placeOf h part.path = some z)
    (nd : .deref ∉ ts) (reached : StepsReached ts us)
    (root : rootSel st act (.refParam y) = some start)
    (now : PlacesSeen.SelectsNow tc val st start us selected) (mem : p ∈ selected.places)
    (over : p.covers w = true)
    (ground : apartGround tc pr body val st act ⟨.refParam x, xs⟩ ⟨.refParam y, ts⟩ = true) :
    PartApart w z part ∨
      ∃ e ∈ body.row, e.path.param = x ∧ (e.path.place (Ty := T)).steps <+: xs ∧
        MeasureSupportAt σ part [] contents e.path.steps ∧
        ∃ a ks, h = .ref a ks ∧ (a.below (e.path.steps.map RowStep.part)).overlaps w = false := by
  obtain ⟨e, he, param, pre, off⟩ := ground_cut base nd reached root now mem over ground
  cases h with
  | owned => cases sel
  | range b es ks =>
    cases sel
    have empty := run_cut_empty (steps := e.path.steps) (part := part) (val := val)
      (tc := tc) (idx := idx) (ty := ty) (obs := obs) seen.1 pre read loc
    obtain ⟨r, hr, below⟩ := FollowsProof.physical_held ((physical_placeOf (.range b es ks) part).trans loc)
    have sep := off (.elems b es) (by rw [empty]; rfl) r (Sel.places_reach hr)
    exact .inl (part_of_disjoint (ov_apart_of_covers sep below (ov_covers_refl _)))
  | ref a ks =>
    cases sel
    have sep := off _ (rowReach_one e.path.steps a) (a.below (e.path.steps.map RowStep.part)) List.mem_cons_self
    have seenCut : RegionReads.Seen σ tc (RegionReads.Shaped tc) idx val ty obs
        (e.path.place (Ty := T)).steps := by
      rw [List.prefix_iff_eq_take.mp pre]
      exact TypedPath.seen_take seen _
    have where_ := locate_observation (steps := e.path.steps) seenCut read
    rw [List.nil_append] at where_
    have eq : a.below part.path = z := Option.some.inj loc
    subst z
    rcases where_ with below | ⟨above', mark, _⟩ | aux
    · exact .inl (part_of_disjoint (ov_apart_of_covers sep (below_prefix below) (ov_covers_refl _)))
    · left
      rw [PartApart, mark, ite_eq_left rfl]
      cases hit : w.covers (a.below part.path) with
      | false => rfl
      | true =>
        have bad := ov_covers_trans hit (below_prefix above')
        rw [Place.overlaps, bad, Bool.or_true] at sep
        contradiction
    · exact .inr ⟨e, he, param, pre, aux, a, ks, rfl, sep⟩

/-- Compare a returned observation with a write through a different
parameter using the actual argument turn, including empty captures. -/
theorem ArgumentsMade.observation_apart {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
    {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    (K : OwnWriteApart.RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn b n o rt)
    {writer : String} {dest : Place} {d : FormalReads} {t u : R.BodyTy} {x : Sel}
    {priorStore : Store} {cap : Held} {type : (R.setting src).Ty}
    (F : letI := R.bodyTypes src
      UnderRow.FormalAt (R.setting src) (R.cells src) rt (w.callVal c.made c.g) fn.boundary o
        c.made.store c.g.act c.state { c.a1 with store := priorStore } d type t u cap x)
    (placed : letI := R.bodyTypes src
      UnderRow.Placed fn.boundary o (w.callVal c.made c.g) c.made.store c.g.act writer dest)
    (ne : writer ≠ d.parameter)
    (read : part ∈ observed c.state d (c.a1.inputs d) c.a1.entry type contents)
    (loc : placeOf cap part.path = some z) :
    PartApart dest z part ∨
      ∃ e ∈ body.row, e.path.param = d.parameter ∧ MeasureSupportAt (R.setting src) part [] contents e.path.steps ∧
        ∃ a ks, cap = .ref a ks ∧ (a.below (e.path.steps.map RowStep.part)).overlaps dest = false ∧
          (∃ ts, RegionReads.PathTyped (R.cells src) u ts ∧ (e.path.place (Ty := R.BodyTy)).steps <+: ts) ∧
          (letI := R.bodyTypes src
           ∀ y q, y ≠ d.parameter →
             UnderRow.Placed fn.boundary o (w.callVal c.made c.g) c.made.store c.g.act y q →
             q.covers (a.below (e.path.steps.map RowStep.part)) = false) := by
  letI := R.bodyTypes src
  obtain ⟨L, hL, mem⟩ := List.mem_flatten.mp (show part ∈
    (observedEach c.state d (c.a1.inputs d) c.a1.entry type contents).flatten from read)
  obtain ⟨path, hp, rfl⟩ := List.mem_map.mp hL
  rw [← F.mode] at mem
  rcases F.listed.read _ (w.callVal c.made c.g) F.read path hp with
    ⟨ranged, m, rest, rfl⟩ | ⟨flag, code, ts, listed, resolved, goes⟩
  · have run := F.mode.trans ranged
    rw [run, step_length, List.mem_singleton] at mem
    subst part
    cases cap with
    | owned | ref => cases run
    | range => cases loc
  obtain ⟨p, ⟨_, _, _, _, _, member, target, nd, reached, root, now, selected⟩, over⟩ := placed
  have ground := c.ground_at h free so K ne listed resolved member target
  obtain ⟨seen, typed⟩ := UnderRow.goes_from goes F.sel F.mode F.elem F.keyed
  rw [K.node.cells] at now
  rcases observation_of_ground F.sel F.root seen mem loc nd reached root now selected over ground with
    clear | ⟨e, he, param, pre, aux, a, ks, rfl, sep⟩
  · exact .inl clear
  have start : x = .one a := (Option.some.inj F.sel).symm
  subst x
  refine .inr ⟨e, he, param, aux, a, ks, rfl, sep, ⟨ts, typed, pre⟩, ?_⟩
  rintro y q diff ⟨p', ⟨_, _, _, _, _, member', target', nd', reached', root', now', selected'⟩, over'⟩
  have other := c.ground_at h free so K diff listed resolved member' target'
  rw [K.node.cells] at now'
  obtain ⟨f, _, _, shorter, off⟩ := ground_cut F.root nd' reached' root' now' selected' over' other
  exact comparable_cut (indices_prefix (e := e) pre) (indices_prefix (e := f) shorter)
    (off _ (rowReach_one f.path.steps a) (a.below (f.path.steps.map RowStep.part)) List.mem_cons_self)

/-- A typed call destination may descend through a slot, or it may
be a length word. Neither can reach the auxiliary layout word once
the comparison has excluded ancestors of the measured word. -/
theorem support_apart_of_window {s : Store} {rt : Root → Option T} {base : Place}
    {pre rest : Path} {i j : Nat} {t u : T}
    (addr : RowEdit.addressTy tc s rt (base.below pre) = some t)
    (elem : tc.elem t = some u) (writable : CallWritable tc rt s w)
    (path : part.path = pre ++ (j :: rest)) (slot : j ≠ Layout.slots) (len : j ≠ Layout.len)
    (sep : (base.below (pre ++ [i])).overlaps w = false) :
    PartApart w (base.below part.path) part := by
  rw [← PlacesAgree.below_twice] at sep
  rw [path, ← PlacesAgree.below_twice]
  apply part_of_disjoint
  rw [overlaps_comm]
  rcases writable with typed | ⟨c, _, _, window, has, rfl⟩
  · have off : w.covers (base.below pre) = false := by
      apply Bool.eq_false_iff.mpr
      intro above
      have hit := ov_covers_trans above (ov_covers_below (base.below pre) [i])
      rw [Place.overlaps, hit, Bool.or_true] at sep
      contradiction
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp typed
    have spare := typed_spares_support addr elem slot off found
    exact ov_apart_of_covers spare (ov_covers_refl _)
      (below_prefix (base := base.below pre) (xs := [j]) (ys := j :: rest) ⟨rest, rfl⟩)
  · exact Bool.eq_false_iff.mpr fun hit =>
      len (UnderRow.words_meet addr elem window has slot (by decide) hit).2.symm

/-- A measure reached in the returned value rules out an absent
base when the shapes above the measured word are preserved. Its
typed path rules out the primitive alternative of Comes. -/
theorem support_apart_of_shapes {R : Reader} {src : SourceProgram} {s : Store}
    {rt : Root → Option R.BodyTy} {base : Place} {t : R.BodyTy} {e : RowEntry}
    (typed : ∃ ts, RegionReads.PathTyped (R.cells src) t ts ∧ (e.path.place (Ty := R.BodyTy)).steps <+: ts)
    (support : MeasureSupportAt (R.setting src) part [] contents e.path.steps)
    (comes : TypedPath.Comes (R.cells src) rt s s base t)
    (fit : FitsBelow (R.cells src) s rt base)
    (writable : CallWritable (R.cells src) rt s w)
    (sep : (base.below (e.path.steps.map RowStep.part)).overlaps w = false)
    (shapes : ∀ q : Path, q <+: e.path.steps.map RowStep.part → q <+: part.path →
      shapeAt contents q = (ownedAt s (base.below q)).map Owned.shape) :
    PartApart w (base.below part.path) part := by
  obtain ⟨pre, i, j, rest, word, path, slot, len, _⟩ := support.paths
  rw [List.nil_append] at word
  have addr : RowEdit.addressTy (R.cells src) s rt base = some t := by
    rcases comes with addr | ⟨absent, _⟩ | primitive
    · exact addr
    · have same := shapes [] List.nil_prefix List.nil_prefix
      have present : contents.isSome = true := by
        generalize e.path.steps = steps at support
        cases support with
        | measure => rfl
        | field found _ => exact found
        | payload tag _ =>
          obtain ⟨_, rfl, _⟩ := Option.bind_eq_some_iff.mp tag
          rfl
      obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp present
      rw [shapeAt_nil, show base.below [] = base by simp [Place.below], absent] at same
      cases same
    · obtain ⟨ts, route, cut⟩ := typed
      have nonempty : ts ≠ [] := by
        rintro rfl
        have empty : e.path.steps = [] := by simpa [RowPath.place] using cut
        simp [empty] at word
      have plain : ((R.cells src).primitive t || (R.cells src).handle t) = false := by
        cases route <;> first | assumption | exact (nonempty rfl).elim
      exact (Bool.false_ne_true (plain.symm.trans primitive)).elim
  obtain ⟨_, _, window, elem⟩ := support_address (R := R) (src := src) (e := e) typed support word
    (fun q hq => shapes q (by rw [word]; exact hq.trans (List.prefix_append _ _))
      (by rw [path]; exact hq.trans (List.prefix_append _ _))) rt addr fit
  rw [word] at sep
  exact support_apart_of_window window elem writable path slot len sep

open RootsMade FormalsApart OwnWriteApart StateProof.UnderRow CallWriteApart

/-- Argument evaluation can vacate whole local bindings. Its trail
therefore needs no writes on the roots of reference parameters. -/
private theorem argument_trail {R : Reader} {src : SourceProgram} {w : Witness R}
    {m : Machine SourcePt} {g : Frame SourcePt} {fn : Fn R.BodyTy R.Clause}
    {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    {S : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {acts : List (Act (R.setting src))} {inputs out : SValuation → Prop}
    (laws : StateLaws (R.setting src)) (taken : ActsTaken (R.setting src) S acts a b inputs out)
    (existsOut : ∃ v, out v) (args : Formed.ArgumentActs acts) (wf : S.WellFormed = true)
    (formed : S.actsFormed acts = true) {made : List String} (kept : S.temporariesKept made acts = true)
    (sep : Separate S a)
    (initial : ∃ O, Trail R w src m g fn.boundary o rt S a m.store [] O) :
    (S.applyAll acts).WellFormed = true ∧ Separate (S.applyAll acts) b ∧
      ∃ O, Trail R w src m g fn.boundary o rt (S.applyAll acts) b m.store [] O := by
  induction acts generalizing S a inputs made with
  | nil =>
    cases taken
    exact ⟨wf, sep, initial⟩
  | cons act acts ih =>
    obtain ⟨_, _, head, rest⟩ := FormsProof.taken_split [act] taken
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    simp only [State.temporariesKept, Bool.and_eq_true] at kept
    have wf' := (Identities.perform_ok laws wf formed.1).2
    obtain ⟨v, hv⟩ := existsOut
    obtain ⟨u, hu, _⟩ := Identities.acts_keep laws rest wf' formed.2 v hv
    obtain ⟨_, _, _, cover, fresh, one, _⟩ := FormsProof.from_one head u hu
    obtain ⟨O, trail⟩ := initial
    obtain ⟨_, _, place⟩ := FormsProof.act_keeps one
    refine ih rest (fun x hx => args x (List.mem_cons_of_mem _ hx)) wf' formed.2 kept.2
      (act_apart laws wf formed.1 one sep) ?_
    rcases PassedLive.argument_act_cases (args act List.mem_cons_self) with ⟨r, ver, rfl⟩ | ⟨_, quiet⟩
    · have plain : S.formal? r = none := by
        have edge := kept.1.2.2
        simpa [State.edgeAct] using edge
      obtain ⟨root, p, c, into, at_, put, _⟩ := taken_write fresh rfl one
      change root = r at into
      subst root
      obtain ⟨old, p0, mem, _, hp, eq⟩ := written_root (r := r) laws wf cover formed.1 at_ rfl put
      refine ⟨_, trail.beside laws wf formed.1 place (· = p.root) ?_ ?_⟩
      · intro q ne
        obtain ⟨_, store, _⟩ := SerialJoins.put_like rfl put
        rw [store, Store.root?_setRoot_other _ _ ne]
      · intro x d q has hd hq
        show q.root ≠ p.root
        rw [eq]
        exact (sep.roots r ⟨old, mem⟩ ((Iterations.formal?_known wf r).symm.trans plain)
          p0 hp x has (by rw [← Iterations.formal?_known wf, hd]; rfl) q hq).symm
    · have same := (quiet _ _ _ _).2 one
      exact ⟨_, trail.beside laws wf formed.1 place (fun _ => False) (fun _ _ => by rw [same])
        fun _ _ _ _ _ _ h => h⟩

/-- What another root reads in the store the writes leave is apart from each of them,
unless it lies under a write of that root's own. A length looked up by counts as read. -/
theorem ArgumentsMade.observed_apart {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
    {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    (K : OwnWriteApart.RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src c.made c.earlier c.s c.g).entry c.g.readAct)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args)
    {v : SValuation} (hv : c.args v) (cov : CoversUnder (R.setting src) c.state c.a1 v) {ws : List (String × Place)}
    (good : ∀ z ∈ ws, CallWriteApart.RowWrite R w src c.made c.g fn.boundary o rt c.state c.a1 z)
    (finish : ArrivalAt (R.setting src)) (changeStore : Changed (Listed ws) c.a1.store finish.store) :
    ∀ r ver d held ty, (r, ver) ∈ c.state.roots → c.state.formal? r = some d → c.a1.capture d = some held →
      c.state.tyOf ver = some ty →
      ∀ part ∈ observed c.state d (c.a1.inputs d) c.a1.entry ty (captureContents finish.store held), ∀ z,
        placeOf held part.path = some z → (∀ y ∈ ws, y.1 = r → y.2.covers z ≠ true) →
        ∀ w ∈ ws, w.1 ≠ r → PartApart w.2 z part := by
  letI := R.bodyTypes src
  intro r ver d capRef ty mem hd cap ht part hp dest loc own z hz different
  apply Classical.byContradiction
  intro conflict
  unfold ArgumentsMade.state at hd
  have cover := cov
  have rooted := formed_roots (call_formed K.premises.accepts K.premises.reads c.at_.into c.at_.state).1
  have stands : R.Standing src c.made c.earlier c.s c.g.readAct (SPt.of c.g.point)
      (R.reading src c.made c.earlier c.s c.g) c.inputs := ⟨_, c.at_.traced, .inl rfl⟩
  obtain ⟨wf, sep, _, trail⟩ := argument_trail (w := w) (fn := fn) (o := o) (rt := rt) (m := c.made) (g := c.g)
    h.laws c.at_.taken ⟨v, hv⟩ (Kernel.WaysKept.call_operands h.reads c.at_.into)
    (K.known.states _ _ c.at_.state) (arguments_formed h c.at_.into c.at_.state)
    (PassedLive.continuation_kept h.accepts h.reads (EntryCalls.continuation_member h.accepts h.reads c.at_.into)
      c.at_.state) (standing_apart K.known stands outside c.at_.state)
    ⟨fun _ => False, .none, fun _ _ => rfl, fun _ h => (by cases h), fun _ _ _ _ _ _ h => h⟩
  obtain ⟨ty', _, _, c', x, ht', F, content, under, _⟩ := formal_at K on cover rooted mem hd (trail.at_ mem hd)
  have eq : capRef = c' := Option.some.inj (cap.symm.trans F.held)
  subst c'
  have sameTy : ty' = ty := Option.some.inj (ht'.symm.trans ht)
  subst ty'
  have physical := (physical_placeOf capRef part).trans loc
  have classify : ∀ z ∈ ws, z.1 ≠ r →
      z.2.overlaps dest = false ∨
      ∃ writer, writer ≠ d.parameter ∧
        UnderRow.Placed fn.boundary o (w.callVal c.made c.g) c.made.store c.g.act writer z.2 ∧
        CallWritable (R.cells src) rt c.made.store z.2 := by
    intro z hz different
    obtain ⟨⟨ver0, p0, mem0, _, hp0, root⟩, parts⟩ := id (good z hz)
    cases hd0 : (c.st.applyAll c.before).formal? z.1 with
    | none =>
      obtain ⟨q, hq, _⟩ := cover.2.2.2.1 (r, ver) mem
      have hq : c.a1.place r = some q := hq
      have ne := sep.roots z.1 ⟨ver0, mem0⟩ ((Iterations.formal?_known wf z.1).symm.trans hd0)
        p0 hp0 r ⟨ver, mem⟩ (by rw [← Iterations.formal?_known wf, hd]; rfl) q hq
      obtain ⟨e, he, ep⟩ := physical_root physical
      have off := ov_overlaps_of_root (x := z.2) (y := dest) (fun eq =>
        ne (root.symm.trans (eq.trans (ep.trans (under e he q hq)))))
      exact .inl off
    | some d0 =>
      have ne : d0.parameter ≠ d.parameter := by
        intro eq
        apply different
        rw [sep.named r d (by rw [← Iterations.formal?_known wf]; exact hd),
          sep.named z.1 d0 (by rw [← Iterations.formal?_known wf]; exact hd0), eq]
      exact .inr ⟨d0.parameter, ne, (parts d0 hd0).2, (good z hz).writable_at trail hd0⟩
  rcases classify z hz different with off | ⟨writer, ne, source, writable⟩
  · exact (conflict (part_of_disjoint ((overlaps_comm _ _).trans off))).elim
  rcases c.observation_apart h free so K F source ne hp loc with
    clear | ⟨e, _, _, aux, base, ks, rfl, sepWord, typed, protectedWord⟩
  · exact (conflict clear).elim
  have eq : base.below part.path = dest := Option.some.inj loc
  subst dest
  have sel : x = .one base := (Option.some.inj F.sel).symm
  subst x
  exfalso
  apply conflict
  refine support_apart_of_shapes (R := R) (src := src) (e := e) typed aux
    (F.comes base List.mem_cons_self) (F.fit base List.mem_cons_self) writable sepWord ?_
  intro q wordPre partPre
  have stable : shapeAt (captureContents finish.store (.ref base ks)) q =
      shapeAt (captureContents c.a1.store (.ref base ks)) q := by
    apply changeStore.shape_at
    rintro p here target ⟨name, listed⟩
    have eq : base.below q = p := Option.some.inj here
    subst p
    apply Bool.eq_false_iff.mpr
    intro hitParent
    have hitPart := ov_covers_trans hitParent (below_prefix partPre)
    by_cases same : name = r
    · exact own (name, target) listed same hitPart
    rcases classify (name, target) listed same with clear | ⟨_, diff, placed, _⟩
    · exact Bool.false_ne_true ((Bool.or_eq_false_iff.mp clear).1.symm.trans hitPart)
    · exact Bool.false_ne_true ((protectedWord _ _ diff placed).symm.trans
        (ov_covers_trans hitParent (below_prefix wordPre)))
  rw [stable, ← content]
  unfold shapeAt
  rw [content_placeOf c.made.store (c := .ref base ks) (x := q) (z := base.below q) rfl]

theorem ArgumentsMade.written_observations {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
    {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    (K : OwnWriteApart.RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src c.made c.earlier c.s c.g).entry c.g.readAct)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args)
    {v : SValuation} (hv : c.args v) (cov : CoversUnder (R.setting src) c.state c.a1 v) {ws : List (String × Place)}
    (good : ∀ z ∈ ws, CallWriteApart.RowWrite R w src c.made c.g fn.boundary o rt c.state c.a1 z)
    (finish : ArrivalAt (R.setting src)) (changeStore : Changed (Listed ws) c.a1.store finish.store) :
    WrittenObservations c.state c.a1 finish ws := by
  intro r ver d held ty mem hd cap ht _ _ part hp dest loc own z hz different hit
  have off := c.observed_apart h free so K outside on hv cov good finish changeStore r ver d held ty mem hd cap ht
    part hp dest loc own z hz different
  split at hit
  · exact (Bool.false_ne_true ((partApart_covers off).symm.trans hit)).elim
  · exact (hit off).elim

#print axioms ArgumentsMade.written_observations

/-- Both a physical return and a restored transfer use the argument turn for
the initial comparison. No later turn or result is needed for an empty list. -/
theorem ArgumentsMade.apart_replayed {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : RunsCovered)
    (formed : AcceptedCodeFormed) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {v : SValuation} (given : c.args v) (cov : CoversUnder (R.setting src) c.state c.a1 v)
    {a2 : ArrivalAt (R.setting src)} {finish : Store} :
    let writes := callPlaces (R.setting src) c.state c.info v c.a1.store
    ReplayedWrites writes c.a1 a2 finish →
    (writes ≠ [] → (∀ x ∈ writes, ∀ y ∈ writes, y.2.covers x.2 = true → y.1 = x.1) →
      (∀ x ∈ writes, PhysicalApart c.state a2 x.1 x.2) → lookupsKept c.state c.a1 a2 writes = true →
      StoreTyped (R.setting src) c.state a2) →
    (∀ x ∈ writes, PlaceApart c.state a2 x.1 x.2 true) ∧ lookupsKept c.state c.a1 a2 writes = true := by
  intro writes replay typed
  have rooted := CallWriteApart.formed_roots (CallWriteApart.call_formed h.accepts h.reads c.at_.into c.at_.state).1
  by_cases empty : writes = []
  · rw [empty] at replay ⊢
    exact ⟨by simp, empty_lookups h.laws cov rooted replay.same (fun p => replay.outside p (by simp))⟩
  have before := CallWriteApart.apart_at_arguments h frames reach covered formed free so c.ready c.at_ given cov
  obtain ⟨outside, on, _, _, _, _, _, _, _, _, K⟩ :=
    CallWriteApart.facts_at_arguments h frames reach covered formed free so c.ready c.at_
  have good : ∀ z ∈ writes, CallWriteApart.RowWrite R w src c.made c.g _ _ _ c.state c.a1 z := fun z hz =>
    CallWriteApart.call_row_write K outside c.at_.into c.at_.state on given cov hz
  have separate := covering_root K outside c.at_.into c.at_.state on
    (fun r => .inl (congrFun c.at_.place r)) given cov
  have changed := changed_at_return replay.outside replay.around
  obtain ⟨apart, lookups⟩ := after_reads h.laws cov rooted replay.same changed
    (fun x hx => PhysicalApart.of_place (before x hx).2)
    (c.lookup_crossings h free so K outside on given cov rooted good a2) separate
    (c.written_observations h free so K outside on given cov good a2 changed)
  have store := typed empty separate apart lookups
  exact ⟨fun x hx => (apart x hx).place store, lookups⟩

end Kernel.DescribeProof.Returns
