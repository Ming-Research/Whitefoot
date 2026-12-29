import Whitefoot.MemberKinds
import Whitefoot.ViewsProof.Covered
import Whitefoot.ViewsProof.Projection

/-!
# A step's accesses lie under what its body exhibits and its row states

Part L4 matches each access of a step with one of the accesses its node makes,
in the store before that access (`matchedNodeAccess`), and the two views'
agreement matches that one with a location a path of chapter 9's node reaches
(`OverlapAt.reached`). Each cut of that path before an unknown descendant
reaches a place over it in the same store (`contributed_covers`). The path a
body exhibits is such a cut, and so is each cut of it (`rowCover_of_views`);
the entry of the declared row that states it is one of these (`entry_states`,
`access_declared`).
-/

namespace Kernel
namespace ViewsProof

variable {T K : Type}

theorem static_known (values : List String) :
    ∀ steps : List RStep, (staticPrefix values steps).length ≤ (anchorSteps steps).length
  | [] => Nat.le_refl _
  | s :: rest => by
    have ih := static_known values rest
    unfold anchorSteps at ih ⊢
    unfold staticPrefix
    rw [List.takeWhile_cons]
    split
    · rename_i keep
      rw [(Bool.and_eq_true_iff.mp keep).1]
      exact Nat.succ_le_succ ih
    · exact Nat.zero_le _

variable [DecidableEq T] [TypeSys T] [ContractReads K]

omit [DecidableEq T] [TypeSys T] in
theorem fold_first {ok : AState T → Ev T → Bool} {next : AState T → Ev T → AState T} :
    ∀ (evs : List (Ev T)) (start : Bool) (st : AState T),
    (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && ok acc.2 e, next acc.2 e)) (start, st)).1 = true →
      start = true
  | [], _, _, h => h
  | e :: evs, start, st, h =>
    (Bool.and_eq_true_iff.mp (fold_first evs (start && ok st e) (next st e) h)).1

/-! ## One access -/

omit [TypeSys T] in
/-- Keep the location matched by the row together with the cuts of
the very same path, even if several alternatives have one anchor. -/
theorem contributed_location {P : Type} [PointReading P] {tc : TypeCells T} {r : Realization T P}
    {fn : String} {i : Nat} (cells : (r.states fn i).tc = tc)
    {contributed : List PathAccess} {write total : Bool} {l : Loc T}
    (same : (r.states fn i).sameAccess contributed write total l = true)
    (steps : ∀ y ∈ contributed, ∀ x, y.path.root = .refParam x →
      (r.states fn i).stepwise y.path = true)
    {m : Machine P} {now : Store} {fr : Frame P} {q : Place}
    (selects : concretizesB tc (r.val m fr) (formationStore m.store now fr.readAct l.known.root) fr.readAct l q = true)
    (stored : write = true →
      l.stored tc (r.val m fr) (formationStore m.store now fr.readAct l.known.root) fr.readAct q = true)
    (passed : PassedIn (r.states fn i).openedNames now fr.readAct q) :
    ∃ y ∈ contributed, (write = true → y.write = true) ∧ ∃ x, y.path.root = .refParam x ∧
      l ∈ (r.states fn i).reached write y.path ∧
      ∀ n ≤ (anchorSteps y.path.steps).length, ∃ z ∈ r.reachedAt m now fr fn i write
        { y.path with steps := y.path.steps.take n }, z.covers q = true := by
  unfold OverlapAt.sameAccess at same
  obtain ⟨resolved, same⟩ := Bool.and_eq_true_iff.mp same
  have resolved : l.known.hasDeref = false := (Bool.not_eq_true' _).mp resolved
  have known : l.root = l.known.root := by cases l <;> rfl
  obtain ⟨x, root⟩ := passedLocation resolved selects (fun x state => by
    rw [known, state] at same
    exact List.contains_iff_mem.mp same) passed
  have root : l.root = .refParam x := known.trans root
  rw [root] at same
  obtain ⟨y, hy, says⟩ := List.any_eq_true.mp same
  obtain ⟨says, _⟩ := Bool.and_eq_true_iff.mp says
  obtain ⟨says, member⟩ := Bool.and_eq_true_iff.mp says
  obtain ⟨written, yroot⟩ := Bool.and_eq_true_iff.mp says
  have yroot : y.path.root = .refParam x := beq_iff_eq.mp yroot
  have member := List.contains_iff_mem.mp member
  refine ⟨y, hy, fun isWrite => by simpa [isWrite] using written, x, yroot, member, fun n len => ?_⟩
  cases res : (r.states fn i).resolve y.path with
  | none =>
    simp [OverlapAt.reached, res] at member
  | some w =>
    have member : l ∈ w :: (if write then [] else w.positionReads (r.states fn i).tc) := by
      unfold OverlapAt.reached at member
      rw [res] at member
      exact member
    have cut := (stepwise_at (steps y hy x yroot) res).2.2 n len
    have reaches : (r.states fn i).reached write { y.path with steps := y.path.steps.take n } =
        .path (w.known.take n) :: (if write then [] else
          (Loc.path (w.known.take n)).positionReads (r.states fn i).tc) := by
      simp only [OverlapAt.reached, cut]
    have selected : ∀ p : RPlace T, Loc.path p ∈ (r.states fn i).reached write
          { y.path with steps := y.path.steps.take n } →
        ∀ z ∈ ((concretize tc (r.val m fr) (formationStore m.store now fr.readAct p.root) fr.readAct p).map
            (Sel.accessed write)).getD [],
          z ∈ r.reachedAt m now fr fn i write { y.path with steps := y.path.steps.take n } := by
      intro p hp z hz
      refine List.mem_flatMap.mpr ⟨.path p, hp, ?_⟩
      show z ∈ ((concretize (r.states fn i).tc (r.val m fr)
        (formationStore m.store now fr.readAct p.root) fr.readAct p).map (Sel.accessed write)).getD []
      rw [cells]
      exact hz
    -- the cut is one of the location's own cuts
    have above : (∃ i, w.known.take n = l.known.take i) →
        ∃ z ∈ r.reachedAt m now fr fn i write { y.path with steps := y.path.steps.take n },
          z.covers q = true := by
      rintro ⟨i, eq⟩
      obtain ⟨z, hz, covers⟩ := accessedPrefix resolved selects stored i
      refine ⟨z, selected (w.known.take n) (by rw [reaches]; exact List.mem_cons_self) z ?_, covers⟩
      rw [eq]
      exact hz
    rcases List.mem_cons.mp member with isWhole | word
    · exact above ⟨n, by rw [isWhole]⟩
    · cases write with
      | true => simp at word
      | false =>
        have word : l ∈ w.positionReads (r.states fn i).tc := by simpa using word
        rcases reads_cut word n with cut | ⟨p, rfl, inside⟩
        · exact above cut
        · refine ⟨q, selected p ?_ q (accessed_of_places false (List.contains_iff_mem.mp selects)), ov_covers_refl _⟩
          rw [reaches]
          exact List.mem_cons_of_mem _ (by simpa using inside)

/-- Where a location of chapter 7's that chapter 9's node contributes selects a
place the activation was passed, some contributed path has the place under one that
each cut of the path reaches in the same store. -/
theorem contributed_covers {P : Type} [PointReading P] {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {prog : Prog T K} {r : Realization T P} {vm : ViewMap} (va : ViewsAgree tc pr bodies prog r.states vm) {k j : Nat}
    {contributed : List PathAccess} {write total : Bool} {l : Loc T}
    (same : (r.states (vm.name k) (vm.node k j)).sameAccess contributed write total l = true)
    (steps : ∀ y ∈ contributed, ∀ x, y.path.root = .refParam x →
      (r.states (vm.name k) (vm.node k j)).stepwise y.path = true)
    {m : Machine P} {now : Store} {fr : Frame P} {q : Place}
    (selects : concretizesB tc (r.val m fr) (formationStore m.store now fr.readAct l.known.root) fr.readAct l q = true)
    (stored : write = true →
      l.stored tc (r.val m fr) (formationStore m.store now fr.readAct l.known.root) fr.readAct q = true)
    (passed : PassedIn (r.states (vm.name k) (vm.node k j)).openedNames now fr.readAct q) :
    ∃ y ∈ contributed, (write = true → y.write = true) ∧ ∃ x, y.path.root = .refParam x ∧
      ∀ n ≤ (anchorSteps y.path.steps).length, ∃ z ∈ r.reachedAt m now fr (vm.name k) (vm.node k j) write
        { y.path with steps := y.path.steps.take n }, z.covers q = true := by
  obtain ⟨y, hy, mode, x, root, _, cuts⟩ :=
    contributed_location (r := r) (va.cells k j) same steps (m := m) (fr := fr) selects stored passed
  exact ⟨y, hy, mode, x, root, cuts⟩

variable {C P : Type} [Code C P] [PointReading P]

omit [TypeSys T] in
/-- An access that is one a node contributes is one also where a storage's `len`
reaches its `cap` whatever the storage. -/
theorem sameAccess_total {o : OverlapAt T} {contributed : List PathAccess} {write total : Bool} {l : Loc T}
    (h : o.sameAccess contributed write total l = true) : o.sameAccess contributed write true l = true := by
  unfold OverlapAt.sameAccess at h ⊢
  obtain ⟨resolved, h⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨resolved, ?_⟩
  cases root : l.root with
  | refParam x =>
    rw [root] at h
    dsimp only at h
    obtain ⟨a, ha, says⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨a, ha, Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp says).1, rfl⟩⟩
  | state x =>
    rw [root] at h
    exact h
  | constant c => rfl
  | binding x => rfl

omit [TypeSys T] [ContractReads K] in
/-- What chapter 9's view gives of an event of a node: each location it is
judged at is contributed, and each contributed path of a reference parameter
resolves step by step. -/
theorem event_contributed {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
    {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap} {k j : Nat} {b : Body T} {f : Fn T K}
    {v : BodyView T} (hf : prog.fn? (vm.name k) = some f) (hv : f.body = some v) {st : AState T} {e : Ev T}
    (h : accessesAt prog states vm k (ctxAt tc (pr k) b j) st e = true) :
    (∀ a ∈ evAccesses oneRead (ctxAt tc (pr k) b j) st 0 e ++ e.guardAccesses oneRead (ctxAt tc (pr k) b j) st,
      ∀ l ∈ a.locs, (states (vm.name k) (vm.node k j)).sameAccess (nodeContributes prog v (vm.node k j))
        (a.kind != .read) true l = true) ∧
      ∀ y ∈ nodeContributes prog v (vm.node k j), ∀ x, y.path.root = .refParam x →
        (states (vm.name k) (vm.node k j)).stepwise y.path = true := by
  have view : viewAt prog states vm k (ctxAt tc (pr k) b j).node =
      some (f, v, vm.node k j, states (vm.name k) (vm.node k j)) := by
    unfold viewAt
    rw [hf, Option.bind_some, hv]
    rfl
  unfold accessesAt at h
  rw [view] at h
  obtain ⟨both, _⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨all, steps⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨all, _⟩ := Bool.and_eq_true_iff.mp all
  refine ⟨fun a ha l hl => sameAccess_total (List.all_eq_true.mp (List.all_eq_true.mp all a ha) l hl), fun y hy x root => ?_⟩
  have each := List.all_eq_true.mp steps y hy
  rw [root] at each
  exact each

/-- Each access of a step at a place the activation was passed lies, in the store it
is made in, under a place each cut of some path the node contributes reaches,
a write under a written path. -/
theorem access_covered {R : Realized C P T} {prog : Prog T K} {r : Realization T P} {vm : ViewMap}
    (va : ViewsAgree R.tc R.pr R.prog prog r.states vm) (runs : RunsAgree vm R.nodeOf r R.val)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) {m : Machine P} {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {v : BodyView T} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (run : OrderedFrame R.code R.env m s st fr)
    (site : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f) (hv : f.body = some v)
    (result : execRow st.reach (Code.rowAt R.code fr.point fr.act) m.store [] = .ok store evs ctl) {n : Nat}
    {a : Access} {now : Store} (at_ : (RowEvent.accesses evs)[n]? = some a)
    (before : rowStoreBefore R.code m st fr n = some now)
    (passed : PassedIn (r.states fn i).openedNames now fr.readAct a.place) :
    i < v.nodes.length ∧ ∃ y ∈ nodeContributes prog v i, (a.writes = true → y.write = true) ∧
      ∃ x, y.path.root = .refParam x ∧ ∀ n ≤ (anchorSteps y.path.steps).length,
        ∃ q ∈ r.reachedAt m now fr fn i a.writes { y.path with steps := y.path.steps.take n },
          q.covers a.place = true := by
  have cl := clauses va.program
  obtain ⟨k, j, point⟩ := runs.2.1 fr.point fn i site
  have named := runs.1 fr.point k j point
  rw [site] at named
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj named)
  obtain ⟨_, _, _, ⟨_, saw⟩, step⟩ := real.running run point
  rw [result] at saw
  obtain ⟨_, _, rfl⟩ := seenResult_ok saw
  obtain ⟨c, st0, node, at', acts, _⟩ := stepRealizes_ok step
  have rows : rowsCover R.tc R.pr R.prog = true := real.2.2.2.2.2.1
  unfold stepActs at acts
  simp only [Bool.and_eq_true] at acts
  have off : a.atWord = false := Access.off_word fun o word => by
    rcases passed with ⟨_, _, root, _⟩ | ⟨_, root, _⟩ <;> rw [word] at root <;> cases root
  obtain ⟨w, hw, kind, l, hl, _, now', before', selects, stored⟩ := matchedNodeAccess at' rows acts.1.2 at_ off
  obtain rfl := Option.some.inj (before.symm.trans before')
  obtain ⟨b, hb, state, hn, same⟩ := nodeAt?_some at'
  have cells : c.tc = R.tc := by rw [same]
  rw [cells] at selects stored
  have view : viewAt prog r.states vm k j =
      some (f, v, vm.node k j, r.states (vm.name k) (vm.node k j)) := by
    unfold viewAt
    rw [hf, Option.bind_some, hv]
    rfl
  have node' := node_at va hb hn view
  -- The access is one the node contributes: one of the list the source gives,
  -- which holds one read of each key's bytes.
  have matched := nodeAccesses_all (kw := oneRead) (q := fun a => a.locs.all
      ((r.states (vm.name k) (vm.node k j)).sameAccess (nodeContributes prog v (vm.node k j)) (a.kind != .read) true))
    (fun _ => rfl) at' cl.accesses (by
      intro s e h
      rw [same] at h ⊢
      refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun l hl => ?_
      exact (event_contributed (tc := R.tc) (pr := R.pr) (b := b) (j := j) hf hv h).1 a (List.mem_append_left _ ha) l hl)
  obtain ⟨u, hu, ukind, ulocs, _⟩ := nodeAccesses_listed c st0 node.evs w hw
  have mine := List.all_eq_true.mp (List.all_eq_true.mp matched u hu) l (by rw [ulocs]; exact hl)
  have kinds : (u.kind != .read) = a.writes := by
    unfold Access.writes
    rw [ukind, kind]
  rw [kinds] at mine
  -- Its path resolves step by step.
  have some' : ∃ e es, node.evs = e :: es := by
    cases h : node.evs with
    | nil => rw [h] at hw; cases hw
    | cons e es => exact ⟨e, es, rfl⟩
  obtain ⟨e, es, evs'⟩ := some'
  have fold := evsAll_iff.mp cl.accesses k b j node st0 hb hn (by rw [state]; rfl)
  rw [evs', List.foldl_cons] at fold
  have first := (Bool.and_eq_true_iff.mp (fold_first
    (ok := accessesAt prog r.states vm k (ctxAt R.tc (R.pr k) b j))
    (next := fun st e => (evStep (ctxAt R.tc (R.pr k) b j) st e).1) es _ _ fold)).2
  exact ⟨node'.bound, contributed_covers va mine (event_contributed hf hv first).2
    (by rw [runs.2.2 m fr]; exact selects) (by rw [runs.2.2 m fr]; exact stored) passed⟩

/-! ## The row -/

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Each cut exhibited by EFF-2 is the corresponding cut of the
contribution with its positions spelled as entry names. -/
theorem exhibited_cut {prog : Prog T K} {self : Boundary T K} {v : BodyView T} {n : Nat} (bound : n < v.nodes.length)
    {y : PathAccess} (hy : y ∈ nodeContributes prog v n) {x : String} (root : y.path.root = .refParam x) :
    ∃ e ∈ exhibited prog self v, e.write = y.write ∧ ∀ k ≤ e.path.steps.length,
      k ≤ (anchorSteps y.path.steps).length ∧
        (⟨e.path.root, e.path.steps.take k⟩ : CodePath) = ⟨y.path.root, (v.rowSteps n y).take k⟩ := by
  have cut := List.prefix_iff_eq_take.mp (staticPrefix_prefix self.valueParams (v.rowSteps n y))
  have known := static_known self.valueParams (v.rowSteps n y)
  rw [row_anchor] at known
  refine ⟨{ y with path := { root := .refParam x, steps := staticPrefix self.valueParams (v.rowSteps n y) } },
    contributes_exhibited bound hy (by simp only [project, BodyView.rowAccess, root]), rfl, fun k len => ⟨Nat.le_trans len known, ?_⟩⟩
  have len' : k ≤ (staticPrefix self.valueParams (v.rowSteps n y)).length := len
  have steps : (staticPrefix self.valueParams (v.rowSteps n y)).take k = (v.rowSteps n y).take k := by
    rw [cut, List.take_take, Nat.min_eq_left len']
  simp only [steps, root]

/-- One half of `RowCoverHyp` at a machine reached without taking a site. -/
theorem rowKind_of_views (write : Bool) {R : Realized C P T} {prog : Prog T K} {r : Realization T P} {vm : ViewMap}
    (va : ViewsAgree R.tc R.pr R.prog prog r.states vm) (runs : RunsAgree vm R.nodeOf r R.val)
    (projection : write = false → ProjectionAgrees prog r)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    ∀ m, NoneTaken m → RowKindCoveredAt write R.code R.env prog r m := by
  intro m none_ s st fr fn i f v store evs ctl run site hf hv result n a now at_ before kind passed
  obtain ⟨bound, y, hy, written, x, root, covers⟩ :=
    access_covered va runs real ⟨run, none_⟩ site hf hv result at_ before passed
  rw [kind] at written covers
  obtain ⟨e, member, same, cuts⟩ := exhibited_cut (self := f.boundary) bound hy root
  refine ⟨e, member, fun isWrite => same.trans (written isWrite), fun n len => ?_⟩
  obtain ⟨anchored, path⟩ := cuts n len
  rw [path]
  obtain ⟨z, hz, over⟩ := covers n anchored
  cases write with
  | true =>
    rw [BodyView.rowSteps, ite_eq_left (written rfl)]
    exact ⟨z, hz, over⟩
  | false =>
    have matchCut := projection rfl fn f v i hf hv m fr site y hy x root n anchored
    exact ⟨z, matchCut.atNode hz, over⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- EFF-2: an access a body exhibits lies under an entry of its declared row: a
write under a `writes` entry, whose path is a cut of the access's. -/
theorem entry_states {prog : Prog T K} {self : Boundary T K} {v : BodyView T} (eff2 : eff2Check prog self v = none)
    {e : PathAccess} (member : e ∈ exhibited prog self v) :
    ∃ w ∈ self.row, (e.write = true → w.cat = .writes) ∧ w.steps.length ≤ e.path.steps.length ∧
      (⟨e.path.root, e.path.steps.take w.steps.length⟩ : CodePath) = ⟨.refParam w.root, w.steps⟩ := by
  have stated : self.row.any (·.states e) = true := by
    unfold eff2Check at eff2
    dsimp only at eff2
    split at eff2
    · cases eff2
    · rename_i none
      have := List.find?_eq_none.mp none _ member
      simpa using this
  obtain ⟨w, hw, states⟩ := List.any_eq_true.mp stated
  unfold Entry.states at states
  simp only [Bool.and_eq_true] at states
  obtain ⟨⟨root, pre⟩, cat⟩ := states
  have root : e.path.root = .refParam w.root := beq_iff_eq.mp root
  have pre : w.steps <+: e.path.steps := List.isPrefixOf_iff_prefix.mp pre
  refine ⟨w, hw, fun isWrite => ?_, pre.length_le, ?_⟩
  · rw [isWrite, Bool.not_true, Bool.or_false] at cat
    exact beq_iff_eq.mp cat
  · rw [← List.prefix_iff_eq_take.mp pre, root]

/-- Both halves of the effect cover up to the first taken launch. -/
theorem rowCover_of_views {R : Realized C P T} {prog : Prog T K} {r : Realization T P} {vm : ViewMap}
    (va : ViewsAgree R.tc R.pr R.prog prog r.states vm) (runs : RunsAgree vm R.nodeOf r R.val)
    (projection : ProjectionAgrees prog r)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) (m : Machine P) (none_ : NoneTaken m) :
    RowKindCoveredAt true R.code R.env prog r m ∧ RowKindCoveredAt false R.code R.env prog r m :=
  ⟨rowKind_of_views true va runs (fun h => nomatch h) real m none_,
    rowKind_of_views false va runs (fun _ => projection) real m none_⟩

/-- EFF-2: what each cut of a path a body exhibits says, an entry of an accepted
function's declared row says, a `writes` entry of a written path. -/
theorem entry_of_cuts {prog : Prog T K} {states : String → Nat → OverlapAt T}
    (accepts : Accepted prog states) {fn : String} {f : Fn T K} {v : BodyView T} (hf : prog.fn? fn = some f)
    (hv : f.body = some v) {e : PathAccess} (member : e ∈ exhibited prog f.boundary v) {holds : CodePath → Prop}
    (cuts : ∀ n ≤ e.path.steps.length, holds { e.path with steps := e.path.steps.take n }) :
    ∃ w ∈ f.boundary.row, (e.write = true → w.cat = .writes) ∧ holds ⟨.refParam w.root, w.steps⟩ := by
  obtain ⟨w, hw, cat, len, path⟩ := entry_states (accepted_function accepts (List.mem_of_find?_eq_some hf) hv).2.2 member
  refine ⟨w, hw, cat, ?_⟩
  rw [← path]
  exact cuts w.steps.length len

/-- EFF-2 and HOST-3: given the effect cover, each access the row of a running
frame of an accepted program makes at a place its activation was passed lies, in
the store it is made in, under a place an entry of the function's declared row
reaches, a write under one of a `writes` entry. -/
theorem access_declared {c : C} {env : Env} {prog : Prog T K} {r : Realization T P}
    (accepts : Accepted prog r.states) (cover : RowCoverHyp c env prog r)
    {m : Machine P} {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K}
    {v : BodyView T} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (run : RunningFrame c env m s st fr) (site : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (hv : f.body = some v)
    (result : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl) :
    ∀ (n : Nat) (a : Access) (now : Store), (RowEvent.accesses evs)[n]? = some a →
      rowStoreBefore c m st fr n = some now → PassedIn (r.states fn i).openedNames now fr.readAct a.place →
      ∃ e ∈ f.boundary.row, (a.writes = true → e.cat = .writes) ∧
        ∃ q ∈ r.reachedAt m now fr fn i a.writes ⟨.refParam e.root, e.steps⟩, q.covers a.place = true := by
  intro n a now at_ before passed
  have half : RowKindCovered a.writes c env prog r := by
    cases a.writes with
    | true => exact cover.1
    | false => exact cover.2
  obtain ⟨e, member, written, covers⟩ :=
    half m s st fr fn i f v store evs ctl run site hf hv result n a now at_ before rfl passed
  obtain ⟨w, hw, cat, states⟩ := entry_of_cuts accepts hf hv member
    (holds := fun p => ∃ q ∈ r.reachedAt m now fr fn i a.writes p, q.covers a.place = true) covers
  exact ⟨w, hw, fun isWrite => cat (written isWrite), states⟩

end ViewsProof
end Kernel
