module

public import Whitefoot.CallProof.NodeEnds
public import Whitefoot.CallStatements
public import Whitefoot.ViewsProof.Written
public import Whitefoot.WrittenPaths

/-!
# Rows compose

`writtenBackCovered` proves the effect cover of the places a call's control
writes after its row: such a place is one of a path the calling node
contributes (`DestinationsRealized`), a location with no measure selects it in
storage a write may reach (`written_stored`), and so each cut of the path
names a place over it (`written_cuts`). `callRowComposes` puts these places, and
the accesses of the row, under the caller's declared row: the entry that states
an exhibited path is one of its cuts (`entry_states`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

theorem zip_of_mem {α β : Type} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length → ∀ {x : α}, x ∈ xs →
    ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, _, h => nomatch h
  | _ :: _, [], len, _, _ => by simp at len
  | _ :: _, y :: _, len, _, h => by
    rcases List.mem_cons.mp h with here | rest
    · exact ⟨y, by rw [here]; exact List.mem_cons_self⟩
    · obtain ⟨z, hz⟩ := zip_of_mem (Nat.succ.inj len) rest
      exact ⟨z, List.mem_cons_of_mem _ hz⟩

theorem places_eq (o : Option Sel) : (o.map Sel.places).getD [] = ovPlaces o := by
  cases o <;> rfl

/-- An activation is not passed its own bindings. -/
theorem binding_kept {binders : List String} {s : Store} {act : ActId} {x : String} :
    ¬ PassedIn binders s act (Place.binding act x) := by
  rintro (⟨a, name, eq, ne⟩ | ⟨o, eq, _⟩)
  · have eq : Root.binding act x = .binding a name := eq
    cases eq
    exact ne rfl
  · have eq : Root.binding act x = .state o := eq
    cases eq

variable {T K C P : Type}

theorem inStorage_steps {ss : List (StepR T)} (h : ss.all StepR.inStorage = true) :
    ss.any StepR.isMeasure = false ∧ ss.any StepR.isContent = false ∧ ∀ s ∈ ss, s ≠ .deref := by
  have each := List.all_eq_true.mp h
  refine ⟨Bool.eq_false_iff.mpr fun crosses => ?_, Bool.eq_false_iff.mpr fun crosses => ?_, fun s hs e => ?_⟩
  · obtain ⟨s, hs, measure⟩ := List.any_eq_true.mp crosses
    have ok := each s hs
    cases s <;> first
      | exact Bool.noConfusion (show false = true from measure)
      | exact Bool.noConfusion (show false = true from ok)
  · obtain ⟨s, hs, content⟩ := List.any_eq_true.mp crosses
    have ok := each s hs
    cases s <;> first
      | exact Bool.noConfusion (show false = true from content)
      | exact Bool.noConfusion (show false = true from ok)
  · have ok := each s hs
    rw [e] at ok
    exact Bool.noConfusion (show false = true from ok)

/-! ## A written location -/

section Location
variable [DecidableEq T] {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
  {targets : Nat × String → Option Sel}

/-- A place a written location names is one the location selects, in storage a
write may reach. -/
theorem written_stored {l : Loc T} {d : Place} (only : l.storageOnly = true)
    (held : l.targetStored tc val st act targets = true)
    (named : d ∈ ((l.select tc val st act targets).map Sel.places).getD []) :
    l.stored tc val st act d = true ∧ concretizesB tc val st act l d = true := by
  cases l with
  | path p =>
    have only : p.steps.all StepR.inStorage = true := only
    refine ⟨Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨d, named, ov_covers_refl d⟩, ?_⟩,
      List.contains_iff_mem.mpr named⟩
    obtain ⟨nm, nc, _⟩ := inStorage_steps only
    exact (Bool.not_eq_true' _).mpr (leavesStorage_plain _ nm nc)
  | cover a t suffix measured =>
    have only : (!measured.measure && !measured.content && (a.steps ++ suffix).all StepR.inStorage) = true := only
    have steps := (Bool.and_eq_true_iff.mp only).2
    rw [List.all_append] at steps
    obtain ⟨noMeasure, noContent, noDeref⟩ := inStorage_steps (Bool.and_eq_true_iff.mp steps).2
    have below : d ∈ ovPlaces (suffix.foldl (ovStep tc val st) (targets t)) := by
      rw [← places_eq]
      exact named
    obtain ⟨y, hy, covers⟩ := ov_fold_stored suffix noDeref (targets t) (leavesStorage_plain _ noMeasure noContent) d below
    have held : (((targets t).map Sel.places).getD []).all
      ((Loc.cover a t suffix measured).stored tc val st act) = true := held
    have here := List.all_eq_true.mp held y (by rw [places_eq]; exact hy)
    obtain ⟨under, plain⟩ := Bool.and_eq_true_iff.mp here
    obtain ⟨z, hz, hzy⟩ := List.any_eq_true.mp under
    have over := ov_covers_trans hzy covers
    refine ⟨Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨z, hz, over⟩, plain⟩, ?_⟩
    have hz : z ∈ ((concretize tc val st act a).map Sel.places).getD [] := hz
    show (concretize tc val st act a).any (fun x => x.holds d || x.reach.any (Place.enters st · d)) = true
    cases selected : concretize tc val st act a with
    | none =>
      rw [selected] at hz
      cases hz
    | some x =>
      rw [selected] at hz
      exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨z, hz, over⟩))))

/-- Such a location, of a place the activation was passed, is rooted at a
reference parameter. -/
theorem written_param {l : Loc T} {d : Place} {binders : List String} (resolved : l.known.hasDeref = false)
    (selects : concretizesB tc val st act l d = true) (opened : ∀ x, l.known.root = .state x → x ∈ binders)
    (passed : PassedIn binders st act d) : ∃ x, l.known.root = .refParam x := by
  refine Classical.byContradiction fun none => none ?_
  have same : formationStore st st act l.known.root = st := by
    cases root : l.known.root with
    | refParam x => exact absurd ⟨x, root⟩ none
    | _ => rfl
  exact passedLocation (entry := st) (now := st) resolved (by rw [same]; exact selects) opened passed

/-- Each cut of a path that resolves step by step, before an unknown
descendant, names a place over one the path is written at. -/
theorem written_cuts {o : OverlapAt T} {a : CodePath} {l : Loc T} {d : Place} (steps : o.stepwise a = true)
    (res : o.resolve a = some l) (stored : l.stored o.tc val st act d = true)
    (selects : concretizesB o.tc val st act l d = true) (nf : d.root.isFrozen = false) :
    ∀ n ≤ (anchorSteps a.steps).length,
      ∃ q ∈ o.places val st act targets { a with steps := a.steps.take n }, q.covers d = true := by
  intro n len
  obtain ⟨_, resolved, cuts⟩ := ViewsProof.stepwise_at steps res
  obtain ⟨z, hz, covers⟩ := accessedPrefix (write := true) resolved selects (fun _ => stored) nf n
  refine ⟨z, ?_, covers⟩
  unfold OverlapAt.places OverlapAt.selected
  rw [cuts n len]
  exact hz

end Location

/-! ## The control of a call -/

variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]

omit [TypeSys T] [ContractReads K] [Code C P] in
/-- A place a call's control writes, passed to the calling activation, is a
place of a path the node contributes as written, one of `controlWritten`. -/
theorem written_named [PointReading P] {prog : Prog T K} {r : Realization T P} {m : Machine P} {fr : Frame P} {fn : String}
    {i : Nat} {b : BodyView T} {ctl : Control P} {site : CallSite} {x : Nat} {callee : Fn T K}
    (node : b.node i = .call site x) (found : prog.fn? site.callee = some callee)
    (ends : (callee.host = true ∧ hostCallEnds callee ctl) ∨
      (callee.host = false ∧ sourceCallEnds r callee site ctl))
    (real : CallControlRealized prog (r.placesAt m fr fn i) fr.readAct (.call site x) (b.contributes i) ctl)
    {binders : List String} {d : Place} (hd : d ∈ ctl.callWrites) (passed : PassedIn binders m.store fr.readAct d) :
    ∃ y ∈ nodeContributes prog b i, y.write = true ∧ y.path ∈ controlWritten prog b i ∧
      d ∈ r.placesAt m fr fn i y.path := by
  have own : ∀ ds, ResultsTo (r.placesAt m fr fn i) fr.readAct (b.contributes i) ds → d ∈ ds →
      ∃ y ∈ nodeContributes prog b i, y.write = true ∧ y.path ∈ controlWritten prog b i ∧
        d ∈ r.placesAt m fr fn i y.path := by
    intro ds goes hd
    unfold ResultsTo at goes
    dsimp only at goes
    split at goes
    · obtain ⟨z, eq⟩ := goes d hd
      rw [eq] at passed
      exact (binding_kept passed).elim
    · obtain ⟨len, each⟩ := goes
      obtain ⟨t, both⟩ := zip_of_mem len hd
      have target := (List.of_mem_zip both).2
      obtain ⟨ht, write⟩ := List.mem_filter.mp target
      refine ⟨t, ?_, write, ?_, each _ both⟩
      · unfold nodeContributes
        exact List.mem_append_left _ ht
      · unfold controlWritten
        rw [node]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t, target, rfl⟩)
  cases ctl with
  | call e args dests resume =>
    have real : ResultsTo (r.placesAt m fr fn i) fr.readAct (b.contributes i) dests ∧ _ := real
    exact own dests real.1 hd
  | start e args dest next walk =>
    have real : ResultsTo (r.placesAt m fr fn i) fr.readAct (b.contributes i) dest.toList ∧ _ := real
    exact own dest.toList real.1 hd
  | host name args waits dest writes next =>
    have real : ResultsTo (r.placesAt m fr fn i) fr.readAct (b.contributes i) [dest] ∧
      ∀ g, prog.fn? site.callee = some g →
        writes = hostWritePlaces (r.placesAt m fr fn i) ((g.boundary.substRow site.args).map (·.access)) := real
    rcases List.mem_cons.mp hd with here | there
    · exact own [dest] real.1 (List.mem_singleton.mpr here)
    · have host : callee.host = true := by
        rcases ends with ⟨h, _⟩ | ⟨_, _, _, _, ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩⟩
        · exact h
        · cases eq
        · cases eq
      rw [real.2 callee found] at there
      unfold hostWritePlaces at there
      obtain ⟨y, hy, named⟩ := List.mem_flatMap.mp there
      obtain ⟨effect, write⟩ := List.mem_filter.mp hy
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp effect
      have boundary : boundaryOf prog site.callee = some callee.boundary := by
        unfold boundaryOf
        rw [found]
        rfl
      refine ⟨y, ?_, write, ?_, named⟩
      · unfold nodeContributes
        rw [node]
        dsimp only
        rw [boundary]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨z, List.mem_append_left _ hz, eq⟩)
      · unfold controlWritten
        rw [node]
        dsimp only
        rw [found]
        dsimp only
        rw [ite_eq_left host]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
  | _ => cases hd

/-- A control with a destination or a host write came from a call node.
Identifying the node does not require the destination to be passed in. -/
theorem node_of_control_write {c : C} {prog : Prog T K} {r : Realization T P}
    (accepts : Accepted prog r.states) (nodesReal : CallNodesRealized c prog r)
    {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    {reach : StrandReach} {before store : Store} {evs : List RowEvent} {ctl : Control P}
    (site : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (result : execRow reach (Code.rowAt c fr.point fr.act) before [] = .ok store evs ctl) {d : Place}
    (hd : d ∈ ctl.callWrites) :
    ∃ site' x callee, b.node i = .call site' x ∧ prog.fn? site'.callee = some callee ∧
      ((callee.host = true ∧ hostCallEnds callee ctl) ∨
        (callee.host = false ∧ sourceCallEnds r callee site' ctl)) := by
  obtain ⟨_, nodes⟩ := accepted_body accepts hf hb
  have realized := nodesReal fr.point fr.act fn i f b site hf hb
  have ni : i ≠ b.normalExit := by
    intro e
    unfold NodeRealized at realized
    simp only [ite_eq_left e] at realized
    rw [realized] at result
    have result : (RowResult.stuck whyNormalExit : RowResult P) = .ok store evs ctl := result
    cases result
  have ends := (node_ends realized ni fun mode t node => by
    have ok := nodes i
    rw [node] at ok
    exact forwards_one ok).exec result
  rcases ends with call | ⟨_, _, _, _, _, _, tail, _⟩ | ⟨_, ret, _⟩ | ⟨owned, _⟩
  · exact call
  · rw [tail] at hd
    cases hd
  · rw [ret] at hd
    cases hd
  · cases ctl with
    | call => exact False.elim owned
    | start => exact False.elim owned
    | host => exact False.elim owned
    | _ => cases hd

omit [DecidableEq T] [TypeSys T] in
private theorem call_node_bound {b : BodyView T} {i x : Nat} {site' : CallSite}
    (node : b.node i = .call site' x) : i < b.nodes.length := by
  rcases Nat.lt_or_ge i b.nodes.length with lt | ge
  · exact lt
  · unfold BodyView.node at node
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ge] at node
    have node : NodeView.other = .call site' x := node
    cases node

omit [TypeSys T] [ContractReads K] in
/-- Retain the location of a specified written path. A caller that
already knows its parameter need not recover one from PassedIn. -/
theorem written_location [PointReading P] {c : C} {env : Env} {prog : Prog T K} {r : Realization T P} {m : Machine P}
    (paths : writtenPathsResolve prog r.states = true) (targets : CoverTargetsStoredAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (run : RunningFrame c env m s st fr) (site : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (hb : f.body = some b) (bound : i < b.nodes.length)
    {a : CodePath} {d : Place} (path : a ∈ controlWritten prog b i)
    (named : d ∈ r.placesAt m fr fn i a) :
    ∃ l, (r.states fn i).resolve a = some l ∧ (r.states fn i).stepwise a = true ∧
      l.storageOnly = true ∧ (∀ x, a.root = .state x → x ∈ (r.states fn i).openedNames) ∧
      l.stored (r.states fn i).tc (r.val m fr) m.store fr.readAct d = true ∧
      concretizesB (r.states fn i).tc (r.val m fr) m.store fr.readAct l d = true := by
  unfold Realization.placesAt OverlapAt.places OverlapAt.selected at named
  cases res : (r.states fn i).resolve a with
  | none =>
    rw [res] at named
    cases named
  | some l =>
    rw [res] at named
    have here : (r.states fn i).writable a = true := by
      have one := List.all_eq_true.mp paths f (List.mem_of_find?_eq_some hf)
      rw [hb] at one
      have one : ((List.range b.nodes.length).all fun i =>
        (controlWritten prog b i).all (r.states f.name i).writable) = true := one
      have two := List.all_eq_true.mp (List.all_eq_true.mp one i (List.mem_range.mpr bound)) a path
      rwa [(ViewsProof.fn_name hf).2] at two
    unfold OverlapAt.writable at here
    rw [res] at here
    obtain ⟨both, only⟩ := Bool.and_eq_true_iff.mp here
    obtain ⟨steps, opened⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨stored, selects⟩ :=
      written_stored only (targets s st fr fn i f b a l run site hf hb path res only) named
    refine ⟨l, rfl, steps, only, ?_, stored, selects⟩
    intro x root
    rw [root] at opened
    exact List.contains_iff_mem.mp opened

/-- An own result contribution is a control write even on a host
call, whose substituted effects follow the own contributions. -/
theorem result_cuts [PointReading P] {c : C} {env : Env} {prog : Prog T K} {r : Realization T P} {m : Machine P}
    (accepts : Accepted prog r.states) (nodesReal : CallNodesRealized c prog r)
    (paths : writtenPathsResolve prog r.states = true) (targets : CoverTargetsStoredAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (run : RunningFrame c env m s st fr) (site : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (result : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl) {d : Place}
    (hd : d ∈ ctl.callWrites) {a : CodePath} (written : a ∈ b.written i)
    (named : d ∈ r.placesAt m fr fn i a) (nf : d.root.isFrozen = false) :
    ∀ n ≤ (anchorSteps a.steps).length,
      ∃ q ∈ r.placesAt m fr fn i (a.upTo n), q.covers d = true := by
  obtain ⟨_, _, _, node, _⟩ := node_of_control_write (fr := fr) accepts nodesReal site hf hb result hd
  have bound := call_node_bound node
  have path : a ∈ controlWritten prog b i := by
    unfold controlWritten
    rw [node]
    exact List.mem_append_left _ written
  obtain ⟨_, res, steps, _, _, stored, selects⟩ :=
    written_location paths targets run site hf hb bound path named
  exact written_cuts steps res stored selects nf

/-- A place a call's control writes after its row, of those the frame's
activation was passed, lies under each cut of a path that the call's node
contributes as written, up to an unknown descendant [EFF-2, OP-12, HOST-3]. -/
theorem written_by_node [PointReading P] {c : C} {env : Env} {prog : Prog T K} {r : Realization T P} {m : Machine P}
    (accepts : Accepted prog r.states) (nodesReal : CallNodesRealized c prog r)
    (dests : DestinationsRealizedAt c env prog r m)
    (paths : writtenPathsResolve prog r.states = true) (targets : CoverTargetsStoredAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (run : RunningFrame c env m s st fr) (site : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (result : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl) {d : Place}
    (hd : d ∈ ctl.callWrites) (passed : PassedIn (r.states fn i).openedNames m.store fr.readAct d) :
    i < b.nodes.length ∧ ∃ y ∈ nodeContributes prog b i, y.write = true ∧ (∃ x, y.path.root = .refParam x) ∧
      d ∈ r.placesAt m fr fn i y.path ∧
      ∀ n ≤ (anchorSteps y.path.steps).length, ∃ q ∈ r.placesAt m fr fn i (y.path.upTo n), q.covers d = true := by
  have call := node_of_control_write (fr := fr) accepts nodesReal site hf hb result hd
  obtain ⟨site', x, callee, node, found, kind⟩ := call
  have places := dests s st fr fn i f b store evs ctl run site hf hb result
  rw [node] at places
  obtain ⟨y, contributed, write, path, named⟩ := written_named node found kind places hd passed
  have bound := call_node_bound node
  obtain ⟨l, res, steps, _, opened, stored, selects⟩ :=
    written_location paths targets run site hf hb bound path named
  obtain ⟨lroot, resolved, _⟩ := ViewsProof.stepwise_at steps res
  have known : l.root = l.known.root := by cases l <;> rfl
  have yroot : y.path.root = l.known.root := lroot.symm.trans known
  obtain ⟨z, root⟩ := written_param resolved selects (fun z e => opened z (yroot.trans e)) passed
  exact ⟨bound, y, contributed, write, ⟨z, yroot.trans root⟩, named, written_cuts steps res stored selects passed.unfrozen⟩

/-- The places a call's control writes after its row lie under what the
calling body exhibits [EFF-2, OP-12, HOST-3]. -/
theorem writtenBackCovered [PointReading P] {c : C} {env : Env} {prog : Prog T K} {r : Realization T P} {m : Machine P}
    (accepts : Accepted prog r.states) (real : RealizesCalls c env prog r)
    (paths : writtenPathsResolve prog r.states = true) (projection : ProjectionAgrees prog r)
    (targets : CoverTargetsStoredAt c env prog r m) :
    WrittenBackCoveredAt c env prog r m := by
  intro s st fr fn i f b store evs ctl run site hf hb result d hd passed
  obtain ⟨bound, y, contributed, write, ⟨z, root⟩, _, over⟩ :=
    written_by_node accepts real.1 (real.2.1 m) paths targets run site hf hb result hd passed
  obtain ⟨e, member, same, cuts⟩ := ViewsProof.exhibited_cut (self := f.boundary) bound contributed root
  refine ⟨e, member, same.trans write, fun n len => ?_⟩
  obtain ⟨anchored, path'⟩ := cuts n len
  rw [path']
  have aligned := projection fn f b i hf hb m fr site y contributed z root n anchored
  unfold Realization.placesAt
  have eq := aligned.places m.store fr.readAct (r.targets m fr)
  change ∃ q ∈ (r.states fn i).places (r.val m fr) m.store fr.readAct (r.targets m fr)
    ((b.rowAccess i y).path.upTo n), q.covers d = true
  rw [← eq]
  exact over n anchored

/-- EFF-2, EFF-5 and HOST-3: rows compose. -/
theorem callRowComposes : CallRowComposes := by
  intro T K C P _ _ _ _ _ prog c r env m s st fr fn i f b store evs ctl accepts cover back run site hf hb result
  refine ⟨ViewsProof.access_declared accepts cover run site hf hb result, fun d hd passed => ?_⟩
  obtain ⟨e, member, write, cuts⟩ := back s st fr fn i f b store evs ctl run site hf hb result d hd passed
  obtain ⟨w, hw, cat, states⟩ := ViewsProof.entry_of_cuts accepts hf hb member
    (holds := fun p => ∃ q ∈ r.placesAt m fr fn i p, q.covers d = true) cuts
  exact ⟨w, hw, cat write, states⟩

end CallProof
end Kernel
