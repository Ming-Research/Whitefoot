module

public import Whitefoot.OwnProofs.HandleStops
public import Whitefoot.OwnProofs.HostStops
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.OwnProofs.ReturnWrites
public import Whitefoot.OwnProofs.RowAgrees
public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.CountedRuns

/-!
# No strand is stuck at a release or at the write of a result (part L4)

Each step of the group of releases finds what it needs in what a run keeps:

- a release finds a value at its place, a binding's by the order the strand
  owes its releases in (`StrandCount.Ready`), a state's since the state is
  there and owed its release once (`StrandCount.Count.released`);
- a return leaves nothing to release in its activation, nor does a self-tail
  transfer beside the releases it owes before the activation's end
  (`rowReleases`).
  Results that no destination receives own nothing where a call dropped them
  (`unreceived`), and one is released by the walk its strand was started with
  where a start did (`StrandJoins.Walked`);
- a return's results can be written where its caller waits for them
  (`ReturnWrites.result_ready`);
- a creation, a share and a join write a whole binding of a frame, whose
  activation exists (`frameActivationsExist`).

With this group and the host's (`HostStops.lean`) the rows alone give
`OwnershipStepsProgress` (`ownershipStepsProgress_of`), which `RowStops.lean`
applies to the rows' exclusion.
-/

@[expose] public section


namespace Kernel
namespace ReleaseStops

open HandleCount StrandCount

/-! ## The machine's steps -/

section Machines
variable {P : Type} {M : Machine P} {t : Store} {s : StrandId} {hs : List ObjId} {a : ActId} {d : Place}
  {x : Strand P} {f g : Frame P} {rest : List (Frame P)} {r : List Owned} {env : Env} {accs : List Access}
  {eff : List Effect} {why : String}

/-- A place that holds a value can be cleared. -/
theorem clear_held {u : Store} {p : Place} (h : (u.get? p).isSome = true) : ∃ v, u.put p none = some v := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact ⟨_, rfl⟩
  | cons i l =>
    obtain ⟨held, get⟩ := Option.isSome_iff_exists.mp h
    cases root : u.root? r with
    | none => simp [Store.get?, root] at get
    | some v =>
      cases v with
      | ref => simp [Store.get?, root] at get
      | range => simp [Store.get?, root] at get
      | owned w =>
        cases read : w.at? (i :: l) with
        | none => simp [Store.get?, root, read] at get
        | some c =>
          obtain ⟨w', set⟩ := Option.isSome_iff_exists.mp (StateProof.setAt_of_at (List.cons_ne_nil i l) read)
          exact ⟨u.setRoot r (some (.owned w')), by simp only [Store.put, root, set, Option.map_some]⟩

/-- A lifecycle step's write that is defined and names a part is made. -/
theorem written {v : Held} (defined : ({ kind := .write, place := d } : Access).defined M.store hs = true)
    (put : M.store.put d (some v) = some t) : ∃ M', lifecycleWrite M s hs d v = .ok M' :=
  ⟨({ M with store := t } : Machine P).emit s (EvKind.ofWrite { kind := .write, place := d } d v), by
    simp only [lifecycleWrite, defined, put]⟩

/-- A whole binding of an activation that exists takes any value. -/
theorem whole_written {y : String} {v : Held} (there : a ∈ M.store.acts) :
    ∃ M', lifecycleWrite M s hs (Place.binding a y) v = .ok M' :=
  written (t := M.store.setRoot (.binding a y) (some v))
    (by simp [Access.defined, Store.placeExists, Store.rootExists, Place.binding, Access.admitted, there]) rfl

/-- Values that can each be written at a place, the places at distinct roots,
can be written one after the other. -/
theorem pairs_written : ∀ (ps : List (Place × Held)) {N : Machine P},
    ps.Pairwise (fun p q => p.1.root ≠ q.1.root) →
    (∀ p ∈ ps, ({ kind := .write, place := p.1 } : Access).defined N.store hs = true ∧
      ∃ u, N.store.put p.1 (some p.2) = some u) → ∃ N', writePairs N s hs ps = .ok N'
  | [], _, _, _ => ⟨_, rfl⟩
  | (q, v) :: ps, N, distinct, ready => by
    obtain ⟨first, later⟩ := List.pairwise_cons.mp distinct
    obtain ⟨defined, u, put⟩ := ready _ List.mem_cons_self
    obtain ⟨N₁, one, store⟩ : ∃ N₁, lifecycleWrite N s hs q v = .ok N₁ ∧ N₁.store = u :=
      ⟨({ N with store := u } : Machine P).emit s (EvKind.ofWrite { kind := .write, place := q } q v), by
        simp only [lifecycleWrite, defined, put], Machine.emit_store _ _ _⟩
    simp only [writePairs, one]
    refine pairs_written ps later fun p hp => ?_
    obtain ⟨old, w, puts⟩ := ready p (List.mem_cons_of_mem _ hp)
    have away := first p hp
    obtain ⟨⟨r, path⟩, x⟩ := p
    obtain ⟨h, set, _⟩ := FrameStep.put_root put
    rw [store, set]
    have same : (N.store.setRoot q.root h).root? r = N.store.root? r :=
      Store.root?_setRoot_other _ _ (Ne.symm away)
    have get : ∀ l, (N.store.setRoot q.root h).get? ⟨r, l⟩ = N.store.get? ⟨r, l⟩ := fun l =>
      FrameStep.get?_of_root (q := ⟨r, l⟩) same
    constructor
    · simp only [Access.defined, Store.placeExists, Store.holds, FrameStep.rootExists_setRoot, get] at old ⊢
      exact old
    · cases path with
      | nil => exact ⟨_, rfl⟩
      | cons i l =>
        cases root : N.store.root? r with
        | none => simp [Store.put, root] at puts
        | some y =>
          cases y with
          | owned y =>
            cases x with
            | owned x =>
              simp only [Store.put, root] at puts
              obtain ⟨y', at_, _⟩ := Option.map_eq_some_iff.mp puts
              refine ⟨(N.store.setRoot q.root h).setRoot r (some (.owned y')), ?_⟩
              simp only [Store.put, same, root, at_, Option.map_some]
            | _ => simp [Store.put, root] at puts
          | _ => simp [Store.put, root] at puts

/-- An activation that owns nothing passes a return's check. -/
theorem held_idle {u : Store} {copies : List Place} (unique : Unique u) (clean : Clean u a) :
    (u.held a copies).any Held.releaseWork = false := by
  refine List.any_eq_false.mpr fun v hv => ?_
  obtain ⟨⟨r, h⟩, mem, eq⟩ := List.mem_filterMap.mp hv
  cases r with
  | binding b y =>
    simp only at eq
    split at eq
    · rename_i mine
      obtain rfl := Option.some.inj eq
      have same : b = a := beq_iff_eq.mp (Bool.and_eq_true_iff.mp mine).1
      rw [same] at mem
      rw [clean y _ (Store.root?_of_mem unique mem)]
      exact Bool.false_ne_true
    · cases eq
  | _ => simp at eq

/-- And the check of its drop. -/
theorem activation_idle {u : Store} (unique : Unique u) (clean : Clean u a) :
    (u.activation a).any Held.releaseWork = false := by
  refine List.any_eq_false.mpr fun v hv => ?_
  obtain ⟨⟨r, h⟩, mem, eq⟩ := List.mem_filterMap.mp hv
  cases r with
  | binding b y =>
    simp only at eq
    split at eq
    · rename_i mine
      obtain rfl := Option.some.inj eq
      have same : b = a := beq_iff_eq.mp mine
      rw [same] at mem
      rw [clean y _ (Store.root?_of_mem unique mem)]
      exact Bool.false_ne_true
    · cases eq
  | _ => simp at eq

/-- A strand's last return is stuck only for a context not joined or for the
number of its results, where its activation owns nothing and a result no
binding receives has a walk that releases it. -/
theorem last_return_stops (named : x.id ≠ [])
    (idle : (M.store.held f.act (x.redirect.map (·.2))).any Held.releaseWork = false) (there : f.act ∈ M.store.acts)
    (own : f.act.1 = x.id)
    (walked : x.resultTo = none → r.any Owned.releaseWork = true →
      x.member = false ∧ ∃ w, x.resultRelease = some w)
    (step : applyControl env M x f [] (.ret r) accs eff = .stop (.stuck why)) :
    why = whyReturnUnjoined ∨ why = whyResults := by
  have named : x.id.isEmpty = false := by
    cases hi : x.id with
    | nil => exact (named hi).elim
    | cons _ _ => rfl
  cases kids : f.children with
  | cons i is =>
    simp only [applyControl, kids, List.isEmpty_cons, Bool.not_false, ↓reduceIte] at step
    cases step
    exact .inl rfl
  | nil =>
    cases to : x.resultTo with
    | some d =>
      simp only [applyControl, kids, named, to, idle, List.isEmpty_nil, List.isEmpty_cons, Option.toList_some,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and] at step
      split at step
      · cases step
        exact .inr rfl
      · cases step
    | none =>
      cases work : r.any Owned.releaseWork with
      | false =>
        simp only [applyControl, kids, named, to, idle, work, List.isEmpty_nil, Option.toList_none, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and] at step
        cases step
      | true =>
        obtain ⟨member, w, release_⟩ := walked to work
        obtain ⟨M', wrote⟩ := whole_written (M := M) (s := x.id) (hs := x.writes) (y := "%spawn-result")
          (v := .owned (packResults r)) there
        have wrote : lifecycleWrite M x.id x.writes (discardedResultPlace f.act) (.owned (packResults r)) = .ok M' :=
          wrote
        simp only [applyControl, kids, named, to, idle, work, member, release_, own, wrote, List.isEmpty_nil,
          Option.toList_none, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
          Bool.true_and] at step
        cases step

/-- A return to a caller is stuck only for a context not joined or for the
number of its results, where its activation owns nothing, results with no
destination own nothing, and the destinations take their results. -/
theorem call_return_stops (idle : (M.store.held f.act (x.redirect.map (·.2))).any Held.releaseWork = false)
    (unreceived : f.dests = [] → r.any Owned.releaseWork = false) (reached : ∀ p, x.reached p = p)
    (ready : f.dests ≠ [] → r.length = f.dests.length → ∃ M',
      writePairs ((M.emit x.id (activationEnd M f.act)).dropActivation f.act) x.id x.writes
        (f.dests.zip (r.map Held.owned)) = .ok M')
    (step : applyControl env M x f (g :: rest) (.ret r) accs eff = .stop (.stuck why)) :
    why = whyReturnUnjoined ∨ why = whyResults := by
  cases kids : f.children with
  | cons i is =>
    simp only [applyControl, kids, List.isEmpty_cons, Bool.not_false, ↓reduceIte] at step
    cases step
    exact .inl rfl
  | nil =>
    by_cases none_ : f.dests = []
    · simp only [applyControl, kids, none_, idle, unreceived none_, List.isEmpty_nil, List.isEmpty_cons,
        Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, writePairs] at step
      cases step
    · have saved : f.dests.isEmpty = false := Bool.eq_false_iff.mpr fun h => none_ (List.isEmpty_iff.mp h)
      simp only [applyControl, kids, saved, idle, List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.not_true,
        Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · cases step
        exact .inr rfl
      · rename_i fits
        obtain ⟨M', wrote⟩ := ready none_ (by simpa using fits)
        have same : f.dests.map x.reached = f.dests :=
          (List.map_congr_left fun q _ => reached q).trans (List.map_id _)
        rw [same, wrote] at step
        cases step

/-- A scope exit whose releases are of bindings is not stuck. -/
theorem scope_runs {ends : List String} {rel : List (Place × (Owned → List ObjId))} {n : P}
    (reached : ∀ p, x.reached p = p) (roots : ∀ pw ∈ rel, ∃ y, pw.1.root = .binding f.act y) :
    applyControl env M x f rest (.scopeExit ends rel n) accs eff ≠ .stop (.stuck why) := by
  intro step
  have all : ((rel.map fun (p, w) => (x.reached p, w)).all fun (p, _) =>
      ({ kind := .consume, place := p } : Access).admitted x.writes) = true := by
    refine List.all_eq_true.mpr fun pw h => ?_
    obtain ⟨⟨p, w⟩, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, root⟩ := roots _ mem
    have root : p.root = .binding f.act y := root
    show ({ kind := .consume, place := x.reached p } : Access).admitted x.writes = true
    rw [reached]
    simp only [Access.admitted, root]
  simp only [applyControl] at step
  split at step
  · cases step
  · rename_i no
    exact no all

/-- A self-tail transfer whose releases are of bindings is stuck only for a
context not joined [FN-10]. -/
theorem tail_stops {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (reached : ∀ p, x.reached p = p) (roots : ∀ pw ∈ rel, ∃ y, pw.1.root = .binding f.act y)
    (step : applyControl env M x f rest (.tail entry args rel) accs eff = .stop (.stuck why)) :
    why = whyTailUnjoined := by
  have all : ((rel.map fun (p, w) => (x.reached p, w)).all fun (p, _) =>
      ({ kind := .consume, place := p } : Access).admitted x.writes) = true := by
    refine List.all_eq_true.mpr fun pw h => ?_
    obtain ⟨⟨p, w⟩, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, root⟩ := roots _ mem
    have root : p.root = .binding f.act y := root
    show ({ kind := .consume, place := x.reached p } : Access).admitted x.writes = true
    rw [reached]
    simp only [Access.admitted, root]
  simp only [applyControl] at step
  split at step
  · cases step
    rfl
  · split at step
    · rename_i no
      exact Bool.noConfusion (all.symm.trans ((Bool.not_eq_true' _).mp no))
    · cases step

/-- A creation whose handle goes to a whole binding of the frame is not stuck. -/
theorem create_runs {kind : ObjKind} {w : Owned → List ObjId} {v : Owned} {y : String} {n : P}
    (reached : ∀ p, x.reached p = p) (there : f.act ∈ M.store.acts) :
    applyControl env M x f rest (.create kind w v (Place.binding f.act y) n) accs eff ≠ .stop (.stuck why) := by
  intro step
  obtain ⟨M', made⟩ : ∃ M', create M x.id x.writes (f.origin, (M.counts f.origin).creations) kind w v
      (Place.binding f.act y) = .ok M' := by
    unfold create
    refine whole_written ?_
    rw [Machine.emit_store]
    show f.act ∈ (M.store.setRoot _ _).acts
    rw [FrameStep.setRoot_acts]
    exact there
  simp only [applyControl, reached, made] at step
  cases step

/-- Nor is a share for the place its handle goes to. -/
theorem share_stops {o : ObjId} {y : String} {n : P} (reached : ∀ p, x.reached p = p) (there : f.act ∈ M.store.acts)
    (step : applyControl env M x f rest (.share o (Place.binding f.act y) n) accs eff = .stop (.stuck why)) :
    siteGroup .share why ≠ .releases := by
  simp only [applyControl, reached] at step
  cases made : share M x.id x.writes o (Place.binding f.act y) with
  | ok M' =>
    simp only [made] at step
    cases step
  | error e =>
    simp only [made] at step
    cases step
    simp only [share] at made
    split at made
    · rename_i ob _
      split at made
      · obtain ⟨M', wrote⟩ := whole_written
          (M := (M.setObj o { ob with handles := ob.handles + 1 }).emit x.id [.share o]) (s := x.id) (hs := x.writes)
          (y := y) (v := .owned (.handle o)) (a := f.act) (by rw [Machine.emit_store]; exact there)
        rw [wrote] at made
        cases made
      · cases made
        decide +kernel
    · cases made
      decide +kernel

/-- A join of strands whose results no binding receives is not stuck. -/
theorem join_unbound {q : StrandReach} : ∀ {ids : List StrandId},
    (∀ i ∈ ids, ∀ y, M.strand? i = some y → y.resultTo = none) → joinResults M s q ids = .ok M
  | [], _ => rfl
  | i :: is, none_ => by
    have next := join_unbound (q := q) (ids := is) fun k hk => none_ k (List.mem_cons_of_mem _ hk)
    simp only [joinResults]
    split
    · rename_i y found
      simp only [none_ i List.mem_cons_self y found]
      exact next
    · exact next

end Machines

/-! ## The rows' controls -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {callers fs : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty} {why : String}

omit [Code C P] in
/-- The handle of a creation goes to a whole binding of the frame. -/
theorem create_dest {kind : ObjKind} {w : Owned → List ObjId} {v : Owned} {dest : Place} {n : P}
    (J : CountRows.Judged R m f store (.create kind w v dest n) fn j b node a) :
    ∃ y, dest = Place.binding f.act y := by
  have control := J.control
  unfold controlMatches at control
  generalize nodeReleases _ a node.evs = pair at control
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp control).2
  split at hk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨_, hk.1.2⟩
  · cases hk

omit [Code C P] in
/-- And so does a further handle. -/
theorem share_dest {o : ObjId} {dest : Place} {n : P}
    (J : CountRows.Judged R m f store (.share o dest n) fn j b node a) : ∃ y, dest = Place.binding f.act y := by
  have control := J.control
  unfold controlMatches at control
  generalize nodeReleases _ a node.evs = pair at control
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp control).2
  split at hk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨_, hk.1.1⟩
  · cases hk

/-- A function that returns values declares as many results, whose types the
values fit. -/
theorem declares {r : List Owned} (reach : R.Reached m) (running : R.Running m s st f)
    (received : resultsReceived R.tc R.prog = true) (res : R.result m st f = .ok store evs (.ret r)) (some_ : r ≠ []) :
    ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.results ≠ [] ∧
      r.length = b.results.length ∧ ∀ x ∈ r.zip b.results, fitsTy R.tc x.2 x.1 = true := by
  obtain ⟨fn, j, b, node, a, J⟩ := CountRows.judged reach running res
  have control := J.control
  unfold controlMatches at control
  generalize nodeReleases _ a node.evs = pair at control
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp control).2
  split at hk
  · rename_i ss _ last
    have sources : ss ≠ [] := by
      rintro rfl
      exact some_ (List.length_eq_zero_iff.mp (beq_iff_eq.mp hk))
    unfold resultsReceived at received
    have here := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp received b
      (List.mem_of_getElem? J.body)) node (List.mem_of_getElem? J.atNode)) _ (List.mem_of_getLast? last)
    have here : (ss.isEmpty || !b.results.isEmpty) = true := here
    have declared : b.results ≠ [] := by
      intro none_
      rw [none_] at here
      exact sources (List.isEmpty_iff.mp (by simpa using here))
    have point : R.nodeOf.functionAt f.point = some fn := by simp [NodeMap.functionAt, J.point]
    exact ⟨fn, j, b, J.point, J.body, declared,
      (CountRows.return_length reach running res point J.body).resolve_right fun no => declared no.1,
      CountRows.return_fits reach running res point J.body⟩
  · cases hk

/-- Results a call has no destination for own nothing: the callee's signature
declares none or ones of primitive types. -/
theorem unreceived {r : List Owned} (reach : R.Reached m) (running : R.Running m s st f)
    (stack : st.frames = f :: g :: fs) (received : resultsReceived R.tc R.prog = true) (none_ : f.dests = [])
    (res : R.result m st f = .ok store evs (.ret r)) : r.any Owned.releaseWork = false := by
  by_cases empty : r = []
  · rw [empty]
    rfl
  obtain ⟨fn, j, b, point, body, _, length, fits⟩ := declares reach running received res empty
  obtain ⟨_, _, prev, sid, caller, site, post, events, entry, args, before, runs, _, called, same, _⟩ :=
    reach.returnSite running.2.1 running.2.2.1 stack
  obtain ⟨fi, k, bi, nodei, ai, J⟩ := CountRows.judged before runs called
  have control := J.control
  unfold controlMatches at control
  generalize nodeReleases _ ai nodei.evs = pair at control
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp control).2
  split at hk
  · rename_i i _ _ ds last
    simp only [Bool.and_eq_true] at hk
    have dest := beq_iff_eq.mp hk.1.2
    rw [none_] at dest
    obtain rfl : ds = [] := List.map_eq_nil_iff.mp dest.symm
    rw [beq_iff_eq.mp hk.1.1.1, point] at same
    obtain rfl : i = fn := Option.some.inj same
    unfold resultsReceived at received
    have here := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp received bi
      (List.mem_of_getElem? J.body)) nodei (List.mem_of_getElem? J.atNode)) _ (List.mem_of_getLast? last)
    have prim : (R.prog[i]?).all (fun cb => cb.results.all R.tc.primitive) = true := here
    rw [body, Option.all_some] at prim
    refine List.any_eq_false.mpr fun v hv => ?_
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
    have lt : n < b.results.length := by
      rw [← length]
      exact (List.getElem?_eq_some_iff.mp hn).1
    have at_ : b.results[n]? = some b.results[n] := List.getElem?_eq_getElem lt
    rw [RowOwners.primitive_quiet (CountRows.cells_lawful reach)
      (List.all_eq_true.mp prim _ (List.mem_of_getElem? at_))
      (fits (v, b.results[n]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hn, at_⟩)))]
    exact Bool.false_ne_true
  · simp only [Bool.and_eq_true] at hk
    have dest := hk.2
    rw [none_] at dest
    cases dest
  · cases hk

/-- A return that saved destinations can write its results there. -/
theorem results_written {r : List Owned} (reach : R.Reached m) (run : R.AgreedRun m)
    (running : R.Running m s st f) (stack : st.frames = f :: g :: fs)
    (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true) (headers : R.HeadersMatchTheirStatements)
    (res : R.result m st f = .ok store evs (.ret r)) :
    (f.dests.zip (r.map Held.owned)).Pairwise (fun p q => p.1.root ≠ q.1.root) ∧
      ∀ p ∈ f.dests.zip (r.map Held.owned),
        ({ kind := .write, place := p.1 } : Access).defined (store.dropActivation f.act) st.writes = true ∧
          ∃ t, (store.dropActivation f.act).put p.1 (some p.2) = some t := by
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, waiting⟩ := OpenStates.running_agrees run running stack
  obtain ⟨node, input, output, atNode, state', out⟩ :=
    ExitOthers.row_node reach running res point body
  rw [state] at state'
  obtain rfl := Option.some.inj state'
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output, store, events := evs, ctl := .ret r
      reached := reach, running, point, body, atNode, state, out, result := res, agrees
      shared := SeqRun.shares_of_running run.share running point body state, history := run }
  refine ⟨pairwise_zip _ _ (ReturnWrites.dests_distinct (d := d) waiting), fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  obtain ⟨hd, hv⟩ := List.getElem?_zip_eq_some.mp hi
  rw [List.getElem?_map] at hv
  obtain ⟨v, hv, eq⟩ := Option.map_eq_some_iff.mp hv
  rw [← eq]
  exact ReturnWrites.result_ready (d := d) readOnly headers stack rfl hd hv

/-- What a row's control needs of the machine and of the program. -/
structure Setting (R : SeqRun C P Ty) (m : Machine P) (st : Strand P) : Prop where
  reach : R.Reached m
  run : R.AgreedRun m
  joins : StrandJoins.Joins R m.strands
  found : m.strand? st.id = some st
  going : st.completed = false
  headers : R.HeadersMatchTheirStatements
  readOnly : readOnlyStatesKept R.tc R.pr R.prog = true
  received : resultsReceived R.tc R.prog = true
  graph : programReleasesOwners R.tc R.pr R.prog = true
  copies : R.ReturnedCopiesOwnNothing

/-- The control of a completed row is not stuck for a reason of the group of
releases. -/
theorem control_excluded (S : Setting R m st) (running : R.Running m st.id st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) {accs : List Access}
    {eff : List Effect}
    (step : applyControl R.env (m.afterRow st.id store evs)
      { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl accs eff = .stop (.stuck why))
    (owned : stuckOwner why = some .ownership) {site : StopSite} (hsite : controlSite ctl = some site) :
    siteGroup site why ≠ .releases := by
  intro group
  obtain ⟨x, def_⟩ : ∃ x : Strand P, x = { st with frames := f :: callers, steps := st.steps + 1 } := ⟨_, rfl⟩
  rw [← def_] at step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some S.found
  have shape := (reached_strands S.reach.1 S.reach.2.2.1).2.2 st mem
  have id : x.id = st.id := by rw [def_]
  have writes : x.writes = st.writes := by rw [def_]; rfl
  have reached : ∀ p, x.reached p = p := fun p => Strand.reached_nil (by rw [def_]; exact shape.redirect) p
  have made : (m.afterRow st.id store evs).store = store := Machine.afterRow_store _ _ _ _
  have acts : store.acts = m.store.acts := by
    have exec := res
    unfold Realized.result at exec
    exact (PlaceFrame.rowFrame exec).1
  have there : f.act ∈ (m.afterRow st.id store evs).store.acts := by
    rw [made, acts]
    exact S.reach.2.2.1.frameLive (f := f) S.found
      (by rw [stack]; exact List.mem_cons_self)
  cases ctl
  case ret r =>
    have clean : Clean store f.act := by
      obtain ⟨fn, j, _, _, _, J⟩ := CountRows.judged S.reach running res
      intro y v root
      cases v with
      | owned v =>
        exact (rowReleases
          (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
          (fun m' reach' => (allAgree_of_agreeing returnAgrees R m' reach').agree) S.graph S.copies S.reach running
          J.point res).2.1 r rfl y v root
      | _ => rfl
    have unique : Unique store := by
      have exec := res
      unfold Realized.result at exec
      exact (Reachability.Clean.row _ ⟨S.reach.2.2.1.wellFormed.2.1,
        S.reach.2.2.1.activationIds_nodup⟩ exec).1
    have idle : ((m.afterRow st.id store evs).store.held f.act (x.redirect.map (·.2))).any Held.releaseWork =
        false := by
      rw [made]
      exact held_idle unique clean
    have only : why = whyReturnUnjoined ∨ why = whyResults := by
      cases callers with
      | nil =>
        by_cases root : st.id = []
        · -- the entry's return ends the execution
          have root : x.id = [] := id.trans root
          cases kids : f.children with
          | cons i is =>
            simp only [applyControl, kids, List.isEmpty_cons, Bool.not_false, ↓reduceIte] at step
            cases step
            exact .inl rfl
          | nil =>
            simp only [applyControl, kids, root, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.and_self] at step
            cases step
        · refine last_return_stops (by rw [id]; exact root) idle there
            ((((reached_kept S.reach.1 S.reach.2.2.1).2 st mem).2 f (by rw [stack]; rfl)).trans id.symm) (fun to work => ?_) step
          obtain ⟨fn, j, b, point, body, declared, _⟩ := declares S.reach running S.received res fun none_ => by
            rw [none_] at work
            cases work
          have walked := S.joins.walked st mem S.going root (by rw [def_] at to; exact to) fn b
            (by rw [stack]; exact Strands.lastFn_single point) body declared
          rw [def_]
          exact walked
      | cons g fs =>
        refine call_return_stops idle
          (fun none_ => unreceived S.reach running stack S.received none_ res) reached (fun _ _ => ?_) step
        obtain ⟨distinct, ready⟩ := results_written S.reach S.run running stack S.readOnly S.headers res
        have dropped : (((m.afterRow st.id store evs).emit x.id
            (activationEnd (m.afterRow st.id store evs) f.act)).dropActivation f.act).store =
            store.dropActivation f.act := by
          rw [Machine.dropActivation_store, Machine.emit_store, made]
        exact pairs_written _ distinct (by rw [dropped, writes]; exact ready)
    rcases only with rfl | rfl
    · exact Stops.other (o := .contexts) owned (by decide +kernel) (by decide)
    · exact absurd owned (by decide +kernel)
  case scopeExit ends rel n => exact scope_runs reached (ScopeOwn.exit_places S.reach running res rfl) step
  case tail entry args rel =>
    obtain rfl := tail_stops reached (ScopeOwn.exit_places S.reach running res rfl) step
    exact Stops.other (o := .contexts) owned (by decide +kernel) (by decide)
  case create kind w v dest n =>
    obtain ⟨_, _, _, _, _, J⟩ := CountRows.judged S.reach running res
    obtain ⟨y, rfl⟩ := create_dest J
    exact create_runs reached there step
  case share o dest n =>
    obtain ⟨_, _, _, _, _, J⟩ := CountRows.judged S.reach running res
    obtain ⟨y, rfl⟩ := share_dest J
    cases hsite
    exact share_stops reached there step group
  all_goals
    simp only [controlSite] at hsite <;> first
      | (cases hsite; done)
      | (cases hsite; cases group)

/-! ## The steps a strand owes and its joins -/

/-- A release a strand owes finds a value at its place. -/
theorem release_there (count : Count R (fun _ => 0) m) (edged : Edged R m) (mem : st ∈ m.strands) {p : Place}
    {walk : Owned → List ObjId} {rest : List Pending} (due : st.pending = .release p walk :: rest) :
    (m.store.get? p).isSome = true := by
  have queue := count.queue st mem
  have ready := queue.ready
  rw [due] at ready
  rcases queue.items (.release p walk) (by rw [due]; exact List.mem_cons_self) with
    ⟨a, x, root⟩ | ⟨k, o, rfl, _, _, ob, found, kind⟩
  · exact (ready.1 a x root).2.1 edged
  · -- the object has its state or value still, at the root of its kind
    obtain ⟨j, there⟩ := (count.released o (List.mem_flatMap.mpr ⟨st, mem, List.mem_filterMap.mpr
      ⟨_, by rw [due]; exact List.mem_cons_self, stateOf_root k o walk⟩⟩)).2
    obtain ⟨v, root⟩ := Option.isSome_iff_exists.mp there
    obtain ⟨ob', found', same⟩ := count.registry.state j o v root
    obtain rfl := Option.some.inj (found.symm.trans found')
    rw [← kind, same]
    exact there

/-- A join is stuck only for a joined strand that left no result. -/
theorem join_stops (reach : R.Reached m) (found : m.strand? st.id = some st) (redirect : st.redirect = [])
    {rest : List (Frame P)} (frames : st.frames = g :: rest) {ids : List StrandId} {next : P}
    (waits : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (step : joinResults (m.emit st.id (ids.map EvKind.join)) st.id st.reach ids = .error why) :
    why = "a joined context of a binding statement left no result" := by
  have strand : ∀ i, (m.emit st.id (ids.map EvKind.join)).strand? i = m.strand? i := fun i => by
    simp only [Machine.strand?, Machine.emit_strands]
  obtain ⟨_, _, _, _, _, _, _, _, kind, _⟩ := waits
  rcases kind with ⟨_, none_⟩ | ⟨name, i, y, _, rfl, at_, to⟩
  · rw [join_unbound fun i hi y hy => by
      have h := none_ i hi
      have hy : Strands.strandAt m.strands i = some y := (strand i).symm.trans hy
      rw [hy] at h
      simpa using h] at step
    cases step
  · have at_ : (m.emit st.id ([i].map EvKind.join)).strand? i = some y := (strand i).trans at_
    simp only [joinResults, at_, to] at step
    cases result : y.result with
    | none =>
      simp only [result] at step
      cases step
      rfl
    | some v =>
      have there := reach.2.2.1.frameLive (f := g) found
        (by rw [frames]; exact List.mem_cons_self)
      obtain ⟨M, wrote⟩ := whole_written (M := m.emit st.id ([i].map EvKind.join)) (s := st.id)
        (hs := st.reach.writeHolding) (a := g.act) (y := name) (v := v) (by rw [Machine.emit_store]; exact there)
      have same : (Place.binding g.act name).redirectBy st.reach.redirect = Place.binding g.act name :=
        Strand.reached_nil redirect _
      simp only [result, same, wrote] at step
      cases step

end ReleaseStops

open ReleaseStops StrandCount

theorem SeqRun.releaseStopsExcluded : SeqRun.ReleaseStopsExcluded := by
  intro C P Ty _ _ R m s why premises _ headers readOnly received keeps quiet exits starts inputs graph copies
    ⟨step, owned, site, hsite, group⟩
  have reach := SeqRun.reached_of_premises premises
  have run : R.AgreedRun m := allAgree_of_agreeing returnAgrees R m reach
  obtain ⟨live, st, found, open_, more⟩ := Stops.stuck_at step
  obtain rfl : st.id = s := ExitOthers.strand_id found
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  have edged : Edged R m := by
    refine ⟨framesAgree, inputs, premises.2.2.2.2.1, ?_⟩
    intro m' held x f fn j ⟨_, ⟨_, running⟩, point⟩ store evs ctl result
    exact rowReleases
      (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
      (fun m' reach' => (allAgree_of_agreeing returnAgrees R m' reach').agree) graph copies
      (SeqRun.reached_of_premises held) running point result
  have count : Count R (fun _ => 0) m := by
    rcases CountSteps.counted keeps quiet exits starts reach run with count | ⟨ended, _⟩
    · exact count
    · rw [live] at ended
      cases ended
  simp only [siteAt, found] at hsite
  cases due : st.pending with
  | cons p rest =>
    rw [stepStrand_pending live found open_ more due] at step
    cases p with
    | release q walk =>
      have there := release_there count edged mem due
      obtain ⟨store, put⟩ := clear_held there
      obtain ⟨held, get⟩ := Option.isSome_iff_exists.mp there
      obtain ⟨n, e, runs⟩ := HandleStops.release_runs reach count mem due get put
        { st with steps := st.steps + 1, pending := rest }
      rw [runs] at step
      cases step
    | endOfLife o r =>
      simp only [due] at hsite
      cases hsite
      simp only [siteGroup] at group
      split at group <;> cases group
    | drop a =>
      have ready := (count.queue st mem).ready
      rw [due] at ready
      have idle := activation_idle reach.2.2.1.wellFormed.2.1 (ready.2.1 edged)
      simp only [pendingStep, idle, Bool.false_eq_true, ↓reduceIte] at step
      cases step
  | nil =>
    rcases shape.mode with mode | ⟨g, _, ids, next, frames, mode, waits⟩ | ⟨g, _, o, h, seen, next, _, mode, _⟩ |
        ⟨g, _, k, dest, writes, produced, _, mode⟩
    · rw [stepStrand_row live found open_ more due mode] at step
      simp only [due, mode] at hsite
      cases frames : st.frames with
      | nil =>
        simp only [frames] at hsite
        cases hsite
      | cons f callers =>
        simp only [frames] at hsite
        cases ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck w =>
          simp only [ran] at hsite
          cases hsite
          cases group
        | ok store evs ctl =>
          simp only [ran] at hsite
          have running : R.Running m st.id st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row ran, reach.2.2.1.calm more⟩, live, found, due, mode, callers, frames⟩
          have reach_ : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
          unfold rowStep at step
          rw [reach_] at step
          simp only [frames, ran] at step
          replace step := reach.plain running frames step
          exact control_excluded
            ⟨reach, run, StrandJoins.reached_joins starts reach, found, open_, headers, readOnly, received, graph,
              copies⟩
            running frames ran step owned hsite group
    · simp only [stepStrand, live, found, open_, more, due, mode, reduceCells_nil, Bool.false_eq_true,
        ↓reduceIte] at step
      split at step
      · cases step
      · split at step
        · cases step
        · rename_i e joined
          cases step
          rw [join_stops reach found shape.redirect frames waits joined] at owned
          exact Stops.other (o := .contexts) owned (by decide +kernel) (by decide)
    all_goals
      simp only [due, mode] at hsite
      cases hsite
      cases group

open Stops in
/-- Chapter 7 excludes its reasons where the rows exclude theirs, which
`rowStopsExcluded` (`RowStops.lean`) proves. -/
theorem SeqRun.ownershipStepsProgress_of (rows : SeqRun.RowStopsExcluded) : SeqRun.OwnershipStepsProgress := by
  intro C P Ty _ _ R real holds consts free attempt headers named states results keep quiet walks
    starts edges owners copies waiting contents frozen types literals
    m s why path step owned
  have premises : R.premises m := SeqRun.premises_of_realizes real holds consts keep quiet walks starts waiting contents
    frozen types literals m path (free m path)
  obtain ⟨site, hsite⟩ := site_of_stop step owned
  have stop : ∀ g, siteGroup site why = g → StopsAt R.code R.env m s why g := fun g hg =>
    ⟨step, owned, site, hsite, hg⟩
  cases hg : siteGroup site why with
  | rows => exact rows C P Ty R m s why premises attempt headers named states (stop _ hg)
  | handles => exact SeqRun.handleStopsExcluded C P Ty R m s why premises keep quiet walks starts (stop _ hg)
  | releases =>
    exact SeqRun.releaseStopsExcluded C P Ty R m s why premises attempt headers states results keep quiet walks starts edges
      owners copies (stop _ hg)
  | hosts => exact (SeqRun.hostStopsExcluded C P Ty R m s premises headers states).1 why (stop _ hg)
  | machine => exact Stops.machine_excluded path.wellFormed path.keyed (stop _ hg)
  | unadmitted => exact SeqRun.unadmittedStopsExcluded C P Ty R m s why premises (stop _ hg)

end Kernel
