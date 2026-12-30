import Whitefoot.OwnProofs.CountHost

/-!
# A return keeps the count of handles

A return to a caller writes the result where the caller waits for it, and
those places own nothing (`caller`). The last return of a started strand
leaves the result for its join, or in the binding the strand's own release
takes it from (`last`); the entry's return leaves it in the status of the
execution, whose strands take no further step (`root`). Each return finds the
bindings of its activation without handles, so dropping them loses none.
-/

namespace Kernel
namespace CountControls

open HandleCount HandleMoves StrandJoins ReturnPlaces Strands StrandCount CountRows Hold HandleTypes
open CountHost (setL_self)

section Results
variable {P : Type} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {env : Env} {accs : List Access} {eff e : List Effect} {r : List Owned}

/-- A return but the entry's finds no handle in its activation's bindings. -/
theorem ret_clean (h : applyControl env m1 st f callers (.ret r) accs eff = .next m₂ e)
    (inner : (st.id.isEmpty && callers.isEmpty) = false) :
    (m1.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = false := by
  cases hc : (m1.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork with
  | false => rfl
  | true =>
    simp only [applyControl, inner, hc, ↓reduceIte, Bool.false_eq_true] at h
    repeat' split at h
    all_goals first | contradiction | cases h

/-- A result no place receives owns nothing. -/
theorem ret_unreceived {g : Frame P} {rest : List (Frame P)}
    (h : applyControl env m1 st f (g :: rest) (.ret r) accs eff = .next m₂ e) (none_ : f.dests = []) :
    r.any Owned.releaseWork = false := by
  cases hc : r.any Owned.releaseWork with
  | false => rfl
  | true =>
    simp only [applyControl, none_, hc, List.isEmpty_cons, List.isEmpty_nil, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.and_false, ↓reduceIte, Bool.false_eq_true] at h
    repeat' split at h
    all_goals first | contradiction | cases h

theorem ret_children (h : applyControl env m1 st f callers (.ret r) accs eff = .next m₂ e) : f.children = [] := by
  cases hc : f.children with
  | nil => rfl
  | cons i is => simp [applyControl, hc] at h

/-- How a started strand's last return leaves its machine. -/
theorem ret_done (h : applyControl env m1 st f [] (.ret r) accs eff = .next m₂ e) (inner : st.id ≠ []) :
    (∃ res, m₂ = (m1.lastReturn st.id f.act).setStrand { st with completed := true, frames := [], result := res } ∧
      ((st.resultTo = none ∧ res = none ∧ r.any Owned.releaseWork = false) ∨
        (st.resultTo ≠ none ∧ res = r.head?.map Held.owned ∧ r.length = 1))) ∨
    ∃ walk M, st.resultTo = none ∧ st.resultRelease = some walk ∧ r.any Owned.releaseWork = true ∧
      lifecycleWrite m1 st.id st.writes (discardedResultPlace f.act) (.owned (packResults r)) = .ok M ∧
      m₂ = M.setStrand { st with
        frames := [], resultRelease := none
        pending := [.release (discardedResultPlace f.act) walk, .drop f.act] } := by
  have alone := ret_children h
  have named : st.id.isEmpty = false := by
    cases hi : st.id with
    | nil => exact (inner hi).elim
    | cons _ _ => rfl
  cases to : st.resultTo with
  | none =>
    simp only [applyControl, alone, named, to, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Option.toList_none, Bool.not_false, Bool.true_and] at h
    split at h
    · cases h
    · split at h
      · rename_i work
        repeat' split at h
        all_goals first
          | (cases h; done)
          | (cases h
             refine .inr ⟨_, _, rfl, ?_, work, ?_, rfl⟩ <;> assumption)
      · rename_i idle
        cases h
        exact .inl ⟨none, rfl, .inl ⟨rfl, rfl, by simpa using idle⟩⟩
  | some d =>
    simp only [applyControl, alone, named, to, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Option.toList_some, Bool.not_false, Bool.true_and, List.isEmpty_cons, List.length_cons,
      List.length_nil] at h
    split at h
    · cases h
    · rename_i fits
      split at h
      · cases h
      · cases h
        exact .inl ⟨_, rfl, .inr ⟨by simp, rfl, by simpa using fits⟩⟩

/-- How the entry's return leaves its machine. -/
theorem ret_root (h : applyControl env m1 st f [] (.ret r) accs eff = .next m₂ e) (root : st.id = []) :
    m₂ = ({ m1 with ended := some (.owned (r.head?.getD .unit)) } : Machine P).emit st.id [.ended] := by
  have alone := ret_children h
  simp only [applyControl, alone, root, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_self] at h
  cases h
  rw [root]

theorem no_work : ∀ (r : List Owned), r.any Owned.releaseWork = false → ∀ o : ObjId, (r.flatMap Owned.handles).count o = 0
  | [], _, _ => rfl
  | v :: vs, h, o => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.flatMap_cons, List.count_append, no_work vs h.2 o, no_handles h.1]
    rfl

/-- The store a lifecycle step's write leaves. -/
theorem wrote_store {M M' : Machine P} {s : StrandId} {hs : List ObjId} {d : Place} {v : Held} {t : Store}
    (ok : lifecycleWrite M s hs d v = .ok M') (put : M.store.put d (some v) = some t) : M'.store = t := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t' _ hp
    cases ok
    rw [Machine.emit_store]
    exact Option.some.inj (hp.symm.trans put)
  · cases ok

/-- A typed place under a root but a constant's has a typed root. -/
theorem typedAt_root {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {t : Store} {rt : Root → Option Ty} {want : Ty} {q : Place}
    (h : typedAt tc t rt want q = true) (away : ∀ c, q.root ≠ .constant c) :
    ∃ T, rt q.root = some T ∧ typeUnder tc t T ⟨q.root, []⟩ q = some want := by
  cases hq : q.root with
  | constant c => exact absurd hq (away c)
  | _ =>
    simp only [typedAt, hq] at h
    split at h
    · rename_i T eq
      exact ⟨T, eq, by simpa using h⟩
    · cases h

end Results

section Pairs
variable {P : Type} {s : StrandId}

/-- Every place a list of writes reaches is a binding or a state. -/
theorem writePairs_roots {held : List ObjId} : ∀ (ws : List (Place × Held)) {M M' : Machine P},
    writePairs M s held ws = .ok M' →
    ∀ w ∈ ws, (∃ a x, w.1.root = .binding a x) ∨ ∃ o, w.1.root = .state o
  | [], _, _, _, _, hw => by cases hw
  | (d, v) :: ws, M, M', ok, w, hw => by
    simp only [writePairs] at ok
    split at ok
    · rename_i N put
      rcases List.mem_cons.mp hw with rfl | hw
      · cases there : (({ kind := .write, place := d } : Access).defined M.store held) with
        | false => simp [lifecycleWrite, there] at put
        | true =>
          rcases write_root there with ⟨a, x, root, _⟩ | ⟨o, _, root⟩
          · exact .inl ⟨a, x, root⟩
          · exact .inr ⟨o, root⟩
      · exact writePairs_roots ws ok w hw
    · cases ok

/-- Values written to places that hold no handle, each apart from the later
ones, bring their handles into the store and lose none. What `Θ` says of the
store is asked of each write by itself, and of a sole one at the store it
finds. -/
theorem writes_into {home : StrandId → StrandId} {hs held : List ObjId} {Θ : Says} (sub : ∀ o ∈ held, o ∈ hs) :
    ∀ (ws : List (Place × Held)) {M M' : Machine P}, Unique M.store → writePairs M s held ws = .ok M' →
      StatesHeld M hs → (∀ w ∈ ws, ∀ a x, w.1.root = .binding a x → home a.1 = s) →
      ws.Pairwise (fun w z => w.1.overlaps z.1 = false) → (∀ w ∈ ws, ∀ o, heldCount o (M.store.get? w.1) = 0) →
      (∀ w ∈ ws, ∀ s t : Store, (ws = [w] → s = M.store) → s.put w.1 (some w.2) = some t → Θ.holds s → Θ.holds t) →
      Moves home s hs [] [] [] (fun o => (ws.flatMap (·.2.handleList)).count o) (fun _ => 0) M M' Θ
  | [], M, _, _, ok, _, _, _, _, _ => by
    simp only [writePairs] at ok
    cases ok
    exact .still rfl rfl rfl rfl rfl
  | (d, v) :: ws, M, M', unique, ok, out, mine, apart, empty, typed => by
    simp only [writePairs] at ok
    split at ok
    · rename_i N put
      obtain ⟨away, apart⟩ := List.pairwise_cons.mp apart
      have first := Moves.write unique put out sub (fun a x root _ => mine _ List.mem_cons_self a x root)
        (typed (d, v) List.mem_cons_self M.store · fun _ => rfl)
      have stored := StoreSame.lifecycleWrite_put put
      have still : StatesHeld N hs := by
        intro o ho
        refine ⟨?_, first.shared (out o ho).2⟩
        intro zero
        have eq : N.outstanding o + (storeHandles M.store).count o + v.handleList.count o =
          M.outstanding o + (storeHandles N.store).count o + heldCount o (M.store.get? d) := first.balance o
        have count : (storeHandles N.store).count o + heldCount o (M.store.get? d) =
          (storeHandles M.store).count o + v.handleList.count o := put_count unique stored o
        have := (out o ho).1
        omega
      have rest := writes_into sub ws (first.unique unique) ok still
        (fun w hw => mine w (List.mem_cons_of_mem _ hw)) apart (fun w hw o => by
          rw [StateProof.get?_put_apart stored (away w hw)]
          exact empty w (List.mem_cons_of_mem _ hw) o)
        fun w hw s t _ => typed w (List.mem_cons_of_mem _ hw) s t fun sole => by
          rw [(List.cons.inj sole).2] at hw
          cases hw
      refine (first.trans rest).weaken (fun _ h => h) (fun _ h => h) fun o => ?_
      have none_ : heldCount o (M.store.get? d) = 0 := empty _ List.mem_cons_self o
      show v.handleList.count o + (ws.flatMap (·.2.handleList)).count o + 0 =
        ((v.handleList ++ ws.flatMap (·.2.handleList)).count o) + (heldCount o (M.store.get? d) + 0)
      rw [List.count_append, none_]
    · cases ok

/-- The handles of values written in order to as many places. -/
theorem zip_handles : ∀ (ds : List Place) (r : List Owned), ds.length = r.length →
    (ds.zip (r.map Held.owned)).flatMap (·.2.handleList) = r.flatMap Owned.handles
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | d :: ds, v :: vs, h => by
    have rest := zip_handles ds vs (by simpa using h)
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, rest]
    rfl

end Pairs

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m M1 m₂ : Machine P}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {r : List Owned} {fn j : Nat} {b : Body Ty} {node : Node Ty} {env : Env}
  {accs : List Access} {eff e : List Effect} {hist hist' : Option (List (ObjId × ObjKind × Ty))}

/-- No binding of the returning activation owns anything. -/
theorem ret_quiet {ctl : Control P} (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂)
    (h : (M1.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = false) : Clean u f.act := by
  intro x v root
  rw [T.row.hM1, T.row.hred] at h
  exact clean_held h root

/-- The step after a return owes the drop of no activation but its own. -/
theorem left_over {ctl : Control P} (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {x : ActId}
    (c : StrandCount.Covers m.store st x) : x = f.act ∨ ∃ g ∈ callers, g.act = x := by
  rcases c with ⟨g, hg, act⟩ | c | ⟨c, _⟩
  · rw [T.row.hfr] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact .inl act.symm
    · exact .inr ⟨g, hg, act⟩
  · rw [T.row.hpend0] at c
    cases c
  · rw [T.going] at c
    cases c

/-- The binding the strand keeps a result in for its own release is none the
program names. -/
theorem Taken.unnamed {ctl : Control P} (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {t : Ty}
    (named : Named R fn "%spawn-result" t) : False := by
  obtain ⟨b', body, decl⟩ := named
  obtain ⟨_, _, _, _, _, _, _, _, formed, _⟩ := T.reach.1
  have user := Creation.declared_name formed body decl
  have machine : machineName "%spawn-result" = true := by
    first
      | decide
      | rfl
      | simp [machineName]
  rw [machine] at user
  cases user

/-- A returned value holds only handles of the list, at the type of the result
its function returns it for. -/
theorem Taken.returned {v : Owned} (T : Taken R m st f callers u evs (.ret r) M1 fn j b node hist hist' m₂)
    {H : List (ObjId × ObjKind × Ty)} (eq : hist' = some H) {i : Nat} {t : Ty} (result : b.results[i]? = some t)
    (at_ : r[i]? = some v) : GoodHeld R.tc H t (.owned v) := by
  obtain ⟨_, _, _, last⟩ := T.row.rf.edge
  intro o u held
  refine T.handed H eq _ (List.mem_of_getLast? last) (o, u) ?_
  show (o, u) ∈ (b.results.zip r).flatMap fun (t, v) => typedHandles R.tc t v
  exact List.mem_flatMap.mpr
    ⟨(t, v), List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨result, at_⟩⟩, held⟩

/-- The result a completed strand leaves for its join has the type of the
binding that receives it. -/
theorem Taken.joined {v : Owned} (T : Taken R m st f [] u evs (.ret r) M1 fn j b node hist hist' m₂)
    (back : Whole R st.id m m₂ hist') {H : List (ObjId × ObjKind × Ty)} (eq : hist' = some H) {a : ActId} {x : String}
    (to : st.resultTo = some (Place.binding a x)) (link : ∃ z ∈ m.strands, Linked z a st.id) (at_ : r[0]? = some v) {t : Ty}
    (root : TypedRoot R H m₂.strands (.binding a x) t) : GoodHeld R.tc H t (.owned v) := by
  obtain ⟨z, hz, link⟩ := link
  obtain ⟨g, hg, rfl, fn', k, b', t', point, body, decl, fits⟩ := linked_fits T.reach T.nodup T.row.hmem hz link to
  rw [((root_named T.reach back.names.1 hz hg point root).decl body decl).1]
  obtain ⟨fn₀, b₀, last, body₀, result⟩ := fits.1 T.going
  have own : lastFn R.nodeOf st.frames = some fn := by
    rw [T.row.hfr]
    simp [lastFn, T.row.rf.point]
  rw [own] at last
  obtain rfl := Option.some.inj last
  obtain rfl := Option.some.inj (T.row.rf.body.symm.trans body₀)
  exact T.returned eq (i := 0) (by simp [result]) at_

/-- The place a return of one result writes has the type the function
returns. -/
theorem Taken.received {g : Frame P} {rest : List (Frame P)} {v : Owned} {t₁ : Ty}
    (T : Taken R m st f (g :: rest) u evs (.ret r) M1 fn j b node hist hist' m₂) (back : Whole R st.id m m₂ hist')
    {st' : Strand P} (here : st' ∈ m₂.strands) (frames : st'.frames = g :: rest)
    (olds : ∀ y ∈ m₂.strands, ∀ c ∈ y.frames, ∃ z ∈ m.strands, ∃ h ∈ z.frames, h.act = c.act) {d : Place} (mem : d ∈ f.dests)
    (target : (∃ a x, d.root = .binding a x) ∨ ∃ o, d.root = .state o) {s t : Store}
    (dropped : s = u.dropActivation f.act) (written : s.put d (some (.owned v)) = some t) (stored : m₂.store = t)
    (one : b.results = [t₁]) (good : ∀ H, hist' = some H → GoodHeld R.tc H t₁ (.owned v))
    (before : (says R hist' m₂.strands).holds s) : (says R hist' m₂.strands).holds t := by
  -- the waiting frames give the place a type, which is the one the function returns
  obtain ⟨agrees, waiting⟩ := OpenStates.running_agrees T.run T.running T.row.hfr
  have after := suspendedFramesAgree C P Ty R m st.id st f (g :: rest) u evs _ T.reach T.running T.row.hfr agrees
    waiting T.run T.res
  obtain ⟨fa, ja, b₀, t₀, point, body, result, ready⟩ :=
    OpenStates.pending_of_suspended (g :: rest) _ f after [] f g rest rfl d mem
  have point : R.nodeOf f.point = some (fa, ja) := point
  have body : R.prog[fa]? = some b₀ := body
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (T.row.rf.point.symm.trans point))
  obtain rfl := Option.some.inj (T.row.rf.body.symm.trans body)
  have typed := (Bool.and_eq_true_iff.mp ready).1
  rw [one] at result
  rw [Machine.afterRow_store, List.mem_singleton.mp result] at typed
  obtain ⟨T₀, rooted, under⟩ : ∃ T₀, R.rootTy (g :: rest) u d.root = some T₀ ∧
      typeUnder R.tc u T₀ ⟨d.root, []⟩ d = some t₁ := by
    refine typedAt_root typed fun c eq => ?_
    rcases target with ⟨_, _, root⟩ | ⟨_, root⟩ <;> (rw [root] at eq; cases eq)
  -- a frame that waits is not the one that returns
  have order := (waitingStackOrder C P Ty R m T.reach).1 st T.row.hmem
  rw [T.row.hfr] at order
  have older : ∀ k ∈ g :: rest, k.act ≠ f.act := fun k hk => ExitActs.older_ne (younger := []) order hk
  have waits : ∀ k ∈ g :: rest, k ∈ st.frames := fun k hk => by
    rw [T.row.hfr]
    exact List.mem_cons_of_mem _ hk
  have kept : ∀ k ∈ g :: rest, ∀ x, s.root? (.binding k.act x) = u.root? (.binding k.act x) := fun k hk x => by
    rw [dropped]
    exact FrameStep.root?_drop_other _ _ fun n eq => older k hk (Root.binding.inj eq).1
  unfold SeqRun.rootTy at rooted
  refine says_put (fun H eq T' root => ?_) written before
  have good := good H eq
  rcases target with ⟨a, x, at_⟩ | ⟨o, at_⟩
  · rw [at_] at rooted root
    simp only [stackRootTy] at rooted
    split at rooted
    · rename_i k found
      have hk := List.mem_of_find?_eq_some found
      have act : k.act = a := by simpa using List.find?_some found
      subst act
      split at rooted
      · rename_i tb decl
        obtain rfl := Option.some.inj rooted
        obtain ⟨b', body', decl⟩ := Option.bind_eq_some_iff.mp decl
        obtain ⟨⟨fn', k'⟩, point', body'⟩ := Option.bind_eq_some_iff.mp body'
        obtain ⟨rfl, _⟩ :=
          (root_named T.reach back.names.1 T.row.hmem (waits k hk) point' root).decl body' decl
        exact ⟨t₁, typeUnder_walk (fun w hw => by rw [at_] at hw ⊢; exact (kept k hk x).trans hw) under, good⟩
      · cases rooted
    · -- a binding of the entry's caller, which no frame runs, has its caller's type
      rcases root with ⟨z, hz, c, hc, act, _⟩ | outer
      · obtain ⟨w, hw, h, hh, same⟩ := olds z hz c hc
        rw [← act, ← same, StackOrder.callerTy_none T.reach hw hh x] at rooted
        cases rooted
      · obtain rfl := Option.some.inj (outer.symm.trans rooted)
        refine ⟨t₁, typeUnder_walk (fun w hw => ?_) under, good⟩
        rw [at_] at hw ⊢
        rw [dropped]
        refine (FrameStep.root?_drop_other _ _ fun n eq => ?_).trans hw
        rw [(Root.binding.inj eq).1, StackOrder.callerTy_none T.reach T.row.hmem T.top x] at rooted
        cases rooted
  · rw [at_] at rooted root
    simp only [stackRootTy] at rooted
    obtain ⟨k, hk, found⟩ := List.exists_of_findSome?_eq_some rooted
    obtain ⟨b', body', found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨fn', k'⟩, point', body'⟩ := Option.bind_eq_some_iff.mp body'
    obtain ⟨x, some_, decl⟩ := Option.bind_eq_some_iff.mp found
    have names : u.root? (.binding k.act x) = some (.ref ⟨.state o, []⟩) := by simpa using List.find?_some some_
    split at decl
    · rename_i tb decl'
      obtain rfl := Option.some.inj decl
      -- the binding that gives the state its type is one the list has the type of
      have binder : StatementBindings.BinderNames R m₂ o (some (tb, .ref)) := by
        refine ⟨k, b', x, ⟨st', here, by rw [frames]; exact hk, fn', k', point', body',
          List.mem_of_find?_eq_some some_⟩, ?_, decl'⟩
        obtain ⟨w, set, _⟩ := put_root_value written
        rw [stored, set, Store.root?_setRoot_other _ _ (by rw [at_]; exact fun h => nomatch h), kept k hk]
        exact ⟨[], names⟩
      obtain ⟨t₂, same, mem'⟩ := (back.typed H eq).binders o _ binder
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj same)
      obtain ⟨_, grows⟩ := T.grows H eq
      obtain ⟨_, rfl⟩ := Prod.mk.inj (grows.once o _ _ mem' root)
      exact ⟨t₁, typeUnder_walk (fun w hw => by
        rw [at_] at hw ⊢
        rw [dropped]
        exact (FrameStep.root?_drop_other _ _ (by intro _ eq; cases eq)).trans hw) under, good⟩
    · cases decl

theorem caller {g : Frame P} {rest : List (Frame P)}
    (T : Taken R m st f (g :: rest) u evs (.ret r) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: g :: rest, steps := st.steps + 1, windows := pendingWindows } f (g :: rest) (.ret r)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  have alone := ret_children hss
  have empty := ret_clean hss (by simp)
  have clean := ret_quiet T empty
  have unreceived := fun h => ret_unreceived hss h
  obtain ⟨y, wrote, eq, _, fits⟩ := applyControl_ret_cons hss
  have strands := congrArg Machine.strands eq
  rw [setStrand_strands, writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
    T.row.hM1s] at strands
  let N : Machine P := (M1.emit st.id (activationEnd M1 f.act)).dropActivation f.act
  have nstore : N.store = u.dropActivation f.act := by
    show (M1.emit st.id (activationEnd M1 f.act)).store.dropActivation f.act = _
    rw [Machine.emit_store, T.row.hM1]
  have dropped : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0)
    (fun o => (r.flatMap Owned.handles).count o) m N
      (says R hist' m₂.strands) := by
    have ends := T.moves.trans (.emit M1 st.id (activationEnd M1 f.act))
    refine (ends.trans (.drop (ends.unique T.unique) (T.count.out T.row.hmem (ends.weaken (fun _ h => h) (fun _ h => h)
      (d := fun o => (r.flatMap Owned.handles).count o) fun o => by simp [Control.carried_ret])) fun x v root => ?_)).weaken
        (fun _ h => h) (fun _ h => h) fun o => by simp [Control.carried_ret]
    rw [Machine.emit_store, T.row.hM1] at root
    exact clean x v root
  have moved : Moves R.order.home st.id st.holding [] [] [] (fun o => (r.flatMap Owned.handles).count o)
      (fun o => (r.flatMap Owned.handles).count o) m y (says R hist' m₂.strands) := by
    have wrote : writePairs N st.id ({ st with frames := f :: g :: rest, steps := st.steps + 1, windows := pendingWindows } : Strand P).writes
        (if !f.dests.isEmpty then (f.dests.map
          ({ st with frames := f :: g :: rest, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached).zip (r.map Held.owned)
          else []) = .ok y := wrote
    cases to : f.dests with
    | nil =>
      rw [to] at wrote
      have same : (Except.ok N : Except String (Machine P)) = .ok y := wrote
      rw [← Except.ok.inj same]
      exact dropped.weaken (fun _ h => h) (fun _ h => h) fun o => by
        have := no_work r (unreceived to) o
        omega
    | cons d ds =>
      have some_ : f.dests ≠ [] := by
        rw [to]
        exact List.cons_ne_nil _ _
      have len := fits some_
      rw [ite_eq_left (by rw [to]; rfl), show f.dests.map
        ({ st with frames := f :: g :: rest, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached = f.dests from
          (List.map_congr_left fun q _ => Strand.reached_nil
            (st := { st with frames := f :: g :: rest, steps := st.steps + 1, windows := pendingWindows }) T.row.hred q).trans (List.map_id _)] at wrote
      have saved := T.reach.savedResults T.live (strand?_of_nodup T.nodup T.row.hmem) T.row.hfr T.row.rf.point
        T.row.rf.body
      have target := writePairs_roots _ wrote
      have at' : ∀ w ∈ f.dests.zip (r.map Held.owned), w.1 ∈ f.dests := fun _ h => (List.of_mem_zip h).1
      -- each result has the type of the binding, or of the one place, that receives it
      have typed : ∀ w ∈ f.dests.zip (r.map Held.owned), ∀ s t : Store,
          (f.dests.zip (r.map Held.owned) = [w] → s = N.store) → s.put w.1 (some w.2) = some t →
          (says R hist' m₂.strands).holds s → (says R hist' m₂.strands).holds t := by
        rintro ⟨d, h⟩ hw s t only put before
        have put : s.put d (some h) = some t := put
        obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp hw
        obtain ⟨hd, hv⟩ := List.getElem?_zip_eq_some.mp at_
        have hd : f.dests[i]? = some d := hd
        have hv : (r.map Held.owned)[i]? = some h := hv
        rw [List.getElem?_map] at hv
        obtain ⟨v, from_r, held⟩ := Option.map_eq_some_iff.mp hv
        subst held
        obtain ⟨t₀, result, site⟩ := saved.2 i d hd
        have good : ∀ H, hist' = some H → GoodHeld R.tc H t₀ (.owned v) := fun H eq => T.returned eq result from_r
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, point, _, body, atNode, _, _, _, _, _, _, alt⟩ := site
        rcases alt with ⟨_, _, _, name, _, _, decl, place⟩ | ⟨_, _, _, last, _, ty, _⟩
        · refine says_put (fun H eq T' root => ?_) put before
          rw [place] at root ⊢
          have hg : g ∈ st.frames := by
            rw [T.row.hfr]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          have same := ((root_named T.reach back.names.1 T.row.hmem hg point root).decl body decl).1
          exact ⟨T', by simp [RowKept.walk, Place.binding], by rw [same]; exact good H eq⟩
        · have one : b.results = [t₀] := by
            have typed := (callsTyped_at T.reach.1.2.2.2.1 body (List.mem_of_getElem? atNode)
              (List.mem_of_getLast? last)).1
            simp only [evTyped, T.row.rf.body, ty, Bool.and_eq_true, beq_iff_eq] at typed
            exact typed.1.1.2
          obtain ⟨d', hds⟩ := List.length_eq_one_iff.mp ((saved.1.length some_).trans (by simp [one]))
          obtain ⟨v', hr⟩ := List.length_eq_one_iff.mp (len.trans (by simp [hds]))
          have all : f.dests.zip (r.map Held.owned) = [(d, .owned v)] := by
            rw [hds, hr] at hw ⊢
            have hw : (d, Held.owned v) ∈ [(d', Held.owned v')] := hw
            exact congrArg (fun z => [z]) (List.mem_singleton.mp hw).symm
          have from_ := only all
          subst from_
          rw [all] at wrote
          simp only [writePairs] at wrote
          split at wrote
          · rename_i made
            cases wrote
            refine T.received back (st' := { st with frames := g :: rest, steps := st.steps + 1, windows := pendingWindows }) (by
                rw [strands]
                exact List.mem_map.mpr ⟨st, T.row.hmem, by simp⟩) rfl (fun y hy c hc => by
                rw [strands] at hy
                rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy, _⟩
                · exact ⟨st, T.row.hmem, c, by rw [T.row.hfr]; exact List.mem_cons_of_mem _ hc, rfl⟩
                · exact ⟨y, hy, c, hc, rfl⟩) (List.mem_of_getElem? hd) (target _ hw)
              nstore put ?_ one good before
            rw [eq]
            exact (show y.store = _ from wrote_store made put)
          · cases wrote
      have all := dropped.trans (writes_into T.writes _ (dropped.unique T.unique) wrote (T.count.out T.row.hmem dropped)
        (fun w hw a x root => by
          have top : f ∈ st.frames := by
            rw [T.row.hfr]
            exact List.mem_cons_self
          have near := (StackOrder.destsBelow T.reach T.row.hmem f top w.1 (at' w hw)).1
          rw [root] at near
          exact near.1.trans (ExitHistory.frame_ids T.reach T.live T.row.hmem f top))
        (pairwise_zip _ _ (saved.1.distinct.imp fun ne => ov_overlaps_of_root ne))
        (fun w hw o => quiet_count (by
          rw [nstore]
          exact quiet_back (fun _ h => Store.root?_of_dropActivation h)
            (return_dest_quiet T.reach T.run T.running T.row.hfr rfl T.res (at' w hw) (target w hw))) o) typed)
      refine all.weaken (fun _ h => h) (fun _ h => h) fun o => ?_
      have same : (f.dests.zip (r.map Held.owned)).flatMap (·.2.handleList) = r.flatMap Owned.handles :=
        zip_handles _ _ len.symm
      show 0 + ((f.dests.zip (r.map Held.owned)).flatMap (·.2.handleList)).count o + (r.flatMap Owned.handles).count o =
        (r.flatMap Owned.handles).count o + ((r.flatMap Owned.handles).count o + 0)
      rw [same]
      omega
  have mv : Moves R.order.home st.id st.holding [] [] [] (fun o => (r.flatMap Owned.handles).count o)
      (fun o => (r.flatMap Owned.handles).count o) m m₂ (says R hist' m₂.strands) := by
    generalize says R hist' m₂.strands = Θ at moved ⊢
    rw [eq]
    exact (moved.trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun o => by simp
  refine T.count.one T.live T.nodup mv T.row.hmem rfl (by exact rfl) strands rfl (fun q => ?_) (fun _ h no => (no h).elim)
    (.empty T.row.hpend0) (fun _ h => by cases h) (fun q _ owes => (owes.not_empty T.row.hpend0).elim)
    (fun x hx _ c => ?_) (fun i hi => ?_) (.empty T.row.hpend0) back
    (T.linked (congrArg awaited T.row.hmode) fun _ hg => .inl hg) (fun _ _ _ h => .inl h)
    (fun _ _ => .empty T.row.hpend0)
  · rw [hands_plain T.nodup T.row.hmem (by exact rfl)
      (by rw [T.kids_eq, alone]; simp [kids, awaited, T.row.hmode]) (by exact rfl) (by exact fun _ => rfl) q]
  · rcases left_over T c with rfl | c
    · exfalso
      have hx : f.act ∈ y.store.acts := by
        rw [eq] at hx
        exact hx
      have kept : ∀ (ps : List (Place × Held)) (hs : List ObjId) (A B : Machine P),
          writePairs A st.id hs ps = .ok B → ∀ a ∈ B.store.acts, a ∈ A.store.acts := by
        intro ps
        induction ps with
        | nil =>
          intro hs A B ok a ha
          have ok : Except.ok A = Except.ok B := ok
          cases ok
          exact ha
        | cons p ps ih =>
          intro hs A B ok a ha
          simp only [writePairs] at ok
          split at ok
          · rename_i A' put
            have ha := ih hs A' B ok a ha
            simp only [lifecycleWrite] at put
            split at put
            · rename_i t _ hp
              cases put
              rw [Machine.emit_store] at ha
              obtain ⟨w, rfl, _⟩ := put_root_value hp
              cases w <;> exact ha
            · cases put
          · cases ok
      have mem := kept _ _ _ _ wrote _ hx
      have mem : f.act ∈ N.store.acts := mem
      rw [nstore] at mem
      exact (FrameStep.mem_drop.mp mem).2 rfl
    · exact .inl c
  · have hi : i ∈ awaited st.mode := hi
    rw [T.row.hmode] at hi
    cases hi

theorem last (T : Taken R m st f [] u evs (.ret r) M1 fn j b node hist hist' m₂) (inner : st.id ≠ [])
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := [f], steps := st.steps + 1, windows := pendingWindows } f [] (.ret r)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  have alone := ret_children hss
  have empty := ret_clean hss (by
    show (st.id.isEmpty && ([] : List (Frame P)).isEmpty) = false
    cases hi : st.id with
    | nil => exact (inner hi).elim
    | cons _ _ => rfl)
  have clean := ret_quiet T empty
  have childless : kids st = [] := by rw [T.kids_eq, alone]; rfl
  rcases ret_done hss inner with ⟨res, eq, out⟩ | ⟨walk, M, to, release_, work, wrote, eq⟩
  · -- the strand completes, and its join takes the result
    have ends : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun o => (r.flatMap Owned.handles).count o) m
        (M1.lastReturn st.id f.act) (says R hist' m₂.strands) ∧ ((M1.lastReturn st.id f.act).store = u ∨
          (M1.lastReturn st.id f.act).store = u.dropActivation f.act) := by
      rcases Machine.lastReturn_cases M1 st.id f.act with ⟨_, same⟩ | ⟨_, same⟩
      · rw [same]
        exact ⟨by simpa [Control.carried_ret] using T.moves, .inl T.row.hM1⟩
      · rw [same]
        have ends := T.moves.trans (.emit M1 st.id (activationEnd M1 f.act))
        refine ⟨(ends.trans (.drop (ends.unique T.unique) (T.count.out T.row.hmem (ends.weaken (fun _ h => h)
          (fun _ h => h) (d := fun o => (r.flatMap Owned.handles).count o)
          fun o => by simp [Control.carried_ret])) fun x v root => ?_)).weaken
            (fun _ h => h) (fun _ h => h) fun o => by simp [Control.carried_ret], .inr ?_⟩
        · rw [Machine.emit_store, T.row.hM1] at root
          exact clean x v root
        · rw [Machine.dropActivation_store, Machine.emit_store, T.row.hM1]
    obtain ⟨mv, left⟩ := ends
    have store : m₂.store = (M1.lastReturn st.id f.act).store := by rw [eq]; rfl
    have strands := congrArg Machine.strands eq
    rw [setStrand_strands, Machine.lastReturn_strands, T.row.hM1s] at strands
    have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0)
      (fun o => (r.flatMap Owned.handles).count o) m m₂
        (says R hist' m₂.strands) := by
      generalize says R hist' m₂.strands = Θ at mv ⊢
      rw [eq]
      exact (mv.trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun o => by simp
    refine T.count.one T.live T.nodup mv T.row.hmem rfl (by exact rfl) strands rfl (fun q => ?_) (fun _ h no => (no h).elim)
      (.empty T.row.hpend0) (fun _ h => by cases h) (fun q _ owes => (owes.not_empty T.row.hpend0).elim)
      (fun x hx _ c => ?_) (fun i hi => ?_) (.empty T.row.hpend0) back
      (T.linked (congrArg awaited T.row.hmode) fun _ hg => by cases hg)
      (fun H hist_ v result => .inr fun a x to link t root => by
        have some_ : res = some v := result
        rcases out with ⟨_, none_, _⟩ | ⟨_, res_, len⟩
        · rw [none_] at some_
          cases some_
        · obtain ⟨w, only⟩ := List.length_eq_one_iff.mp len
          rw [res_, only] at some_
          obtain rfl := Option.some.inj some_
          exact T.joined back hist_ to link (by simp [only]) root) (fun _ _ => .empty T.row.hpend0)
    · obtain ⟨st', def_⟩ : ∃ y : Strand P, y = { st with
          frames := [], steps := st.steps + 1, windows := pendingWindows, completed := true, result := res } := ⟨_, rfl⟩
      have id : st'.id = st.id := by rw [def_]
      have nil : m.strands ++ [] = m.strands := List.append_nil _
      have same : (kids st').Perm (kids st) := by
        rw [childless, def_]
        simp [kids, awaited, T.row.hmode]
      have keep := claimed_keep T.nodup T.row.hmem id same
      have all := hands_set (extra := []) (st' := st') (by rw [nil]; exact T.nodup) T.row.hmem id
        (fun _ h => by cases h) (fun y _ _ => by rw [nil]; exact (keep y.id).symm) q
      rw [nil] at all
      have mine : st'.id ∈ claimed (setL m.strands st') := by
        rw [id]
        exact (keep _).mpr (T.joins.later st T.row.hmem T.going inner)
      have before : part (claimed m.strands) st q = mark st q := by simp [part, T.result, heldCount]
      have after : part (claimed (setL m.strands st')) st' q = heldCount q res + mark st q := by
        unfold part
        rw [ite_eq_left mine]
        subst def_
        rfl
      have count : heldCount q res = (r.flatMap Owned.handles).count q := by
        rcases out with ⟨_, none_, idle⟩ | ⟨_, some_, len⟩
        · rw [none_, no_work r idle q]
          rfl
        · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp len
          rw [some_]
          simp [heldCount, Held.handleList]
      rw [before, after] at all
      have sum : hands (setL m.strands st') q + 0 + 0 =
          hands m.strands q + 0 + (r.flatMap Owned.handles).count q := by omega
      rw [def_] at sum
      exact sum
    · rcases left_over T c with rfl | ⟨_, h, _⟩
      · rcases left with left | left
        · refine .inr (.inr ⟨rfl, ?_⟩)
          rw [store, left]
          exact clean
        · rw [store, left] at hx
          exact ((FrameStep.mem_drop.mp hx).2 rfl).elim
      · cases h
    · have hi : i ∈ awaited st.mode := hi
      rw [T.row.hmode] at hi
      cases hi
  · -- the strand releases its result before it completes
    obtain ⟨_, fn', b', t, last, body, result, rfl⟩ := T.joins.walk st T.row.hmem T.going walk release_
    rw [T.row.hfr] at last
    obtain ⟨v, rfl, fit⟩ := return_one T.reach T.running T.res last body result
    have wrote : lifecycleWrite M1 st.id ({ st with frames := [f], steps := st.steps + 1, windows := pendingWindows } : Strand P).writes
        (discardedResultPlace f.act) (.owned v) = .ok M := wrote
    have spare : Quiet M1.store (discardedResultPlace f.act) := by
      intro h get
      rw [T.row.hM1] at get
      exact clean "%spawn-result" h get
    have put := T.write T.moves wrote (fun a x root => T.act_of (y := "%spawn-result") rfl root) spare
      (fun t put before => T.binding back (x := "%spawn-result") (fun _ _ t named => (T.unnamed named).elim) put before)
    have strands := congrArg Machine.strands eq
    rw [setStrand_strands, lifecycleWrite_strands wrote, T.row.hM1s] at strands
    have get : m₂.store.get? (discardedResultPlace f.act) = some (.owned v) := by
      rw [eq]
      show M.store.get? _ = _
      simp only [lifecycleWrite] at wrote
      split at wrote
      · rename_i t _ hp
        cases wrote
        rw [Machine.emit_store]
        exact StateProof.get?_put_self hp
      · cases wrote
    have mv : Moves R.order.home st.id st.holding [] [] [] (fun o => v.handles.count o)
      (fun o => v.handles.count o) m m₂
        (says R hist' m₂.strands) := by
      generalize says R hist' m₂.strands = Θ at put ⊢
      rw [eq]
      exact (put.trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun o => by
        simp [Control.carried_ret, Held.handleList]
    have exact_ : Visits (releaseWalk R.tc t v) v := ReleaseWalks.releaseWalk_perm (cells_lawful T.reach) fit
    refine T.count.one T.live T.nodup mv T.row.hmem rfl (by exact rfl) strands rfl (fun q => ?_) (fun _ h no => (no h).elim)
      ⟨?_, fun p hp => ?_⟩ (fun _ h => by cases h) (fun q _ owes => (owes.not_empty T.row.hpend0).elim)
      (fun x _ _ c => ?_) (fun i hi => ?_) (.none rfl) back
      (T.linked (congrArg awaited T.row.hmode) fun _ hg => by cases hg) (fun _ _ _ h => .inl h)
      (fun _ _ _ _ due => by
        have due : _ ∈ [Pending.release (discardedResultPlace f.act) (releaseWalk R.tc t), .drop f.act] := due
        simp at due)
    · rw [hands_plain T.nodup T.row.hmem (by exact rfl)
        (by rw [childless]; simp [kids, awaited, T.row.hmode]) (by exact rfl) (by exact fun _ => rfl) q]
    · show StrandCount.Ready (Edged R m₂) R.order.home st.id m₂.store
        [.release (discardedResultPlace f.act) (releaseWalk R.tc t), .drop f.act]
      refine ⟨fun a x root => ⟨T.act_of (y := "%spawn-result") rfl root, fun _ => by rw [get]; rfl, fun w hw => ?_,
        fun _ t _ put => ⟨T.act, fun _ x v root => ?_, trivial⟩⟩, fun away => (away f.act "%spawn-result" rfl).elim⟩
      · rw [get] at hw
        obtain rfl := Held.owned.inj (Option.some.inj hw)
        exact exact_
      · -- the result was the one binding of the activation that owned anything
        have wiped : m₂.store.setRoot (.binding f.act "%spawn-result") none = t := Option.some.inj put
        rw [← wiped] at root
        by_cases same : x = "%spawn-result"
        · rw [same, Store.root?_setRoot_self] at root
          cases root
        · have ne : Root.binding f.act x ≠ .binding f.act "%spawn-result" := fun h => same (Root.binding.inj h).2
          rw [Store.root?_setRoot_other _ _ ne, eq] at root
          have root : M.store.root? (.binding f.act x) = some v := root
          simp only [lifecycleWrite] at wrote
          split at wrote
          · rename_i N _ hp
            cases wrote
            have filled : M1.store.setRoot (.binding f.act "%spawn-result") (some (.owned _)) = N := Option.some.inj hp
            rw [Machine.emit_store] at root
            have root : N.root? (.binding f.act x) = some v := root
            rw [← filled, Store.root?_setRoot_other _ _ ne, T.row.hM1] at root
            exact clean x v root
          · cases wrote
    · have hp : p ∈ [Pending.release (discardedResultPlace f.act) (releaseWalk R.tc t), .drop f.act] := hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inl ⟨f.act, "%spawn-result", rfl⟩
      · rw [List.mem_singleton.mp hp]
        trivial
    · rcases left_over T c with rfl | ⟨_, h, _⟩
      · exact .inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self))
      · cases h
    · have hi : i ∈ awaited st.mode := hi
      rw [T.row.hmode] at hi
      cases hi

/-- The execution ends with the handles the entry carried in its status. -/
theorem ended {k : ObjId → Nat} {n : Machine P} {v : Option Held} (h : Count R k m hist) (live : m.ended = none)
    (objects : n.objects = m.objects) (store : n.store = m.store) (walks : n.walks = m.walks)
    (strands : n.strands = m.strands) (source : n.endedByHost = m.endedByHost) (ended : n.ended = v)
    (more : m.trace.toList <+: n.trace.toList) (sum : ∀ o, heldCount o v = k o) (final : Returned R n) :
    Count R (fun _ => 0) n hist := by
  cases n
  cases m
  simp only at objects store walks strands source ended live
  subst objects store walks strands source ended live
  have shift : ∀ a b k h : Nat, h = k → a + b + 0 + k = a + b + h + 0 := by
    intro a b k h eq
    omega
  exact {
    registry := ⟨h.registry.state, h.registry.registered, h.registry.plain, h.registry.bare⟩
    active := h.active
    shared := h.shared
    balance := fun o => (h.balance o).trans (shift _ _ _ _ (sum o))
    visits := h.visits
    queue := fun y hy => ⟨ready_sub (fun edge => edge.back more) (h.queue y hy).ready fun _ _ _ => rfl, fun p hp => ((h.queue y hy).items p hp).keep (fun _ s => s)
      (fun _ _ w => w) fun _ ob here => ⟨ob, here, rfl⟩⟩
    due := h.due
    cover := h.cover
    wait := h.wait
    binders := h.binders
    program := h.program
    final := fun _ => final
    live := h.live
    once := h.once
    released := h.released
    typed := fun H eq => ⟨(h.typed H eq).roots, (h.typed H eq).binders, (h.typed H eq).results,
      (h.typed H eq).delivers⟩ }

/-- A strand whose last frame returns holds no object: no atomic statement is
open at a return. -/
theorem ret_holding (T : Taken R m st f [] u evs (.ret r) M1 fn j b node hist hist' m₂) : st.holding = [] := by
  obtain ⟨_, s0, r0, last⟩ := T.row.rf.edge
  have sh := (hold_inv T.reach).sh st T.row.hmem
  rw [T.row.hfr] at sh
  simp only [ExitFacts.stackHolding] at sh
  obtain ⟨fn', j', b', hn, hb, sh⟩ := sh
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (T.row.rf.point.symm.trans hn))
  obtain rfl := Option.some.inj (T.row.rf.body.symm.trans hb)
  split at sh
  · split at sh
    · exact sh.elim
    · exact sh
    · rename_i x eq
      exact ((T.row.rf.quiet x eq (Ev.ret s0 r0) (List.mem_of_getLast? last)).2 s0 r0 rfl).elim
  · exact sh

theorem root (T : Taken R m st f [] u evs (.ret r) M1 fn j b node hist hist' m₂) (outer : st.id = [])
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := [f], steps := st.steps + 1, windows := pendingWindows } f [] (.ret r)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  have alone := ret_children hss
  have began : lastFn R.nodeOf st.frames = some fn := by
    rw [T.row.hfr]
    exact lastFn_single T.row.rf.point
  obtain rfl := T.joins.entry st T.row.hmem T.going outer fn began
  have few : r.length ≤ 1 := by
    have takes : entryReturnsOne R.prog = true := T.reach.1.2.2.2.2.2.2.2.2.2.2.1.2
    have one : b.results.length ≤ 1 := by simpa [entryReturnsOne, T.row.rf.body] using takes
    rcases return_length T.reach T.running T.res (by rw [T.row.rf.point]; rfl) T.row.rf.body with len | ⟨_, len⟩ <;> omega
  have eq := ret_root hss outer
  have store : m₂.store = M1.store := by rw [eq, Machine.emit_store]
  have strands : m₂.strands = M1.strands := by rw [eq, Machine.emit_strands]
  have fields : m₂.objects = M1.objects ∧ m₂.walks = M1.walks ∧ m₂.endedByHost = M1.endedByHost ∧
      m₂.ended = some (.owned (r.head?.getD .unit)) := by
    rw [eq]
    unfold Machine.emit
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have more : M1.trace.toList <+: m₂.trace.toList := by
    rw [eq]
    unfold Machine.emit
    split
    · simp
    · exact List.prefix_refl _
  have carried : Count R (fun o => (r.flatMap Owned.handles).count o) M1 hist' := by
    refine T.count.same T.live T.nodup (by rw [← strands]; simpa [Control.carried_ret] using T.moves) T.row.hmem rfl rfl
      (by rw [T.row.hM1s, setL_self T.nodup T.row.hmem]) rfl rfl (.refl _) (fun o => ?_) (fun _ h => h) T.row.hpend0
      T.row.hpend0 T.going (fun g hg => ⟨g, hg, rfl⟩) (fun i hi => by rw [T.row.hmode] at hi; cases hi) ?_
      (fun _ _ h => h)
    · show _ + (r.flatMap Owned.handles).count o + 0 = _ + 0 + (r.flatMap Owned.handles).count o
      omega
    · exact ⟨StatementBindings.back_congr back.names strands.symm store.symm,
        fun x hx => back.homes x (strands ▸ hx), fun edge => edge.back T.trace,
        fun y hy ne owes a ha eq => store ▸ back.stays y hy ne owes a ha eq, fun H eq =>
          ⟨fun r t root => (back.typed H eq).roots r t (strands ▸ root), fun o d h =>
            (back.typed H eq).binders o d (StatementBindings.names_congr strands.symm store.symm h),
            fun y hy v result a x to link t root =>
              (back.typed H eq).results y hy v result a x to link t (strands ▸ root), (back.typed H eq).delivers⟩⟩
  refine ended carried (T.moves.ended.trans T.live) fields.1 store fields.2.1 strands fields.2.2.1 fields.2.2.2
    more (fun o => ?_) (fun y hy id => ?_)
  · match r, few with
    | [], _ => rfl
    | [v], _ => simp [heldCount, Held.handleList]
    | _ :: _ :: _, few => simp at few
  · rw [strands, T.row.hM1s] at hy
    have same : y = st := strand_eq_of_id T.reach hy T.row.hmem (id.trans outer.symm)
    rw [same]
    refine ⟨T.row.hpend0, by rw [T.kids_eq, alone]; rfl, T.row.hmode, ret_holding T, f, T.row.hfr, m, st.id, st, evs, r, T.reach, T.running, ?_⟩
    rw [store, T.row.hM1]
    exact T.res

/-- A row and its control keep the count of handles, but for a host call that
ends the execution, of which `CountHost.ended` speaks. -/
theorem control {ctl : Control P} (exits : R.ExitsWalkTheirTypeAt m)
    (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂)
    (bare : ctl.hostHandles R.env f.origin (m.counts f.origin) u = [])
    (stays : ∀ name args status dest, ctl ≠ .endExecution name args status dest)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers ctl
      accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  cases ctl with
  | goto n => exact goto T hss back
  | scopeExit es rs n => exact scopeExit exits T hss back
  | call entry args dests resume => exact call T hss back
  | tail entry args rel => exact tail exits T hss back
  | ret r =>
    cases callers with
    | cons g rest => exact caller T hss back
    | nil =>
      by_cases outer : st.id = []
      · exact root T outer hss back
      · exact last T outer hss back
  | create kind w v dest n =>
    exact create T hss back
  | start entry args dest n walk => exact start T hss back
  | join n => exact join T hss back
  | joinOne dest n => exact joinOne T hss back
  | share o dest n => exact share T hss back
  | close handle dest n => exact close T hss back
  | atomicBegin o hd n => exact atomicBegin T hss back
  | atomicEnd n => exact atomicEnd T hss back
  | input dest n => exact CountHost.input T bare hss back
  | host name args waits dest writes n => exact CountHost.host T bare hss back
  | endExecution name args status dest => exact (stays name args status dest rfl).elim
  | _ => exact False.elim T.row.rf.edge

end CountControls
end Kernel
