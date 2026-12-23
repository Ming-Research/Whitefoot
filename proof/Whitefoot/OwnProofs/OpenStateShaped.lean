import Whitefoot.OwnProofs.ExitHolding
import Whitefoot.OwnProofs.ExitSeparate
import Whitefoot.OwnProofs.OpenStateRootTyped
import Whitefoot.OwnProofs.RowShape
import Whitefoot.OwnProofs.Suspended
import Whitefoot.OwnProofs.WaitingCreate

/-!
# The state of an open statement on entry to a row

An object a strand holds has a state of the type its open statement's binding
declares, every part filled but the places the frames called from inside the
statement write on their return (`OpenFit`). It holds of every machine of an
agreed run (`openFit`), by induction on the run:

* a guard takes effect on a state of that type (`SharedStates`);
* the row of the frame the statement is open in leaves such a state, but at the
  place its call returns to (`openStateFit`);
* the row of a frame called from inside the statement keeps the shape of a
  place that is in no root of its own activation (`RowEdits.kept_fit`), with
  the agreement of the frames that wait below it (`suspendedFramesAgree`);
* a return fills the place its frame was called for (`CallFill.fill`);
* no other step writes the state of an object a strand holds.

On entry to a row of the frame the statement is open in no frame is above it,
so no place is left out: `openStateShapedOnEntry`. With it the first boundary
of every row is shaped (`rowShapeStart`).
-/

namespace Kernel
namespace OpenStates

open ExitFacts BinderSet Pr Strands ControlSame Hold

/-! ## Writes at another root -/

section Apart

open RootKept

variable {P : Type} {r : Root}

theorem lifecycle_put {m m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place} {v : Held}
    (h : lifecycleWrite m s holding dest v = .ok m') : m.store.put dest (some v) = some m'.store := by
  simp only [lifecycleWrite] at h
  split at h
  · rename_i t hd hp
    cases h
    rw [Machine.emit_store]
    exact hp
  · cases h

theorem lifecycle_apart {m m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place} {v : Held}
    (h : lifecycleWrite m s holding dest v = .ok m') (off : dest.root ≠ r) : Same r m.store m'.store :=
  put_same (lifecycle_put h) off

theorem pairs_apart {s : StrandId} {holding : List ObjId} :
    ∀ (pairs : List (Place × Held)) (m u : Machine P), writePairs m s holding pairs = .ok u →
      (∀ pv ∈ pairs, pv.1.root ≠ r) → Same r m.store u.store
  | [], m, u, h, _ => by
    simp only [writePairs] at h
    cases h
    exact Same.refl _ _
  | (p, v) :: rest, m, u, h, off => by
    cases h1 : lifecycleWrite m s holding p v with
    | error e => simp [writePairs, h1] at h
    | ok m1 =>
      simp only [writePairs, h1] at h
      exact (lifecycle_apart h1 (off (p, v) List.mem_cons_self)).trans
        (pairs_apart rest m1 u h fun pv mem => off pv (List.mem_cons_of_mem _ mem))

theorem create_apart {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (h : create m s holding o kind walk value dest = .ok m') (new : r ≠ kind.root o) (off : dest.root ≠ r) :
    Same r m.store m'.store := by
  simp only [create] at h
  refine Same.trans ?_ (lifecycle_apart h off)
  rw [Machine.emit_store]
  exact setRoot_same _ _ new

theorem share_apart {m u : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {dest : Place}
    (h : Kernel.share m s holding o dest = .ok u) (off : dest.root ≠ r) : Same r m.store u.store := by
  simp only [Kernel.share] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (refine Same.trans ?_ (lifecycle_apart h off)
       rw [Machine.emit_store]
       exact Same.refl _ _)

theorem release_apart {walk : Owned → List ObjId} {m u : Machine P} {pend : List Pending} {p : Place}
    {s : StrandId} (h : Kernel.release walk m s p = .ok (u, pend)) (off : p.root ≠ r) :
    Same r m.store u.store := by
  unfold Kernel.release at h
  split at h
  · rename_i v t hg hp
    have ht : Same r m.store t := put_same hp off
    repeat' split at h
    all_goals first
      | (rw [RootsExist.handles h]; simp only [Machine.emit_store]; exact ht)
      | (cases h; rw [Machine.emit_store]; exact ht)
  · cases h

theorem results_apart {s : StrandId} {sr : StrandReach} :
    ∀ (ids : List StrandId) (m u : Machine P), joinResults m s sr ids = .ok u →
      (∀ i ∈ ids, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
        (d.redirectBy sr.redirect).root ≠ r) → Same r m.store u.store
  | [], m, u, h, _ => by
    simp only [joinResults] at h
    cases h
    exact Same.refl _ _
  | i :: ids, m, u, h, off => by
    simp only [joinResults] at h
    have rest : ∀ (m1 : Machine P), Same r m.store m1.store → m1.strands = m.strands →
        joinResults m1 s sr ids = .ok u → Same r m.store u.store := by
      intro m1 s1 hst hj
      refine s1.trans (results_apart ids m1 u hj ?_)
      intro j hj' x hx
      rw [hst] at hx
      exact off j (List.mem_cons_of_mem _ hj') x hx
    cases hx : m.strand? i with
    | none =>
      simp only [hx] at h
      exact rest m (Same.refl _ _) rfl h
    | some x =>
      simp only [hx] at h
      have xm : x ∈ m.strands := List.mem_of_find?_eq_some hx
      have xi : x.id = i := by simpa using List.find?_some hx
      cases hd : x.resultTo with
      | none =>
        simp only [hd] at h
        exact rest m (Same.refl _ _) rfl h
      | some d =>
        cases hv : x.result with
        | none => (simp only [hd, hv] at h) <;> cases h
        | some v =>
          simp only [hd, hv] at h
          cases h3 : lifecycleWrite m s sr.writeHolding (d.redirectBy sr.redirect) v with
          | error err => (simp only [h3] at h) <;> cases h
          | ok m3 =>
            simp only [h3] at h
            exact rest m3 (lifecycle_apart h3 (off i List.mem_cons_self x xm xi d hd))
              (lifecycleWrite_strands h3) h

variable {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

theorem return_apart {rs : List Owned}
    (h : applyControl env m1 st f callers (.ret rs) accs eff = .next m₂ e) (red : st.redirect = [])
    (own : ∀ y, r ≠ Root.binding f.act y) (off : ∀ p ∈ f.dests, p.root ≠ r) : Same r m1.store m₂.store := by
  have pairs : ∀ pv ∈ (if (!f.dests.isEmpty) = true then
      (f.dests.map st.reached).zip (rs.map Held.owned) else []), pv.1.root ≠ r := by
    intro pv mem
    split at mem
    · obtain ⟨at1, _⟩ := List.of_mem_zip mem
      obtain ⟨d, hd, eq⟩ := List.mem_map.mp at1
      rw [← eq, Strand.reached_nil red]
      exact off d hd
    · simp at mem
  simp only [applyControl] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       refine Same.of_eq ?_
       first | rfl | (simp only [setStrand_store, Machine.emit_store]; done))
    | (rename_i hw
       cases h
       simp only [setStrand_store]
       exact lifecycle_apart hw fun eq => own _ eq.symm)
    | (cases h
       simp only [setStrand_store]
       have wrote := pairs_apart _ _ _ ‹writePairs _ _ _ _ = .ok _› pairs
       refine Same.trans ?_ wrote
       rw [Machine.dropActivation_store, Machine.emit_store]
       exact dropActivation_same _ _ own)
    | (cases h
       simp only [setStrand_store, Machine.lastReturn_store]
       split
       · exact Same.refl _ _
       · exact dropActivation_same _ _ own)
    | (exfalso; simp_all)

/-- A return to a caller ends the activation, writes the results to the
frame's destinations, as many as it has if it has any, and goes on with the
caller on top. -/
theorem return_caller {n n' : Machine P} {x : Strand P} {g : Frame P} {rest : List (Frame P)}
    {results : List Owned}
    (h : applyControl env n x f (g :: rest) (.ret results) accs eff = .next n' e) :
    ∃ y, writePairs ((n.emit x.id (activationEnd n f.act)).dropActivation f.act) x.id x.writes
        (if !f.dests.isEmpty then (f.dests.map x.reached).zip (results.map Held.owned) else []) = .ok y ∧
      n' = y.setStrand { x with frames := g :: rest } ∧
      (f.dests ≠ [] → results.length = f.dests.length) := by
  simp only [applyControl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i length
  split at h
  · cases h
  split at h
  · first | cases h | simp at h
  split at h
  · rename_i y hw
    cases h
    refine ⟨y, hw, rfl, fun some => ?_⟩
    cases hd : f.dests with
    | nil => exact absurd hd some
    | cons d ds => simpa [hd] using length
  · cases h

end Apart

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-! ## The shape of the states a stack holds -/

/-- Frame `g` is inside a statement whose binding is declared a reference to
type `t`. -/
def OpenAs (R : Realized C P Ty) (g : Frame P) (t : Ty) : Prop :=
  ∃ fn j b x, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.hasAtomic = true ∧
    (b.opensOnEntry[j]?).bind id = some (some x) ∧ b.decl? x = some (t, .ref)

/-- In store `s` the state of each object of `objects` has the type the frame
of `frames` that is inside a statement gives it, but at the places `holes` and
those the frames above that one write on their return. -/
def StatesFit (R : Realized C P Ty) (s : Store) (frames : List (Frame P)) (objects : List ObjId)
    (holes : List Place) : Prop :=
  ∀ younger g older, frames = younger ++ g :: older → ∀ t, OpenAs R g t → ∀ o ∈ objects,
    holdsFitExcept R.tc s t ⟨.state o, []⟩ (holes ++ younger.flatMap (·.dests)) = true

/-- The state of every object a strand holds has its statement's type, but at
the places the frames called from inside the statement write on their return. -/
def OpenFit (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, StatesFit R m.store y.frames y.holding []

theorem fit_same {tc : TypeCells Ty} {s s' : Store} {t : Ty} {o : ObjId} {L : List Place}
    (same : RootKept.Same (.state o) s s') (h : holdsFitExcept tc s t ⟨.state o, []⟩ L = true) :
    holdsFitExcept tc s' t ⟨.state o, []⟩ L = true := by
  have read : s'.get? ⟨.state o, []⟩ = s.get? ⟨.state o, []⟩ := StateProof.get?_of_same_root _ same
  unfold holdsFitExcept at h ⊢
  rw [read]
  exact h

/-- Places at other roots leave nothing of a state out. -/
theorem fit_drop {tc : TypeCells Ty} {s : Store} {t : Ty} {o : ObjId} {E L : List Place}
    (off : ∀ q ∈ E, q.root ≠ .state o) (h : holdsFitExcept tc s t ⟨.state o, []⟩ (E ++ L) = true) :
    holdsFitExcept tc s t ⟨.state o, []⟩ L = true := by
  have away : exemptUnder ⟨.state o, []⟩ E = [] := by
    unfold exemptUnder
    refine List.filterMap_eq_nil_iff.mpr fun q hq => ?_
    have outer : (⟨.state o, []⟩ : Place).covers q = false :=
      Bool.eq_false_iff.mpr fun c => off q hq (ov_covers_iff.mp c).1
    have inner : q.covers ⟨.state o, []⟩ = false :=
      Bool.eq_false_iff.mpr fun c => off q hq (ov_covers_iff.mp c).1.symm
    simp [outer, inner]
  have eq : exemptUnder ⟨.state o, []⟩ (E ++ L) = exemptUnder ⟨.state o, []⟩ L := by
    have split : exemptUnder ⟨.state o, []⟩ (E ++ L) =
        exemptUnder ⟨.state o, []⟩ E ++ exemptUnder ⟨.state o, []⟩ L := List.filterMap_append
    rw [split, away, List.nil_append]
  unfold holdsFitExcept at h ⊢
  rw [eq] at h
  exact h

theorem statesFit_none {s : Store} {frames : List (Frame P)} {holes : List Place} :
    StatesFit R s frames [] holes := fun _ _ _ _ _ _ o ho => by cases ho

theorem statesFit_same {s s' : Store} {frames : List (Frame P)} {objects : List ObjId} {holes : List Place}
    (same : ∀ o ∈ objects, RootKept.Same (.state o) s s') (h : StatesFit R s frames objects holes) :
    StatesFit R s' frames objects holes :=
  fun younger g older eq t opened o ho => fit_same (same o ho) (h younger g older eq t opened o ho)

theorem statesFit_drop {s : Store} {frames : List (Frame P)} {objects : List ObjId} {holes : List Place}
    (off : ∀ q ∈ holes, ∀ o, q.root ≠ .state o) (h : StatesFit R s frames objects holes) :
    StatesFit R s frames objects [] := fun younger g older eq t opened o ho => by
  have fit := fit_drop (fun q hq => off q hq o) (h younger g older eq t opened o ho)
  exact fit

/-- Another frame for the head, of the same saved places and inside a
statement only where the head was. -/
theorem statesFit_head {s : Store} {f f' : Frame P} {callers : List (Frame P)} {objects : List ObjId}
    {holes : List Place} (dests : f'.dests = f.dests) (back : ∀ t, OpenAs R f' t → OpenAs R f t)
    (h : StatesFit R s (f :: callers) objects holes) : StatesFit R s (f' :: callers) objects holes := by
  intro younger g older eq t opened o ho
  cases younger with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact h [] f _ rfl t (back t opened) o ho
  | cons y younger =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    have fit := h (f :: younger) g older rfl t opened o ho
    simpa only [List.flatMap_cons, dests] using fit

/-- A new frame at the first node of its function is inside no statement: the
places its call left out are now the ones it writes on its return. -/
theorem statesFit_push {s : Store} {c : Frame P} {frames : List (Frame P)} {objects : List ObjId}
    (closed : ∀ t, ¬ OpenAs R c t) (h : StatesFit R s frames objects c.dests) :
    StatesFit R s (c :: frames) objects [] := by
  intro younger g older eq t opened o ho
  cases younger with
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    exact (closed t opened).elim
  | cons y younger =>
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    have fit := h younger g older tail t opened o ho
    simpa only [List.flatMap_cons, List.nil_append] using fit

theorem openAs_back {f f' : Frame P} {fn j k : Nat} {b : Body Ty}
    (h1 : R.nodeOf f.point = some (fn, j)) (h1' : R.nodeOf f'.point = some (fn, k))
    (hb : R.prog[fn]? = some b)
    (hlab : b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id) (t : Ty)
    (h : OpenAs R f' t) : OpenAs R f t := by
  obtain ⟨fn', j', b', x, point, body, atomic, label, decl⟩ := h
  rw [h1'] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [hb] at body
  obtain rfl := Option.some.inj body
  exact ⟨fn, j, b, x, h1, hb, atomic, (hlab atomic).symm.trans label, decl⟩

theorem not_openAs_zero {c : Frame P} {fn : Nat} {b : Body Ty} (hc : R.nodeOf c.point = some (fn, 0))
    (hb : R.prog[fn]? = some b) (t : Ty) : ¬ OpenAs R c t :=
  fun ⟨fn', j', b', x, point, body, atomic, label, _⟩ =>
    not_open_zero hc hb (x := x) ⟨fn', j', b', point, body, atomic, label⟩

/-- A frame inside a statement holds the one object of its strand, its
binding names that object, and no frame above it is inside a statement. -/
theorem holding_split {store : Store} : ∀ (younger : List (Frame P)) {g : Frame P} {older : List (Frame P)}
    {objects : List ObjId}, stackHolding R store (younger ++ g :: older) objects → ∀ {x : String}, OpenAt R g x →
    ∃ o, objects = [o] ∧ store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩) ∧
      ∀ k ∈ younger, ∀ y, ¬ OpenAt R k y
  | [], g, older, objects, h, x, opened => by
    obtain ⟨fn, j, b, h1, h2, ha, hl⟩ := opened
    obtain ⟨o, eq, root, _⟩ := (sh_cons_open h1 h2 ha hl).mp h
    exact ⟨o, eq, root, fun k hk => by cases hk⟩
  | k :: younger, g, older, objects, h, x, opened => by
    have closed : ∀ y, ¬ OpenAt R k y := by
      intro y hy
      obtain ⟨fn, j, b, h1, h2, ha, hl⟩ := hy
      obtain ⟨_, _, _, rest⟩ := (sh_cons_open h1 h2 ha hl).mp h
      obtain ⟨o, eq, _⟩ := holding_split younger rest opened
      cases eq
    obtain ⟨o, eq, root, above⟩ := holding_split younger (sh_pop h closed) opened
    refine ⟨o, eq, root, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact closed
    · exact above k' hk'

/-- A stack that has the frame a held object's statement is open in gives the
object's state the type the statement's binding declares. -/
theorem state_type (reach : R.Reached m) {st : Strand P} (mem : st ∈ m.strands)
    (holds : stackHolding R m.store st.frames st.holding) {gs younger older : List (Frame P)} {g : Frame P}
    (sub : ∀ k ∈ gs, k ∈ st.frames) (here : g ∈ gs) (split : st.frames = younger ++ g :: older) {t : Ty}
    (opened : OpenAs R g t) {o : ObjId} (ho : o ∈ st.holding) :
    R.rootTy gs m.store (.state o) = some t := by
  obtain ⟨fn, j, b, x, point, body, atomic, label, decl⟩ := opened
  rw [split] at holds
  obtain ⟨o', objects, saved, _⟩ := holding_split younger holds ⟨fn, j, b, point, body, atomic, label⟩
  rw [objects] at ho
  obtain rfl := List.mem_singleton.mp ho
  have binder : x ∈ b.atomicBinders := BinderSet.label_binder j (Pr.label_lt label) x label
  have own : StatementBindings.BinderNames R m o (some (t, .ref)) :=
    ⟨g, b, x, ⟨st, mem, sub g here, fn, j, point, body, binder⟩, saved, decl⟩
  have alike := (StatementBindings.bindersTyped_reached reach).agree o
  cases found : R.rootTy gs m.store (.state o) with
  | some u =>
    have eq := alike _ _ (WaitingKept.named_binder mem sub found) own
    exact congrArg some (Prod.mk.inj (Option.some.inj eq)).1
  | none =>
    exfalso
    simp only [Realized.rootTy, stackRootTy] at found
    have gives := List.findSome?_eq_none_iff.mp found g here
    simp only [point, body, Option.bind_some] at gives
    cases hf : b.atomicBinders.find?
        (fun y => m.store.root? (.binding g.act y) == some (.ref ⟨.state o, []⟩)) with
    | none =>
      have off := List.find?_eq_none.mp hf x binder
      simp [saved] at off
    | some y =>
      have named : m.store.root? (.binding g.act y) = some (.ref ⟨.state o, []⟩) := by
        simpa using List.find?_some hf
      have eq := alike _ _ ⟨g, b, y, ⟨st, mem, sub g here, fn, j, point, body, List.mem_of_find?_eq_some hf⟩,
        named, rfl⟩ own
      simp [hf, eq] at gives

/-- Each frame of a stack whose frames wait in agreement has a result type
for the places it writes on its return, and they are ready for it. -/
theorem pending_of_suspended {x : Machine P} {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (top : Frame P),
      R.SuspendedAgree x frames holes top callers →
      ∀ (younger : List (Frame P)) (above g : Frame P) (rest : List (Frame P)),
        top :: callers = younger ++ above :: g :: rest → ∀ q ∈ above.dests,
        ∃ fa ja b t, R.nodeOf above.point = some (fa, ja) ∧ R.prog[fa]? = some b ∧ b.result = some t ∧
          pendingPosition R.tc x.store (R.rootTy (g :: rest) x.store) t q = true
  | [], _, _, _, younger, above, g, rest, eq, _, _ => by
    have len := congrArg List.length eq
    simp only [List.length_cons, List.length_nil, List.length_append] at len
    omega
  | c :: callers, holes, top, agree, younger, above, g, rest, eq, q, hq => by
    simp only [Realized.SuspendedAgree] at agree
    cases younger with
    | nil =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      exact agree.2.2.1.2 q hq
    | cons y younger =>
      obtain ⟨_, tail⟩ := List.cons.inj eq
      exact pending_of_suspended callers _ c agree.2.2.2 younger above g rest tail q hq

/-! ## A row -/

section Row

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- The strand's frames agree where it runs a row. -/
theorem running_agrees (run : R.AgreedRun m) (running : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) :
    R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f callers := by
  have all := run.agree.2 running.2.1 s st running.2.2.1
  rw [running.2.2.2.1, stack] at all
  rw [stack]
  exact all

/-- The frames of a strand below its running one belong to other activations. -/
theorem lower_act (reach : R.Reached m) (mem : st ∈ m.strands) (stack : st.frames = f :: callers)
    {k : Frame P} (hk : k ∈ callers) : k.act ≠ f.act := by
  have order := StackOrder.activationOrder reach mem
  rw [stack] at order
  intro same
  have lt := ((List.pairwise_cons.mp order).1 k hk).2
  rw [same] at lt
  exact Nat.lt_irrefl _ lt

/-- After a row the states its strand holds have their statement's type, but
at the places the row's control writes later and those the frames called from
inside the statement write on their return. -/
theorem row_fit (reach : R.Reached m) (run : R.AgreedRun m) (old : OpenFit R m)
    (running : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) :
    StatesFit R store st.frames st.holding ctl.pendingDest := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have holds := (hold_inv reach).sh st mem
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  have exec := res
  unfold Realized.result at exec
  obtain ⟨agrees, waiting⟩ := running_agrees run running stack
  intro younger g older split t opened o ho
  have before := old st mem younger g older split t opened o ho
  cases kind : node.transfers with
  | true =>
    obtain ⟨whole, empty⟩ := BinderSet.transfer_whole reach running res rf.point rf.body rf.hn kind
    rw [empty]
    refine fit_same (RootKept.execRow_same _ _ exec (.state o) fun a ha write root => ?_) before
    obtain ⟨y, place, _⟩ := whole a ha write
    rw [place] at root
    cases root
  | false =>
    obtain ⟨fn', j', b', a, point, body, state, agree⟩ := agrees
    rw [rf.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [rf.body] at body
    obtain rfl := Option.some.inj body
    have pass := (Joins.final_pass reach.1.1 reach.1.2.1 rf.body).choose_spec
    let d : RowContext C P Ty :=
      { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
        store, events := evs, ctl, reached := reach, running, point := rf.point, body := rf.body
        atNode := rf.hn, ordinary := kind, state
        out := Realized.outAt_of (R := R) rf.body (pass.atNode (List.getElem?_eq_some_iff.mp rf.hn).1).after, result := res
        agrees := agree, shares := Realized.shares_of_running run.share running rf.point rf.body state
        history := run }
    cases younger with
    | nil =>
      rw [stack] at split
      obtain ⟨rfl, _⟩ := List.cons.inj split
      obtain ⟨fn', j', b', x, point, body, atomic, label, decl⟩ := opened
      rw [rf.point] at point
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
      rw [rf.body] at body
      obtain rfl := Option.some.inj body
      rw [stack] at holds
      obtain ⟨o', objects, saved, _⟩ := holding_split [] holds ⟨fn, j, b, rf.point, rf.body, atomic, label⟩
      rw [objects] at ho
      obtain rfl := List.mem_singleton.mp ho
      have ofit : openStateFit (ctxAt R.tc (R.pr fn) b j) m.store store f.act node ctl = true := by
        have h := d.stepChecks.2
        simp only [stepLeaves, Bool.and_eq_true] at h
        exact h.1.1.1.1.1.1.1.1.1.1.1.1
      have binder : b.openBinder j = some x := by
        show ((b.opensOnEntry[j]?).bind id).join = some x
        rw [label]
        rfl
      have bound : boundState m.store f.act x = some ⟨.state o, []⟩ := by simp [boundState, saved]
      unfold openStateFit at ofit
      simp only [ctxAt, binder, decl, bound] at ofit
      refine holdsFit_mono (fun z hz => List.mem_append_left _ ?_) ofit
      split at hz
      · simp only [Control.pendingDest]
        exact RowShape.mem_of_guard hz
      · cases hz
    | cons y younger =>
      have eq := stack.symm.trans split
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      have low : g ∈ callers := by
        rw [tail]
        exact List.mem_append_right _ List.mem_cons_self
      have here : g ∈ st.frames := by
        rw [stack]
        exact List.mem_cons_of_mem _ low
      have foot : WaitingWrites.Foot d.R callers (.state o) := by
        obtain ⟨fn', j', b', x, point, body, _, label, _⟩ := opened
        exact ⟨g, low, fn', j', b', x, point, body, label⟩
      have out := WaitingWrites.foot_outside d stack foot
      have type := state_type reach mem holds (fun _ hk => hk) here split opened ho
      have typed : typedAt R.tc m.store (R.rootTy st.frames m.store) t ⟨.state o, []⟩ = true := by
        simp [typedAt, typeUnder, Place.covers, type]
      have after := suspendedFramesAgree C P Ty R m s st f callers store evs ctl reach running stack
        ⟨fn, j, b, a, rf.point, rf.body, state, agree⟩ waiting run res
      refine RowEdits.kept_fit (d := d) (k := WaitingKept.limits d) (WaitingKept.respects d) (fun _ h => h)
        (WaitingKept.whole_kept out) typed before ?_
      intro q hq
      obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨top, bottom, cut⟩ := List.append_of_mem hk
      obtain ⟨g', rest, below⟩ : ∃ g' rest, bottom ++ g :: older = g' :: rest := by
        cases bottom with
        | nil => exact ⟨_, _, rfl⟩
        | cons z zs => exact ⟨_, _, rfl⟩
      have whole : f :: callers = top ++ k :: g' :: rest := by
        rw [eq, cut, List.append_assoc, List.cons_append, below]
      have lower : ∀ z ∈ g' :: rest, z ∈ callers := by
        intro z hz
        cases top with
        | nil =>
          obtain ⟨_, same⟩ := List.cons.inj whole
          rw [same]
          exact hz
        | cons w top =>
          obtain ⟨_, same⟩ := List.cons.inj whole
          rw [same]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
      have suffix : (g' :: rest) <:+ st.frames := ⟨top ++ [k], by
        rw [stack, whole, List.append_assoc]
        rfl⟩
      obtain ⟨_, _, _, _, _, _, _, startAt⟩ := pending_of_suspended callers [] f waiting top k g' rest whole q hq
      obtain ⟨_, _, _, u, _, _, _, endAt⟩ := pending_of_suspended (R := R.valuedAt m) callers _ f after top k g'
        rest whole q hq
      rw [Machine.afterRow_store] at endAt
      have typedStart := (Bool.and_eq_true_iff.mp startAt).1
      have typedEnd : typedAt R.tc store (R.rootTy (g' :: rest) store) u q = true :=
        (Bool.and_eq_true_iff.mp endAt).1
      have types := WaitingKept.types_kept reach running res rf.point rf.body rf.hn (gs := g' :: rest)
        (fun z hz => by rw [stack]; exact List.mem_cons_of_mem _ (lower z hz))
        fun z hz same => (lower_act reach mem stack (lower z hz) same).elim
      have root := WaitingKept.suffix_root reach mem suffix typedStart
      refine ⟨u, ?_⟩
      show typedAt R.tc store (R.rootTy st.frames m.store) u q = true
      rw [EntriesTyped.typedAt_root (root.trans (congrFun types q.root).symm)]
      exact typedEnd

/-- A row writes no state another strand holds. -/
theorem row_other (reach : R.Reached m) (run : R.AgreedRun m)
    (running : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {y : Strand P} (hy : y ∈ m.strands) (ne : y.id ≠ st.id)
    {o : ObjId} (ho : o ∈ y.holding) : RootKept.Same (.state o) m.store store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have id : st.id = s := ExitOthers.strand_id running.2.2.1
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have fid : f.act.1 = s := (ExitHistory.frame_ids reach running.2.1 mem f top).trans id
  have within : st.within = [] := ((reached_strands reach.1 reach.2.2.1).2.2 st mem).within
  have apart := ExitSeparate.exit_writes_apart reach running res (running_agrees run running stack).1 fid within
    (by rw [← id]; exact ne) (holdingsDisjoint reach (by rw [← id]; exact ne) running.2.2.1
      (strand?_of_nodup nd hy))
  have exec := res
  unfold Realized.result at exec
  refine RootKept.execRow_same _ _ exec (.state o) fun a ha write root => apart a ha write ?_
  rw [root]
  exact ho

/-- Every control but a call writes, of the places it writes after its row,
only bindings of the running activation. -/
theorem dest_own (reach : R.Reached m) (running : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store evs ctl) (other : ∀ entry args dests n, ctl ≠ .call entry args dests n) :
    ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 running
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  have hc := acts.2
  unfold controlMatches at hc
  generalize nodeReleases c a node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  intro q hq
  cases ctl with
  | call entry args dests n => exact (other entry args dests n rfl).elim
  | create k w v dest n =>
    obtain rfl := List.mem_singleton.mp hq
    cases k with
    | shared =>
      dsimp only at hc
      have h := (Bool.and_eq_true_iff.mp hc).2
      split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨_, h.1.2⟩
      · contradiction
    | _ => simp at hc
  | share o dest n =>
    obtain rfl := List.mem_singleton.mp hq
    dsimp only at hc
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, h.1.1⟩
    · contradiction
  | joinOne dest n =>
    obtain rfl := List.mem_singleton.mp hq
    dsimp only at hc
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, h.1⟩
    · contradiction
  | _ => simp [Control.pendingDest] at hq

end Row

/-! ## The control of a row -/

section Controls

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {env : Env} {accs : List Access} {eff e : List Effect}

/-- The control of a row writes the state of an object some strand holds only
as a return to a place in it. -/
theorem control_apart (reach : R.Reached m) (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e)
    (own : (∀ entry args dests n, ctl ≠ .call entry args dests n) →
      ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y)
    {o : ObjId} {y : Strand P} (hy : y ∈ m.strands) (ho : o ∈ y.holding)
    (ret : ∀ r, ctl = .ret r → ∀ d ∈ f.dests, d.root ≠ .state o) :
    RootKept.Same (.state o) u m₂.store := by
  have away : ∀ (a : ActId) (x : String), Root.state o ≠ .binding a x := fun _ _ h => nomatch h
  have plain : ({ st with frames := f :: callers, steps := st.steps + 1 } : Strand P).redirect = [] := S.hred
  have off : ∀ q ∈ ctl.pendingDest, (∀ entry args dests n, ctl ≠ .call entry args dests n) →
      q.root ≠ .state o := by
    intro q hq other root
    obtain ⟨x, rfl⟩ := own other q hq
    cases root
  rw [← S.hM1]
  cases ctl with
  | goto n => exact .of_eq (goto_store hss)
  | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
  | join n => exact .of_eq (join_store hss)
  | joinOne dest n => exact .of_eq (joinOne_store hss)
  | atomicBegin o' hd n => exact .of_eq (atomicBegin_store hss)
  | atomicEnd n => exact .of_eq (atomicEnd_store hss)
  | call entry args dests resume => exact call_same hss (away _)
  | start entry args dest n walk => exact start_same hss (away _)
  | ret r => exact return_apart hss S.hred (away _) (ret r rfl)
  | share o' dest n =>
    simp only [applyControl] at hss
    split at hss
    · rename_i m' hc
      cases hss
      simp only [setStrand_store]
      refine share_apart hc ?_
      rw [Strand.reached_nil plain]
      exact off dest List.mem_cons_self (fun _ _ _ _ h => nomatch h)
    · cases hss
  | create kind w v dest n =>
    cases kind with
    | shared =>
      simp only [applyControl] at hss
      split at hss
      · rename_i m' hc
        cases hss
        simp only [setStrand_store, setCounts_store]
        refine create_apart hc ?_ ?_
        · intro same
          have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
          have fresh := WaitingCreate.unheld reach (strand?_of_nodup nd hy) f.origin
          have eq : o = (f.origin, (M1.counts f.origin).creations) := Root.state.inj same
          rw [S.hM1c] at eq
          exact fresh (eq ▸ ho)
        · rw [Strand.reached_nil plain]
          exact off dest List.mem_cons_self (fun _ _ _ _ h => nomatch h)
      · cases hss
    | _ => exact False.elim S.rf.edge
  | _ => exact False.elim S.rf.edge

/-- Replacing a strand, and perhaps adding strands that hold nothing, where no
state another strand holds is written, keeps the fit of the held states if the
strand's own fit. -/
theorem set_fit {st' : Strand P} {extra : List (Strand P)} (old : OpenFit R m)
    (hs : m₂.strands = setL (m.strands ++ extra) st') (id : st'.id = st.id)
    (empty : ∀ y ∈ extra, y.holding = [])
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m₂.store)
    (own : StatesFit R m₂.store st'.frames st'.holding []) : OpenFit R m₂ := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', ne⟩
  · exact own
  · rcases List.mem_append.mp hy' with h | h
    · exact statesFit_same (others y h (by rw [← id]; exact ne)) (old y h)
    · rw [empty y h]
      exact statesFit_none

theorem set_fit_one {st' : Strand P} (old : OpenFit R m) (hs : m₂.strands = setL m.strands st')
    (id : st'.id = st.id)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m₂.store)
    (own : StatesFit R m₂.store st'.frames st'.holding []) : OpenFit R m₂ :=
  set_fit (extra := []) old (by rw [List.append_nil]; exact hs) id (fun _ h => by cases h) others own

/-- A return to a caller fills the place the frame was called for. -/
theorem return_fit {m' : Machine P} {g : Frame P} {rest : List (Frame P)} {r : List Owned}
    (reach : R.Reached m) (run : R.AgreedRun m) (from_ : R.StepFrom m s st m')
    (running : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: g :: rest) (res : R.result m st f = .ok u evs (.ret r))
    (S : Hold.RowStep R m st f (g :: rest) u (.ret r) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: g :: rest, steps := st.steps + 1 } f (g :: rest) (.ret r)
      accs eff = .next m₂ e)
    (base : StatesFit R u (f :: g :: rest) st.holding []) :
    StatesFit R m₂.store (g :: rest) st.holding [] := by
  have holds := (hold_inv reach).sh st S.hmem
  obtain ⟨y, wrote, rfl, length⟩ := return_caller hss
  have dropped : (((M1.emit st.id (activationEnd M1 f.act)).dropActivation f.act).store) =
      u.dropActivation f.act := by rw [Machine.dropActivation_store, Machine.emit_store, S.hM1]
  intro younger k older split t opened o ho
  have prior := base (f :: younger) k older (by rw [split]; rfl) t opened o ho
  have ended : RootKept.Same (.state o) u (u.dropActivation f.act) :=
    RootKept.dropActivation_same _ _ fun _ h => nomatch h
  rw [setStrand_store]
  cases hd : f.dests with
  | nil =>
    simp only [hd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, writePairs] at wrote
    cases wrote
    refine fit_same ?_ (by simpa only [List.flatMap_cons, hd, List.nil_append] using prior)
    rw [dropped]
    exact ended
  | cons d ds =>
    have mem : d ∈ f.dests := by
      rw [hd]
      exact List.mem_cons_self
    obtain ⟨agrees, waiting⟩ := running_agrees run running stack
    have after := suspendedFramesAgree C P Ty R m s st f (g :: rest) u evs _ reach running stack agrees waiting
      run res
    obtain ⟨fa, ja, ba, t', point, body, result, position⟩ := pending_of_suspended (R := R.valuedAt m) (g :: rest) _ f
      after [] f g rest rfl d mem
    rw [Machine.afterRow_store] at position
    have ready : pendingPosition R.tc u (R.rootTy (g :: rest) u) t' d = true := position
    obtain ⟨v, rfl, value⟩ := from_.returnValue S.hpend0 S.hmode stack res point body result
    have single : ds = [] := by
      have len := length (by rw [hd]; exact List.cons_ne_nil _ _)
      rw [hd] at len
      exact List.length_eq_zero_iff.mp (by simpa using len.symm)
    subst single
    have reached : ({ st with frames := f :: g :: rest, steps := st.steps + 1 } : Strand P).reached d = d :=
      Strand.reached_nil S.hred d
    simp only [hd, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, writePairs, reached] at wrote
    split at wrote
    · rename_i n written
      cases wrote
      have put := lifecycle_put written
      rw [dropped] at put
      have hole : holdsFitExcept R.tc (u.dropActivation f.act) t ⟨.state o, []⟩
          (d :: younger.flatMap (·.dests)) = true :=
        fit_same ended (by simpa only [List.flatMap_cons, hd, List.nil_append, List.cons_append] using prior)
      by_cases root : d.root = .state o
      · have nc : ∀ c, d.root ≠ .constant c := fun c h => by
          rw [root] at h
          cases h
        have low : ∀ z ∈ g :: rest, z ∈ st.frames := fun z hz => by
          rw [stack]
          exact List.mem_cons_of_mem _ hz
        have here : k ∈ g :: rest := by
          rw [split]
          exact List.mem_append_right _ List.mem_cons_self
        have plain := (S.rf.plain S.rf.edge.1).1
        have types := WaitingKept.types_kept reach running res S.rf.point S.rf.body S.rf.hn low
          fun _ _ _ y p q begins => plain _ begins y p q rfl
        have type : R.rootTy (g :: rest) u (.state o) = some t := by
          rw [types]
          exact state_type reach S.hmem holds low here (younger := f :: younger)
            (by rw [stack, split]; rfl) opened ho
        have here' : typedAt R.tc (u.dropActivation f.act) (R.rootTy (g :: rest) u) t ⟨.state o, []⟩ = true := by
          simp [typedAt, typeUnder, Place.covers, type]
        have same : (u.dropActivation f.act).root? d.root = u.root? d.root := by
          rw [root]
          exact ended
        exact CallFill.fill (.inr ⟨_, put⟩) nc
          ((CallFill.position_root (tc := R.tc) (rt := R.rootTy (g :: rest) u) (t := t') same).2.trans ready)
          (StateProof.get?_put_self put) value here'
          (fun _ _ => CallFill.address_of_typed (fun c h => nomatch h) here')
          (fun cover => by
            have short := List.prefix_nil.mp (ov_covers_iff.mp cover).2
            obtain ⟨droot, dpath⟩ := d
            have root : droot = .state o := root
            have short : dpath = [] := short
            rw [root, short])
          hole
      · have rest_ := fit_drop (E := [d]) (L := younger.flatMap (·.dests))
          (fun q hq => by rw [List.mem_singleton.mp hq]; exact root) hole
        exact fit_same (RootKept.put_same put root) rest_
    · cases wrote

/-- A row and its control keep the fit of the states strands hold. -/
theorem control_fit {m' : Machine P} (reach : R.Reached m) (run : R.AgreedRun m) (old : OpenFit R m)
    (from_ : R.StepFrom m s st m') (running : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl)
    (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) : OpenFit R m₂ := by
  have hinv := hold_inv reach
  have base := row_fit reach run old running stack res
  rw [stack] at base
  have own := dest_own (ctl := ctl) reach running res
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  -- the states other strands hold
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ o ∈ y.holding,
      RootKept.Same (.state o) m.store m₂.store := by
    intro y hy ne o ho
    refine (row_other reach run running stack res hy ne ho).trans (control_apart reach S hss own hy ho ?_)
    intro r _ d hd root
    have held := (stateRootsHeld C P Ty R m s st reach running.2.1 running.2.2.1 f top).1 d hd
    rw [root] at held
    have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
    exact holdingsDisjoint reach ne (strand?_of_nodup nd S.hmem) (strand?_of_nodup nd hy) o held ho
  -- the states of this strand, where the control returns nothing
  have kept : (∀ r, ctl ≠ .ret r) → ∀ o ∈ st.holding, RootKept.Same (.state o) u m₂.store :=
    fun other o ho => control_apart reach S hss own S.hmem ho fun r eq => (other r eq).elim
  have moved : (∀ r, ctl ≠ .ret r) → (∀ entry args dests n, ctl ≠ .call entry args dests n) →
      ∀ f' : Frame P, f'.dests = f.dests → (∀ t, OpenAs R f' t → OpenAs R f t) →
      StatesFit R m₂.store (f' :: callers) st.holding [] := by
    intro noRet noCall f' dests back
    refine statesFit_head dests back (statesFit_same (kept noRet) (statesFit_drop ?_ base))
    intro q hq o root
    obtain ⟨x, rfl⟩ := own noCall q hq
    cases root
  cases ctl with
  | goto n =>
    have h2 := goto_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl others ?_
    obtain ⟨lp, hedge⟩ := S.rf.edge
    refine moved (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) { f with point := n } rfl ?_
    rcases hedge with ⟨_, _, _, zero⟩ | ⟨k, hk, hedge⟩
    · exact fun t opened => (not_openAs_zero (c := { f with point := n }) zero S.rf.body t opened).elim
    · exact openAs_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge)
  | scopeExit es rs n =>
    have h2 := scopeExit_out hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl others ?_
    obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) { f with point := n } rfl
      (openAs_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | create kind w v dest n =>
    cases kind with
    | shared =>
      have h2 := ctlCreate_strands hss
      rw [S.hM1s] at h2
      refine set_fit_one (st := st) old h2 rfl others ?_
      obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
      exact moved (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) { f with point := n } rfl
        (openAs_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
    | _ => exact False.elim S.rf.edge
  | share o dest n =>
    have h2 := ctlShare_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl others ?_
    obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) { f with point := n } rfl
      (openAs_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | join n =>
    have h2 := join_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl others ?_
    exact moved (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) { f with children := [] } rfl
      (openAs_back S.rf.point S.rf.point S.rf.body fun _ => rfl)
  | joinOne dest n =>
    obtain ⟨i, _, _, _, _, h2⟩ := joinOne_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl others ?_
    exact moved (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
      { f with children := f.children.filter (· != i) } rfl
      (openAs_back S.rf.point S.rf.point S.rf.body fun _ => rfl)
  | atomicBegin o hd n =>
    obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl others ?_
    exact moved (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h) f rfl fun _ h => h
  | atomicEnd n =>
    obtain ⟨_, _, h2⟩ := atomicEnd_out hss
    rw [S.hM1s] at h2
    exact set_fit_one (st := st) old h2 rfl others statesFit_none
  | start entry args dest n walk =>
    obtain ⟨started, h2, _, _, _, _, empty⟩ := start_out hss
    rw [S.hM1s] at h2
    refine set_fit (st := st) (extra := [started]) old h2 rfl
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact empty) others ?_
    obtain ⟨lp, _, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
      { f with point := n, children := f.children ++ [started.id] } rfl
      (openAs_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | call entry args dests resume =>
    have h2 := call_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl others ?_
    obtain ⟨fn', cb, hentry, hcb⟩ := S.rf.call entry args dests resume rfl
    obtain ⟨lp, _, k, hk, hedge⟩ := S.rf.edge
    refine statesFit_push
      (c := { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests := dests, origin := f.origin })
      (not_openAs_zero hentry hcb) ?_
    exact statesFit_head (f := f) (f' := { f with point := resume }) rfl
      (openAs_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
      (statesFit_same (kept fun _ h => nomatch h) base)
  | ret r =>
    obtain ⟨_, s0, r0, last⟩ := S.rf.edge
    have closed : ∀ x, ¬ OpenAt R f x := by
      intro x opened
      obtain ⟨_, label⟩ := openAt_node S.rf.point S.rf.body opened
      exact (S.rf.quiet x label (Ev.ret s0 r0) (Ev.mem_of_getLast? last)).2.2 s0 r0 rfl
    cases callers with
    | nil =>
      have holds := hinv.sh st S.hmem
      rw [stack] at holds
      have none_ : st.holding = [] := sh_pop holds closed
      rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, eq, _⟩
      · rw [S.hM1s] at h2
        intro y hy
        rw [h2] at hy
        by_cases same : y.id = st.id
        · rw [strand_eq_of_id reach hy S.hmem same, none_]
          exact statesFit_none
        · exact statesFit_same (others y hy same) (old y hy)
      · rw [S.hM1s] at h2
        refine set_fit_one (st := st) old h2 rfl others ?_
        rw [none_]
        exact statesFit_none
      · rw [S.hM1s] at h2
        refine set_fit_one (st := st) old h2 rfl others ?_
        rw [none_]
        exact statesFit_none
      · cases eq
    | cons g rest =>
      obtain ⟨y, wrote, eq, _⟩ := return_caller hss
      have h2 := congrArg Machine.strands eq
      rw [setStrand_strands, writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
        S.hM1s] at h2
      exact set_fit_one (st := st) old h2 rfl others
        (return_fit (st := st) reach run from_ running stack res S hss base)
  | _ => exact False.elim S.rf.edge

end Controls

/-! ## The other steps of a strand -/

section Waits

variable {s : StrandId} {st : Strand P} {m₂ : Machine P} {e : List Effect}

/-- A step that writes no state a strand holds and leaves the stepping strand
its frames and what it holds keeps the fit. -/
theorem still_fit {st' : Strand P} (old : OpenFit R m) (mem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id) (frames : st'.frames = st.frames)
    (holding : st'.holding = st.holding)
    (same : ∀ y ∈ m.strands, ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m₂.store) : OpenFit R m₂ := by
  refine set_fit_one old hs id (fun y hy _ => same y hy) ?_
  rw [frames, holding]
  exact statesFit_same (same st mem) (old st mem)

/-- A step a strand owes writes no state a strand holds: an object whose end
of life released its state is live no longer. -/
theorem pending_fit (reach : R.Reached m) (old : OpenFit R m) (live : m.ended = none)
    {p : Pending} {rest : List Pending} (hs : m.strand? s = some st) (hp : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e) :
    OpenFit R m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have origin := pendingHeadOrigin C P Ty R m s st p rest reach live hs hp
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
      rw [release_strands hr] at h2
      refine still_fit (st := st) old mem h2 rfl rfl rfl ?_
      intro y hy o ho
      show RootKept.Same (.state o) m.store m₃.store
      refine release_apart hr fun root => ?_
      rcases origin with ⟨k, o', rfl⟩ | ⟨f, callers, _, x, bound, _⟩ | ⟨a, _, _, rfl, _⟩
      · cases k with
        | shared =>
          obtain rfl : o' = o := Root.state.inj root
          obtain ⟨ob, found, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
            (⟨ObjKind.root .shared o', []⟩ : Place) walk .shared o' (by rw [hp]; exact List.mem_cons_self) rfl
          obtain ⟨ob', found', alive⟩ :=
            statementObjectsLive_of_realizes reach.1 m reach.2.2.1 y hy o' (.inl ho)
          rw [found] at found'
          obtain rfl := Option.some.inj found'
          rw [dead] at alive
          cases alive
        | frozen => cases root
        | word => cases root
      · rw [bound] at root
        cases root
      · cases root
  | endOfLife o recv =>
    obtain rfl : recv = none := origin
    cases hr : endOfLife m st.id o none with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
      rw [endOfLife_strands hr] at h2
      refine still_fit (st := st) old mem h2 rfl rfl rfl ?_
      intro _ _ o' _
      show RootKept.Same (.state o') m.store m₃.store
      exact .of_eq (StoreSame.endOfLife_none_store hr)
  | drop act =>
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      have h2 := setStrand_strands ((m.emit st.id (activationEnd m act)).dropActivation act)
        { st with steps := st.steps + 1, pending := rest,
                  completed := st.completed || (st.frames.isEmpty && rest.isEmpty) }
      rw [Machine.dropActivation_strands, Machine.emit_strands] at h2
      refine still_fit (st := st) old mem h2 rfl rfl rfl ?_
      intro _ _ o _
      rw [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
      exact RootKept.dropActivation_same _ _ fun _ h => nomatch h

/-- A join writes the joined strands' results to bindings. -/
theorem joining_apart {c : C} {env : Env} {ids : List StrandId} {next : P} {r : Root}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .joining ids [] next)
    (red : st.redirect = [])
    (off : ∀ i ∈ ids, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d → d.root ≠ r)
    (acts : ∀ a y, r ≠ Root.binding a y)
    (h : stepStrand c env m s = .next m₂ e) : RootKept.Same r m.store m₂.store := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      simp only [reduceCells] at h₃
      cases h₃
      have wrote := results_apart (r := r) _ _ _ h₄ (by
        intro i hi x hx' hxi d hd
        rw [Machine.emit_strands] at hx'
        have plain : ∀ y : Strand P, y.redirect = [] → d.redirectBy y.reach.redirect = d := fun y hy => by
          simp [reach_redirect_nil y hy, Place.redirectBy]
        rw [plain]
        · exact off i hi x hx' hxi d hd
        · exact red)
      rw [Machine.emit_store] at wrote
      exact wrote.trans (tail_same fun a _ y => acts a y)
    · cases h
  · cases h

theorem joining_fit (reach : R.Reached m) (old : OpenFit R m) {ids : List StrandId} {next : P} {g : Frame P}
    {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (hj : Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (h : stepStrand R.code R.env m s = .next m₂ e) : OpenFit R m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hinv := hold_inv reach
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
  have red : st.redirect = [] := (shape.2.2 st mem).redirect
  obtain ⟨st', hstr, hid, _, hhold, _, hfr'⟩ := joining_out hend hs hc hx hp hm hfr h
  obtain ⟨fn, j, b, node, hn1, hb, hnode, ⟨k, hn2, _⟩, results, _⟩ := hj
  have same : ∀ o, RootKept.Same (.state o) m.store m₂.store := by
    intro o
    refine joining_apart hend hs hc hx hp hm red ?_ (fun _ _ h => nomatch h) h
    intro i hi x hx' hxi d hd root
    have hsa : strandAt m.strands i = some x := by
      rw [← hxi]
      exact strand?_of_nodup shape.1 hx'
    rcases results with ⟨_, none_⟩ | ⟨name, i0, y, _, hids, hy, hres⟩
    · have hn := none_ i hi
      rw [hsa] at hn
      simp [hd] at hn
    · obtain rfl : i = i0 := by
        rw [hids] at hi
        exact List.mem_singleton.mp hi
      obtain rfl := Option.some.inj (hsa.symm.trans hy)
      rw [hres] at hd
      rw [← Option.some.inj hd] at root
      cases root
  refine set_fit_one old hstr hid (fun _ _ _ o _ => same o) ?_
  rw [hfr', hhold]
  have own := statesFit_same (fun o _ => same o) (old st mem)
  rw [hfr] at own
  exact statesFit_head (f := g) (f' := { g with point := next }) rfl
    (openAs_back hn1 hn2 hb ((hinv.wl st mem).1 ids next g rest hm hfr fn j k b hn1 hn2 hb)) own

/-- A guard takes effect on a whole state of the type its statement's binding
declares: no other strand holds the object, and the guard has read its words
(`guardStateFit`). -/
theorem atomic_fit (reach : R.Reached m) (old : OpenFit R m) {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted R.env = false)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (hh0 : st.holding = []) (hwait : AtomicWait R.prog R.nodeOf g next)
    (h : stepStrand R.code R.env m s = .next m₂ e) : OpenFit R m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hinv := hold_inv reach
  have store : m₂.store = m.store := StackOrder.atomic_store hend hs hc hx hp hm h
  obtain ⟨st', hstr, hid, _, hcase⟩ := atomic_out hend hs hc hx hp hm hfr h
  rcases hcase with ⟨hhold, hfr', _⟩ | ⟨hhold, _, hfr', words, free⟩
  · exact still_fit old mem hstr hid hfr' hhold fun _ _ _ _ => .of_eq store
  refine set_fit_one old hstr hid (fun _ _ _ _ _ => .of_eq store) ?_
  rw [hfr', hhold, store]
  intro younger k older split t opened o' ho
  obtain rfl := List.mem_singleton.mp ho
  cases younger with
  | cons y younger =>
    exfalso
    obtain ⟨_, tail⟩ := List.cons.inj split
    obtain ⟨fn, j, b, x, point, body, atomic, label, _⟩ := opened
    have holds := hinv.sh st mem
    rw [hfr, tail, hh0] at holds
    obtain ⟨_, eq, _⟩ := holding_split (g :: younger) holds ⟨fn, j, b, point, body, atomic, label⟩
    cases eq
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj split
    obtain ⟨fn, j, b, node, hn1, hb, hnode, ⟨n, hn2, _⟩, x, hh', gd, last⟩ := hwait
    have begins : BeginAt R g x := ⟨fn, j, b, node, hn1, hb, hnode, hh', gd, last⟩
    have atomic : b.hasAtomic = true := hasAtomic_of_begin hnode last
    have label := ((hinv.wl st mem).2 o' hd seen next g rest hm hfr fn j n b x hn1 hn2 hb atomic begins).2
    obtain ⟨fn', j', b', x', point, body, _, label', decl⟩ := opened
    have point' : R.nodeOf next = some (fn', j') := point
    rw [hn2] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    rw [hb] at body
    obtain rfl := Option.some.inj body
    obtain rfl : x = x' := Option.some.inj (Option.some.inj (label.symm.trans label'))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, states⟩, _⟩ := reach.1
    have fit := (states m reach.2.2.1 hend st mem).1
    have statement : statementAt R.prog R.nodeOf g = some (b, x, hh') := by
      simp [statementAt, hn1, hb, hnode, last]
    unfold guardStateFit at fit
    simp only [hp, hm, words, Option.isSome_none, free, Bool.or_self, Bool.false_or, hfr, List.head?_cons,
      Option.bind_some, statement, decl] at fit
    exact fit

end Waits

/-! ## Every machine of an agreed run -/

/-- A step of a strand keeps the fit of the states strands hold. -/
theorem step_fit (reach : R.Reached m) (run : R.AgreedRun m) (old : OpenFit R m) {s : StrandId}
    {m' m₂ : Machine P} {e : List Effect} (step : stepBy R.code R.env m s = some m')
    (hss : stepStrand R.code R.env m s = .next m₂ e) : OpenFit R m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    exact pending_fit reach old hend hs hp hss
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        have running : RunningFrame R.code R.env m s st f :=
          ⟨reach.2.2.1, hend, hs, hp, hmode, callers, hfr⟩
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
          have S : Hold.RowStep R m st f callers store ctl M1 fn j b node :=
            ⟨mem, hfr, hmode, shape.redirect, hp, rf,
              fun a x hpr => row_roots reach (hold_inv reach) running res rf hfr hpr, hM1s, hM1t, hM1c⟩
          exact control_fit reach run old ⟨reach, run.agree, hs, step, run.share, run⟩ running hfr res S hss
    · exact joining_fit reach old hend hs hcomp hexh hp hmode hfr hjoin hss
    · exact atomic_fit reach old hend hs hcomp hexh hp hmode hfr hh0 hwait hss

theorem reaches_of_agreed (run : R.AgreedRun m) : Reaches R.code R.env (Machine.start R.code) m := by
  induction run with
  | start _ _ => exact Reaches.refl _
  | step src _ step _ _ ih => exact ih.tail step

/-- At every machine of an agreed run the state of each object a strand holds
has its statement's type, but at the places the frames called from inside the
statement write on their return. -/
theorem openFit {m₀ : Machine P} (reach : R.Reached m₀) (run : R.AgreedRun m) : OpenFit R m := by
  induction run with
  | start _ _ =>
    intro y hy
    simp only [Machine.start, List.mem_singleton] at hy
    subst hy
    exact statesFit_none
  | @step m m' src run step _ _ old =>
    have here : R.Reached m := ⟨reach.1, reach.2.1, reaches_of_agreed run, reach.2.2.2⟩
    have carry : ∀ {x y : Machine P}, y.strands = x.strands → y.store = x.store → OpenFit R x → OpenFit R y := by
      intro x y hs ht fit z hz
      rw [hs] at hz
      rw [ht]
      exact fit z hz
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m s = some m' := step
      obtain ⟨u, e, hu⟩ := stepBy_next taken
      have eq : m' = commit u e := by
        have next := taken
        unfold stepBy at next
        simp only [hu] at next
        split at next
        · exact (Option.some.inj next).symm
        · cases next
      rw [eq]
      exact carry (x := u) rfl rfl (step_fit here run old taken hu)
    | host s => exact (StrandsShape.no_production (reached_strands here.1 here.2.2.1) step).elim
    | terminate =>
      obtain ⟨_, _, _, hs, _, _, ht, _⟩ := stepAt_terminate step
      exact carry hs ht old

end OpenStates

open OpenStates in
/-- On entry to a row the state of the statement open there has the type its
binding declares, every part filled. -/
theorem openStateShapedOnEntry : OpenStateShapedOnEntry := by
  intro C P Ty _ _ d x t q hopen decl hs
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have bound : boundState d.m.store d.f.act x = some q := by
    unfold Body.openState at hs
    rw [hopen] at hs
    exact hs
  obtain ⟨o, rfl, saved⟩ := OpenStateRootTyped.boundState_eq bound
  have label : (d.b.opensOnEntry[d.j]?).bind id = some (some x) := by
    unfold Body.openBinder at hopen
    revert hopen
    cases d.b.opensOnEntry[d.j]? with
    | none => simp
    | some l =>
      cases l with
      | none => simp
      | some l' => cases l' <;> simp
  have binder : x ∈ d.b.atomicBinders := BinderSet.label_binder d.j (Pr.label_lt label) x label
  have atomic : d.b.hasAtomic = true := StateLanding.atomic_of_binder binder
  have holds := (Hold.hold_inv d.reached).sh d.st mem
  rw [stack] at holds
  obtain ⟨o', objects, saved', _⟩ :=
    holding_split [] holds ⟨d.fn, d.j, d.b, d.point, d.body, atomic, label⟩
  rw [saved] at saved'
  obtain rfl : o = o' := Root.state.inj (congrArg Place.root (Held.ref.inj (Option.some.inj saved')))
  exact openFit d.reached d.history d.st mem [] d.f callers stack t
    ⟨d.fn, d.j, d.b, x, d.point, d.body, atomic, label, decl⟩ o (by rw [objects]; exact List.mem_singleton_self _)

/-- The first boundary of every row is shaped. -/
theorem rowShapeStart : RowShapeStart :=
  RowShape.rowShapeStart_of_openState openStateShapedOnEntry

end Kernel
