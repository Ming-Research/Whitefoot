module

public import Whitefoot.OwnProofs.CountReturns
public import Whitefoot.OwnProofs.Receivers
public import Whitefoot.OwnProofs.RowTyped
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-!
# Every machine of a run counts its handles

A strand's owed steps end the handles of the value they take and owe the end
of life of an object whose last handle ended (`pending`); a join moves the
result of the strand it waited for into its binding and drops activations
that own nothing (`joining`); a statement that waits or takes effect moves no
handle (`atomic`). With the rows (`CountControls.control`), each step of a
run keeps `StrandCount.Count` (`step`), and so do the host's steps, of which
`CountHost.lean` speaks; an end by the host leaves every handle where it was.
So at every machine a realized run reaches each live object has the handles
the machine holds (`countHandles`). On one path to a machine the same induction
keeps the types of those handles (`trailed`).
-/

@[expose] public section


namespace Kernel
namespace CountSteps

open HandleCount HandleMoves StrandJoins ReturnPlaces Strands StrandCount CountRows Hold HandleTypes

section Parts
variable {P : Type} {m m₂ m₃ : Machine P} {s : StrandId}

theorem release_parts {walk : Owned → List ObjId} {q : Place} {pend : List Pending}
    (h : release walk m s q = .ok (m₃, pend)) :
    ∃ v t M os, m.store.get? q = some v ∧ m.store.put q none = some t ∧ M.store = t ∧
      (∀ home x hs Θ, Moves home x hs [] [] [] (fun _ => 0) (fun _ => 0) ({ m with store := t } : Machine P) M Θ) ∧
      Ends M m₃ os pend ∧ ((∃ w, v = .owned w ∧ os = walk w) ∨ (os = [] ∧ v.handleList = [])) := by
  simp only [release] at h
  split at h
  · rename_i v t get put
    split at h
    · cases h
      exact ⟨_, t, _, [], get, put, Machine.emit_store _ _ _, fun _ _ _ _ => .emit _ _ _, .empty _, .inr ⟨rfl, rfl⟩⟩
    · cases h
      exact ⟨_, t, _, [], get, put, Machine.emit_store _ _ _, fun _ _ _ _ => .emit _ _ _, .empty _, .inr ⟨rfl, rfl⟩⟩
    · rename_i w
      refine ⟨_, t, _, walk w, get, put, ?_, fun home x hs Θ => ?_, many_ends h, .inl ⟨w, rfl, rfl⟩⟩
      · split <;> simp only [Machine.emit_store]
      · split
        · exact .emit _ _ _
        · exact ((Moves.emit _ _ _).trans (.emit _ _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl
  · cases h

/-- No binding of an activation that owns nothing holds a handle. -/
theorem clean_activation {t : Store} {a : ActId} (h : (t.activation a).any Held.releaseWork = false) : Clean t a := by
  intro x v root
  have mem : v ∈ t.activation a :=
    List.mem_filterMap.mpr ⟨(.binding a x, v), StrandLocal.mem_of_root? root, by simp⟩
  simpa using List.any_eq_false.mp h v mem

/-- A join of strands whose results no binding receives writes nothing. -/
theorem join_none {r : StrandReach} : ∀ {ids : List StrandId} {M M' : Machine P},
    (∀ i ∈ ids, ∀ y, M.strand? i = some y → y.resultTo = none) → joinResults M s r ids = .ok M' → M' = M
  | [], M, M', _, h => by
    have h : (Except.ok M : Except String (Machine P)) = .ok M' := h
    exact (Except.ok.inj h).symm
  | i :: is, M, M', none_, h => by
    have rest := fun M' => join_none (r := r) (ids := is) (M := M) (M' := M') fun k hk => none_ k (List.mem_cons_of_mem _ hk)
    simp only [joinResults] at h
    split at h
    · rename_i y found
      have to := none_ i List.mem_cons_self y found
      simp only [to] at h
      exact rest _ h
    · exact rest _ h

theorem claims_objects : ∀ (as : List Access) (m : Machine P) {o : ObjId} {ob : Obj},
    (o, ob) ∈ (m.noteClaims as).objects → ∃ ob', (o, ob') ∈ m.objects
  | [], _, _, ob, h => ⟨ob, h⟩
  | a :: as, m, o, ob, h => by
    have ih := fun n : Machine P => claims_objects as n (o := o) (ob := ob)
    unfold Machine.noteClaims at ih h
    rw [List.foldl_cons] at h
    obtain ⟨ob', h⟩ := ih _ h
    split at h
    · split at h
      · obtain ⟨⟨i, x⟩, mem, eq⟩ := List.mem_map.mp h
        simp only at eq
        split at eq <;> · cases eq; exact ⟨_, mem⟩
      · exact ⟨_, h⟩
    · exact ⟨_, h⟩

end Parts

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ : Machine P}
  {s : StrandId} {st : Strand P} {e : List Effect} {hist hist' : Option (List (ObjId × ObjKind × Ty))}

/-- A strand that owes a step runs. -/
theorem due_runs (reach : R.Reached m) (live : m.ended = none) (mem : st ∈ m.strands) (due : st.pending ≠ []) :
    st.mode = .run := by
  have ready := ExitHistory.rootAligned_ready reach live mem
  unfold ExitHistory.Ready at ready
  cases mode : st.mode with
  | run => rfl
  | host k d ws n v =>
    simp only [mode] at ready
    exact (due ready.1).elim
  | joining ids cells p =>
    simp only [mode] at ready
    exact (due ready.1).elim
  | atomic o hd seen p =>
    simp only [mode] at ready
    exact (due ready.1).elim

/-- A step a strand owes, which leaves it the steps `qs` before those it still owed. -/
theorem owed_step (reach : R.Reached m) (count : Count R (fun _ => 0) m hist) (live : m.ended = none)
    (mem : st ∈ m.strands) (open_ : st.completed = false) {p : Pending} {rest qs ps : List Pending}
    {lost : List ObjId} (due : st.pending = p :: rest) {st' : Strand P}
    (mv : Moves R.order.home st.id st.holding lost [] ps (fun _ => 0) (fun _ => 0) m m₂ (says R hist' m₂.strands))
    (strands : m₂.strands = setL m.strands st')
    (id : st'.id = st.id) (target : st'.resultTo = st.resultTo) (result : st'.result = st.result)
    (frames : st'.frames = st.frames) (mode : st'.mode = st.mode) (holding : st'.holding = st.holding)
    (pending : st'.pending = qs ++ rest) (owing : ∀ q ∈ ps, q ∈ qs)
    (ready : StrandCount.Ready (Edged R m₂) R.order.home st.id m₂.store (qs ++ rest)) (items : ∀ q ∈ qs, Item m₂ q)
    (kept : ∀ o, Home m₂.store o →
      ((∃ r, p = .endOfLife o r) ∨ ∃ (k : ObjKind) (w : _), p = .release ⟨k.root o, []⟩ w) →
      ((∃ r, Pending.endOfLife o r ∈ qs) ∨ ∃ (k : ObjKind) (w : _), Pending.release ⟨k.root o, []⟩ w ∈ qs))
    (gone : ∀ a, p = .drop a → a ∉ m₂.store.acts) (plain : ∀ q ∈ qs, ∀ o d, q ≠ .endOfLife o (some d))
    (passes : StrandCount.Passes m m₂ lost (p :: rest) (qs ++ rest)) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  have run := due_runs reach live mem (by rw [due]; exact List.cons_ne_nil _ _)
  refine count.one live nd mv mem rfl id strands target (fun q => ?_)
    (fun o h no => (no (by rw [holding]; exact h)).elim) ⟨by rw [id, pending]; exact ready, fun q hq => ?_⟩
    (fun q hq => by rw [pending]; exact List.mem_append_left _ (owing q hq)) (fun o root owes => ?_)
    (fun x hx _ c => ?_) (fun i hi => by rw [mode, run] at hi; cases hi) (by rw [due, pending]; exact passes) back
    (fun a i link => by unfold Linked at link ⊢; rwa [frames, mode] at link) (fun _ _ _ h => .inl (result ▸ h))
    (fun H eq o d due' => by
      rw [pending] at due'
      rcases List.mem_append.mp due' with h | h
      · exact (plain _ h o d rfl).elim
      · rw [frames]
        exact (back.typed H eq).delivers st mem o d (by rw [due]; exact List.mem_cons_of_mem _ h))
    (fun o h => .inl (holding ▸ h))
  · rw [hands_plain nd mem id (by simp [kids, mode, frames]) result
      (fun o => by simp only [mark, holding, mode]) q]
  · rw [pending] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact items q hq
    · exact ((count.queue st mem).items q (by rw [due]; exact List.mem_cons_of_mem _ hq)).keep mv.spent mv.walks mv.kinds
  · unfold StrandCount.Owes at owes ⊢
    rw [due] at owes
    rw [pending]
    have here : ((∃ r, p = .endOfLife o r) ∨ ∃ (k : ObjKind) (w : _), p = .release ⟨k.root o, []⟩ w) →
        ((∃ r, Pending.endOfLife o r ∈ qs ++ rest) ∨
          ∃ (k : ObjKind) (w : _), Pending.release ⟨k.root o, []⟩ w ∈ qs ++ rest) := fun h =>
      (kept o root h).imp (fun ⟨r, h⟩ => ⟨r, List.mem_append_left _ h⟩) fun ⟨k, w, h⟩ =>
        ⟨k, w, List.mem_append_left _ h⟩
    rcases owes with ⟨r, h⟩ | ⟨k, w, h⟩
    · rcases List.mem_cons.mp h with h | h
      · exact here (.inl ⟨r, h.symm⟩)
      · exact .inl ⟨r, List.mem_append_right _ h⟩
    · rcases List.mem_cons.mp h with h | h
      · exact here (.inr ⟨k, w, h.symm⟩)
      · exact .inr ⟨k, w, List.mem_append_right _ h⟩
  · unfold StrandCount.Covers at c ⊢
    rw [frames, pending]
    rcases c with c | c | ⟨c, _⟩
    · exact .inl c
    · rw [due] at c
      rcases List.mem_cons.mp c with c | c
      · exact (gone x c.symm hx).elim
      · exact .inr (.inl (List.mem_append_right _ c))
    · rw [open_] at c
      cases c

/-- The walk of the release a strand owes next visits the handles of the value
its place holds. -/
theorem release_visits (count : Count R (fun _ => 0) m hist) (mem : st ∈ m.strands) {q : Place}
    {walk : Owned → List ObjId} {rest : List Pending} (due : st.pending = .release q walk :: rest) {w : Owned}
    (get : m.store.get? q = some (.owned w)) : Visits (walk w) w := by
  have ready := (count.queue st mem).ready
  have item := (count.queue st mem).items (.release q walk) (by rw [due]; exact List.mem_cons_self)
  rw [due] at ready
  rcases item with ⟨a, x, root⟩ | ⟨k, o, rfl, spent, walk_, _⟩
  · exact (ready.1 a x root).2.2.1 w get
  · exact count.visits k o walk w (count.free spent.2) walk_ get

omit [Code C P] in
/-- The value a close delivers holds what the state holds, at the state's type
in the type of the close's result. -/
theorem received_good {H : List (ObjId × ObjKind × Ty)} {tc : TypeCells Ty} {tx t : Ty} {v : Held}
    (result : closeResult tc tx t = true) (good : GoodHeld tc H t v) : GoodHeld tc H tx v.received := by
  cases v with
  | owned w =>
    simp only [closeResult, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at result
    refine agg_good (os := [w]) result.2 fun i f o part at_ => ?_
    cases i with
    | succ i => simp at at_
    | zero =>
      obtain rfl : w = o := by simpa using at_
      obtain rfl : t = f := by simpa [partTy, result.1.1.1.1.1] using part
      exact good
  | _ => exact fun _ _ mem => (List.not_mem_nil mem).elim

theorem received_count (v : Held) (o : ObjId) : heldCount o (some v.received) = heldCount o (some v) := by
  cases v <;> simp [Held.received, heldCount, Held.handleList, Owned.handles, Parts.handles]

/-- The end of life that delivers its object's state to the close that ended
the last handle: the state's handles go with it, into a binding that held
none. -/
theorem delivery (reach : R.Reached m) (run : R.AgreedRun m) (count : Count R (fun _ => 0) m hist)
    (live : m.ended = none) (mem : st ∈ m.strands) (open_ : st.completed = false) {o : ObjId} {d : Place}
    {rest : List Pending} (due : st.pending = .endOfLife o (some d) :: rest) (shared : Shared m o)
    (spent : Spent m o)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } (.endOfLife o (some d)) = .next m₂ e)
    (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  have unique : Unique m.store := reach.2.2.1.wellFormed.2.1
  have first_ : .endOfLife o (some d) ∈ st.pending := by rw [due]; exact List.mem_cons_self
  obtain ⟨owes, held, _⟩ := Receivers.delivery_held reach run st mem o d first_
  obtain rfl : rest = [] := (List.cons.inj (due.symm.trans owes)).2
  have origin : ExitFacts.lifeReceiver R st.frames (some d) [] :=
    pendingHeadOrigin C P Ty R m st.id st _ _ reach live (strand?_of_nodup nd mem) due
  obtain ⟨f, callers, x, frames, rfl⟩ := origin.root
  have top : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  cases hr : endOfLife m st.id o (some (Place.binding f.act x)) with
  | error err => simp [pendingStep, hr] at hss
  | ok res =>
    obtain ⟨m₃, pend⟩ := res
    simp only [pendingStep, hr] at hss
    cases hss
    obtain ⟨ob, v, t, look, alive, get, put, eq, rfl⟩ : ∃ ob v t, m.obj? o = some ob ∧ ob.live = true ∧
        m.store.get? ⟨ob.kind.root o, []⟩ = some v ∧
        (m.store.setRoot (ob.kind.root o) none).put (Place.binding f.act x) (some v.received) = some t ∧
        m₃ = ({ (m.setObj o { ob with live := false }).emit st.id [.endOfLife o true] with
          store := t } : Machine P).emit st.id [.access { kind := .consume, place := ⟨ob.kind.root o, []⟩ },
            .access { kind := .write, place := Place.binding f.act x }] ∧ pend = [] := by
      simp only [endOfLife] at hr
      split at hr
      · cases hr
      rename_i ob look
      split at hr
      · cases hr
      rename_i alive
      split at hr
      · cases hr
      split at hr
      · cases hr
      rename_i v get
      split at hr
      · cases hr
      rename_i t put
      cases hr
      rw [Machine.emit_store] at get put
      exact ⟨ob, v, t, look, by simpa using alive, get, put, rfl, rfl⟩
    have kind : ob.kind = .shared := by
      obtain ⟨ob', here, kind⟩ := shared
      obtain rfl := Option.some.inj (look.symm.trans here)
      exact kind
    have root : m.store.root? (ob.kind.root o) = some v := get
    have empty : (m.store.setRoot (ob.kind.root o) none).root? (.binding f.act x) =
        some (.owned (.agg false 0 .nil)) :=
      (Store.root?_setRoot_other _ _ fun h => root_binding h.symm).trans held
    have mv : Moves R.order.home st.id st.holding [o] [] [] (fun _ => 0) (fun _ => 0) m
        (m₃.setStrand { st with steps := st.steps + 1, pending := [] ++ [] })
        (says R hist' (m₃.setStrand { st with steps := st.steps + 1, pending := [] ++ [] }).strands) := by
      have typed : (says R hist' (m₃.setStrand { st with steps := st.steps + 1, pending := [] ++ [] }).strands).holds
          (m.store.setRoot (ob.kind.root o) none) →
          (says R hist' (m₃.setStrand { st with steps := st.steps + 1, pending := [] ++ [] }).strands).holds t := by
        refine says_put (q := Place.binding f.act x) (fun H listed T named => ⟨T, by simp [RowKept.walk, Place.binding], ?_⟩)
          put
        obtain ⟨f', _, x', fn, k, b, tx, u, frames', place, point, body, decl, result, there⟩ :=
          (back.typed H listed).delivers st mem o _ first_
        obtain rfl := (List.cons.inj (frames.symm.trans frames')).1
        obtain ⟨_, rfl⟩ := Root.binding.inj (congrArg Place.root place)
        rw [((root_named reach back.names.1 mem top point named).decl body decl).1]
        rw [kind] at root
        exact received_good result ((back.before H listed (.state o) u there).root root)
      generalize says R hist' (m₃.setStrand { st with steps := st.steps + 1, pending := [] ++ [] }).strands = Θ
        at typed ⊢
      have first : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m
          ((m.setObj o { ob with live := false }).emit st.id [.endOfLife o true]) Θ :=
        ((Moves.dead look).trans (.emit _ _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl
      have store : ((m.setObj o { ob with live := false }).emit st.id [.endOfLife o true]).store = m.store :=
        Machine.emit_store _ _ _
      have second : Moves R.order.home st.id st.holding [o] [] [] (fun _ => 0) (fun q => heldCount q (some v)) m
          { (m.setObj o { ob with live := false }).emit st.id [.endOfLife o true] with
            store := m.store.setRoot (ob.kind.root o) none } Θ := by
        refine (first.trans (Moves.put (gone := [o]) (p := ⟨ob.kind.root o, []⟩) (w := none) (first.unique unique)
          (by rw [store]; exact Store.put_root _ _ _) (count.out mem first)
          (.inr (.inr ⟨rfl, o, List.mem_singleton_self o, ob.kind, rfl⟩)) fun _ h => nomatch h)).weaken
          (fun _ h => h) (fun _ h => h) fun q => ?_
        rw [store, get]
        show 0 + 0 + heldCount q (some v) = 0 + (0 + heldCount q (some v))
        omega
      have third := second.trans (Moves.put (gone := []) (p := Place.binding f.act x) (w := some v.received) (t := t)
        (second.unique unique) put (count.out mem second)
        (.inl ⟨f.act, x, rfl, ExitHistory.frame_ids reach live mem f top, count.active _ _ _ held⟩)
        fun _ _ => typed)
      rw [eq]
      refine Moves.gone (((third.trans (.emit _ _ _)).trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h)
        fun q => ?_) fun o h => by simpa using h
      have none_ : heldCount q ((m.store.setRoot (ob.kind.root o) none).get? (Place.binding f.act x)) = 0 := by
        show heldCount q ((m.store.setRoot (ob.kind.root o) none).root? (.binding f.act x)) = 0
        rw [empty]
        rfl
      show 0 + heldCount q (some v.received) + 0 + 0 + 0 = 0 + (heldCount q (some v) +
        heldCount q ((m.store.setRoot (ob.kind.root o) none).get? (Place.binding f.act x)) + 0 + 0)
      rw [none_, received_count]
      omega
    have store : (m₃.setStrand { st with steps := st.steps + 1, pending := [] ++ [] }).store = t := by
      rw [eq]
      exact Machine.emit_store _ _ _
    have ended : life (m₃.setStrand { st with steps := st.steps + 1, pending := [] ++ [] }) o = some false := by
      have here : life m₃ o = some false := by
        rw [eq]
        refine (life_emit _ _ _ o).trans ?_
        exact (life_emit (m.setObj o { ob with live := false }) st.id _ o).trans
          ((life_set look _ o).trans (by simp))
      exact here
    refine owed_step reach count live mem open_ due (qs := [])
      (st' := { st with steps := st.steps + 1, pending := [] ++ [] }) mv
      (by rw [setStrand_strands, endOfLife_strands hr]) rfl rfl rfl rfl rfl rfl rfl (fun _ h => by cases h)
      trivial (fun _ h => by cases h) (fun q there h => ?_) (fun a h => by cases h) (fun _ h => by cases h)
      ⟨fun q hq => ?_, List.nodup_nil, fun _ h => by cases h⟩ back
    · -- no part of the store has the object any longer
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
      · obtain ⟨rfl, _⟩ := Pending.endOfLife.inj h
        rw [store] at there
        obtain ⟨k, there⟩ := there
        obtain ⟨w, rfl, _⟩ := put_root_value put
        have there : (((m.store.setRoot (ob.kind.root o) none).setRoot (.binding f.act x) w).root?
            (k.root o)).isSome = true := there
        rw [Store.root?_setRoot_other _ _ fun h => root_binding h] at there
        by_cases same : k = ob.kind
        · rw [same, Store.root?_setRoot_self] at there
          cases there
        · rw [Store.root?_setRoot_other _ _ fun h => same (root_inj h).1] at there
          obtain ⟨z, there⟩ := Option.isSome_iff_exists.mp there
          obtain ⟨ob', look', kind'⟩ := count.registry.state k _ z there
          obtain rfl := Option.some.inj (look.symm.trans look')
          exact (same kind'.symm).elim
      · cases h
    · -- it lived until now, so no strand owed the release of its state
      obtain rfl := List.mem_singleton.mp hq
      refine ⟨.inr ⟨fun h => ?_, ended⟩, List.not_mem_nil⟩
      have lives : life m q = some true := by
        unfold life
        rw [look]
        exact congrArg some alive
      rw [(count.released q h).1] at lives
      cases lives

theorem pending (reach : R.Reached m) (run : R.AgreedRun m) (count : Count R (fun _ => 0) m hist) (live : m.ended = none)
    (mem : st ∈ m.strands) (open_ : st.completed = false) {p : Pending} {rest : List Pending}
    (due : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e)
    (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  have unique : Unique m.store := reach.2.2.1.wellFormed.2.1
  have out := count.out mem (Moves.still (home := R.order.home) (Θ := .nothing) (s := st.id) (hs := st.holding)
    (m' := m) rfl rfl rfl rfl rfl)
  have ready := (count.queue st mem).ready
  have item := (count.queue st mem).items p (by rw [due]; exact List.mem_cons_self)
  have once := count.owed_once mem
  rw [due] at ready once
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      obtain ⟨v, t, M, os, get, put, store, mid, ends, exact_⟩ := release_parts hr
      -- the walk visits what the place holds, and the place is the strand's to take
      have visits : ∀ w, v = .owned w → Visits (walk w) w := fun w h =>
        release_visits count mem due (by rw [get, h])
      have facts : ((∃ a x, q.root = .binding a x ∧ R.order.home a.1 = st.id ∧ a ∈ m.store.acts) ∨
            (∃ o ∈ st.holding, q.root = .state o) ∨
            ((none : Option Held) = none ∧ ∃ o ∈ StrandCount.statesOf [.release q walk],
              ∃ k : ObjKind, q = ⟨k.root o, []⟩)) ∧
          StrandCount.Ready (Edged R m) R.order.home st.id t rest ∧ ∀ (k : ObjKind) o, q = ⟨k.root o, []⟩ → ¬ Home t o := by
        rcases item with ⟨a, x, root⟩ | ⟨k, o, rfl, _, _, _⟩
        · obtain ⟨own, _, _, next⟩ := ready.1 a x root
          refine ⟨.inl ⟨a, x, root, own, ?_⟩, next v t get put, fun k o h => ?_⟩
          · cases hv : m.store.root? q.root with
            | none => rw [FrameStep.get?_of_root?_none hv] at get; cases get
            | some z => exact count.active a x z (by rw [← root]; exact hv)
          · rw [h] at root
            exact (root_binding (show k.root o = .binding a x from root)).elim
        · have set : some (m.store.setRoot (k.root o) none) = some t := put
          have set := Option.some.inj set
          have here : m.store.root? (k.root o) = some v := get
          have mine : o ∈ StrandCount.statesOf [.release ⟨k.root o, []⟩ walk] :=
            List.mem_filterMap.mpr ⟨_, List.mem_cons_self, stateOf_root k o walk⟩
          refine ⟨.inr (.inr ⟨rfl, o, mine, k, rfl⟩), ?_, fun k' o' h => ?_⟩
          · refine ready_sub id (ready.2 fun a x root => root_binding (show k.root o = .binding a x from root))
              fun a x _ => ?_
            rw [← set]
            exact Store.root?_setRoot_other _ _ fun h => root_binding h.symm
          · obtain ⟨_, same⟩ := root_inj (show k.root o = k'.root o' from congrArg Place.root h)
            rw [← same, ← set]
            rintro ⟨j, there⟩
            by_cases eq : j = k
            · rw [eq, Store.root?_setRoot_self] at there
              cases there
            · rw [Store.root?_setRoot_other _ _ fun h => eq (root_inj h).1] at there
              obtain ⟨z, root⟩ := Option.isSome_iff_exists.mp there
              obtain ⟨ob, found, kind⟩ := count.registry.state k o v here
              obtain ⟨ob', found', kind'⟩ := count.registry.state j o z root
              obtain rfl := Option.some.inj (found.symm.trans found')
              exact eq (kind'.symm.trans kind)
      obtain ⟨here, next, cleared⟩ := facts
      have mv : Moves R.order.home st.id st.holding (StrandCount.statesOf [.release q walk]) [] pend (fun _ => 0)
        (fun _ => 0) m
          (m₃.setStrand { st with steps := st.steps + 1, pending := pend ++ rest })
          (says R hist' (m₃.setStrand { st with steps := st.steps + 1, pending := pend ++ rest }).strands) := by
        refine Moves.gone ((((Moves.put unique put out here fun _ h => nomatch h).trans (mid _ _ _ _)).trans (.ends ends)).trans
          (.setStrand _ _) |>.weaken (fun _ h => h) (fun _ h => by simpa using h) fun o => ?_)
          fun o h => by simpa using h
        have same : os.count o = heldCount o (m.store.get? q) := by
          rw [get]
          rcases exact_ with ⟨w, rfl, rfl⟩ | ⟨rfl, none_⟩
          · exact (visits w rfl).count_eq o
          · show 0 = v.handleList.count o
            rw [none_]
            rfl
        show 0 + 0 + os.count o + 0 + 0 = 0 + (heldCount o (m.store.get? q) + 0 + 0 + 0)
        omega
      have final : (m₃.setStrand { st with steps := st.steps + 1, pending := pend ++ rest }).store = t :=
        ends.store.trans store
      refine owed_step reach count live mem open_ due (qs := pend)
        (st' := { st with steps := st.steps + 1, pending := pend ++ rest }) mv
        (by rw [setStrand_strands, release_strands hr]) rfl rfl rfl rfl rfl rfl rfl (fun _ h => h)
        (by rw [final]; exact ready_ends ends.lifes (ready_sub back.early next fun _ _ _ => rfl)) (fun p hp => ?_) (fun o root h => ?_)
        (fun a h => by cases h) (fun q hq o d eq => by
          obtain ⟨_, is⟩ := ends.unreceived q hq
          rw [is] at eq
          cases eq) (.tail once (statesOf_ends ends.lifes)) back
      · obtain ⟨o, rfl⟩ := ends.unreceived p hp
        exact ⟨fun some_ => (some_ rfl).elim, ends.done o none hp⟩
      · rcases h with ⟨_, h⟩ | ⟨k, w, h⟩
        · cases h
        · rw [final] at root
          exact (cleared k o (Pending.release.inj h).1 root).elim
  | endOfLife o r =>
    obtain ⟨shared, spent⟩ := item
    cases r
    rotate_left
    · exact delivery reach run count live mem open_ due (shared (by simp)) spent hss back
    cases hr : endOfLife m st.id o none with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have life : ∃ ob w, m.obj? o = some ob ∧ m₃ = (m.setObj o { ob with live := false }).emit st.id
          [.endOfLife o false] ∧ m₃.walk? o = some w ∧ pend = [.release ⟨ob.kind.root o, []⟩ w] := by
        simp only [endOfLife] at hr
        split at hr
        · cases hr
        · rename_i ob found
          split at hr
          · cases hr
          · split at hr
            · rename_i w hw
              cases hr
              exact ⟨ob, w, found, rfl, hw, rfl⟩
            · cases hr
      obtain ⟨ob, w, found, eq, walk_, rfl⟩ := life
      have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m
          (m₃.setStrand { st with steps := st.steps + 1, pending := [.release ⟨ob.kind.root o, []⟩ w] ++ rest })
          (says R hist' (m₃.setStrand { st with
            steps := st.steps + 1, pending := [.release ⟨ob.kind.root o, []⟩ w] ++ rest }).strands) := by
        rw [eq]
        exact (((Moves.dead found).trans (.emit _ _ _)).trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h)
          fun _ => rfl
      have store : (m₃.setStrand { st with
          steps := st.steps + 1, pending := [.release ⟨ob.kind.root o, []⟩ w] ++ rest }).store = m.store := by
        rw [eq]
        exact Machine.emit_store _ _ _
      refine owed_step reach count live mem open_ due (qs := [.release ⟨ob.kind.root o, []⟩ w])
        (st' := { st with steps := st.steps + 1, pending := [.release ⟨ob.kind.root o, []⟩ w] ++ rest }) mv
        (by rw [setStrand_strands, endOfLife_strands hr]) rfl rfl rfl rfl rfl rfl rfl (fun _ h => by cases h)
        ?_ (fun p hp => ?_) (fun o' _ h => ?_) (fun a h => by cases h)
        (fun q hq o d eq => by rw [List.mem_singleton.mp hq] at eq; cases eq) ?_ back
      · rw [store]
        exact ⟨fun a x root => (root_binding (show ob.kind.root o = .binding a x from root)).elim,
          fun _ => ready_sub back.early (ps := rest) ready fun _ _ _ => rfl⟩
      · rw [List.mem_singleton.mp hp]
        obtain ⟨ob', there, same⟩ := mv.kinds o ob found
        exact .inr ⟨ob.kind, o, rfl, mv.spent o spent, walk_, ob', there, same⟩
      · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
        · cases h
          exact .inr ⟨ob.kind, w, List.mem_cons_self⟩
        · cases h
      · -- the object lived until now, so no strand owed the release of its state
        obtain ⟨ob', found', _, alive⟩ := reach.2.2.1.wellFormed.2.2.2.2.2.2 st mem o none
          (by rw [due]; exact List.mem_cons_self)
        have lives : HandleCount.life m o = some true := by
          unfold HandleCount.life
          rw [found']
          exact congrArg some alive
        have unowed : o ∉ releasing m.strands := fun h => by
          rw [(count.released o h).1] at lives
          cases lives
        have ended : HandleCount.life (m₃.setStrand { st with
            steps := st.steps + 1, pending := [.release ⟨ob.kind.root o, []⟩ w] ++ rest }) o = some false := by
          rw [eq]
          refine (life_emit _ _ _ o).trans ((life_set found _ o).trans ?_)
          simp
        have root := count.live o lives (count.free spent.2)
        have mine : ∀ q ∈ StrandCount.statesOf rest, q ∈ releasing m.strands := fun q hq =>
          List.mem_flatMap.mpr ⟨st, mem, by rw [due]; exact hq⟩
        have after : StrandCount.statesOf ([.release ⟨ob.kind.root o, []⟩ w] ++ rest) = o :: StrandCount.statesOf rest :=
          (statesOf_append _ _).trans (congrArg (· ++ StrandCount.statesOf rest)
            (show StrandCount.statesOf [.release ⟨ob.kind.root o, []⟩ w] = [o] by cases ob.kind <;> rfl))
        refine ⟨fun _ h => (by cases h), ?_, fun q hq => ?_⟩
        · rw [after]
          exact List.nodup_cons.mpr ⟨fun h => unowed (mine o h), once⟩
        · rw [after] at hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact .inr ⟨unowed, ended, by rw [store]; exact root⟩
          · exact .inl hq
  | drop a =>
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · rename_i idle
      cases hss
      have clean : Clean m.store a := clean_activation (by simpa using idle)
      have store : ((m.emit st.id (activationEnd m a)).dropActivation a).store = m.store.dropActivation a := by
        rw [Machine.dropActivation_store, Machine.emit_store]
      have emitted := Moves.emit (home := R.order.home) (s := st.id) (hs := st.holding)
        (Θ := says R hist' (((m.emit st.id
        (activationEnd m a)).dropActivation a).setStrand { st with
          steps := st.steps + 1, pending := rest
          completed := st.completed || (st.frames.isEmpty && rest.isEmpty) }).strands) m st.id (activationEnd m a)
      have dropped := emitted.trans (.drop (a := a) (emitted.unique unique) (count.out mem emitted) (fun x v root => by
        rw [Machine.emit_store] at root
        exact clean x v root))
      have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m
          (((m.emit st.id (activationEnd m a)).dropActivation a).setStrand { st with
            steps := st.steps + 1, pending := rest
            completed := st.completed || (st.frames.isEmpty && rest.isEmpty) }) _ :=
        (dropped.trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl
      refine owed_step reach count live mem open_ due (qs := []) (st' := { st with
          steps := st.steps + 1, pending := rest
          completed := st.completed || (st.frames.isEmpty && rest.isEmpty) }) mv
        (by rw [setStrand_strands, Machine.dropActivation_strands, Machine.emit_strands]) rfl rfl rfl rfl rfl rfl rfl
        (fun _ h => h) ?_ (fun _ h => by cases h) (fun o _ h => ?_) (fun x h hx => ?_)
        (fun _ h => by cases h) (.tail once rfl) back
      · refine ready_sub back.early (ready : StrandCount.Ready (Edged R m) R.order.home st.id m.store (.drop a :: rest)).2.2
          fun _ _ _ => ?_
        show ((m.emit st.id (activationEnd m a)).dropActivation a).store.root? _ = _
        rw [store]
      · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      · have hx : x ∈ ((m.emit st.id (activationEnd m a)).dropActivation a).store.acts := hx
        rw [store, Pending.drop.inj h] at hx
        exact (FrameStep.mem_drop.mp hx).2 rfl

theorem joining (reach : R.Reached m) (joins : Joins R m.strands) (count : Count R (fun _ => 0) m hist)
    (live : m.ended = none) (found : m.strand? st.id = some st) (open_ : st.completed = false)
    (more : m.exhausted R.env = false) (idle : st.pending = []) {ids : List StrandId} {next : P} {g : Frame P}
    {rest : List (Frame P)} (mode : st.mode = .joining ids [] next) (frames : st.frames = g :: rest)
    (waits : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (hss : stepStrand R.code R.env m st.id = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have all := reached_inv1 reach.1 reach.2.2.1
  have nd := all.1.1
  have unique : Unique m.store := reach.2.2.1.wellFormed.2.1
  have strands := joining_full live found open_ more idle mode frames hss
  have done := joining_done live found open_ more idle mode hss
  have within : st.within = [] := (all.1.2.2 st mem).within
  have redirect : st.redirect = [] := (all.1.2.2 st mem).redirect
  have homes := waits.home reach.2.2.1
  have waited : kids st = ids ++ (g :: rest).flatMap (·.children) := by simp [kids, awaited, mode, frames]
  have below : ∀ i ∈ ids, i ≠ st.id := by
    intro i hi eq
    obtain ⟨w, some_, child⟩ := joins.child st mem i (by rw [waited]; exact List.mem_append_left _ hi)
    rw [eq] at child
    exact some_ (List.self_eq_append_right.mp child)
  have finished : ∀ i ∈ ids, ∀ y ∈ m.strands, y.id = i → y.completed = true := by
    intro i hi y hy eq
    have at_ : m.strand? i = some y := by
      rw [← eq]
      exact strand?_of_nodup nd hy
    have no := List.find?_eq_none.mp done i hi
    simpa [at_] using no
  have step := hss
  simp only [stepStrand, live, found, open_, more, idle, mode, done, reduceCells_nil, Bool.false_eq_true,
    ↓reduceIte] at step
  split at step
  · rename_i M joined
    obtain ⟨eq, _⟩ := StrandStep.next.inj step
    -- the join's writes take the results it waited for
    have written : ∃ a : ObjId → Nat, Moves R.order.home st.id st.holding [] [] [] a (fun _ => 0) m M
          (says R hist' m₂.strands) ∧
        (∀ o, a o = owed m.strands ids o) ∧ ∀ o, M.outstanding o = m.outstanding o := by
      obtain ⟨_, _, _, _, _, _, _, _, kind, _⟩ := waits
      rcases kind with ⟨_, none_⟩ | ⟨name, i, y, _, rfl, at_, to⟩
      · have to : ∀ i ∈ ids, ∀ y, m.strand? i = some y → y.resultTo = none := by
          intro i hi y hy
          have h := none_ i hi
          have hy : strandAt m.strands i = some y := hy
          rw [hy] at h
          simpa using h
        have same := join_none (fun i hi y hy => to i hi y (by
          simp only [Machine.strand?, Machine.emit_strands] at hy
          exact hy)) joined
        rw [same]
        exact ⟨_, .emit _ _ _, fun o => (owed_none (fun y hy hi => joins.unbound y hy
          (to y.id hi y (strand?_of_nodup nd hy))) o).symm, outstanding_emit _ _ _⟩
      · obtain ⟨hy, yid⟩ := strandAt_some at_
        have at_ : (m.emit st.id ([i].map EvKind.join)).strand? i = some y := by
          simp only [Machine.strand?, Machine.emit_strands]
          exact at_
        obtain ⟨⟨a, n, root, own⟩, quiet⟩ := count.wait st mem i (by rw [mode]; exact List.mem_cons_self) y hy yid _ to
        have joined : joinResults (m.emit st.id ([i].map EvKind.join)) st.id st.reach [i] = .ok M := joined
        simp only [joinResults, at_, to] at joined
        cases result : y.result with
        | none => simp [result] at joined
        | some v =>
          simp only [result] at joined
          split at joined
          · rename_i M' wrote
            have wrote : lifecycleWrite (m.emit st.id ([i].map EvKind.join)) st.id st.reach.writeHolding
                (st.reached (Place.binding g.act name)) v = .ok M' := wrote
            rw [Strand.reached_nil redirect, Except.ok.inj joined] at wrote
            have start := Moves.emit (home := R.order.home) (s := st.id) (hs := st.holding)
              (Θ := says R hist' m₂.strands) m st.id
              ([i].map EvKind.join)
            have put := Moves.write (home := R.order.home) (s := st.id) (start.unique unique) wrote
              (count.out mem start)
              (fun _ h => ExitSeparate.writeHolding_mem within h) (fun a' x root' _ => by
                rw [← (Root.binding.inj (root.symm.trans root')).1]
                exact own) (fun t put before => says_put (fun H eq T' root => ⟨T', by simp [RowKept.walk, Place.binding],
                  (back.typed H eq).results y hy v result g.act name to
                    ⟨st, mem, .inl ⟨g, rest, frames, rfl, by rw [mode, yid]; exact List.mem_cons_self⟩⟩ T' root⟩)
                  put before)
            refine ⟨fun o => v.handleList.count o, (start.trans put).weaken (fun _ h => h) (fun _ h => h) fun o => ?_,
              fun o => ?_, fun o => ?_⟩
            · have none_ := quiet_count quiet o
              show 0 + v.handleList.count o + 0 = v.handleList.count o +
                (0 + heldCount o ((m.emit st.id ([i].map EvKind.join)).store.get? (Place.binding g.act name)))
              rw [Machine.emit_store, none_]
              omega
            · have one := owed_one nd hy o
              rw [result, yid] at one
              exact one.symm
            · simp only [lifecycleWrite] at wrote
              split at wrote
              · cases wrote
                rw [outstanding_emit]
                exact outstanding_emit m _ _ o
              · cases wrote
          · cases joined
    obtain ⟨a, mv, amount, same⟩ := written
    have out := count.out mem (Moves.still (home := R.order.home) (Θ := .nothing) (s := st.id) (hs := st.holding)
      (m' := m) rfl rfl rfl rfl rfl)
    have ended := mv.trans (.emit M st.id ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd M)))
    have dropped := ended.trans (.drops (as := ids.map fun i => ((i, 0) : ActId)) (ended.unique unique)
      (fun o ho => ⟨by rw [outstanding_emit, same]; exact (out o ho).1, ended.shared (out o ho).2⟩) (fun x hx n v root => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        rw [Machine.emit_store] at root
        have root := mv.others (i, 0) n v (fun same => below i hi ((homes i hi).symm.trans same)) List.not_mem_nil root
        have named : i ≠ [] := by
          obtain ⟨n, child⟩ := joins.child st mem i (by rw [waited]; exact List.mem_append_left _ hi)
          exact child.2 ▸ fun none_ => child.1 (List.append_eq_nil_iff.mp none_).2
        obtain ⟨y, hy, eq, c⟩ := ((count.cover _ (count.active _ _ _ root)).resolve_left
          fun h => named (Prod.mk.inj h.1).1).resolve_left fun aside => aside.2 (homes i hi)
        have complete := finished i hi y hy (eq.symm.trans (homes i hi))
        rcases c with ⟨k, hk, _⟩ | c | ⟨_, clean⟩
        · rw [(all.1.2.2 y hy).done complete] at hk
          cases hk
        · rw [joins.done y hy complete] at c
          cases c
        · exact clean n v root))
    have mv : Moves R.order.home st.id st.holding [] [] [] a (fun _ => 0) m m₂ (says R hist' m₂.strands) := by
      generalize says R hist' m₂.strands = Θ at dropped ⊢
      rw [← eq]
      exact (dropped.trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun o => by simp
    obtain ⟨st', def_⟩ : ∃ y : Strand P, y = { st with
        steps := st.steps + 1, mode := .run, frames := { g with point := next } :: rest } := ⟨_, rfl⟩
    rw [← def_] at strands
    have id : st'.id = st.id := by rw [def_]
    have run : st'.mode = .run := by rw [def_]
    have after : kids st' = (g :: rest).flatMap (·.children) := by
      rw [def_]
      simp [kids, awaited]
    have nil : m.strands ++ [] = m.strands := List.append_nil _
    refine count.one live nd mv mem rfl id strands (by rw [def_]) (fun o => ?_)
      (fun o h no => (no (by rw [def_]; exact h)).elim) (.empty (by rw [def_]; exact idle)) (fun _ h => by cases h)
      (fun _ _ owes => (owes.not_empty idle).elim) (fun x _ _ c => ?_) (fun i hi => by rw [run] at hi; cases hi)
      (.empty (by rw [def_]; exact idle)) back
      (fun a' i' => Linked.back (congrArg awaited run) fun k hk j hj => by
        rw [def_] at hk
        rw [frames]
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨g, List.mem_cons_self, rfl, hj⟩
        · exact ⟨k, List.mem_cons_of_mem _ hk, rfl, hj⟩) (fun _ _ _ h => .inl (by rw [def_] at h; exact h))
      (fun _ _ => .empty (by rw [def_]; exact idle)) (fun _ h => .inl (by rw [def_] at h; exact h))
    · obtain ⟨l, r, split, set⟩ := split_set nd mem id
      have whole : (claimed m.strands).Perm (ids ++ claimed (setL m.strands st')) := by
        refine List.perm_iff_count.mpr fun i => ?_
        rw [set, split]
        simp only [claimed_append, claimed_cons, List.count_append, waited, after]
        omega
      have apart := List.nodup_append.mp (whole.nodup_iff.mp joins.once)
      have sum := hands_join (extra := []) (st' := st') (gone := ids) (by rw [nil]; exact nd) mem id
        (fun h => below _ h rfl) (fun _ h => by cases h) (fun y _ _ => by
          rw [nil]
          exact ⟨by rw [whole.mem_iff, List.mem_append, or_comm], fun ⟨h1, h2⟩ => apart.2.2 _ h2 _ h1 rfl⟩) o
      rw [nil] at sum
      have none_ := joins.unfinished st mem open_
      have before : part (claimed m.strands) st o = mark st o := by simp [part, none_, heldCount]
      have later : part (claimed (setL m.strands st')) st' o = mark st o := by
        have result : st'.result = none := by rw [def_]; exact none_
        have holding : st'.holding = st.holding := by rw [def_]
        simp [part, mark, result, holding, heldCount, run, mode, Mode.begun]
      rw [before, later] at sum
      have eq := amount o
      show hands (setL m.strands st') o + 0 + a o = hands m.strands o + 0 + 0
      omega
    · rcases c with ⟨k, hk, act⟩ | c | ⟨c, _⟩
      · left
        rw [def_]
        rw [frames] at hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨_, List.mem_cons_self, act⟩
        · exact ⟨k, List.mem_cons_of_mem _ hk, act⟩
      · rw [idle] at c
        cases c
      · rw [open_] at c
        cases c
  · cases step

theorem atomic (reach : R.Reached m) (count : Count R (fun _ => 0) m hist)
    (live : m.ended = none) (found : m.strand? st.id = some st) (open_ : st.completed = false)
    (more : m.exhausted R.env = false) (idle : st.pending = []) {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} {g : Frame P} {rest : List (Frame P)}
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = g :: rest) (free : st.holding = [])
    (hss : stepStrand R.code R.env m st.id = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m m₂ (says R hist' m₂.strands) := by
    have step := hss
    simp only [stepStrand, live, found, open_, more, idle, mode, Bool.false_eq_true, ↓reduceIte] at step
    simp only [atomicStep] at step
    split at step
    · split at step
      · cases step
        exact ((Moves.emit _ _ _).trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl
      · cases step
    · split at step
      · cases step
      · split at step
        · cases step
        · cases step
          exact ((Moves.emit _ _ _).trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl
        · split at step
          · cases step
            exact .setStrand _ _
          · cases step
  -- the guard of a statement that takes effect found each held state
  have effect : ∀ {st' : Strand P}, m₂.strands = setL m.strands st' → st'.id = st.id → st'.mode = .run →
      ∀ q ∈ hd.held o, Shared m q := by
    intro st' strands id run q hq
    obtain ⟨x, strands', id', _, kinds⟩ := atomic_out live found open_ more idle mode frames hss
    have here : st' ∈ setL m.strands x := by
      rw [← strands', strands]
      exact List.mem_map.mpr ⟨st, mem, by rw [id]; simp⟩
    rcases Strands.mem_setL here with ⟨rfl, _⟩ | ⟨_, ne⟩
    · rcases kinds with ⟨_, _, ⟨_, waits, _⟩⟩ | ⟨_, _, _, words, free, _⟩
      · rw [run] at waits
        cases waits
      · have fit := reach.known.contents.guardFit live (reach.2.2.1.calm more) st mem
        unfold guardStateFit at fit
        simp only [idle, mode, words, Option.isSome_none, free, Bool.false_or] at fit
        split at fit
        · obtain ⟨⟨x, _⟩, _, both⟩ := List.any_eq_true.mp (List.all_eq_true.mp fit q hq)
          have typed := (Bool.and_eq_true_iff.mp both).2
          split at typed
          · obtain ⟨v, root⟩ := Option.isSome_iff_exists.mp (CountControls.state_there typed)
            exact count.registry.state .shared q v root
          · cases typed
        · cases fit
    · exact (ne (id.trans id'.symm)).elim
  rcases atomic_full live found open_ more idle mode frames hss with ⟨seen', strands⟩ | strands
  · refine count.same live nd mv mem rfl (by exact rfl) strands rfl rfl (by simp [kids, awaited, mode]) (fun q => ?_)
      (fun _ h => h) idle idle open_ (fun k hk => ⟨k, hk, rfl⟩) (fun i hi => by cases hi) back
      (fun a i link => by
        refine Linked.back ?_ ?_ link
        · exact rfl
        · exact fun k hk j hj => ⟨k, hk, rfl, hj⟩)
    simp [mark, mode, Mode.begun]
  · refine count.same live nd mv mem rfl (by exact rfl) strands rfl rfl (by simp [kids, awaited, mode, frames])
      (fun q => ?_) (fun q hq => by rw [free] at hq; cases hq) idle idle open_ (fun k hk => ?_)
      (fun i hi => by cases hi) back
      (fun a i link => by
        refine Linked.back ?_ ?_ link
        · exact rfl
        intro k hk j hj
        rw [frames]
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨g, List.mem_cons_self, rfl, hj⟩
        · exact ⟨k, List.mem_cons_of_mem _ hk, rfl, hj⟩)
      (fun q hq => .inr (mv.shared (effect strands rfl rfl q hq)))
    · simp [mark, free, mode, Mode.begun]
    · rw [frames] at hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨k, List.mem_cons_of_mem _ hk, rfl⟩

/-- What a list of the machine a step leaves takes: it goes on from the list of
the machine before, the rows keep the types of the handles they hand on, and no
literal of the program holds a handle. -/
def Listed (R : SeqRun C P Ty) (hist hist' : Option (List (ObjId × ObjKind × Ty))) (m : Machine P) (s : StrandId) : Prop :=
  ∀ H', hist' = some H' → R.RowsKeepHandleTypesAt m ∧ literalsWithoutHandles R.prog = true ∧
    ∃ H, hist = some H ∧ Grows R H H' m s

omit [Code C P] in
/-- An activation a strand owes the drop of is one it runs. -/
theorem drops_home {s : StrandId} {fs : List (Frame P)} : ∀ {ps : List Pending}, ExitHistory.Due R s fs ps →
    ∀ a ∈ StrandOrigins.dropsOf ps, R.order.home a.1 = s
  | [], _, _, ha => absurd ha List.not_mem_nil
  | .drop b :: ps, due, a, ha => by
    have ha : a ∈ b :: StrandOrigins.dropsOf ps := ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (due 0 _ _ rfl).2.1
    · exact drops_home (ps := ps) (fun i head tail at_ => due (i + 1) head tail at_) a ha
  | .release _ _ :: ps, due, a, ha =>
    drops_home (ps := ps) (fun i head tail at_ => due (i + 1) head tail at_) a ha
  | .endOfLife _ _ :: ps, due, a, ha =>
    drops_home (ps := ps) (fun i head tail at_ => due (i + 1) head tail at_) a ha

/-- A step adds events to those before it, leaves each other strand that owes
a step its activations, and passes on the types of the handles it holds. -/
theorem whole_step (reach : R.Reached m) (joins : Joins R m.strands) (found : m.strand? st.id = some st)
    (count : Count R (fun _ => 0) m hist) (listed : Listed R hist hist' m st.id)
    (names : StatementBindings.Back R m m₂) (homes : ∀ x ∈ m₂.strands, R.order.home x.id = x.id)
    (hss : stepStrand R.code R.env m st.id = .next m₂ e) :
    Whole R st.id m m₂ hist' := by
  have inv := reach.2.2.1.inv
  have more := ((FrameStep.frameWalk R.code R.env st.id).strandStep (FrameStep.Rel.refl inv) hss).trace
  refine ⟨names, homes, fun h => h.back more, fun y hy ne owes a ha eq => ?_, fun H' eq => ?_⟩
  rotate_right
  · obtain ⟨rows, _, H, before, grows⟩ := listed H' eq
    have live := (stepStrand_next_shape hss).1
    have once := fun o t t' h h' => grows.once o t t' (grows.keeps _ h) (grows.keeps _ h')
    exact (count.typed H before).passed reach count.registry count.active grows names (.inr fun st hst f s os cap o ho =>
      (begin_typed rows reach.bare count.registry once (count.typed H before) hst live
        (reach.2.2.1.calm (stepStrand_next_shape hss).2.2) cap ho).imp fun _ h => h.1)
  have record := reach.2.2.1.everyone st.id st found
  obtain ⟨_, moved⟩ := StrandOrigins.own inv record found hss
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  have there := strand?_of_nodup nd hy
  rcases moved.dropped a ha with stays | mine | ⟨i, z, rfl, hz, done⟩
  · exact stays
  · have mem := List.mem_of_find?_eq_some found
    have home : R.order.home a.1 = st.id := by
      rcases List.mem_append.mp mine with held | owed
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp held
        exact ExitHistory.frame_ids reach (stepStrand_next_shape hss).1 mem g hg
      · exact drops_home (ExitHistory.due_at reach found) a owed
    exact (ne (eq.symm.trans home)).elim
  · have zid : z.id = i := ExitOthers.strand_id hz
    have home := reach.2.2.1.home (List.mem_of_find?_eq_some hz)
    rw [zid] at home
    have eq : i = y.id := home.symm.trans eq
    rw [eq, there] at hz
    obtain rfl := Option.some.inj hz
    exact (owes (joins.done y hy done)).elim

/-- A row that completes leaves its control a machine whose handles are counted
(`CountControls.Taken`). -/
theorem row_taken (keeps : R.RowsKeepHandlesAt m) (joins : Joins R m.strands) (reach : R.Reached m)
    (run : R.AgreedRun m) (count : Count R (fun _ => 0) m hist) (listed : Listed R hist hist' m st.id)
    (names : StatementBindings.Back R m m₂) {f : Frame P} {callers : List (Frame P)}
    {store : Store} {evs : List RowEvent} {ctl : Control P} (running : R.Running m st.id st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) :
    ∃ fn j b node, CountControls.Taken R m st f callers store evs ctl (m.afterRow st.id store evs) fn j b node
      hist hist' m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  have strands : (m.afterRow st.id store evs).strands = m.strands := by
    simp only [Machine.afterRow, Machine.noteClaims_strands, Machine.emit_strands]
  have counts : ∀ o, (m.afterRow st.id store evs).counts o = m.counts o := fun o => by
    unfold Machine.afterRow
    rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl
  obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach running res
  have row : Hold.RowStep R m st f callers store ctl (m.afterRow st.id store evs) fn j b node :=
    ⟨mem, frames, running.2.2.2.2.1, shape.redirect, running.2.2.2.1, rf,
      fun a x hpr => row_roots reach (hold_inv reach) running res rf frames hpr, strands,
      by rw [Machine.afterRow_store], counts⟩
  have fresh_ : ∀ o ob, (o, ob) ∈ (m.afterRow st.id store evs).objects → o.2 < (m.counts o.1).creations := by
    intro o ob h
    obtain ⟨ob', h⟩ := claims_objects _ _ h
    refine reach.2.2.1.wellFormed.2.2.2.2.1 o ob' ?_
    have same : (Machine.emit ({ m with store := store } : Machine P) st.id (evs.map RowEvent.toEvKind)).objects =
        m.objects := by
      unfold Machine.emit
      split <;> rfl
    rw [same] at h
    exact h
  -- a root with a type after the step has it before, or nothing yet
  have moves := row_moves (Θ := .nothing) reach run keeps count running frames res fun _ => trivial
  have typed : (says R hist' m₂.strands).holds store := by
    intro H' eq r t root
    obtain ⟨rows, plain, H, before, grows⟩ := listed H' eq
    have active := moves.active count.active
    have registry := moves.registry count.registry
    rw [Machine.afterRow_store] at active
    rcases root.before grows names.1 with old | ⟨a, x, rfl, new⟩ | ⟨k, o, t', rfl, new⟩
    · have once := fun o t t' h h' => grows.once o t t' (grows.keeps _ h) (grows.keeps _ h')
      exact ((row_typed rows plain reach run count.registry once (count.typed H before) running res).1 r t old).mono
        grows.keeps
    · refine good_root fun v here => absurd (active _ _ _ here) ?_
      have exec := res
      unfold Realized.result at exec
      rw [(row_kept _ ⟨reach.2.2.1.wellFormed.2.1, count.active, rfl⟩ exec).acts]
      exact new
    · refine good_root fun v here => ?_
      obtain ⟨ob, found, _⟩ := registry.state k o v (by rw [Machine.afterRow_store]; exact here)
      have mem : ∃ ob, (o, ob) ∈ (m.afterRow st.id store evs).objects := by
        obtain ⟨⟨q, w⟩, first, _⟩ := Option.map_eq_some_iff.mp found
        have key : q = o := by simpa using List.find?_some first
        exact ⟨w, key ▸ List.mem_of_find?_eq_some first⟩
      obtain ⟨ob', mem⟩ := mem
      have there := fresh_ o ob' mem
      obtain ⟨_, g, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, key⟩ := new
      rw [key] at there
      exact absurd there (Nat.lt_irrefl _)
  refine ⟨fn, j, b, node, reach, run, count, joins, running, res, row,
    row_moves reach run keeps count running frames res fun _ => typed, fresh_, ?_, fun H' eq => ?_,
    fun H' eq e there p mem => ?_⟩
  rotate_left
  · obtain ⟨_, _, H, _, grows⟩ := listed H' eq
    exact ⟨H, grows⟩
  · obtain ⟨rows, plain, H, before, grows⟩ := listed H' eq
    have once := fun o t t' h h' => grows.once o t t' (grows.keeps _ h) (grows.keeps _ h')
    exact grows.keeps _ ((row_typed rows plain reach run count.registry once (count.typed H before) running res).2 fn j
      b node e rf.point rf.body rf.hn there p mem)
  obtain ⟨new, added, _⟩ := ExitSeparate.afterRow_new m st.id store evs (ExitHistory.recording reach)
  rw [added]
  simp

/-- A step of a strand keeps the count of handles, and the types of the handles
of a list where the machine it leaves has one, but one that ends the execution
by a host call, whose machine counts them still. -/
theorem step (keeps : R.RowsKeepHandlesAt m) (bare : ∀ u, R.PassesThrough m u → R.HostValuesHoldNoHandleAt u)
    (exits : R.ExitsWalkTheirTypeAt m) (joins : Joins R m.strands) (reach : R.Reached m) (run : R.AgreedRun m)
    (count : Count R (fun _ => 0) m hist) (listed : Listed R hist hist' m s)
    (homes : ∀ x ∈ m₂.strands, R.order.home x.id = x.id) (hss : stepStrand R.code R.env m s = .next m₂ e) :
    Count R (fun _ => 0) m₂ hist' ∨ (m₂.ended.isSome = true ∧ HandlesCountedIn m₂ ∧ EndsByHost m₂.trace) := by
  have names := StatementBindings.step_back reach (StatementBindings.bindersTyped_reached reach) hss
  obtain ⟨live, ⟨st, found, open_⟩, more⟩ := stepStrand_next_shape hss
  obtain rfl : st.id = s := ExitOthers.strand_id found
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  have back := whole_step reach joins found count listed names homes hss
  cases due : st.pending with
  | cons p rest =>
    rw [stepStrand_pending live found open_ more due] at hss
    exact .inl (pending reach run count live mem open_ due hss back)
  | nil =>
    rcases shape.mode with mode | ⟨g, rest, ids, next, frames, mode, waits⟩ |
        ⟨g, rest, o, hd, seen, next, frames, mode, free, _⟩ | ⟨g, rest, k, dest, writes, produced, frames, mode⟩
    · have whole := hss
      rw [stepStrand_row live found open_ more due mode] at hss
      have reach_ : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [reach_] at hss
      cases frames : st.frames with
      | nil => simp [frames] at hss
      | cons f callers =>
        cases ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [frames, ran] at hss
        | ok store evs ctl =>
          have running : R.Running m st.id st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row ran, reach.2.2.1.calm more⟩, live, found, due, mode, callers, frames⟩
          have res : R.result m st f = .ok store evs ctl := ran
          simp only [frames, ran] at hss
          obtain ⟨fn, j, b, node, T⟩ := row_taken keeps joins reach run count listed names running frames res
          have none_ := bare m ⟨reach.2.2.1, .refl _⟩ st.id st f store evs ctl running res
          have recording : (m.afterRow st.id store evs).record = true :=
            afterRow_record (ExitHistory.recording reach) _ _ _
          by_cases ends : ∃ name args status dest, ctl = .endExecution name args status dest
          · obtain ⟨name, args, status, dest, rfl⟩ := ends
            exact .inr (CountHost.ended T none_ recording hss back)
          · exact .inl (CountControls.control exits T none_ (fun _ _ _ _ eq => ends ⟨_, _, _, _, eq⟩) hss back)
    · exact .inl (joining reach joins count live found open_ more due mode frames waits hss back)
    · exact .inl (atomic reach count live found open_ more due mode frames free hss back)
    · exact .inl (CountHost.resume bare reach run count live found open_ more due frames mode hss back)

/-- The handles a run starts with name objects of its start, at the types of
their states. -/
theorem typed_start (checks : R.EntryChecks) :
    Typed R (startCreations R) (Machine.start R.code : Machine P) := by
  have entry := checks.arguments
  have apart : ∀ {x : String} {v : Owned}, (x, v) ∈ (Code.entryStart (P := P) R.code).caller →
      (Code.entryStart (P := P) R.code).act ≠ ([], 0) := by
    intro x v mem
    unfold EntryStart.act
    cases some_ : (Code.entryStart (P := P) R.code).caller with
    | nil =>
      rw [some_] at mem
      cases mem
    | cons _ _ => simp
  refine ⟨fun r t root => good_root fun v here => ?_, fun o d h => ?_, fun y hy v result => ?_, fun y hy => .empty (by rw [List.mem_singleton.mp (show y ∈ [_] from hy)])⟩
  · rcases Machine.start_root?_some here with held | ⟨c, _, _, eq, _⟩
    rotate_left
    · subst eq
      exact root.elim
    cases r with
    | binding a x =>
      rcases root with ⟨y, hy, c, hc, act, fn, k, point, named⟩ | outer
      · obtain rfl := List.mem_singleton.mp (show y ∈ [_] from hy)
        obtain rfl := List.mem_singleton.mp (show c ∈ [_] from hc)
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (checks.point.symm.trans point))
        rcases held.binding rfl with ⟨_, arg⟩ | ⟨eq, _, _, lent⟩
        · obtain ⟨b, found, _⟩ := checks.first
          have names : (Code.entryStart (P := P) R.code).args.map Prod.fst =
              ((R.prog[0]?).map Body.boundNames).getD [] := by
            rw [found]
            exact (entry.args b found).names
          exact passed_good checks.names names
            (fun p mem => mem_startCreations.mpr (entry.heldByArgs p.1 p.2 mem)) arg named
        · exact absurd (act.trans eq) (apart lent)
      · simp only [NodeMap.callerTy] at outer
        split at outer
        · rename_i first
          obtain ⟨_, lent⟩ := entry.typed x t outer
          rcases held.binding rfl with ⟨eq, _⟩ | ⟨_, w, rfl, mem⟩
          · exact absurd (eq.symm.trans first) (apart lent)
          · exact fun o u here => mem_startCreations.mpr (entry.heldByCaller x t w outer mem o u here)
        · cases outer
    | state o =>
      obtain ⟨i, x, eq, get, _, rfl⟩ := held.objectRoot (k := .shared) rfl
      obtain ⟨j, _, eq', _, _, type⟩ := mem_startCreations.mp (show (o, .shared, t) ∈ startCreations R from root)
      obtain rfl := (Prod.mk.inj (eq.symm.trans eq')).2
      exact fun o u here => mem_startCreations.mpr (entry.heldByObjects i t x type get o u here)
    | frozen o =>
      obtain ⟨i, x, eq, get, _, rfl⟩ := held.objectRoot (k := .frozen) rfl
      obtain ⟨j, _, eq', _, _, type⟩ := mem_startCreations.mp (show (o, .frozen, t) ∈ startCreations R from root)
      obtain rfl := (Prod.mk.inj (eq.symm.trans eq')).2
      exact fun o u here => mem_startCreations.mpr (entry.heldByObjects i t x type get o u here)
    | _ => exact root.elim
  · obtain ⟨g, b, x, _, ⟨_, root⟩, _⟩ := h
    exact (StartState.no_state root rfl (.inl (List.mem_singleton_self _)) o rfl).elim
  · rw [List.mem_singleton.mp (show y ∈ [_] from hy)] at result
    cases result

/-- The start of a run keeps the count of its handles, and their types. The
checks of the entry give it, and no row. -/
theorem initial (checks : R.EntryChecks) (law : LawfulCells R.tc) (home : R.order.home [] = [])
    (first : ∀ H, hist = some H → H = startCreations R) :
    Count R (fun _ => 0) (Machine.start R.code : Machine P) hist := by
  have entry := checks.arguments
  have state : ∀ {k : ObjKind} {o v}, (Machine.start R.code : Machine P).store.root? (k.root o) = some v →
      ∃ i x, o = ([], i) ∧ (Code.entryStart (P := P) R.code).objects[i]? = some x ∧ x.kind = k ∧ v = .owned x.value := by
    intro k o v h
    rcases Machine.start_root?_some h with held | ⟨_, _, _, eq, _⟩
    · exact held.objectRoot rfl
    · cases k <;> cases eq
  refine ⟨⟨fun k o v h => ?_, fun o w h => ?_, fun r v h => ?_, fun o w h v none_ => ?_⟩,
    fun a x h root => ?_, fun y hy o ho => ?_, fun o => ?_, fun k o w v _ walk h => ?_,
    fun y hy => ?_, fun o none_ h => ?_, fun a ha => ?_, fun y hy i hi => ?_, fun o d h => ?_, rfl, fun h => ?_,
    fun o h _ => ?_, List.nodup_nil, fun o h => absurd h List.not_mem_nil,
    fun H eq => by rw [first H eq]; exact typed_start checks⟩
  · obtain ⟨i, x, rfl, get, kind, _⟩ := state h
    rw [Machine.start_obj?_of_get get]
    exact ⟨_, rfl, kind⟩
  · obtain ⟨i, x, rfl, get, _⟩ := Machine.start_walk_mem h
    rw [Machine.start_obj?_of_get get]
    rfl
  · rcases Machine.start_root?_some h with held | ⟨x, w, mem, _, rfl⟩
    · cases held with
      | arg => exact .inl ⟨_, _, rfl⟩
      | caller => exact .inl ⟨_, _, rfl⟩
      | object get =>
        exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inr (.inr (Owned.handles_nil_of_releaseWork (Code.releaseWork_of_mem mem)))
  · obtain ⟨i, x, _, get, rfl⟩ := Machine.start_walk_mem h
    obtain ⟨_, _, _, walked⟩ := entry.objects i x get
    rw [walked]
    exact ReleaseWalks.releaseWalk_bare none_
  · exact List.contains_iff_mem.mp (Machine.start_rootExists (EntryStart.mem_of_lookup root))
  · rw [List.mem_singleton.mp (show y ∈ [_] from hy)] at ho
    cases ho
  · rw [Machine.start_outstanding]
    simp [hands, part, mark, claimed, kids, awaited, Mode.begun, Machine.start, Machine.startAt]
  · obtain ⟨i, x, rfl, get, _, value⟩ := state h
    obtain rfl := Held.owned.inj value
    obtain ⟨t, _, fits, walked⟩ := entry.objects i x get
    obtain ⟨i', x', eq, get', rfl⟩ := Machine.start_walk_mem (EntryStart.mem_of_lookup walk)
    obtain rfl : i = i' := (Prod.mk.inj eq).2
    obtain rfl := Option.some.inj (get.symm.trans get')
    rw [walked]
    exact ReleaseWalks.releaseWalk_perm law fits
  · rw [List.mem_singleton.mp (show y ∈ [_] from hy)]
    exact .empty rfl
  · obtain ⟨k, h⟩ := h
    obtain ⟨v, root⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨i, x, rfl, get, _⟩ := state (k := k) root
    have some_ := (Machine.start_obj?_live (Machine.start_obj?_of_get (P := P) (record := true) get)).2
    unfold Machine.outstanding at none_
    rw [Machine.start_obj?_of_get get] at none_
    exact absurd none_ (Nat.ne_of_gt some_)
  · by_cases none_ : (Code.entryStart (P := P) R.code).caller = []
    · refine .inr (.inr ⟨_, List.mem_cons_self, (by
        rw [(EntryStart.of_mem_acts ha).1]
        exact home), .inl ⟨_, List.mem_cons_self, ?_⟩⟩)
      have ha : a ∈ (Code.entryStart (P := P) R.code).acts := ha
      unfold EntryStart.acts at ha
      rw [none_] at ha
      rw [List.mem_singleton.mp (show a ∈ [_] from ha)]
      show (Code.entryStart (P := P) R.code).act = _
      unfold EntryStart.act
      rw [none_]
      rfl
    · have ha : a ∈ (Code.entryStart (P := P) R.code).acts := ha
      cases some_ : (Code.entryStart (P := P) R.code).caller with
      | nil => exact absurd some_ none_
      | cons z zs =>
        have act : (Code.entryStart (P := P) R.code).act = ([], 1) := by
          unfold EntryStart.act
          rw [some_]
          rfl
        unfold EntryStart.acts at ha
        rw [some_] at ha
        rcases List.mem_cons.mp (show a ∈ [_, _] from ha) with rfl | ha
        · exact .inr (.inr ⟨_, List.mem_cons_self, home, .inl ⟨_, List.mem_cons_self, act⟩⟩)
        · exact .inl ⟨List.mem_singleton.mp ha, none_⟩
  · rw [List.mem_singleton.mp (show y ∈ [_] from hy)] at hi
    cases hi
  · obtain ⟨g, b, x, _, ⟨_, root⟩, _⟩ := h
    exact (StartState.no_state root rfl (.inl (List.mem_singleton_self _)) o rfl).elim
  · cases h
  · obtain ⟨ob, found, _⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨i, x, rfl, get, _⟩ := Machine.start_obj?_some found
    have held := EntryStart.Holds.object get
    exact .of (Machine.start_root?_of_holds held)

/-- The same in a run some machine of which is reached, which says what the
start is. -/
theorem start {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (first : ∀ H, hist = some H → H = startCreations R) :
    Count R (fun _ => 0) (Machine.start R.code : Machine P) hist :=
  initial ⟨SeqRun.bodyChecks_of_realizes reach.1, reach.1.2.2.2.2.2.2.2.2.2.1, StartState.realized reach.1,
    reach.2.2.2.2.2⟩ (cells_lawful reach) reach.2.2.1.root first

/-- What a step records with its machine changes nothing the count reads. -/
theorem committed {k : ObjId → Nat} {u : Machine P} (next : Count R k u hist) : Count R k (commit u e) hist :=
  ⟨⟨next.registry.state, next.registry.registered, next.registry.plain, next.registry.bare⟩, next.active, next.shared,
    next.balance, next.visits, fun y hy => ⟨ready_sub id (next.queue y hy).ready fun _ _ _ => rfl, fun p hp =>
      ((next.queue y hy).items p hp).keep (fun _ h => h) (fun _ _ h => h) fun _ ob h => ⟨ob, h, rfl⟩⟩, next.due, next.cover, next.wait,
    next.binders, next.program, next.final, next.live, next.once, next.released, fun H eq =>
      ⟨(next.typed H eq).roots, (next.typed H eq).binders, (next.typed H eq).results,
        (next.typed H eq).delivers⟩⟩

/-- `step` of the machine's step, which records what the strand's did. -/
theorem strand_step (keeps : R.RowsKeepHandlesAt m) (bare : ∀ u, R.PassesThrough m u → R.HostValuesHoldNoHandleAt u)
    (exits : R.ExitsWalkTheirTypeAt m) (joins : Joins R m.strands) (reach : R.Reached m) (run : R.AgreedRun m)
    (count : Count R (fun _ => 0) m hist) (listed : Listed R hist hist' m s) {m' : Machine P}
    (homes : ∀ x ∈ m'.strands, R.order.home x.id = x.id) (taken : stepAt R.code R.env m (.strand s) = some m') :
    Count R (fun _ => 0) m' hist' ∨ (m'.ended.isSome = true ∧ HandlesCountedIn m' ∧ EndsByHost m'.trace) := by
  have taken : stepBy R.code R.env m s = some m' := taken
  obtain ⟨u, e, hu⟩ := stepBy_next taken
  have eq : m' = commit u e := by
    unfold stepBy at taken
    simp only [hu] at taken
    split at taken
    · exact (Option.some.inj taken).symm
    · cases taken
  rw [eq] at homes ⊢
  exact (step (m₂ := u) keeps bare exits joins reach run count listed homes hu).imp committed id

omit [DecidableEq Ty] in
/-- How a shift moves handles: not at all, for the activation it may begin has
only references and the one it may end owns nothing. -/
theorem shift_moves (here : R.At m) (active : Active m.store) {m' : Machine P} {s : StrandId} (sh : R.Shift m s m')
    (out : StatesHeld m sh.st.holding) :
    ∃ new, Moves R.order.home s sh.st.holding [] new [] (fun _ => 0) (fun _ => 0) m m'
        (says R hist' m'.strands) ∧
      (∀ x ∈ new, R.order.home x.1 = s ∧ Aside R.order.home x) ∧
      ∀ a ∈ m.store.acts, R.order.home a.1 ≠ s → a ∈ m'.store.acts := by
  have mem : sh.st ∈ m.strands := List.mem_of_find?_eq_some sh.found
  have sid : sh.st.id = s := StepWalk.found_id (m := m) sh.found
  have unique : Unique m.store := here.wellFormed.2.1
  obtain ⟨objects, walks, _, ended⟩ := sh.same
  have source := sh.source
  rcases sh.begun with ⟨store, _⟩ | ⟨args, names, refs, home, _, _, store, _⟩ | ⟨home, _, gone, store, _⟩
  · exact ⟨[], .still objects store walks ended source, fun _ h => (nomatch h), fun a ha _ => by rwa [store]⟩
  · have fresh : sh.next ∉ m.store.acts := fun h => sh.fresh (here.inv.acts _ h) rfl
    have none_ : (args.flatMap fun x => x.2.handleList) = [] := List.flatMap_eq_nil_iff.mpr fun x hx => by
      obtain ⟨y, eq⟩ := refs x hx
      rw [eq]
      rfl
    have kept : ∀ y ∈ m'.strands, ∀ c ∈ y.frames, ∃ z ∈ m.strands, ∃ g ∈ z.frames, g.act = c.act := by
      intro y hy c hc
      rcases sh.mem hy with rfl | ⟨before, _⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨sh.st, mem, sh.f, by rw [sh.frames]; exact List.mem_cons_self, rfl⟩
        · exact ⟨sh.st, mem, c, by rw [sh.frames]; exact List.mem_cons_of_mem _ hc, rfl⟩
      · exact ⟨y, before, c, hc, rfl⟩
    have bound : (says R hist' m'.strands).holds m.store →
        (says R hist' m'.strands).holds (bindArgs m.store sh.next args) := by
      intro before H eq r t root
      refine (before H eq r t root).same fun v now => ?_
      refine ((FrameStep.bindArgs_roots m.store sh.next args).2 r ?_).symm.trans now
      intro n eq
      subst eq
      rcases root with ⟨y, hy, c, hc, act, _⟩ | typed
      · obtain ⟨z, hz, g, hg, same⟩ := kept y hy c hc
        exact sh.fresh (here.allocated hz hg) (same.trans act)
      · have named : sh.next ≠ ([], 0) := fun eq =>
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) (congrArg Prod.fst eq)
        simp only [NodeMap.callerTy, named, ↓reduceIte] at typed
        cases typed
    have moved : Moves R.order.home s sh.st.holding [] [sh.next] []
        (fun o => (args.flatMap fun x => x.2.handleList).count o) (fun _ => 0) m
        { m with store := bindArgs m.store sh.next args } (says R hist' m'.strands) :=
      Moves.args unique active fresh names out bound
    refine ⟨[sh.next], (moved.trans (.still objects store walks ended source)).weaken (fun _ h => h) (fun _ h => h)
      fun o => ?_, fun x hx => ?_, fun a ha _ => ?_⟩
    · show (args.flatMap fun x => x.2.handleList).count o + 0 + 0 = 0 + (0 + 0)
      rw [none_]
      rfl
    · rw [List.mem_singleton.mp hx]
      refine ⟨home, rfl, fun same => ?_⟩
      exact OwnStep.fresh_child here.inv sh.f.origin sh.st mem ((sid.trans home.symm).trans same)
    · rw [store, (FrameStep.bindArgs_roots _ _ _).1]
      exact List.mem_cons_of_mem _ ha
  · refine ⟨[], ((Moves.drop (a := sh.last) unique out (clean_activation gone.clean)).trans
      (.still objects store walks ended source)).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl,
      fun _ h => (nomatch h), fun a ha ne => ?_⟩
    rw [store]
    exact List.mem_filter.mpr ⟨ha, bne_iff_ne.mpr fun same => ne (by rw [same]; exact home)⟩

/-- A shift keeps the count of handles, and the types of the handles. -/
theorem shifted (reach : R.Reached m) (count : Count R (fun _ => 0) m hist) {m' : Machine P} {s : StrandId}
    (sh : R.Shift m s m') (after : R.At m') (passed : ∀ H, hist' = some H → HandleTypes.Passed R H m m') :
    Count R (fun _ => 0) m' hist' := by
  have here := reach.2.2.1
  have mem : sh.st ∈ m.strands := List.mem_of_find?_eq_some sh.found
  have sid : sh.st.id = s := StepWalk.found_id (m := m) sh.found
  have nd := (reached_inv1 reach.1 here).1.1
  obtain ⟨new, moves, news, stays⟩ := shift_moves (hist' := hist') here count.active sh
    (count.out mem (Moves.still (home := R.order.home) (Θ := .nothing) (s := s) (hs := sh.st.holding) (m' := m)
      rfl rfl rfl rfl rfl))
  have none_ : awaited sh.st.mode = [] := congrArg awaited sh.mode
  have strands : m'.strands = setL m.strands (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin) := by
    rw [sh.strands]
    exact setStrand_strands _ _
  have same : kids (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin) = kids sh.st := by
    unfold kids
    rw [sh.frames]
    rfl
  have whole : Whole R s m m' hist' := ⟨StatementBindings.shift_back here sh, fun _ => after.home,
    fun edge => edge.back (SeqRun.Steps.rel here.inv (.shift sh)).trace,
    fun y _ ne _ a ha eq => stays a ha fun mine => ne (eq.symm.trans mine), passed⟩
  have nil : m.strands ++ [] = m.strands := List.append_nil _
  refine count.next (st' := SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin) (extra := []) sh.live moves mem sid
    rfl (by rw [nil]; exact strands) (by rw [nil]; exact nd) rfl (fun _ h => by cases h) (fun q => ?_)
    (fun _ h no => (no h).elim) (.empty rfl) (fun _ h => by cases h)
    (fun q _ owes => (owes.not_empty sh.pending).elim) (fun x hx => .inl (news x hx).1)
    (fun x hx ne => (ne (news x hx).1).elim) (fun x _ _ c => ?_) (fun i hi => ?_) (.empty rfl) whole
    ⟨fun _ h => (nomatch h), fun a i link => .inl ?_⟩ (fun _ _ _ h => .inl h) (fun _ _ => .empty rfl)
  · rw [strands, hands_plain nd mem (by exact rfl) (.of_eq same) (by exact rfl) (by exact fun _ => rfl) q]
  · rcases c with (⟨g, hg, act⟩ | c | ⟨c, _⟩) | c
    · refine .inr (.inl ?_)
      rw [sh.frames] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_, List.mem_cons_self, act⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, act⟩
    · rw [sh.pending] at c
      cases c
    · rw [sh.going] at c
      cases c
    · exact .inl (news x c).2
  · have hi : i ∈ awaited sh.st.mode := hi
    rw [none_] at hi
    cases hi
  · refine Linked.back (by exact none_) (fun g hg i hi => ?_) link
    rw [sh.frames]
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨sh.f, List.mem_cons_self, rfl, hi⟩
    · exact ⟨g, List.mem_cons_of_mem _ hg, rfl, hi⟩

/-- The strong count or the trace of an external end, which leaves the
machine's handles in place. -/
abbrev Balance (R : SeqRun C P Ty) (m : Machine P) (hist : Option (List (ObjId × ObjKind × Ty))) : Prop :=
  Count R (fun _ => 0) m hist ∨ (m.ended.isSome = true ∧ HandlesCountedIn m ∧ EndsByHost m.trace)

/-- One edge uses only the source agreement. The three history obligations
are vacuous when counting without creation types. -/
theorem advance (keeps : R.RowsKeepHandlesAt m) (bare : ∀ u, R.PassesThrough m u → R.HostValuesHoldNoHandleAt u)
    (exits : R.ExitsWalkTheirTypeAt m) (joins : Joins R m.strands) (here : R.Reached m) (run : R.AgreedRun m)
    {m' : Machine P} {src : StepSource} (taken : R.Goes m src m')
    (old : Balance R m hist)
    (listed : ∀ s, src = .strand s → Listed R hist hist' m s)
    (typed : ∀ s, src = .host s → ∀ H, hist' = some H → HandleTypes.Passed R H m m')
    (moved : ∀ s, src = .strand s → R.Shift m s m' → ∀ H, hist' = some H → HandleTypes.Passed R H m m') :
    Balance R m' hist' := by
  have after := here.2.2.1.tail taken
  have homes : ∀ x ∈ m'.strands, R.order.home x.id = x.id := fun _ => after.home
  cases here.2.2.1.steps taken with
  | shift sh =>
    rcases old with old | ⟨done, _⟩
    · exact .inl (shifted here old sh after (moved _ rfl sh))
    · rw [sh.live] at done
      cases done
  | honest taken => ?_
  cases src with
  | strand s =>
    rcases old with old | ⟨done, _⟩
    · exact strand_step keeps bare exits joins here run old (listed s rfl) homes taken
    · obtain ⟨_, _, hu⟩ := stepBy_next (s := s) taken
      rw [(stepStrand_next_shape hu).1] at done
      cases done
  | host s =>
    rcases old with old | ⟨done, _⟩
    · exact .inl (CountHost.production bare here run old (typed s rfl) homes taken)
    · obtain ⟨_, _, _, _, _, live, _⟩ := HostCalls.produced_strands taken
      rw [live] at done
      cases done
  | terminate =>
    have counted : HandlesCountedIn m := old.elim Count.counted fun h => h.2.1
    obtain ⟨status, ended, _, _, _, _, _, traced⟩ := stepAt_terminate taken
    have recorded := (ReleaseTrace.of_reaches (R := R) SeqRun.machinesWellFormed here.1 here.2.2.1).1
    exact .inr ⟨by rw [ended]; rfl, counted.terminate taken, .inl ⟨_,
      by rw [traced recorded, Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self, status, rfl⟩⟩

theorem advance_untyped (keeps : R.RowsKeepHandlesAt m) (bare : ∀ u, R.PassesThrough m u → R.HostValuesHoldNoHandleAt u)
    (exits : R.ExitsWalkTheirTypeAt m) (joins : Joins R m.strands)
    (here : R.Reached m) (run : R.AgreedRun m) {m' : Machine P} {src : StepSource}
    (taken : R.Goes m src m') (old : Balance R m none) : Balance R m' none :=
  advance keeps bare exits joins here run taken old (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    fun _ _ _ _ h => by cases h

/-- What the count of a step reads at the machine the step starts from. The
handles' creation types are apart (`RowsKeepHandleTypesAt`), since the
ordinary count reads none. -/
structure SourceEvidence (R : SeqRun C P Ty) (u : Machine P) : Prop where
  reached : R.Reached u
  agreed : R.AgreedRun u
  keeps : R.RowsKeepHandlesAt u
  exits : R.ExitsWalkTheirTypeAt u
  bare : R.HostValuesHoldNoHandleAt u
  starts : R.StartsWalkTheirTypeAt u

/-- Every strict predecessor of `m`, on every path to it, has this evidence. -/
abbrev EvidenceBefore (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  R.Before (SourceEvidence R) m

namespace EvidenceBefore

variable {m' : Machine P} {src : StepSource}

theorem source (past : EvidenceBefore R m') (step : R.Goes m src m') : EvidenceBefore R m :=
  fun u v s reach first rest => past u v s reach first (rest.tail step)

theorem here (past : EvidenceBefore R m') (reach : R.At m) (step : R.Goes m src m') : SourceEvidence R m :=
  past m m' src reach step (.refl _)

/-- The source of a step and all machines before it are strict predecessors
of where the step leads. -/
theorem passed (past : EvidenceBefore R m') (reach : R.At m) (step : R.Goes m src m') :
    ∀ w, R.PassesThrough m w → SourceEvidence R w := by
  rintro w ⟨start, path⟩
  cases path with
  | refl => exact past.here reach step
  | step w v _ s first rest => exact past w v s start first (rest.tail step)

/-- One edge, counted from what precedes it. -/
theorem advance (past : EvidenceBefore R m') (step : R.Goes m src m') (reach : R.At m) (old : Balance R m hist)
    (listed : ∀ s, src = .strand s → Listed R hist hist' m s)
    (typed : ∀ s, src = .host s → ∀ H, hist' = some H → HandleTypes.Passed R H m m')
    (moved : ∀ s, src = .strand s → R.Shift m s m' → ∀ H, hist' = some H → HandleTypes.Passed R H m m') :
    Balance R m' hist' :=
  have now := past.here reach step
  have all := past.passed reach step
  CountSteps.advance now.keeps (fun w path => (all w path).bare) now.exits
    (joins_before (fun w path => (all w path).starts) now.reached) now.reached now.agreed step old listed typed moved

end EvidenceBefore

/-- A machine that has not ended holds its handles at the types of the
creations on each path to it, from its arrival and the evidence of its strict
predecessors. No row at the machine itself is read. -/
theorem trailed (plain : literalsWithoutHandles R.prog = true) {H : List (ObjId × ObjKind × Ty)} (trail : Trail R m H) :
    R.Arrived m → EvidenceBefore R m → R.Before R.RowsKeepHandleTypesAt m →
      m.ended = none → Count R (fun _ => 0) m (some H) := by
  have going : ∀ {m : Machine P} {H : List (ObjId × ObjKind × Ty)}, m.ended = none → Balance R m (some H) →
      Count R (fun _ => 0) m (some H) := fun live next => next.resolve_right fun done => by
    have ended := done.1
    rw [live] at ended
    cases ended
  have unended : ∀ {m m' : Machine P} {s : StrandId}, stepAt R.code R.env m (.strand s) = some m' →
      m.ended = none := fun {_ _ s} taken => by
    obtain ⟨_, _, hu⟩ := stepBy_next (s := s) taken
    exact (stepStrand_next_shape hu).1
  induction trail with
  | start sound => exact fun arrived _ _ _ => start arrived fun _ eq => (Option.some.inj eq).symm
  | @made m m' H s o t before made taken ih =>
    intro arrived past rows live
    have source := SeqRun.ReachedOver.before arrived before.reaches taken
    have grows := before.grows_made source.1 made
    have running : ∃ st f, R.Running m s st f := by
      obtain ⟨st, f, _, _, _, _, _, _, _, _, _, _, _, _, running, _⟩ := made
      exact ⟨st, f, running⟩
    obtain ⟨st, f, running⟩ := running
    have old := ih (SeqRun.ReachedOver.arrived source) (past.source taken) (fun u v s reach first rest =>
      rows u v s reach first (rest.tail taken)) running.2.1
    refine going live (past.advance (hist := some H) (hist' := some ((o, t) :: H)) taken before.reaches (.inl old)
      ?_ (fun _ same => by cases same) ?_)
    · intro _ same _ eq
      cases same
      exact ⟨rows _ _ _ before.reaches taken (.refl _), plain, _, rfl, Option.some.inj eq ▸ grows⟩
    · -- a strand that creates runs a row, so its step is the machine's
      intro _ same sh
      cases same
      obtain ⟨rest, frames⟩ := running.2.2.2.2.2
      have same : f :: rest = sh.f :: sh.rest := by
        rw [← frames, Option.some.inj (running.2.2.1.symm.trans sh.found)]
        exact sh.frames
      have busy := running.1.2.1
      rw [(List.cons.inj same).1, sh.waits] at busy
      cases busy
  | @kept m m' H src before none_ taken ih =>
    intro arrived past rows live
    have source := SeqRun.ReachedOver.before arrived before.reaches taken
    have here := (past.here before.reaches taken).reached
    have alive : m.ended = none := by
      cases source.2.2.1.steps taken with
      | shift sh => exact sh.live
      | honest step =>
        cases src with
        | strand s => exact unended step
        | host s =>
          obtain ⟨_, _, _, _, _, alive, _⟩ := HostCalls.produced_strands step
          exact alive
        | terminate =>
          obtain ⟨_, ended, _⟩ := stepAt_terminate step
          rw [ended] at live
          cases live
    have old := ih (SeqRun.ReachedOver.arrived source) (past.source taken) (fun u v s reach first rest =>
      rows u v s reach first (rest.tail taken)) alive
    refine going live (past.advance (hist := some H) (hist' := some H) taken before.reaches (.inl old) ?_ ?_ ?_)
    · rintro s rfl _ eq
      exact ⟨rows _ _ _ before.reaches taken (.refl _), plain, _, rfl,
        Option.some.inj eq ▸ before.grows_kept source.1 fun o t => none_ s o t rfl⟩
    · rintro s rfl _ eq
      have step : stepAt R.code R.env m (.host s) = some m' := by
        cases source.2.2.1.steps taken with
        | honest step => exact step
      obtain ⟨_, _, _, _, _, _, found, _, _, _, mode, _⟩ := HostCalls.produced_strands step
      -- the strand waits, so its row creates nothing
      have still : ∀ o t, ¬ Creates R m s o t := fun o t ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, running, _⟩ => by
        have runs := running.2.2.2.2.1
        rw [← Option.some.inj (found.symm.trans running.2.2.1), mode] at runs
        cases runs
      have room : m.exhausted R.env = false := by
        cases full : m.exhausted R.env with
        | false => rfl
        | true => simp [stepAt, Machine.hostMay, full] at step
      rw [← Option.some.inj eq]
      exact (old.typed _ rfl).passed here old.registry old.active (before.grows_kept source.1 still)
        (StatementBindings.production_back here step) (.inr fun st hst f s os cap o ho =>
          (begin_typed (rows _ _ _ before.reaches taken (.refl _)) here.bare old.registry
            (fun _ _ _ a b => before.once here.1 _ _ _ a b) (old.typed _ rfl) hst alive (here.2.2.1.calm room) cap
            ho).imp fun _ h => h.1)
    · rintro s rfl sh _ eq
      rw [← Option.some.inj eq]
      exact (old.typed _ rfl).passed here old.registry old.active
        (before.grows_kept source.1 fun o t => none_ _ o t rfl) (StatementBindings.shift_back here.2.2.1 sh)
        (.inl (StatementBindings.shift_names here.2.2.1 sh).2)

/-- Every machine of an agreed run keeps the count of its handles, but one
whose execution the host has ended, which says so in its trace and holds what
the machine before held. -/
theorem counted (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle) (exits : R.ExitsWalkTheirType)
    (starts : R.StartsWalkTheirType) (reach : R.Reached m) (run : R.AgreedRun m) :
    Count R (fun _ => 0) m ∨ (m.ended.isSome = true ∧ HandlesCountedIn m ∧ EndsByHost m.trace) := by
  induction run with
  | @start here _ _ => exact .inl (start (hist := none) reach fun _ h => by cases h)
  | @step m m' src run taken _ _ _ old =>
    have here : R.Reached m := reach.before (OpenStates.reaches_of_agreed run) taken
    exact advance_untyped (keeps _) (fun u _ => bare u) (exits _) (reached_joins starts here) here run taken (old here)

/-- The same at a machine arrived at, from what is known of its strict
predecessors alone. -/
theorem balanced (run : R.AgreedRun m) : R.Arrived m → EvidenceBefore R m → Balance R m none := by
  induction run with
  | start _ _ => exact fun arrived _ => .inl (start (hist := none) arrived fun _ h => by cases h)
  | @step m m' src run taken _ _ _ old =>
    intro _ past
    have reach := OpenStates.reaches_of_agreed run
    exact past.advance taken reach (old (SeqRun.ReachedOver.arrived (past.here reach taken).reached) (past.source taken))
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) fun _ _ _ _ h => by cases h

/-- Every strict predecessor of such a machine, on every path to it, counts
its handles. -/
theorem EvidenceBefore.counts (past : EvidenceBefore R m) : R.Before HandlesCountedIn m :=
  fun u v src reach step rest =>
    have here := past u v src reach step rest
    (balanced here.agreed (SeqRun.ReachedOver.arrived here.reached) fun a b s first next path =>
      past a b s first next (path.trans (.step u v m src step rest))).elim Count.counted fun done => done.2.1

end CountSteps

/-- The count obligation holds of every realized program whose reached
machines agree with the analysis. -/
theorem countHandles {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) : R.CountHandles := by
  intro _ _ _ _ keeps bare exits starts m reach
  exact counted_of_reached (R := R) (fun m reach =>
    (CountSteps.counted keeps bare exits starts reach (hRun m reach)).elim StrandCount.Count.counted fun h => h.2.1) reach

end Kernel
