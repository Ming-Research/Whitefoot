module

public import Whitefoot.ConcurrencyProof.Guards
public import Whitefoot.ConcurrencyProof.MemberHandles
public import Whitefoot.ConcurrencyProof.MoreHandles

/-!
# A step beside the cleanups done before it

Machine `m` is one an execution reaches and `n` is `m` with some cleanups of
frozen and one-word objects done (`Fewer`, `MoreHandles.lean`). A step of a
strand at `m` is one at `n` too (`clear`). A place the step reads under a gone
root would be reached through a handle, and an object that still has a handle
is not cleaned up. A handle the step ends is one `n` still counts: those `n`
lacks are held under the gone roots, which are as they were at the machine
after the step, and there too every stored handle is counted.
-/

@[expose] public section


namespace Kernel
namespace CleanupBeside

open MoreHandles

variable {C P : Type} {g : Gone} {T V : Array Event} {m n k : Machine P}

/-! ## What the cleaned machine lacks -/

/-- An object whose root is gone has no handle left, and the handles gone are
among those the gone roots held. -/
structure Accounts (g : Gone) (n : Machine P) : Prop where
  zero : ∀ r o, g.root r = true → r = .frozen o ∨ r = .word o → n.outstanding o = 0
  less : ∀ o, g.less o ≤ (g.kept.flatMap fun x => x.2.handleList).count o

/-- A stored handle's object has a handle. -/
theorem stored_counts (live : StoredHandlesLive n) (counted : StoredHandlesCounted n) {x : Root × Held} {o : ObjId}
    (hx : x ∈ n.store.roots) (ho : o ∈ x.2.handleList) : 0 < n.outstanding o := by
  obtain ⟨ob, hob, alive⟩ := live x hx o ho
  rw [outstanding_some hob]
  have most := counted o ob hob alive
  have pos : 0 < (storeHandles n.store).count o := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨x, hx, ho⟩)
  omega

section
variable (h : Fewer g T V n m) (acc : Accounts g n) (live : StoredHandlesLive n) (counted : StoredHandlesCounted n)
include h acc live counted

omit h live counted in
theorem shown_of {p : Place} {o : ObjId} (root : p.root = .frozen o ∨ p.root = .word o)
    (some_ : 0 < n.outstanding o) : g.root p.root = false := by
  cases gone : g.root p.root with
  | false => rfl
  | true =>
    have := acc.zero _ o gone root
    omega

omit acc in
theorem get_counts {p : Place} {v : Held} {o : ObjId} (shown : g.root p.root = false)
    (get : m.store.get? p = some v) (ho : o ∈ v.handleList) : 0 < n.outstanding o := by
  rw [← h.get shown] at get
  obtain ⟨w, stored, has⟩ := Store.handleAtRoot get ho
  exact stored_counts live counted stored has

/-- An object that a route keeps alive still has a handle: the route starts at
a binding or a state, whose roots are both here, and each further place is in
an object that has a handle. -/
theorem kept_counts {actor : StrandId} {o : ObjId} (keeps : FrozenBorrow.Order.Keeps m actor o) :
    0 < n.outstanding o := by
  obtain ⟨ls, route⟩ := keeps
  obtain ⟨chain, links⟩ := route.path
  clear route
  induction chain with
  | first l base =>
    refine get_counts h live counted ?_ (links l List.mem_cons_self).1 List.mem_cons_self
    rcases base with ⟨a, x, root⟩ | ⟨t, root⟩ <;> rw [root]
    · exact h.fits.binding a x
    · exact h.fits.state t
  | inner l _ root ih =>
    exact get_counts h live counted
      (shown_of acc (.inl root) (ih fun x mem => links x (List.mem_cons_of_mem _ mem)))
      (links l List.mem_cons_self).1 List.mem_cons_self

/-- An object a step selects a handle of still has one. -/
theorem selected_counts {actor : StrandId} {st : Strand P} {f : Frame P} {src : Place → Prop} {o : ObjId}
    (sel : SelectsHandle (FrozenBorrow.Order.Keeps m actor) m.store st f src o) : 0 < n.outstanding o := by
  induction sel with
  | selected _ _ get mem root =>
    refine get_counts h live counted ?_ get mem
    rcases root with ⟨a, x, root⟩ | ⟨t, root, _⟩ <;> rw [root]
    · exact h.fits.binding a x
    · exact h.fits.state t
  | frozen _ _ root get mem ih =>
    exact get_counts h live counted (shown_of acc (.inl root) ih) get mem
  | field keeps _ root get mem =>
    exact get_counts h live counted (shown_of acc (.inl root) (kept_counts h acc live counted keeps)) get mem

theorem source_shown {actor : StrandId} {st : Strand P} {f : Frame P} {prior : List Access} {p : Place}
    (src : HandleSource (FrozenBorrow.Order.Keeps m actor) m st f prior p) : g.root p.root = false := by
  cases gone : g.root p.root with
  | false => rfl
  | true =>
    obtain ⟨o, root⟩ := h.fits _ gone
    rw [← gone]
    refine shown_of acc root ?_
    unfold HandleSource at src
    rcases root with root | root <;> simp only [root] at src
    · exact src.1.elim (selected_counts h acc live counted) (kept_counts h acc live counted)
    · exact selected_counts h acc live counted src.1

/-- A word that a guard reads is one a stored handle names. -/
theorem word_shown {act : ActId} {p : Place} (src : m.guardWordSource act p = true) : g.root p.root = false := by
  unfold Machine.guardWordSource at src
  split at src
  · rename_i w root
    refine shown_of acc (.inr root) ?_
    simp only [Bool.and_eq_true, List.any_eq_true] at src
    obtain ⟨_, ⟨r, v⟩, stored, names⟩ := src
    cases r with
    | binding a x =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at names
      rcases names.2 with own | ⟨q, _, names⟩
      · refine stored_counts live counted (x := (.binding a x, v)) ?_ (List.contains_iff_mem.mp own)
        rw [h.store]
        exact List.mem_filter.mpr ⟨stored, by simp [h.fits.binding a x]⟩
      · split at names
        · rename_i a' x' target
          cases get : m.store.get? q with
          | none => simp [get] at names
          | some v' =>
            rw [get] at names
            exact get_counts h live counted (by rw [target]; exact h.fits.binding a' x') get
              (List.contains_iff_mem.mp names)
        · cases names
    | _ => simp at names
  · cases src

end

/-! ## Handles a step ends -/

/-- The handles held under gone roots are among those stored. -/
theorem gone_le (G : Root → Bool) (o : ObjId) : ∀ l : List (Root × Held),
    ((l.filter fun x => G x.1).flatMap fun x => x.2.handleList).count o ≤
      (l.flatMap fun x => x.2.handleList).count o
  | [] => Nat.le_refl _
  | x :: l => by
    have ih := gone_le G o l
    rw [List.flatMap_cons, List.count_append]
    by_cases e : G x.1 = true
    · rw [List.filter_cons_of_pos (by exact e), List.flatMap_cons, List.count_append]
      omega
    · rw [List.filter_cons_of_neg (by exact e)]
      omega

/-- The first machine counts the handles `os` that a step of the second ends,
where at the machine `k` after it the gone roots are as they were and every
stored handle is counted. -/
theorem enough (h : Fewer g T V n m) (acc : Accounts g n) (live : StoredHandlesLive k)
    (counted : StoredHandlesCounted k) {os : List ObjId} (kept : goneRoots g.root k.store = g.kept)
    (after : ∀ i, k.outstanding i + os.count i = m.outstanding i) : Enough n os := by
  intro i
  have whole : m.outstanding i = n.outstanding i + g.less i := by
    unfold Machine.outstanding
    rcases (h.obj i).out with ⟨hn, hm⟩ | ⟨x, y, hn, hm, l⟩
    · have none : g.less i = 0 := by
        have most := acc.less i
        by_cases zero : g.less i = 0
        · exact zero
        exfalso
        have pos : 0 < (g.kept.flatMap fun x => x.2.handleList).count i := by omega
        have all := gone_le g.root i k.store.roots
        have found := after i
        rw [← kept] at pos
        obtain ⟨x, hx, has⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp pos)
        have stored := stored_counts live counted (List.mem_filter.mp hx).1 has
        have := show m.outstanding i = 0 by simp [Machine.outstanding, hm]
        omega
      simp [hn, hm, none]
    · simpa [hn, hm] using l.2.2.1
  suffices held : g.less i ≤ k.outstanding i by
    have := after i
    omega
  by_cases zero : g.less i = 0
  · omega
  have most := acc.less i
  rw [← kept] at most
  have all := gone_le g.root i k.store.roots
  have pos : 0 < ((goneRoots g.root k.store).flatMap fun x => x.2.handleList).count i := by omega
  obtain ⟨x, hx, has⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp pos)
  obtain ⟨ob, hob, alive⟩ := live x (List.mem_filter.mp hx).1 i has
  have counted := counted i ob hob alive
  rw [outstanding_some hob]
  unfold goneRoots at most
  unfold storeHandles at counted
  omega

theorem one_store {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m s o r = .ok (n, ps)) : n.store = m.store := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact Machine.emit_store _ _ _)

theorem complete_after {s : StrandId} : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m s os = .ok (n, ps) →
      n.store = m.store ∧ ∀ i, n.outstanding i + os.count i = m.outstanding i
  | [], m, n, ps, ok => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, _⟩ := ok
    exact ⟨rfl, fun i => by simp⟩
  | o :: os, m, n, ps, ok => by
    simp only [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i m₁ p₁ first
    split at ok <;> try contradiction
    rename_i m₂ p₂ rest
    cases ok
    obtain ⟨store, ends⟩ := complete_after rest
    refine ⟨store.trans ((one_store first).trans (Machine.emit_store _ _ _)), fun i => ?_⟩
    have one := outstanding_endHandle first i
    rw [HandleCount.outstanding_emit] at one
    have := ends i
    rw [show o :: os = [o] ++ os from rfl, List.count_append]
    omega

theorem close_after {s : StrandId} {hs : List ObjId} {p d : Place} {ps : List Pending}
    (ok : close m s hs p d = .ok (n, ps)) :
    ∃ o t, m.store.get? p = some (.owned (.handle o)) ∧ m.store.put p none = some t ∧ n.store = t ∧
      ∀ i, n.outstanding i + [o].count i = m.outstanding i := by
  simp only [close] at ok
  split at ok <;> try contradiction
  rename_i o t _ _ get put
  refine ⟨o, t, get, put, (one_store ok).trans (Machine.emit_store _ _ _), fun i => ?_⟩
  have one := outstanding_endHandle ok i
  rw [HandleCount.outstanding_emit] at one
  exact one

/-! ## A step of a strand is one after the cleanups too -/

section
variable [Code C P] {c : C} {env : Env} {s : StrandId}

theorem rested {t : Store} {y : StrandId} {ks : List EvKind} {xs : List Access} :
    ((({ m with store := t } : Machine P).emit y ks).noteClaims xs).store = t ∧
      ∀ i, ((({ m with store := t } : Machine P).emit y ks).noteClaims xs).outstanding i = m.outstanding i :=
  ⟨store_after _ _ _ _ _, fun _ => (outstanding_claims _ _ _).trans (HandleCount.outstanding_emit _ _ _ _)⟩

/-- The step of a row that is defined is that of its control. -/
theorem row_control {st : Strand P} {i : Nat} {f : Frame P} {fs : List (Frame P)} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (frames : st.frames = f :: fs)
    (exec : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl) :
    ∃ stamp windows, rowStep c env m { st with steps := i } =
      applyControl env ((({ m with store := t } : Machine P).emit st.id (WindowStamp.kinds stamp evs)).noteClaims
        (RowEvent.accesses evs)) { st with steps := i, windows } f fs ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  refine ⟨rowStamp c m t { st with steps := i } f fs ctl,
    (windowStrand { st with steps := i } fs ctl
      (windowBoundary c m.store t { st with steps := i } f fs ctl)).windows, ?_⟩
  unfold rowStep
  split
  · rename_i none
    cases frames.symm.trans none
  · rename_i f' fs' some_
    cases frames.symm.trans some_
    have exec : execRow ({ st with steps := i } : Strand P).reach (Code.rowAt c f.point f.act) m.store [] =
      .ok t evs ctl := exec
    split
    · rename_i stuck
      cases exec.symm.trans stuck
    · rename_i ran
      cases exec.symm.trans ran
      rfl

/-- Where strand `s` takes a step at `m`, that step needs nothing `n` lacks. -/
theorem clear (premises : CleanupPremises c env) (reached : Reaches c env.unordered (Machine.start c) m)
    (h : Fewer g T V n m) (acc : Accounts g n) (live : StoredHandlesLive n) (counted : StoredHandlesCounted n)
    (shown : ∀ y p ps, m.strand? s = some y → y.pending = p :: ps → Shown g p)
    (step : stepAt c env.unordered m (.strand s) = some k) : SourceClear c g n m (.strand s) := by
  have after : Reaches c env.unordered (Machine.start c) k :=
    reaches_append reached (.step m k k _ step (.refl k))
  have live' := (premises.owned k after).live
  have counted' := (premises.counted k after).stored
  simp only [stepAt] at step
  obtain ⟨u, eff, raw⟩ := stepBy_next step
  have eqn : k = commit u eff := by
    simp only [stepBy, raw] at step
    split at step
    · cases step
      rfl
    · cases step
  obtain ⟨going, ⟨x, here, open_⟩, room⟩ := stepStrand_next_shape raw
  intro y hy
  obtain rfl := Option.some.inj (here.symm.trans hy)
  have id : x.id = s := StepWalk.found_id here
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some here
  have taken : StepTaken c env.unordered k m x.id := ⟨reached, k, by rw [id]; exact step, .refl k⟩
  -- The ends of handles a step of the strand makes, from the machine it leaves.
  have ends : ∀ {os : List ObjId}, goneRoots g.root u.store = g.kept →
      (∀ i, u.outstanding i + os.count i = m.outstanding i) → Enough n os := by
    intro os kept count
    refine enough (k := k) h acc live' counted' ?_ ?_
    · rw [eqn]
      exact kept
    · intro i
      rw [eqn]
      exact count i
  unfold StrandClear
  cases owes : x.pending with
  | cons p rest =>
    dsimp only
    have visible := shown x p rest here owes
    rw [stepStrand_pending going here open_ room owes] at raw
    cases p with
    | release q w =>
      intro v get
      simp only [pendingStep] at raw
      split at raw <;> try contradiction
      rename_i u₀ ps made
      cases raw
      obtain ⟨held, t, mid, get', put, st, _, _, objects, _, ended, count, _⟩ := ReplayOwed.released made
      obtain rfl := Option.some.inj (get'.symm.trans get)
      refine ends ?_ fun i => ?_
      · show goneRoots g.root u₀.store = g.kept
        rw [ended.store, st, goneRoots_put visible put, h.kept]
      · exact (count i).trans (outstanding_same objects i)
    | endOfLife | drop => exact trivial
  | nil =>
    dsimp only
    cases mode : x.mode with
    | joining | host => exact trivial
    | run =>
      dsimp only
      intro f callers frames t evs ctl exec
      obtain ⟨_, _, sources, handles, _⟩ :=
        (premises.sourced k after).1 m x f callers t evs ctl taken mem mode owes frames exec
      have accesses : ∀ a ∈ RowEvent.accesses evs, g.root a.place.root = false := by
        intro a ha
        obtain ⟨prior, rest, eq⟩ := List.append_of_mem ha
        exact source_shown h acc live counted (sources.1 prior a rest eq)
      refine ⟨accesses, ?_⟩
      have kept : goneRoots g.root t = g.kept := by
        have both := row h.fits x.reach (Code.rowAt c f.point f.act) m.store [] h.kept
        rw [exec] at both
        generalize execRow x.reach (Code.rowAt c f.point f.act) (m.store.without g.root) [] = y at both
        cases both with
        | ok _ _ _ kept => exact kept
        | needs _ _ names =>
          obtain ⟨a, ha, gone⟩ := names t evs ctl rfl
          rw [accesses a ha] at gone
          cases gone
      obtain ⟨stamp, windows, control⟩ : ∃ stamp windows, applyControl env.unordered
          ((({ m with store := t } : Machine P).emit x.id (WindowStamp.kinds stamp evs)).noteClaims
            (RowEvent.accesses evs)) { x with steps := x.steps + 1, windows } f callers ctl (RowEvent.accesses evs)
          (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next u eff := by
        obtain ⟨stamp, windows, same⟩ := row_control (c := c) (env := env.unordered) (i := x.steps + 1) frames exec
        rw [stepStrand_row going here open_ room owes mode, same] at raw
        exact ⟨stamp, windows, raw⟩
      obtain ⟨store, same⟩ := rested (m := m) (t := t) (y := x.id) (ks := stamp.kinds evs)
        (xs := RowEvent.accesses evs)
      generalize ((({ m with store := t } : Machine P).emit x.id (stamp.kinds evs)).noteClaims
        (RowEvent.accesses evs)) = m₁ at control store same
      cases ctl with
      | share o d next => exact selected_counts h acc live counted handles
      | atomicBegin o hd next =>
        intro i
        by_cases mem : i ∈ hd.held o
        · have once : (hd.held o).count i ≤ 1 := List.nodup_iff_count.mp (hd.held_nodup o) i
          exact Nat.le_trans once (selected_counts h acc live counted (handles i mem).1)
        · rw [List.count_eq_zero_of_not_mem mem]
          exact Nat.zero_le _
      | close p d next =>
        intro o get
        simp only [applyControl, StepCongr.changeSteps_writes, StepCongr.changeSteps_reached] at control
        split at control <;> try contradiction
        rename_i u₀ ps made
        cases control
        obtain ⟨o', t', get', put, st, count⟩ := close_after made
        rw [store] at get' put
        obtain rfl : o = o' := by
          have eq := get.symm.trans get'
          cases eq
          rfl
        refine Enough.head (os := []) (ends ?_ fun i => (count i).trans (same i))
        show goneRoots g.root u₀.store = g.kept
        have visible : g.root (x.reached p).root = false := by
          cases gone : g.root (x.reached p).root with
          | false => rfl
          | true =>
            obtain ⟨_, no⟩ := h.fits.closes gone m₁ x.id x.writes (x.reached d)
            rw [made] at no
            cases no
        rw [st, goneRoots_put visible put, kept]
      | atomicEnd next =>
        simp only [applyControl] at control
        split at control <;> try contradiction
        rename_i u₀ ps made
        cases control
        obtain ⟨st, count⟩ := complete_after made
        refine ends ?_ fun i => (count i).trans (same i)
        show goneRoots g.root u₀.store = g.kept
        rw [st, store, kept]
      | _ => exact trivial
    | atomic o hd seen next =>
      dsimp only
      obtain ⟨framed, bound, _⟩ := (Guards.fine_reaches reached x mem).waits o hd seen next mode
      obtain ⟨f, callers, frames⟩ := List.exists_cons_of_ne_nil framed
      refine ⟨fun p word => ?_, fun none v reads test a ha => ?_⟩
      · exact word_shown h acc live counted
          ((premises.sourced k after).2.2.1 m x f callers o hd seen next p taken mem mode owes frames word)
      · have all : seen.length = hd.words.length :=
          Nat.le_antisymm bound (List.getElem?_eq_none_iff.mp none)
        have sources := ((premises.sourced k after).2.2.2 m x f callers o hd seen next v reads
          ⟨reached, .step m k k (.strand s) step (.refl k)⟩ mem mode frames all test).1 taken
        obtain ⟨prior, rest, eq⟩ := List.append_of_mem ha
        exact source_shown h acc live counted (sources.1 prior a rest eq)

end

end CleanupBeside
end Kernel
