module

public import Whitefoot.OpenOrders
public import Whitefoot.Statements
public import Whitefoot.ConcurrencyProof.StepWalk

/-!
# What the machine gives the safety statement (part L14)

Opening orders preserves safety up to a delayed guard decision. Retain
the prefix and the precise decision at which the two executions differ.
An execution ends
by its own source only at the return of its entry's activation or at a
context's end event [EFF-4] (`EndsOnlyByItsSource`). Each operation of a step keeps the
execution's end, the record of launches, the sites' members and each origin's
count of sites (`Machine.kept`), except at a launch or retirement of a private subtree.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-! ## Safety under an environment -/

/-- Code safe with every order open is safe under the environment: no
machine an execution under it reaches has a stuck strand or a race. Where
the trusted base reports exhaustion, a strand that has not completed is in
that stop, which is not a stuck one. -/
def SafeRunsUnderEnv : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env), SafeRuns c env →
    ∀ m : Machine P, Reaches c env (Machine.start c) m →
      (∀ s why, stepStrand c env m s ≠ .stop (.stuck why)) ∧ ¬ Race m.trace

/-- An ordered failure with a different open result can only be the
cleanup refusal at a delayed true decision. -/
theorem stuck_unordered {m : Machine P} {s : StrandId} {why : String}
    (h : stepStrand c env m s = .stop (.stuck why)) :
    stepStrand c env.unordered m s = .stop (.stuck why) ∨
      (DelayedAt c env m (.strand s) ∧ why = "a guard retry before private cleanup") := by
  cases hx : m.exhausted env with
  | false =>
    rcases stepStrand_open_cases (c := c) (s := s) hx with same | ⟨t, found, delay⟩
    · exact .inl (same.symm.trans h)
    refine .inr ⟨⟨s, t, rfl, found, delay⟩, ?_⟩
    obtain ⟨g, u, st, eff, _, _, _, closed, _⟩ := delay
    rw [closed] at h
    simp only [settleGuard] at h
    repeat' split at h
    all_goals cases h
    rfl
  | true =>
    exfalso
    cases he : m.ended with
    | some _ => simp [stepStrand, he] at h
    | none =>
      cases hst : m.strand? s with
      | none => simp [stepStrand, he, hst] at h
      | some st =>
        cases hc : st.completed with
        | true => simp [stepStrand, he, hst, hc] at h
        | false => simp [stepStrand, he, hst, hc, hx] at h

/-- A failure not covered by open-order safety has a first delayed
decision, either on the path to this machine or at the stuck strand. -/
theorem safety_or_delay (safe : SafeRuns c env) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) :
    ((∀ s why, stepStrand c env m s ≠ .stop (.stuck why)) ∧ ¬ Race m.trace) ∨
    ∃ a src, Reaches c env.unordered (Machine.start c) a ∧ DelayedAt c env a src ∧
      (Reaches c env a m ∧ (a = m ∨ ∃ b, stepAt c env a src = some b ∧ Reaches c env b m)) := by
  rcases reaches_unordered reach with path | ⟨a, b, src, early, delay, step, rest⟩
  · obtain ⟨stuck, race⟩ := safe m path
    by_cases good : ∀ s why, stepStrand c env m s ≠ .stop (.stuck why)
    · exact .inl ⟨good, race⟩
    right
    apply Classical.byContradiction
    intro absent
    apply good
    intro s why h
    rcases stuck_unordered h with same | ⟨d, _⟩
    · exact stuck s why same
    · exact absent ⟨m, .strand s, path, d, .refl _, .inl rfl⟩
  · exact .inr ⟨a, src, early, delay, .step _ _ _ src step rest, .inr ⟨b, step, rest⟩⟩

/-- With no call guard on the open prefixes, all the ordered cuts
are safe, including where the trusted base reports exhaustion. -/
theorem safeRunsUnderEnv_noAttempts (C P : Type) [Code C P] (c : C) (env : Env) (safe : SafeRuns c env)
    (m : Machine P) (reach : Reaches c env (Machine.start c) m)
    (plain : ∀ a, Reaches c env.unordered (Machine.start c) a →
      ∀ s t, a.strand? s = some t → t.attempt = none) :
    (∀ s why, stepStrand c env m s ≠ .stop (.stuck why)) ∧ ¬ Race m.trace := by
  apply (safety_or_delay safe reach).resolve_right
  rintro ⟨a, _, path, ⟨s, t, _, found, _, _, _, _, _, active, _⟩, _⟩
  rw [plain a path s t found] at active
  contradiction

/-! ## How an execution ends -/

/-- The row strand `s` executes at machine `m`, with its running frame's
callers and the control it ends with. -/
def EndsRowWith (c : C) (m : Machine P) (s : StrandId) (callers : List (Frame P)) (ctl : Control P) : Prop :=
  ∃ (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent),
    m.strand? s = some st ∧ st.pending = [] ∧ st.mode = .run ∧ st.frames = f :: callers ∧
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl

-- spec EFF-4 57f18f8b7c4a52d2
/-- [EFF-4]: a step after which an execution has ended is the host's
termination, the return of the root context's last activation, which is the
entry's, or a row that ends in a context's end event. No other step of any
row, release, join or statement ends an execution, and a step that is not
defined changes nothing, so no failed proof or check ends one. -/
def EndsOnlyByItsSource : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (src : StepSource),
    stepAt c env m src = some m' → m.ended = none → m'.ended ≠ none →
    src = .terminate ∨
    ∃ s callers ctl, src = .strand s ∧ EndsRowWith c m s callers ctl ∧
      ((s = [] ∧ callers = [] ∧ ∃ results, ctl = .ret results) ∨
        ∃ fn args status dest, ctl = .endExecution fn args status dest)

/-- What an end, a launch or a retry can change: the end's status, the record of launches, the sites' members and how
many sites each origin reached. -/
def Machine.kept (m : Machine P) :
    Option (List Held) × List ((StrandId × Nat) × P) × List (StrandId × MemberKey) × (StrandId → Nat) :=
  (m.ended, m.launches, m.members, fun o => (m.counts o).sites)

theorem Machine.ended_of_kept {m n : Machine P} (h : n.kept = m.kept) : n.ended = m.ended := congrArg Prod.fst h

theorem Machine.launches_of_kept {m n : Machine P} (h : n.kept = m.kept) : n.launches = m.launches :=
  congrArg (·.2.1) h

theorem Machine.members_of_kept {m n : Machine P} (h : n.kept = m.kept) : n.members = m.members :=
  congrArg (·.2.2.1) h

theorem Machine.sites_of_kept {m n : Machine P} (h : n.kept = m.kept) (o : StrandId) :
    (n.counts o).sites = (m.counts o).sites := congrFun (congrArg (·.2.2.2) h) o

namespace EndOf

/-- Closes an equality of kept parts once the operations are rewritten, and
the side goal of `setCounts_kept`: the new counts keep the count of sites. -/
macro "kept_close" : tactic => `(tactic| first
  | rfl
  | (rw [StepWalk.counts_emit] <;> rfl))

theorem emit_kept (n : Machine P) (x : StrandId) (ks : List EvKind) : (n.emit x ks).kept = n.kept := by
  unfold Machine.emit
  split <;> rfl

theorem noteClaims_kept : ∀ (accs : List Access) (n : Machine P), (n.noteClaims accs).kept = n.kept
  | [], _ => rfl
  | a :: as, n => by
    have ih := noteClaims_kept as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem store_kept (n : Machine P) (store : Store) : ({ n with store } : Machine P).kept = n.kept := rfl

theorem setStrand_kept (n : Machine P) (st : Strand P) : (n.setStrand st).kept = n.kept := rfl

theorem setCounts_kept (n : Machine P) (o : StrandId) (k : Counts) (same : k.sites = (n.counts o).sites) :
    (n.setCounts o k).kept = n.kept := by
  have sites : (fun y => ((n.setCounts o k).counts y).sites) = fun y => (n.counts y).sites := by
    funext y
    by_cases e : y = o
    · rw [e, StepWalk.counts_setCounts, same]
    · rw [StepWalk.counts_setCounts_other _ _ e]
  show (n.ended, n.launches, n.members, fun y => ((n.setCounts o k).counts y).sites) = _
  rw [sites]
  rfl

theorem setObj_kept (n : Machine P) (o : ObjId) (ob : Obj) : (n.setObj o ob).kept = n.kept := rfl

theorem dropActivations_kept (n : Machine P) (acts : List ActId) : (n.dropActivations acts).kept = n.kept := rfl

theorem dropActivation_kept (n : Machine P) (act : ActId) : (n.dropActivation act).kept = n.kept := rfl

theorem commit_kept (n : Machine P) (e : List Effect) : (commit n e).kept = n.kept := rfl

theorem lastReturn_kept (n : Machine P) (s : StrandId) (act : ActId) : (n.lastReturn s act).kept = n.kept := by
  unfold Machine.lastReturn
  split
  · rfl
  · (rw [dropActivation_kept, emit_kept]) <;> kept_close

theorem lifecycleWrite_kept {m m' : Machine P} {s : StrandId} {holding : List ObjId}
    {d : Place} {v : Held} (h : lifecycleWrite m s holding d v = .ok m') : m'.kept = m.kept := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    (rw [emit_kept]) <;> kept_close
  · cases h

theorem writePairs_kept {s : StrandId} {holding : List ObjId} :
    ∀ {ws : List (Place × Held)} {m m' : Machine P}, writePairs m s holding ws = .ok m' → m'.kept = m.kept
  | [], m, m', h => by cases h; rfl
  | (p, v) :: rest, m, m', h => by
    simp only [writePairs] at h
    split at h
    · rename_i n hn
      (rw [writePairs_kept h, lifecycleWrite_kept hn]) <;> kept_close
    · cases h

theorem create_kept {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {d : Place}
    (h : create m s holding o kind walk value d = .ok m') : m'.kept = m.kept := by
  simp only [create] at h
  (rw [lifecycleWrite_kept h, emit_kept]) <;> kept_close

theorem share_kept {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {d : Place}
    (h : share m s holding o d = .ok m') : m'.kept = m.kept := by
  simp only [share] at h
  split at h
  · split at h
    · (rw [lifecycleWrite_kept h, emit_kept, setObj_kept]) <;> kept_close
    · cases h
  · cases h

theorem endHandle_kept {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endHandle m s o r = .ok (m', ps)) : m'.kept = m.kept := by
  simp only [endHandle] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        (rw [emit_kept, setObj_kept]) <;> kept_close
      · cases h
        (rw [emit_kept, setObj_kept]) <;> kept_close

theorem endHandles_kept {s : StrandId} :
    ∀ {os : List ObjId} {m m' : Machine P} {ps : List Pending},
      endHandles m s os = .ok (m', ps) → m'.kept = m.kept
  | [], m, m', ps, h => by cases h; rfl
  | o :: os, m, m', ps, h => by
    simp only [endHandles] at h
    split at h
    · cases h
    · rename_i n p hn
      split at h
      · cases h
      · rename_i n' q hn'
        cases h
        (rw [endHandles_kept hn', endHandle_kept hn]) <;> kept_close

theorem endOfLife_kept {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endOfLife m s o r = .ok (m', ps)) : m'.kept = m.kept := by
  simp only [endOfLife] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
          (rw [emit_kept, setObj_kept]) <;> kept_close
        · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              first
                | (simp only [emit_kept]; done)
                | (rw [emit_kept]; exact (store_kept _ _).trans (emit_kept _ _ _))

theorem release_kept {walk : Owned → List ObjId} {m m' : Machine P} {s : StrandId} {p : Place}
    {ps : List Pending} (h : release walk m s p = .ok (m', ps)) : m'.kept = m.kept := by
  simp only [release] at h
  split at h
  · split at h
    · cases h
      (rw [emit_kept]) <;> kept_close
    · cases h
      (rw [emit_kept]) <;> kept_close
    · rw [endHandles_kept h]
      split
      · (rw [emit_kept]) <;> kept_close
      · (rw [emit_kept, emit_kept]) <;> kept_close
  · cases h

theorem close_kept {m m' : Machine P} {s : StrandId} {holding : List ObjId} {p d : Place}
    {ps : List Pending} (h : close m s holding p d = .ok (m', ps)) : m'.kept = m.kept := by
  simp only [close] at h
  split at h
  · (rw [endHandle_kept h, emit_kept]) <;> kept_close
  · cases h
  · cases h

theorem beginStatement_kept {m m' : Machine P} {s : StrandId} {o : ObjId}
    (h : beginStatement m s o = .ok m') : m'.kept = m.kept := by
  simp only [beginStatement] at h
  split at h
  · split at h
    · cases h
      (rw [emit_kept, setObj_kept]) <;> kept_close
    · cases h
  · cases h

theorem beginStatements_kept {m m' : Machine P} {s : StrandId} {os : List ObjId}
    (h : beginStatements m s os = .ok m') : m'.kept = m.kept :=
  beginStatements_keeps (R := fun n => n.kept = m.kept)
    (fun _ kept one => (beginStatement_kept one).trans kept) rfl h

theorem completeStatement_kept {s : StrandId} :
    ∀ {os : List ObjId} {m m' : Machine P} {ps : List Pending},
      completeStatement m s os = .ok (m', ps) → m'.kept = m.kept
  | [], m, m', ps, h => by cases h; rfl
  | o :: os, m, m', ps, h => by
    simp only [completeStatement] at h
    split at h
    · cases h
    · rename_i n p hn
      split at h
      · cases h
      · rename_i n' q hn'
        cases h
        (rw [completeStatement_kept hn', endHandle_kept hn, emit_kept]) <;> kept_close

/-- Machine `n` is `m` with members of one site begun, as far as `kept` goes. -/
structure Begins (o : StrandId) (site : Nat) (m n : Machine P) : Prop where
  ended : n.ended = m.ended
  launches : n.launches = m.launches
  sites : ∀ y, (n.counts y).sites = (m.counts y).sites
  members : ∀ x ∈ n.members, x ∈ m.members ∨ (x.2.origin = o ∧ x.2.site = site)

theorem Begins.refl (o : StrandId) (site : Nat) (m : Machine P) : Begins o site m m :=
  ⟨rfl, rfl, fun _ => rfl, fun _ hx => .inl hx⟩

theorem Begins.cons {o : StrandId} {site : Nat} {m k n : Machine P} {x : StrandId × MemberKey}
    (one : k.kept = ({ m with members := m.members ++ [x] } : Machine P).kept)
    (key : x.2.origin = o ∧ x.2.site = site) (h : Begins o site k n) : Begins o site m n where
  ended := by
    have same := Machine.ended_of_kept one
    exact h.ended.trans same
  launches := by
    have same := Machine.launches_of_kept one
    exact h.launches.trans same
  sites := fun y => by
    have same := Machine.sites_of_kept one y
    exact (h.sites y).trans same
  members := by
    intro y hy
    rcases h.members y hy with old | new
    · rw [Machine.members_of_kept one] at old
      rcases List.mem_append.mp old with old | old
      · exact .inl old
      · rw [List.mem_singleton.mp old]
        exact .inr key
    · exact .inr new

theorem startMembers_begins {s origin : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach} :
    ∀ (ms : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      Begins origin site m (startMembers m s origin site cells r k ms).1
  | [], m, _ => .refl _ _ m
  | (e, args) :: rest, m, k => by
    simp only [startMembers]
    refine Begins.cons (x := (origin ++ [(m.counts origin).started], { origin, site, index := k, taken := true }))
      ?_ ⟨rfl, rfl⟩ (startMembers_begins rest _ (k + 1))
    (rw [emit_kept, setCounts_kept]) <;> kept_close

theorem inOrderMembers_begins {origin : StrandId} {site : Nat} :
    ∀ (ms : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      Begins origin site m (inOrderMembers m origin site k ms).1
  | [], m, _ => .refl _ _ m
  | (e, args) :: rest, m, k => by
    simp only [inOrderMembers]
    refine Begins.cons (x := (origin ++ [(m.counts origin).started], { origin, site, index := k, taken := false }))
      ?_ ⟨rfl, rfl⟩ (inOrderMembers_begins rest _ (k + 1))
    (rw [setCounts_kept]) <;> kept_close

theorem reduceCell_kept {m m' : Machine P} {s : StrandId} {r : StrandReach} {acts : List ActId} {cl : CellPart} (h : reduceCell m s r acts cl = .ok m') : m'.kept = m.kept := by
  simp only [reduceCell] at h
  split at h
  · split at h
    · split at h
      · cases h
      · (rw [lifecycleWrite_kept h, emit_kept]) <;> kept_close
    · cases h
  · split at h
    · (rw [lifecycleWrite_kept h, emit_kept]) <;> kept_close
    · cases h
      (rw [emit_kept]) <;> kept_close

theorem reduceCells_kept {s : StrandId} {r : StrandReach} {acts : List ActId} {cs : List Cell}
    {m m' : Machine P} {i : Nat} (h : reduceCells m s r acts i cs = .ok m') : m'.kept = m.kept :=
  reduceCells_keeps (R := fun n => n.kept = m.kept) h (fun ks _ => emit_kept m s ks)
    (fun _ _ _ _ g first => (reduceCell_kept first).trans g)

theorem joinResults_kept {s : StrandId} {r : StrandReach} :
    ∀ {is : List StrandId} {m m' : Machine P}, joinResults m s r is = .ok m' → m'.kept = m.kept
  | [], m, m', h => by cases h; rfl
  | i :: is, m, m', h => by
    simp only [joinResults] at h
    split at h
    · split at h
      · split at h
        · rename_i n hn
          (rw [joinResults_kept h, lifecycleWrite_kept hn]) <;> kept_close
        · cases h
      · cases h
      · exact joinResults_kept h
    · exact joinResults_kept h

/-- The return leaves the tables alone through cleanup. Only the
reservation of the returning strand can then be retired. -/
def RetiredSites (st : Strand P) (m n : Machine P) : Prop :=
  ∃ (g : GuardAttempt P) (u : Machine P), st.attempt = some g ∧ u.kept = m.kept ∧ g.canRetire u st.id = true ∧
    n.kept = (g.retire u).kept

private theorem resume_kept {m n u : Machine P} {st : Strand P} {fs : List (Frame P)}
    {order : List StrandId} {eff e : List Effect} {ds : List Place}
    (same : u.kept = m.kept)
    (h : resumeCaller order eff u {st with frames := fs} ds = .next n e) :
    n.kept = m.kept ∨ RetiredSites st m n := by
  unfold resumeCaller at h
  split at h
  · rename_i g active
    split at h
    · split at h <;> try contradiction
      unfold finishGuard at h
      split at h
      · cases h
      · rename_i answer reads test
        let v := ({u with store := u.store.setRoot g.result none} : Machine P).emit st.id
          (g.resultEvents reads)
        have cut : v.kept = m.kept := (emit_kept _ _ _).trans ((store_kept _ _).trans same)
        simp only [settleGuard] at h
        split at h
        · cases h
          exact .inl ((emit_kept v st.id (g.header.effects g.target)).trans cut)
        · split at h
          · rename_i ready
            cases h
            exact .inr ⟨g, v, active, cut, ready, rfl⟩
          · cases h
    · cases h
      exact .inl same
  · cases h
    exact .inl same

/-- Excluding launches and execution ends, only a retry changes the tables. -/
theorem applyControl_kept {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .next n e)
    (root : ¬(st.id = [] ∧ callers = [] ∧ ∃ results, ctl = .ret results))
    (stop : ¬∃ fn args status dest, ctl = .endExecution fn args status dest)
    (site : ¬∃ members cells next, ctl = .overlap members cells next) :
    n.kept = m.kept ∨ RetiredSites st m n := by
  cases ctl with
  | ret results =>
    have other : (st.id.isEmpty && callers.isEmpty) = false := by
      refine Bool.eq_false_iff.mpr fun both => root ?_
      simp only [Bool.and_eq_true, List.isEmpty_iff] at both
      exact ⟨both.1, both.2, results, rfl⟩
    simp only [applyControl, other, Bool.false_eq_true, ↓reduceIte] at h
    generalize (if callers.isEmpty = true then st.resultTo.toList else f.dests) = dests at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (rename_i hw
         refine resume_kept (st := st) ?_ h
         rw [writePairs_kept hw, dropActivation_kept, emit_kept])
      | (rename_i hw
         cases h
         left
         (rw [setStrand_kept, lifecycleWrite_kept hw]) <;> kept_close)
      | (cases h
         left
         (rw [setStrand_kept, lastReturn_kept]) <;> kept_close)
  | endExecution fn args status dest => exact (stop ⟨fn, args, status, dest, rfl⟩).elim
  | goto next =>
    left
    cases h
    (rw [setStrand_kept]) <;> kept_close
  | call entry args dests resume =>
    left
    cases h
    (rw [setStrand_kept, setCounts_kept, emit_kept]) <;> kept_close
  | tail entry args rel =>
    left
    simp only [applyControl] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        (rw [setStrand_kept, setCounts_kept, emit_kept]) <;> kept_close
  | start entry args dest next walk =>
    left
    cases h
    (rw [setStrand_kept, emit_kept, setCounts_kept]) <;> kept_close
  | join next =>
    left
    cases h
    (rw [setStrand_kept]) <;> kept_close
  | joinOne dest next =>
    left
    simp only [applyControl] at h
    split at h
    · cases h
      (rw [setStrand_kept]) <;> kept_close
    · cases h
  | overlap members cells next => exact (site ⟨members, cells, next, rfl⟩).elim
  | create kind walk value dest next =>
    left
    simp only [applyControl] at h
    split at h
    · rename_i n' hc
      cases h
      (rw [setStrand_kept, setCounts_kept, create_kept hc]) <;> first | rfl | (rw [StepWalk.create_counts hc] <;> rfl)
    · cases h
  | share obj dest next =>
    left
    simp only [applyControl] at h
    split at h
    · rename_i n' hc
      cases h
      (rw [setStrand_kept, share_kept hc]) <;> kept_close
    · cases h
  | close handle dest next =>
    left
    simp only [applyControl] at h
    split at h
    · rename_i n' p hc
      cases h
      (rw [setStrand_kept, close_kept hc]) <;> kept_close
    · cases h
  | scopeExit ends rel next =>
    left
    simp only [applyControl] at h
    split at h
    · cases h
      rw [setStrand_kept]
      split
      · rfl
      · (rw [emit_kept]) <;> kept_close
    · cases h
  | atomicBegin target header next =>
    left
    simp only [applyControl] at h
    split at h
    · cases h
    · split at h
      · rename_i n' hc
        cases h
        (rw [setStrand_kept, beginStatements_kept hc]) <;> kept_close
      · cases h
  | atomicEnd next =>
    left
    simp only [applyControl] at h
    split at h
    · rename_i n' p hc
      cases h
      (rw [setStrand_kept, completeStatement_kept hc]) <;> kept_close
    · cases h
  | host fn args waits dest writes next =>
    left
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        (rw [setStrand_kept, emit_kept, setCounts_kept]) <;> kept_close
    · split at h
      · cases h
      · rename_i n' hw
        split at h
        · rename_i n'' hd
          cases h
          (rw [setStrand_kept, lifecycleWrite_kept hd, writePairs_kept hw, emit_kept, setCounts_kept]) <;> kept_close
        · cases h
  | input dest next =>
    left
    simp only [applyControl] at h
    split at h
    · rename_i n' hc
      cases h
      (rw [setStrand_kept, setCounts_kept, lifecycleWrite_kept hc]) <;>
        first | rfl | (rw [StepWalk.lifecycleWrite_counts hc] <;> rfl)
    · cases h

/-- An overlap site ends no execution, records its launch, the running frame's
point by the frame's origin and the sites that origin reached before, counts
one more site of that origin, and begins members of that site alone. -/
theorem overlap_kept {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P} {accs : List Access}
    {eff e : List Effect}
    (h : applyControl env m st f callers (.overlap members cells next) accs eff = .next n e) :
    n.ended = m.ended ∧ n.launches = ((f.origin, (m.counts f.origin).sites), f.point) :: m.launches ∧
      (∀ y, (n.counts y).sites = if y = f.origin then (m.counts f.origin).sites + 1 else (m.counts y).sites) ∧
      ∀ x ∈ n.members, x ∈ m.members ∨ (x.2.origin = f.origin ∧ x.2.site = (m.counts f.origin).sites) := by
  have noted : ∀ u : Machine P,
      Begins f.origin (m.counts f.origin).sites
        (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) u →
      u.ended = m.ended ∧ ((f.origin, (m.counts f.origin).sites), f.point) :: u.launches =
        ((f.origin, (m.counts f.origin).sites), f.point) :: m.launches ∧
      (∀ y, (u.counts y).sites = if y = f.origin then (m.counts f.origin).sites + 1 else (m.counts y).sites) ∧
      ∀ x ∈ u.members, x ∈ m.members ∨ (x.2.origin = f.origin ∧ x.2.site = (m.counts f.origin).sites) := by
    intro u same
    have launches : u.launches = m.launches := same.launches.trans rfl
    refine ⟨same.ended.trans rfl, by rw [launches], fun y => ?_, fun x hx => same.members x hx⟩
    rw [same.sites y]
    split
    · rename_i eq
      rw [eq, StepWalk.counts_setCounts]
    · rename_i ne
      rw [StepWalk.counts_setCounts_other _ _ ne]
  simp only [applyControl] at h
  split at h
  · cases h
    exact noted _ (startMembers_begins _ _ _)
  · cases h
    have begun := inOrderMembers_begins (origin := f.origin) (site := (m.counts f.origin).sites) members
      (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) 0
    refine noted _ ⟨(Machine.ended_of_kept (emit_kept _ _ _)).trans begun.ended,
      (Machine.launches_of_kept (emit_kept _ _ _)).trans begun.launches,
      fun y => (Machine.sites_of_kept (emit_kept _ _ _) y).trans (begun.sites y), fun x hx => begun.members x ?_⟩
    rw [← Machine.members_of_kept (emit_kept _ _ _)]
    exact hx

/-- A control ends an execution only as the return of the root context's
last activation or as a context's end event. -/
theorem applyControl_ended {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .next n e) (hm : m.ended = none) (hn : n.ended ≠ none) :
    (st.id = [] ∧ callers = [] ∧ ∃ results, ctl = .ret results) ∨
      ∃ fn args status dest, ctl = .endExecution fn args status dest := by
  by_cases root : st.id = [] ∧ callers = [] ∧ ∃ results, ctl = .ret results
  · exact .inl root
  by_cases stop : ∃ fn args status dest, ctl = .endExecution fn args status dest
  · exact .inr stop
  exfalso
  apply hn
  by_cases site : ∃ members cells next, ctl = .overlap members cells next
  · obtain ⟨_, _, _, rfl⟩ := site
    exact (overlap_kept h).1.trans hm
  · rcases applyControl_kept h root stop site with kept | ⟨g, u, _, cut, _, endEq⟩
    · exact (Machine.ended_of_kept kept).trans hm
    · exact (Machine.ended_of_kept endEq).trans ((Machine.ended_of_kept cut).trans hm)

/-- Outside a launch the site tables are unchanged or filtered by the returning attempt. -/
theorem applyControl_sites {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .next n e)
    (site : ¬∃ members cells next, ctl = .overlap members cells next) :
    n.kept.2 = m.kept.2 ∨ RetiredSites st m n := by
  by_cases root : st.id = [] ∧ callers = [] ∧ ∃ results, ctl = .ret results
  · obtain ⟨id, rfl, results, rfl⟩ := root
    left
    simp only [applyControl, id, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      exact (congrArg Prod.snd (emit_kept _ _ _)).trans rfl
  by_cases stop : ∃ fn args status dest, ctl = .endExecution fn args status dest
  · obtain ⟨fn, args, status, dest, rfl⟩ := stop
    left
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      refine (congrArg Prod.snd ((setCounts_kept _ _ _ ?_).trans (emit_kept _ _ _))).trans rfl
      rw [StepWalk.counts_emit] <;> rfl
  exact (applyControl_kept h root stop site).imp_left (congrArg Prod.snd)

/-- A retry filters existing members, so it never adds a first frame. -/
theorem applyControl_no_new_members {m n : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .next n e)
    (site : ¬∃ members cells next, ctl = .overlap members cells next) :
    n.members.Sublist m.members := by
  rcases applyControl_sites h site with same | ⟨g, u, _, cut, _, retired⟩
  · have eq : n.members = m.members := congrArg (·.2.1) same
    simpa only [eq] using List.Sublist.refl m.members
  · rw [Machine.members_of_kept retired, ← Machine.members_of_kept cut]
    exact List.filter_sublist

theorem pendingStep_kept {m n : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) : n.kept = m.kept := by
  cases p with
  | release p walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i n' q hc
      cases h
      (rw [setStrand_kept, release_kept hc]) <;> kept_close
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i n' q hc
      cases h
      (rw [setStrand_kept, endOfLife_kept hc]) <;> kept_close
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      (rw [setStrand_kept, dropActivation_kept, emit_kept]) <;> kept_close

theorem atomicStep_kept {m n : Machine P} {st : Strand P} {o : ObjId} {a : Atomic} {seen : List (Held × Nat)}
    {next : P} {e : List Effect} (h : atomicStep m st o a seen next = .next n e) : n.kept = m.kept := by
  simp only [atomicStep] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; first
        | (rw [setStrand_kept, emit_kept]) <;> kept_close
        | (rw [setStrand_kept]) <;> kept_close)

theorem produce_kept {m n : Machine P} {s : StrandId} (h : produceStep env m s = some n) :
    n.kept = m.kept := by
  simp only [produceStep] at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · rename_i n' hp
          cases h
          simp only [produce] at hp
          rw [commit_kept, setStrand_kept]
          cases hw : writePairs (m.emit s [.hostProduce _ _ _]) s _ _ with
          | error _ => rw [hw] at hp; cases hp
          | ok k =>
            rw [hw] at hp
            cases hp
            refine Eq.trans (b := k.kept) rfl ?_
            (rw [writePairs_kept hw, emit_kept]) <;> kept_close
        · cases h
      · cases h
    · cases h

end EndOf

open EndOf

theorem endsOnlyByItsSource : EndsOnlyByItsSource := by
  intro C P _ c env m m' src h hm hn
  cases src with
  | terminate => exact .inl rfl
  | host s =>
    exfalso
    simp only [stepAt] at h
    split at h
    · exact hn ((Machine.ended_of_kept (produce_kept h)).trans hm)
    · cases h
  | strand s =>
    right
    have h : stepBy c env m s = some m' := h
    unfold stepBy at h
    split at h
    · rename_i n e hs
      split at h
      · cases h
        have hn : n.ended ≠ none := hn
        simp only [stepStrand, hm] at hs
        split at hs
        · cases hs
        · rename_i st hst
          split at hs
          · cases hs
          · split at hs
            · cases hs
            · split at hs
              · exact absurd ((Machine.ended_of_kept (pendingStep_kept hs)).trans hm) hn
              · rename_i hp
                split at hs
                · rename_i hmode
                  simp only [rowStep] at hs
                  split at hs
                  · cases hs
                  · rename_i f callers hf
                    split at hs
                    · cases hs
                    · rename_i store evs ctl hx
                      have start : ((({ m with store } : Machine P).emit st.id
                          ((rowStamp c m store st f callers ctl).kinds evs)).noteClaims (RowEvent.accesses evs)).ended = none := by
                        exact (Machine.ended_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _))).trans hm
                      have id : st.id = s := by
                        have := List.find?_some hst
                        simpa using this
                      refine ⟨s, callers, ctl, rfl, ⟨st, f, store, evs, hst, hp, hmode, hf, hx⟩, ?_⟩
                      rcases applyControl_ended hs start hn with ⟨hi, hc, r⟩ | r
                      · exact .inl ⟨id.symm.trans hi, hc, r⟩
                      · exact .inr r
                · exfalso
                  split at hs
                  · cases hs
                  · split at hs
                    · rename_i n₁ h₁
                      split at hs
                      · rename_i n₂ h₂
                        cases hs
                        apply hn
                        refine (Machine.ended_of_kept ?_).trans hm
                        (rw [commit_kept, setStrand_kept, dropActivations_kept, emit_kept, joinResults_kept h₂,
                          reduceCells_kept h₁, emit_kept]) <;> kept_close
                      · cases hs
                    · cases hs
                · exfalso
                  split at hs
                  · cases hs
                  · split at hs
                    · rename_i n₁ h₁
                      cases hs
                      apply hn
                      refine (Machine.ended_of_kept ?_).trans hm
                      (rw [commit_kept, setStrand_kept, lifecycleWrite_kept h₁, emit_kept]) <;> kept_close
                    · cases hs
                · exact absurd ((Machine.ended_of_kept (atomicStep_kept hs)).trans hm) hn
      · cases h
    · cases h

end Kernel
