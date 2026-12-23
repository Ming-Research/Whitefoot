import Whitefoot.OpenOrders
import Whitefoot.Statements

/-!
# What the machine gives the safety statement (part L14)

Two facts of the machine alone. An execution under any environment is one
under the same environment with every order open, so code safe with every
order open is safe under the environment itself, exhaustion and all
(`SafeRunsUnderEnv`); `SafeRuns` is of the first kind. And an execution ends
by its own source only at the return of its entry's activation or at a
context's end event [EFF-4] (`EndsOnlyByItsSource`).
-/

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

/-- A strand stuck under an environment is stuck with every order open. -/
theorem stuck_unordered {m : Machine P} {s : StrandId} {why : String}
    (h : stepStrand c env m s = .stop (.stuck why)) :
    stepStrand c env.unordered m s = .stop (.stuck why) := by
  cases hx : m.exhausted env with
  | false => rw [← stepStrand_unordered_of_not_exhausted hx, h]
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

theorem safeRunsUnderEnv : SafeRunsUnderEnv := by
  intro C P _ c env safe m reach
  obtain ⟨stuck, race⟩ := safe m (reaches_unordered reach)
  exact ⟨fun s why h => stuck s why (stuck_unordered h), race⟩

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
        ∃ fn args status, ctl = .endExecution fn args status)

namespace EndOf

theorem emit_ended (n : Machine P) (x : StrandId) (ks : List EvKind) : (n.emit x ks).ended = n.ended := by
  unfold Machine.emit
  split <;> rfl

theorem noteClaims_ended : ∀ (accs : List Access) (n : Machine P), (n.noteClaims accs).ended = n.ended
  | [], _ => rfl
  | a :: as, n => by
    have ih := noteClaims_ended as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem setStrand_ended (n : Machine P) (st : Strand P) : (n.setStrand st).ended = n.ended := rfl

theorem setCounts_ended (n : Machine P) (o : StrandId) (k : Counts) : (n.setCounts o k).ended = n.ended := rfl

theorem setObj_ended (n : Machine P) (o : ObjId) (ob : Obj) : (n.setObj o ob).ended = n.ended := rfl

theorem dropActivations_ended (n : Machine P) (acts : List ActId) : (n.dropActivations acts).ended = n.ended := rfl

theorem dropActivation_ended (n : Machine P) (act : ActId) : (n.dropActivation act).ended = n.ended := rfl

theorem commit_ended (n : Machine P) (e : List Effect) : (commit n e).ended = n.ended := rfl

theorem lastReturn_ended (n : Machine P) (s : StrandId) (act : ActId) : (n.lastReturn s act).ended = n.ended := by
  unfold Machine.lastReturn
  split
  · rfl
  · rw [dropActivation_ended, emit_ended]

theorem lifecycleWrite_ended {m m' : Machine P} {s : StrandId} {holding : List ObjId}
    {d : Place} {v : Held} (h : lifecycleWrite m s holding d v = .ok m') : m'.ended = m.ended := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    rw [emit_ended]
  · cases h

theorem writePairs_ended {s : StrandId} {holding : List ObjId} :
    ∀ {ws : List (Place × Held)} {m m' : Machine P}, writePairs m s holding ws = .ok m' → m'.ended = m.ended
  | [], m, m', h => by cases h; rfl
  | (p, v) :: rest, m, m', h => by
    simp only [writePairs] at h
    split at h
    · rename_i n hn
      rw [writePairs_ended h, lifecycleWrite_ended hn]
    · cases h

theorem create_ended {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {d : Place}
    (h : create m s holding o kind walk value d = .ok m') : m'.ended = m.ended := by
  simp only [create] at h
  rw [lifecycleWrite_ended h, emit_ended]

theorem share_ended {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {d : Place}
    (h : share m s holding o d = .ok m') : m'.ended = m.ended := by
  simp only [share] at h
  split at h
  · split at h
    · rw [lifecycleWrite_ended h, emit_ended, setObj_ended]
    · cases h
  · cases h

theorem endHandle_ended {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endHandle m s o r = .ok (m', ps)) : m'.ended = m.ended := by
  simp only [endHandle] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        rw [emit_ended, setObj_ended]
      · cases h
        rw [emit_ended, setObj_ended]

theorem endHandles_ended {s : StrandId} :
    ∀ {os : List ObjId} {m m' : Machine P} {ps : List Pending},
      endHandles m s os = .ok (m', ps) → m'.ended = m.ended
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
        rw [endHandles_ended hn', endHandle_ended hn]

theorem endOfLife_ended {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endOfLife m s o r = .ok (m', ps)) : m'.ended = m.ended := by
  simp only [endOfLife] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
          rw [emit_ended, setObj_ended]
        · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              simp only [emit_ended, setObj_ended]

theorem release_ended {walk : Owned → List ObjId} {m m' : Machine P} {s : StrandId} {p : Place}
    {ps : List Pending} (h : release walk m s p = .ok (m', ps)) : m'.ended = m.ended := by
  simp only [release] at h
  split at h
  · split at h
    · cases h
      rw [emit_ended]
    · cases h
      rw [emit_ended]
    · rw [endHandles_ended h]
      split
      · rw [emit_ended]
      · rw [emit_ended, emit_ended]
  · cases h

theorem close_ended {m m' : Machine P} {s : StrandId} {holding : List ObjId} {p d : Place}
    {ps : List Pending} (h : close m s holding p d = .ok (m', ps)) : m'.ended = m.ended := by
  simp only [close] at h
  split at h
  · rw [endHandle_ended h, emit_ended]
  · cases h
  · cases h

theorem beginStatement_ended {m m' : Machine P} {s : StrandId} {o : ObjId}
    (h : beginStatement m s o = .ok m') : m'.ended = m.ended := by
  simp only [beginStatement] at h
  split at h
  · split at h
    · cases h
      rw [emit_ended, setObj_ended]
    · cases h
  · cases h

theorem completeStatement_ended {s : StrandId} :
    ∀ {os : List ObjId} {m m' : Machine P} {ps : List Pending},
      completeStatement m s os = .ok (m', ps) → m'.ended = m.ended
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
        rw [completeStatement_ended hn', endHandle_ended hn, emit_ended]

theorem startMembers_ended {s origin : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach} :
    ∀ (ms : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      (startMembers m s origin site cells r k ms).1.ended = m.ended
  | [], _, _ => rfl
  | (e, args) :: rest, m, k => by
    simp only [startMembers]
    rw [startMembers_ended rest, emit_ended, setCounts_ended]

theorem inOrderMembers_ended {origin : StrandId} {site : Nat} :
    ∀ (ms : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      (inOrderMembers m origin site k ms).1.ended = m.ended
  | [], _, _ => rfl
  | (e, args) :: rest, m, k => by
    simp only [inOrderMembers]
    rw [inOrderMembers_ended rest, setCounts_ended]

theorem reduceCell_ended {m m' : Machine P} {s : StrandId} {r : StrandReach} {acts : List ActId} {i : Nat}
    {cl : Cell} (h : reduceCell m s r acts i cl = .ok m') : m'.ended = m.ended := by
  simp only [reduceCell] at h
  split at h
  · split at h
    · split at h
      · cases h
      · rw [lifecycleWrite_ended h, emit_ended]
    · cases h
  · split at h
    · rw [lifecycleWrite_ended h, emit_ended]
    · cases h
      rw [emit_ended]

theorem reduceCells_ended {s : StrandId} {r : StrandReach} {acts : List ActId} :
    ∀ {cs : List Cell} {m m' : Machine P} {i : Nat},
      reduceCells m s r acts i cs = .ok m' → m'.ended = m.ended
  | [], m, m', i, h => by cases h; rfl
  | cl :: cs, m, m', i, h => by
    simp only [reduceCells] at h
    split at h
    · rename_i n hn
      rw [reduceCells_ended h, reduceCell_ended hn]
    · cases h

theorem joinResults_ended {s : StrandId} {r : StrandReach} :
    ∀ {is : List StrandId} {m m' : Machine P}, joinResults m s r is = .ok m' → m'.ended = m.ended
  | [], m, m', h => by cases h; rfl
  | i :: is, m, m', h => by
    simp only [joinResults] at h
    split at h
    · split at h
      · split at h
        · rename_i n hn
          rw [joinResults_ended h, lifecycleWrite_ended hn]
        · cases h
      · cases h
      · exact joinResults_ended h
    · exact joinResults_ended h

/-- A control ends an execution only as the return of the root context's
last activation or as a context's end event. -/
theorem applyControl_ended {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .next n e) (hm : m.ended = none) (hn : n.ended ≠ none) :
    (st.id = [] ∧ callers = [] ∧ ∃ results, ctl = .ret results) ∨
      ∃ fn args status, ctl = .endExecution fn args status := by
  cases ctl with
  | ret results =>
    left
    by_cases root : (st.id.isEmpty && callers.isEmpty) = true
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at root
      exact ⟨root.1, root.2, results, rfl⟩
    · exfalso
      apply hn
      simp only [applyControl] at h
      split at h
      · cases h
      · split at h
        · rename_i c
          exact absurd c root
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · split at h
                      · split at h
                        · rename_i n' hw
                          cases h
                          rw [setStrand_ended, lifecycleWrite_ended hw, hm]
                        · cases h
                      · cases h
                    · cases h
              · split at h
                · split at h
                  · rename_i n' hw
                    cases h
                    rw [setStrand_ended, writePairs_ended hw, dropActivation_ended, emit_ended, hm]
                  · cases h
                · cases h
                  rw [setStrand_ended, lastReturn_ended, hm]
  | endExecution fn args status => exact .inr ⟨fn, args, status, rfl⟩
  | goto next =>
    exfalso; apply hn
    cases h
    rw [setStrand_ended, hm]
  | call entry args dests resume =>
    exfalso; apply hn
    cases h
    rw [setStrand_ended, setCounts_ended, emit_ended]
    exact hm
  | tail entry args rel =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        rw [setStrand_ended, setCounts_ended, emit_ended]
        exact hm
  | start entry args dest next walk =>
    exfalso; apply hn
    cases h
    rw [setStrand_ended, emit_ended, setCounts_ended]
    exact hm
  | join next =>
    exfalso; apply hn
    cases h
    rw [setStrand_ended, hm]
  | joinOne dest next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · cases h
      rw [setStrand_ended, hm]
    · cases h
  | overlap members cells next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · cases h
      rw [setStrand_ended, startMembers_ended, setCounts_ended, hm]
    · cases h
      rw [setStrand_ended, emit_ended, inOrderMembers_ended, setCounts_ended, hm]
  | create kind walk value dest next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · rename_i n' hc
      cases h
      rw [setStrand_ended, setCounts_ended, create_ended hc, hm]
    · cases h
  | share obj dest next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · rename_i n' hc
      cases h
      rw [setStrand_ended, share_ended hc, hm]
    · cases h
  | close handle dest next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · rename_i n' p hc
      cases h
      rw [setStrand_ended, close_ended hc, hm]
    · cases h
  | scopeExit ends rel next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · cases h
      rw [setStrand_ended]
      split
      · exact hm
      · rw [emit_ended, hm]
    · cases h
  | atomicBegin target header next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · cases h
    · split at h
      · rename_i n' hc
        cases h
        rw [setStrand_ended, beginStatement_ended hc, hm]
      · cases h
  | atomicEnd next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · rename_i n' p hc
      cases h
      rw [setStrand_ended, completeStatement_ended hc, hm]
    · cases h
  | host fn args waits dest writes next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        rw [setStrand_ended, emit_ended, setCounts_ended, hm]
    · split at h
      · cases h
      · rename_i n' hw
        split at h
        · rename_i n'' hd
          cases h
          rw [setStrand_ended, lifecycleWrite_ended hd, writePairs_ended hw, emit_ended, setCounts_ended, hm]
        · cases h
  | input dest next =>
    exfalso; apply hn
    simp only [applyControl] at h
    split at h
    · rename_i n' hc
      cases h
      rw [setStrand_ended, setCounts_ended, lifecycleWrite_ended hc, hm]
    · cases h

theorem pendingStep_ended {m n : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) : n.ended = m.ended := by
  cases p with
  | release p walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i n' q hc
      cases h
      rw [setStrand_ended, release_ended hc]
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i n' q hc
      cases h
      rw [setStrand_ended, endOfLife_ended hc]
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      rw [setStrand_ended, dropActivation_ended, emit_ended]

theorem atomicStep_ended {m n : Machine P} {st : Strand P} {o : ObjId} {a : Atomic} {seen : List (Held × Nat)}
    {next : P} {e : List Effect} (h : atomicStep m st o a seen next = .next n e) : n.ended = m.ended := by
  simp only [atomicStep] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; first
        | rw [setStrand_ended, emit_ended]
        | rw [setStrand_ended])

theorem produce_ended {m n : Machine P} {s : StrandId} (h : produceStep env m s = some n) :
    n.ended = m.ended := by
  simp only [produceStep] at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · rename_i n' hp
          cases h
          simp only [produce] at hp
          rw [commit_ended, setStrand_ended]
          cases hw : writePairs (m.emit s [.hostProduce _ _ _]) s _ _ with
          | error _ => rw [hw] at hp; cases hp
          | ok k =>
            rw [hw] at hp
            cases hp
            show k.ended = m.ended
            rw [writePairs_ended hw, emit_ended]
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
    · exact hn ((produce_ended h).trans hm)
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
              · exact absurd ((pendingStep_ended hs).trans hm) hn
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
                          (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)).ended = none := by
                        rw [noteClaims_ended, emit_ended]
                        exact hm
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
                        rw [setStrand_ended, dropActivations_ended, emit_ended, joinResults_ended h₂,
                          reduceCells_ended h₁, emit_ended, hm]
                      · cases hs
                    · cases hs
                · exfalso
                  split at hs
                  · cases hs
                  · split at hs
                    · rename_i n₁ h₁
                      cases hs
                      apply hn
                      rw [setStrand_ended, lifecycleWrite_ended h₁, emit_ended, hm]
                    · cases hs
                · exact absurd ((atomicStep_ended hs).trans hm) hn
      · cases h
    · cases h

end Kernel
