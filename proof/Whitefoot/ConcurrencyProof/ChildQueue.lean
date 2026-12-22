import Whitefoot.ConcurrencyProof.ChildEventsControl

/-! # What a member owes between its steps (#1600)

A member run alone owes the release of an object's root only just after the
end of life that queued it: the end of life is the strand's last event, and
the release stands at the head of its queue. `Shape` states that and that no
end of life owes the state to a close. Each step of the strand keeps it: a
step it owes takes the head, and a row queues only releases of ordinary roots
and the retirement of an activation.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ChildEvents

open ReplaySides

variable {C P Q : Type}

/-- The strand's latest event in the trace. -/
def lastOf (x : Machine P) (s : StrandId) : Option Event :=
  x.trace.toList.reverse.find? (fun e => e.strand == s)

/-- A step a row queues. -/
def Plain : Pending → Prop
  | .release p _ => OrdinaryRoot p.root
  | .endOfLife _ _ => False
  | .drop _ => True

/-- What a member's queue keeps between its steps. -/
structure Shape (x : Machine P) (t : Strand P) : Prop where
  noRecv : ∀ o r, Pending.endOfLife o (some r) ∉ t.pending
  later : ∀ it ∈ t.pending.drop 1, ∀ p w, it = Pending.release p w → OrdinaryRoot p.root
  linked : ∀ p w rest, t.pending = Pending.release p w :: rest → ¬ OrdinaryRoot p.root →
    ∃ o, (p.root = Root.frozen o ∨ p.root = Root.word o) ∧
      lastOf x t.id = some ⟨t.id, EvKind.endOfLife o false, t.origin, false⟩

theorem Shape.of_empty {x : Machine P} {t : Strand P} (h : t.pending = []) : Shape x t := by
  refine ⟨?_, ?_, ?_⟩
  · intro o r hm
    rw [h] at hm
    cases hm
  · intro it hm
    rw [h] at hm
    simp at hm
  · intro p w rest e
    rw [h] at e
    cases e

theorem admitted_ordinary {p : Place} {hs : List ObjId}
    (h : ({ kind := .consume, place := p } : Access).admitted hs = true) : OrdinaryRoot p.root := by
  unfold Access.admitted at h
  cases hr : p.root <;> simp [OrdinaryRoot]
  all_goals simp [hr] at h

theorem strand?_setStrand {m : Machine P} {st t' : Strand P} {s : StrandId} (hid : st.id = s)
    (h : (m.setStrand st).strand? s = some t') : t' = st := by
  have h' : (m.strands.map fun y => if y.id == st.id then st else y).find?
      (fun y => y.id == s) = some t' := h
  have mem := List.mem_of_find?_eq_some h'
  have pred : (t'.id == s) = true := by simpa using List.find?_some h'
  obtain ⟨y, _, e⟩ := List.mem_map.mp mem
  by_cases hid' : (y.id == st.id) = true
  · rw [ite_eq_left hid'] at e
    exact e.symm
  · rw [ite_eq_right hid'] at e
    subst e
    rw [hid] at hid'
    exact absurd pred hid'

theorem strand?_emit (M : Machine P) (s : StrandId) (ks : List EvKind) (y : StrandId) :
    (M.emit s ks).strand? y = M.strand? y := by
  unfold Machine.strand?
  rw [Machine.emit_strands]

theorem afterRow_strand? (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).strand? = m.strand? := by
  funext y
  unfold Machine.strand? Machine.afterRow
  rw [Machine.noteClaims_strands, Machine.emit_strands]

theorem emit_trace {m : Machine P} (rec : m.record = true) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).trace.toList =
      m.trace.toList ++ ks.map (fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)) := by
  unfold Machine.emit
  rw [ite_eq_left rec]
  simp

theorem lastOf_set {m : Machine P} {st : Strand P} {e : List Effect} (s : StrandId) :
    lastOf (commit (m.setStrand st) e) s = lastOf m s := rfl

theorem lastOf_endOfLife {x m' : Machine P} {s : StrandId} {o : ObjId} {origin : StrandId}
    (htr : m'.trace.toList = x.trace.toList ++ [⟨s, EvKind.endOfLife o false, origin, false⟩]) :
    lastOf m' s = some ⟨s, EvKind.endOfLife o false, origin, false⟩ := by
  unfold lastOf
  rw [htr, List.reverse_append]
  simp

/-! ## The pending steps' queues -/

theorem endHandle_pending {m u : Machine P} {s : StrandId} {o : ObjId} {ps : List Pending}
    (ok : endHandle m s o none = .ok (u, ps)) : ∀ it ∈ ps, ∃ o', it = Pending.endOfLife o' none := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; intro it hit; simp at hit; done)
    | (cases ok; intro it hit; simp at hit; exact ⟨o, hit⟩)

theorem endHandles_pending {m u : Machine P} {s : StrandId} {xs : List ObjId} {ps : List Pending}
    (ok : endHandles m s xs = .ok (u, ps)) : ∀ it ∈ ps, ∃ o', it = Pending.endOfLife o' none := by
  induction xs generalizing m ps with
  | nil =>
    simp only [endHandles] at ok
    cases ok
    intro it hit
    simp at hit
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact endHandle_pending first it h
    · exact ih rest it h

theorem release_pending {walk : Owned → List ObjId} {m u : Machine P} {s : StrandId} {p : Place}
    {ps : List Pending} (ok : release walk m s p = .ok (u, ps)) :
    ∀ it ∈ ps, ∃ o', it = Pending.endOfLife o' none := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i w store _ _
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; intro it hit; simp at hit; done)
    | exact endHandles_pending ok

/-- The end of life of an object no close receives queues the release of its
root, ends in its own record and leaves the strands as they were. -/
theorem endOfLife_shape {m u : Machine P} {s : StrandId} {o : ObjId} {ps : List Pending}
    (rec : m.record = true) (ok : endOfLife m s o none = .ok (u, ps)) :
    ∃ (ob : Obj) (w : Owned → List ObjId), ps = [Pending.release ⟨ob.kind.root o, []⟩ w] ∧
      u.trace.toList = m.trace.toList ++ [⟨s, EvKind.endOfLife o false, m.originOf s, false⟩] ∧
      u.strands = m.strands := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  try simp only at ok
  split at ok <;> try contradiction
  rename_i walk _
  cases ok
  refine ⟨ob, walk, rfl, ?_, Machine.emit_strands _ _ _⟩
  have rec' : (m.setObj o { ob with live := false }).record = true := rec
  have tr := emit_trace rec' s [EvKind.endOfLife o false]
  exact tr

/-- The release of a root consumes it with the strand's own event first and
appends no other access. -/
theorem release_shape {walk : Owned → List ObjId} {m u : Machine P} {s : StrandId} {p : Place}
    {ps : List Pending} (rec : m.record = true) (ok : release walk m s p = .ok (u, ps)) :
    ∃ es : List Event, u.trace.toList = m.trace.toList ++
      (⟨s, EvKind.access ⟨.consume, p, false, false⟩, m.originOf s, false⟩ :: es) ∧
      ∀ e ∈ es, NonAcc e.kind := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i w store _ _
  have rec' : (({ m with store } : Machine P).emit s
      [EvKind.access { kind := .consume, place := p }]).record = true := by
    unfold Machine.emit
    split <;> simp [rec]
  have first := emit_trace (m := ({ m with store } : Machine P)) rec s
    [EvKind.access { kind := .consume, place := p }]
  have changed : Adds NonAcc
      (({ m with store } : Machine P).emit s [EvKind.access { kind := .consume, place := p }])
      (({ m with store } : Machine P).emit s [EvKind.access { kind := .consume, place := p }]) :=
    Adds.refl _
  have nonacc : ∀ k, NonAcc k → NonAcc k := fun _ h => h
  suffices tail : Adds NonAcc
      (({ m with store } : Machine P).emit s [EvKind.access { kind := .consume, place := p }]) u by
    obtain ⟨es, tr, each⟩ := tail
    refine ⟨es, ?_, each⟩
    rw [tr, first]
    simp
    all_goals rfl
  repeat' split at ok
  all_goals first
    | (cases ok; exact changed)
    | exact addsEndMany nonacc changed ok
    | (refine addsEndMany nonacc (Adds.emit changed ?_) ok
       intro k hk
       obtain rfl := List.mem_singleton.mp hk
       exact fun _ e => nomatch e)

/-! ## A row queues only plain steps -/

theorem plain_none {t t' : Strand P} (empty : t.pending = []) (same : t'.pending = t.pending) :
    ∀ it ∈ t'.pending, Plain it := by
  intro it h
  rw [same, empty] at h
  cases h

variable [Code C P] {c : C}

/-- A control that does not wait and ends no atomic statement, run by a strand
that owes nothing, leaves it owing only plain steps. -/
theorem controlQueue {env' : Env} {m u : Machine P} {t : Strand P} {f : Frame P}
    {fs : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (calm : ctl.waits = false) (notEnd : ∀ next, ctl ≠ .atomicEnd next)
    (empty : t.pending = []) (kept : ∀ t', m.strand? t.id = some t' → t'.pending = [])
    (step : applyControl env' m t f fs ctl accs eff = .next u e) :
    ∀ t', u.strand? t.id = some t' → ∀ it ∈ t'.pending, Plain it := by
  have viaSet : ∀ (M : Machine P) (st : Strand P), st.id = t.id → st.pending = [] →
      (∀ t', (M.setStrand st).strand? t.id = some t' → ∀ it ∈ t'.pending, Plain it) := by
    intro M st hid hp t' ht'
    have := strand?_setStrand hid ht'
    subst this
    intro it h
    rw [hp] at h
    cases h
  cases ctl with
  | goto next =>
    simp only [applyControl] at step
    cases step
    exact viaSet _ _ rfl empty
  | call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    exact viaSet _ _ rfl empty
  | ret results =>
    simp only [applyControl] at step
    split at step
    · cases step
    split at step
    · cases step
      intro t' ht'
      rw [strand?_emit] at ht'
      exact plain_none empty (by rw [kept t' ht', empty])
    cases fs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at step
      repeat' (split at step <;> try (rename_i hc; simp at hc; done))
      all_goals first
        | (cases step; done)
        | (cases step; exact viaSet _ _ rfl empty)
        | (cases step
           intro t' ht'
           have eq := strand?_setStrand rfl ht'
           subst eq
           intro it h
           simp at h
           rcases h with rfl | rfl <;> simp [Plain, OrdinaryRoot, discardedResultPlace, Place.binding])
    | cons g gs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at step
      repeat' (split at step <;> try (rename_i hc; simp at hc; done))
      all_goals first
        | (cases step; done)
        | (cases step; exact viaSet _ _ rfl empty)
  | tail entry args rel =>
    simp only [applyControl] at step
    split at step
    · cases step
    split at step
    · cases step
    · rename_i h1 h2
      cases step
      intro t' ht'
      have eq := strand?_setStrand rfl ht'
      subst eq
      intro it h
      simp only [empty, List.nil_append] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨⟨q, wq⟩, hq, rfl⟩ := List.mem_map.mp h
        simp only [Bool.not_eq_true, Bool.not_eq_false'] at h2
        exact admitted_ordinary (List.all_eq_true.mp h2 _ hq)
      · obtain rfl := List.mem_singleton.mp h
        trivial
  | start => simp [Control.waits] at calm
  | join => simp [Control.waits] at calm
  | joinOne => simp [Control.waits] at calm
  | overlap entries cells next =>
    simp only [applyControl] at step
    split at step
    · cases step
      exact viaSet _ _ rfl empty
    · cases step
      exact viaSet _ _ rfl empty
  | create kind walk value dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    exact viaSet _ _ rfl empty
  | share obj dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    exact viaSet _ _ rfl empty
  | close => simp [Control.waits] at calm
  | scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i h2
    cases step
    intro t' ht'
    have eq := strand?_setStrand rfl ht'
    subst eq
    intro it h
    simp only [empty, List.nil_append] at h
    obtain ⟨⟨q, wq⟩, hq, rfl⟩ := List.mem_map.mp h
    exact admitted_ordinary (List.all_eq_true.mp h2 _ hq)
  | atomicBegin => simp [Control.waits] at calm
  | atomicEnd next => exact (notEnd next rfl).elim
  | host fn args waits dest writes next =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step; exact viaSet _ _ rfl empty)
  | input dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    exact viaSet _ _ rfl empty
  | endExecution => simp [Control.waits] at calm


/-! ## A step keeps the shape of the queue -/

/-- Every release in a queue is of an ordinary root. -/
def Tail (qs : List Pending) : Prop :=
  ∀ it ∈ qs, ∀ p w, it = Pending.release p w → OrdinaryRoot p.root

/-- No end of life in a queue owes its state to a close. -/
def NoRecvQ (qs : List Pending) : Prop :=
  ∀ o r, Pending.endOfLife o (some r) ∉ qs

theorem Shape.of_tail {x : Machine P} {t : Strand P} (h : Tail t.pending)
    (hn : NoRecvQ t.pending) : Shape x t := by
  refine ⟨hn, fun it hit => h it (List.mem_of_mem_drop hit), ?_⟩
  intro p w rest e hord
  exact absurd (h _ (by rw [e]; exact List.mem_cons_self) p w rfl) hord

theorem Shape.rest {x : Machine P} {t : Strand P} (sh : Shape x t) {q : Pending} {rest : List Pending}
    (hp : t.pending = q :: rest) : Tail rest ∧ NoRecvQ rest := by
  refine ⟨?_, ?_⟩
  · intro it hit p w e
    exact sh.later it (by rw [hp]; simpa using hit) p w e
  · intro o r hm
    exact sh.noRecv o r (by rw [hp]; exact List.mem_cons_of_mem _ hm)

theorem tail_append {qs rs : List Pending} (hq : ∀ it ∈ qs, ∃ o', it = Pending.endOfLife o' none)
    (hr : Tail rs) (hn : NoRecvQ rs) : Tail (qs ++ rs) ∧ NoRecvQ (qs ++ rs) := by
  refine ⟨?_, ?_⟩
  · intro it hit p w e
    rcases List.mem_append.mp hit with h | h
    · obtain ⟨o', e'⟩ := hq it h
      rw [e'] at e
      cases e
    · exact hr it h p w e
  · intro o r hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨o', e'⟩ := hq _ h
      cases e'
    · exact hn o r h

/-- A step of a member run alone keeps the shape of its queue. -/
theorem shape_step {env env' : Env} {x x' : Machine P} {s : StrandId} (rec : x.record = true)
    (rows : SoloRow c env x s) (mode : ∀ t, x.strand? s = some t → t.mode = .run)
    (sh : ∀ t, x.strand? s = some t → Shape x t) (step : stepBy c env' x s = some x') :
    ∀ t', x'.strand? s = some t' → Shape x' t' := by
  obtain ⟨t, u, e, found, _, _, _, rfl, branch⟩ := stepSplit (c := c) mode step
  have shx := sh t found
  have tid : t.id = s := StepWalk.found_id found
  rcases branch with ⟨p, rest, hp, raw⟩ | ⟨hp, raw⟩
  · obtain ⟨restTail, restNo⟩ := shx.rest hp
    cases p with
    | release q w =>
      simp only [pendingStep] at raw
      split at raw <;> try contradiction
      rename_i m' qs run
      cases raw
      intro t' ht'
      have eq := strand?_setStrand (by rw [← tid]) ht'
      subst eq
      obtain ⟨hT, hN⟩ := tail_append (release_pending run) restTail restNo
      exact Shape.of_tail hT hN
    | endOfLife o r =>
      cases r with
      | some r' =>
        exact absurd (by rw [hp]; exact List.mem_cons_self) (shx.noRecv o r')
      | none =>
        simp only [pendingStep] at raw
        split at raw <;> try contradiction
        rename_i m' qs run
        cases raw
        obtain ⟨ob, wk, hqs, htr, _⟩ := endOfLife_shape rec run
        subst hqs
        intro t' ht'
        have eq := strand?_setStrand (by rw [← tid]) ht'
        subst eq
        refine ⟨?_, ?_, ?_⟩
        · intro o' r' hm
          rcases List.mem_append.mp hm with h | h
          · simp at h
          · exact restNo o' r' h
        · intro it hit p' w' e'
          have hit' : it ∈ rest := by simpa using hit
          exact restTail it hit' p' w' e'
        · intro p' w' rest' hhead hord
          change Pending.release ⟨ob.kind.root o, []⟩ wk :: rest =
            Pending.release p' w' :: rest' at hhead
          obtain ⟨hpl, _⟩ := List.cons.inj hhead
          obtain ⟨hpl, _⟩ := Pending.release.inj hpl
          subst hpl
          have org : x.originOf t.id = t.origin := by
            simp [Machine.originOf, found, tid]
          rw [org] at htr
          have lastE := lastOf_endOfLife (s := t.id) htr
          cases hk : ob.kind with
          | shared => simp [hk, ObjKind.root, OrdinaryRoot] at hord
          | frozen =>
            refine ⟨o, Or.inl (by simp [ObjKind.root]), ?_⟩
            exact (lastOf_set _).trans lastE
          | word =>
            refine ⟨o, Or.inr (by simp [ObjKind.root]), ?_⟩
            exact (lastOf_set _).trans lastE
    | drop act =>
      simp only [pendingStep] at raw
      split at raw
      · cases raw
      · cases raw
        intro t' ht'
        have eq := strand?_setStrand (by rw [← tid]) ht'
        subst eq
        exact Shape.of_tail restTail restNo
  · obtain ⟨f, fs, store, evs, ctl, frames, row, control⟩ := rowSplit (c := c) raw
    obtain ⟨calm, _, _, notEnd⟩ := rows t f fs store evs ctl found (mode t found) hp frames row
    have kept : ∀ t', (x.afterRow t.id store evs).strand? t.id = some t' → t'.pending = [] := by
      intro t' ht'
      rw [afterRow_strand?, tid, found] at ht'
      cases ht'
      exact hp
    have plain := controlQueue calm notEnd (t := { t with steps := t.steps + 1 }) hp kept control
    intro t' ht'
    have ht'' : u.strand? t.id = some t' := by
      rw [tid]
      exact ht'
    refine Shape.of_tail ?_ ?_
    · intro it hit p w e'
      have := plain t' ht'' it hit
      rw [e'] at this
      exact this
    · intro o r hm
      exact plain t' ht'' _ hm

end ChildEvents
end Kernel
