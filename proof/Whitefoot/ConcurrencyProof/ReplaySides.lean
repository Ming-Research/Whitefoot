import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.MemberOtherSteps
import Whitefoot.ConcurrencyProof.JoinAvailable
import Whitefoot.ConcurrencyProof.MemberPlaceSources
import Whitefoot.ConcurrencyProof.MemberLineage

/-! # The two runs a replay of one child pairs (#1167)

The replay of a completed child on its starter's stack (`MemberJoinReplay`)
pairs two runs: the starter's run alone on its own stack, and the child's run
alone from its varied copies. The access proof (`MemberReplayAccess`) and the
cleanup proof (`MemberReplayCleanup`) read the same facts of both, which this
file gives once.

* The starter's side. A member's run alone from its actual launch keeps the
  facts of `MemberFacts` at every machine (`soloFacts`). The starter's run
  from its birth to a machine of the replay joins the pause, the in-order
  launch, the earlier siblings and the replay's own segment
  (`starterPath`), so the starter's next row there is defined and runs rows
  (`starterStep`, from `Launch.soloStep` and `PlaceSource.soloRunning`).
* The child's side. `ObligationsSound` speaks of the child's run from its
  actual copies only. Every event of that run after the launch is no close,
  a word it reads or claims was born in its subtree, and a frozen value it
  reads lives where it is read (`actualEvents`): a step of the run is a row
  of the child's, whose control does not wait, or a step the child owes
  (`stepKinds`). `MemberSite.Contributions` pairs each machine of the run from
  varied copies with one of the actual run of the same trace and objects
  (`paired`), which carries those facts to the varied run (`variedEvents`,
  `variedReadLive`). An object a strand other than the child holds stays
  live along both runs (`heldLive`, `variedHeldLive`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ReplaySides

variable {C P Q : Type}

/-! ## The events a step appends -/

/-- An event no row's access need account for: neither a close nor a read
or a claim. -/
def quiet : EvKind → Bool
  | .close _ => false
  | .access a => a.kind != .read && !a.claim
  | _ => true

/-- The kinds `quiet` admits. -/
abbrev Calm (k : EvKind) : Prop := quiet k = true

/-- The events `n` appends to the trace of `m`, each of a kind `R` admits. -/
def Adds (R : EvKind → Prop) (m n : Machine P) : Prop :=
  ∃ es : List Event, n.trace.toList = m.trace.toList ++ es ∧ ∀ e ∈ es, R e.kind

theorem quiet_access {a : Access} (q : quiet (.access a) = true) :
    a.kind ≠ .read ∧ a.shared = false := by
  have hk : a.kind ≠ .read := by
    intro h
    simp [quiet, h] at q
  have hc : a.claim = false := by
    cases h : a.claim
    · rfl
    · simp [quiet, h] at q
  refine ⟨hk, ?_⟩
  unfold Access.shared
  split
  · simp [hk, hc]
  · rfl

/-- An event that is neither an access nor a close. -/
structure Still (k : EvKind) : Prop where
  access : ∀ a, k ≠ .access a
  close : ∀ o, k ≠ .close o

theorem Still.calm {k : EvKind} (h : Still k) : Calm k := by
  cases k <;> first
    | rfl
    | exact absurd rfl (h.access _)
    | exact absurd rfl (h.close _)

theorem still_one {k k' : EvKind} (hk : k' ∈ [k]) (h : Still k) : Still k' := by
  obtain rfl := List.mem_singleton.mp hk
  exact h

/-- The events of a write are its access and, for a reference, its binding. -/
theorem ofWrite_kinds {a : Access} {p : Place} {v : Held} :
    ∀ k ∈ EvKind.ofWrite a p v, k = EvKind.access a ∨ ∃ r ts b, k = EvKind.refBind r ts b := by
  intro k hk
  unfold EvKind.ofWrite at hk
  obtain ⟨re, hre, rfl⟩ := List.mem_map.mp hk
  unfold RowEvent.ofWrite at hre
  split at hre
  · rcases List.mem_cons.mp hre with rfl | hre
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp hre
      exact .inr ⟨_, _, _, rfl⟩
  · obtain rfl := List.mem_singleton.mp hre
    exact .inl rfl

theorem bindEvents_still (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, Still k := by
  intro k hk
  unfold bindEvents at hk
  obtain ⟨⟨name, v⟩, _, h⟩ := List.mem_filterMap.mp hk
  cases ht : v.targets with
  | none => simp [ht] at h
  | some ts =>
    simp [ht] at h
    subst h
    exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

theorem activationEnd_still (x : Machine P) (act : ActId) :
    ∀ k ∈ activationEnd x act, Still k := by
  intro k hk
  obtain ⟨roots, rfl⟩ := activationEnd_scope hk
  exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

namespace Adds

variable {R S : EvKind → Prop} {m n u : Machine P}

theorem refl (m : Machine P) : Adds R m m := ⟨[], by simp, by simp⟩

theorem same (h : Adds R m n) (tr : u.trace = n.trace) : Adds R m u := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, by rw [tr, eq], each⟩

theorem trans (h : Adds R m n) (g : Adds R n u) : Adds R m u := by
  obtain ⟨es, eq, each⟩ := h
  obtain ⟨fs, eq', each'⟩ := g
  refine ⟨es ++ fs, by rw [eq', eq, List.append_assoc], ?_⟩
  intro e he
  rcases List.mem_append.mp he with old | new
  · exact each e old
  · exact each' e new

theorem mono (h : Adds R m n) (sub : ∀ k, R k → S k) : Adds S m n := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, eq, fun e he => sub _ (each e he)⟩

theorem emit (h : Adds R m n) {s : StrandId} {ks : List EvKind} (hk : ∀ k ∈ ks, R k) :
    Adds R m (n.emit s ks) := by
  obtain ⟨es, eq, each⟩ := h
  unfold Machine.emit
  split
  · refine ⟨es ++ ks.map (fun k => ({ strand := s, kind := k, origin := n.originOf s } : Event)),
      ?_, ?_⟩
    · simp [eq]
    · intro e he
      rcases List.mem_append.mp he with old | new
      · exact each e old
      · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp new
        exact hk k hk'
  · exact ⟨es, by simp [eq], each⟩

theorem set (h : Adds R m n) (st : Strand P) : Adds R m (n.setStrand st) := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, eq, each⟩

theorem counts (h : Adds R m n) (o : StrandId) (k : Counts) : Adds R m (n.setCounts o k) := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, eq, each⟩

theorem store (h : Adds R m n) (t : Store) : Adds R m { n with store := t } := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, eq, each⟩

theorem obj (h : Adds R m n) (x : ObjId) (ob : Obj) : Adds R m (n.setObj x ob) := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, eq, each⟩

theorem dropOne (h : Adds R m n) (act : ActId) : Adds R m (n.dropActivation act) := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, eq, each⟩

theorem finish (h : Adds R m n) (v : Held) : Adds R m { n with ended := some v } := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, eq, each⟩

/-- A last return adds at most the scope end of the activation it ends. -/
theorem lastReturn (h : Adds R m n) (still : ∀ k, Still k → R k) (s : StrandId) (act : ActId) :
    Adds R m (n.lastReturn s act) := by
  rcases Machine.lastReturn_cases n s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact (h.emit fun k hk => still k (activationEnd_still _ _ k hk)).dropOne _

theorem claims (h : Adds R m n) (xs : List Access) : Adds R m (n.noteClaims xs) := by
  induction xs generalizing n with
  | nil => exact h
  | cons a xs ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> try exact h
    split <;> first | exact h | exact h.obj _ _

variable {s : StrandId} {hs : List ObjId} {p : Place} {v : Held} {x : ObjId}
  {ps : List Pending}

/-- A lifecycle write appends its access, admitted by its root. -/
theorem write (h : Adds R m n) (ok : lifecycleWrite n s hs p v = .ok u)
    (still : ∀ k, Still k → R k)
    (acc : ({ kind := .write, place := p } : Access).admitted hs = true →
      R (.access { kind := .write, place := p })) : Adds R m u := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i _ hd _
  cases ok
  simp only [Access.defined, Bool.and_eq_true] at hd
  refine (h.store _).emit fun k hk => ?_
  rcases ofWrite_kinds k hk with rfl | ⟨r, ts, b, rfl⟩
  · exact acc hd.2
  · exact still _ ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

theorem writes {pairs : List (Place × Held)} (h : Adds R m n)
    (ok : writePairs n s hs pairs = .ok u) (still : ∀ k, Still k → R k)
    (acc : ∀ pr ∈ pairs, ({ kind := .write, place := pr.1 } : Access).admitted hs = true →
      R (.access { kind := .write, place := pr.1 })) : Adds R m u := by
  induction pairs generalizing n with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact h
  | cons pair rest ih =>
    obtain ⟨q, w⟩ := pair
    simp only [writePairs] at ok
    split at ok
    · rename_i y hy
      exact ih (h.write hy still (acc _ List.mem_cons_self)) ok
        (fun pr hpr => acc pr (List.mem_cons_of_mem _ hpr))
    · cases ok

/-- A creation writes the root of the object it creates, then its handle. -/
theorem creation {k : ObjKind} {walk : Owned → List ObjId} {val : Owned} (h : Adds R m n)
    (ok : create n s hs x k walk val p = .ok u) (still : ∀ k, Still k → R k)
    (made : R (.access { kind := .write, place := ⟨k.root x, []⟩ }))
    (acc : ({ kind := .write, place := p } : Access).admitted hs = true →
      R (.access { kind := .write, place := p })) : Adds R m u := by
  unfold create at ok
  refine Adds.write (Adds.emit (Adds.same h ?_) ?_) ok still acc
  · rfl
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact still _ ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
    · exact made

theorem shared (h : Adds R m n) (ok : share n s hs x p = .ok u) (still : ∀ k, Still k → R k)
    (acc : ({ kind := .write, place := p } : Access).admitted hs = true →
      R (.access { kind := .write, place := p })) : Adds R m u := by
  unfold share at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  refine Adds.write (Adds.emit (h.obj _ _) ?_) ok still acc
  intro e he
  exact still e (still_one he ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩)

theorem endOne {dest : Option Place} (h : Adds Calm m n)
    (ok : endHandle n s x dest = .ok (u, ps)) : Adds Calm m u := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       refine Adds.emit (h.obj _ _) ?_
       intro e he
       obtain rfl := List.mem_singleton.mp he
       rfl)

theorem endMany {xs : List ObjId} (h : Adds Calm m n)
    (ok : endHandles n s xs = .ok (u, ps)) : Adds Calm m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    exact ih (h.endOne first) rest

theorem released {walk : Owned → List ObjId} (h : Adds Calm m n)
    (ok : release walk n s p = .ok (u, ps)) : Adds Calm m u := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i w store _ _
  have changed : Adds Calm m
      (({ n with store } : Machine P).emit s [.access { kind := .consume, place := p }]) := by
    refine (h.store _).emit ?_
    intro e he
    obtain rfl := List.mem_singleton.mp he
    rfl
  repeat' split at ok
  all_goals first
    | (cases ok; exact changed)
    | exact changed.endMany ok
    | (refine Adds.endMany (Adds.emit changed ?_) ok
       intro e he
       obtain rfl := List.mem_singleton.mp he
       rfl)

theorem life {dest : Option Place} (h : Adds Calm m n)
    (ok : endOfLife n s x dest = .ok (u, ps)) : Adds Calm m u := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  have event : Adds Calm m ((n.setObj x { ob with live := false }).emit s [.endOfLife x dest.isSome]) := by
    refine (h.obj _ _).emit ?_
    intro e he
    obtain rfl := List.mem_singleton.mp he
    rfl
  cases dest <;> simp only at ok
  · split at ok <;> try contradiction
    cases ok
    exact event
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    refine (event.store _).emit ?_
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

theorem launch {y o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    {entries : List (P × List (String × Held))} {i : Nat} (h : Adds R m n)
    (still : ∀ k, Still k → R k) :
    Adds R m (startMembers n y o site cells r i entries).1 := by
  induction entries generalizing n i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers_cons]
    apply ih
    unfold startNext
    refine Adds.emit (Adds.same h ?_) ?_
    · rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact still _ ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
      · exact still _ (bindEvents_still _ _ k hk)

end Adds

section Steps

variable {env' : Env} {m u : Machine P} {t : Strand P} {f : Frame P} {fs : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

/-- The accesses a control appends that does not wait and ends no atomic
statement, run at `m` by the strand record `st` in frame `f`: writes, none
of them a claim. -/
inductive ControlAccess (m : Machine P) (st : Strand P) (f : Frame P) : Access → Prop
  /-- A place the strand's reach redirects, admitted under its writes. -/
  | reached (q : Place)
      (adm : ({ kind := .write, place := st.reached q } : Access).admitted st.writes = true) :
      ControlAccess m st f { kind := .write, place := st.reached q }
  /-- The root of the object a creation makes. -/
  | created (kind : ObjKind) :
      ControlAccess m st f
        { kind := .write, place := ⟨kind.root (f.origin, (m.counts f.origin).creations), []⟩ }
  /-- The result a context's last return discards; a member's is refused. -/
  | discarded (alone : st.member = false)
      (adm : ({ kind := .write, place := discardedResultPlace f.act } : Access).admitted
        st.writes = true) :
      ControlAccess m st f { kind := .write, place := discardedResultPlace f.act }

/-- An event such a control appends. -/
def ControlKind (m : Machine P) (st : Strand P) (f : Frame P) (k : EvKind) : Prop :=
  Still k ∨ ∃ a, k = .access a ∧ ControlAccess m st f a

theorem ControlKind.calm {k : EvKind} (h : ControlKind m t f k) : Calm k := by
  rcases h with still | ⟨a, rfl, acc⟩
  · exact still.calm
  · cases acc <;> rfl

theorem reachedKind (q : Place)
    (adm : ({ kind := .write, place := t.reached q } : Access).admitted t.writes = true) :
    ControlKind m t f (.access { kind := .write, place := t.reached q }) :=
  .inr ⟨_, rfl, .reached q adm⟩

theorem reachedPairs {ds : List Place} {vs : List Held} : ∀ pr ∈ (ds.map t.reached).zip vs,
    ({ kind := .write, place := pr.1 } : Access).admitted t.writes = true →
      ControlKind m t f (.access { kind := .write, place := pr.1 }) := by
  intro pr h adm
  obtain ⟨d, _, hd⟩ := List.mem_map.mp (List.of_mem_zip h).1
  rw [← hd] at adm ⊢
  exact reachedKind d adm

/-- What a return appends: the end of the execution, the scope end of its
activation and the writes of its results. -/
theorem returnEvents {results : List Owned}
    (step : applyControl env' m t f fs (.ret results) accs eff = .next u e) :
    Adds (ControlKind m t f) m u := by
  have h := Adds.refl (R := ControlKind m t f) m
  have still : ∀ k, Still k → ControlKind m t f k := fun _ => Or.inl
  simp only [applyControl] at step
  split at step
  · cases step
  split at step
  · cases step
    refine Adds.emit (h.finish _) fun k hk => ?_
    exact still k (still_one hk ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩)
  cases fs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step; exact h.set _)
      | (cases step; exact (h.lastReturn still _ _).set _)
      | (rename_i written
         cases step
         refine Adds.set (h.write written still fun adm => .inr ⟨_, rfl, .discarded ?_ adm⟩) _
         simpa using ‹¬ t.member = true›)
  | cons g gs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step
         exact (((h.emit fun k hk => still k (activationEnd_still _ _ k hk)).dropOne _).writes ‹_›
           still (by
             first
               | exact reachedPairs
               | exact fun _ h => by cases h
               | (intro pr hpr
                  split at hpr
                  · exact reachedPairs pr hpr
                  · cases hpr))).set _)

/-- What a control appends that does not wait and ends no atomic statement.
Each fact about the events of such a control reads this one case split
(`Adds.mono`); `ChildEvents.controlOwes` (`ChildQueue.lean`) is its companion
for the steps the control queues. -/
theorem controlEvents {ctl : Control P} (calm : ctl.waits = false)
    (notEnd : ∀ next, ctl ≠ .atomicEnd next)
    (step : applyControl env' m t f fs ctl accs eff = .next u e) :
    Adds (ControlKind m t f) m u := by
  have h := Adds.refl (R := ControlKind m t f) m
  have still : ∀ k, Still k → ControlKind m t f k := fun _ => Or.inl
  have binds : ∀ act args, ∀ k ∈ bindEvents act args, ControlKind m t f k :=
    fun act args k hk => still k (bindEvents_still act args k hk)
  cases ctl with
  | goto next =>
    simp only [applyControl] at step
    cases step
    exact h.set _
  | call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    exact (((h.store _).emit (binds _ _)).counts _ _).set _
  | ret results => exact returnEvents step
  | tail entry args rel =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step; exact (((h.store _).emit (binds _ _)).counts _ _).set _)
  | start => simp [Control.waits] at calm
  | join => simp [Control.waits] at calm
  | joinOne => simp [Control.waits] at calm
  | overlap entries cells next =>
    simp only [applyControl] at step
    split at step
    · cases step
      exact ((h.counts _ _).launch still).set _
    · cases step
      refine Adds.set (Adds.emit ?_ ?_) _
      · refine Adds.same h ?_
        exact (Launch.inOrderTrace _ _ _ _ _).trans rfl
      · intro k hk
        obtain ⟨⟨g, entry, args⟩, _, hk'⟩ := List.mem_flatMap.mp hk
        exact binds _ _ k hk'
  | create kind walk value dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w created
    cases step
    exact ((h.creation created still (.inr ⟨_, rfl, .created kind⟩)
      (reachedKind dest)).counts _ _).set _
  | share obj dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w shared
    cases step
    exact (h.shared shared still (reachedKind dest)).set _
  | close => simp [Control.waits] at calm
  | scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    apply Adds.set
    split
    · exact h
    · refine h.emit fun k hk => ?_
      exact still k (still_one hk ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩)
  | atomicBegin => simp [Control.waits] at calm
  | atomicEnd next => exact (notEnd next rfl).elim
  | host fn args waits dest writes next =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step
         refine Adds.set (Adds.emit (Adds.counts h _ _) fun k hk => ?_) _
         exact still k (still_one hk ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩))
      | (cases step
         refine Adds.set (Adds.write (Adds.writes
           (Adds.emit (Adds.counts h _ _) fun k hk => ?_)
           ‹_› still (by exact reachedPairs)) ‹_› still (by exact reachedKind dest)) _
         exact still k (still_one hk ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩))
  | input dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w written
    cases step
    exact ((h.write written still (reachedKind dest)).counts _ _).set _
  | endExecution => simp [Control.waits] at calm

/-- A control that does not wait and ends no atomic statement appends only
quiet events. -/
theorem controlAdds {ctl : Control P} (calm : ctl.waits = false)
    (notEnd : ∀ next, ctl ≠ .atomicEnd next)
    (step : applyControl env' m t f fs ctl accs eff = .next u e) : Adds Calm m u :=
  (controlEvents calm notEnd step).mono fun _ k => ControlKind.calm k

/-- A step a strand owes appends only quiet events. -/
theorem pendingAdds {owed : Pending} (step : pendingStep m t owed = .next u e) : Adds Calm m u := by
  have h := Adds.refl (R := Calm) m
  cases owed <;> simp only [pendingStep] at step <;> split at step <;> try contradiction
  · rename_i w qs run
    cases step
    exact (h.released run).set _
  · rename_i w qs run
    cases step
    exact (h.life run).set _
  · cases step
    exact ((h.emit fun k hk => (activationEnd_still _ _ k hk).calm).dropOne _).set _

end Steps

variable [Code C P] {c : C}

/-- A kind of event a step of strand `t` from `x` makes: quiet, or an access
of the row `t` runs at `x`. -/
abbrev Made (c : C) (x : Machine P) (t : Strand P) (k : EvKind) : Prop :=
  quiet k = true ∨ ∃ a f fs store evs ctl, t.pending = [] ∧ t.frames = f :: fs ∧
    execRow t.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl ∧
    k = .access a ∧ a ∈ RowEvent.accesses evs

/-- A step of a strand that runs rows, at a machine where its rows have
`SoloRow`, appends a row's accesses and quiet events: its control does not
wait and ends no atomic statement, and a step it owes is quiet. -/
theorem stepKinds {env env' : Env} {x x' : Machine P} {s : StrandId}
    (mode : ∀ t, x.strand? s = some t → t.mode = .run) (rows : SoloRow c env x s)
    (step : stepBy c env' x s = some x') :
    ∃ t, x.strand? s = some t ∧ Adds (Made c x t) x x' := by
  obtain ⟨u, eff, raw⟩ := stepBy_next step
  have eq : x' = commit u eff := by
    simp only [stepBy, raw] at step
    split at step
    · exact (Option.some.inj step).symm
    · contradiction
  subst eq
  obtain ⟨live, ⟨t, found, active⟩, room⟩ := stepStrand_next_shape raw
  refine ⟨t, found, ?_⟩
  suffices made : Adds (Made c x t) x u by
    obtain ⟨es, tr, each⟩ := made
    exact ⟨es, tr, each⟩
  have calmMade : ∀ {a d : Machine P}, Adds Calm a d → Adds (Made c x t) a d :=
    fun h => h.mono fun _ q => .inl q
  cases hp : t.pending with
  | cons p rest =>
    rw [stepStrand_pending live found active room hp] at raw
    exact calmMade (pendingAdds raw)
  | nil =>
    have run := mode t found
    rw [stepStrand_row live found active room hp run] at raw
    cases frames : t.frames with
    | nil => simp [rowStep, frames] at raw
    | cons f fs =>
      cases row : execRow t.reach (Code.rowAt c f.point f.act) x.store [] with
      | stuck why =>
        have stuck : rowStep c env' x { t with steps := t.steps + 1 } = .stop (.stuck why) := by
          simp only [rowStep, frames, Strand.reach] at row ⊢
          rw [row]
        rw [stuck] at raw
        cases raw
      | ok store evs ctl =>
        have eqn : rowStep c env' x { t with steps := t.steps + 1 } =
            applyControl env' (x.afterRow t.id store evs) { t with steps := t.steps + 1 } f fs ctl
              (RowEvent.accesses evs)
              (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
          simp only [rowStep, frames, Strand.reach] at row ⊢
          rw [row] <;> rfl
        rw [eqn] at raw
        obtain ⟨calm, _, _, notEnd⟩ := rows t f fs store evs ctl found run hp frames row
        have first : Adds (Made c x t) x (x.afterRow t.id store evs) := by
          unfold Machine.afterRow
          refine Adds.claims (Adds.emit (Adds.store (Adds.refl x) store) ?_) _
          intro k hk
          obtain ⟨re, hre, rfl⟩ := List.mem_map.mp hk
          cases re with
          | access a w =>
            exact .inr ⟨a, f, fs, store, evs, ctl, hp, frames, row, rfl,
              List.mem_filterMap.mpr ⟨_, hre, rfl⟩⟩
          | refBind r ts base => exact .inl rfl
        exact first.trans (calmMade (controlAdds calm notEnd raw))

/-! ## A member's run alone -/

/-- An index `i` of the trace of `n`, which appends `es` to the trace of `m`:
an event of `m`'s trace, or one of `es`. -/
theorem traceAt {m n : Machine P} {es : List Event} (tr : n.trace.toList = m.trace.toList ++ es)
    {i : Nat} {e : Event} (found : n.trace[i]? = some e) :
    (i < m.trace.size ∧ m.trace[i]? = some e) ∨ (m.trace.size ≤ i ∧ e ∈ es) := by
  rw [← Array.getElem?_toList, tr] at found
  have len : m.trace.toList.length = m.trace.size := by simp
  by_cases lt : i < m.trace.size
  · have below : i < m.trace.toList.length := by omega
    rw [List.getElem?_append_left below, Array.getElem?_toList] at found
    exact .inl ⟨lt, found⟩
  · have above : m.trace.toList.length ≤ i := by omega
    rw [List.getElem?_append_right above] at found
    exact .inr ⟨by omega, List.mem_of_getElem? found⟩

/-- Two runs of one strand alone from one machine: one extends the other,
since a strand's step is a function of the machine. -/
theorem soloComparable {env' : Env} {s : StrandId} {a d w : Machine P}
    (hd : StepsAlone c env' s (fun _ => True) a d) (hw : StepsAlone c env' s (fun _ => True) a w) :
    StepsAlone c env' s (fun _ => True) d w ∨ StepsAlone c env' s (fun _ => True) w d := by
  induction hd generalizing w with
  | refl => exact .inl hw
  | step x y z _ first rest ih =>
    cases hw with
    | refl => exact .inr (.step _ _ _ trivial first rest)
    | step _ y' _ _ second more =>
      obtain rfl := Option.some.inj (first.symm.trans second)
      exact ih more

/-- The trace only grows along a strand's steps alone. -/
theorem grows {env' : Env} {s : StrandId} {inside : Machine P → Prop} {a d : Machine P}
    (path : StepsAlone c env' s inside a d) (inv : FrameStep.Inv a) :
    a.trace.toList <+: d.trace.toList := by
  revert inv
  induction path with
  | refl => exact fun _ => List.prefix_refl _
  | step x y w _ move _ ih =>
    intro inv
    have rel := FrameStep.stepAt_rel (src := .strand s) inv move
    exact rel.trace.trans (ih rel.now)

/-- An object whose life has not ended at the end of a path had not ended
it at the start: no object comes back to life. -/
theorem aliveBack {env' : Env} {a d : Machine P} {o : ObjId} (path : Reaches c env' a d)
    (inv : OtherStep.Inv a) (later : (d.obj? o).all Obj.live = true) :
    (a.obj? o).all Obj.live = true := by
  revert inv later
  induction path with
  | refl => exact fun _ later => later
  | step x y w src first _ ih =>
    intro inv later
    have rel := inv.step first
    exact rel.life.alive (ih rel.next later)

variable {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
  {env : Env} {m : Machine P}

/-- What a member's run alone from its actual launch keeps at each of its
machines `x`: the facts `MemberFacts` gives there and the invariants every
machine an execution reaches keeps. -/
structure SoloFacts (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (key : MemberKey) (x : Machine P) (y : StrandId) : Prop where
  nonroot : y ≠ []
  proved : J.obligations ((V key.origin key.site).member key.index) = .proved
  valid : Launch.Valid x
  live : x.ended = none
  defined : ∀ why, stepStrand c env.solo x y ≠ .stop (.stuck why)
  rows : SoloRow c env x y
  names : CopyNamesApart c x y
  cover : ∀ (i : Nat) (e : Event) (a : Access), x.trace[i]? = some e → y <+: e.origin →
    e.kind = .access a → x.objectReleaseAt i = false → EnclosingCover V den x y a
  handlesLive : StoredHandlesLive x
  counted : HandlesCountedIn x
  inv : OtherStep.Inv x
  frame : FrameStep.Inv x

/-- (a) A member's facts at every machine of its run alone from its actual
launch. -/
theorem soloFacts {y : StrandId} {key : MemberKey} {start x : Machine P}
    (facts : MemberFacts c env J V den T m) (birth : MemberStart c env m y key start)
    (live : m.ended = none) (solo : StepsAlone c env.solo y (fun _ => True) start x) :
    SoloFacts c env J V den key x y := by
  obtain ⟨nonroot, proved, valid, unended⟩ := Launch.fromBirth facts birth live solo
  obtain ⟨defined, rows, names, cover⟩ := facts.obligations y key start birth proved x solo
  obtain ⟨handlesLive, counted⟩ := facts.soloHandles y key start birth x solo
  obtain ⟨_, s, reached, step, _, _, _, _⟩ := birth
  have toStart : Reaches c env (Machine.start c) start :=
    Reaches.append reached (.step _ _ _ (.strand s) step (.refl _))
  have inv : OtherStep.Inv x :=
    OtherStep.Inv.path solo.reaches (OtherStep.Inv.path toStart (OtherStep.Inv.start c))
  have frame : FrameStep.Inv x :=
    FrameStep.inv_reaches solo.reaches (FrameStep.inv_reaches toStart (FrameStep.inv_start c))
  exact ⟨nonroot, proved, valid, unended, defined, rows, names, cover, handlesLive, counted, inv,
    frame⟩

/-- A direct child of a site on the path launches at the site's step. -/
theorem startOf {b : MemberSite P} {z : StrandId} {key : MemberKey} (occ : b.Occurs c env m)
    (starts : b.Starts z key) : MemberStart c env m z key b.start := by
  obtain ⟨reach, _, _, _, _, _, _, step, rest⟩ := occ
  exact ⟨b.before, b.starter.id, reach, step, rest, starts.2.2.2.2.2.1, starts.2.2.2.2.2.2,
    starts.2.2.1⟩

/-! ## The starter's side -/

section Given

variable {y : StrandId} {k : MemberKey} {st : Strand P} {b : MemberSite P}
  {ids : List StrandId} {n start after : Machine P} {z : StrandId} {varied : Store}
  {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-- (c) The starter's run alone from its own birth to a machine `w` of the
replay: the pause, the in-order launch, the earlier siblings and the
replay's segment. Its birth launches at the site `memberLineage` recovers. -/
theorem starterPath
    (g : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {w : Machine P}
    (given : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w) :
    b.starter.id = y ∧ MemberStart c env m y k start ∧
      StepsAlone c env.solo y (fun _ => True) start w ∧
      ∃ b' : MemberSite P, b'.Occurs c env m ∧ b'.start = start ∧ b'.Starts y k := by
  have same : b.starter.id = y := g.paused.id
  obtain ⟨before, s, reached, step, suffix, absent, mem, taken⟩ := g.paused.birth
  obtain ⟨_, _, _, _, _, _, _, launchStep, launchRest⟩ := g.ready.wait.launch
  have birth : MemberStart c env m y k start :=
    ⟨before, s, reached, step,
      Reaches.append suffix (.step _ _ _ (.strand b.starter.id) launchStep launchRest),
      absent, mem, taken⟩
  have early := ReplaySteps.loosen g.input.earlier
  have late := ReplaySteps.loosen given
  rw [same] at early late
  have hist := memberLineage C P Q c env J V den T m g.facts y k st start g.ready.member
    g.ready.taken g.ready.live g.ready.wait.current g.ready.running birth
  exact ⟨same, birth,
    (g.paused.alone.trans (.step _ _ _ trivial g.first (.refl _))).trans (early.trans late),
    hist.launch⟩

/-- (c) At a machine of the replay where the starter owes nothing, its next
step alone is its row's, defined, and each access of the row is a place it
needs. -/
theorem starterStep
    (g : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {w : Machine P}
    (given : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    {s : Strand P} {f : Frame P} {fs : List (Frame P)}
    (lookup : w.strand? y = some s) (active : s.completed = false) (empty : s.pending = [])
    (frames : s.frames = f :: fs) :
    ∃ store evs ctl after', Launch.Running c env.solo w s f fs store evs ctl ∧
      stepBy c env.solo w y = some after' ∧
      ∀ a ∈ RowEvent.accesses evs, MemberNeeds c env w y a.place := by
  obtain ⟨_, birth, path, b', occ, launched, starts⟩ := starterPath g given
  have here := soloFacts g.facts birth g.ready.live path
  subst launched
  have mode := PlaceSource.soloRunning occ starts
    (fun u hu => (soloFacts g.facts birth g.ready.live hu).rows) path s lookup
  exact Launch.soloStep here.valid here.live lookup active empty mode frames here.defined here.rows

/-- (d) The child's birth at the launch the starter waits at. -/
theorem childBirth
    (g : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ∃ key, MemberStart c env m z key b.start ∧ (z, key) ∉ b.before.members ∧ b.Starts z key := by
  obtain ⟨_, key, _, born, fresh, _⟩ := g.ready.wait.children z g.input.child
  have starts := JoinProtection.startsAt g.ready.wait born fresh
  exact ⟨key, startOf g.ready.wait.launch starts, fresh, starts⟩

end Given

/-! ## The child's side -/

section Child

variable {b : MemberSite P} {z : StrandId} {key : MemberKey}

theorem privateWord_prefix {x : Machine P} {y : StrandId} {r : Root}
    (h : x.privateWord y r = true) : ∃ o, r = .word o ∧ y <+: o.1 := by
  cases r with
  | word o =>
    refine ⟨o, rfl, ?_⟩
    simp only [Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem,
      Machine.handlesConfined] at h
    have info := List.all_eq_true.mp h.2 o h.1.2
    simp only [Bool.and_eq_true_iff, List.isPrefixOf_iff_prefix] at info
    exact info.1.1.1
  | _ => simp [Machine.privateWord] at h

theorem liveRoot_live {x : Machine P} {o : ObjId} {r : Root} (h : x.liveRoot o r = true) :
    ∃ ob, x.obj? o = some ob ∧ ob.live = true := by
  unfold Machine.liveRoot at h
  cases ho : x.obj? o with
  | none => rw [ho] at h; simp at h
  | some ob =>
    rw [ho] at h
    refine ⟨ob, rfl, ?_⟩
    simp only [Option.any, Bool.and_eq_true] at h
    exact h.1.2

/-- An access of a row with handle sources at a frozen root names a live
object. -/
theorem handleLive {x : Machine P} {t : Strand P} {f : Frame P} {accs : List Access}
    {words : List Place} (h : HandleSources x t f accs words) {a : Access} (mem : a ∈ accs)
    {o : ObjId} (root : a.place.root = .frozen o) : ∃ ob, x.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨prior, after, eq⟩ := List.append_of_mem mem
  have src := h.1 prior a after eq
  simp only [HandleSource, root] at src
  exact liveRoot_live src.2

/-- What an event of the child's run after its launch keeps. -/
structure ChildEvent (z : StrandId) (e : Event) : Prop where
  noClose : ∀ o, e.kind ≠ .close o
  words : ∀ a, e.kind = .access a → a.shared = true → ∃ o, a.place.root = .word o ∧ z <+: o.1

/-- A read of a frozen value at index `i` of the trace of `x`, a machine of
the child's run from `start`, was made by the step of a machine `xi` of the
run at which the object lives. -/
def ReadLive (c : C) (env : Env) (z : StrandId) (start x : Machine P) (i : Nat) (a : Access) : Prop :=
  ∀ o, a.kind = .read → a.place.root = .frozen o →
    ∃ xi xi', StepsAlone c env.solo z (fun _ => True) start xi ∧ stepBy c env.solo xi z = some xi' ∧
      StepsAlone c env.solo z (fun _ => True) xi' x ∧ xi.trace.size ≤ i ∧ i < xi'.trace.size ∧
      ∃ ob, xi.obj? o = some ob ∧ ob.live = true

/-- (f) The events of the child's run from its actual copies after its
launch: none is a close, a word it reads or claims was born in its subtree
(`SoloRow`'s private words), and a frozen value it reads lives at the step
that reads it (`RowSources`). -/
theorem actualEvents (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none) {x : Machine P}
    (path : StepsAlone c env.solo z (fun _ => True) b.start x) :
    ∀ i e, b.start.trace.size ≤ i → x.trace[i]? = some e →
      ChildEvent z e ∧ ∀ a, e.kind = .access a → ReadLive c env z b.start x i a := by
  have birth := startOf occ starts
  have rows : ∀ u, StepsAlone c env.solo z (fun _ => True) b.start u → SoloRow c env u z :=
    fun u hu => (soloFacts facts birth live hu).rows
  suffices keep : ∀ u w, StepsAlone c env.solo z (fun _ => True) u w →
      StepsAlone c env.solo z (fun _ => True) b.start u →
      (∀ i e, b.start.trace.size ≤ i → u.trace[i]? = some e →
        ChildEvent z e ∧ ∀ a, e.kind = .access a → ReadLive c env z b.start u i a) →
      ∀ i e, b.start.trace.size ≤ i → w.trace[i]? = some e →
        ChildEvent z e ∧ ∀ a, e.kind = .access a → ReadLive c env z b.start w i a by
    refine keep _ _ path (.refl _) ?_
    intro i e le found
    exact absurd (Array.getElem?_eq_some_iff.mp found).1 (by omega)
  intro u w steps
  induction steps with
  | refl => exact fun _ known => known
  | step a d w' _ move _ ih =>
    intro past known
    refine ih (past.trans (.step _ _ _ trivial move (.refl _))) ?_
    have here := soloFacts facts birth live past
    have running := PlaceSource.soloRunning occ starts rows past
    obtain ⟨t, found, es, trace, each⟩ := stepKinds running here.rows move
    intro i ev le seen
    rcases traceAt trace seen with ⟨_, old⟩ | ⟨ge, mem⟩
    · obtain ⟨event, reads⟩ := known i ev le old
      refine ⟨event, ?_⟩
      intro acc kind o rd root
      obtain ⟨xi, xi', p1, s1, p2, l1, l2, lv⟩ := reads acc kind o rd root
      exact ⟨xi, xi', p1, s1, p2.trans (.step _ _ _ trivial move (.refl _)), l1, l2, lv⟩
    · have made := each ev mem
      have size : i < d.trace.size := (Array.getElem?_eq_some_iff.mp seen).1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro o close
        rw [close] at made
        rcases made with q | ⟨_, _, _, _, _, _, _, _, _, kind, _⟩
        · simp [quiet] at q
        · cases kind
      · intro acc kind sh
        rw [kind] at made
        rcases made with q | ⟨acc', f, fs, store, evs, ctl, empty, frames, row, kind', mem'⟩
        · rw [(quiet_access q).2] at sh
          cases sh
        · cases kind'
          obtain ⟨_, _, words, _⟩ :=
            here.rows t f fs store evs ctl found (running t found) empty frames row
          exact privateWord_prefix (words _ mem' sh)
      · intro acc kind o rd root
        rw [kind] at made
        rcases made with q | ⟨acc', f, fs, store, evs, ctl, empty, frames, row, kind', mem'⟩
        · exact absurd rd (quiet_access q).1
        · cases kind'
          obtain ⟨_, src, _, _⟩ :=
            here.rows t f fs store evs ctl found (running t found) empty frames row
          exact ⟨a, d, past, move, .refl _, ge, size, handleLive src.2.2.1 mem' root⟩

/-- (g) `MemberSite.Contributions` pairs a machine of the child's run from
varied copies with one of its run from the actual copies, of the same child
record, trace, origins, objects and activations. -/
theorem paired (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) {s : Store} (legal : b.CopyStarts T z s) {u : Machine P}
    (run : StepsAlone c env.solo z (fun _ => True) { b.start with store := s } u) :
    ∃ u₀, StepsAlone c env.solo z (fun _ => True) b.start u₀ ∧
      u₀.strand? z = u.strand? z ∧ u₀.trace = u.trace ∧ u₀.origins = u.origins ∧
      u₀.objects = u.objects ∧ u₀.store.acts = u.store.acts ∧
      (∀ p : Place, (∀ a n, p.root = .binding a n → ¬ z <+: a.1) →
        u₀.store.get? p = u.store.get? p) ∧
      (∀ e ∈ u.trace.toList.drop b.start.trace.size, ∀ a, e.kind = .access a →
        ∀ i (cl : Cell), b.cells[i]? = some cl → cl.copyAccess b.starter.reach z i a.place = true) ∧
      (∀ x, u.strand? z = some x → x.completed = true →
        ∀ i cl, b.cells[i]? = some cl →
          let p := copyPlace (z, 0) i
          cl.family.Leaves (T cl.cell) (s.get? p) (b.start.store.get? p) (u.store.get? p)
            (u₀.store.get? p)) := by
  obtain ⟨_, actual, rel⟩ := (facts.sites b occ).2 z key starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
  obtain ⟨_, u₀, path, kept⟩ := rel s b.start.store legal actual u run
  exact ⟨u₀, path, kept⟩

/-- (g) The events of the child's run from varied copies after its launch
keep what those of the actual run keep. -/
theorem variedEvents (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none) {s : Store} (legal : b.CopyStarts T z s)
    {u : Machine P} (run : StepsAlone c env.solo z (fun _ => True) { b.start with store := s } u) :
    ∀ i e, b.start.trace.size ≤ i → u.trace[i]? = some e → ChildEvent z e := by
  intro i e le found
  obtain ⟨u₀, path, _, trace, _⟩ := paired facts occ starts legal run
  exact (actualEvents facts occ starts live path i e le (by rw [trace]; exact found)).1

/-- (g) A frozen value a step of the child's run from varied copies reads
has not ended its life at the machine the step is taken from: the actual
run's step that made the read lives at or after that machine's pair, and an
object does not come back to life. -/
theorem variedReadLive (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none) {s : Store} (legal : b.CopyStarts T z s)
    {u u' : Machine P} (run : StepsAlone c env.solo z (fun _ => True) { b.start with store := s } u)
    (step : stepBy c env.solo u z = some u') {i : Nat} {e : Event} {a : Access} {o : ObjId}
    (after : u.trace.size ≤ i) (found : u'.trace[i]? = some e) (kind : e.kind = .access a)
    (read : a.kind = .read) (root : a.place.root = .frozen o) :
    (u.obj? o).all Obj.live = true := by
  have birth := startOf occ starts
  obtain ⟨u₀, path₀, _, trace₀, _, objects₀, _⟩ := paired facts occ starts legal run
  obtain ⟨u₁, path₁, _, trace₁, _⟩ :=
    paired facts occ starts legal (run.trans (.step _ _ _ trivial step (.refl _)))
  have base : b.start.trace.size ≤ u₀.trace.size :=
    (grows path₀ (soloFacts facts birth live (.refl _)).frame).length_le
  rw [trace₀] at base
  obtain ⟨_, reads⟩ :=
    actualEvents facts occ starts live path₁ i e (by omega) (by rw [trace₁]; exact found)
  obtain ⟨xi, xi', p1, s1, _, _, l2, ob, hob, hl⟩ := reads a kind o read root
  have objs : u.obj? o = u₀.obj? o := by
    unfold Machine.obj?
    rw [objects₀]
  rw [objs]
  rcases soloComparable p1 path₀ with later | earlier
  · cases later with
    | refl =>
      rw [hob]
      exact hl
    | step _ d _ _ first more =>
      have next : xi' = d := Option.some.inj (s1.symm.trans first)
      rw [← next] at more
      have grown : xi'.trace.size ≤ u₀.trace.size :=
        (grows more (soloFacts facts birth live
          (p1.trans (.step _ _ _ trivial s1 (.refl _)))).frame).length_le
      rw [trace₀] at grown
      exfalso
      omega
  · refine aliveBack earlier.reaches (soloFacts facts birth live path₀).inv ?_
    rw [hob]
    exact hl

theorem heldCounted {x : Machine P} {holder : Strand P} {o : ObjId} (mem : holder ∈ x.strands)
    (holds : o ∈ holder.holding) : 0 < handlesHeld x o := by
  have pos : 0 < (x.strands.filter fun st => st.holding.contains o || st.mode.begun o).length := by
    apply List.length_pos_of_mem (a := holder)
    apply List.mem_filter.mpr
    refine ⟨mem, ?_⟩
    show (holder.holding.contains o || holder.mode.begun o) = true
    rw [List.contains_iff_mem.mpr holds]
    rfl
  unfold handlesHeld
  exact Nat.lt_of_lt_of_le pos (Nat.le_add_left _ _)

/-- (h) An object a strand other than the child holds at the launch, live
there, stays live along the child's run from its actual copies: the child's
steps keep that strand's record, so the object keeps a handle, and only an
object with no handle ends its life. -/
theorem heldLive (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none) {h : StrandId} {holder : Strand P}
    {o : ObjId} (found : b.start.strand? h = some holder) (other : h ≠ z)
    (holds : o ∈ holder.holding) (alive : ∃ ob, b.start.obj? o = some ob ∧ ob.live = true)
    {x : Machine P} (path : StepsAlone c env.solo z (fun _ => True) b.start x) :
    ∃ ob, x.obj? o = some ob ∧ ob.live = true := by
  have birth := startOf occ starts
  suffices keep : ∀ u w, StepsAlone c env.solo z (fun _ => True) u w →
      StepsAlone c env.solo z (fun _ => True) b.start u → u.strand? h = some holder →
      (∃ ob, u.obj? o = some ob ∧ ob.live = true) → ∃ ob, w.obj? o = some ob ∧ ob.live = true by
    exact keep _ _ path (.refl _) found alive
  intro u w steps
  induction steps with
  | refl => exact fun _ _ now => now
  | step a d w' _ move _ ih =>
    intro past lookup now
    have here := soloFacts facts birth live past
    have rel := FrameStep.stepAt_rel (src := .strand z) here.frame move
    have kept : d.strand? h = some holder := by
      refine Classical.byContradiction fun ne => ?_
      have gone := (rel.strands h other (by rw [lookup]; exact ne)).1
      rw [lookup] at gone
      cases gone
    obtain ⟨ob, hob, hl⟩ := now
    have counted := here.counted o ob hob hl
    have pos := heldCounted (List.mem_of_find?_eq_some lookup) holds
    have life := (here.inv.step (src := .strand z) move).life o
    rw [hob] at life
    refine ih (past.trans (.step _ _ _ trivial move (.refl _))) kept ?_
    cases hd : d.obj? o with
    | none =>
      rw [hd] at life
      exact False.elim life
    | some ob' =>
      rw [hd] at life
      refine ⟨ob', rfl, ?_⟩
      cases hl' : ob'.live with
      | true => rfl
      | false =>
        rcases life.2.2.2 hl' with dead | zero
        · rw [hl] at dead
          cases dead
        · exfalso
          omega

/-- (h) with (g): such an object lives along the child's run from varied
copies too, whose objects are those of its pair. -/
theorem variedHeldLive (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none) {h : StrandId} {holder : Strand P}
    {o : ObjId} (found : b.start.strand? h = some holder) (other : h ≠ z)
    (holds : o ∈ holder.holding) (alive : ∃ ob, b.start.obj? o = some ob ∧ ob.live = true)
    {s : Store} (legal : b.CopyStarts T z s) {u : Machine P}
    (run : StepsAlone c env.solo z (fun _ => True) { b.start with store := s } u) :
    ∃ ob, u.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨u₀, path₀, _, _, _, objects₀, _⟩ := paired facts occ starts legal run
  obtain ⟨ob, hob, hl⟩ := heldLive facts occ starts live found other holds alive path₀
  refine ⟨ob, ?_, hl⟩
  unfold Machine.obj? at hob ⊢
  rw [← objects₀]
  exact hob

end Child

/-- Binding the same arguments gives a root the same value on both sides
where it held the same. -/
theorem bindArgs_root {a b : Store} {act : ActId} {args : List (String × Held)} {r : Root}
    (same : a.root? r = b.root? r) : (bindArgs a act args).root? r = (bindArgs b act args).root? r := by
  suffices ∀ (args : List (String × Held)) (x y : Store), x.root? r = y.root? r →
      (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) x).root? r =
        (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) y).root? r from
    this args _ _ same
  intro args
  induction args with
  | nil => exact fun _ _ h => h
  | cons hd tl ih =>
    intro x y h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    by_cases e : r = .binding act hd.1
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e, h]

/-- The objects the child reaches through its starter's statement live along
its run from varied copies, whose objects are its actual run's. -/
theorem childHeld {y : StrandId} {k : MemberKey} {st : Strand P}
    {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
    {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}
    (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u)
    {t : Strand P} (look : u.strand? z = some t) (active : t.completed = false) :
    ∀ o ∈ t.reach.holding, ∃ ob, u.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨key, birth, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, strand₀, _, _, objects₀, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal begun
  intro o ho
  obtain ⟨ob, hob, hl⟩ := held C P Q c env J V den T m given.facts given.ready.live z key b.start birth
    u₀ path₀ t (strand₀.trans look) active o ho
  refine ⟨ob, ?_, hl⟩
  unfold Machine.obj? at hob ⊢
  rw [← objects₀]
  exact hob

end ReplaySides

namespace ChildEvents

variable {P : Type}

/-- A clean root is the root an object's cleanup is owed. -/
theorem clean_cleanup {m : Machine P} {p : Place} (h : OtherStep.Clean m p) :
    ∃ o, m.cleanupObject? p = some o ∧
      (p.root = Root.state o ∨ p.root = Root.frozen o ∨ p.root = Root.word o) := by
  obtain ⟨i, a, ha, da, za, rfl⟩ := h
  refine ⟨i, ?_, ?_⟩
  · cases hk : a.kind <;> simp [Machine.cleanupObject?, ObjKind.root, ha, da, za, hk]
  · cases hk : a.kind <;> simp [ObjKind.root]

theorem cleanup_clean {m : Machine P} {p : Place} {o : ObjId} (h : m.cleanupObject? p = some o) :
    OtherStep.Clean m p := by
  have h' : (m.cleanupObject? p).isNone = false := by rw [h]; rfl
  unfold Machine.cleanupObject? at h'
  split at h' <;> try contradiction
  all_goals
    rename_i i _
    split at h' <;> try contradiction
    rename_i ok
    cases e : m.obj? i with
    | none => simp [e] at ok
    | some a =>
      simp [e] at ok
      exact ⟨i, a, e, ok.1.1, ok.1.2, ok.2⟩

theorem root_obj_eq {r : Root} {a b : ObjId}
    (h : r = Root.state a ∨ r = Root.frozen a ∨ r = Root.word a)
    (h' : r = Root.state b ∨ r = Root.frozen b ∨ r = Root.word b) : a = b := by
  rcases h with e | e | e <;> rcases h' with e' | e' | e' <;> rw [e] at e' <;>
    first | exact Root.state.inj e' | exact Root.frozen.inj e' | exact Root.word.inj e' | cases e'

/-- What a machine owes as cleanup stays owed across a step that keeps
every object's progress. -/
theorem cleanup_life {m n : Machine P} {p : Place} {o : ObjId} (rel : OtherStep.Life m n)
    (hc : m.cleanupObject? p = some o) : n.cleanupObject? p = some o := by
  have clean := cleanup_clean hc
  obtain ⟨o', hc', hr'⟩ := clean_cleanup (OtherStep.Life.clean rel clean)
  obtain ⟨o2, hc2, hr2⟩ := clean_cleanup clean
  rw [hc] at hc2
  have e2 : o2 = o := (Option.some.inj hc2).symm
  subst e2
  have e3 := root_obj_eq hr' hr2
  subst e3
  exact hc'

end ChildEvents

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.ReplaySides
export Kernel.ReplaySteps (loosen)
export Kernel.Launch (inOrderTrace)
end Kernel.ReplaySides
