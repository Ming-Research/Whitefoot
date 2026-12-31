module

public import Whitefoot.ConcurrencyProof.ChildQueue
public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.ConcurrencyProof.WordAccess

/-! # What each use of an object in a step comes from (#1931)

`Src` says of each event of a strand's step what made it: an access of the
strand's row, with the accesses the row made before it; the control the row
ran; a guard's read; the point of an atomic statement and the reads of its
test; the completion of a statement; or a step the strand owes. Of an event
that ends handles it says that the strand's step is one that does (`Ending`).
Of an event that uses no object (`Idle`) it says, where the event is an access
to an object's state, that the strand writes under a statement on that object
or receives an ended object's value there. `Tidy` says where a use can follow a
creation in one step: only the write of the created object's root does, right
after it. `sources` proves both of every step, by one case split over the step
function, and `eventAt` reads them at an index of the trace.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace StepUses

open ReplaySides (Adds ofWrite_kinds inOrderTrace)

/-! ## Events that use no object -/

/-- An event that uses no object. -/
def Idle (k : EvKind) : Prop := ∀ o, k.usesObject o = false

theorem idle_access {a : Access} (frozen : ∀ o, a.place.root ≠ .frozen o)
    (word : ∀ o, a.place.root ≠ .word o) : Idle (.access a) := by
  intro o
  cases h : a.place.root with
  | frozen x => exact absurd h (frozen x)
  | word x => exact absurd h (word x)
  | binding _ _ => simp [EvKind.usesObject, h]
  | state _ => simp [EvKind.usesObject, h]
  | constant _ => simp [EvKind.usesObject, h]

/-- A write that is no claim is admitted at no object's value or word. -/
theorem idle_write {p : Place} {hs : List ObjId}
    (h : ({ kind := .write, place := p } : Access).admitted hs = true) :
    Idle (.access { kind := .write, place := p }) :=
  idle_access (fun _ => (ChildEvents.admitted_write_not_object rfl rfl h).1)
    (fun _ => (ChildEvents.admitted_write_not_object rfl rfl h).2)

theorem idle_consume {p : Place} {hs : List ObjId}
    (h : ({ kind := .consume, place := p } : Access).admitted hs = true) :
    Idle (.access { kind := .consume, place := p }) := by
  have ordinary := ChildEvents.admitted_ordinary h
  exact idle_access (fun o e => by simp only at e; rw [e] at ordinary; exact ordinary)
    (fun o e => by simp only at e; rw [e] at ordinary; exact ordinary)

/-- An event that uses no object, accesses the state only of an object of
`hs`, and joins no strand. -/
def Kept (hs : List ObjId) (k : EvKind) : Prop :=
  Idle k ∧ (∀ a, k = .access a → ∀ o, a.place.root = .state o → o ∈ hs) ∧ ∀ i, k ≠ .join i

theorem Kept.plain {hs : List ObjId} {k : EvKind} (idle : Idle k)
    (no : ∀ a, k ≠ .access a := by intro _ e; first | cases e | exact nomatch e)
    (join : ∀ i, k ≠ .join i := by intro _ e; first | cases e | exact nomatch e) : Kept hs k :=
  ⟨idle, fun a e => absurd e (no a), join⟩

theorem admitted_state {a : Access} {hs : List ObjId} (h : a.admitted hs = true) {o : ObjId}
    (root : a.place.root = .state o) : o ∈ hs := by
  simpa [Access.admitted, root] using h

theorem kept_write {p : Place} {hs : List ObjId}
    (h : ({ kind := .write, place := p } : Access).admitted hs = true) :
    Kept hs (.access { kind := .write, place := p }) :=
  ⟨idle_write h, by rintro _ ⟨⟩ o root; exact admitted_state h root, fun _ e => nomatch e⟩

theorem idle_not_create {k : EvKind} (h : Idle k) (o : ObjId) : k ≠ .create o := by
  rintro rfl
  have := h o
  simp [EvKind.usesObject, EvKind.objectUse] at this

theorem single {hs : List ObjId} {k : EvKind} (h : Kept hs k) : ∀ k' ∈ [k], Kept hs k' := by
  intro k' hk
  rw [List.mem_singleton.mp hk]
  exact h

theorem bind_idle {hs : List ObjId} (act : ActId) (args : List (String × Held)) : ∀ k ∈ bindEvents act args, Kept hs k := by
  intro k hk
  unfold bindEvents at hk
  obtain ⟨⟨name, v⟩, _, h⟩ := List.mem_filterMap.mp hk
  cases ht : v.targets with
  | none => simp [ht] at h
  | some ts =>
    simp [ht] at h
    subst h
    exact .plain fun _ => rfl

theorem end_idle {P : Type} {hs : List ObjId} (x : Machine P) (act : ActId) : ∀ k ∈ activationEnd x act, Kept hs k := by
  intro k hk
  obtain ⟨roots, rfl⟩ := activationEnd_scope hk
  exact .plain fun _ => rfl

/-! ## The operations of a step -/

section
variable {P : Type} {R : EvKind → Prop} {m n u : Machine P} {s : StrandId} {hs : List ObjId} {p : Place}

theorem write {v : Held} (h : Adds R m n) (idle : ∀ k, Kept hs k → R k)
    (ok : lifecycleWrite n s hs p v = .ok u) : Adds R m u := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i _ hd _
  cases ok
  simp only [Access.defined, Bool.and_eq_true] at hd
  refine (h.store _).emit fun k hk => ?_
  rcases ofWrite_kinds k hk with rfl | ⟨r, ts, b, rfl⟩
  · exact idle _ (kept_write hd.2)
  · exact idle _ (.plain fun _ => rfl)

theorem write_admitted {v : Held} (ok : lifecycleWrite n s hs p v = .ok u) :
    ({ kind := .write, place := p } : Access).admitted hs = true := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i _ hd _
  simp only [Access.defined, Bool.and_eq_true] at hd
  exact hd.2

theorem writes {pairs : List (Place × Held)} (h : Adds R m n) (idle : ∀ k, Kept hs k → R k)
    (ok : writePairs n s hs pairs = .ok u) : Adds R m u := by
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
      exact ih (write h idle hy) ok
    · cases ok

theorem lastReturn (h : Adds R m n) (idle : ∀ k, Kept hs k → R k) (s : StrandId) (act : ActId) :
    Adds R m (n.lastReturn s act) := by
  rcases Machine.lastReturn_cases n s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact (h.emit fun k hk => idle k (end_idle _ _ k hk)).dropOne _

theorem note (h : Adds R m n) (o : StrandId) (site : Nat) (pt : P) : Adds R m (n.noteLaunch o site pt) :=
  Adds.same h rfl

theorem launch {y o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    {entries : List (P × List (String × Held))} {i : Nat} (h : Adds R m n)
    (idle : ∀ k, Kept hs k → R k) : Adds R m (startMembers n y o site cells r i entries).1 := by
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
      · exact idle _ (.plain fun _ => rfl)
      · exact idle _ (bind_idle _ _ k hk)

theorem endOne {x : ObjId} {dest : Option Place} {ps : List Pending} (h : Adds R m n)
    (put : R (.handleEnd x)) (ok : endHandle n s x dest = .ok (u, ps)) : Adds R m u := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       refine Adds.emit (h.obj _ _) ?_
       intro e he
       obtain rfl := List.mem_singleton.mp he
       exact put)

/-- The end of a handle is of an object with a record, and gives none one. -/
theorem end_there {x : ObjId} {dest : Option Place} {ps : List Pending}
    (ok : endHandle n s x dest = .ok (u, ps)) : n.obj? x ≠ none ∧ ∀ o, u.obj? o ≠ none → n.obj? o ≠ none := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · rename_i ob found
    refine ⟨by rw [found]; simp, fun o there none => there ?_⟩
    split at ok
    · cases ok
    · have ne : o ≠ x := by
        rintro rfl
        rw [found] at none
        cases none
      split at ok <;>
        · cases ok
          rw [HeldLive.obj?_emit, FrameStep.obj?_setObj_other _ _ ne]
          exact none

theorem endMany {xs : List ObjId} {ps : List Pending} (h : Adds R m n)
    (keys : ∀ o, n.obj? o ≠ none → m.obj? o ≠ none) (put : ∀ x, m.obj? x ≠ none → R (.handleEnd x))
    (ok : endHandles n s xs = .ok (u, ps)) : Adds R m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    have there := end_there first
    exact ih (endOne h (put y (keys y there.1)) first) (fun o mem => keys o (there.2 o mem)) rest

theorem reduce {r : StrandReach} {acts : List ActId} {cl : CellPart} (h : Adds R m n)
    (idle : ∀ k, Kept r.writeHolding k → R k) (ok : reduceCell n s r acts cl = .ok u) : Adds R m u := by
  have reads : ∀ k ∈ acts.map fun a => EvKind.access { kind := .read, place := cl.copy a }, Kept r.writeHolding k := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
    exact ⟨fun _ => rfl, (by rintro _ ⟨⟩ o root; cases root), fun _ e => nomatch e⟩
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · refine write (h.emit fun k hk => idle k ?_) idle ok
        rcases List.mem_cons.mp hk with rfl | hk
        · have adm := write_admitted ok
          exact ⟨idle_access (fun _ => (ChildEvents.admitted_write_not_object rfl rfl adm).1)
            (fun _ => (ChildEvents.admitted_write_not_object rfl rfl adm).2), by
              rintro _ ⟨⟩ o root
              exact admitted_state adm root, fun _ e => nomatch e⟩
        · exact reads k hk
    · cases ok
  · split at ok
    · exact write (h.emit fun k hk => idle k (reads k hk)) idle ok
    · cases ok
      exact h.emit fun k hk => idle k (reads k hk)

theorem reduceAll {r : StrandReach} {acts : List ActId} (idle : ∀ k, Kept r.writeHolding k → R k)
    {cells : List Cell} {n u : Machine P} {i : Nat} (h : Adds R m n)
    (ok : reduceCells n s r acts i cells = .ok u) : Adds R m u :=
  reduceCells_keeps (R := Adds R m) ok
    (fun ks reads => h.emit fun k hk => idle k (by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      exact ⟨fun _ => rfl, (by rintro _ ⟨⟩ o root; cases root), fun _ e => nomatch e⟩))
    (fun _ _ _ _ g first => reduce g idle first)

theorem results {r : StrandReach} (idle : ∀ k, Kept r.writeHolding k → R k) :
    ∀ {ids : List StrandId} {n u : Machine P},
    Adds R m n → joinResults n s r ids = .ok u → Adds R m u
  | [], _, _, h, ok => by
    cases ok
    exact h
  | i :: is, n, u, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact results idle h ok
      | (rename_i _ hw; exact results idle (write h idle hw) ok)

end

/-! ## The controls -/

section
variable {P : Type}

/-- Whether a control ends handles in its own step: a close, or the
completion of an atomic statement. -/
def _root_.Kernel.Control.ends : Control P → Bool
  | .close _ _ _ => true
  | .atomicEnd _ => true
  | _ => false

/-- What a control appends to the trace of `m` other than a creation's events,
run by the record `st`: an event that needs no source (`Kept`), the share or the beginning it names, the
ends of the statements the strand holds, or the end of a handle of an object
that has a record or that the strand holds; a control of the last two ends
handles in its step. -/
def Used (m : Machine P) (st : Strand P) (ctl : Control P) (k : EvKind) : Prop :=
  Kept st.reach.writeHolding k ∨ (∃ o d next, ctl = .share o d next ∧ k = .share o) ∨
    (∃ t h next, ctl = .atomicBegin t h next ∧ ∃ o ∈ h.held t, k = .atomicBegin o) ∨
    (∃ o ∈ st.holding, ∃ next, ctl = .atomicEnd next ∧ k = .atomicEnd o) ∨
    (ctl.ends = true ∧ ∃ o, (m.obj? o ≠ none ∨ o ∈ st.holding) ∧ (k = .close o ∨ k = .handleEnd o))

theorem Used.not_create {m : Machine P} {st : Strand P} {ctl : Control P} {k : EvKind} (h : Used m st ctl k) (o : ObjId) :
    k ≠ .create o := by
  rcases h with h | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl | rfl⟩
  · exact idle_not_create h.1 o
  all_goals exact fun e => nomatch e

theorem controls {env : Env} {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff es : List Effect}
    (made : ∀ kind walk value dest next, ctl ≠ .create kind walk value dest next)
    (ok : applyControl env m st f callers ctl accs eff = .next n es) : Adds (Used m st ctl) m n := by
  have idle : ∀ k, Kept st.reach.writeHolding k → Used m st ctl k := fun _ => Or.inl
  have one : ∀ {k : EvKind}, Kept st.reach.writeHolding k → ∀ k' ∈ [k], Used m st ctl k' := fun h k' hk => idle k' (single h k' hk)
  have binds : ∀ act args, ∀ k ∈ bindEvents act args, Used m st ctl k := fun act args k hk =>
    idle k (bind_idle act args k hk)
  have h : Adds (Used m st ctl) m m := .refl m
  cases ctl with
  | goto next =>
    simp only [applyControl] at ok
    cases ok
    exact h.set _
  | call entry args dests resume =>
    simp only [applyControl] at ok
    cases ok
    exact (((h.store _).emit (binds _ _)).counts _ _).set _
  | ret values =>
    simp only [applyControl] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact (h.finish _).emit (one (.plain fun _ => rfl)))
      | (rename_i hw; cases ok; exact (write h idle hw).set _)
      | (cases ok; exact (lastReturn h idle _ _).set _)
      | (cases ok; exact h.set _)
      | (rename_i hw; cases ok
         exact (writes ((h.emit fun k hk => idle k (end_idle _ _ k hk)).dropOne _) idle hw).set _)
      | (rename_i hw
         have out := writes ((h.emit fun k hk => idle k (end_idle _ _ k hk)).dropOne _) idle hw
         cases ok; exact out.set _)
  | tail entry args rel =>
    simp only [applyControl] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact (((h.store _).emit (binds _ _)).counts _ _).set _)
  | start entry args dest next walk =>
    simp only [applyControl] at ok
    cases ok
    refine Adds.set (Adds.emit (Adds.counts ?_ _ _) fun k hk => ?_) _
    · exact Adds.same h rfl
    rcases List.mem_cons.mp hk with rfl | hk
    · exact idle _ (.plain fun _ => rfl)
    · exact binds _ _ k hk
  | join next =>
    simp only [applyControl] at ok
    cases ok
    exact h.set _
  | joinOne dest next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      exact h.set _
    · cases ok
  | overlap entries cells next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      exact (note (launch (h.counts _ _) idle) _ _ _).set _
    · cases ok
      refine Adds.set (note (Adds.emit ?_ ?_) _ _ _) _
      · refine Adds.same h ?_
        exact (inOrderTrace _ _ _ _ _).trans rfl
      · intro k hk
        obtain ⟨⟨g, entry, args⟩, _, hk'⟩ := List.mem_flatMap.mp hk
        exact binds _ _ k hk'
  | create kind walk value dest next => exact absurd rfl (made kind walk value dest next)
  | share o dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i shared
      cases ok
      unfold Kernel.share at shared
      split at shared <;> try contradiction
      split at shared <;> try contradiction
      refine (write (Adds.emit (h.obj _ _) fun k hk => ?_) idle shared).set _
      rw [List.mem_singleton.mp hk]
      exact .inr (.inl ⟨_, _, _, rfl, rfl⟩)
    · cases ok
  | close handle dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i done
      cases ok
      simp only [Kernel.close] at done
      split at done <;> try contradiction
      rename_i hd _ _ _
      simp only [Access.defined, Bool.and_eq_true] at hd
      have there := (end_there done).1
      rw [HeldLive.obj?_emit] at there
      change m.obj? _ ≠ none at there
      refine Adds.set (endOne (Adds.emit (h.store _) fun k hk => ?_)
        (.inr (.inr (.inr (.inr ⟨rfl, _, .inl there, .inr rfl⟩)))) done) _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact idle _ ⟨idle_consume hd.2, by rintro _ ⟨⟩ o root; exact admitted_state hd.2 root, fun _ e => nomatch e⟩
      · exact .inr (.inr (.inr (.inr ⟨rfl, _, .inl there, .inl rfl⟩)))
    · cases ok
  | scopeExit ends rel next =>
    simp only [applyControl] at ok
    split at ok <;> try contradiction
    cases ok
    apply Adds.set
    split
    · exact h
    · exact h.emit (one (.plain fun _ => rfl))
  | atomicBegin k hd next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · split at ok
      · rename_i began
        cases ok
        refine Adds.set (beginStatements_keeps (R := Adds (Used m st (.atomicBegin k hd next)) m)
          (fun named kept one => ?_) h began) _
        simp only [beginStatement] at one
        repeat' split at one
        all_goals first
          | contradiction
          | (cases one
             refine Adds.emit (kept.obj _ _) fun k hk => ?_
             rw [List.mem_singleton.mp hk]
             exact .inr (.inr (.inl ⟨_, _, _, rfl, _, named, rfl⟩)))
      · cases ok
  | atomicEnd next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i done
      cases ok
      have each : ∀ {os : List ObjId} {a b : Machine P} {ps : List Pending}, (∀ o ∈ os, o ∈ st.holding) →
          Adds (Used m st (.atomicEnd next)) m a → completeStatement a st.id os = .ok (b, ps) →
          Adds (Used m st (.atomicEnd next)) m b := by
        intro os
        induction os with
        | nil =>
          intro a b ps _ h ok
          cases ok
          exact h
        | cons o os ih =>
          intro a b ps sub h ok
          rw [completeStatement] at ok
          split at ok <;> try contradiction
          rename_i first
          split at ok <;> try contradiction
          rename_i rest
          cases ok
          refine ih (fun x hx => sub x (List.mem_cons_of_mem _ hx)) (endOne (h.emit fun k hk => ?_)
            (.inr (.inr (.inr (.inr ⟨rfl, _, .inr (sub o List.mem_cons_self), .inr rfl⟩)))) first) rest
          rw [List.mem_singleton.mp hk]
          exact .inr (.inr (.inr (.inl ⟨o, sub o List.mem_cons_self, _, rfl, rfl⟩)))
      exact (each (fun _ mem => mem) h done).set _
    · cases ok
  | host fn args waits dest targets next =>
    simp only [applyControl] at ok
    split at ok
    · split at ok
      · contradiction
      · cases ok
        exact ((h.counts _ _).emit (one (.plain fun _ => rfl))).set _
    · split at ok
      · contradiction
      · rename_i first
        split at ok
        · rename_i last
          cases ok
          exact (write (writes ((h.counts _ _).emit (one (.plain fun _ => rfl))) idle first) idle last).set _
        · contradiction
  | input dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i put
      cases ok
      exact ((write h idle put).counts _ _).set _
    · contradiction
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · contradiction
    · cases ok
      refine Adds.counts (Adds.emit (h.finish _) fun k hk => ?_) _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact idle _ (.plain fun _ => rfl)

end

/-! ## The sources -/

section
variable {C P : Type} [Code C P]

/-- The strand of record `x` runs a row at `m`, which gives the control. -/
structure Ran (c : C) (m : Machine P) (x : Strand P) (f : Frame P) (callers : List (Frame P))
    (store : Store) (evs : List RowEvent) (ctl : Control P) : Prop where
  owes : x.pending = []
  mode : x.mode = .run
  frames : x.frames = f :: callers
  row : execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl

/-- The strand of record `x` ends handles in its step at `m`: it owes a
release, or runs a row whose control ends them. -/
def Ending (c : C) (m : Machine P) (x : Strand P) : Prop :=
  (∃ p walk rest, x.pending = .release p walk :: rest) ∨
    ∃ f callers store evs ctl, Ran c m x f callers store evs ctl ∧ ctl.ends = true

/-- The events `before` contain each read of `prior`. A row's stamp marks only
its consumptions, so its reads are events as they are. -/
def ReadsIn (before : List EvKind) (prior : List Access) : Prop :=
  ∀ q, ReadIn prior q → .access { kind := .read, place := q } ∈ before

/-- What an event of a step of the strand of record `x` at `m` comes from,
`before` being the step's events before it. `known` holds of the objects that
have a record after the step. The event of a row's access can carry a mark the
access in the row does not (`Access.deferred`). -/
inductive Src (c : C) (m : Machine P) (x : Strand P) (known : ObjId → Prop) (before : List EvKind) :
    EvKind → Prop
  | idle {k : EvKind} (h : Idle k) (state : ∀ a, k = .access a → ∀ o, a.place.root = .state o →
      o ∈ x.reach.writeHolding ∨ ∃ i rest, x.pending = .endOfLife i (some a.place) :: rest)
      (join : ∀ i, k = .join i → x.pending = [] ∧ x.mode.joins i = true) : Src c m x known before k
  | row {f callers store evs ctl prior a rest} (deferred : List Root) (ran : Ran c m x f callers store evs ctl)
      (split : RowEvent.accesses evs = prior ++ { a with deferred } :: rest) (seen : ReadsIn before prior) :
      Src c m x known before (.access a)
  | share {f callers store evs o dest next} (ran : Ran c m x f callers store evs (.share o dest next))
      (counted : HeldLive.Counted m o) (seen : ReadsIn before (RowEvent.accesses evs)) :
      Src c m x known before (.share o)
  | begin {f callers store evs t o h next} (ran : Ran c m x f callers store evs (.atomicBegin t h next))
      (named : o ∈ h.held t)
      (seen : ReadsIn before (RowEvent.accesses evs)) : Src c m x known before (.atomicBegin o)
  | create {o : ObjId} {f callers store evs kind walk value dest next} (fresh : m.obj? o = none) (there : known o)
      (ran : Ran c m x f callers store evs (.create kind walk value dest next)) : Src c m x known before (.create o)
  | made {o : ObjId} {f callers store evs walk value dest next} (kind : ObjKind) (after : .create o ∈ before)
      (last : ∃ pre, before = pre ++ [.create o])
      (ran : Ran c m x f callers store evs (.create kind walk value dest next)) :
      Src c m x known before (.access { kind := .write, place := ⟨kind.root o, []⟩ })
  | word {o h seen next p w} (owes : x.pending = []) (mode : x.mode = .atomic o h seen next)
      (here : h.words[seen.length]? = some p) (root : p.root = .word w) :
      Src c m x known before (.access { kind := .read, place := p })
  | effect {t o h seen next point} (mode : x.mode = .atomic t h seen next) (named : o ∈ h.held t) :
      Src c m x known before (.atomicEffect o point)
  | test {o h seen next reads prior a rest} (owes : x.pending = []) (mode : x.mode = .atomic o h seen next)
      (all : h.words[seen.length]? = none)
      (tested : evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] = .ok (true, reads))
      (split : reads = prior ++ a :: rest) (seen : ReadsIn before prior) :
      Src c m x known before (.access a)
  | complete {o : ObjId} {f callers store evs next} (held : o ∈ x.holding)
      (ran : Ran c m x f callers store evs (.atomicEnd next)) : Src c m x known before (.atomicEnd o)
  | close (o : ObjId) (there : m.obj? o ≠ none ∨ o ∈ x.holding) (ends : Ending c m x) :
      Src c m x known before (.close o)
  | handleEnd (o : ObjId) (there : m.obj? o ≠ none ∨ o ∈ x.holding) (ends : Ending c m x) :
      Src c m x known before (.handleEnd o)
  | release {p walk rest} (owes : x.pending = .release p walk :: rest) :
      Src c m x known before (.access { kind := .consume, place := p })
  | life {o r rest} {ob : Obj} (owes : x.pending = .endOfLife o r :: rest) (found : m.obj? o = some ob)
      (live : ob.live = true) : Src c m x known before (.endOfLife o r.isSome)
  | emptied {o : ObjId} {b : Bool} {ob : Obj} (found : m.obj? o = some ob) (after : .endOfLife o b ∈ before) :
      Src c m x known before (.access { kind := .consume, place := ⟨ob.kind.root o, []⟩ })

/-- No event of a list creates an object. -/
def Clean (ks : List EvKind) : Prop := ∀ o, .create o ∉ ks

/-- A use follows no creation of its step, or is the write of the created
object's root right after it. -/
def Tidy (before : List EvKind) (k : EvKind) : Prop :=
  Idle k ∨ Clean before ∨ ∃ (o : ObjId) (kind : ObjKind) (pre : List EvKind),
    before = pre ++ [.create o] ∧ Clean pre ∧ k = .access { kind := .write, place := ⟨kind.root o, []⟩ }

/-- Both facts of an event. -/
structure At (c : C) (m : Machine P) (x : Strand P) (known : ObjId → Prop) (before : List EvKind)
    (k : EvKind) : Prop where
  src : Src c m x known before k
  tidy : Tidy before k

end

/-! ## Appended events in order -/

section
variable {P : Type} {R : List EvKind → EvKind → Prop} {S : EvKind → Prop} {m n u : Machine P}

/-- `n` appends events to the trace of `m`, each of which `R` relates to the
appended ones before it. -/
def Path (R : List EvKind → EvKind → Prop) (m n : Machine P) : Prop :=
  ∃ es : List Event, n.trace.toList = m.trace.toList ++ es ∧
    ∀ pre e post, es = pre ++ e :: post → R (pre.map (·.kind)) e.kind

/-- `n` appends events of exactly the kinds `ks`. -/
def Lists (m n : Machine P) (ks : List EvKind) : Prop :=
  ∃ es : List Event, n.trace.toList = m.trace.toList ++ es ∧ es.map (·.kind) = ks

theorem Lists.trans {ks ls : List EvKind} (h : Lists m n ks) (g : Lists n u ls) : Lists m u (ks ++ ls) := by
  obtain ⟨es, eq, k⟩ := h
  obtain ⟨fs, eq', l⟩ := g
  exact ⟨es ++ fs, by rw [eq', eq, List.append_assoc], by rw [List.map_append, k, l]⟩

theorem Lists.same {ks : List EvKind} (h : Lists m n ks) (tr : u.trace = n.trace) : Lists m u ks := by
  obtain ⟨es, eq, k⟩ := h
  exact ⟨es, by rw [tr, eq], k⟩

theorem Lists.emit (m : Machine P) (s : StrandId) (ks : List EvKind) (recs : m.record = true) :
    Lists m (m.emit s ks) ks :=
  ⟨_, ChildEvents.emit_trace m s ks recs, by simp [List.map_map, Function.comp_def]⟩

/-- Events of known kinds, and then others whose kinds `S` admits. -/
theorem Lists.after {ks : List EvKind} (first : Lists m u ks) (more : Adds S u n)
    (a : ∀ pre k post, ks = pre ++ k :: post → R pre k)
    (b : ∀ before k, (∀ x ∈ before, S x) → S k → R (ks ++ before) k) : Path R m n := by
  obtain ⟨es, eq, kinds⟩ := first
  obtain ⟨fs, eq', each⟩ := more
  refine ⟨es ++ fs, by rw [eq', eq, List.append_assoc], ?_⟩
  have later : ∀ pre e post, fs = pre ++ e :: post → R (ks ++ pre.map (·.kind)) e.kind := by
    intro pre e post split
    refine b _ _ (fun x hx => ?_) (each e (by rw [split]; simp))
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact each d (by rw [split]; exact List.mem_append_left _ hd)
  intro pre e post split
  rcases List.append_eq_append_iff.mp split with ⟨mid, left, right⟩ | ⟨mid, left, right⟩
  · rw [left, List.map_append, kinds]
    exact later mid e post right
  · cases mid with
    | nil =>
      simp only [List.append_nil] at left
      simp only [List.nil_append] at right
      have := later [] e post right.symm
      rw [← left, kinds]
      simpa using this
    | cons d mid =>
      simp only [List.cons_append, List.cons.injEq] at right
      obtain ⟨rfl, _⟩ := right
      refine a _ _ (mid.map (·.kind)) ?_
      rw [← kinds, left]
      simp

theorem Lists.path {ks : List EvKind} (h : Lists m n ks)
    (a : ∀ pre k post, ks = pre ++ k :: post → R pre k) : Path R m n := by
  obtain ⟨es, eq, kinds⟩ := h
  refine ⟨es, eq, fun pre e post split => a _ _ (post.map (·.kind)) ?_⟩
  rw [← kinds, split]
  simp

theorem pathOfAdds (h : Adds S m n) (b : ∀ before k, (∀ x ∈ before, S x) → S k → R before k) : Path R m n := by
  obtain ⟨es, eq, each⟩ := h
  refine ⟨es, eq, fun pre e post split => b _ _ (fun x hx => ?_) (each e (by rw [split]; simp))⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  exact each d (by rw [split]; exact List.mem_append_left _ hd)

theorem Path.same (h : Path R m n) (tr : u.trace = n.trace) : Path R m u := by
  obtain ⟨es, eq, each⟩ := h
  exact ⟨es, by rw [tr, eq], each⟩

end

/-! ## One step -/

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n b : Machine P} {s : StrandId} {x : Strand P}
  {known : ObjId → Prop}

theorem clean_of {S : EvKind → Prop} (no : ∀ k, S k → ∀ o, k ≠ .create o) {before : List EvKind}
    (all : ∀ k ∈ before, S k) : Clean before := fun o mem => no _ (all _ mem) o rfl

theorem At.idle {before : List EvKind} {k : EvKind} (h : Kept x.reach.writeHolding k) :
    At c m x known before k :=
  ⟨.idle h.1 (fun a e o root => .inl (h.2.1 a e o root)) fun i e => absurd e (h.2.2 i), .inl h.1⟩

theorem idlePath (h : Adds (Kept x.reach.writeHolding) m n) : Path (At c m x known) m n :=
  pathOfAdds h fun _ _ _ hk => .idle hk

theorem row_clean (w : WindowStamp) (evs : List RowEvent) : Clean (w.kinds evs) := by
  intro o mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨ev, _, eq⟩ := List.mem_map.mp mem
    cases ev <;> cases eq
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases eq

theorem kind_seen (w : WindowStamp) {evs : List RowEvent} {a : Access} (mem : a ∈ RowEvent.accesses evs) :
    EvKind.access (w.access a) ∈ evs.map w.kind := by
  unfold RowEvent.accesses at mem
  obtain ⟨ev, hev, eq⟩ := List.mem_filterMap.mp mem
  cases ev with
  | access b v =>
    simp only [Option.some.injEq] at eq
    subst eq
    exact List.mem_map.mpr ⟨_, hev, rfl⟩
  | refBind => cases eq

theorem row_seen (w : WindowStamp) {evs : List RowEvent} {a : Access} (mem : a ∈ RowEvent.accesses evs) :
    EvKind.access (w.access a) ∈ w.kinds evs := List.mem_append_left _ (kind_seen w mem)

/-- The events of a row, by its accesses. -/
theorem row_events (w : WindowStamp) {f : Frame P} {callers : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (ran : Ran c m x f callers store evs ctl)
    {pre post : List EvKind} {k : EvKind} (split : w.kinds evs = pre ++ k :: post) : At c m x known pre k := by
  have clean : Clean pre := fun o mem => row_clean w evs o (by rw [split]; exact List.mem_append_left _ mem)
  have window : k ∈ w.boundary.toList.map EvKind.window → At c m x known pre k := by
    intro mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact .idle (.plain fun _ => rfl)
  rcases List.append_eq_append_iff.mp split with ⟨mid, _, right⟩ | ⟨mid, left, right⟩
  · exact window (by rw [right]; exact List.mem_append_right _ List.mem_cons_self)
  cases mid with
  | nil => exact window
    (show k ∈ [] ++ w.boundary.toList.map EvKind.window from by rw [← right]; exact List.mem_cons_self)
  | cons d mid =>
    obtain ⟨rfl, _⟩ := List.cons.inj right
    obtain ⟨l₁, l₂, parts, rfl, tail⟩ := List.map_eq_append_iff.mp left
    obtain ⟨ev, l₃, rfl, rfl, _⟩ := List.map_eq_cons_iff.mp tail
    cases ev with
    | access a v =>
      refine ⟨.row (a := w.access a) a.deferred ran (prior := RowEvent.accesses l₁)
        (rest := RowEvent.accesses l₃) ?_ (fun _ hb => kind_seen w hb), .inr (.inl clean)⟩
      show RowEvent.accesses evs = RowEvent.accesses l₁ ++ a :: RowEvent.accesses l₃
      rw [parts]
      simp [RowEvent.accesses]
    | refBind r ts sup => exact .idle (.plain fun _ => rfl)

/-- The machine a row leaves, before its control. -/
theorem row_lists (recs : m.record = true) (y : StrandId) (store : Store) (evs : List RowEvent)
    (accs : List Access) :
    Lists m ((({ m with store } : Machine P).emit y (evs.map RowEvent.toEvKind)).noteClaims accs)
      (evs.map RowEvent.toEvKind) := by
  refine Lists.same (Lists.same (m := { m with store }) (Lists.emit _ y _ recs) rfl) ?_
  exact PlaceFrame.trace_note _ _

/-- The same of a row whose events a stamp marks. -/
theorem stamped_lists (recs : m.record = true) (y : StrandId) (store : Store) (evs : List RowEvent)
    (w : WindowStamp) : Lists m (m.afterStampedRow y store evs w) (w.kinds evs) := by
  rw [Machine.afterStampedRow_eq]
  refine Lists.same (Lists.same (m := { m with store }) (Lists.emit _ y _ recs) rfl) ?_
  exact PlaceFrame.trace_note _ _

theorem obj?_write {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m s hs p v = .ok n)
    (o : ObjId) : n.obj? o = m.obj? o := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  cases ok
  rw [HeldLive.obj?_emit]
  rfl

/-- Object `o` has its one first handle, at a place. -/
def FirstHandle (m : Machine P) (o : ObjId) : Prop :=
  ∃ (ob : Obj) (p : Place), m.obj? o = some ob ∧ ob.handles = 1 ∧ ob.live = true ∧
    m.store.get? p = some (.owned (.handle o))

theorem FirstHandle.there {o : ObjId} (h : FirstHandle m o) : m.obj? o ≠ none := by
  obtain ⟨_, _, found, _⟩ := h
  rw [found]
  simp

/-- The events of a creation. -/
theorem creation {hs : List ObjId} {o : ObjId} {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned}
    {dest : Place} (recs : m.record = true) (absent : m.obj? o = none)
    (ok : Kernel.create m s hs o kind walk value dest = .ok n) :
    (∃ u : Machine P, Lists m u [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }] ∧
      Adds (Kept hs) u n) ∧ FirstHandle n o := by
  unfold Kernel.create at ok
  dsimp only at ok
  refine ⟨⟨_, Lists.same (m := m) (Lists.emit
    ({ m with
        store := m.store.setRoot (kind.root o) (some (.owned value))
        objects := m.objects ++ [(o, { kind, handles := 1 })]
        walks := m.walks ++ [(o, walk)] } : Machine P) s _ recs) rfl, write (.refl _) (fun _ g => g) ok⟩,
    { kind, handles := 1 }, dest, ?_, rfl, rfl, ?_⟩
  · rw [obj?_write ok, HeldLive.obj?_emit]
    unfold Machine.obj? at absent ⊢
    have no := Option.map_eq_none_iff.mp absent
    show Option.map _ (List.find? _ (m.objects ++ [(o, _)])) = _
    rw [List.find?_append, no]
    simp
  · simp only [lifecycleWrite] at ok
    split at ok <;> try contradiction
    rename_i put
    cases ok
    rw [Machine.emit_store]
    exact StateProof.get?_put_self put

/-- A row and its control. -/
theorem rowPath {es : List Effect} (recs : m.record = true)
    (fresh : ∀ o, m.obj? (o, (m.counts o).creations) = none) (owes : x.pending = []) (mode : x.mode = .run)
    (raw : rowStep c env m { x with steps := x.steps + 1 } = .next n es) :
    Path (At c m x fun o => FirstHandle n o) m n := by
  unfold rowStep at raw
  split at raw
  · cases raw
  rename_i f callers frames
  split at raw
  · cases raw
  rename_i store evs ctl row
  have ran : Ran c m x f callers store evs ctl := ⟨owes, mode, frames, row⟩
  obtain ⟨stamp, windows, raw⟩ := Machine.stamped raw
  have lists := stamped_lists recs x.id store evs stamp
  have rec' : (m.afterStampedRow x.id store evs stamp).record = true := by
    rw [Machine.afterStampedRow_eq, Machine.noteClaims_record, Machine.emit_record]
    exact recs
  have handles : ∀ o, ((m.afterStampedRow x.id store evs stamp).obj? o).map Obj.handles =
      (m.obj? o).map Obj.handles := fun o => by
    rw [Machine.afterStampedRow_eq, HeldLive.handles_noteClaims, HeldLive.obj?_emit]
    rfl
  have counts : ∀ o, (m.afterStampedRow x.id store evs stamp).counts o = m.counts o := fun o => by
    rw [Machine.afterStampedRow_eq, Strands.noteClaims_counts, StepWalk.counts_emit]
    rfl
  revert raw
  generalize m.afterStampedRow x.id store evs stamp = u at lists rec' handles counts
  intro raw
  by_cases creates : ∃ kind walk value dest next, ctl = .create kind walk value dest next
  · obtain ⟨kind, walk, value, dest, next, rfl⟩ := creates
    simp only [applyControl] at raw
    split at raw <;> try contradiction
    rename_i made
    cases raw
    have absent : m.obj? (f.origin, (u.counts f.origin).creations) = none := by
      rw [counts]
      exact fresh _
    have absent' : u.obj? (f.origin, (u.counts f.origin).creations) = none := by
      have same := handles (f.origin, (u.counts f.origin).creations)
      rw [absent] at same
      exact Option.map_eq_none_iff.mp same
    obtain ⟨⟨v, first, more⟩, there⟩ := creation rec' absent' made
    refine (lists.trans first).after ((more.counts _ _).set _) ?_ fun _ _ _ hk => At.idle (c := c) hk
    intro pre k post split
    rcases List.append_eq_append_iff.mp split with ⟨mid, left, right⟩ | ⟨mid, left, right⟩
    · subst left
      match mid, right with
      | [], right =>
        simp only [List.nil_append, List.cons.injEq] at right
        obtain ⟨rfl, _⟩ := right
        exact ⟨.create absent there ran, .inr (.inl (by simpa using row_clean stamp evs))⟩
      | [d], right =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at right
        obtain ⟨rfl, rfl, _⟩ := right
        exact ⟨.made kind (by simp) ⟨_, rfl⟩ ran, .inr (.inr ⟨_, kind, _, rfl, row_clean stamp evs, rfl⟩)⟩
      | d :: d' :: mid, right =>
        simp at right
    · cases mid with
      | nil =>
        simp only [List.append_nil] at left
        simp only [List.nil_append, List.cons.injEq] at right
        obtain ⟨rfl, _⟩ := right
        exact ⟨.create absent there ran, .inr (.inl (left ▸ row_clean stamp evs))⟩
      | cons d mid =>
        simp only [List.cons_append, List.cons.injEq] at right
        obtain ⟨rfl, _⟩ := right
        exact row_events stamp ran left
  · have adds := controls (fun kind walk value dest next e => creates ⟨kind, walk, value, dest, next, e⟩) raw
    refine lists.after adds (fun pre k post split => row_events stamp ran split) fun before k all hk => ?_
    have clean : Clean (stamp.kinds evs ++ before) := by
      intro o mem
      rcases List.mem_append.mp mem with mem | mem
      · exact row_clean stamp evs o mem
      · exact (all _ mem).not_create o rfl
    have seen : ReadsIn (stamp.kinds evs ++ before) (RowEvent.accesses evs) :=
      fun _ ha => List.mem_append_left _ (row_seen stamp ha)
    refine ⟨?_, .inr (.inl clean)⟩
    rcases hk with hk | ⟨o, dest, next, rfl, rfl⟩ | ⟨t, h, next, rfl, o, named, rfl⟩ | ⟨o, held, next, rfl, rfl⟩ |
      ⟨ends, o, there, rfl | rfl⟩
    · exact (At.idle (c := c) (x := x) hk).src
    · refine .share ran (HeldLive.counted_of_handles (handles o) ?_) seen
      simp only [applyControl] at raw
      split at raw <;> try contradiction
      rename_i shared
      unfold Kernel.share at shared
      split at shared <;> try contradiction
      rename_i ob found
      split at shared <;> try contradiction
      rename_i positive
      exact ⟨ob, found, by simpa using positive⟩
    · exact .begin ran named seen
    · exact .complete held ran
    all_goals
      have there : m.obj? o ≠ none ∨ o ∈ x.holding := there.imp (fun some none => some (by
        have same := handles o
        rw [none] at same
        exact Option.map_eq_none_iff.mp same)) id
    · exact .close o there (.inr ⟨_, _, _, _, _, ran, ends⟩)
    · exact .handleEnd o there (.inr ⟨_, _, _, _, _, ran, ends⟩)

/-- A step the strand owes. -/
theorem pendingPath {es : List Effect} {st : Strand P} {p : Pending} {rest : List Pending}
    (recs : m.record = true) (owes : x.pending = p :: rest)
    (queue : ∀ o r, .endOfLife o (some r) ∈ x.pending → (∀ t, r.root ≠ .frozen t) ∧ ∀ t, r.root ≠ .word t)
    (raw : pendingStep m st p = .next n es) : Path (At c m x known) m n := by
  cases p with
  | release p walk =>
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i v pend done
    cases raw
    let S : EvKind → Prop := fun k => k = .access { kind := .consume, place := p } ∨ Kept x.reach.writeHolding k ∨
      ∃ o, m.obj? o ≠ none ∧ k = .handleEnd o
    have adds : Adds S m v := by
      unfold Kernel.release at done
      split at done <;> try contradiction
      rename_i w store _ _
      have changed : Adds S m
          (({ m with store } : Machine P).emit st.id [.access { kind := .consume, place := p }]) :=
        ((Adds.refl m).store store).emit fun k hk => .inl (List.mem_singleton.mp hk)
      repeat' split at done
      all_goals first
        | (cases done; exact changed)
        | exact endMany changed (fun o there => by rw [HeldLive.obj?_emit] at there; exact there)
            (fun o there => .inr (.inr ⟨o, there, rfl⟩)) done
        | (refine endMany (Adds.emit changed fun k hk => ?_)
            (fun o there => by rw [HeldLive.obj?_emit, HeldLive.obj?_emit] at there; exact there)
            (fun o there => .inr (.inr ⟨o, there, rfl⟩)) done
           exact .inr (.inl (single (.plain fun _ => rfl) k hk)))
    refine pathOfAdds (adds.set _) fun before k all hk => ⟨?_, .inr (.inl (clean_of ?_ all))⟩
    · rcases hk with rfl | hk | ⟨o, there, rfl⟩
      · exact .release owes
      · exact (At.idle (c := c) (x := x) hk).src
      · exact .handleEnd o (.inl there) (.inl ⟨_, _, _, owes⟩)
    · rintro k (rfl | hk | ⟨o, _, rfl⟩) y
      · exact fun e => nomatch e
      · exact idle_not_create hk.1 y
      · exact fun e => nomatch e
  | endOfLife o r =>
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i done
    cases raw
    simp only [endOfLife] at done
    split at done <;> try contradiction
    rename_i ob found
    split at done <;> try contradiction
    rename_i alive
    have live : ob.live = true := by simpa using alive
    have first : Lists m ((m.setObj o { ob with live := false }).emit st.id [.endOfLife o r.isSome])
        [.endOfLife o r.isSome] :=
      Lists.emit (m.setObj o { ob with live := false }) st.id _ recs
    have lifeAt : ∀ before, Clean before → At c m x known before (.endOfLife o r.isSome) :=
      fun before clean => ⟨.life owes found live, .inr (.inl clean)⟩
    cases r with
    | none =>
      simp only at done
      split at done <;> try contradiction
      cases done
      refine (first.same rfl).path fun pre k post split => ?_
      match pre, split with
      | [], split =>
        simp only [List.nil_append, List.cons.injEq] at split
        obtain ⟨rfl, _⟩ := split
        exact lifeAt [] (fun _ => List.not_mem_nil)
      | d :: pre, split => simp at split
    | some r =>
      simp only at done
      split at done <;> try contradiction
      split at done <;> try contradiction
      split at done <;> try contradiction
      rename_i store _
      cases done
      have away := queue o r (by rw [owes]; exact List.mem_cons_self)
      have second := Lists.emit ({ (m.setObj o { ob with live := false }).emit st.id [.endOfLife o true] with
          store } : Machine P) st.id
        [.access { kind := .consume, place := ⟨ob.kind.root o, []⟩ }, .access { kind := .write, place := r }]
        (by
          show ((m.setObj o { ob with live := false }).emit st.id [.endOfLife o true]).record = true
          rw [Machine.emit_record]
          exact recs)
      refine ((first.same (u := { (m.setObj o { ob with live := false }).emit st.id [.endOfLife o true] with
        store }) rfl).trans second).path fun pre k post split => ?_
      match pre, split with
      | [], split =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, _⟩ := split
        exact lifeAt [] (fun _ => List.not_mem_nil)
      | [d], split =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, rfl, _⟩ := split
        exact ⟨.emptied found (List.mem_singleton.mpr rfl), .inr (.inl fun y mem => by simp at mem)⟩
      | [d, d'], split =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, rfl, rfl, _⟩ := split
        have idle : Idle (.access { kind := .write, place := r }) := idle_access away.1 away.2
        exact ⟨.idle idle (by rintro _ ⟨⟩ o _; exact .inr ⟨_, _, owes⟩) (fun _ e => nomatch e), .inl idle⟩
      | d :: d' :: d'' :: pre, split => simp at split
  | drop act =>
    simp only [pendingStep] at raw
    split at raw
    · cases raw
    · cases raw
      exact idlePath ((((Adds.refl m).emit fun k hk => end_idle _ _ k hk).dropOne _).set _)

/-- A step of a begun atomic statement. -/
theorem atomicPath {es : List Effect} {st : Strand P} {o : ObjId} {h : Atomic} {seen : List (Held × Nat)}
    {next : P} (recs : m.record = true) (owes : x.pending = []) (mode : x.mode = .atomic o h seen next)
    (raw : atomicStep m st o h seen next = .next n es) : Path (At c m x known) m n := by
  simp only [atomicStep] at raw
  split at raw
  · rename_i p here
    split at raw
    · rename_i root _ _
      cases raw
      refine Lists.path ((Lists.emit m st.id _ recs).same rfl) fun pre k post split => ?_
      match pre, split with
      | [], split =>
        simp only [List.nil_append, List.cons.injEq] at split
        obtain ⟨rfl, _⟩ := split
        exact ⟨.word owes mode here root, .inr (.inl fun _ => List.not_mem_nil)⟩
      | d :: pre, split => simp at split
    · cases raw
  · rename_i all
    split at raw
    · cases raw
    · split at raw
      · cases raw
      · rename_i reads tested
        cases raw
        refine Lists.path ((Lists.emit m st.id _ recs).same rfl) fun pre k post split => ?_
        have clean : Clean pre := fun y mem => by
          have there : EvKind.create y ∈ h.effects o ++ reads.map EvKind.access :=
            split ▸ List.mem_append_left _ mem
          rcases List.mem_append.mp there with there | there
          · obtain ⟨_, _, _, e⟩ := Atomic.effects_of there
            cases e
          · obtain ⟨_, _, e⟩ := List.mem_map.mp there
            cases e
        refine ⟨?_, .inr (.inl clean)⟩
        rcases List.append_eq_append_iff.mp split with ⟨mid, rfl, parts⟩ | ⟨mid, front, parts⟩
        · obtain ⟨l₁, l₂, eq, rfl, tail⟩ := List.map_eq_append_iff.mp parts
          obtain ⟨a, l₃, rfl, rfl, _⟩ := List.map_eq_cons_iff.mp tail
          exact .test owes mode all tested eq fun b hb =>
            List.mem_append_right _ (List.mem_map.mpr ⟨_, hb, rfl⟩)
        · cases mid with
          | nil =>
            obtain ⟨a, l₃, eq, rfl, _⟩ := List.map_eq_cons_iff.mp parts.symm
            exact .test (prior := []) owes mode all tested eq fun b hb => absurd hb List.not_mem_nil
          | cons d mid =>
            obtain ⟨rfl, _⟩ := List.cons.inj parts
            obtain ⟨_, named, _, rfl⟩ := Atomic.effects_of (front ▸ List.mem_append_right _ List.mem_cons_self)
            exact .effect mode named
      · split at raw
        · cases raw
          exact idlePath ((Adds.refl m).set _)
        · cases raw

/-- A step of strand `s`. -/
theorem strandPath {es : List Effect} (recs : m.record = true) (hs : m.strand? s = some x)
    (fresh : ∀ o, m.obj? (o, (m.counts o).creations) = none)
    (queue : ∀ o r, .endOfLife o (some r) ∈ x.pending → (∀ t, r.root ≠ .frozen t) ∧ ∀ t, r.root ≠ .word t)
    (raw : stepStrand c env m s = .next n es) : Path (At c m x fun o => FirstHandle n o) m n := by
  obtain ⟨hend, ⟨y, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (hs.symm.trans look)
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    exact pendingPath recs hp queue raw
  | nil =>
    cases hm : x.mode with
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      exact rowPath recs fresh hp hm raw
    | atomic k hd seen next =>
      refine atomicPath (es := es) (st := { x with steps := x.steps + 1 }) recs hp hm ?_
      rw [← raw]
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte]
    | host k dest targets next produced =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      split at raw
      · cases raw
      · split at raw
        · rename_i hw
          cases raw
          exact idlePath ((write ((Adds.refl m).emit (single (.plain fun _ => rfl))) (fun _ g => g) hw).set _)
        · cases raw
    | joining ids cells next =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      split at raw
      · cases raw
      split at raw <;> try contradiction
      rename_i first
      split at raw <;> try contradiction
      rename_i second
      cases raw
      let S : EvKind → Prop := fun k => Kept x.reach.writeHolding k ∨ ∃ i ∈ ids, k = .join i
      have idle : ∀ k, Kept x.reach.writeHolding k → S k := fun _ => .inl
      have joins : ∀ k ∈ ids.map EvKind.join, S k := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
        exact .inr ⟨i, hi, rfl⟩
      have after := results (m := m) (R := S) idle (reduceAll idle ((Adds.refl m).emit joins) first) second
      refine pathOfAdds (S := S) (Adds.set ?_ _) fun before k _ hk => ?_
      · refine Adds.same (after.emit (s := s) (ks := (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd _))
          fun k hk => ?_) rfl
        obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
        exact idle _ (end_idle _ _ k hk)
      · rcases hk with hk | ⟨i, hi, rfl⟩
        · exact .idle hk
        · refine ⟨.idle (fun _ => rfl) (fun _ e => nomatch e) ?_, .inl fun _ => rfl⟩
          rintro _ ⟨⟩
          rw [hm]
          exact ⟨hp, List.contains_iff_mem.mpr hi⟩

/-- The host's production. -/
theorem produced (ok : produceStep env m s = some n) :
    ∃ x, m.strand? s = some x ∧ Adds (Kept x.reach.writeHolding) m n := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  rename_i st look
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    obtain ⟨new, tr, each⟩ : Adds (Kept st.reach.writeHolding) m u :=
      writes ((Adds.refl m).emit (single (.plain fun _ => rfl))) (fun _ g => g) hpairs
    refine ⟨st, look, _, Machine.markHost_append tr, fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact each e' he'

open ObjectPlaces in
/-- The sources of every event of a step an execution takes: the step is a
strand's, or its events use no object, and access the state only of an object
that the strand it concerns has a statement on. -/
theorem sources {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) :
    (∃ s x, src = .strand s ∧ m.strand? s = some x ∧ Path (At c m x fun o => FirstHandle n o) m n) ∨
      ∃ hs : List ObjId, (∀ o ∈ hs, ∃ x, m.strand? src.concerns = some x ∧ o ∈ x.reach.writeHolding) ∧
        Adds (Kept hs) m n := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  cases src with
  | strand s =>
    obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
    obtain ⟨_, ⟨x, look, _⟩, _⟩ := stepStrand_next_shape raw
    rw [ReplaySteps.commitOf step raw]
    refine .inl ⟨s, x, rfl, look, ?_⟩
    have facts := (reachedFacts (stepLaw c) reach).2
    refine (strandPath recs look (fun o => ?_) (fun o r mem => ?_) raw).same rfl
    · have ok := facts (o, (m.counts o).creations) _ (Or.inl rfl)
      refine Classical.byContradiction fun there => ?_
      exact Nat.lt_irrefl _ (ok.bound ((life_ne m _).mpr there))
    · constructor
      · intro t root
        have ok := facts t (.frozen t) (Or.inl rfl)
        exact (ok.threads x (List.mem_of_find?_eq_some look)).2.1 _ mem r rfl root.symm
      · intro t root
        have ok := facts t (.word t) (Or.inr rfl)
        exact (ok.threads x (List.mem_of_find?_eq_some look)).2.1 _ mem r rfl root.symm
  | host s =>
    simp only [stepAt] at step
    split at step
    · obtain ⟨x, look, adds⟩ := produced step
      exact .inr ⟨_, fun o mem => ⟨x, look, mem⟩, adds⟩
    · cases step
  | terminate =>
    simp only [stepAt] at step
    split at step
    · obtain ⟨_, tr, _⟩ := StepCounts.terminated recs step
      refine .inr ⟨[], (fun _ mem => absurd mem List.not_mem_nil), _, tr, fun e he => ?_⟩
      rw [List.mem_singleton.mp he]
      exact .plain fun _ => rfl
    · cases step

end

/-! ## The events by their index -/

/-- An event a step appends, with the kinds of those the step appended before
it. -/
theorem eventAt {P : Type} {R : List EvKind → EvKind → Prop} {m n : Machine P} (path : Path R m n)
    {j : Nat} {e : Event} (low : m.trace.size ≤ j) (hj : n.trace[j]? = some e) :
    ∃ before, R before e.kind ∧
      (∀ k ∈ before, ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < j ∧ n.trace[l]? = some d ∧ d.kind = k) ∧
      (∀ (l : Nat) (d : Event), m.trace.size ≤ l → l < j → n.trace[l]? = some d → d.kind ∈ before) ∧
      ∀ pre k, before = pre ++ [k] → ∃ (l : Nat) (d : Event), j = l + 1 ∧ m.trace.size ≤ l ∧
        n.trace[l]? = some d ∧ d.kind = k := by
  obtain ⟨es, eq, each⟩ := path
  have look : ∀ q, n.trace[m.trace.size + q]? = es[q]? := by
    intro q
    rw [← Array.getElem?_toList, eq, List.getElem?_append_right (by simp)]
    simp
  have here : es[j - m.trace.size]? = some e := by
    rw [← look, Nat.add_sub_cancel' low]
    exact hj
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp here
  have parts : es = es.take (j - m.trace.size) ++ e :: es.drop (j - m.trace.size + 1) := by
    rw [← value, ← List.drop_eq_getElem_cons inside, List.take_append_drop]
  refine ⟨(es.take (j - m.trace.size)).map (·.kind), each _ _ _ parts, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hd
    rw [List.getElem?_take] at hq
    split at hq
    · rename_i less
      exact ⟨m.trace.size + q, d, by omega, by omega, (look q).trans hq, rfl⟩
    · cases hq
  · intro l d low' less hd
    refine List.mem_map.mpr ⟨d, ?_, rfl⟩
    have at' : es[l - m.trace.size]? = some d := by
      rw [← look, Nat.add_sub_cancel' low']
      exact hd
    refine List.mem_of_getElem? (i := l - m.trace.size) ?_
    rw [List.getElem?_take, ite_eq_left (by omega)]
    exact at'
  · intro pre k split
    obtain ⟨as, bs, whole, _, last⟩ := List.map_eq_append_iff.mp split
    obtain ⟨d, bs', rfl, rfl, nil⟩ := List.map_eq_cons_iff.mp last
    obtain rfl := List.map_eq_nil_iff.mp nil
    have size : as.length + 1 = j - m.trace.size := by
      have := congrArg List.length whole
      simp only [List.length_take, List.length_append, List.length_singleton] at this
      omega
    refine ⟨m.trace.size + as.length, d, by omega, by omega, ?_, rfl⟩
    rw [look]
    have at' : (es.take (j - m.trace.size))[as.length]? = some d := by
      rw [whole]
      simp
    rw [List.getElem?_take, ite_eq_left (by omega)] at at'
    exact at'

end StepUses
end Kernel
