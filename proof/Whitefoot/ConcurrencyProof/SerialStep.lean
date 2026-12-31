module

public import Whitefoot.ConcurrencyProof.SerialLike
public import Whitefoot.ConcurrencyProof.FrameSites
public import Whitefoot.ConcurrencyProof.MemberRowControl
public import Whitefoot.ConcurrencyProof.Guards
public import Whitefoot.ConcurrencyProof.MemberPending

/-!
# One step of a strand, at two adjacent levels

A strand with the same record at both levels but for its steps takes the same
step at both, and leaves them alike, if what it uses is outside the open sites
(`control`, `atomic`, `owed`, `joined`, `resumed`). `Uses` says what a row's control
uses.
-/

@[expose] public section


namespace Kernel.SerialStep

open SerialLike
open FrameSites (childOf childOf_alike joinOne_shape atSite taken_shape inOrder_shape)
open MemberRowControl (heldFree)

variable {P : Type} {Z : Root → Prop} {K : StrandId → Prop} {G : StrandId → Bool} {L : Nat}
  {m n n' : Machine P} {a b : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff e : List Effect} {env : Env}

/-! ## The strand's record -/

/-- A record that is the same as another but for its steps, from that other. -/
theorem fromSame (same : a.bare = b.bare) : b = { a with steps := b.steps } :=
  congrArg (fun x : Strand P => { x with steps := b.steps }) same.symm

/-- The same change of two records that are the same but for their steps. -/
scoped macro "alike " h:term:max : term => `(by rw [fromSame $h] <;> first | done | rfl)

section record
variable (same : a.bare = b.bare)
include same

theorem idSame : a.id = b.id := (congrArg Strand.id same :)
theorem reachSame : a.reach = b.reach := (congrArg Strand.reach same :)
theorem modeSame : a.mode = b.mode := (congrArg Strand.mode same :)
theorem framesSame : a.frames = b.frames := (congrArg Strand.frames same :)
theorem pendingSame : a.pending = b.pending := (congrArg Strand.pending same :)
theorem memberSame : a.member = b.member := (congrArg Strand.member same :)
theorem redirectSame : a.redirect = b.redirect := (congrArg Strand.redirect same :)
theorem holdingSame : a.holding = b.holding := (congrArg Strand.holding same :)
theorem completedSame : a.completed = b.completed := (congrArg Strand.completed same :)
theorem originSame : a.origin = b.origin := (congrArg Strand.origin same :)
theorem toSame : a.resultTo = b.resultTo := (congrArg Strand.resultTo same :)
theorem releaseSame : a.resultRelease = b.resultRelease := (congrArg Strand.resultRelease same :)

theorem reachedSame : a.reached = b.reached := by
  funext p
  unfold Strand.reached
  rw [reachSame same]

theorem writesSame : a.writes = b.writes := by
  unfold Strand.writes
  rw [reachSame same]

theorem gotoSame (p : P) : (a.goto p).bare = (b.goto p).bare := by
  have frames := framesSame same
  unfold Strand.goto
  rw [frames]
  split
  · exact alike same
  · exact same

end record

theorem consumes {hs : List ObjId} {p : Place}
    (h : ({ kind := .consume, place := p } : Access).admitted hs = true) :
    ({ kind := .write, place := p } : Access).admitted hs = true := by
  unfold Access.admitted at h ⊢
  cases root : p.root <;> simp [root] at h ⊢
  exact h

theorem closes {hs : List ObjId} {p d : Place} {y : StrandId} {r : Machine P × List Pending}
    (ok : Kernel.close n y hs p d = .ok r) : ({ kind := .consume, place := p } : Access).admitted hs = true := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i defined _ _ _
    exact (Bool.and_eq_true_iff.mp defined).2
  · cases ok
  · cases ok

theorem quietOne (n : Machine P) (act : ActId) : ∀ k ∈ activationEnd n act, SerialJoins.hostKind k = false := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  rfl

theorem lastReturn (h : Like Z K G L b.id m n) (act : ActId) :
    Like Z K G L b.id (m.lastReturn b.id act) (n.lastReturn b.id act) := by
  unfold Machine.lastReturn
  split
  · exact h
  · exact (h.quiet b.id (quietOne m act) (quietOne n act)).drop act

theorem agrees (h : Like Z K G L b.id m n) {p : Place} (z : Z p.root) : PlaceAgrees m.store n.store p := by
  refine ⟨?_, fun q cov => h.get (by rw [(ov_covers_iff.mp cov).1]; exact z)⟩
  have reads := h.reads z
  exact reads.exist.symm

/-- What a row's control uses, for a strand with record `b` at the machine `n`
the row leaves. -/
structure Uses (env : Env) (Z : Root → Prop) (G : StrandId → Bool) (L : Nat) (m n : Machine P) (b : Strand P)
    (f : Frame P) (ctl : Control P) : Prop where
  places : ∀ p ∈ ctl.places, Admits Z b.writes (b.reached p)
  dests : ∀ p ∈ f.dests, Admits Z b.writes (b.reached p)
  own : ∀ name, Z (.binding f.act name)
  children : ∀ i ∈ f.children, (n.strand? i).map (·.resultTo) = (m.strand? i).map (·.resultTo)
  fresh : ∀ j, (n.counts f.origin).started ≤ j → G (f.origin ++ [j]) = false
  level : ctl.serialKind = .launch → f.origin.length ≠ L ∨
    env.overlap f.origin (n.counts f.origin).sites = false
  unique : HandleCount.Unique m.store

theorem ret {results : List Owned} (h : Like Z K G L b.id m n) (same : a.bare = b.bare) (k : K b.id)
    (use : Uses env Z G L m n b f (.ret results))
    (ok : applyControl (env.below (L + 1)) n b f fs (.ret results) accs eff = .next n' e) :
    ∃ m', applyControl (env.below L) m a f fs (.ret results) accs eff = .next m' e ∧
      Like Z K G L b.id m' n' := by
  have bind : ∀ name, PlaceAgrees m.store n.store (Place.binding f.act name) := fun name =>
    agrees h (use.own name)
  cases fs with
  | cons g gs =>
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i joined
    split at ok
    · cases ok
    rename_i sized
    split at ok
    · cases ok
    rename_i free
    split at ok
    · cases ok
    rename_i idle
    split at ok
    case h_2 => cases ok
    rename_i w pairs
    cases ok
    have free' := heldFree use.unique bind free
    obtain ⟨u, pairs', like⟩ := (((h.quiet b.id (quietOne m f.act) (quietOne n f.act)).drop f.act).writes
      (y := b.id) (hs := b.writes) (by
        intro x hx
        split at hx
        · obtain ⟨p, hp, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).1
          rw [← eq]
          exact use.dests p hp
        · cases hx)).lower pairs
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      idSame same, reachedSame same, writesSame same, redirectSame same]
    rw [ite_eq_right joined, ite_eq_right sized, ite_eq_right free', ite_eq_right idle, pairs']
    exact ⟨_, rfl, like.setStrand (alike same) rfl k⟩
  | nil =>
    simp only [applyControl, List.isEmpty_nil, Bool.and_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i joined
    split at ok
    · rename_i root
      cases ok
      simp only [applyControl, List.isEmpty_nil, Bool.and_true, ↓reduceIte, idSame same]
      rw [ite_eq_right joined, ite_eq_left root]
      exact ⟨_, rfl, (h.finish _).emit k _⟩
    rename_i root
    split at ok
    · cases ok
    rename_i sized
    split at ok
    · cases ok
    rename_i free
    have free' := heldFree use.unique bind free
    split at ok
    · rename_i work
      split at ok
      · cases ok
      rename_i context
      split at ok
      case isFalse => cases ok
      rename_i mine
      split at ok
      case h_2 => cases ok
      rename_i walk to rel
      split at ok
      case h_2 => cases ok
      rename_i w made
      cases ok
      obtain ⟨u, made', like⟩ := (h.write (y := b.id) (p := discardedResultPlace f.act)
        (fun _ => use.own _) _).lower made
      simp only [applyControl, List.isEmpty_nil, Bool.and_true, ↓reduceIte, idSame same, writesSame same,
        redirectSame same, toSame same, releaseSame same, memberSame same]
      rw [ite_eq_right joined, ite_eq_right root, ite_eq_right sized, ite_eq_right free', ite_eq_left work,
        ite_eq_right context, ite_eq_left mine]
      simp only [to, rel, made']
      exact ⟨_, rfl, like.setStrand (alike same) rfl k⟩
    · rename_i idle
      cases ok
      simp only [applyControl, List.isEmpty_nil, Bool.and_true, ↓reduceIte, idSame same, redirectSame same,
        toSame same]
      rw [ite_eq_right joined, ite_eq_right root, ite_eq_right sized, ite_eq_right free', ite_eq_right idle]
      exact ⟨_, rfl, (lastReturn h f.act).setStrand (alike same) rfl k⟩

/-- The control of a row is carried out alike at the two levels, where a site
it reaches is not of the level `L` or is not taken. -/
theorem control (h : Like Z K G L b.id m n) (same : a.bare = b.bare) (k : K b.id)
    (use : Uses env Z G L m n b f ctl)
    (ok : applyControl (env.below (L + 1)) n b f fs ctl accs eff = .next n' e) :
    ∃ m', applyControl (env.below L) m a f fs ctl accs eff = .next m' e ∧ Like Z K G L b.id m' n' := by
  have id := idSame same
  have go : ∀ {u v : Machine P} (p : P), Like Z K G L b.id u v →
      Like Z K G L b.id (u.setStrand { a with frames := { f with point := p } :: fs })
        (v.setStrand { b with frames := { f with point := p } :: fs }) := fun p like =>
    like.setStrand (alike same) rfl k
  have goAt : ∀ {u v : Machine P} (p : P), Like Z K G L b.id u v →
      Like Z K G L b.id (u.setStrand { a with id := b.id, frames := { f with point := p } :: fs })
        (v.setStrand { b with frames := { f with point := p } :: fs }) := fun p like =>
    like.setStrand (alike same) rfl k
  have inputs : (env.below L).inputs = (env.below (L + 1)).inputs := rfl
  cases ctl with
  | goto p =>
    simp only [applyControl] at ok ⊢
    cases ok
    exact ⟨_, rfl, go p h⟩
  | call entry args dests resume =>
    simp only [applyControl] at ok ⊢
    rw [h.counts, id]
    cases ok
    exact ⟨_, rfl, (((h.bind _ _).emit k _).setCounts _ _).setStrand (alike same) rfl k⟩
  | ret results => exact ret h same k use ok
  | tail entry args rel =>
    simp only [applyControl] at ok ⊢
    rw [h.counts, reachedSame same, writesSame same, pendingSame same, id]
    split at ok
    · cases ok
    rename_i joined
    split at ok
    · cases ok
    rename_i admits
    cases ok
    rw [ite_eq_right joined, ite_eq_right admits]
    exact ⟨_, rfl, (((h.bind _ _).emit k _).setCounts _ _).setStrand (alike same) rfl k⟩
  | start entry args dest p walk =>
    simp only [applyControl] at ok ⊢
    rw [h.counts, id]
    cases ok
    let child : StrandId := f.origin ++ [(n.counts f.origin).started]
    let begun : Strand P :=
      { id := child, frames := [{ point := entry, act := (child, 0), origin := child }], resultTo := dest,
        resultRelease := walk }
    have free : G begun.id = false := use.fresh _ (Nat.le_refl _)
    exact ⟨_, rfl, ((((h.bind (child, 0) args).push begun free).setCounts f.origin
      { n.counts f.origin with started := (n.counts f.origin).started + 1 }).emit k
        (.start child :: bindEvents (child, 0) args)).setStrand (alike same) rfl k⟩
  | join p =>
    simp only [applyControl] at ok ⊢
    cases ok
    exact ⟨_, rfl, h.setStrand (alike same) rfl k⟩
  | joinOne dest p =>
    rw [joinOne_shape] at ok ⊢
    rw [childOf_alike use.children]
    cases child : childOf n f dest with
    | none =>
      simp only [child] at ok
      cases ok
    | some i =>
      simp only [child] at ok
      cases ok
      exact ⟨_, rfl, h.setStrand (alike same) rfl k⟩
  | overlap entries cells p =>
    have level := use.level rfl
    have base : Like Z K G L b.id (atSite m f.origin) (atSite n f.origin) := by
      unfold atSite
      rw [h.counts]
      exact h.setCounts _ _
    have choice : (env.below L).overlap f.origin (m.counts f.origin).sites =
        (env.below (L + 1)).overlap f.origin (n.counts f.origin).sites := by
      rw [h.counts]
      show (env.overlap _ _ && decide _) = (env.overlap _ _ && decide _)
      rcases level with other | no
      · congr 1
        exact decide_eq_decide.mpr (by omega)
      · simp only [no, Bool.false_and]
    by_cases taken : (env.below (L + 1)).overlap f.origin (n.counts f.origin).sites = true
    · rw [taken_shape taken] at ok
      rw [taken_shape (choice.trans taken)]
      cases ok
      obtain ⟨like, ids⟩ := Like.start (site := (m.counts f.origin).sites) (cells := cells) (r := a.reach)
        (y := b.id) (level.resolve_right fun no => by
          have yes : (env.overlap f.origin (n.counts f.origin).sites && decide (f.origin.length < L + 1)) = true :=
            taken
          rw [no, Bool.false_and] at yes
          cases yes) entries 0 base (by
          intro j le
          unfold atSite at le
          rw [StepWalk.counts_setCounts] at le
          exact use.fresh j le)
      rw [id]
      refine ⟨_, rfl, ?_⟩
      rw [ids, h.counts, reachSame same]
      rw [h.counts, reachSame same] at like
      exact (like.noteLaunch _ _ _).setStrand (alike same) rfl k
    · rw [inOrder_shape taken] at ok
      rw [inOrder_shape (by rw [choice]; exact taken)]
      cases ok
      obtain ⟨like, frames⟩ := Like.inOrder (site := (m.counts f.origin).sites) entries 0 base
      rw [id]
      refine ⟨_, rfl, ?_⟩
      rw [frames, h.counts]
      rw [h.counts] at like
      exact ((like.emit k _).noteLaunch _ _ _).setStrand (alike same) rfl k
  | create kind walk value dest p =>
    simp only [applyControl] at ok ⊢
    rw [h.counts, reachedSame same, writesSame same, id]
    rcases (h.create (y := b.id) (use.places dest List.mem_cons_self) (f.origin, (n.counts f.origin).creations)
      kind walk value).out with ⟨_, er⟩ | ⟨_, _, like, hl, hr⟩
    · simp only [er] at ok
      cases ok
    · simp only [hr] at ok
      cases ok
      simp only [hl]
      exact ⟨_, rfl, goAt p (like.setCounts _ _)⟩
  | share o dest p =>
    simp only [applyControl] at ok ⊢
    rw [reachedSame same, writesSame same, id]
    rcases (h.share (y := b.id) (use.places dest List.mem_cons_self) o).out with ⟨_, er⟩ | ⟨_, _, like, hl, hr⟩
    · simp only [er] at ok
      cases ok
    · simp only [hr] at ok
      cases ok
      simp only [hl]
      exact ⟨_, rfl, goAt p like⟩
  | close handle dest p =>
    have at_ := use.places handle List.mem_cons_self
    simp only [applyControl] at ok ⊢
    rw [reachedSame same, writesSame same, pendingSame same, id]
    rcases (h.close (y := b.id) (hs := b.writes) (p := b.reached handle) (d := b.reached dest)
      fun adm => at_ (consumes adm)).out with ⟨_, er⟩ | ⟨_, _, ps, like, hl, hr⟩
    · simp only [er] at ok
      cases ok
    · have get := h.get (at_ (consumes (closes hr)))
      simp only [hr] at ok
      cases ok
      simp only [hl, get]
      exact ⟨_, rfl, like.setStrand (alike same) rfl k⟩
  | scopeExit ends rel p =>
    simp only [applyControl] at ok ⊢
    rw [reachedSame same, writesSame same, pendingSame same, id]
    split at ok
    case isFalse => cases ok
    rename_i admits
    cases ok
    rw [ite_eq_left admits]
    refine ⟨_, rfl, Like.setStrand ?_ (alike same) rfl k⟩
    cases (ends.map (Root.binding f.act)).isEmpty
    · exact h.emit k _
    · exact h
  | atomicBegin o hd p =>
    simp only [applyControl] at ok ⊢
    rw [reachSame same, id]
    split at ok
    · cases ok
    rename_i none
    rw [ite_eq_right none]
    rcases (h.beginAll (y := b.id) (hd.held o)).out with ⟨_, er⟩ | ⟨_, _, like, hl, hr⟩
    · simp only [er] at ok
      cases ok
    · simp only [hr] at ok
      cases ok
      simp only [hl]
      exact ⟨_, rfl, like.setStrand (alike same) rfl k⟩
  | atomicEnd p =>
    simp only [applyControl] at ok ⊢
    rw [holdingSame same, pendingSame same, id]
    rcases (h.complete (y := b.id) b.holding).out with ⟨_, er⟩ | ⟨_, _, ps, like, hl, hr⟩
    · simp only [er] at ok
      cases ok
    · simp only [hr] at ok
      cases ok
      simp only [hl]
      exact ⟨_, rfl, like.setStrand (alike same) rfl k⟩
  | host fn args waits dest writes p =>
    cases waits with
    | true =>
      simp only [applyControl, ↓reduceIte] at ok ⊢
      rw [h.counts, memberSame same, id]
      split at ok
      · cases ok
      rename_i context
      cases ok
      rw [ite_eq_right context]
      exact ⟨_, rfl, ((h.setCounts _ _).emit k _).setStrand (alike same) rfl k⟩
    | false =>
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at ok ⊢
      rw [h.counts, reachedSame same, writesSame same, id, inputs]
      rcases (((h.setCounts f.origin { n.counts f.origin with hostCalls := (n.counts f.origin).hostCalls + 1 }).emit k
        [.hostNow fn args (n.counts f.origin).hostCalls
          ((env.below (L + 1)).inputs.hostOutcome f.origin (n.counts f.origin).hostCalls)
          (((writes.map b.reached).zip
            ((env.below (L + 1)).inputs.hostWrites f.origin (n.counts f.origin).hostCalls)).map Prod.snd)
          accs]).writes (y := b.id) (hs := b.writes)
        (ps := (writes.map b.reached).zip
          ((env.below (L + 1)).inputs.hostWrites f.origin (n.counts f.origin).hostCalls)) (by
          intro x hx
          obtain ⟨q, hq, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).1
          rw [← eq]
          exact use.places q (List.mem_cons_of_mem _ hq))).out with ⟨_, er⟩ | ⟨u, v, like, hl, hr⟩
      · dsimp only at er
        simp only [er] at ok
        cases ok
      · dsimp only at hl hr
        simp only [hr] at ok
        simp only [hl]
        rcases (like.write (y := b.id) (use.places dest List.mem_cons_self)
          ((env.below (L + 1)).inputs.hostOutcome f.origin (n.counts f.origin).hostCalls)).out with
          ⟨_, er⟩ | ⟨u', _, like, hl, hr⟩
        · simp only [er] at ok
          cases ok
        · simp only [hr] at ok
          cases ok
          simp only [hl]
          exact ⟨_, rfl, goAt p like⟩
  | input dest p =>
    simp only [applyControl] at ok ⊢
    rw [h.counts, reachedSame same, writesSame same, id, inputs]
    rcases (h.write (y := b.id) (use.places dest List.mem_cons_self)
      ((env.below (L + 1)).inputs.inputValue f.origin (n.counts f.origin).inputs)).out with
      ⟨_, er⟩ | ⟨u, _, like, hl, hr⟩
    · simp only [er] at ok
      cases ok
    · simp only [hr] at ok
      cases ok
      simp only [hl]
      exact ⟨_, rfl, goAt p (like.setCounts _ _)⟩
  | endExecution fn args status dest =>
    simp only [applyControl] at ok ⊢
    rw [h.counts, memberSame same, id]
    split at ok
    · cases ok
    rename_i context
    cases ok
    rw [ite_eq_right context]
    exact ⟨_, rfl, ((h.finish _).emit k _).setCounts _ _⟩

/-! ## The other steps -/

/-- What an owed step uses. -/
def Owes (Z : Root → Prop) (n : Machine P) : Pending → Prop
  | .release p _ => Z p.root
  | .endOfLife o r => (∀ ob, n.obj? o = some ob → Z (ob.kind.root o)) ∧ ∀ p, r = some p → Z p.root
  | .drop act => ∀ name, Z (.binding act name)

/-- A step the strand owes is taken alike. -/
theorem owed {p : Pending} (h : Like Z K G L b.id m n) (same : a.bare = b.bare) (k : K b.id) (use : Owes Z n p)
    (us : HandleCount.Unique m.store) (un : HandleCount.Unique n.store) (ok : pendingStep n b p = .next n' e) :
    ∃ m', pendingStep m a p = .next m' e ∧ Like Z K G L b.id m' n' := by
  have id := idSame same
  cases p with
  | release p walk =>
    simp only [pendingStep] at ok ⊢
    rw [h.get use, pendingSame same, id]
    rcases (h.release (y := b.id) use walk).out with ⟨_, er⟩ | ⟨_, _, ps, like, hl, hr⟩
    · simp only [er] at ok
      cases ok
    · simp only [hr] at ok
      cases ok
      simp only [hl]
      exact ⟨_, rfl, like.setStrand (alike same) rfl k⟩
  | endOfLife o r =>
    simp only [pendingStep] at ok ⊢
    rw [pendingSame same, id]
    rcases (h.life (y := b.id) (y' := b.id) (fun _ => use.1) use.2).out with ⟨_, er⟩ | ⟨_, _, ps, like, hl, hr⟩
    · simp only [er] at ok
      cases ok
    · simp only [hr] at ok
      cases ok
      simp only [hl]
      exact ⟨_, rfl, like.setStrand (alike same) rfl k⟩
  | drop act =>
    have clean := PendingStep.workAgrees us un (fun name => h.roots _ (use name)) (PendingStep.dropClean ok)
    simp only [pendingStep, PendingStep.dropClean ok, Bool.false_eq_true, ↓reduceIte] at ok
    simp only [pendingStep, clean, Bool.false_eq_true, ↓reduceIte]
    rw [pendingSame same, framesSame same, completedSame same, id]
    cases ok
    exact ⟨_, rfl, ((h.quiet b.id (quietOne m act) (quietOne n act)).drop act).setStrand (alike same) rfl k⟩

/-- A step of a begun atomic statement is taken alike, where the words and,
at the point, the object's state and the places its test reads are. -/
theorem atomic {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} (h : Like Z K G L b.id m n)
    (same : a.bare = b.bare) (k : K b.id) (words : ∀ w, Z (.word w))
    (free : (hd.held o).any (fun i => n.strands.any fun x => x.id != b.id && x.holding.contains i) = false →
      (hd.held o).any (fun i => m.strands.any fun x => x.id != b.id && x.holding.contains i) = false)
    (tested : ∀ t reads,
      (hd.held o).any (fun i => n.strands.any fun x => x.id != b.id && x.holding.contains i) = false →
      hd.words[seen.length]? = none →
      evalTest (hd.held o) (hd.test (seen.map (·.1))) n.store [] = .ok (t, reads) → ∀ r ∈ reads, Z r.place.root)
    (roots : ∀ r, (m.store.root? r).isSome = true → m.store.rootExists r = true)
    (ok : atomicStep n b o hd seen next = .next n' e) :
    ∃ m', atomicStep m a o hd seen next = .next m' e ∧ Like Z K G L b.id m' n' := by
  have id := idSame same
  simp only [atomicStep] at ok ⊢
  rw [id]
  cases word : hd.words[seen.length]? with
  | some p =>
    simp only [word] at ok ⊢
    split at ok
    case h_2 => cases ok
    rename_i w v root defined get
    cases ok
    have at_ : Z p.root := by
      rw [root]
      exact words w
    have defined' := (h.reads at_).defined (acc := { kind := .read, place := p }) defined
    simp only [root, defined', h.get at_, get, h.objects]
    exact ⟨_, rfl, (h.emit k _).setStrand (alike same) rfl k⟩
  | none =>
    simp only [word] at ok ⊢
    split at ok
    · cases ok
    rename_i alone
    have alone' : (hd.held o).any (fun i => n.strands.any fun x => x.id != b.id && x.holding.contains i) = false :=
      Bool.eq_false_iff.mpr alone
    rw [ite_eq_right (Bool.eq_false_iff.mp (free alone'))]
    cases test : evalTest (hd.held o) (hd.test (seen.map (·.1))) n.store [] with
    | error w =>
      simp only [test] at ok
      cases ok
    | ok res =>
      obtain ⟨t, reads⟩ := res
      have places := tested t reads alone' word test
      have below := (Guards.evalTest_same roots test fun r hr v look => by
        rw [h.get (places r hr)]
        exact look).2
      simp only [test] at ok
      simp only [below]
      cases t with
      | true =>
        simp only at ok ⊢
        cases ok
        exact ⟨_, rfl, (h.emit k _).setStrand (gotoSame (alike same) next) (StepWalk.goto_id _ _) k⟩
      | false =>
        simp only [h.objects] at ok ⊢
        split at ok
        · rename_i claimed
          cases ok
          rw [ite_eq_left claimed]
          exact ⟨_, rfl, h.setStrand (alike same) rfl k⟩
        · cases ok

/-- Where the statement waits above it waits below, where an object held above
is held below. -/
theorem atomicWaits {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} {r : Wait}
    (h : Like Z K G L b.id m n) (same : a.bare = b.bare)
    (held : (hd.held o).any (fun i => n.strands.any fun x => x.id != b.id && x.holding.contains i) = true →
      (hd.held o).any (fun i => m.strands.any fun x => x.id != b.id && x.holding.contains i) = true)
    (tested : ∀ t reads,
      (hd.held o).any (fun i => n.strands.any fun x => x.id != b.id && x.holding.contains i) = false →
      hd.words[seen.length]? = none →
      evalTest (hd.held o) (hd.test (seen.map (·.1))) n.store [] = .ok (t, reads) → ∀ r ∈ reads, Z r.place.root)
    (roots : ∀ r, (m.store.root? r).isSome = true → m.store.rootExists r = true)
    (waits : atomicStep n b o hd seen next = .stop (.waits r)) :
    ∃ r', atomicStep m a o hd seen next = .stop (.waits r') := by
  have id := idSame same
  simp only [atomicStep] at waits ⊢
  rw [id]
  cases word : hd.words[seen.length]? with
  | some p =>
    simp only [word] at waits
    split at waits <;> cases waits
  | none =>
    simp only [word] at waits ⊢
    by_cases busy : (hd.held o).any (fun i => m.strands.any fun x => x.id != b.id && x.holding.contains i) = true
    · rw [ite_eq_left busy]
      exact ⟨_, rfl⟩
    have alone : ¬ (hd.held o).any (fun i => n.strands.any fun x => x.id != b.id && x.holding.contains i) = true :=
      fun e => busy (held e)
    rw [ite_eq_right alone] at waits
    rw [ite_eq_right busy]
    cases test : evalTest (hd.held o) (hd.test (seen.map (·.1))) n.store [] with
    | error w =>
      simp only [test] at waits
      cases waits
    | ok res =>
      obtain ⟨t, reads⟩ := res
      have places := tested t reads (Bool.eq_false_iff.mpr alone) word test
      have below := (Guards.evalTest_same roots test fun r hr v look => by
        rw [h.get (places r hr)]
        exact look).2
      simp only [test] at waits
      simp only [below]
      cases t with
      | true =>
        simp only at waits
        cases waits
      | false =>
        simp only [h.objects] at waits ⊢
        split at waits
        · cases waits
        · rename_i claimed
          rw [ite_eq_right claimed]
          exact ⟨_, rfl⟩

/-- A waiting host call's resumption is taken alike. -/
theorem resumed {dest : Place} {next : P} {v : Held} {j : Nat} (h : Like Z K G L b.id m n)
    (same : a.bare = b.bare) (k : K b.id) (at_ : Admits Z b.writes (b.reached dest))
    (ok : lifecycleWrite (n.emit b.id [.hostResume j]) b.id b.writes (b.reached dest) v = .ok n') :
    ∃ m', lifecycleWrite (m.emit b.id [.hostResume j]) b.id b.writes (b.reached dest) v = .ok m' ∧
      Like Z K G L b.id (m'.setStrand (Strand.goto { a with mode := .run } next))
        (n'.setStrand (Strand.goto { b with mode := .run } next)) := by
  obtain ⟨u, ok', like⟩ := ((h.emit k [.hostResume j]).write (y := b.id) at_ v).lower ok
  exact ⟨u, ok', like.setStrand (gotoSame (alike same) next) (StepWalk.goto_id _ _) k⟩

/-- A join is taken alike where it waits for no member of an open site. -/
theorem joined {ids : List StrandId} {cells : List Cell} {next : P} {n₁ n₂ : Machine P}
    (h : Like Z K G L b.id m n) (same : a.bare = b.bare) (k : K b.id) (known : ∀ i ∈ ids, K i)
    (targets : ∀ cl ∈ joinedParts n.store (ids.map fun i => (i, 0)) 0 cells, Admits Z b.reach.writeHolding (cl.cell.redirectBy b.reach.redirect))
    (copies : cells ≠ [] → ∀ i ∈ ids, ∀ name, Z (.binding (i, 0) name))
    (dests : ∀ i ∈ ids, ∀ x d, n.strand? i = some x → x.resultTo = some d →
      Admits Z b.reach.writeHolding (d.redirectBy b.reach.redirect))
    (reduces : reduceCells (n.emit b.id (ids.map EvKind.join)) b.id b.reach (ids.map fun i => (i, 0)) 0 cells =
      .ok n₁)
    (results : joinResults n₁ b.id b.reach ids = .ok n₂) :
    ∃ m₁ m₂,
      reduceCells (m.emit b.id (ids.map EvKind.join)) b.id b.reach (ids.map fun i => (i, 0)) 0 cells = .ok m₁ ∧
      joinResults m₁ b.id b.reach ids = .ok m₂ ∧
      Like Z K G L b.id
        (((m₂.emit b.id ((ids.map fun i => (i, 0)).flatMap (activationEnd m₂))).dropActivations
          (ids.map fun i => (i, 0))).setStrand (Strand.goto { a with mode := .run } next))
        (((n₂.emit b.id ((ids.map fun i => (i, 0)).flatMap (activationEnd n₂))).dropActivations
          (ids.map fun i => (i, 0))).setStrand (Strand.goto { b with mode := .run } next)) := by
  have joins : ∀ k ∈ ids.map EvKind.join, SerialJoins.hostKind k = false := by
    intro k hk
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
    rfl
  have first := h.quiet b.id joins joins
  obtain ⟨m₁, run₁, like₁⟩ : ∃ m₁, reduceCells (m.emit b.id (ids.map EvKind.join)) b.id b.reach
      (ids.map fun i => (i, 0)) 0 cells = .ok m₁ ∧ Like Z K G L b.id m₁ n₁ := by
    cases cells with
    | nil =>
      rw [reduceCells_nil] at reduces
      cases reduces
      exact ⟨_, reduceCells_nil _ _ _ _ _, first⟩
    | cons cl cells =>
      refine (first.reduces (y := b.id) (by rw [FrameStep.emit_store]; exact targets) fun act ha name => ?_).lower reduces
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact copies (by simp) i hi name
  have strands : n₁.strands = n.strands :=
    (StrandOrigins.calm_reduceCells reduces).1.trans (Machine.emit_strands _ _ _)
  obtain ⟨m₂, run₂, like₂⟩ := (like₁.results (y := b.id) (r := b.reach) known (by
    intro i hi x d look to
    rw [StrandOrigins.strand?_same strands] at look
    exact dests i hi x d look to)).lower results
  exact ⟨m₁, m₂, run₁, run₂, ((like₂.quiet b.id (quiet_end m₂ _) (quiet_end n₂ _)).drops _).setStrand
    (gotoSame (alike same) next) (StepWalk.goto_id _ _) k⟩

end Kernel.SerialStep
