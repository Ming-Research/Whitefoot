import Whitefoot.ConcurrencyProof.ReplayKeep
import Whitefoot.ConcurrencyProof.ReplayAdvance
import Whitefoot.ConcurrencyProof.SoloHeld
import Whitefoot.ConcurrencyProof.ObjectRoots

/-! # The child's row beside the starter's, at a position of the replay (#1615)

`rowMatched` runs the two rows of one paired step of the replay side by side
(`ReplayRows.rowPair`) and gives the relation of their stores (`Paired`). A
read of the child's finds the value the starter's finds at the place it stands
for:

* under a copy, the target holds what the copy holds;
* a binding, a constant, the state the statement around the site holds and an
  object born in the child's subtree are compared places, which agree at each
  later access of the child's (`Setting.ahead`);
* a word the child reads was born in its subtree (`SoloRow`);
* the frozen value of an older object is as at the launch on the child's side
  and as at `q` on the starter's (`olderFrozen`): it lives at both ends, and
  since a step alone creates objects of its own origin only, it had a record
  at both starts, so `FrozenRootKept` keeps its root on both paths.

The facts the control of the step rests on follow: a new activation is new to
the launch and the targets (`youngAt`), a new object is none the statement
around the site holds (`outAt`), and each destination of a frame names no copy
while the child's bottom frame has none (`destsAt`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay.
-/

namespace Kernel
namespace ReplayMatch

open ReplayEdits ReplayRows ReplayKeep

section Rows
variable {P : Type}

/-! ## What a row's accesses are admitted under -/

theorem admitted_mono {x : Access} {hs hs' : List ObjId} (sub : ∀ o ∈ hs, o ∈ hs')
    (h : x.admitted hs = true) : x.admitted hs' = true := by
  unfold Access.admitted at h ⊢
  cases hr : x.place.root with
  | state o =>
    simp only [hr] at h ⊢
    exact List.contains_iff_mem.mpr (sub o (List.contains_iff_mem.mp h))
  | binding a k => rfl
  | constant c =>
    simp only [hr] at h ⊢
    exact h
  | frozen o =>
    simp only [hr] at h ⊢
    exact h
  | word o =>
    simp only [hr] at h ⊢
    exact h

theorem writeHolding_sub (r : StrandReach) : ∀ o ∈ r.writeHolding, o ∈ r.holding := by
  intro o h
  unfold StrandReach.writeHolding at h
  split at h
  · cases h
  · exact h

theorem growAdmitted {acc ys : List RowEvent} {a : Access} {hs : List ObjId}
    (old : ∀ x ∈ RowEvent.accesses acc, x.admitted hs = true) (adm : a.admitted hs = true)
    (single : RowEvent.accesses ys = [a]) :
    ∀ x ∈ RowEvent.accesses (acc ++ ys), x.admitted hs = true := by
  intro x hx
  rw [ChildWrites.accesses_append, single] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact old x hx
  · rw [List.mem_singleton.mp hx]
    exact adm

/-- Every access of a row is admitted under the objects its strand holds. -/
theorem rowAdmittedFrom (r : StrandReach) (row : Row P) {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control P} (h : execRow r row s acc = .ok s' evs ctl)
    (old : ∀ x ∈ RowEvent.accesses acc, x.admitted r.holding = true) :
    ∀ x ∈ RowEvent.accesses evs, x.admitted r.holding = true := by
  have up : ∀ {a : Access} {t : Store}, a.defined t r.writeHolding = true → a.admitted r.holding = true :=
    fun d => admitted_mono (writeHolding_sub r) (ChildWrites.defined_admitted d)
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      exact ih _ h (growAdmitted old (ChildWrites.defined_admitted hd) (ChildWrites.accesses_single _ _))
    · cases h
  | consume p k mark ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ _ hd _ _
      exact ih _ h (growAdmitted old (up hd) (ChildWrites.accesses_single _ _))
    · cases h
  | write p v next ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      exact ih h (growAdmitted old (up hd) (ChildWrites.accesses_ofWrite _ _ _))
    · cases h
  | claim p f k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      split at h
      · exact ih _ h (growAdmitted old (up hd) (ChildWrites.accesses_single _ _))
      · split at h
        · exact ih _ h (growAdmitted old (up hd) (ChildWrites.accesses_single _ _))
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; exact old

/-- A write a strand may make reaches a free root, where each word it claims
was born in the child's subtree. -/
theorem free_of_admitted {z : StrandId} {x : Access} {hs : List ObjId} (adm : x.admitted hs = true)
    (wr : x.writes = true) (words : ∀ o, x.place.root = .word o → z <+: o.1) :
    Free z hs x.place.root := by
  intro o
  refine ⟨fun h => .inr ?_, ?_⟩
  · unfold Access.admitted at adm
    simp only [h] at adm
    exact List.contains_iff_mem.mp adm
  · rintro (h | h)
    · unfold Access.admitted at adm
      simp only [h] at adm
      refine absurd wr ?_
      unfold Access.writes bne
      rw [adm]
      decide
    · exact words o h

theorem word_shared {x : Access} {hs : List ObjId} (adm : x.admitted hs = true) {o : ObjId}
    (root : x.place.root = .word o) : x.shared = true := by
  unfold Access.admitted at adm
  unfold Access.shared
  simp only [root, Bool.or_eq_true, Bool.and_eq_true] at adm ⊢
  exact adm.imp id And.right

/-- An access that consumes nothing the machine cleans up is no object's
release. -/
theorem no_release {m : Machine P} {i : Nat} {e : Event} {x : Access} (found : m.trace[i]? = some e)
    (kind : e.kind = .access x) (clean : x.kind = .consume → m.cleanupObject? x.place = none) :
    m.objectReleaseAt i = false := by
  unfold Machine.objectReleaseAt
  split
  · rename_i s p origin found'
    have same := Option.some.inj (found.symm.trans found')
    subst same
    have k : EvKind.access ⟨.consume, p, false, false⟩ = .access x := kind
    cases k
    rw [clean rfl]
    rfl
  · rfl

/-- Two machines, one of whose traces extends the other's. -/
theorem trace_prefix {a d : Machine P} (h : a.trace.toList <+: d.trace.toList) {i : Nat} {e : Event}
    (found : a.trace[i]? = some e) : d.trace[i]? = some e := by
  obtain ⟨es, eq⟩ := h
  exact trace_old eq.symm found

/-! ## The destinations of a strand's frames -/

/-- The bottom frame has no destination. -/
def Bottom : List (Frame P) → Prop
  | [] => True
  | [g] => g.dests = []
  | _ :: g :: gs => Bottom (g :: gs)

theorem Bottom.under : ∀ (pre : List (Frame P)) (g : Frame P) (gs : List (Frame P)),
    Bottom (g :: gs) → Bottom (pre ++ g :: gs)
  | [], _, _, h => h
  | [_], _, _, h => h
  | _ :: x :: xs, g, gs, h => Bottom.under (x :: xs) g gs h

/-- Each destination of a strand's frames names no copy, and its bottom frame
has none. -/
structure Dests (t : Strand P) : Prop where
  plain : ∀ g ∈ t.frames, ∀ d ∈ g.dests, d.outsideCopies = true
  bottom : Bottom t.frames

theorem orderedFrames_dests (o : StrandId) :
    ∀ (d : Nat) (es : List (P × List (String × Held))),
      ∀ g ∈ ReplayEffects.orderedFrames o d es, g.dests = []
  | _, [] => by simp [ReplayEffects.orderedFrames]
  | d, (entry, _) :: rest => by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hm
    · rfl
    · exact orderedFrames_dests o (d + 1) rest g hm

/-- The frames an effect leaves end with one of the running frame's
destinations; the others' are named by the control. -/
theorem effect_dests {f : Frame P} {c : Counts} {ctl : Control P} {E : ReplayEffects.ControlEffect P}
    (shape : ReplayEffects.controlEffect f c ctl = some E) (names : ctl.outsideCopies = true) :
    ∃ pre h, E.top = pre ++ [h] ∧ h.dests = f.dests ∧
      ∀ g ∈ pre, ∀ d ∈ g.dests, d.outsideCopies = true := by
  simp only [Control.outsideCopies, Bool.and_eq_true] at names
  have all := List.all_eq_true.mp names.1
  have one : ∀ h : Frame P, h.dests = f.dests → ∃ pre h', [h] = pre ++ [h'] ∧ h'.dests = f.dests ∧
      ∀ g ∈ pre, ∀ d ∈ g.dests, d.outsideCopies = true :=
    fun h e => ⟨[], h, rfl, e, fun g hg => by cases hg⟩
  cases ctl
  case host fn args waits dest writes next =>
    cases waits
    · obtain rfl := Option.some.inj shape
      exact one _ rfl
    · cases shape
  case call entry args dests resume =>
    obtain rfl := Option.some.inj shape
    refine ⟨[_], _, rfl, rfl, ?_⟩
    intro g hg d hd
    rw [List.mem_singleton.mp hg] at hd
    exact all d (List.mem_append_left _ hd)
  case overlap members cells next =>
    obtain rfl := Option.some.inj shape
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro g hg d hd
    rw [orderedFrames_dests _ _ _ g hg] at hd
    cases hd
  case goto => obtain rfl := Option.some.inj shape; exact one _ rfl
  case tail => obtain rfl := Option.some.inj shape; exact one _ rfl
  case create => obtain rfl := Option.some.inj shape; exact one _ rfl
  case share => obtain rfl := Option.some.inj shape; exact one _ rfl
  case scopeExit => obtain rfl := Option.some.inj shape; exact one _ rfl
  case input => obtain rfl := Option.some.inj shape; exact one _ rfl
  all_goals cases shape

/-- A step of the child alone keeps its destinations. -/
theorem destsStep {C : Type} [Code C P] {c : C} {env : Env} {x x' : Machine P} {z : StrandId}
    {t : Strand P} (look : x.strand? z = some t) (mode : t.mode = .run)
    (ok : ReplayControl.ChildRecord z t) (D : Dests t) (rows : SoloRow c env x z)
    (names : CopyNamesApart c x z) (step : stepBy c env.solo x z = some x') :
    ∃ t', x'.strand? z = some t' ∧ Dests t' := by
  have tid := ReplaySteps.foundId look
  cases hp : t.pending with
  | cons p ps =>
    obtain ⟨n, e, owed, rfl⟩ := ReplaySteps.pendingNext step look hp
    rcases ReplaySteps.pending_strands owed with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
    · exact ⟨_, ReplaySteps.found look (by exact tid) eq, ⟨D.plain, D.bottom⟩⟩
    · exact ⟨_, ReplaySteps.found look (by exact tid) eq, ⟨D.plain, D.bottom⟩⟩
  | nil =>
    cases hf : t.frames with
    | nil => exact absurd hf (ok.frames (ReplayControl.active_of_step step look))
    | cons f fs =>
      obtain ⟨store, evs, ctl, m₂, e, row, move, rfl⟩ := ReplaySteps.rowNext step look hp mode hf
      obtain ⟨now, _, _, notEnd⟩ := rows t f fs store evs ctl look mode hp hf row
      have plain := ReplayPlaces.checkedControl (names t f fs store evs ctl look mode hp hf row)
      have found : ∀ X : Strand P,
          m₂.strands = Strands.setL (ReplaySteps.rowMachine x t.id store evs).strands X → X.id = t.id →
          (commit m₂ e).strand? z = some X := by
        intro X eq id
        rw [ReplaySteps.rowMachine_strands] at eq
        exact ReplaySteps.found look (id.trans tid) eq
      have dests := D.plain
      have bottom := D.bottom
      rw [hf] at dests bottom
      by_cases isRet : ∃ r, ctl = .ret r
      · obtain ⟨r, rfl⟩ := isRet
        rcases ReplaySteps.ret_member (st := { t with steps := t.steps + 1 }) ok.member move with
            same | ⟨_, res, eq⟩ | ⟨g, rest, eqc, eq⟩
        · rw [ReplaySteps.rowMachine_strands] at same
          exact ⟨t, (ReplayControl.strand?_congr same z).trans look, D⟩
        · exact ⟨_, found _ eq rfl, ⟨fun g hg => (by cases hg), trivial⟩⟩
        · subst eqc
          exact ⟨_, found _ eq rfl, ⟨fun g' hg => dests g' (List.mem_cons_of_mem _ hg), bottom⟩⟩
      · obtain ⟨E, hE⟩ := ReplayEffects.controlEffect_some f
          ((ReplaySteps.rowMachine x t.id store evs).counts f.origin) now notEnd
          (fun r h => isRet ⟨r, h⟩)
        obtain ⟨strands, _⟩ := ReplayEffects.local_moves (env := env.solo) (fun _ _ => rfl) hE move
        obtain ⟨pre, h, top, last, named⟩ := effect_dests hE plain
        refine ⟨_, found _ strands rfl, ⟨?_, ?_⟩⟩
        · intro g hg d hd
          have hg : g ∈ E.top ++ fs := hg
          rw [top] at hg
          rcases List.mem_append.mp hg with hg | hg
          · rcases List.mem_append.mp hg with hg | hg
            · exact named g hg d hd
            · rw [List.mem_singleton.mp hg, last] at hd
              exact dests f List.mem_cons_self d hd
          · exact dests g (List.mem_cons_of_mem _ hg) d hd
        · show Bottom (E.top ++ fs)
          cases fs with
          | nil =>
            rw [List.append_nil, top]
            exact Bottom.under pre h [] (last.trans bottom)
          | cons g gs => exact Bottom.under E.top g gs bottom

end Rows

section Given
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
  {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-! ## The child's launch -/

/-- The child at its launch: one frame, the object the starter's statement
holds, and an activation new to the launch. -/
theorem launched
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ∃ child : Strand P, b.start.strand? z = some child ∧
      (∃ entry, child.frames = [{ point := entry, act := (z, 0), origin := z }]) ∧
      child.reach.holding = b.starter.reach.holding ∧ (z, 0) ∉ b.before.store.acts := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp given.input.child
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [given.launch.size] at lt
  obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[j]? = some (entry, args) :=
    ⟨b.entries[j].1, b.entries[j].2, List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := given.launch.stack
  obtain ⟨_, _, _, _, before, _, _, _, ⟨child, look, _, frames, _, _, _, _, _, _, holding, _⟩, _⟩ :=
    indexed j z entry args hj ha
  exact ⟨child, look, ⟨entry, frames⟩, holding, before⟩

theorem toLaunch
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    Reaches c env (Machine.start c) b.start := by
  obtain ⟨reach, _, _, _, _, _, _, step, _⟩ := given.ready.wait.launch
  exact Lineage.append reach (.step _ _ _ (.strand b.starter.id) step (.refl _))

/-- The object the statement around the site holds lives along the child's
actual run. -/
theorem heldAlive
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u₀ : Machine P} (path : StepsAlone c env.solo z (fun _ => True) b.start u₀) :
    ∀ o ∈ current.reach.holding, ∃ ob, u₀.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨_, birth, _, _⟩ := ReplaySides.childBirth given
  obtain ⟨t₀, look₀, none₀, along⟩ := SoloHeld.keptAlong given.facts given.ready.live birth
  obtain ⟨child, look, _, reach, _⟩ := launched given
  have within : t₀.within = current.reach.holding := by
    have same : child = t₀ := Option.some.inj (look.symm.trans look₀)
    rw [given.input.running.2.2.2.2, ← reach, same]
    simp [Strand.reach, none₀]
  intro o ho
  exact ((along u₀ path).inherited o (by rw [within]; exact ho)).1

/-- The same along its run from varied copies. -/
theorem heldVaried
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u) :
    ∀ o ∈ current.reach.holding, ∃ ob, u.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, _, _, _, objects₀, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal begun
  intro o ho
  obtain ⟨ob, hob, hl⟩ := heldAlive given path₀ o ho
  refine ⟨ob, ?_, hl⟩
  unfold Machine.obj? at hob ⊢
  rw [← objects₀]
  exact hob

theorem viewAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u) :
    ReplayKeep.View b z v current u := by
  obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨_, _, _, _, _, _, _, _, seen, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal given.input.isolated
  have grown : ({ b.start with store := varied } : Machine P).trace.toList <+: u.trace.toList :=
    ReplaySides.grows begun (ReplayCleanup.variedInv given)
  refine ⟨⟨(given.facts.sites b given.ready.wait.launch).1.1, ReplayCleanup.targetRoots given⟩, ?_, ?_⟩
  · have l := grown.length_le
    simpa using l
  · intro e he x kind i cl hi
    exact seen e he x kind i cl hi

/-! ## What a new activation and a new object are new to -/

/-- No target is a binding of an activation of the child's subtree. -/
theorem targetsOff
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    (entry : ∀ a : ActId, z <+: a.1 → a ∈ q.store.acts → a = (z, 0)) {a : ActId} (pre : z <+: a.1) :
    ∀ cl ∈ b.cells, ∀ name, (b.starter.reached cl.cell).root ≠ .binding a name := by
  intro cl mem name hr
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have atQ := FrameStep.placeExists_root (given.input.copies i cl hi).1
  rw [hr] at atQ
  have first := entry a pre (List.contains_iff_mem.mp atQ)
  obtain ⟨_, _, _, _, absent⟩ := launched given
  obtain ⟨_, _, _, _, _, ⟨_, row⟩, _⟩ := given.ready.wait.launch
  have hw : ({ kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect } : Access) ∈
      cl.reductionAccesses b.starter.reach := by
    unfold Cell.reductionAccesses
    cases cl.family <;> simp
  have d : Access.defined { kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect }
      b.store b.starter.writes = true := by
    simpa [Access.writes] using
      (((given.facts.sites b given.ready.wait.launch).1.2 cl mem).2 _ hw).2.1
  have place : b.store.placeExists (b.starter.reached cl.cell) = true := defined_exists d
  have root := FrameStep.placeExists_root place
  rw [hr, first] at root
  have began : (z, 0) ∈ b.store.acts := List.contains_iff_mem.mp root
  rw [(PlaceFrame.rowFrame row).1] at began
  exact absent began

theorem allocatedAlong {env' : Env} {s : StrandId} {inside : Machine P → Prop} {a d : Machine P}
    (path : StepsAlone c env' s inside a d) (inv : FrameStep.Inv a) {act : ActId}
    (h : FrameStep.Allocated a act) : FrameStep.Allocated d act := by
  revert inv h
  induction path with
  | refl => exact fun _ h => h
  | step x y w _ move _ ih =>
    intro inv h
    have rel := FrameStep.stepAt_rel (src := .strand s) inv move
    exact ih rel.now ⟨Nat.lt_of_lt_of_le h.1 (rel.grow act.1).1,
      FrameStep.reservedGrow h.2 fun y => (rel.grow y).2⟩

theorem youngAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    (entry : ∀ a : ActId, z <+: a.1 → a ∈ q.store.acts → a = (z, 0)) {u : Machine P}
    (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u) :
    ∀ act, ¬ FrameStep.Allocated u act → z <+: act.1 → Young b z act := by
  obtain ⟨_, birth, _, _⟩ := ReplaySides.childBirth given
  have inv := (ReplayCleanup.birthSafe birth).2
  have along : ∀ act ∈ b.start.store.acts, FrameStep.Allocated u act := by
    intro act mem
    have h : FrameStep.Allocated ({ b.start with store := varied } : Machine P) act := inv.acts act mem
    exact allocatedAlong begun (ReplayCleanup.variedInv given) h
  intro act new pre
  exact ⟨fun e => new (by rw [e]; exact along _ (ReplayCleanup.startActs given)),
    fun mem => new (along _ mem), targetsOff given entry pre⟩

theorem outAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u)
    (o : StrandId) : ((o, (u.counts o).creations) : ObjId) ∉ current.reach.holding := by
  intro mem
  obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, _, _, origins, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal begun
  obtain ⟨ob, found, _⟩ := heldAlive given path₀ _ mem
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have valid := (ObjectPlaces.along law (ObjectPlaces.along law
    (ObjectPlaces.initial c (o := (o, (u.counts o).creations)) (r := .frozen (o, (u.counts o).creations))
      (.inl rfl)) (toLaunch given)).1 path₀.reaches).1
  have bound := valid.bound ((ObjectPlaces.life_ne _ _).mpr (by rw [found]; simp))
  have same : u₀.counts o = u.counts o := by
    unfold Machine.counts
    rw [origins]
  have lt : (u.counts o).creations < (u₀.counts o).creations := bound
  rw [same] at lt
  omega

/-- The destinations of the child's frames at each machine of its run. -/
theorem destsAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u)
    {t : Strand P} (look : u.strand? z = some t) : Dests t := by
  obtain ⟨_, birth, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, strand₀, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal begun
  obtain ⟨child, lookC, ⟨entry, frames⟩, _⟩ := launched given
  obtain ⟨child', lookC', record⟩ := ReplayControl.childStart given
  have sameC : child' = child := Option.some.inj (lookC'.symm.trans lookC)
  rw [sameC] at record
  have facts := fun x (hx : StepsAlone c env.solo z (fun _ => True) b.start x) =>
    ReplaySides.soloFacts given.facts birth given.ready.live hx
  have first : Dests child := by
    constructor
    · rw [frames]
      intro g hg d hd
      rw [List.mem_singleton.mp hg] at hd
      cases hd
    · rw [frames]
      rfl
  suffices keep : ∀ x w, StepsAlone c env.solo z (fun _ => True) x w →
      StepsAlone c env.solo z (fun _ => True) b.start x →
      (∃ t, x.strand? z = some t ∧ ReplayControl.ChildRecord z t ∧ Dests t) →
      ∃ t, w.strand? z = some t ∧ ReplayControl.ChildRecord z t ∧ Dests t by
    obtain ⟨t₁, look₁, _, D⟩ := keep _ _ path₀ (.refl _) ⟨child, lookC, record, first⟩
    have same : t₁ = t := Option.some.inj (look₁.symm.trans (strand₀.trans look))
    rw [← same]
    exact D
  intro x w path
  induction path with
  | refl => exact fun _ h => h
  | step a d w' _ move _ ih =>
    rintro past ⟨t₁, look₁, rec₁, D₁⟩
    have here := facts a past
    have mode := PlaceSource.soloRunning given.ready.wait.launch starts
      (fun x hx => (facts x hx).rows) past t₁ look₁
    obtain ⟨t₂, look₂, D₂⟩ := destsStep look₁ mode rec₁ D₁ here.rows here.names move
    obtain ⟨t₃, look₃, rec₃⟩ := ReplayControl.childStep look₁ rec₁ move
    have same : t₃ = t₂ := Option.some.inj (look₃.symm.trans look₂)
    rw [same] at rec₃
    exact ih (past.trans (.step _ _ _ trivial move (.refl _))) ⟨t₂, look₂, rec₃, D₂⟩

/-! ## A frozen value older than the replay -/

/-- The child and the starter read the same frozen value of an object older
than the replay. -/
theorem olderFrozen (frk : FrozenRootKept)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u)
    (step : stepBy c env.solo u z = some u') {x : Access} {e : Event} {i : Nat}
    (le : u.trace.size ≤ i) (foundU : u'.trace[i]? = some e) (foundV : v.trace[i]? = some e)
    (kind : e.kind = .access x) (rel : v.objectReleaseAt i = false) (read : x.kind = .read)
    {o : ObjId} (root : x.place.root = .frozen o) (older : ¬ z <+: o.1)
    (alive : ∃ ob, w.obj? o = some ob ∧ ob.live = true) :
    w.store.get? x.place = u.store.get? x.place := by
  have base : b.start.trace.size ≤ i := Nat.le_trans (viewAt given begun).after le
  have notCopy : ∀ j : Nat, (Root.frozen o) ≠ (copyPlace (z, 0) j).root := by
    intro j h
    have h' : Root.frozen o = .binding (z, 0) (copyName j) := h
    cases h'
  have getOf : ∀ {s₁ s₂ : Store}, s₁.root? (.frozen o) = s₂.root? (.frozen o) →
      s₁.get? x.place = s₂.get? x.place := by
    intro s₁ s₂ h
    exact ReplayEdits.get?_of_root (by rw [root]; exact h)
  -- The starter's side: from `w` back to `q`, whose root the input compares.
  obtain ⟨ob, hob, hl⟩ := alive
  obtain ⟨_, birth, toQ, _⟩ := ReplaySides.starterPath given (.refl q)
  have toStart : Reaches c env (Machine.start c) start := by
    obtain ⟨_, s, reached, first, _⟩ := birth
    exact Lineage.append reached (.step _ _ _ (.strand s) first (.refl _))
  have atQ : q.obj? o ≠ none := by
    rcases ObjectPlaces.bornAlong toStart toQ.reaches path (o := o) (by rw [hob]; simp) with h |
      ⟨x, inside, born⟩
    · exact h
    · exact absurd (by rw [born]; exact inside) older
  have keptW := frk C P c env env.solo start q w o toStart toQ.reaches path.reaches atQ
    (by rw [hob]; simp [hl])
  have agree := given.input.places i e x base foundV kind rel
    (fun j _ h => notCopy j (by rw [← root]; exact h))
    (fun o' root' _ => by
      have same : o' = o := Root.frozen.inj (root'.symm.trans root)
      rw [same]
      exact ⟨w, path, ob, hob, hl⟩)
  -- The child's side: from `u` back to the launch.
  have copied : varied.root? (.frozen o) = b.start.store.root? (.frozen o) := by
    rcases given.input.legal.1 with eq | ⟨init, eq⟩
    · rw [eq]
    · have eq' : varied = Segments.copyStore b.start.store z init b.cells.length := eq
      rw [eq']
      exact Segments.copyStore_root_other fun j _ => notCopy j
  obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, _, _, _, objects₀, _, gets, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal begun
  obtain ⟨u₁, path₁, _, trace₁, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal
      (ReplayControl.snoc begun trivial step)
  obtain ⟨_, reads⟩ := ReplaySides.actualEvents given.facts given.ready.wait.launch starts given.ready.live
    path₁ i e base (by rw [trace₁]; exact foundU)
  obtain ⟨xi, _, toXi, _, _, _, _, ob₁, hob₁, _⟩ := reads x kind o read root
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have valid := (ObjectPlaces.along law (ObjectPlaces.initial c (o := o) (r := .frozen o) (.inl rfl))
    (toLaunch given)).1
  have atStart : b.start.obj? o ≠ none := by
    rcases (ObjectPlaces.solo law valid toXi).2 ((ObjectPlaces.life_ne _ _).mpr (by rw [hob₁]; simp)) with
      h | h
    · exact (ObjectPlaces.life_ne _ _).mp h
    · exact absurd h older
  have aliveU := ReplaySides.variedReadLive given.facts given.ready.wait.launch starts given.ready.live
    given.input.legal begun step le foundU kind read root
  have aliveU₀ : (u₀.obj? o).all Obj.live = true := by
    unfold Machine.obj? at aliveU ⊢
    rw [objects₀]
    exact aliveU
  have keptU := frk C P c env env.solo b.start b.start u₀ o (toLaunch given) (.refl _) path₀.reaches
    atStart aliveU₀
  have own := gets x.place (fun a name h => by rw [root] at h; cases h)
  calc w.store.get? x.place = q.store.get? x.place := getOf keptW
    _ = varied.get? x.place := agree.2 x.place (ov_covers_refl _)
    _ = b.start.store.get? x.place := getOf copied
    _ = u₀.store.get? x.place := (getOf keptU).symm
    _ = u.store.get? x.place := own

/-! ## The two rows -/

/-- The relation at the beginning of a step, no access made. -/
theorem pairedStart {u w : Machine P} (S : ReplayStorage b z v q current u w) (record : u.record = true) :
    Paired (settingOf b v q current u w) b z [] u.store w.store := by
  obtain ⟨es, L, tr, lg, R⟩ := (Stage.start S record).runs
  have none : es = [] := by
    have l := congrArg List.length tr
    simp only [List.length_append] at l
    exact List.eq_nil_of_length_eq_zero (by omega)
  have empty : L = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    obtain ⟨e, he, _⟩ := (lg x).mp hx
    rw [none] at he
    cases he
  rw [empty] at R
  exact R

/-- The child's row and the starter's, from a position of the replay: the
same control, stores in the relation, and each access of the child's beside
the starter's at the place it stands for. -/
theorem rowMatched (frk : FrozenRootKept)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P} {t s : Strand P} {row : Row P} {store store₂ : Store}
    {evs evs₂ : List RowEvent} {ctl ctl₂ : Control P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (step : stepBy c env.solo u z = some u')
    (record : u.record = true) (rowT : execRow t.reach row u.store [] = .ok store evs ctl)
    (checked : execRow t.reach row.checkCopyNames u.store [] = .ok store evs ctl)
    (rowS : execRow s.reach row w.store [] = .ok store₂ evs₂ ctl₂)
    (map : ∀ p : Place, p.outsideCopies = true → b.onStack z (t.reached p) = s.reached p)
    (holding : t.reach.holding = current.reach.holding)
    (sources : ∀ x ∈ RowEvent.accesses evs₂, ∀ o, x.place.root = .frozen o →
      ∃ ob, w.obj? o = some ob ∧ ob.live = true)
    (seen : ∀ x ∈ RowEvent.accesses evs, ∃ i e, u.trace.size ≤ i ∧ u'.trace[i]? = some e ∧
      e.kind = .access x) :
    ctl = ctl₂ ∧ Paired (settingOf b v q current u w) b z (RowEvent.accesses evs) store store₂ ∧
      RowEvent.accesses evs₂ = (RowEvent.accesses evs).map (onto (b.onStack z)) ∧
      ∀ x ∈ RowEvent.accesses evs, ∀ o, (b.onStack z x.place).root = .word o ↔ x.place.root = .word o := by
  have view := viewAt given pos.begun
  obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
  have begun' := ReplayControl.snoc pos.begun trivial step
  have inv' : FrameStep.Inv u' := FrameStep.inv_reaches begun'.reaches (ReplayCleanup.variedInv given)
  have later : u'.trace.toList <+: v.trace.toList :=
    ReplaySides.grows (ReplayControl.remaining_next pos.remaining step given.input.complete) inv'
  have adm : ∀ x ∈ RowEvent.accesses evs, x.admitted current.reach.holding = true := by
    rw [← holding]
    exact rowAdmittedFrom t.reach row rowT fun x hx => by cases hx
  have heldV := heldVaried given given.input.isolated
  have info : ∀ x ∈ RowEvent.accesses evs, ∃ i e, u.trace.size ≤ i ∧ u'.trace[i]? = some e ∧
      v.trace[i]? = some e ∧ e.kind = .access x ∧ v.objectReleaseAt i = false := by
    intro x mem
    obtain ⟨i, e, le, found, kind⟩ := seen x mem
    have foundV := trace_prefix later found
    refine ⟨i, e, le, found, foundV, kind, no_release foundV kind fun consumed => ?_⟩
    have a := adm x mem
    unfold Access.admitted at a
    cases hr : x.place.root with
    | binding act name => exact ReplayCleanup.cleanup_binding hr
    | state o =>
      simp only [hr] at a
      exact ReplayCleanup.cleanup_live (.inl hr) (heldV o (List.contains_iff_mem.mp a))
    | constant name => simp [hr, consumed] at a
    | frozen o => simp [hr, consumed] at a
    | word o => simp [hr, consumed] at a
  have ahead : ∀ x ∈ RowEvent.accesses evs, (settingOf b v q current u w).ahead x := by
    intro x mem
    obtain ⟨i, e, le, _, foundV, kind, rel⟩ := info x mem
    exact ⟨i, e, le, foundV, kind, rel⟩
  have site : ∀ x ∈ RowEvent.accesses evs, OnSite b z x.place :=
    fun x mem => view.ahead (q := q) (w := w) x (ahead x mem)
  have words : ∀ x ∈ RowEvent.accesses evs, ∀ o, x.place.root = .word o → z <+: o.1 := by
    intro x mem o root
    obtain ⟨i, e, le, _, foundV, kind, _⟩ := info x mem
    obtain ⟨o', root', pre⟩ := (ReplaySides.variedEvents given.facts given.ready.wait.launch starts
      given.ready.live given.input.legal given.input.isolated i e (Nat.le_trans view.after le) foundV).words
      x kind (word_shared (adm x mem) root)
    have same : o' = o := Root.word.inj (root'.symm.trans root)
    rw [← same]
    exact pre
  have targetRoot : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl → ∀ o : ObjId,
      (b.starter.reached cl.cell).root ≠ .frozen o ∧ (b.starter.reached cl.cell).root ≠ .word o := by
    intro i cl hi o
    rcases view.layout.roots cl (List.mem_of_getElem? hi) with ⟨a, name, hr⟩ | ⟨o', _, hr⟩ <;>
      rw [hr] <;> exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  have binds : ∀ (i : Nat) (o : ObjId), (copyPlace (z, 0) i).root ≠ .frozen o ∧
      (copyPlace (z, 0) i).root ≠ .word o := by
    intro i o
    constructor
    · intro h
      have h' : Root.binding (z, 0) (copyName i) = .frozen o := h
      cases h'
    · intro h
      have h' : Root.binding (z, 0) (copyName i) = .word o := h
      cases h'
  have wordsIff : ∀ x ∈ RowEvent.accesses evs, ∀ o, (b.onStack z x.place).root = .word o ↔
      x.place.root = .word o := by
    intro x mem o
    rcases placeCases (site x mem) with ⟨i, cl, hi, at', stands⟩ | ⟨_, stands⟩
    · rw [stands, at']
      exact ⟨fun h => absurd h (targetRoot i cl hi o).2, fun h => absurd h (binds i o).2⟩
    · rw [stands]
  let R : List Access → Store → Store → Prop := fun L s₀ t₀ =>
    Paired (settingOf b v q current u w) b z L s₀ t₀ ∧ ∀ o : ObjId, ¬ z <+: o.1 →
      s₀.root? (.frozen o) = u.store.root? (.frozen o) ∧ t₀.root? (.frozen o) = w.store.root? (.frozen o)
  have reads : ∀ x ∈ RowEvent.accesses evs, onto (b.onStack z) x ∈ RowEvent.accesses evs₂ →
      ∀ L s₀ t₀, R L s₀ t₀ → s₀.get? x.place = t₀.get? (b.onStack z x.place) := by
    intro x mem beside L s₀ t₀ hR
    obtain ⟨S, old⟩ := hR
    rcases placeCases (site x mem) with ⟨i, cl, hi, at', stands⟩ | ⟨off, stands⟩
    · rw [stands]
      have h := (S.copies i cl hi).2 x.place.path
      have e : s₀.get? x.place = s₀.get? ⟨(copyPlace (z, 0) i).root,
          (copyPlace (z, 0) i).path ++ x.place.path⟩ := congrArg s₀.get? at'
      exact e.trans h.symm
    · rw [stands]
      have compared : ReplayCompared z (settingOf b v q current u w).holding
          (settingOf b v q current u w).both x.place.root → s₀.get? x.place = t₀.get? x.place :=
        fun cmp => ((S.ahead x (ahead x mem) off cmp).2 x.place (ov_covers_refl _)).symm
      have a := adm x mem
      unfold Access.admitted at a
      cases hr : x.place.root with
      | binding act name => exact compared (by rw [hr]; trivial)
      | constant name => exact compared (by rw [hr]; trivial)
      | state o =>
        simp only [hr] at a
        exact compared (by rw [hr]; exact .inr (List.contains_iff_mem.mp a))
      | word o => exact compared (by rw [hr]; exact .inl (words x mem o hr))
      | frozen o =>
        by_cases pre : z <+: o.1
        · exact compared (by rw [hr]; exact pre)
        · simp only [hr] at a
          obtain ⟨i, e, le, foundU, foundV, kind, rel⟩ := info x mem
          have alive := sources _ beside o (by
            show (b.onStack z x.place).root = _
            rw [stands]
            exact hr)
          have same := olderFrozen frk given path pos.begun step le foundU foundV kind rel
            (beq_iff_eq.mp a) hr pre alive
          have hs : s₀.get? x.place = u.store.get? x.place :=
            ReplayEdits.get?_of_root (by rw [hr]; exact (old o pre).1)
          have ht : t₀.get? x.place = w.store.get? x.place :=
            ReplayEdits.get?_of_root (by rw [hr]; exact (old o pre).2)
          exact hs.trans (same.symm.trans ht.symm)
  have keep : ∀ x ∈ RowEvent.accesses evs, onto (b.onStack z) x ∈ RowEvent.accesses evs₂ →
      ∀ L s₀ t₀, R L s₀ t₀ → R (L ++ [x]) s₀ t₀ :=
    fun x mem _ L s₀ t₀ hR => ⟨hR.1.look (ahead x mem), hR.2⟩
  have puts : ∀ x ∈ RowEvent.accesses evs, onto (b.onStack z) x ∈ RowEvent.accesses evs₂ →
      ∀ L h s₀ t₀ s₁ t₁, R L s₀ t₀ → s₀.placeExists x.place = true →
        t₀.placeExists (b.onStack z x.place) = true → x.writes = true → s₀.put x.place h = some s₁ →
        t₀.put (b.onStack z x.place) h = some t₁ → R (L ++ [x]) s₁ t₁ := by
    intro x mem _ L h s₀ t₀ s₁ t₁ hR es et wr ps pt
    have free := free_of_admitted (adm x mem) wr (words x mem)
    refine ⟨hR.1.put view.layout (view.ahead (q := q) (w := w)) (site x mem) free es et wr ps pt, ?_⟩
    intro o pre
    have own : Root.frozen o ≠ x.place.root := fun e => pre ((free o).2 (.inl e.symm))
    have other : Root.frozen o ≠ (b.onStack z x.place).root := by
      rcases placeCases (site x mem) with ⟨i, cl, hi, _, stands⟩ | ⟨_, stands⟩
      · rw [stands]
        exact fun e => (targetRoot i cl hi o).1 e.symm
      · rw [stands]
        exact own
    exact ⟨(put_root_other ps own).trans (hR.2 o pre).1, (put_root_other pt other).trans (hR.2 o pre).2⟩
  obtain ⟨same, R', eq⟩ := rowPair (r₁ := t.reach) (r₂ := s.reach) (σ := b.onStack z)
    (log := RowEvent.accesses evs) (log' := RowEvent.accesses evs₂) (R := R)
    (fun p plain => (map p plain).symm) reads keep puts row u.store w.store store store₂ [] [] evs evs₂
    ctl ctl₂ checked rowS (fun _ h => h) (fun _ h => h) rfl
    ⟨pairedStart pos.storage record, fun _ _ => ⟨rfl, rfl⟩⟩
  exact ⟨same, R'.1, eq, wordsIff⟩

end Given

end ReplayMatch
end Kernel
