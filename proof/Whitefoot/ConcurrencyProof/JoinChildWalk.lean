import Whitefoot.ConcurrencyProof.ReplayChildWrites
import Whitefoot.ConcurrencyProof.JoinChildLocal
import Whitefoot.ConcurrencyProof.ChildObjectEvents

/-! # Where the accesses of a child's isolated run lie (#1644)

`MemberChildSources` (`ConcurrencyLemmas.lean`) places every access of a
child's run alone from the actual launch. `JoinChildSources.lean` proves its
fields; four of them, `own`, `held`, `kept` and `cells`, rest on this walk.

The walk follows the child's run one step at a time (`walkStep`) with the
child's reach `r` fixed: a step that does not wait and ends no atomic
statement leaves the strand's holding, statement and redirects as they were.
It carries three facts (`Walk`):

* each event after the launch is no access, an access at a place the reach's
  redirects give whose object state the reach holds (`Good`), the write of
  the root of an object the child's subtree created that the launch does not
  have, or the machine's release of the root of an object whose life the
  child ended (`Released`);
* the strand's record keeps the reach and the member flag, and the steps it
  owes are releases `Good` admits, ends of life that receive nothing and drops,
  but a release of an object's root at their head right after the object's end
  of life (`Queue`);
* each object the reach holds is alive.

A row's accesses are at its places redirected by the reach and admitted
under its holding (`rowGoodFrom`). A control's writes go to places the reach
redirects, admitted as a row's are, and a creation writes the root of an
object of the running origin whose index the launch has not used
(`absentAt`); the releases a tail transfer or a scope exit queues are admitted
consumptions of redirected places (`controlSourced`, from the two case
splits over a control, `ReplaySides.controlEvents` and
`ChildEvents.controlOwes`). An end of life that
receives nothing makes the object dead with no handle and queues the release
of its root (`lifeObj`), so that release is the object's cleanup
(`released_at`, from #1600's `ChildEvents.objectReleaseAt_of`, which
`ChildEvents.cleanup_life` keeps over later steps). The statement that holds an object the reach holds is some
strand's, so the object has a handle and stays alive (`liveStep`).
-/

namespace Kernel
namespace ChildWalk

open ReplaySides

variable {C P Q : Type} {z : StrandId} {r : StrandReach} {b0 : Machine P}

/-! ## Kinds of events -/

/-- An access at a place the reach's redirects give, whose object state, if
it has one, the reach holds. -/
def Good (r : StrandReach) (a : Access) : Prop :=
  (∃ q : Place, a.place = q.redirectBy r.redirect) ∧ ∀ o, a.place.root = .state o → o ∈ r.holding

/-- An event kind of the child's run that is no object cleanup: no access,
an access `Good` describes, or the write of the root of an object of the
subtree of `z` that the launch `b0` does not have. -/
def Src (z : StrandId) (r : StrandReach) (b0 : Machine P) (k : EvKind) : Prop :=
  ∀ a, k = .access a → Good r a ∨
    ∃ (kind : ObjKind) (o : ObjId), a.place = ⟨kind.root o, []⟩ ∧ z <+: o.1 ∧ b0.obj? o = none

theorem src_silent {k : EvKind} (h : ChildEvents.NonAcc k) : Src z r b0 k :=
  fun a eq => absurd eq (h a)

theorem src_all {ks : List EvKind} (h : ∀ k ∈ ks, ChildEvents.NonAcc k) :
    ∀ k ∈ ks, Src z r b0 k :=
  fun k hk => src_silent (h k hk)

theorem src_good {a : Access} (g : Good r a) : Src z r b0 (.access a) := by
  intro a' eq
  injection eq with eq
  subst eq
  exact .inl g

theorem held_admitted {a : Access} {hs : List ObjId} (adm : a.admitted hs = true) {o : ObjId}
    (root : a.place.root = .state o) : o ∈ hs := by
  simp only [Access.admitted, root] at adm
  simpa using adm

theorem good_of {a : Access} {hs : List ObjId} {q : Place} (adm : a.admitted hs = true)
    (place : a.place = q.redirectBy r.redirect) (sub : ∀ o ∈ hs, o ∈ r.holding) : Good r a :=
  ⟨⟨q, place⟩, fun o root => sub o (held_admitted adm root)⟩

/-! ## The accesses of a row -/

theorem growGood {acc ys : List RowEvent} {a : Access}
    (old : ∀ b ∈ RowEvent.accesses acc, Good r b) (new : Good r a)
    (single : RowEvent.accesses ys = [a]) : ∀ b ∈ RowEvent.accesses (acc ++ ys), Good r b := by
  intro b hb
  rw [ChildEvents.accesses_append, single] at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact old b hb
  · rw [List.mem_singleton] at hb
    subst hb
    exact new

/-- Every access a row records is at a place the reach redirects and is
admitted under the reach's holding. -/
theorem rowGoodFrom (row : Row P) {s s' : Store} {acc evs : List RowEvent} {ctl : Control P}
    (h : execRow r row s acc = .ok s' evs ctl) (old : ∀ b ∈ RowEvent.accesses acc, Good r b) :
    ∀ b ∈ RowEvent.accesses evs, Good r b := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      exact ih _ h (growGood old (good_of (q := p) (ChildWrites.defined_admitted hd) rfl
        (fun _ x => x)) (ChildWrites.accesses_single _ _))
    · cases h
  | consume p k mark ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ _ hd _ _
      exact ih _ h (growGood old (good_of (q := p) (ChildWrites.defined_admitted hd) rfl
        (fun _ x => ChildWrites.writeHolding_sub x)) (ChildWrites.accesses_single _ _))
    · cases h
  | write p v next ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      exact ih h (growGood old (good_of (q := p) (ChildWrites.defined_admitted hd) rfl
        (fun _ x => ChildWrites.writeHolding_sub x)) (ChildWrites.accesses_ofWrite _ _ _))
    · cases h
  | claim p u k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      split at h
      · exact ih _ h (growGood old (good_of (q := p) (ChildWrites.defined_admitted hd) rfl
          (fun _ x => ChildWrites.writeHolding_sub x)) (ChildWrites.accesses_single _ _))
      · split at h
        · exact ih _ h (growGood old (good_of (q := p) (ChildWrites.defined_admitted hd) rfl
            (fun _ x => ChildWrites.writeHolding_sub x)) (ChildWrites.accesses_single _ _))
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; exact old

/-! ## The events of the lifecycle steps -/

theorem obj?_emit (m : Machine P) (s : StrandId) (ks : List EvKind) (o : ObjId) :
    (m.emit s ks).obj? o = m.obj? o := by
  unfold Machine.emit
  split <;> rfl

theorem obj?_setObj_self (m : Machine P) (o : ObjId) (v : Obj) :
    (m.setObj o v).obj? o = (m.obj? o).map fun _ => v := by
  let update := fun (p : ObjId × Obj) => if p.1 == o then (p.1, v) else p
  have key : ((fun p : ObjId × Obj => p.1 == o) ∘ update) = (fun p => p.1 == o) := by
    funext p
    simp only [Function.comp_apply, update]
    split <;> rfl
  change ((m.objects.map update).find? (·.1 == o)).map (·.2) = _
  rw [List.find?_map, key]
  unfold Machine.obj?
  cases hf : m.objects.find? (·.1 == o) with
  | none => rfl
  | some p =>
    have hp : p.1 = o := by simpa using List.find?_some hf
    show some (update p).2 = some v
    simp [update, hp]

section Lifecycle

variable {m n u : Machine P} {s : StrandId} {hs : List ObjId} {p : Place} {v : Held}
  {ps : List Pending}

/-- A step a strand owes that the walk allows: a release `Good` admits as a
consumption, an end of life that receives nothing, or a drop. -/
def Owe (r : StrandReach) : Pending → Prop
  | .release p _ => Good r { kind := .consume, place := p }
  | .endOfLife _ d => d = none
  | .drop _ => True

theorem endLife {x : ObjId} (ok : endHandle n s x none = .ok (u, ps)) : ∀ q ∈ ps, Owe r q := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; intro q hq; cases hq; done)
    | (cases ok
       intro q hq
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
       subst hq
       simp [Owe])

theorem endsLife {xs : List ObjId} (ok : endHandles n s xs = .ok (u, ps)) : ∀ q ∈ ps, Owe r q := by
  induction xs generalizing n ps with
  | nil => cases ok; intro q hq; cases hq
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact endLife first q h
    · exact ih rest q h

/-- A release queues only ends of life that receive nothing. -/
theorem releaseOwes {walk : Owned → List ObjId} (ok : release walk m s p = .ok (n, ps)) :
    ∀ q ∈ ps, Owe r q := by
  unfold release at ok
  split at ok <;> try contradiction
  repeat' split at ok
  all_goals first
    | (cases ok; intro q hq; cases hq; done)
    | exact endsLife ok

/-- An end of life that receives nothing makes its object dead and queues
the release of the object's root. -/
theorem lifeObj {o : ObjId} (ok : endOfLife m s o none = .ok (n, ps)) :
    ∃ ob, m.obj? o = some ob ∧ n.obj? o = some { ob with live := false } ∧
      ∃ walk, ps = [.release ⟨ob.kind.root o, []⟩ walk] := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob hob
  split at ok <;> try contradiction
  refine ⟨ob, hob, ?_⟩
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       exact ⟨by simp [obj?_emit, obj?_setObj_self, hob], _, rfl⟩)

end Lifecycle

/-! ## A control's events and the steps it queues -/

/-- What the record of the running strand keeps over a control: its reach,
its member flag, and steps `Owe` allows. -/
abbrev Kept (r : StrandReach) (t : Strand P) : Prop :=
  t.reach = r ∧ t.member = true ∧ ∀ q ∈ t.pending, Owe r q

theorem reached_eq {st : Strand P} (hr : st.reach = r) (p : Place) :
    st.reached p = p.redirectBy r.redirect := by
  rw [Strand.reached, hr]

theorem writes_sub {st : Strand P} (hr : st.reach = r) : ∀ o ∈ st.writes, o ∈ r.holding := by
  intro o h
  rw [Strand.writes, hr] at h
  exact ChildWrites.writeHolding_sub h

section Control

variable {env' : Env} {m u : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

/-- A control that does not wait and ends no atomic statement makes no
access but at places the reach redirects, admitted under its holding, and
creation writes of fresh objects of the running origin, and leaves its strand
owing only steps `Owe` allows. -/
theorem controlSourced {ctl : Control P} (calm : ctl.waits = false)
    (notEnd : ∀ next, ctl ≠ .atomicEnd next) (origin : z <+: f.origin)
    (hr : st.reach = r) (hm : st.member = true) (empty : st.pending = [])
    (fresh : ∀ s, b0.obj? (s, (m.counts s).creations) = none)
    (idle : ∀ t, m.strand? st.id = some t → Kept r t)
    (step : applyControl env' m st f fs ctl accs eff = .next u e) :
    Adds (Src z r b0) m u ∧ ∀ t, u.strand? st.id = some t → Kept r t := by
  refine ⟨(controlEvents calm notEnd step).mono fun k made => ?_, fun t found => ?_⟩
  · rcases made with still | ⟨a, rfl, acc⟩
    · exact src_silent still.access
    · intro a' eq
      cases eq
      cases acc with
      | reached q adm => exact .inl (good_of adm (reached_eq hr q) (writes_sub hr))
      | created kind => exact .inr ⟨kind, _, rfl, origin, fresh _⟩
      | discarded alone => rw [hm] at alone; cases alone
  · rcases ChildEvents.controlOwes calm notEnd empty step t found with old | new
    · exact idle t old
    · refine ⟨new.reach.trans hr, new.member.trans hm, fun q hq => ?_⟩
      cases new.owed q hq with
      | release p w adm => exact good_of adm (reached_eq hr p) (writes_sub hr)
      | drop => trivial
      | discarded alone => rw [hm] at alone; cases alone

end Control

/-! ## What the child's run keeps -/

/-- The event at index `i` of `x`'s trace is the machine's release of the
root of an object whose life `z`'s last event before it ended. -/
def Released (z : StrandId) (x : Machine P) (i : Nat) (e : Event) : Prop :=
  ∃ (p : Place) (o : ObjId) (org : StrandId),
    e = { strand := z, kind := .access { kind := .consume, place := p }, origin := org } ∧
    x.cleanupObject? p = some o ∧
    (x.trace.toList.take i).reverse.find? (·.strand == z) =
      some { strand := z, kind := .endOfLife o false, origin := org }

/-- The root of an object of any kind is its state, frozen value or word. -/
theorem kind_root (kind : ObjKind) (o : ObjId) :
    kind.root o = Root.state o ∨ kind.root o = Root.frozen o ∨ kind.root o = Root.word o := by
  cases kind <;> simp [ObjKind.root]

/-- The root of a dead object with no handle is the cleanup it is owed. -/
theorem cleanupAt {x : Machine P} {kind : ObjKind} {o : ObjId}
    (clean : OtherStep.Clean x ⟨kind.root o, []⟩) : x.cleanupObject? ⟨kind.root o, []⟩ = some o := by
  obtain ⟨o', hc, hr⟩ := ChildEvents.clean_cleanup clean
  have same : o' = o := ChildEvents.root_obj_eq (r := kind.root o) hr (kind_root kind o)
  subst same
  exact hc

theorem released_at {x : Machine P} {i : Nat} {e : Event} (h : Released z x i e)
    (seen : x.trace[i]? = some e) : x.objectReleaseAt i = true := by
  obtain ⟨p, o, org, rfl, hc, last⟩ := h
  exact ChildEvents.objectReleaseAt_of seen hc last

theorem released_keep {x y : Machine P} {es : List Event}
    (tr : y.trace.toList = x.trace.toList ++ es) (life : OtherStep.Life x y) {i : Nat} {e : Event}
    (le : i ≤ x.trace.size) (h : Released z x i e) : Released z y i e := by
  obtain ⟨p, o, org, he, hc, last⟩ := h
  refine ⟨p, o, org, he, ChildEvents.cleanup_life life hc, ?_⟩
  have within : i ≤ x.trace.toList.length := by simpa using le
  rw [tr, List.take_append_of_le_length within]
  exact last

/-- The steps the record `t` of `z` owes at `x`: steps `Owe` allows, but a
release of an object's root at their head, right after the object's end of
life. -/
structure Queue (x : Machine P) (z : StrandId) (r : StrandReach) (t : Strand P) : Prop where
  tail : ∀ q ∈ t.pending.tail, Owe r q
  head : ∀ q ∈ t.pending.head?, Owe r q ∨
    ∃ p w o, q = .release p w ∧ x.cleanupObject? p = some o ∧ ChildWrites.LastEnd x z o

theorem Queue.ofOwes {x : Machine P} {t : Strand P} (h : ∀ q ∈ t.pending, Owe r q) :
    Queue x z r t := by
  cases hp : t.pending with
  | nil => exact ⟨by simp [hp], by simp [hp]⟩
  | cons q rest =>
    rw [hp] at h
    refine ⟨fun q' hq => ?_, fun q' hq => .inl (h q' ?_)⟩
    · rw [hp] at hq
      exact h q' (List.mem_cons_of_mem _ hq)
    · rw [hp] at hq
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      subst hq
      exact List.mem_cons_self

/-- The record of the child at a machine of the walk. -/
structure Record (x : Machine P) (z : StrandId) (r : StrandReach) (t : Strand P) : Prop where
  reach : t.reach = r
  member : t.member = true
  queue : Queue x z r t

theorem Kept.record {x : Machine P} {t : Strand P} (h : Kept r t) : Record x z r t :=
  ⟨h.1, h.2.1, Queue.ofOwes h.2.2⟩

/-- What the child's run keeps at each of its machines. -/
structure Walk (z : StrandId) (r : StrandReach) (b0 : Machine P) (base : Nat) (x : Machine P) :
    Prop where
  events : ∀ i e, base ≤ i → x.trace[i]? = some e → Src z r b0 e.kind ∨ Released z x i e
  record : ∀ t, x.strand? z = some t → Record x z r t
  live : ∀ o ∈ r.holding, HeldLive.Alive x o

theorem extend {x y : Machine P} {es : List Event} {base : Nat}
    (old : ∀ i e, base ≤ i → x.trace[i]? = some e → Src z r b0 e.kind ∨ Released z x i e)
    (tr : y.trace.toList = x.trace.toList ++ es) (life : OtherStep.Life x y)
    (new : ∀ i e, x.trace.size ≤ i → y.trace[i]? = some e → Src z r b0 e.kind ∨ Released z y i e) :
    ∀ i e, base ≤ i → y.trace[i]? = some e → Src z r b0 e.kind ∨ Released z y i e := by
  intro i e le seen
  by_cases lt : i < x.trace.size
  · rcases old i e le (ChildWrites.old_at tr lt seen) with src | rel
    · exact .inl src
    · exact .inr (released_keep tr life (Nat.le_of_lt lt) rel)
  · exact new i e (by omega) seen

theorem srcEvents {x y : Machine P} {es : List Event} (tr : y.trace.toList = x.trace.toList ++ es)
    (each : ∀ e ∈ es, Src z r b0 e.kind) :
    ∀ i e, x.trace.size ≤ i → y.trace[i]? = some e → Src z r b0 e.kind ∨ Released z y i e := by
  intro i e le seen
  rcases traceAt tr seen with ⟨lt, _⟩ | ⟨_, mem⟩
  · omega
  · exact .inl (each e mem)

/-- Each object an unfinished strand's reach holds is alive: some strand's
statement holds it. -/
theorem liveAt {R x : Machine P} {t : Strand P} (state : Ordinary.State R x)
    (held : HeldLive.All x) (mem : t ∈ x.strands)
    (active : t.completed = false) : ∀ o ∈ t.reach.holding, HeldLive.Alive x o := by
  intro o ho
  obtain ⟨_, holders⟩ := state.support t mem active
  obtain ⟨h, hmem, _, own⟩ := holders o ho
  exact held h hmem o (.inl own)

/-- Such an object is still alive after a step: the statement's handle is
counted, so the object has a handle, and a live object with a handle stays
alive. -/
theorem liveStep [Code C P] {c : C} {env : Env} {src : StepSource} {R x x' : Machine P} {t : Strand P}
    (state : Ordinary.State R x) (held : HeldLive.All x) (counted : HandlesCountedIn x)
    (inv : OtherStep.Inv x) (step : stepAt c env x src = some x') (mem : t ∈ x.strands)
    (active : t.completed = false) : ∀ o ∈ t.reach.holding, HeldLive.Alive x' o := by
  intro o ho
  obtain ⟨_, holders⟩ := state.support t mem active
  obtain ⟨h, hmem, _, own⟩ := holders o ho
  exact HeldLive.keepCounted inv step
    (HeldLive.heldCounted counted (held h hmem o (.inl own)) hmem (.inl own))

variable [Code C P] {c : C}

/-- An index an origin has not used for a creation names no object of an
earlier machine. -/
theorem absentAt {e₁ e₂ : Env} {a x : Machine P} (reach : Reaches c e₁ (Machine.start c) a)
    (path : Reaches c e₂ a x) (s : StrandId) : a.obj? (s, (x.counts s).creations) = none := by
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have first := ObjectPlaces.initial (P := P) c (o := (s, (x.counts s).creations))
    (r := .frozen (s, (x.counts s).creations)) (Or.inl rfl)
  have atA := (ObjectPlaces.along law first reach).1
  obtain ⟨atX, _, stays, _⟩ := ObjectPlaces.along law atA path
  cases h : a.obj? (s, (x.counts s).creations) with
  | none => rfl
  | some ob =>
    exfalso
    have present : ObjectPlaces.life a (s, (x.counts s).creations) ≠ none := by
      simp [ObjectPlaces.life, h]
    exact Nat.lt_irrefl _ (atX.bound (stays present))

/-- An object present after a member's run alone was present at its start
or belongs to the member's subtree. -/
theorem bornInside {env : Env} {a u : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a)
    (path : StepsAlone c env.solo z (fun _ => True) a u) (present : u.obj? o ≠ none) :
    a.obj? o ≠ none ∨ z <+: o.1 := by
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have first := ObjectPlaces.initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl)
  have ok := (ObjectPlaces.along law first reach).1
  have present' : ObjectPlaces.life u o ≠ none := by
    intro hl
    apply present
    unfold ObjectPlaces.life at hl
    cases hx : u.obj? o with
    | none => rfl
    | some ob =>
      rw [hx] at hl
      cases hl
  rcases (ObjectPlaces.solo law ok path).2 present' with old | mine
  · left
    intro hx
    apply old
    unfold ObjectPlaces.life
    rw [hx]
    rfl
  · exact .inr mine

/-- One step of the child alone keeps `Walk`. -/
theorem walkStep {env env' : Env} {x x' : Machine P} {base : Nat} {R : Machine P}
    (move : stepBy c env' x z = some x')
    (rows : SoloRow c env x z) (inv : OtherStep.Inv x) (frame : FrameStep.Inv x)
    (state : Ordinary.State R x) (held : HeldLive.All x) (counted : HandlesCountedIn x)
    (mode : ∀ t, x.strand? z = some t → t.mode = .run) (origin : z <+: x.originOf z)
    (fresh : ∀ s, b0.obj? (s, (x.counts s).creations) = none)
    (walk : Walk z r b0 base x) : Walk z r b0 base x' := by
  have life : OtherStep.Life x x' := (inv.step (src := .strand z) move).life
  have recording : x.record = true := frame.record
  obtain ⟨t, u, eff, found, _, _, active, rfl, branch⟩ := ChildEvents.stepSplit mode move
  have tid : t.id = z := StepWalk.found_id found
  subst tid
  have record := walk.record t found
  have inside : t ∈ x.strands := List.mem_of_find?_eq_some found
  have alive : ∀ o ∈ r.holding, HeldLive.Alive (commit u eff) o := by
    rw [← record.reach]
    exact liveStep (src := .strand t.id) state held counted inv move inside active
  rcases branch with ⟨q, rest, hp, raw⟩ | ⟨hp, raw⟩
  · have queue := record.queue
    have tail : ∀ q' ∈ rest, Owe r q' := by
      have h := queue.tail
      rw [hp] at h
      exact h
    have head := queue.head q (by simp [hp])
    cases q with
    | release p w =>
      simp only [pendingStep] at raw
      split at raw <;> try contradiction
      rename_i w' pend run
      injection raw with hu _
      obtain ⟨es, tr, each⟩ := ChildEvents.release_shape recording run
      have owes : ∀ q ∈ pend, Owe r q := releaseOwes run
      have tr' : (commit u eff).trace.toList = x.trace.toList ++
          ({ strand := t.id, kind := .access { kind := .consume, place := p },
             origin := x.originOf t.id } : Event) :: es := by
        rw [← hu]
        exact tr
      refine ⟨extend walk.events tr' life ?_, ?_, alive⟩
      · intro i e le seen
        rcases ChildWrites.traceAt₁ tr' seen with ⟨lt, _⟩ | ⟨rfl, rfl⟩ | inEs
        · omega
        · rcases head with good | ⟨p', w'', o, same, hc, last⟩
          · exact .inl (src_good good)
          · injection same with ep _
            subst ep
            refine .inr ⟨p, o, x.originOf t.id, rfl, ChildEvents.cleanup_life life hc, ?_⟩
            rw [tr', ← Array.length_toList, List.take_left]
            exact last
        · exact .inl (src_silent (each _ inEs))
      · intro t' found'
        rw [ChildWrites.commit_strand?, ← hu] at found'
        rw [ChildEvents.strand?_setStrand rfl found']
        refine ⟨record.reach, record.member, Queue.ofOwes fun q hq => ?_⟩
        rcases List.mem_append.mp hq with h | h
        · exact owes q h
        · exact tail q h
    | endOfLife o d =>
      have none' : d = none := by
        rcases head with h | ⟨_, _, _, same, _⟩
        · exact h
        · cases same
      subst none'
      simp only [pendingStep] at raw
      split at raw <;> try contradiction
      rename_i w' pend run
      injection raw with hu _
      obtain ⟨_, _, _, tr, strands⟩ := ChildEvents.endOfLife_shape recording run
      obtain ⟨ob, hob, after, walkFn, rfl⟩ := lifeObj run
      have zero : ob.handles = 0 := by
        have owed := inv.owes t inside (.endOfLife o none) (by rw [hp]; exact List.mem_cons_self)
        obtain ⟨b', hb', zb⟩ := owed
        rw [hob] at hb'
        cases hb'
        exact zb
      have tr' : (commit u eff).trace.toList = x.trace.toList ++
          [({ strand := t.id, kind := .endOfLife o false, origin := x.originOf t.id } : Event)] := by
        rw [← hu]
        exact tr
      have org : (commit u eff).originOf t.id = x.originOf t.id := by
        rw [ChildWrites.commit_originOf, ← hu, ChildWrites.originOf_setStrand]
        · exact (ChildWrites.found_origin found).symm
        · exact ⟨t, by rw [ChildWrites.strand?_of strands]; exact found⟩
      have last : ChildWrites.LastEnd (commit u eff) t.id o := by
        unfold ChildWrites.LastEnd
        rw [org]
        exact ChildEvents.lastOf_endOfLife tr'
      have clean : OtherStep.Clean (commit u eff) ⟨ob.kind.root o, []⟩ := by
        refine ⟨o, { ob with live := false }, ?_, rfl, zero, rfl⟩
        rw [← hu]
        exact after
      refine ⟨extend walk.events tr' life (srcEvents tr' ?_), ?_, alive⟩
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        intro a h
        cases h
      · intro t' found'
        rw [ChildWrites.commit_strand?, ← hu] at found'
        rw [ChildEvents.strand?_setStrand rfl found']
        refine ⟨record.reach, record.member, fun q hq => tail q (by simpa using hq), fun q hq => ?_⟩
        simp at hq
        subst hq
        exact .inr ⟨_, walkFn, o, rfl, cleanupAt clean, last⟩
    | drop act =>
      simp only [pendingStep] at raw
      split at raw
      · contradiction
      · injection raw with hu _
        have adds : Adds (Src t.id r b0) x u := by
          rw [← hu]
          exact (((Adds.refl x).emit (src_all (ChildEvents.activationEnd_nonAcc _ _))).dropOne _).set _
        obtain ⟨es, tr, each⟩ := adds
        have tr' : (commit u eff).trace.toList = x.trace.toList ++ es := tr
        refine ⟨extend walk.events tr' life (srcEvents tr' each), ?_, alive⟩
        intro t' found'
        rw [ChildWrites.commit_strand?, ← hu] at found'
        rw [ChildEvents.strand?_setStrand rfl found']
        exact ⟨record.reach, record.member, Queue.ofOwes tail⟩
  · obtain ⟨f, fs, store, evs, ctl, frames, row, stepped⟩ := ChildEvents.rowSplit raw
    obtain ⟨calm, _, _, notEnd⟩ := rows t f fs store evs ctl found (mode t found) hp frames row
    have first : Adds (Src t.id r b0) x (x.afterRow t.id store evs) := by
      unfold Machine.afterRow
      refine Adds.claims (Adds.emit (Adds.store (Adds.refl x) store) ?_) _
      intro k hk
      obtain ⟨re, hre, rfl⟩ := List.mem_map.mp hk
      cases re with
      | access a w =>
        have mem : a ∈ RowEvent.accesses evs := List.mem_filterMap.mpr ⟨_, hre, rfl⟩
        have good := rowGoodFrom _ row (fun _ hb => by simp [RowEvent.accesses] at hb) a mem
        rw [record.reach] at good
        exact src_good good
      | refBind r' ts base' =>
        intro a h
        cases h
    have fOrigin : t.id <+: f.origin := by
      have h := origin
      simp only [Machine.originOf, found, Strand.origin, frames] at h
      exact h
    have idle : ∀ t', (x.afterRow t.id store evs).strand? t.id = some t' → Kept r t' := by
      intro t' found'
      rw [ChildWrites.strand?_of (Machine.afterRow_strands _ _ _ _), found] at found'
      cases found'
      exact ⟨record.reach, record.member, fun q hq => by rw [hp] at hq; cases hq⟩
    have freshRow : ∀ s, b0.obj? (s, ((x.afterRow t.id store evs).counts s).creations) = none := by
      intro s
      rw [Machine.afterRow_counts]
      exact fresh s
    obtain ⟨control, kept⟩ := controlSourced (st := { t with steps := t.steps + 1 }) calm notEnd
      fOrigin record.reach record.member hp freshRow idle stepped
    obtain ⟨es, tr, each⟩ := first.trans control
    have tr' : (commit u eff).trace.toList = x.trace.toList ++ es := tr
    refine ⟨extend walk.events tr' life (srcEvents tr' each), ?_, alive⟩
    intro t' found'
    rw [ChildWrites.commit_strand?] at found'
    exact Kept.record (kept t' found')

variable {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {b : MemberSite P} {key : MemberKey}

/-- The child's run alone from the actual launch keeps `Walk` from its
launch on, given the actual execution's invariants along it, the child's
record at the launch and the life of what statements and its reach hold
there. -/
theorem runWalk {R : Machine P} (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none)
    (states : ∀ x, StepsAlone c env.solo z (fun _ => True) b.start x → Ordinary.State R x)
    (record0 : ∀ t, b.start.strand? z = some t → t.reach = r ∧ t.member = true ∧ t.pending = [])
    (held0 : HeldLive.All b.start) (live0 : ∀ o ∈ r.holding, HeldLive.Alive b.start o)
    {x : Machine P} (path : StepsAlone c env.solo z (fun _ => True) b.start x) :
    Walk z r b.start b.start.trace.size x := by
  have birth := startOf occ starts
  have rows : ∀ u, StepsAlone c env.solo z (fun _ => True) b.start u → SoloRow c env u z :=
    fun u hu => (soloFacts facts birth live hu).rows
  have toStart : Reaches c env (Machine.start c) b.start := by
    obtain ⟨_, s, reached, step, _, _, _, _⟩ := birth
    exact Lineage.append reached (.step _ _ _ (.strand s) step (.refl _))
  suffices keep : ∀ u w, StepsAlone c env.solo z (fun _ => True) u w →
      StepsAlone c env.solo z (fun _ => True) b.start u →
      Walk z r b.start b.start.trace.size u → Walk z r b.start b.start.trace.size w by
    refine keep _ _ path (.refl _) ⟨?_, ?_, live0⟩
    · intro i e le found
      exact absurd (Array.getElem?_eq_some_iff.mp found).1 (by omega)
    · intro t found
      obtain ⟨hr, hm, empty⟩ := record0 t found
      exact Kept.record ⟨hr, hm, fun q hq => by rw [empty] at hq; cases hq⟩
  intro u w steps
  induction steps with
  | refl => exact fun _ known => known
  | step a d w' _ move _ ih =>
    intro past known
    refine ih (past.trans (.step _ _ _ trivial move (.refl _))) ?_
    have here := soloFacts facts birth live past
    exact walkStep move here.rows here.inv here.frame (states _ past)
      (HeldLive.All.alone past (soloFacts facts birth live (.refl _)).inv
        (fun _ p => (soloFacts facts birth live p).counted) held0) here.counted
      (PlaceSource.soloRunning occ starts rows past)
      (ObjectPlaces.originAlong toStart past.reaches z)
      (fun s => absentAt toStart past.reaches s) known

/-! ## What the walk gives of an access -/

/-- An access of the run after the launch that is no object cleanup is
`Good`, or the write of the root of an object the child's subtree created
that the launch does not have. -/
theorem access {x : Machine P} {base : Nat} (walk : Walk z r b0 base x) {i : Nat} {e : Event}
    {a : Access} (hi : base ≤ i) (he : x.trace[i]? = some e) (ha : e.kind = .access a)
    (rel : x.objectReleaseAt i = false) :
    Good r a ∨
      ∃ (kind : ObjKind) (o : ObjId), a.place = ⟨kind.root o, []⟩ ∧ z <+: o.1 ∧ b0.obj? o = none := by
  rcases walk.events i e hi he with src | released
  · exact src a ha
  · rw [released_at released he] at rel
    cases rel

/-- The root of an object of `z`'s subtree is storage `z` owns. -/
theorem ownCreated (kind : ObjKind) {o : ObjId} (mine : z <+: o.1) : OwnRoot z (kind.root o) := by
  obtain ⟨o1, o2⟩ := o
  have h : z.isPrefixOf o1 = true := List.isPrefixOf_iff_prefix.mpr mine
  cases kind <;> exact h

/-- A place the redirects `A ++ B` give is under a target of `A` or is a
place `B` gives. -/
theorem redirect_split (q : Place) (A B : List (Place × Place)) :
    (∃ e ∈ A, (q.redirectBy (A ++ B)).root = e.2.root) ∨
      q.redirectBy (A ++ B) = q.redirectBy B := by
  unfold Place.redirectBy
  rw [List.find?_append]
  cases h : A.find? (fun (c, _) => c.covers q) with
  | some e =>
    left
    refine ⟨e, List.mem_of_find?_eq_some h, ?_⟩
    obtain ⟨cc, copy⟩ := e
    simp
  | none =>
    right
    simp

/-- An access at a place the child's redirects give is to storage the child
owns, its copies, or to a place the starter's redirects give. -/
theorem ownOf {A R : List (Place × Place)} (copies : ∀ e ∈ A, ∃ i, e.2 = copyPlace (z, 0) i)
    (q : Place) :
    OwnRoot z (q.redirectBy (A ++ R)).root ∨ ∃ p : Place, q.redirectBy (A ++ R) = p.redirectBy R := by
  rcases redirect_split q A R with ⟨e, he, root⟩ | eq
  · left
    obtain ⟨i, hi⟩ := copies e he
    rw [root, hi]
    show z.isPrefixOf z = true
    exact List.isPrefixOf_iff_prefix.mpr (List.prefix_refl z)
  · exact .inr ⟨q, eq⟩

/-- An access whose object state is that of `o` and that an object's cleanup
makes has `o` in the machine. -/
theorem released_present {u : Machine P} {i : Nat} {e : Event} {a : Access} {o : ObjId}
    (record : u.trace[i]? = some e) (kind : e.kind = .access a) (root : a.place.root = .state o)
    (rel : u.objectReleaseAt i = true) : u.obj? o ≠ none := by
  obtain ⟨s, p, origin, o', hev, hc, _⟩ := ChildEvents.objectReleaseAt_cases rel
  rw [record] at hev
  have he := Option.some.inj hev
  subst he
  have ha : ({ kind := .consume, place := p } : Access) = a := by
    injection kind
  subst ha
  obtain ⟨i', ob, hob, _, _, hroot⟩ := ChildEvents.cleanup_clean hc
  have r1 : p.root = Root.state o := root
  rw [hroot] at r1
  have r2 : ob.kind.root i' = Root.state o := r1
  have same : i' = o := by
    cases hk : ob.kind <;> rw [hk] at r2 <;> simp [ObjKind.root] at r2 <;> exact r2
  subst same
  simp [hob]

end ChildWalk
end Kernel
