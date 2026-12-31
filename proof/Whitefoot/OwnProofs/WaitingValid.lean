module

public import Whitefoot.OwnProofs.OpenStateShaped
public import Whitefoot.OwnProofs.OtherStrands
public import Whitefoot.OwnProofs.PendingObjectsEnded
public import Whitefoot.OwnProofs.RowControl
public import Whitefoot.OwnProofs.SharesKept

/-!
# Part L4: a waiting atomic statement's binding stays valid (#1811)

A strand waits at the begin of an atomic statement from the begin's row until
the guard takes effect. The row binds each reference of the statement to the
state of an object it names, and the frame goes on at the statement's block with
those references valid. `AllAgree` says nothing of them while the strand waits:
the frame is judged at the state on entry to the begin, which does not hold them
yet. So it is proved here of every machine an agreed run reaches
(`atomicBindingValid`), by induction on the run.

* The row of the begin leaves the references valid, by the row theorem.
* Every later event ends no reference to a whole state (`Keeps`). The strand's
  own steps read. The completion of a statement on one of the objects, by the
  strand that holds it, ends that strand's references alone. A step of another
  strand binds and ends no root of this strand, and moves no state away whole
  (`OtherStrands.SparesStates`). A release a strand owes consumes no state of a
  live object, and each object a statement waits for is live.
-/

@[expose] public section


namespace Kernel
namespace WaitingValid

open Strands

/-! ## Events that end no reference to a whole state -/

/-- The event puts nothing into root `r`, ends no binding of it, ends no
reference to the whole state of `o`, and completes no statement of `r`'s own
strand. -/
def Keeps (r : Root) (o : ObjId) (e : Event) : Prop :=
  StrandLocal.EvApart (· = r) e ∧
    (∀ a, e.kind = .access a → a.kind = .consume → a.updateTarget = false → a.place ≠ ⟨.state o, []⟩) ∧
    (∀ rs, e.kind = .scopeEnd rs → Root.state o ∉ rs) ∧
    ∀ o', e.kind = .atomicEnd o' → r.strand? ≠ some e.strand

theorem keeps_of_quiet {Z : Root → Prop} {r : Root} {o : ObjId} {e : Event}
    (h : OtherStrands.EventApart Z e) (named : Z r) : Keeps r o e := by
  obtain ⟨⟨binds, accesses, ends, completes, windows⟩, ⟨takes, states⟩, foreign⟩ := h
  refine ⟨⟨fun q ts b kind same => ?_, fun a kind changes same => ?_, fun rs kind x hx same => ?_,
    fun o' kind same => ?_, fun b kind x hx same => windows b kind x hx (by rw [show x = r from same]; exact named)⟩, fun a kind consumes mark => takes a kind consumes mark o, fun rs kind => states rs kind o,
    fun o' kind mine => ?_⟩
  · have same : q = r := same
    exact binds q ts b kind (by rw [same]; exact named)
  · have same : a.place.root = r := same
    exact accesses a kind changes (by rw [same]; exact named)
  · have same : x = r := same
    exact ends rs kind x hx (by rw [same]; exact named)
  · have same : Root.state o' = r := same
    exact completes o' kind (by rw [same]; exact named)
  · cases r with
    | binding a x => exact foreign o' kind a x (Option.some.inj mine) named
    | _ => exact absurd mine (by simp [Root.strand?])

theorem keeps_of_inert {r : Root} {o : ObjId} {e : Event} (h : ConsumeKeeps.InertKind e.kind) : Keeps r o e := by
  refine ⟨⟨fun q ts b kind => ?_, fun a kind => ?_, fun rs kind => ?_, fun o' kind => ?_, fun b kind => ?_⟩, fun a kind => ?_,
    fun rs kind => ?_, fun o' kind => ?_⟩
  all_goals
    rw [kind] at h
    exact False.elim h

theorem keeps_of_harmless {d r : Root} {o : ObjId} {e : Event} (h : ConsumeKeeps.Harmless d e) (other : d ≠ r)
    (state : d ≠ .state o) : Keeps r o e := by
  rcases h with h | h
  · exact keeps_of_inert h
  · refine ⟨OwedRetire.evApart_of_harmless (.inr h) other, fun a kind _ _ whole => ?_, fun rs kind => ?_,
      fun o' kind => ?_⟩
    · rw [kind] at h
      obtain ⟨_, _, root⟩ := h
      exact state (root.symm.trans (congrArg Place.root whole))
    · rw [kind] at h
      exact False.elim h
    · rw [kind] at h
      exact False.elim h

private theorem ends_nothing {r : Root} {o : ObjId} {e : Event} (keeps : Keeps r o e) {ev : InvEv Place Root}
    (hev : invEvOf (fun _ => none) e (some (r, [⟨.state o, []⟩], ⟨none, []⟩)) = some ev) :
    ([⟨.state o, []⟩] : List Place).any (invalidates machineRel ev) = false ∧
      (⟨none, []⟩ : RefSupport).endedBy ev = false ∧
      (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false := by
  have base : (⟨none, []⟩ : RefSupport).endedBy ev = false := by cases ev <;> rfl
  unfold invEvOf at hev
  split at hev
  · rename_i a kind
    split at hev
    · cases hev
      exact ⟨by simp [invalidates, machineRel], base, rfl⟩
    · rename_i takes
      dsimp only at hev
      by_cases mark : (a.updateTarget || a.deferred.contains r) = true
      · rw [ite_eq_left mark] at hev
        cases hev
        exact ⟨by simp [invalidates, machineRel], base, rfl⟩
      · rw [ite_eq_right mark] at hev
        cases hev
        refine ⟨?_, base, rfl⟩
        have away := keeps.2.1 a kind takes (by exact Bool.eq_false_iff.mpr fun ha => mark (by simp [ha]))
        apply StrandLocal.any_eq_false_of
        intro q hq
        rw [List.mem_singleton.mp hq]
        show a.place.covers ⟨.state o, []⟩ = false
        cases covered : a.place.covers ⟨.state o, []⟩ with
        | false => rfl
        | true =>
          exfalso
          apply away
          generalize a.place = p at covered ⊢
          obtain ⟨root, path⟩ := p
          simp only [Place.covers, Bool.and_eq_true, beq_iff_eq] at covered
          obtain ⟨same, front⟩ := covered
          cases path with
          | nil => rw [← same]
          | cons _ _ => simp at front
    · cases hev
  · rename_i rs kind
    cases hev
    refine ⟨?_, base, ?_⟩
    · apply StrandLocal.any_eq_false_of
      intro q hq
      rw [List.mem_singleton.mp hq]
      show rs.any (fun x => Root.state o == x) = false
      exact StrandLocal.any_eq_false_of fun x hx => beq_false_of_ne fun same =>
        keeps.2.2.1 rs kind (by rw [same]; exact hx)
    · show rs.contains r = false
      cases has : rs.contains r with
      | false => rfl
      | true => exact absurd rfl (keeps.1.2.2.1 rs kind r (List.contains_iff_mem.mp has))
  · rename_i b kind
    have away : r ∉ b.holders := fun hit => keeps.1.2.2.2.2 b kind r hit rfl
    simp [away] at hev
  · simp at hev

/-- An access at another root than `r`, and not of the whole state of `o`. -/
theorem keeps_of_access {r : Root} {o : ObjId} {e : Event} {a : Access} (kind : e.kind = .access a)
    (other : a.place.root ≠ r) (state : a.place ≠ ⟨.state o, []⟩) : Keeps r o e := by
  refine ⟨⟨fun q ts b k => ?_, fun b k _ => ?_, fun rs k => ?_, fun o' k => ?_, fun w k => ?_⟩, fun b k _ _ => ?_, fun rs k => ?_,
    fun o' k => ?_⟩
  all_goals
    rw [kind] at k
    cases k
  · exact other
  · exact state

/-- A valid reference to the whole state of an object stays valid over events
that keep it. -/
theorem extend {r : Root} {o : ObjId} : ∀ (new : List Event) {t : History} {i : Nat},
    lastBind t r = some (i, [⟨.state o, []⟩], ⟨none, []⟩) → refValid t r = true → (∀ e ∈ new, Keeps r o e) →
      refValid (t ++ new.toArray) r = true := by
  intro new
  induction new with
  | nil =>
    intro t i _ valid _
    simpa using valid
  | cons e es ih =>
    intro t i bound valid all
    have keeps := all e List.mem_cons_self
    have same : lastBind (t.push e) r = lastBind t r := by
      rw [Creation.last_push]
      split
      · rename_i q ts b kind
        have other : (q == r) = false := beq_false_of_ne (keeps.1.1 q ts b kind)
        simp [other]
      · rfl
    have still := Creation.valid_push bound valid e same (by
      intro ev hev
      obtain ⟨targets, base, root⟩ := ends_nothing keeps hev
      refine ⟨targets, base, ?_⟩
      cases ev <;> exact root) (Creation.completes_other keeps.2.2.2)
    rw [ConsumeKeeps.append_cons_toArray]
    exact ih (same.trans bound) still fun x hx => all x (List.mem_cons_of_mem _ hx)

/-! ## The strands that wait -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st y : Strand P} {o : ObjId} {g : Frame P} {x : String}

/-- Strand `y` waits, its running frame `g` at the begin of a statement that
binds `x`, for the guard to take effect on its objects, of which `o` is one. -/
def Waits (R : SeqRun C P Ty) (y : Strand P) (o : ObjId) (g : Frame P) (x : String) : Prop :=
  (∃ t hd seen next, y.mode = .atomic t hd seen next ∧ o ∈ hd.held t) ∧ (∃ rest, y.frames = g :: rest) ∧ Pr.BeginAt R g x

/-- Every waiting statement's binding holds a valid reference. -/
def Valid (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, ∀ o g x, Waits R y o g x → refValid m.trace (.binding g.act x) = true

/-- That reference is the one the trace last recorded there, to the state of
one of the statement's objects. -/
theorem bound (reach : R.Reached m) (mem : y ∈ m.strands) (waits : Waits R y o g x) :
    ∃ k, Waits R y k g x ∧ ∃ i, lastBind m.trace (.binding g.act x) = some (i, [⟨.state k, []⟩], ⟨none, []⟩) := by
  obtain ⟨⟨t, hd, seen, next, mode, _⟩, ⟨rest, frames⟩, begins⟩ := waits
  obtain ⟨k, hk, held⟩ := ((Hold.hold_inv reach).wr y mem t hd seen next g rest mode frames).2.1 x begins
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reach _ _ [⟨.state k, []⟩] held rfl
  exact ⟨k, ⟨⟨t, hd, seen, next, mode, hk⟩, ⟨rest, frames⟩, begins⟩, i, last⟩

/-! ## A step keeps every waiting binding -/

/-- A step that a strand owes. -/
private theorem owed_keeps (h : R.StepFrom m s st m') {p : Pending} {tail : List Pending}
    (pending : st.pending = p :: tail) (mem : y ∈ m.strands) (waits : Waits R y o g x) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, Keeps (.binding g.act x) o e := by
  obtain ⟨reach, agree, found, step, _⟩ := id h
  obtain ⟨⟨t, hd, seen, next, mode, held⟩, ⟨rest, frames⟩, begins⟩ := waits
  obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape taken).1
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
  have acts : st ∈ m.strands := List.mem_of_find?_eq_some found
  have own : R.order.home g.act.1 = y.id :=
    ExitHistory.frame_ids reach live mem g (by rw [frames]; exact List.mem_cons_self)
  have self : R.order.home g.act.1 = s → y = st := by
    intro same
    have here : m.strand? y.id = some y := strand?_of_nodup shape.1 mem
    rw [← own, same, found] at here
    exact (Option.some.inj here).symm
  -- an activation its strand has left is none of a strand that waits
  have finished : ∀ (a : ActId) z, R.order.home a.1 = s → (st.frames = [] ∨ ExitFacts.replaced R.order st.frames a) →
      Root.binding a z ≠ .binding g.act x := by
    intro a z ours left same
    have act : a = g.act := (Root.binding.inj same).1
    have eq := self (by rw [← act]; exact ours)
    exact ExitFacts.finished_ne left g (by rw [← eq, frames]; exact List.mem_cons_self) act.symm
  have origin := pendingHeadOrigin C P Ty R m s st p tail reach live found pending
  cases p with
  | endOfLife o' recv =>
    obtain ⟨m₁, pend, ended, eq⟩ := ConsumeKeeps.endOfLife_step_shape step found pending
    cases recv with
    | none =>
      obtain ⟨new, grows, inert⟩ := (ConsumeKeeps.endOfLife_shape ended).1.trace agree.1
      exact ⟨new, by rw [eq]; exact grows, fun e he => keeps_of_inert (inert e he)⟩
    | some d =>
      -- the closed object has no handle, so no statement waits for it, and the close's result is no
      -- binding of a statement
      have due : ExitFacts.lifeReceiver R st.frames (some d) tail := origin
      rcases due with none_ | ⟨f, callers, _, to, stack, _, x', _, _, fn, j, b, rfl, point, body, _, _, off, _⟩
      · cases none_
      obtain rfl := Option.some.inj to
      obtain ⟨ob, _, _, _, strands, _, trace⟩ := ConsumeKeeps.life_shape ended
      obtain ⟨new, a, grows, kinds⟩ := trace agree.1
      have sid : st.id = s := ExitOthers.strand_id found
      have apart : o' ≠ o := by
        rintro rfl
        refine ConsumeKeeps.life_untouched h.next_live ended (by rw [eq]; rfl)
          (st' := { st with steps := st.steps + 1, pending := pend ++ tail }) (by rw [eq, ← strands]; rfl)
          (fun same => ?_) mem (.inr (by rw [mode]; exact List.contains_iff_mem.mpr held))
        obtain rfl := self (by rw [own]; exact same.trans sid)
        exact ⟨rfl, rfl⟩
      have aside : Root.binding f.act x' ≠ .binding g.act x := by
        intro same
        obtain ⟨act, rfl⟩ := Root.binding.inj same
        have fid : R.order.home f.act.1 = s :=
          (ExitHistory.frame_ids reach live acts f (by rw [stack]; exact List.mem_cons_self)).trans sid
        obtain rfl := self (by rw [← act]; exact fid)
        obtain ⟨rfl, _⟩ := List.cons.inj (stack.symm.trans frames)
        obtain ⟨fn', j', b', node, point', body', atNode, e, last, begun⟩ := begins
        rw [point] at point'
        cases point'
        obtain rfl := Option.some.inj (body.symm.trans body')
        apply off
        exact Body.mem_atomicBinders.mpr ⟨node, List.mem_of_getElem? atNode, e, Ev.mem_of_getLast? last, begun⟩
      refine ⟨new ++ [⟨s, .access { kind := .write, place := Place.binding f.act x' }, a, false⟩], ?_, fun e he => ?_⟩
      · rw [show m'.trace = m₁.trace by rw [eq]; rfl, grows]
        apply Array.ext'
        simp
      rcases List.mem_append.mp he with he | he
      rotate_left
      · rw [List.mem_singleton.mp he]
        exact keeps_of_access rfl aside fun whole => by
          have root := congrArg Place.root whole
          simp [Place.binding] at root
      have kind := List.mem_map_of_mem (f := fun e : Event => e.kind) he
      rw [kinds] at kind
      simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
      rcases kind with kind | kind
      · exact keeps_of_inert (by rw [kind]; trivial)
      · refine keeps_of_access kind (fun same => ?_) fun whole => ?_
        · cases of_ : ob.kind <;> simp [of_, ObjKind.root] at same
        · have root := congrArg Place.root whole
          cases of_ : ob.kind <;> simp [of_, ObjKind.root] at root
          exact apart root
  | release q walk =>
    obtain ⟨_, _, _, released, eq⟩ := ConsumeKeeps.release_step_shape step found pending
    obtain ⟨_, _, ext, _⟩ := ConsumeKeeps.release_shape released
    obtain ⟨new, grows, harmless⟩ := ext.trace agree.1
    refine ⟨new, by rw [eq]; exact grows, fun e he => keeps_of_harmless (harmless e he) ?_ ?_⟩
    · rcases origin with ⟨k, o', rfl⟩ | ⟨f, callers, stack, z, root, _⟩ | ⟨a, none, ours, rfl, _⟩ |
        ⟨a, z, left, ours, root, _⟩
      · intro same
        cases k <;> cases same
      · intro same
        have act : f.act = g.act := (Root.binding.inj (root.symm.trans same)).1
        have fid : R.order.home f.act.1 = s :=
          (ExitHistory.frame_ids reach live acts f (by rw [stack]; exact List.mem_cons_self)).trans
            (ExitOthers.strand_id found)
        obtain rfl := self (by rw [← act]; exact fid)
        obtain ⟨fn, j, b, node, point, body, atNode, e, last, begun⟩ := begins
        have binder : x ∈ b.atomicBinders :=
          Body.mem_atomicBinders.mpr ⟨node, List.mem_of_getElem? atNode, e, Ev.mem_of_getLast? last, begun⟩
        exact (Hold.hold_inv reach).pn _ mem g rest frames q walk (by rw [pending]; exact List.mem_cons_self) x
          same fn j b point body binder
      · exact finished a _ ours (.inl none)
      · rw [root]
        exact finished a z ours (.inr left)
    · rcases origin with ⟨k, o', rfl⟩ | ⟨f, callers, stack, z, root, _⟩ | ⟨a, none, ours, rfl, _⟩ |
        ⟨a, z, left, ours, root, _⟩
      · intro same
        cases k with
        | shared =>
          obtain rfl : o' = o := Root.state.inj same
          obtain ⟨ob, there, dead⟩ := ExitHistory.pendingObjectsEnded reach st acts
            (⟨ObjKind.root .shared o', []⟩ : Place) walk .shared o' (by rw [pending]; exact List.mem_cons_self) rfl
          obtain ⟨ob', there', alive⟩ := reach.statementsLive y mem o'
            (.inr (by rw [mode]; exact List.contains_iff_mem.mpr held))
          rw [there] at there'
          obtain rfl := Option.some.inj there'
          rw [dead] at alive
          cases alive
        | frozen => cases same
        | word => cases same
      · intro same
        rw [root] at same
        cases same
      · intro same
        cases same
      · intro same
        rw [root] at same
        cases same
  | drop a =>
    obtain ⟨left, ours, _⟩ := origin
    obtain ⟨_, _, _, _, _, eq⟩ := OwedRetire.drop_step_shape step found pending
    obtain ⟨new, grows, ends⟩ := ExitSeparate.emit_new m s (activationEnd m a) agree.1
    refine ⟨new, by rw [eq]; exact grows, fun e he => ?_⟩
    obtain ⟨roots, kind, named⟩ := OwedRetire.activationEnd_own (ends e he)
    refine ⟨ExitOthers.evApart_scopeEnd kind fun z hz => ?_, fun _ access => ?_, fun rs scope => ?_, fun o' ends => ?_⟩
    · obtain ⟨name, rfl⟩ := named z hz
      exact finished a name ours left
    · rw [kind] at access
      cases access
    · rw [kind] at scope
      cases scope
      intro there
      obtain ⟨_, root⟩ := named _ there
      cases root
    · rw [kind] at ends
      cases ends

/-- Every step of a strand keeps the binding of each statement a strand waits
at before it. -/
theorem step_keeps (h : R.StepFrom m s st m') (mem : y ∈ m.strands) (waits : Waits R y o g x) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, Keeps (.binding g.act x) o e := by
  cases pending : st.pending with
  | cons p tail => exact owed_keeps h pending mem waits
  | nil =>
    obtain ⟨reach, _, found, step, _⟩ := id h
    obtain ⟨⟨t, hd, seen, next, mode, _⟩, ⟨rest, frames⟩, _⟩ := waits
    obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape taken
    obtain rfl := Option.some.inj (found.symm.trans found')
    have here : m.strand? y.id = some y := strand?_of_nodup (reached_inv1 reach.1 reach.2.2.1).1.1 mem
    have own : R.order.home g.act.1 = y.id :=
      ExitHistory.frame_ids reach live mem g (by rw [frames]; exact List.mem_cons_self)
    have calm : ∀ {Z : Root → Prop}, OtherStrands.Quiet Z m m' → Z (.binding g.act x) →
        ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, Keeps (.binding g.act x) o e := by
      intro Z quiet named
      obtain ⟨new, grows, apart⟩ := quiet.events
      exact ⟨new, grows, fun e he => keeps_of_quiet (apart e he) named⟩
    by_cases same : y.id = s
    · have eqs : y = st := by
        rw [same, found] at here
        exact (Option.some.inj here).symm
      rw [eqs] at mode
      simp only [stepStrand, live, found, going, supplied, pending, mode, Bool.false_eq_true, ↓reduceIte] at taken
      refine calm (Z := (· = Root.binding g.act x)) ?_ rfl
      rw [eq]
      exact ((OtherStrands.Quiet.refl (ExitHistory.recording reach)).guarded taken).same rfl rfl rfl
    · exact calm (OtherStrands.step_quiet h pending same here (by rw [frames]; simp)) own

/-- A strand that waits at a statement after a step waited there before it, or
the step ran the row of the statement's begin. -/
theorem waits_from (h : R.StepFrom m s st m') (mem : y ∈ m'.strands) (waits : Waits R y o g x) :
    (∃ z ∈ m.strands, Waits R z o g x) ∨
      ∃ callers store evs t hd n, st.pending = [] ∧ st.mode = .run ∧ st.frames = g :: callers ∧
        R.result m st g = .ok store evs (.atomicBegin t hd n) := by
  obtain ⟨reach, _, found, step, _⟩ := id h
  obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (found.symm.trans found')
  have acts : st ∈ m.strands := List.mem_of_find?_eq_some found
  have there : y ∈ n.strands := by
    rw [eq] at mem
    exact mem
  obtain ⟨⟨t, hd, seen, next, mode, held⟩, ⟨rest, frames⟩, begins⟩ := id waits
  -- a step that keeps the strand's mode and frames, and one that leaves it in another mode
  have stayed : ∀ {m₃ : Machine P} {X : Strand P}, n = m₃.setStrand X → m₃.strands = m.strands →
      X.mode = st.mode → X.frames = st.frames → ∃ z ∈ m.strands, Waits R z o g x := by
    intro m₃ X moved kept sameMode sameFrames
    rw [moved, setStrand_strands, kept] at there
    rcases mem_setL there with ⟨rfl, _⟩ | ⟨old, _⟩
    · exact ⟨st, acts, ⟨t, hd, seen, next, sameMode.symm.trans mode, held⟩, ⟨rest, sameFrames.symm.trans frames⟩, begins⟩
    · exact ⟨y, old, waits⟩
  have running : ∀ {X : Strand P}, n.strands = setL m.strands X →
      (∀ o hd seen next, X.mode ≠ .atomic o hd seen next) → ∃ z ∈ m.strands, Waits R z o g x := by
    intro X strands other
    rw [strands] at there
    rcases mem_setL there with ⟨rfl, _⟩ | ⟨old, _⟩
    · exact (other _ _ _ _ mode).elim
    · exact ⟨y, old, waits⟩
  cases pending : st.pending with
  | cons p tail =>
    left
    rw [stepStrand_pending live found going supplied pending] at taken
    cases p with
    | release q walk =>
      cases released : release walk m st.id q with
      | error err => simp [pendingStep, released] at taken
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, released] at taken
        cases taken
        exact stayed rfl (release_strands released) rfl rfl
    | endOfLife o' recv =>
      cases ended : endOfLife m st.id o' recv with
      | error err => simp [pendingStep, ended] at taken
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, ended] at taken
        cases taken
        exact stayed rfl (endOfLife_strands ended) rfl rfl
    | drop a =>
      simp only [pendingStep] at taken
      split at taken
      · cases taken
      · cases taken
        exact stayed rfl (Machine.emit_strands m st.id (activationEnd m a)) rfl rfl
  | nil =>
    have shape := (reached_strands reach.1 reach.2.2.1).2.2 st acts
    rcases shape.mode with run | ⟨f, below, ids, nx, stack, join, _⟩ |
        ⟨f, below, o', hd', seen', nx, stack, atomic, _, _⟩ | ⟨f, below, k, dest, writes, produced, stack, host⟩
    · obtain ⟨f, callers, store, evs, ctl, stack, res⟩ := row_of_stepFrom h pending run
      have calm : ∀ o hd seen next, st.mode ≠ .atomic o hd seen next := by
        intro _ _ _ _ same
        rw [run] at same
        cases same
      obtain ⟨_, _, _, _, _, _, at'⟩ := SharesKept.at_of reach (SharesKept.running_of h pending run stack) res
      have kind := controlMatches_realizable at'.control
      obtain ⟨n', _, control, eq'⟩ := rowStep_of_stepFrom h pending run stack res
      have same : n'.strands = n.strands := by
        have both := congrArg Machine.strands (eq'.symm.trans eq)
        exact both
      have rows : (m.afterRow s store evs).strands = m.strands := Machine.afterRow_strands m s store evs
      cases ctl
      case goto =>
        have strands := goto_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case scopeExit =>
        obtain ⟨_, strands⟩ := scopeExit_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case call =>
        have strands := call_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case ret =>
        rcases ret_strands control with strands | ⟨_, _, _, strands⟩ | ⟨_, _, _, strands⟩ | ⟨_, _, _, strands⟩
        · rw [rows, same] at strands
          rw [strands] at there
          exact .inl ⟨y, there, waits⟩
        all_goals
          rw [rows, same] at strands
          exact .inl (running strands calm)
      case create =>
        have strands := ctlCreate_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case start =>
        obtain ⟨S, strands, _, _, _, begins', _⟩ := start_strands control
        rw [rows, same] at strands
        rw [strands] at there
        rcases mem_setL there with ⟨rfl, _⟩ | ⟨old, _⟩
        · exact (calm _ _ _ _ mode).elim
        · rcases List.mem_append.mp old with old | old
          · exact .inl ⟨y, old, waits⟩
          · rw [List.mem_singleton.mp old, begins'] at mode
            cases mode
      case join =>
        have strands := join_strands control
        rw [rows, same] at strands
        exact .inl (running strands fun _ _ _ _ e => by
          change Mode.joining _ _ _ = _ at e
          cases e)
      case joinOne =>
        obtain ⟨_, _, _, _, _, strands⟩ := joinOne_strands control
        rw [rows, same] at strands
        exact .inl (running strands fun _ _ _ _ e => by
          change Mode.joining _ _ _ = _ at e
          cases e)
      case share =>
        have strands := ctlShare_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case close =>
        obtain ⟨_, _, _, _, strands⟩ := ctlClose_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case atomicEnd =>
        obtain ⟨_, strands⟩ := ctlAtomicEnd_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case atomicBegin o' hd' nx =>
        obtain ⟨_, strands⟩ := ctlAtomicBegin_strands control
        rw [rows, same] at strands
        rw [strands] at there
        rcases mem_setL there with ⟨rfl, _⟩ | ⟨old, _⟩
        · change Mode.atomic o' hd' [] nx = _ at mode
          change f :: callers = g :: rest at frames
          cases mode
          cases frames
          exact .inr ⟨_, _, _, _, _, _, rfl, run, stack, res⟩
        · exact .inl ⟨y, old, waits⟩
      case tail =>
        have strands := tail_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case input =>
        have strands := ctlInput_strands control
        rw [rows, same] at strands
        exact .inl (running strands calm)
      case host =>
        obtain ⟨_, strands, waited⟩ := ctlHost_strands control
        rw [rows, same] at strands
        refine .inl (running strands fun _ _ _ _ e => ?_)
        rcases waited with ⟨_, now⟩ | ⟨_, now⟩
        · exact calm _ _ _ _ (now.symm.trans e)
        · cases now.symm.trans e
      case endExecution =>
        have strands := ctlEnd_strands control
        rw [rows, same] at strands
        rw [strands] at there
        exact .inl ⟨y, there, waits⟩
      all_goals simp [Control.realizable, Control.concurrent] at kind
    · obtain ⟨X, strands, _, _, _, _, _, _, _, now, _⟩ :=
        joining_strands live found going supplied pending join stack taken
      refine .inl (running strands fun _ _ _ _ e => ?_)
      rw [now] at e
      cases e
    · obtain ⟨X, strands, _, _, _, _, _, _, kind⟩ :=
        atomic_strands live found going supplied pending atomic stack taken
      rcases kind with ⟨_, still, seen'', now⟩ | ⟨_, now, _⟩
      · rw [strands] at there
        rcases mem_setL there with ⟨rfl, _⟩ | ⟨old, _⟩
        · rw [now] at mode
          cases mode
          exact .inl ⟨st, acts, ⟨_, _, _, _, atomic, held⟩, ⟨rest, still.symm.trans frames⟩, begins⟩
        · exact .inl ⟨y, old, waits⟩
      · refine .inl (running strands fun _ _ _ _ e => ?_)
        rw [now] at e
        cases e
    · have strands := resumed_strands live found going supplied pending stack host taken
      refine .inl (running strands fun _ _ _ _ e => ?_)
      change Mode.run = _ at e
      cases e

/-! ## The begin -/

/-- The row of a begin leaves each of its statement's bindings valid. -/
private theorem row_valid (d : RowDone C P Ty) {t : String} {place : RPlace Ty} {guard : AtomicHead Ty}
    (last : d.node.evs.getLast? = some (.atomicBegin t place guard)) {q : RPlace Ty} (hx : (x, q) ∈ guard.named t place) :
    refValid (RowControl.rowMachine d).trace (.binding d.f.act x) = true := by
  have only := StateLanding.alone d.toRowWhole (Ev.mem_of_getLast? last) rfl
  have after := RowControl.after_row d rowEventsAgreeShared
  have output : d.output = d.input.bindStates (guard.named t place) := by
    rw [d.output_after, only]
    rfl
  rw [output] at after
  have named : ({ name := x, targets := [.path ⟨.state x, []⟩] } : Holder Ty) ∈
      (d.input.bindStates (guard.named t place)).holders := by
    exact AState.mem_bindStates.mpr (.inr ⟨(x, q), hx, rfl⟩)
  unfold frameAgrees at after
  simp only [Bool.and_eq_true] at after
  have held := List.all_eq_true.mp after.2 _ named
  simp only [Option.isSome_none, Bool.false_or] at held
  split at held
  · split at held
    · simp only [Bool.and_eq_true] at held
      exact held.1.2
    · cases held
  · cases held

private theorem begun_valid (h : R.StepFrom m s st m') {callers : List (Frame P)} {store : Store}
    {evs : List RowEvent} {t : ObjId} {hd : Atomic} {n : P} (pending : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = g :: callers) (res : R.result m st g = .ok store evs (.atomicBegin t hd n))
    (begins : Pr.BeginAt R g x) : refValid m'.trace (.binding g.act x) = true := by
  have running := SharesKept.running_of h pending mode frames
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of_outside h.1 running res
  obtain ⟨fn', j', b', node', point, body, atNode, _, last, begun⟩ := begins
  obtain ⟨_, place, guard, _, rfl, named⟩ := Ev.begin_of_begun begun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at'.point.symm.trans point))
  obtain rfl := Option.some.inj (at'.body.symm.trans body)
  obtain rfl := Option.some.inj (at'.atNode.symm.trans atNode)
  have valid : refValid (m.afterRow s store evs).trace (.binding g.act x) = true :=
    row_valid (SharesKept.contextOf h.1 h.2.2.2.2.2.1 running frames res at') last named
  obtain ⟨_, _, control, eq⟩ := rowStep_of_stepFrom h pending mode frames res
  simp only [applyControl] at control
  split at control
  · cases control
  split at control
  · rename_i mc began
    cases control
    obtain ⟨new, grows, inert⟩ :=
      (RowControl.begins_extends began).trace ((Machine.afterRow_record _ _ _ _).trans h.2.1.1)
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    rw [eq]
    show refValid mc.trace _ = true
    rw [grows]
    exact ConsumeKeeps.refValid_extend_inert new inert _ i ts base last valid
  · cases control

/-! ## Every machine of an agreed run -/

private theorem step_valid (h : R.StepFrom m s st m') (old : Valid R m) : Valid R m' := by
  intro y mem o g x waits
  rcases waits_from h mem waits with ⟨z, before, waited⟩ | ⟨_, _, _, _, _, _, pending, mode, frames, res⟩
  · obtain ⟨_, waited, _, last⟩ := bound h.1 before waited
    obtain ⟨new, grows, keeps⟩ := step_keeps h before waited
    rw [grows]
    exact extend new last (old z before _ g x waited) keeps
  · exact begun_valid h pending mode frames res waits.2.2

/-- The strand that waits for the host's outcome waits at no atomic statement,
and the host writes nothing another strand's binding rests on. -/
private theorem production_valid (reach : R.Reached m) (record : m.record = true)
    (step : stepAt R.code R.env m (.host s) = some m') (old : Valid R m) : Valid R m' := by
  obtain ⟨st, k, dest, writes, next, live, _, _, named, _, _, strands⟩ := HostCalls.produced_strands step
  intro y mem o g x waits
  rw [strands] at mem
  rcases HostCalls.mem_setL mem with rfl | ⟨before, ne⟩
  · obtain ⟨⟨_, _, _, _, mode, _⟩, _⟩ := waits
    cases mode
  · obtain ⟨_, waits, _, last⟩ := bound reach before waits
    have here : m.strand? y.id = some y := strand?_of_nodup (reached_inv1 reach.1 reach.2.2.1).1.1 before
    obtain ⟨_, ⟨_, frames⟩, _⟩ := id waits
    have own : R.order.home g.act.1 = y.id :=
      ExitHistory.frame_ids reach live before g (by rw [frames]; exact List.mem_cons_self)
    obtain ⟨new, grows, apart⟩ := (OtherStrands.production_quiet reach record step
      (fun same => ne (same.trans named.symm)) here).events
    rw [grows]
    exact extend new last (old y before _ g x waits) fun e he => keeps_of_quiet (apart e he) own

private theorem run_valid (reach : R.Reached m) (run : R.AgreedRun m) : Valid R m := by
  induction run with
  | start _ _ =>
    intro y mem o g x waits
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
    subst mem
    obtain ⟨⟨_, _, _, _, mode, _⟩, _⟩ := waits
    cases mode
  | @step m m' src run step _ _ _ old =>
    have here : R.Reached m := reach.before (OpenStates.reaches_of_agreed run) step
    have goes := step
    cases here.2.2.1.steps goes with
    | shift sh =>
      intro y mem o g x waits
      rcases sh.mem mem with rfl | ⟨before, ne⟩
      · obtain ⟨⟨_, _, _, _, mode, _⟩, _⟩ := waits
        have mode : sh.st.mode = _ := mode
        rw [sh.mode] at mode
        cases mode
      · obtain ⟨_, waits, _, last⟩ := bound here before waits
        obtain ⟨_, ⟨_, frames⟩, _⟩ := id waits
        have own : R.order.home g.act.1 = y.id :=
          ExitHistory.frame_ids here sh.live before g (by rw [frames]; exact List.mem_cons_self)
        obtain ⟨new, grows, apart⟩ := (OtherStrands.shift_quiet here.2.2.1 sh ne y.holding).events
        rw [grows]
        exact extend new last (old here y before _ g x waits) fun e he => keeps_of_quiet (apart e he) own
    | honest step => ?_
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m s = some m' := step
      obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit taken
      obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape next
      exact step_valid ⟨here, run.agree, found, taken, run.share, run, reach.edge here.2.2.1 goes, goes⟩ (old here)
    | host s => exact production_valid here run.agree.1 step (old here)
    | terminate =>
      obtain ⟨status, _, _, strands, _, _, _, grows⟩ := stepAt_terminate step
      intro y mem o g x waits
      rw [strands] at mem
      obtain ⟨_, waits, _, last⟩ := bound here mem waits
      have more := extend [{ strand := [], kind := .hostTermination status, origin := [], byHost := true }] last
        (old here y mem _ g x waits) fun e he => by
          rw [List.mem_singleton.mp he]
          exact ⟨⟨nofun, nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun⟩
      rw [grows run.agree.1]
      refine Eq.trans (congrArg (fun t => refValid t _) (Array.ext' ?_)) more
      simp

/-- In an agreed run, a strand that waits for an atomic statement to take
effect holds a valid reference in each of the statement's bindings. -/
theorem _root_.Kernel.atomicBindingValid (reach : R.Reached m) (run : R.AgreedRun m) (mem : y ∈ m.strands)
    {hd : Atomic} {seen : List (Held × Nat)} {next : P} {rest : List (Frame P)}
    (mode : y.mode = .atomic o hd seen next) (frames : y.frames = g :: rest) (begins : Pr.BeginAt R g x) :
    refValid m.trace (.binding g.act x) = true :=
  run_valid reach run y mem o g x ⟨⟨o, hd, seen, next, mode, hd.target_mem_held o⟩, ⟨rest, frames⟩, begins⟩

end WaitingValid
end Kernel
