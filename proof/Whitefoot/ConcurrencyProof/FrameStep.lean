module

public import Whitefoot.ConcurrencyProof.ShiftWalk
public import Whitefoot.ConcurrencyProof.MemberLineage.Origins
public import Whitefoot.PartUpdates

/-! # A step changes only what it owns (#1197)

Proves `FrameRecords` and `FrameWrites` (`ConcurrencyLemmas.lean`): a step of
strand `s` changes no other strand's record but those it starts, no object's
record but those its events name, and no other counts or members through
cleanup. A retry then retires its own private subtree. A step changes what a place holds only under a place one of its events
writes or consumes or in a binding of an activation it begins or ends.

The proof is one instance of the walk over every kind of step
(`StepWalk.lean`): `Rel s a m` relates the machine `a` the step is taken from
to each machine `m` the step builds, and says that `m` differs from `a` only
where the events the step appended so far, or the activations it began or
ended so far, say. A root there throughout goes from its value at `a` to its
value at `m` by writes at the places those events name (`Edits`).
The machine step’s drops are characterized separately in `StepActs.lean`. It rests on an
invariant of every machine an execution reaches (`Inv`): the trace is kept;
every binding that holds a value belongs to an activation that exists; every
activation is numbered below its origin's count of activations and runs in an
origin whose every edge is below its parent's count of starts
(`Lineage.Reserved`), as do every strand and every frame. So the activation a
call, a start or a member begins exists nowhere before the step.

Each operation's lemma takes `Rel s a m` to the machine after it; the
operations a step composes keep the relation only whole, since an object step
changes an object before it appends the event that names it.
-/

@[expose] public section


namespace Kernel
namespace FrameStep

open Lineage (Reserved)

variable {P : Type}

/-! ## Values and the store -/

/-- Setting the value at a path leaves the value at every path neither under
it nor above it. -/
theorem at?_setAt_apart : ∀ (p : Path) (v : Owned) (w : Option Owned) (v' : Owned) (q : Path),
    v.setAt p w = some v' → p.isPrefixOf q = false → q.isPrefixOf p = false → v'.at? q = v.at? q := by
  intro p v w v' q hs hpq hqp
  cases p with
  | nil => simp [List.isPrefixOf] at hpq
  | cons i rest =>
    apply (Owned.setAt_reads rest i v v' w hs).2 q
    · exact fun h => Bool.eq_false_iff.mp hpq (List.isPrefixOf_iff_prefix.mpr h)
    · exact fun h => Bool.eq_false_iff.mp hqp (List.isPrefixOf_iff_prefix.mpr h)

theorem setRoot_acts (t : Store) (r : Root) (h : Option Held) : (t.setRoot r h).acts = t.acts := by
  cases h <;> rfl

theorem rootExists_setRoot (t : Store) (r : Root) (h : Option Held) (x : Root) :
    (t.setRoot r h).rootExists x = t.rootExists x := by
  cases h <;> rfl

/-- A write of a place under a path of one or more steps sets its root to a
value the root held, changed at that path. -/
theorem put_cons {s s' : Store} {p : Place} {w : Option Held} {i : Nat} {rest : Path}
    (hpath : p.path = i :: rest) (hp : s.put p w = some s') :
    ∃ v v' w', s.root? p.root = some (.owned v) ∧ v.setAt (i :: rest) w' = some v' ∧
      s' = s.setRoot p.root (some (.owned v')) := by
  cases hr : s.root? p.root with
  | none => simp [Store.put, hpath, hr] at hp
  | some h =>
    cases h with
    | owned v =>
      cases w with
      | none =>
        simp only [Store.put, hpath, hr] at hp
        obtain ⟨v', hv', rfl⟩ := WinFacts.map_some hp
        exact ⟨v, v', none, rfl, hv', rfl⟩
      | some x =>
        cases x with
        | owned x =>
          simp only [Store.put, hpath, hr] at hp
          obtain ⟨v', hv', rfl⟩ := WinFacts.map_some hp
          exact ⟨v, v', some x, rfl, hv', rfl⟩
        | ref _ => simp [Store.put, hpath, hr] at hp
        | range _ _ => simp [Store.put, hpath, hr] at hp
    | ref _ => simp [Store.put, hpath, hr] at hp
    | range _ _ => simp [Store.put, hpath, hr] at hp

/-- A write sets the root of its place, to a value only where the write gives
one or the root held one. -/
theorem put_root {s s' : Store} {p : Place} {w : Option Held} (hp : s.put p w = some s') :
    ∃ h, s' = s.setRoot p.root h ∧ (h.isSome = true → w.isSome = true ∨ (s.root? p.root).isSome = true) := by
  cases hpath : p.path with
  | nil =>
    have e : s' = s.setRoot p.root w := by
      simp only [Store.put, hpath] at hp
      exact (Option.some.inj hp).symm
    exact ⟨w, e, fun h => .inl h⟩
  | cons i rest =>
    obtain ⟨v, v', w', hv, _, rfl⟩ := put_cons hpath hp
    exact ⟨_, rfl, fun _ => .inr (by simp [hv])⟩

theorem put_acts {s s' : Store} {p : Place} {w : Option Held} (hp : s.put p w = some s') :
    s'.acts = s.acts := by
  obtain ⟨h, rfl, _⟩ := put_root hp
  exact setRoot_acts _ _ _

/-- A write changes what no place apart from its own holds. -/
theorem get?_put_apart {s s' : Store} {p q : Place} {w : Option Held}
    (hp : s.put p w = some s') (apart : p.overlaps q = false) : s'.get? q = s.get? q := by
  have h1 : p.covers q = false := by
    cases hc : p.covers q with
    | false => rfl
    | true => simp [Place.overlaps, hc] at apart
  have h2 : q.covers p = false := by
    cases hc : q.covers p with
    | false => rfl
    | true => simp [Place.overlaps, hc] at apart
  cases hpath : p.path with
  | nil =>
    have e : s' = s.setRoot p.root w := by
      simp only [Store.put, hpath] at hp
      exact (Option.some.inj hp).symm
    subst e
    by_cases hr : q.root = p.root
    · simp [Place.covers, hr, hpath] at h1
    · exact Store.get?_setRoot_other _ _ hr
  | cons i rest =>
    obtain ⟨v, v', w', hv, hset, rfl⟩ := put_cons hpath hp
    by_cases hr : q.root = p.root
    · cases hq : q.path with
      | nil => simp [Place.covers, hr, hq] at h2
      | cons j qr =>
        have a1 : (i :: rest).isPrefixOf (j :: qr) = false := by
          simpa [Place.covers, hr, hpath, hq] using h1
        have a2 : (j :: qr).isPrefixOf (i :: rest) = false := by
          simpa [Place.covers, hr, hpath, hq] using h2
        simp only [Store.get?, hq, hr, Store.root?_setRoot_self, hv]
        rw [at?_setAt_apart (i :: rest) v w' v' (j :: qr) hset a1 a2]
    · exact Store.get?_setRoot_other _ _ hr

theorem put_overlaps {s s' : Store} {p q : Place} {w : Option Held}
    (hp : s.put p w = some s') (hq : s'.get? q ≠ s.get? q) : p.overlaps q = true := by
  cases ho : p.overlaps q with
  | true => rfl
  | false => exact absurd (get?_put_apart hp ho) hq

theorem get?_of_root {t t' : Store} {q : Place} (h : t'.root? q.root = t.root? q.root) :
    t'.get? q = t.get? q := by
  simp only [Store.get?, h]

theorem get?_of_root?_none {t : Store} {q : Place} (h : t.root? q.root = none) : t.get? q = none := by
  cases hq : q.path <;> simp [Store.get?, hq, h]

/-- Root `r` goes from its value in `s` to its value in `t` by writes, one
after another, each at a place of it and of a content that `S` holds of. -/
inductive Edits (S : Place → Option Held → Prop) (r : Root) (s : Store) : Store → Prop
  | refl : Edits S r s s
  | put {t u : Store} {p : Place} {w : Option Held} :
    Edits S r s t → S p w → p.root = r → t.put p w = some u → Edits S r s u
  | same {t u : Store} : Edits S r s t → u.root? r = t.root? r → Edits S r s u

theorem Edits.mono {S S' : Place → Option Held → Prop} {r : Root} {s t : Store} (h : Edits S r s t)
    (sub : ∀ p w, S p w → S' p w) : Edits S' r s t := by
  induction h with
  | refl => exact .refl
  | put _ here root put ih => exact .put ih (sub _ _ here) root put
  | same _ eq ih => exact .same ih eq

theorem Edits.within {S S' : Place → Option Held → Prop} {r : Root} {s t : Store} (h : Edits S r s t)
    (sub : ∀ p w, S p w → p.root = r → S' p w) : Edits S' r s t := by
  induction h with
  | refl => exact .refl
  | put _ here root put ih => exact .put ih (sub _ _ here root) root put
  | same _ eq ih => exact .same ih eq

theorem Edits.trans {S : Place → Option Held → Prop} {r : Root} {s t u : Store} (h : Edits S r s t)
    (h' : Edits S r t u) : Edits S r s u := by
  induction h' with
  | refl => exact h
  | put _ here root put ih => exact .put ih here root put
  | same _ eq ih => exact .same ih eq

theorem Edits.of_put {S : Place → Option Held → Prop} {s t : Store} {p : Place} {w : Option Held}
    (put : s.put p w = some t) (here : S p w) (r : Root) : Edits S r s t := by
  by_cases root : p.root = r
  · exact .put .refl here root put
  · obtain ⟨_, rfl, _⟩ := put_root put
    exact .same .refl (Store.root?_setRoot_other _ _ (Ne.symm root))

theorem Edits.changes {S : Place → Option Held → Prop} {r : Root} {s t : Store} (h : Edits S r s t) {q : Place}
    (root : q.root = r) (hq : t.get? q ≠ s.get? q) : ∃ p w, S p w ∧ p.overlaps q = true := by
  induction h with
  | refl => exact absurd rfl hq
  | @put t u p w _ here _ put ih =>
    by_cases same : u.get? q = t.get? q
    · exact ih (by rwa [same] at hq)
    · exact ⟨p, w, here, put_overlaps put same⟩
  | same _ eq ih => exact ih fun kept => hq ((get?_of_root (root.symm ▸ eq)).trans kept)

/-- Every binding that holds a value belongs to an activation that exists. -/
def Bound (t : Store) : Prop :=
  ∀ act name, (t.root? (.binding act name)).isSome = true → act ∈ t.acts

theorem defined_root {acc : Access} {t : Store} {hs : List ObjId} (h : acc.defined t hs = true) :
    t.rootExists acc.place.root = true := by
  cases hr : t.rootExists acc.place.root with
  | true => rfl
  | false => simp [Access.defined, Store.placeExists, hr] at h

theorem placeExists_root {t : Store} {p : Place} (h : t.placeExists p = true) :
    t.rootExists p.root = true := by
  cases hr : t.rootExists p.root with
  | true => rfl
  | false => simp [Store.placeExists, hr] at h

theorem put_bound {s s' : Store} {p : Place} {w : Option Held} (hp : s.put p w = some s')
    (b : Bound s) (ex : w = none ∨ s.rootExists p.root = true) : Bound s' := by
  obtain ⟨h, rfl, hh⟩ := put_root hp
  intro act name hsome
  rw [setRoot_acts]
  by_cases hr : Root.binding act name = p.root
  · rw [hr, Store.root?_setRoot_self] at hsome
    rcases hh hsome with hw | hs
    · rcases ex with rfl | ex
      · simp at hw
      · rw [← hr] at ex
        simpa [Store.rootExists, List.contains_iff_mem] using ex
    · exact b act name (by rw [hr]; exact hs)
  · rw [Store.root?_setRoot_other _ _ hr] at hsome
    exact b act name hsome

theorem setRoot_bound {t : Store} (b : Bound t) {r : Root} (h : Option Held)
    (nb : ∀ act name, r ≠ .binding act name) : Bound (t.setRoot r h) := by
  intro act name hs
  rw [Store.root?_setRoot_other _ _ (fun e => nb act name e.symm)] at hs
  rw [setRoot_acts]
  exact b act name hs

theorem root_not_binding (k : ObjKind) (o : ObjId) : ∀ act name, k.root o ≠ .binding act name := by
  intro act name
  cases k <;> simp [ObjKind.root]

theorem bindArgs_roots (t : Store) (act : ActId) (args : List (String × Held)) :
    (bindArgs t act args).acts = act :: t.acts ∧
      ∀ r, (∀ n, r ≠ .binding act n) → (bindArgs t act args).root? r = t.root? r := by
  suffices ∀ b : Store,
      (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) b).acts = b.acts ∧
      ∀ r, (∀ n, r ≠ .binding act n) →
        (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) b).root? r = b.root? r from
    this (t.beginActivation act)
  induction args with
  | nil => exact fun _ => ⟨rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    intro b
    rw [List.foldl_cons]
    exact ⟨(ih _).1.trans (setRoot_acts _ _ _),
      fun r nr => ((ih _).2 r nr).trans (Store.root?_setRoot_other _ _ (nr _))⟩

theorem bindArgs_bound {t : Store} (b : Bound t) (act : ActId) (args : List (String × Held)) :
    Bound (bindArgs t act args) := by
  obtain ⟨ha, hr⟩ := bindArgs_roots t act args
  intro act' name hs
  rw [ha]
  by_cases e : act' = act
  · rw [e]
    exact List.mem_cons_self
  · rw [hr _ (fun n h => e (Root.binding.inj h).1)] at hs
    exact List.mem_cons_of_mem _ (b act' name hs)

theorem root?_drop_other (t : Store) (act : ActId) {r : Root} (h : ∀ n, r ≠ .binding act n) :
    (t.dropActivation act).root? r = t.root? r := by
  unfold Store.dropActivation Store.root?
  simp only
  congr 1
  apply own_find?_filter_of_keeps
  intro x hx
  rw [beq_iff_eq.mp hx]
  cases r with
  | binding a n => exact bne_iff_ne.mpr fun e => h n (by rw [e])
  | _ => rfl

theorem root?_drop_self (t : Store) (act : ActId) (n : String) :
    (t.dropActivation act).root? (.binding act n) = none := by
  unfold Store.dropActivation Store.root?
  simp only
  rw [own_find?_filter_of_drops]
  · rfl
  · intro x hx
    rw [beq_iff_eq.mp hx]
    simp

theorem mem_drop {t : Store} {act act' : ActId} :
    act' ∈ (t.dropActivation act).acts ↔ act' ∈ t.acts ∧ act' ≠ act := by
  simp [Store.dropActivation, List.mem_filter]

/-! ## The machine's records -/

theorem emit_store (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).store = m.store := by
  unfold Machine.emit; split <;> rfl

/-- The events `emit` appends. -/
def emitted (m : Machine P) (y : StrandId) (ks : List EvKind) : List Event :=
  ks.map fun k => { strand := y, kind := k, origin := m.originOf y }

theorem emit_eq (m : Machine P) (y : StrandId) (ks : List EvKind) (hr : m.record = true) :
    m.emit y ks = { m.noteBindings ks with trace := m.trace ++ (emitted m y ks).toArray } := by
  simp [Machine.emit, Machine.noteBindings, emitted, hr]

theorem trace_toList_append (b : Array Event) (l : List Event) : (b ++ l.toArray).toList = b.toList ++ l := by
  simp

theorem emitted_kind {m : Machine P} {y : StrandId} {ks : List EvKind} {k : EvKind} (hk : k ∈ ks) :
    ∃ e ∈ emitted m y ks, e.kind = k :=
  ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩

private theorem mapped (t : Strand P) (x : StrandId) (xs : List (Strand P)) :
    (xs.map fun a => if a.id == t.id then t else a).find? (·.id == x) =
      (xs.find? (·.id == x)).map (fun a => if x = t.id then t else a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, ih]
    by_cases same : a.id = t.id
    · by_cases hit : t.id = x
      · simp [same, hit]
      · have miss : (t.id == x) = false := by simp [hit]
        simp [same, miss]
    · by_cases hit : a.id = x
      · subst x; simp [same]
      · have miss : (a.id == x) = false := by simp [hit]
        simp [same, miss]

theorem strand?_setStrand_other (m : Machine P) {st : Strand P} {t : StrandId} (ne : t ≠ st.id) :
    (m.setStrand st).strand? t = m.strand? t := by
  unfold Machine.strand? Machine.setStrand
  dsimp only
  rw [mapped]
  cases m.strands.find? (·.id == t) <;> simp [ne]

/-- The record a machine has for a strand, once set, is the one set. -/
theorem strand?_setStrand_self (m : Machine P) {st y : Strand P} {t : StrandId} (ht : st.id = t)
    (hy : m.strand? t = some y) : (m.setStrand st).strand? t = some st := by
  subst ht
  have hy' : m.strands.find? (·.id == st.id) = some y := hy
  show (m.strands.map fun x => if x.id == st.id then st else x).find? (·.id == st.id) = some st
  rw [mapped, hy']
  simp

/-- Ordinary returns and successful guards keep the remaining stack
exactly. A retry restores the saved points, with the very same activation
and origin at each depth. -/
def ReturnedTo (attempt : Option (GuardAttempt P)) (below : List (Frame P)) (next : Strand P) : Prop :=
  next.frames = below ∨ ∃ g, attempt = some g ∧ next.frames = g.frames ∧
    next.mode = .atomic g.target g.header [] g.entry ∧ next.attempt = none ∧ next.holding = [] ∧
    below.map Frame.act = g.frames.map Frame.act ∧ below.map Frame.origin = g.frames.map Frame.origin

theorem ReturnedTo.length {a : Option (GuardAttempt P)} {fs : List (Frame P)} {next : Strand P}
    (h : ReturnedTo a fs next) : next.frames.length = fs.length := by
  rcases h with eq | ⟨g, _, eq, _, _, _, acts, _⟩
  · rw [eq]
  · rw [eq]
    simpa using congrArg List.length acts.symm

theorem ReturnedTo.ordinary {fs : List (Frame P)} {next : Strand P}
    (h : ReturnedTo none fs next) : next.frames = fs := by
  rcases h with eq | ⟨_, bad, _⟩
  · exact eq
  · cases bad

theorem resume_stack {m n : Machine P} {st x : Strand P} {s : StrandId}
    {order : List StrandId} {eff es : List Effect} {ds : List Place}
    (found : m.strand? s = some x) (id : st.id = s)
    (ok : resumeCaller order eff m st ds = .next n es) :
    ∃ y, n.strand? s = some y ∧ ReturnedTo st.attempt st.frames y := by
  unfold resumeCaller at ok
  split at ok
  · rename_i g active
    split at ok
    · rename_i test
      have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).2
      obtain ⟨acts, origins⟩ := Bool.and_eq_true_iff.mp pair
      split at ok <;> try contradiction
      unfold finishGuard at ok
      split at ok
      · cases ok
      · rename_i answer reads evaluated
        let v := ({ m with store := m.store.setRoot g.result none } : Machine P).emit st.id
          (g.resultEvents reads)
        have here : v.strand? s = some x := by
          unfold Machine.strand? v
          rw [Machine.emit_strands]
          exact found
        simp only [settleGuard] at ok
        split at ok
        · cases ok
          have keep : (v.emit st.id (g.header.effects g.target)).strand? s = some x := by
            unfold Machine.strand?
            rw [Machine.emit_strands]
            exact here
          refine ⟨_, strand?_setStrand_self _ ?_ keep, .inl rfl⟩
          exact id
        · by_cases ready : g.canRetire v st.id = true
          · rw [ite_eq_left ready] at ok
            cases ok
            have keep : (g.retire v).strand? s = some x := by
              simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
              have outside : g.child s = false := by rw [← id]; exact ready.1.1.1.2
              rw [StepWalk.strand_retire, outside]
              exact here
            refine ⟨_, strand?_setStrand_self _ ?_ keep, .inr ⟨g, active, rfl, rfl, rfl, rfl, ?_, ?_⟩⟩
            · exact id
            · exact beq_iff_eq.mp acts
            · exact beq_iff_eq.mp origins
          · rw [ite_eq_right ready] at ok
            cases ok
    · cases ok
      exact ⟨st, strand?_setStrand_self _ id found, .inl rfl⟩
  · cases ok
    exact ⟨st, strand?_setStrand_self _ id found, .inl rfl⟩

theorem setStrand_mem {m : Machine P} {st y : Strand P} (h : y ∈ (m.setStrand st).strands) :
    y = st ∨ y ∈ m.strands := by
  obtain ⟨z, hz, e⟩ := List.mem_map.mp h
  split at e
  · exact .inl e.symm
  · exact .inr (e ▸ hz)

theorem find?_append_some {α : Type} {l₁ l₂ : List α} {p : α → Bool} {x : α} (h : l₁.find? p = some x) :
    (l₁ ++ l₂).find? p = some x := by
  rw [List.find?_append, h]
  rfl

theorem find?_append_none {α : Type} {l₁ l₂ : List α} {p : α → Bool} (h : l₁.find? p = none) :
    (l₁ ++ l₂).find? p = l₂.find? p := by
  rw [List.find?_append, h]
  rfl

theorem obj?_setObj_other (m : Machine P) {o o' : ObjId} (v : Obj) (ne : o' ≠ o) :
    (m.setObj o v).obj? o' = m.obj? o' := by
  let update := fun (p : ObjId × Obj) => if p.1 == o then (p.1, v) else p
  have key : ((fun p : ObjId × Obj => p.1 == o') ∘ update) = (fun p => p.1 == o') := by
    funext p
    simp only [Function.comp_apply, update]
    split <;> rfl
  change ((m.objects.map update).find? (·.1 == o')).map (·.2) = _
  rw [List.find?_map, key]
  unfold Machine.obj?
  cases hf : m.objects.find? (·.1 == o') with
  | none => rfl
  | some p =>
    have hp : p.1 = o' := by simpa using List.find?_some hf
    have miss : (p.1 == o) = false := by simp [hp, ne]
    show some (update p).2 = some p.2
    simp only [update, miss, Bool.false_eq_true, ↓reduceIte]

theorem counts_ite (m : Machine P) (o : StrandId) (c : Counts) (y : StrandId) :
    (m.setCounts o c).counts y = if y = o then c else m.counts y := by
  by_cases e : y = o
  · rw [ite_eq_left e, e]
    exact StepWalk.counts_setCounts m o c
  · rw [ite_eq_right e]
    exact StepWalk.counts_setCounts_other m c e

theorem counts_of_origins {m n : Machine P} {o : StrandId} {c : Counts}
    (h : n.origins = (o, c) :: m.origins.filter (·.1 != o)) (y : StrandId) :
    n.counts y = if y = o then c else m.counts y := by
  have e : n.counts y = (m.setCounts o c).counts y := by
    unfold Machine.counts
    rw [h]
    try rfl
  rw [e, counts_ite]

theorem objects_access_word {e : Event} {x : Access} {w : ObjId} (he : e.kind = .access x)
    (hw : x.place.root = .word w) : w ∈ e.objects := by
  simp [Event.objects, he, hw, EvKind.objectUse]

theorem access_mem_ofWrite (acc : Access) (p : Place) (v : Held) :
    EvKind.access acc ∈ EvKind.ofWrite acc p v := by
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> simp [RowEvent.toEvKind]

theorem rowAccess_mem_ofWrite (acc : Access) (p : Place) (v : Held) :
    RowEvent.access acc none ∈ RowEvent.ofWrite acc p v := by
  unfold RowEvent.ofWrite
  split <;> simp

theorem reservedGrow {m n : Machine P} {z : StrandId} (h : Reserved m z)
    (g : ∀ y, (m.counts y).started ≤ (n.counts y).started) : Reserved n z :=
  fun o i pre => Nat.lt_of_lt_of_le (h o i pre) (g o)

theorem reservedChild {m : Machine P} {o : StrandId} {j : Nat} (h : Reserved m o)
    (lt : j < (m.counts o).started) : Reserved m (o ++ [j]) := by
  intro y i pre
  rcases Lineage.lastChild pre with sub | eq
  · exact h y i sub
  · obtain ⟨rfl, rfl⟩ := Lineage.sameEdge eq
    exact lt

theorem reservedNil (m : Machine P) : Reserved m [] := by
  intro o i pre
  have := Lineage.lengthLe pre
  simp at this

/-! ## The invariant and the relation -/

/-- What every machine an execution reaches keeps, on which the frame rests. -/
structure Inv (m : Machine P) : Prop where
  record : m.record = true
  bound : Bound m.store
  acts : ∀ act ∈ m.store.acts, act.2 < (m.counts act.1).acts ∧ Reserved m act.1
  ids : ∀ y ∈ m.strands, Reserved m y.id
  frames : ∀ y ∈ m.strands, ∀ g ∈ y.frames, Reserved m g.origin
  first : ∀ x, 0 < (m.counts x).acts

/-- Activation `act` is one `m`'s counts have numbered, under an origin `m`
has reserved: every activation of a machine the invariant holds of is. -/
def Allocated (m : Machine P) (act : ActId) : Prop :=
  act.2 < (m.counts act.1).acts ∧ Reserved m act.1

/-- A surviving origin keeps all its edges. At the issuer the edge
must precede the reservation. Below it no counter on the path is reset. -/
theorem reserved_retire {m : Machine P} {g : GuardAttempt P} {t : StrandId}
    (old : Reserved m t) (outside : g.child t = false) : Reserved (g.retire m) t := by
  intro o i pre
  have outsideO : g.child o = false := by
    cases hit : g.child o with
    | false => rfl
    | true =>
      have bad := StepWalk.child_below hit ((List.prefix_append o [i]).trans pre)
      rw [outside] at bad
      contradiction
  rw [StepWalk.counts_retire, outsideO, ite_eq_right (by decide : ¬ false = true)]
  split
  · subst o
    apply Nat.lt_of_not_ge
    intro bound
    have bad := (StepWalk.child_iff g t).mpr ⟨i, bound, pre⟩
    rw [outside] at bad
    contradiction
  · exact old o i pre

theorem allocated_retire {m : Machine P} {g : GuardAttempt P} {act : ActId}
    (old : Allocated m act) (outside : g.localAct act = false) : Allocated (g.retire m) act := by
  simp only [GuardAttempt.localAct, Bool.or_eq_false_iff] at outside
  refine ⟨?_, reserved_retire old.2 outside.1⟩
  rw [StepWalk.counts_retire, outside.1, ite_eq_right (by decide : ¬ false = true)]
  split
  · rename_i same
    have small := outside.2
    simp [same] at small
    exact small
  · exact old.1

/-- An event among `new` writes the content `w` at the place `p`, or consumes
it: only a consumption leaves the place with no value. -/
def WrittenAt (new : List Event) (p : Place) (w : Option Held) : Prop :=
  ∃ e ∈ new, ∃ x, e.kind = .access x ∧ x.writes = true ∧ x.place = p ∧ (w = none → x.kind = .consume)

theorem WrittenAt.left {new more : List Event} (p : Place) (w : Option Held) (h : WrittenAt new p w) :
    WrittenAt (new ++ more) p w :=
  have ⟨e, he, rest⟩ := h
  ⟨e, List.mem_append_left _ he, rest⟩

theorem WrittenAt.right {new more : List Event} (p : Place) (w : Option Held) (h : WrittenAt more p w) :
    WrittenAt (new ++ more) p w :=
  have ⟨e, he, rest⟩ := h
  ⟨e, List.mem_append_right _ he, rest⟩

/-- Machine `m`, built by strand `s`'s step from `a`, differs from `a` only
where the step's events so far or the activations it began or ended say. An
activation it began is one `a`'s counts had not numbered. Retirement
ends this interval of monotone allocation (`After.retry`). -/
structure Rel (s : StrandId) (a m : Machine P) : Prop where
  old : Inv a
  retired : m.retiredTaken = a.retiredTaken
  now : Inv m
  trace : a.trace.toList <+: m.trace.toList
  strands : ∀ t, t ≠ s → m.strand? t ≠ a.strand? t →
    a.strand? t = none ∧ ∃ e ∈ stepEvents a m, e.kind = .start t
  objects : ∀ o, m.obj? o ≠ a.obj? o → ∃ e ∈ stepEvents a m, o ∈ e.objects
  counts : ∀ y, y ≠ a.originOf s → m.counts y = a.counts y
  grow : ∀ y, (a.counts y).acts ≤ (m.counts y).acts ∧ (a.counts y).started ≤ (m.counts y).started
  members : ∀ y ∈ a.members, y ∈ m.members
  store : ∀ q, m.store.get? q ≠ a.store.get? q → InFootprint a m q
  numbered : ∀ act ∈ m.store.acts, act ∈ a.store.acts ∨ ¬ Allocated a act
  /-- A release walk is recorded only for an object the step's origin
  creates: the identity of an object is its creating origin and a count. -/
  walks : ∀ o, m.walk? o ≠ a.walk? o → o.1 = a.originOf s
  /-- A root there throughout changes by the writes the events name. -/
  edits : ∀ r, (∀ act name, r = .binding act name → act ∈ a.store.acts ∧ act ∈ m.store.acts) →
    Edits (WrittenAt (stepEvents a m)) r a.store m.store

variable {s y : StrandId} {a m n : Machine P} {x st : Strand P}

/-- A surviving strand keeps the same lookup for each outstanding child,
including children of a suspended caller. -/
theorem retire_child_lookup {g : GuardAttempt P} (ready : g.canRetire m s = true)
    (mem : st ∈ m.strands) (outside : g.child st.id = false)
    {i : StrandId} (named : i ∈ st.childIds) :
    (g.retire m).strand? i = m.strand? i := by
  rw [StepWalk.strand_retire]
  split
  · rename_i hit
    have bad : m.strands.any g.usesPrivate = true := by
      refine List.any_eq_true.mpr ⟨st, mem, ?_⟩
      simp only [GuardAttempt.usesPrivate, outside, Bool.false_eq_true, ↓reduceIte]
      exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr
        (.inl (List.any_eq_true.mpr ⟨i, named, hit⟩))))
    simp [GuardAttempt.canRetire, bad] at ready
  · rfl

theorem retire_saved_child {g : GuardAttempt P} (ready : g.canRetire m s = true)
    (mem : st ∈ m.strands) (outside : g.child st.id = false) (saved : st.attempt = some g)
    {i : StrandId} (named : i ∈ g.frames.flatMap Frame.children) :
    i ∈ st.frames.flatMap Frame.children := by
  apply Classical.byContradiction
  intro missing
  have bad : m.strands.any g.usesPrivate = true := by
    refine List.any_eq_true.mpr ⟨st, mem, ?_⟩
    simp only [GuardAttempt.usesPrivate, outside, Bool.false_eq_true, ↓reduceIte, saved, Option.any_some]
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr
      (.inr (List.any_eq_true.mpr ⟨i, named, by simp [missing]⟩))))
  simp [GuardAttempt.canRetire, bad] at ready

/-- The precise cleanup obligations at retirement. In particular a
surviving strand must not retain a frame running in a private origin. -/
theorem Inv.retire (h : Inv m) (g : GuardAttempt P)
    (positive : 0 < g.base.acts)
    (gone : ∀ act ∈ m.store.acts, g.localAct act = false)
    (outside : ∀ y ∈ m.strands, g.child y.id = false →
      ∀ f ∈ y.frames, g.child f.origin = false) : Inv (g.retire m) := by
  refine ⟨h.record, h.bound, fun act mem => allocated_retire (h.acts act mem) (gone act mem), ?_, ?_, ?_⟩
  · intro y mem
    change y ∈ m.strands.filter (fun z => !g.child z.id) at mem
    obtain ⟨old, keep⟩ := List.mem_filter.mp mem
    exact reserved_retire (h.ids y old) (by simpa only [Bool.not_eq_true'] using keep)
  · intro y mem f hf
    change y ∈ m.strands.filter (fun z => !g.child z.id) at mem
    obtain ⟨old, keep⟩ := List.mem_filter.mp mem
    exact reserved_retire (h.frames y old f hf) (outside y old (by simpa only [Bool.not_eq_true'] using keep) f hf)
  · intro t
    rw [StepWalk.counts_retire]
    split
    · exact Nat.zero_lt_succ _
    · split
      · exact positive
      · exact h.first t

theorem Inv.origin (h : Inv a) (hs : a.strand? s = some x) : Reserved a (a.originOf s) := by
  have mem : x ∈ a.strands := List.mem_of_find?_eq_some hs
  simp only [Machine.originOf, hs, Strand.origin]
  cases hf : x.frames with
  | nil => exact h.ids x mem
  | cons f rest => exact h.frames x mem f (by rw [hf]; exact List.mem_cons_self)

theorem Inv.congr (h : Inv m) (record : n.record = m.record) (store : n.store = m.store)
    (strands : n.strands = m.strands) (origins : n.origins = m.origins) : Inv n := by
  have counts : ∀ y, n.counts y = m.counts y := fun y => by
    unfold Machine.counts
    rw [origins]
  have res : ∀ z, Reserved m z → Reserved n z := fun z r =>
    reservedGrow r (fun y => Nat.le_of_eq (by rw [counts y]))
  refine ⟨by rw [record]; exact h.record, by rw [store]; exact h.bound, ?_, ?_, ?_, ?_⟩
  · intro act hact
    rw [store] at hact
    obtain ⟨lt, r⟩ := h.acts act hact
    exact ⟨by rw [counts]; exact lt, res _ r⟩
  · intro y hy
    rw [strands] at hy
    exact res _ (h.ids y hy)
  · intro y hy g hg
    rw [strands] at hy
    exact res _ (h.frames y hy g hg)
  · intro x
    rw [counts]
    exact h.first x

theorem Rel.refl (h : Inv a) : Rel s a a where
  old := h
  retired := rfl
  now := h
  trace := List.prefix_refl _
  strands := fun _ _ ne => absurd rfl ne
  objects := fun _ ne => absurd rfl ne
  counts := fun _ _ => rfl
  grow := fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  members := fun _ hy => hy
  store := fun _ ne => absurd rfl ne
  numbered := fun _ h => .inl h
  walks := fun _ ne => absurd rfl ne
  edits := fun _ _ => .refl

theorem stepEvents_extend {a m n : Machine P} (pre : a.trace.toList <+: m.trace.toList) {new : List Event}
    (ext : n.trace.toList = m.trace.toList ++ new) : stepEvents a n = stepEvents a m ++ new := by
  unfold stepEvents
  rw [ext, List.drop_append_of_le_length]
  simpa using pre.length_le

/-- The events of a list that write or consume a place overlapping `q`. -/
def Written (new : List Event) (q : Place) : Prop :=
  ∃ e ∈ new, ∃ x, e.kind = .access x ∧ x.writes = true ∧ x.place.overlaps q = true

/-- The relation goes on from `m` to `n` where `n` appends the events `new`,
changes another strand's record only by appending one the events start, an
object only where the events so far name it, the counts only of the step's
origin and no fewer, keeps every member, begins only activations `a` did not
have and ends none, and changes a place only under one the events write or in a
binding of an activation it began. -/
theorem Rel.extend (h : Rel s a m) (new : List Event)
    (trace : n.trace.toList = m.trace.toList ++ new) (inv : Inv n)
    (strands : ∀ t, t ≠ s → n.strand? t ≠ m.strand? t → m.strand? t = none ∧ ∃ e ∈ new, e.kind = .start t)
    (objects : ∀ o, n.obj? o ≠ m.obj? o → ∃ e ∈ stepEvents a m ++ new, o ∈ e.objects)
    (counts : ∀ y, y ≠ a.originOf s → n.counts y = m.counts y)
    (grow : ∀ y, (m.counts y).acts ≤ (n.counts y).acts ∧ (m.counts y).started ≤ (n.counts y).started)
    (members : ∀ y ∈ m.members, y ∈ n.members)
    (kept : ∀ act ∈ m.store.acts, act ∈ n.store.acts)
    (fresh : ∀ act ∈ n.store.acts, act ∉ m.store.acts → ¬ Allocated a act)
    (store : ∀ q, n.store.get? q ≠ m.store.get? q → Written new q ∨
      ∃ act name, q.root = .binding act name ∧ act ∉ a.store.acts ∧ act ∈ n.store.acts)
    (walks : ∀ o, n.walk? o ≠ m.walk? o → o.1 = a.originOf s)
    (edits : ∀ r, (∀ act name, r = .binding act name → act ∈ a.store.acts) →
      Edits (WrittenAt new) r m.store n.store := by exact fun _ _ => .same .refl rfl)
    (retired : n.retiredTaken = m.retiredTaken := by rfl) :
    Rel s a n := by
  have ev : stepEvents a n = stepEvents a m ++ new := stepEvents_extend h.trace trace
  refine ⟨h.old, retired.trans h.retired, inv, h.trace.trans ⟨new, trace.symm⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r live => ?_⟩
  · intro t ht hne
    by_cases same : n.strand? t = m.strand? t
    · obtain ⟨none, e, he, hk⟩ := h.strands t ht (by rwa [same] at hne)
      exact ⟨none, e, by rw [ev]; exact List.mem_append_left _ he, hk⟩
    · obtain ⟨hm, e, he, hk⟩ := strands t ht same
      refine ⟨?_, e, by rw [ev]; exact List.mem_append_right _ he, hk⟩
      by_cases ha : m.strand? t = a.strand? t
      · rw [← ha, hm]
      · exact (h.strands t ht ha).1
  · intro o hne
    by_cases same : n.obj? o = m.obj? o
    · obtain ⟨e, he, ho⟩ := h.objects o (by rwa [same] at hne)
      exact ⟨e, by rw [ev]; exact List.mem_append_left _ he, ho⟩
    · obtain ⟨e, he, ho⟩ := objects o same
      exact ⟨e, by rw [ev]; exact he, ho⟩
  · intro y hy
    rw [counts y hy, h.counts y hy]
  · intro y
    exact ⟨Nat.le_trans (h.grow y).1 (grow y).1, Nat.le_trans (h.grow y).2 (grow y).2⟩
  · exact fun y hy => members y (h.members y hy)
  · intro q hne
    by_cases same : n.store.get? q = m.store.get? q
    · rcases h.store q (by rwa [same] at hne) with ⟨e, he, x, hk, hw, ho⟩ | ⟨act, name, hr, hiff⟩
      · exact .inl ⟨e, by rw [ev]; exact List.mem_append_left _ he, x, hk, hw, ho⟩
      · refine .inr ⟨act, name, hr, fun iff => hiff ⟨fun ha => ?_, fun hm => iff.mpr (kept act hm)⟩⟩
        exact Classical.byContradiction fun hm => fresh act (iff.mp ha) hm (h.old.acts act ha)
    · rcases store q same with ⟨e, he, x, hk, hw, ho⟩ | ⟨act, name, hr, na, nn⟩
      · exact .inl ⟨e, by rw [ev]; exact List.mem_append_right _ he, x, hk, hw, ho⟩
      · exact .inr ⟨act, name, hr, fun iff => na (iff.mpr nn)⟩
  · intro act ha
    by_cases hm : act ∈ m.store.acts
    · exact h.numbered act hm
    · exact .inr (fresh act ha hm)
  · intro o hne
    by_cases same : n.walk? o = m.walk? o
    · exact h.walks o (by rwa [same] at hne)
    · exact walks o same
  · have old := h.edits r fun act name eq => ⟨(live act name eq).1, Classical.byContradiction fun gone =>
      fresh act (live act name eq).2 gone (h.old.acts act (live act name eq).1)⟩
    rw [ev]
    exact (old.mono WrittenAt.left).trans
      ((edits r fun act name eq => (live act name eq).1).mono WrittenAt.right)

/-- A machine that differs from `m` in nothing the relation reads. -/
theorem Rel.congr (h : Rel s a m) (trace : n.trace = m.trace) (record : n.record = m.record)
    (store : n.store = m.store) (strands : n.strands = m.strands) (objects : n.objects = m.objects)
    (origins : n.origins = m.origins) (members : n.members = m.members) (walks : n.walks = m.walks)
    (retired : n.retiredTaken = m.retiredTaken := by rfl) :
    Rel s a n := by
  have counts : ∀ y, n.counts y = m.counts y := fun y => by
    unfold Machine.counts
    rw [origins]
  refine h.extend [] (by rw [trace, List.append_nil]) (h.now.congr record store strands origins) ?_ ?_
    (fun y _ => counts y) (fun y => by rw [counts y]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
    (fun y hy => by rw [members]; exact hy) (fun act ha => by rw [store]; exact ha)
    (fun act ha hm => absurd (by rw [store] at ha; exact ha) hm) ?_
    (walks := fun o hne => absurd (by unfold Machine.walk?; rw [walks]) hne)
    (retired := retired) (edits := fun _ _ => by rw [store]; exact .refl)
  · intro t _ hne
    exact absurd (by unfold Machine.strand?; rw [strands]) hne
  · intro o hne
    exact absurd (by unfold Machine.obj?; rw [objects]) hne
  · intro q hne
    exact absurd (by rw [store]) hne

theorem Rel.emit (h : Rel s a m) (y : StrandId) (ks : List EvKind) : Rel s a (m.emit y ks) := by
  rw [emit_eq m y ks h.now.record]
  exact h.extend (emitted m y ks) (trace_toList_append _ _) (h.now.congr rfl rfl rfl rfl)
    (fun _ _ hne => absurd rfl hne) (fun _ hne => absurd rfl hne) (fun _ _ => rfl)
    (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun _ hy => hy) (fun _ ha => ha)
    (fun _ ha hm => absurd ha hm) (fun _ hq => absurd rfl hq) (fun _ hne => absurd rfl hne)

/-- A store whose roots change by writes at places the events `ks` write. -/
theorem Rel.stores (h : Rel s a m) (t : Store) (y : StrandId) (ks : List EvKind)
    (acts : t.acts = m.store.acts) (bound : Bound t)
    (changed : ∀ r, Edits (fun p w => ∃ x, EvKind.access x ∈ ks ∧ x.writes = true ∧ x.place = p ∧
      (w = none → x.kind = .consume)) r m.store t) :
    Rel s a (({ m with store := t } : Machine P).emit y ks) := by
  have hr : ({ m with store := t } : Machine P).record = true := h.now.record
  rw [emit_eq _ y ks hr]
  refine h.extend (emitted { m with store := t } y ks) (trace_toList_append _ _)
    ⟨h.now.record, bound, fun act hact => h.now.acts act (by rw [← acts]; exact hact),
      h.now.ids, h.now.frames, h.now.first⟩
    (fun _ _ hne => absurd rfl hne) (fun _ hne => absurd rfl hne) (fun _ _ => rfl)
    (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun _ hy => hy)
    (fun act ha => by show act ∈ t.acts; rw [acts]; exact ha)
    (fun act ha hm => absurd (by rw [← acts]; exact ha) hm) ?_ (walks := fun _ hne => absurd rfl hne)
    (edits := fun r _ => (changed r).mono fun p w ⟨x, hx, hw, place⟩ =>
      have ⟨e, he, hk⟩ := emitted_kind (m := ({ m with store := t } : Machine P)) (y := y) hx
      ⟨e, he, x, hk, hw, place⟩)
  intro q hq
  obtain ⟨_, _, ⟨x, hx, hw, rfl, _⟩, ho⟩ := (changed q.root).changes rfl hq
  obtain ⟨e, he, hk⟩ := emitted_kind (m := ({ m with store := t } : Machine P)) (y := y) hx
  exact .inl ⟨e, he, x, hk, hw, ho⟩

/-- An object changed, with the events that name it. -/
theorem Rel.touch (h : Rel s a m) (o : ObjId) (v : Obj) (y : StrandId) (ks : List EvKind)
    (named : ∃ k ∈ ks, ∀ e : Event, e.kind = k → o ∈ e.objects) :
    Rel s a ((m.setObj o v).emit y ks) := by
  have hr : (m.setObj o v).record = true := h.now.record
  rw [emit_eq _ y ks hr]
  obtain ⟨k, hk, ho⟩ := named
  refine h.extend (emitted (m.setObj o v) y ks) (trace_toList_append _ _) (h.now.congr rfl rfl rfl rfl)
    (fun _ _ hne => absurd rfl hne) ?_ (fun _ _ => rfl)
    (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun _ hy => hy) (fun _ ha => ha)
    (fun _ ha hm => absurd ha hm) (fun _ hq => absurd rfl hq) (walks := fun _ hne => absurd rfl hne)
  intro o' hne
  by_cases e : o' = o
  · subst e
    obtain ⟨ev, hev, hkind⟩ := emitted_kind (m := m.setObj o' v) (y := y) hk
    exact ⟨ev, List.mem_append_right _ hev, ho ev hkind⟩
  · exact absurd (obj?_setObj_other m v e) hne

theorem Rel.write (h : Rel s a m) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) : Rel s a n := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t dfd put
  cases ok
  exact h.stores t y _ (put_acts put) (put_bound put h.now.bound (.inr (defined_root dfd)))
    (.of_put put ⟨_, access_mem_ofWrite _ _ _, rfl, rfl, nofun⟩)

theorem Rel.drop (h : Rel s a m) (act : ActId) :
    Rel s a (m.dropActivation act) := by
  refine ⟨h.old, h.retired, ?_, h.trace, h.strands, h.objects, h.counts, h.grow, h.members, ?_,
    fun x hx => h.numbered x (mem_drop.mp hx).1, h.walks, fun r live => ?_⟩
  · refine ⟨h.now.record, ?_, ?_, h.now.ids, h.now.frames, h.now.first⟩
    · intro act' name hs
      change ((m.store.dropActivation act).root? (.binding act' name)).isSome = true at hs
      by_cases e : act' = act
      · subst e
        rw [root?_drop_self] at hs
        simp at hs
      · rw [root?_drop_other _ _ (fun n h => e (Root.binding.inj h).1)] at hs
        exact mem_drop.mpr ⟨h.now.bound act' name hs, e⟩
    · intro x hx
      exact h.now.acts x (mem_drop.mp hx).1
  · intro q hne
    by_cases hq : ∃ name, q.root = .binding act name
    · obtain ⟨name, hr⟩ := hq
      have gone : (m.store.dropActivation act).get? q = none :=
        get?_of_root?_none (by rw [hr]; exact root?_drop_self _ _ _)
      have some : (a.store.root? (.binding act name)).isSome = true := by
        cases hg : a.store.root? (.binding act name) with
        | none => exact absurd ((get?_of_root?_none (by rw [hr]; exact hg)).trans gone.symm) (Ne.symm hne)
        | some _ => rfl
      refine .inr ⟨act, name, hr, fun iff => ?_⟩
      exact (mem_drop.mp (iff.mp (h.old.bound act name some))).2 rfl
    · have same : (m.store.dropActivation act).get? q = m.store.get? q :=
        get?_of_root (root?_drop_other _ _ (fun n e => hq ⟨n, e⟩))
      rcases h.store q (by rw [← same]; exact hne) with w | ⟨act', name, hr, hiff⟩
      · exact .inl w
      · refine .inr ⟨act', name, hr, fun iff => hiff ?_⟩
        have ne : act' ≠ act := fun e => hq ⟨name, by rw [hr, e]⟩
        exact ⟨fun ha => (mem_drop.mp (iff.mp ha)).1, fun hm => iff.mpr (mem_drop.mpr ⟨hm, ne⟩)⟩
  · exact .same (h.edits r fun x name eq => ⟨(live x name eq).1, (mem_drop.mp (live x name eq).2).1⟩)
      (root?_drop_other _ _ fun name eq => (mem_drop.mp (live act name eq).2).2 rfl)

theorem Rel.record (h : Rel s a m) (hs : a.strand? s = some x) (hid : st.id = s)
    (fr : ∀ g ∈ st.frames, Reserved m g.origin) : Rel s a (m.setStrand st) := by
  have reach : ∀ z, Reserved a z → Reserved m z := fun z r => reservedGrow r (fun y => (h.grow y).2)
  have mem : x ∈ a.strands := List.mem_of_find?_eq_some hs
  have xid : x.id = s := StepWalk.found_id hs
  refine ⟨h.old, h.retired, ?_, h.trace, ?_, h.objects, h.counts, h.grow, h.members, h.store, h.numbered, h.walks,
    h.edits⟩
  · refine ⟨h.now.record, h.now.bound, h.now.acts, ?_, ?_, h.now.first⟩
    · intro y hy
      rcases setStrand_mem hy with rfl | hy
      · rw [hid, ← xid]
        exact reach _ (h.old.ids x mem)
      · exact h.now.ids y hy
    · intro y hy g hg
      rcases setStrand_mem hy with rfl | hy
      · exact fr g hg
      · exact h.now.frames y hy g hg
  · intro t ht hne
    rw [strand?_setStrand_other m (by rw [hid]; exact ht)] at hne
    exact h.strands t ht hne

theorem Rel.set (h : Rel s a m) (hs : a.strand? s = some x) (hid : st.id = s)
    (fr : FramesFrom x (a.originOf s) (m.counts (a.originOf s)).started st.frames) :
    Rel s a (m.setStrand st) := by
  have reach : ∀ z, Reserved a z → Reserved m z := fun z r => reservedGrow r (fun y => (h.grow y).2)
  refine h.record hs hid fun g hg => ?_
  rcases fr g hg with ⟨g', hg', he⟩ | ⟨j, hj, he⟩
  · rw [← he]
    exact reach _ (h.old.frames x (List.mem_of_find?_eq_some hs) g' hg')
  · rw [he]
    exact reservedChild (reach _ (h.old.origin hs)) hj

theorem Rel.setCounts (h : Rel s a m) {o : StrandId} (ho : a.originOf s = o) (k : Counts)
    (ha : (m.counts o).acts ≤ k.acts) (hs : (m.counts o).started ≤ k.started) :
    Rel s a (m.setCounts o k) := by
  have grow : ∀ y, (m.counts y).acts ≤ ((m.setCounts o k).counts y).acts ∧
      (m.counts y).started ≤ ((m.setCounts o k).counts y).started := by
    intro y
    rw [counts_ite]
    split
    · rename_i e
      rw [e]
      exact ⟨ha, hs⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have res : ∀ z, Reserved m z → Reserved (m.setCounts o k) z := fun z r =>
    reservedGrow r (fun y => (grow y).2)
  refine h.extend [] (by simp [Machine.setCounts])
    ⟨h.now.record, h.now.bound, fun act hact => ?_, fun y hy => res _ (h.now.ids y hy),
      fun y hy g hg => res _ (h.now.frames y hy g hg),
      fun x => Nat.lt_of_lt_of_le (h.now.first x) (grow x).1⟩
    (fun _ _ hne => absurd rfl hne) (fun _ hne => absurd rfl hne) ?_ grow (fun _ hy => hy) (fun _ ha => ha)
    (fun _ ha hm => absurd ha hm) (fun _ hq => absurd rfl hq) (walks := fun _ hne => absurd rfl hne)
  · obtain ⟨lt, r⟩ := h.now.acts act hact
    exact ⟨Nat.lt_of_lt_of_le lt (grow _).1, res _ r⟩
  · intro y hy
    rw [counts_ite, ite_eq_right (by rw [← ho]; exact hy)]

/-- A machine that begins one activation `act`, fresh in `a`, binds its
parameters, appends strands the events start and members, and sets the
counts of the step's origin, no fewer. -/
theorem Rel.begun (h : Rel s a m) {o : StrandId} (ho : a.originOf s = o) {act : ActId}
    {args : List (String × Held)} {extra : List (Strand P)} {new : List Event} {c' : Counts}
    (trace : n.trace.toList = m.trace.toList ++ new) (store : n.store = bindArgs m.store act args)
    (strands : n.strands = m.strands ++ extra) (objects : n.objects = m.objects)
    (walks : n.walks = m.walks)
    (origins : n.origins = (o, c') :: m.origins.filter (·.1 != o))
    (members : ∀ y ∈ m.members, y ∈ n.members) (record : n.record = m.record)
    (grow : (m.counts o).acts ≤ c'.acts ∧ (m.counts o).started ≤ c'.started)
    (fresh : ¬ Allocated a act) (number : act.2 < (n.counts act.1).acts) (born : Reserved n act.1)
    (starts : ∀ z ∈ extra, Reserved n z.id ∧ (∀ g ∈ z.frames, Reserved n g.origin) ∧
      ∃ e ∈ new, e.kind = .start z.id)
    (retired : n.retiredTaken = m.retiredTaken := by rfl) :
    Rel s a n := by
  have counts := counts_of_origins origins
  have grows : ∀ y, (m.counts y).acts ≤ (n.counts y).acts ∧ (m.counts y).started ≤ (n.counts y).started := by
    intro y
    rw [counts]
    split
    · rename_i e
      rw [e]
      exact grow
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have res : ∀ z, Reserved m z → Reserved n z := fun z r => reservedGrow r (fun y => (grows y).2)
  obtain ⟨hacts, hroots⟩ := bindArgs_roots m.store act args
  have nacts : n.store.acts = act :: m.store.acts := by rw [store, hacts]
  refine h.extend (retired := retired) new trace ⟨by rw [record]; exact h.now.record, by rw [store]; exact bindArgs_bound h.now.bound _ _,
      ?_, ?_, ?_, fun y => Nat.lt_of_lt_of_le (h.now.first y) (grows y).1⟩ ?_
    (fun o hne => absurd (show n.obj? o = m.obj? o by unfold Machine.obj?; rw [objects]) hne) ?_ grows
    members ?_ ?_ ?_ (walks := fun o hne => absurd (show n.walk? o = m.walk? o by unfold Machine.walk?; rw [walks]) hne)
    (edits := fun r live => .same .refl (by
      rw [store]
      exact hroots r fun name eq => fresh (h.old.acts act (live act name eq))))
  · intro act' hact
    rw [nacts] at hact
    rcases List.mem_cons.mp hact with rfl | hm
    · exact ⟨number, born⟩
    · obtain ⟨lt, r⟩ := h.now.acts act' hm
      exact ⟨Nat.lt_of_lt_of_le lt (grows _).1, res _ r⟩
  · intro z hz
    rw [strands] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact res _ (h.now.ids z hz)
    · exact (starts z hz).1
  · intro z hz g hg
    rw [strands] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact res _ (h.now.frames z hz g hg)
    · exact (starts z hz).2.1 g hg
  · intro t _ hne
    unfold Machine.strand? at hne ⊢
    rw [strands] at hne
    cases hf : m.strands.find? (·.id == t) with
    | some z => exact absurd ((find?_append_some hf).trans hf.symm) hne
    | none =>
      rw [find?_append_none hf] at hne
      refine ⟨rfl, ?_⟩
      cases hz : extra.find? (·.id == t) with
      | none => exact absurd (hz.trans hf.symm) hne
      | some z =>
        have zid : z.id = t := by simpa using List.find?_some hz
        obtain ⟨e, he, hk⟩ := (starts z (List.mem_of_find?_eq_some hz)).2.2
        exact ⟨e, he, by rw [hk, zid]⟩
  · intro y hy
    rw [counts, ite_eq_right (by rw [← ho]; exact hy)]
  · intro act' ha
    rw [nacts]
    exact List.mem_cons_of_mem _ ha
  · intro act' ha hm
    rw [nacts] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact fresh
    · exact absurd ha hm
  · intro q hq
    by_cases hb : ∃ name, q.root = .binding act name
    · obtain ⟨name, hr⟩ := hb
      exact .inr ⟨act, name, hr, fun mem => fresh (h.old.acts act mem), by rw [nacts]; exact List.mem_cons_self⟩
    · exact absurd (by rw [store]; exact get?_of_root (hroots _ (fun n e => hb ⟨n, e⟩))) hq

/-- The activation `(o, k)` of the step's origin numbered by `m`'s count is
not in `a`. -/
theorem Rel.freshCall (h : Rel s a m) (o : StrandId) : (o, (m.counts o).acts) ∉ a.store.acts := by
  intro mem
  have := (h.old.acts _ mem).1
  have := (h.grow o).1
  simp at *
  omega

/-- Nor has `a` numbered it. -/
theorem Rel.allocCall (h : Rel s a m) (o : StrandId) : ¬ Allocated a (o, (m.counts o).acts) := by
  intro al
  have lt : (m.counts o).acts < (a.counts o).acts := al.1
  have := (h.grow o).1
  omega

/-- The first activation of the child that `m`'s count of starts numbers is
not in `a`. -/
theorem Rel.freshChild (h : Rel s a m) (o : StrandId) :
    (o ++ [(m.counts o).started], 0) ∉ a.store.acts := by
  intro mem
  have r := (h.old.acts _ mem).2
  have lt : (m.counts o).started < (a.counts o).started := r o _ (List.prefix_refl _)
  have := (h.grow o).2
  omega

/-- Nor has `a` reserved its origin. -/
theorem Rel.allocChild (h : Rel s a m) (o : StrandId) :
    ¬ Allocated a (o ++ [(m.counts o).started], 0) := by
  intro al
  have lt : (m.counts o).started < (a.counts o).started := al.2 o _ (List.prefix_refl _)
  have := (h.grow o).2
  omega

theorem Rel.childNumber (h : Rel s a m) {o : StrandId} (j : Nat) :
    0 < (m.counts (o ++ [j])).acts := h.now.first _

theorem child_ne (o : StrandId) (j : Nat) : o ++ [j] ≠ o := by
  intro e
  have := congrArg List.length e
  simp at this

/-! ## The operations a step composes -/

theorem Rel.call (h : Rel s a m) {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x)
    (y : StrandId) (args : List (String × Held)) :
    Rel s a ((({ m with store := bindArgs m.store (o, (m.counts o).acts) args } : Machine P).emit y
      (bindEvents (o, (m.counts o).acts) args)).setCounts o { m.counts o with acts := (m.counts o).acts + 1 }) := by
  obtain ⟨x, hs⟩ := hx
  have hr : ({ m with store := bindArgs m.store (o, (m.counts o).acts) args } : Machine P).record = true :=
    h.now.record
  rw [emit_eq _ y _ hr]
  have reach : Reserved m o := reservedGrow (ho ▸ h.old.origin hs) (fun y => (h.grow y).2)
  refine h.begun ho (walks := rfl) (extra := []) (trace_toList_append _ _) rfl (List.append_nil _).symm rfl rfl
    (fun _ hy => hy) rfl ⟨Nat.le_succ _, Nat.le_refl _⟩ (h.allocCall o) ?_ ?_ (fun _ hz => by cases hz)
  · show (m.counts o).acts < ((m.setCounts o _).counts o).acts
    rw [StepWalk.counts_setCounts]
    exact Nat.lt_succ_self _
  · exact reservedGrow reach (fun y => by
      rw [counts_ite]
      split
      · rename_i e
        rw [e]
        exact Nat.le_refl _
      · exact Nat.le_refl _)

theorem Rel.start (h : Rel s a m) {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x)
    (y : StrandId) (entry : P) (args : List (String × Held)) (dest : Option Place) (walk : Option (Owned → List ObjId)) :
    Rel s a ((({ m with
                  store := bindArgs m.store (o ++ [(m.counts o).started], 0) args,
                  strands := m.strands ++
                    [{ id := o ++ [(m.counts o).started],
                       frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                                    origin := o ++ [(m.counts o).started] }],
                       resultTo := dest, resultRelease := walk }] } : Machine P).setCounts o
        { m.counts o with started := (m.counts o).started + 1 }).emit y
        (.start (o ++ [(m.counts o).started]) :: bindEvents (o ++ [(m.counts o).started], 0) args)) := by
  obtain ⟨x, hs⟩ := hx
  let N : Machine P := ({ m with
                  store := bindArgs m.store (o ++ [(m.counts o).started], 0) args,
                  strands := m.strands ++
                    [{ id := o ++ [(m.counts o).started],
                       frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                                    origin := o ++ [(m.counts o).started] }],
                       resultTo := dest, resultRelease := walk }] } : Machine P).setCounts o
        { m.counts o with started := (m.counts o).started + 1 }
  have hr : N.record = true := h.now.record
  show Rel s a (N.emit y _)
  rw [emit_eq N y _ hr]
  have reach : Reserved m o := reservedGrow (ho ▸ h.old.origin hs) (fun y => (h.grow y).2)
  have nc : N.counts o = { m.counts o with started := (m.counts o).started + 1 } :=
    StepWalk.counts_setCounts _ _ _
  have rn : Reserved N o := reservedGrow reach (fun y => by
    show (m.counts y).started ≤ (N.counts y).started
    rw [show N.counts y = _ from counts_ite _ o _ y]
    split
    · rename_i e
      rw [e]
      exact Nat.le_succ _
    · exact Nat.le_refl _)
  have child : Reserved N (o ++ [(m.counts o).started]) :=
    reservedChild rn (by rw [nc]; exact Nat.lt_succ_self _)
  refine h.begun ho (walks := rfl) (trace_toList_append _ _) rfl rfl rfl rfl (fun _ hy => hy) rfl
    ⟨Nat.le_refl _, Nat.le_succ _⟩ (h.allocChild o) ?_ child ?_
  · show 0 < (N.counts (o ++ [(m.counts o).started])).acts
    rw [show N.counts (o ++ [(m.counts o).started]) = _ from counts_ite _ o _ _, ite_eq_right (child_ne _ _)]
    exact h.now.first _
  · intro z hz
    rcases List.mem_singleton.mp hz with rfl
    refine ⟨child, ?_, ?_⟩
    · intro g hg
      rcases List.mem_singleton.mp hg with rfl
      exact child
    · exact emitted_kind List.mem_cons_self

theorem Rel.memberNext (h : Rel s a m) {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x)
    (y : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) (k : Nat) (entry : P)
    (args : List (String × Held)) : Rel s a (startNext m y o site cells r k entry args) := by
  obtain ⟨x, hs⟩ := hx
  have hr : (startBase m y o site cells r k entry args).record = true := h.now.record
  show Rel s a ((startBase m y o site cells r k entry args).emit y _)
  rw [emit_eq _ y _ hr]
  have reach : Reserved m o := reservedGrow (ho ▸ h.old.origin hs) (fun y => (h.grow y).2)
  have nc : (startBase m y o site cells r k entry args).counts o =
      { m.counts o with started := (m.counts o).started + 1 } :=
    StepWalk.counts_setCounts _ _ _
  have rn : Reserved (startBase m y o site cells r k entry args) o := reservedGrow reach (fun z => by
    show (m.counts z).started ≤ ((startBase m y o site cells r k entry args).counts z).started
    rw [show (startBase m y o site cells r k entry args).counts z = _ from counts_ite _ o _ z]
    split
    · rename_i e
      rw [e]
      exact Nat.le_succ _
    · exact Nat.le_refl _)
  have child : Reserved (startBase m y o site cells r k entry args) (o ++ [(m.counts o).started]) :=
    reservedChild rn (by rw [nc]; exact Nat.lt_succ_self _)
  refine h.begun ho (walks := rfl) (trace_toList_append _ _) rfl rfl rfl rfl (fun _ hy => List.mem_append_left _ hy) rfl
    ⟨Nat.le_refl _, Nat.le_succ _⟩ (h.allocChild o) ?_ child ?_
  · show 0 < ((startBase m y o site cells r k entry args).counts (o ++ [(m.counts o).started])).acts
    rw [show (startBase m y o site cells r k entry args).counts (o ++ [(m.counts o).started]) = _ from
      counts_ite _ o _ _, ite_eq_right (child_ne _ _)]
    exact h.now.first _
  · intro z hz
    rcases List.mem_singleton.mp hz with rfl
    refine ⟨child, ?_, ?_⟩
    · intro g hg
      rcases List.mem_singleton.mp hg with rfl
      exact child
    · exact emitted_kind List.mem_cons_self

theorem Rel.inOrderStep (h : Rel s a m) {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x)
    (site i : Nat) (args : List (String × Held)) : Rel s a (inOrderNext m o site i args) := by
  obtain ⟨x, hs⟩ := hx
  have reach : Reserved m o := reservedGrow (ho ▸ h.old.origin hs) (fun y => (h.grow y).2)
  have nc : (inOrderNext m o site i args).counts o = { m.counts o with started := (m.counts o).started + 1 } :=
    StepWalk.counts_setCounts _ _ _
  have rn : Reserved (inOrderNext m o site i args) o := reservedGrow reach (fun z => by
    rw [show (inOrderNext m o site i args).counts z = _ from counts_ite _ o _ z]
    split
    · rename_i e
      rw [e]
      exact Nat.le_succ _
    · exact Nat.le_refl _)
  have child : Reserved (inOrderNext m o site i args) (o ++ [(m.counts o).started]) :=
    reservedChild rn (by rw [nc]; exact Nat.lt_succ_self _)
  refine h.begun ho (walks := rfl) (extra := []) (new := []) (by simp [inOrderNext, Machine.setCounts]) rfl
    (List.append_nil _).symm rfl rfl (fun _ hy => List.mem_append_left _ hy) rfl
    ⟨Nat.le_refl _, Nat.le_succ _⟩ (h.allocChild o) ?_ child (fun _ hz => by cases hz)
  rw [show (inOrderNext m o site i args).counts (o ++ [(m.counts o).started]) = _ from
    counts_ite _ o _ _, ite_eq_right (child_ne _ _)]
  exact h.now.first _

theorem Rel.launch {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x) (y : StrandId)
    (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Rel s a m →
      Rel s a (startMembers m y o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    exact Rel.launch ho hx y site cells r rest _ (k + 1) (h.memberNext ho hx y site cells r k entry args)

theorem Rel.inOrder {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Rel s a m →
      Rel s a (inOrderMembers m o site i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [inOrderMembers_cons]
    exact Rel.inOrder ho hx site rest _ (i + 1) (h.inOrderStep ho hx site i args)

theorem Rel.made (h : Rel s a m) (o : ObjId) (k : ObjKind) (w : Owned → List ObjId) (v : Owned)
    (ho : o.1 = a.originOf s) :
    Rel s a (({ m with store := m.store.setRoot (k.root o) (some (.owned v)),
                       objects := m.objects ++ [(o, { kind := k, handles := 1 })],
                       walks := m.walks ++ [(o, w)] } : Machine P).emit y
      [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }]) := by
  let N : Machine P :=
    { m with store := m.store.setRoot (k.root o) (some (.owned v)),
             objects := m.objects ++ [(o, { kind := k, handles := 1 })],
             walks := m.walks ++ [(o, w)] }
  have hr : N.record = true := h.now.record
  show Rel s a (N.emit y _)
  rw [emit_eq N y _ hr]
  refine h.extend (emitted N y _) (trace_toList_append _ _)
    ⟨h.now.record, setRoot_bound h.now.bound _ (root_not_binding k o),
      fun act hact => h.now.acts act (by rw [← setRoot_acts m.store (k.root o) (some (.owned v))]; exact hact),
      h.now.ids, h.now.frames, h.now.first⟩
    (fun _ _ hne => absurd rfl hne) ?_ (fun _ _ => rfl) (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ hy => hy)
    (fun act ha => by show act ∈ (m.store.setRoot _ _).acts; rw [setRoot_acts]; exact ha)
    (fun act ha hm => absurd (by rw [← setRoot_acts m.store (k.root o) (some (.owned v))]; exact ha) hm) ?_
    (walks := fun o' hne => by
      by_cases e : o' = o
      · rw [e]
        exact ho
      · refine absurd ?_ hne
        show ((m.walks ++ [((o, w) : ObjId × (Owned → List ObjId))]).find?
            (fun p : ObjId × (Owned → List ObjId) => p.1 == o')).map
              (fun p : ObjId × (Owned → List ObjId) => p.2) =
          (m.walks.find? (fun p : ObjId × (Owned → List ObjId) => p.1 == o')).map
            (fun p : ObjId × (Owned → List ObjId) => p.2)
        cases hf : m.walks.find? (·.1 == o') with
        | some p => rw [find?_append_some hf]
        | none =>
          rw [find?_append_none hf]
          have miss : (o == o') = false := by simp [Ne.symm e]
          simp [List.find?, miss])
    (edits := fun r _ => .of_put (p := ⟨k.root o, []⟩) (w := some (.owned v)) rfl
      (have ⟨e, he, hk⟩ := emitted_kind (m := N) (y := y)
        (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl) :
          EvKind.access { kind := .write, place := ⟨k.root o, []⟩ } ∈
            [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }])
      ⟨e, he, _, hk, rfl, rfl, nofun⟩) r)
  · intro o' hne
    by_cases e : o' = o
    · subst e
      obtain ⟨ev, hev, hk⟩ := emitted_kind (m := N) (y := y) (List.mem_cons_self (a := EvKind.create o'))
      exact ⟨ev, List.mem_append_right _ hev, by simp [Event.objects, hk, EvKind.objectUse]⟩
    · refine absurd ?_ hne
      show ((m.objects ++ [((o, { kind := k, handles := 1 }) : ObjId × Obj)]).find?
          (fun p : ObjId × Obj => p.1 == o')).map (fun p : ObjId × Obj => p.2) =
        (m.objects.find? (fun p : ObjId × Obj => p.1 == o')).map (fun p : ObjId × Obj => p.2)
      cases hf : m.objects.find? (·.1 == o') with
      | some p => rw [find?_append_some hf]
      | none =>
        rw [find?_append_none hf]
        have miss : (o == o') = false := by simp [Ne.symm e]
        simp [List.find?, miss]
  · intro q hq
    have hr' : q.root = k.root o :=
      Classical.byContradiction fun ne => hq (Store.get?_setRoot_other _ _ ne)
    obtain ⟨ev, hev, hk⟩ := emitted_kind (m := N) (y := y)
      (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl) :
        EvKind.access { kind := .write, place := ⟨k.root o, []⟩ } ∈
          [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }])
    exact .inl ⟨ev, hev, _, hk, rfl, by simp [Place.overlaps, Place.covers, hr', List.isPrefixOf]⟩

theorem Rel.create (h : Rel s a m) {hs : List ObjId} {o : ObjId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ho : o.1 = a.originOf s) (ok : Kernel.create m y hs o k w v p = .ok n) : Rel s a n := by
  simp only [Kernel.create] at ok
  exact (h.made o k w v ho).write ok

theorem Rel.share (h : Rel s a m) {hs : List ObjId} {o : ObjId} {p : Place}
    (ok : Kernel.share m y hs o p = .ok n) : Rel s a n := by
  unfold Kernel.share at ok
  split at ok
  · rename_i ob _
    split at ok
    · exact (h.touch o _ y [.share o] ⟨_, List.mem_singleton.mpr rfl,
        fun e he => by simp [Event.objects, he, EvKind.objectUse]⟩).write ok
    · cases ok
  · cases ok

theorem Rel.begin (h : Rel s a m) {o : ObjId} (ok : beginStatement m y o = .ok n) : Rel s a n := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      exact h.touch o _ y [.atomicBegin o] ⟨_, List.mem_singleton.mpr rfl,
        fun e he => by simp [Event.objects, he, EvKind.objectUse]⟩
    · cases ok
  · cases ok

theorem Rel.endOne (h : Rel s a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m y o r = .ok (n, ps)) : Rel s a n := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok <;>
      · cases ok
        exact h.touch o _ y [.handleEnd o] ⟨_, List.mem_singleton.mpr rfl,
          fun e he => by simp [Event.objects, he, EvKind.objectUse]⟩

theorem Rel.endMany : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Rel s a m → endHandles m y os = .ok (n, ps) → Rel s a n
  | [], _, _, _, h, ok => by cases ok; exact h
  | o :: os, m, n, ps, h, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact Rel.endMany (h.endOne first) rest

theorem Rel.complete : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Rel s a m → completeStatement m y os = .ok (n, ps) → Rel s a n
  | [], _, _, _, h, ok => by cases ok; exact h
  | o :: os, m, n, ps, h, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact Rel.complete ((h.emit y [.atomicEnd o]).endOne first) rest

theorem Rel.close (h : Rel s a m) {hs : List ObjId} {hd d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs hd d = .ok (n, ps)) : Rel s a n := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i x t dfd adm get put
    exact (h.stores t y _ (put_acts put) (put_bound put h.now.bound (.inl rfl))
      (.of_put put ⟨_, List.mem_cons_self, rfl, rfl, fun _ => rfl⟩)).endOne ok
  · cases ok
  · cases ok

theorem Rel.release (h : Rel s a m) {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release walk m y p = .ok (n, ps)) : Rel s a n := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t get put
    have base := h.stores t y [.access { kind := .consume, place := p }] (put_acts put)
      (put_bound put h.now.bound (.inl rfl))
      (.of_put put ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, fun _ => rfl⟩)
    cases x with
    | owned v =>
      simp only at ok
      split at ok
      · exact Rel.endMany base ok
      · exact Rel.endMany (base.emit y _) ok
    | _ => cases ok; exact base
  · cases ok

/-- A close receives an object's state: the state's root is consumed and the
place the close names written. -/
theorem Rel.receive (h : Rel s a m) {root : Root} (nb : ∀ act name, root ≠ .binding act name)
    {rr : Place} {state : Held} {t : Store} (ex : m.store.placeExists rr = true)
    (hput : (m.store.setRoot root none).put rr (some state) = some t) :
    Rel s a (({ m with store := t } : Machine P).emit y
      [.access { kind := .consume, place := ⟨root, []⟩ }, .access { kind := .write, place := rr }]) := by
  refine h.stores t y _ ((put_acts hput).trans (setRoot_acts _ _ _))
    (put_bound hput (setRoot_bound h.now.bound none nb)
      (.inr (by rw [rootExists_setRoot]; exact placeExists_root ex))) fun r => ?_
  exact (Edits.of_put (p := ⟨root, []⟩) (w := none) rfl ⟨_, List.mem_cons_self, rfl, rfl, fun _ => rfl⟩ r).trans
    (.of_put hput ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), rfl, rfl, nofun⟩ r)

theorem Rel.life (h : Rel s a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m y o r = .ok (n, ps)) : Rel s a n := by
  cases ho : m.obj? o with
  | none => simp [endOfLife, ho] at ok
  | some ob =>
    have base := h.touch o { ob with live := false } y [.endOfLife o r.isSome]
      ⟨_, List.mem_singleton.mpr rfl, fun e he => by simp [Event.objects, he, EvKind.objectUse]⟩
    cases r with
    | none =>
      simp only [endOfLife, ho] at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
          exact base
        · cases ok
    | some rr =>
      simp only [endOfLife, ho] at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
        · rename_i hex
          split at ok
          · cases ok
          · split at ok
            · cases ok
            · rename_i t hput
              cases ok
              exact base.receive (root_not_binding ob.kind o) (by simpa using hex) hput

theorem Rel.reduceOne (h : Rel s a m) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Rel s a n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · exact (h.emit _ _).write ok
    · cases ok
  · split at ok
    · exact (h.emit _ _).write ok
    · cases ok
      exact h.emit _ _

theorem Rel.reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {m n : Machine P} {i : Nat}
    (h : Rel s a m) (ok : reduceCells m y r acts i cells = .ok n) : Rel s a n :=
  reduceCells_keeps (R := Rel s a) ok (fun _ _ => h.emit _ _) (fun _ _ _ _ g first => g.reduceOne first)

theorem Rel.results {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, Rel s a m → joinResults m y r ids = .ok n → Rel s a n
  | [], _, _, h, ok => by cases ok; exact h
  | i :: is, m, n, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact Rel.results h ok
      | (rename_i _ hw; exact Rel.results (h.write hw) ok)

/-- The claims of one access. -/
theorem noteOne (m : Machine P) (x : Access) :
    (m.noteClaims [x]).store = m.store ∧ (m.noteClaims [x]).strands = m.strands ∧
      (m.noteClaims [x]).trace = m.trace ∧ (m.noteClaims [x]).origins = m.origins ∧
      (m.noteClaims [x]).members = m.members ∧ (m.noteClaims [x]).record = m.record ∧
      (m.noteClaims [x]).walks = m.walks ∧
      ∀ o, (m.noteClaims [x]).obj? o ≠ m.obj? o → x.place.root = .word o := by
  simp only [Machine.noteClaims, List.foldl]
  cases hc : x.claim <;> cases hr : x.place.root <;> dsimp only
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => absurd rfl h⟩
    | (rename_i w
       cases ho : m.obj? w with
       | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => absurd rfl h⟩
       | some ob =>
         refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun o h => ?_⟩
         by_cases e : o = w
         · subst e
           first | rfl | exact hr
         · exact absurd (obj?_setObj_other m _ e) h)

theorem noteClaims_cons (m : Machine P) (x : Access) (xs : List Access) :
    m.noteClaims (x :: xs) = (m.noteClaims [x]).noteClaims xs := rfl

theorem Rel.claims : ∀ (accs : List Access) {m : Machine P}, Rel s a m →
    (∀ x ∈ accs, ∀ w, x.place.root = .word w → ∃ e ∈ stepEvents a m, w ∈ e.objects) →
    Rel s a (m.noteClaims accs)
  | [], _, h, _ => h
  | x :: xs, m, h, named => by
    rw [noteClaims_cons]
    obtain ⟨hs, hst, ht, ho, hm, hr, hw, hobj⟩ := noteOne m x
    have counts : ∀ y, (m.noteClaims [x]).counts y = m.counts y := fun y => by
      unfold Machine.counts
      rw [ho]
    have h1 : Rel s a (m.noteClaims [x]) := by
      refine h.extend [] (by rw [ht, List.append_nil]) (h.now.congr hr hs hst ho) ?_ ?_
        (fun y _ => counts y) (fun y => by rw [counts y]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
        (fun y hy => by rw [hm]; exact hy) (fun act ha => by rw [hs]; exact ha)
        (fun act ha hn => absurd (by rw [hs] at ha; exact ha) hn) ?_
        (walks := fun o hne => absurd (by unfold Machine.walk?; rw [hw]) hne)
        (retired := by
          simp only [Machine.noteClaims, List.foldl]
          cases x.claim <;> cases x.place.root <;> simp only <;> first | rfl | (split <;> rfl))
        (edits := fun _ _ => by rw [hs]; exact .refl)
      · intro t _ hne
        exact absurd (by unfold Machine.strand?; rw [hst]) hne
      · intro o hne
        obtain ⟨e, he, hw⟩ := named x List.mem_cons_self o (hobj o hne)
        exact ⟨e, List.mem_append_left _ he, hw⟩
      · intro q hq
        exact absurd (by rw [hs]) hq
    have same : stepEvents a (m.noteClaims [x]) = stepEvents a m := by
      unfold stepEvents
      rw [ht]
    exact Rel.claims xs h1 (fun z hz w hw => by
      rw [same]
      exact named z (List.mem_cons_of_mem _ hz) w hw)

/-- What a row's execution does to the store: it keeps the activations and
that every binding belongs to one, and takes each root on by its writes and
consumptions. -/
theorem execRow_frame {r : StrandReach} : ∀ (row : Row P) (t : Store) (acc : List RowEvent) (t' : Store)
    (evs : List RowEvent) (c : Control P), execRow r row t acc = .ok t' evs c → Bound t →
      Bound t' ∧ t'.acts = t.acts ∧
      ∀ root, Edits (fun p w => ∃ x v, RowEvent.access x v ∈ evs ∧ x.writes = true ∧ x.place = p ∧
        (w = none → x.kind = .consume)) root t t' := by
  intro row
  induction row with
  | read p k ih =>
    intro t acc t' evs c ok b
    simp only [execRow] at ok
    split at ok
    · exact ih _ _ _ _ _ _ ok b
    · cases ok
  | consume p k mark ih =>
    intro t acc t' evs c ok b
    simp only [execRow] at ok
    split at ok
    · rename_i hv t1 dfd get put
      obtain ⟨b', ha, ch⟩ := ih _ _ _ _ _ _ ok (put_bound put b (.inl rfl))
      obtain ⟨more, hmore⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      refine ⟨b', ha.trans (put_acts put), fun root => (Edits.of_put put ?_ root).trans (ch root)⟩
      rw [hmore]
      exact ⟨_, _, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
        rfl, rfl, fun _ => rfl⟩
    · cases ok
  | write p v next ih =>
    intro t acc t' evs c ok b
    simp only [execRow] at ok
    split at ok
    · rename_i t1 dfd put
      obtain ⟨b', ha, ch⟩ := ih _ _ _ _ _ ok (put_bound put b (.inr (defined_root dfd)))
      obtain ⟨more, hmore⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      refine ⟨b', ha.trans (put_acts put), fun root => (Edits.of_put put ?_ root).trans (ch root)⟩
      rw [hmore]
      exact ⟨_, _, List.mem_append_left _ (List.mem_append_right _ (rowAccess_mem_ofWrite _ _ _)),
        rfl, rfl, nofun⟩
    · cases ok
  | claim p u k ih =>
    intro t acc t' evs c ok b
    simp only [execRow] at ok
    split at ok
    · rename_i old dfd get
      split at ok
      · exact ih _ _ _ _ _ _ ok b
      · split at ok
        · rename_i t1 put
          obtain ⟨b', ha, ch⟩ := ih _ _ _ _ _ _ ok (put_bound put b (.inr (defined_root dfd)))
          obtain ⟨more, hmore⟩ := own_execRow_extends r _ _ _ _ _ _ ok
          refine ⟨b', ha.trans (put_acts put), fun root => (Edits.of_put put ?_ root).trans (ch root)⟩
          rw [hmore]
          exact ⟨_, _, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
            rfl, rfl, nofun⟩
        · cases ok
    · cases ok
  | outside why =>
    intro t acc t' evs c ok
    simp [execRow] at ok
  | finish c =>
    intro t acc t' evs c' ok b
    simp only [execRow, RowResult.ok.injEq] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    exact ⟨b, rfl, fun _ => .refl⟩

theorem Rel.row {stamp : WindowStamp} (h : Rel s a a) {r : StrandReach} {code : Row P} {t : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r code a.store [] = .ok t evs ctl) :
    Rel s a ((({ a with store := t } : Machine P).emit y (stamp.kinds evs)).noteClaims
      (RowEvent.accesses evs)) := by
  obtain ⟨bound, acts, changed⟩ := execRow_frame code a.store [] t evs ctl ok h.now.bound
  have base := h.stores t y (stamp.kinds evs) acts bound fun root =>
    (changed root).mono fun _ _ ⟨x, _, hx, hw, place⟩ => ⟨stamp.access x, List.mem_append_left _ (List.mem_map.mpr ⟨_, hx, rfl⟩), hw, place⟩
  refine Rel.claims _ base ?_
  intro x hx w hw
  have hr : ({ a with store := t } : Machine P).record = true := h.now.record
  have ev : stepEvents a (({ a with store := t } : Machine P).emit y (stamp.kinds evs)) =
      emitted { a with store := t } y (stamp.kinds evs) := by
    have := stepEvents_extend (a := a) (m := a) (List.prefix_refl _)
      (n := ({ a with store := t } : Machine P).emit y (stamp.kinds evs))
      (new := emitted { a with store := t } y (stamp.kinds evs))
      (by rw [emit_eq _ y _ hr]; exact trace_toList_append _ _)
    rw [this]
    simp [stepEvents]
  rw [ev]
  obtain ⟨v, hv⟩ : ∃ v, RowEvent.access x v ∈ evs := by
    obtain ⟨e, he, hk⟩ := List.mem_filterMap.mp hx
    cases e with
    | access x' v =>
      simp only [Option.some.injEq] at hk
      exact ⟨v, hk ▸ he⟩
    | refBind _ _ _ => cases hk
  obtain ⟨e, he, hk⟩ := emitted_kind (m := ({ a with store := t } : Machine P)) (y := y)
    (List.mem_append_left _ (List.mem_map.mpr ⟨_, hv, rfl⟩) : EvKind.access (stamp.access x) ∈ stamp.kinds evs)
  exact ⟨e, he, objects_access_word hk hw⟩

/-- Removing the result in the caller is charged to its own consumption.
The read events precede that consumption and the scope end follows it. -/
theorem Rel.clearResult (h : Rel s a m) (g : GuardAttempt P) (reads : List Access) :
    Rel s a (({ m with store := m.store.setRoot g.result none } : Machine P).emit s
      (g.resultEvents reads)) := by
  have put : m.store.put ⟨g.result, []⟩ none = some (m.store.setRoot g.result none) := rfl
  refine h.stores _ _ _ (put_acts put) (put_bound put h.now.bound (.inl rfl)) ?_
  exact Edits.of_put put ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl, fun _ => rfl⟩

/-- Ordinary steps and publication obey the frame relation. For a retry
keep the full relation up to the cut where only the reservation remains
to be retired. The attempt is the one installed on the stepping strand. -/
inductive After (s : StrandId) (a : Machine P) : Machine P → Prop where
  | ordinary {n : Machine P} : Rel s a n → After s a n
  | retry {m : Machine P} {x st : Strand P} {g : GuardAttempt P} :
      Rel s a m → a.strand? s = some x → x.attempt = some g →
      st.id = s → st.frames = g.frames → st.attempt = none →
      st.mode = .atomic g.target g.header [] g.entry → st.holding = [] →
      g.canRetire m s = true → g.frames.map Frame.origin = x.frames.tail.map Frame.origin →
      After s a ((g.retire m).setStrand st)

/-- A retirement always puts its own strand back at the atomic header. -/
theorem After.of_running (h : After s a m) {t : Strand P} (look : m.strand? s = some t)
    (run : t.mode = .run) : Rel s a m := by
  cases h with
  | ordinary rel => exact rel
  | @retry u x st g _ _ _ id _ _ mode _ _ _ =>
    have mem : t ∈ ((g.retire u).setStrand st).strands := List.mem_of_find?_eq_some look
    have key : t.id = s := StepWalk.found_id look
    obtain ⟨w, _, eq⟩ := List.mem_map.mp mem
    change (if w.id == st.id then st else w) = t at eq
    split at eq
    · rw [← eq, mode] at run
      cases run
    · rename_i diff
      exact (diff (beq_iff_eq.mpr ((congrArg Strand.id eq).trans (key.trans id.symm)))).elim

/-- Retirement changes the counters but does not install storage.
Every new activation was fresh at the beginning of this step. -/
theorem After.numbered (h : After s a m) (act : ActId) (mem : act ∈ m.store.acts) :
    act ∈ a.store.acts ∨ ¬ Allocated a act := by
  cases h with
  | ordinary rel => exact rel.numbered act mem
  | retry rel _ _ _ _ _ _ _ _ _ => exact rel.numbered act mem

theorem Rel.allocated (h : Rel s a m) {act : ActId} (old : Allocated a act) :
    Allocated m act :=
  ⟨Nat.lt_of_lt_of_le old.1 (h.grow _).1, reservedGrow old.2 fun y => (h.grow y).2⟩

/-- If numbering is lost, identify the retry that released the number.
This includes the bases of retired child origins. -/
theorem After.allocation (h : After s a m) {act : ActId} (old : Allocated a act) :
    Allocated m act ∨ ∃ x g u, a.strand? s = some x ∧ x.attempt = some g ∧
      Rel s a u ∧ g.canRetire u s = true ∧ g.localAct act = true ∧ act ∉ m.store.acts := by
  cases h with
  | ordinary rel => exact .inl (rel.allocated old)
  | @retry u x st g rel found attempt _ _ _ _ _ ready _ =>
    cases hit : g.localAct act with
    | false => exact .inl (allocated_retire (rel.allocated old) hit)
    | true =>
      refine .inr ⟨x, g, u, found, attempt, rel, ready, hit, ?_⟩
      intro mem
      have bad : u.store.acts.any g.localAct = true := List.any_eq_true.mpr ⟨act, mem, hit⟩
      simp [GuardAttempt.canRetire, bad] at ready

theorem After.ownBase (h : After s a m) (old : Allocated a (s, 0)) :
    Allocated m (s, 0) := by
  rcases h.allocation old with kept | ⟨_, g, _, _, _, _, ready, hit, _⟩
  · exact kept
  · simp only [GuardAttempt.canRetire, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ready
    have pos : 0 < g.base.acts := ready.1.1.1.1.2
    have outside : g.child s = false := ready.1.1.1.2
    simp only [GuardAttempt.localAct, outside, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hit
    exact (Nat.not_le_of_lt pos hit.2).elim

theorem After.committed (h : After s a m) (es : List Effect) : After s a (commit m es) := by
  cases h with
  | ordinary rel => exact .ordinary (rel.congr rfl rfl rfl rfl rfl rfl rfl rfl)
  | @retry u x st g rel hs attempt hid frames clear mode free ready saved =>
    have kept : Rel s a (commit u es) := rel.congr rfl rfl rfl rfl rfl rfl rfl rfl
    exact .retry kept hs attempt hid frames clear mode free ready saved

theorem Rel.records (h : Rel s a m) : RecordChanges a m s :=
  ⟨h.strands, h.objects, h.counts, h.members⟩

theorem After.records (h : After s a m) : StepRecords a m s := by
  cases h with
  | ordinary rel => exact .inl rel.records
  | @retry u x st g rel hs attempt hid frames clear mode free ready _ =>
    exact .inr ⟨u, x, st, g, rel.records, hs, attempt, ready, hid, frames, clear, mode, free, rfl⟩

theorem After.now (h : After s a m) : Inv m := by
  cases h with
  | ordinary rel => exact rel.now
  | @retry u x st g rel found attempt hid frames clear mode free ready saved =>
    simp only [GuardAttempt.canRetire, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ready
    obtain ⟨⟨⟨⟨⟨_, positive⟩, issuer⟩, callers⟩, storage⟩, strands⟩ := ready
    have retired : Inv (g.retire u) := by
      apply rel.now.retire g positive
      · intro act mem
        cases hit : g.localAct act with
        | false => rfl
        | true => exact absurd (show u.store.acts.any g.localAct = true from List.any_eq_true.mpr ⟨act, mem, hit⟩) (by simp [storage])
      · intro y mem keep f hf
        cases hit : g.child f.origin with
        | false => rfl
        | true =>
          have bad : g.usesPrivate y = true := by
            simp only [GuardAttempt.usesPrivate, keep, Bool.false_eq_true, ↓reduceIte]
            exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨f, hf, hit⟩))
          exact absurd (show u.strands.any g.usesPrivate = true from List.any_eq_true.mpr ⟨y, mem, bad⟩) (by simp [strands])
    have present := List.mem_of_find?_eq_some found
    have grow : ∀ t, (a.counts t).started ≤ (u.counts t).started := fun t => (rel.grow t).2
    refine ⟨retired.record, retired.bound, retired.acts, ?_, ?_, retired.first⟩
    · intro y hy
      rcases setStrand_mem hy with rfl | mem
      · rw [hid]
        have old := rel.old.ids x present
        rw [StepWalk.found_id found] at old
        exact reserved_retire (reservedGrow old grow) issuer
      · exact retired.ids y mem
    · intro y hy f hf
      rcases setStrand_mem hy with rfl | mem
      · rw [frames] at hf
        have outside : g.child f.origin = false := by
          cases hit : g.child f.origin with
          | false => rfl
          | true => exact absurd (show g.frames.any (fun z => g.child z.origin) = true from List.any_eq_true.mpr ⟨f, hf, hit⟩) (by simp [callers])
        have old : f.origin ∈ x.frames.tail.map Frame.origin := saved ▸ List.mem_map_of_mem hf
        obtain ⟨f', mem, eq⟩ := List.mem_map.mp old
        have reserved := rel.old.frames x present f' (List.mem_of_mem_tail mem)
        rw [eq] at reserved
        exact reserved_retire (reservedGrow reserved grow) outside
      · exact retired.frames y mem f hf

/-- Retirement removes no edit from the history and makes no further
change to storage. This applies to the failed attempt's own accesses. -/
theorem After.store (h : After s a m) (q : Place) (changed : m.store.get? q ≠ a.store.get? q) :
    InFootprint a m q := by
  cases h with
  | ordinary rel => exact rel.store q changed
  | retry rel _ _ _ _ _ _ _ _ _ => exact rel.store q changed

theorem After.edits (h : After s a m) (r : Root)
    (live : ∀ act name, r = .binding act name → act ∈ a.store.acts ∧ act ∈ m.store.acts) :
    Edits (WrittenAt (stepEvents a m)) r a.store m.store := by
  cases h with
  | ordinary rel => exact rel.edits r live
  | retry rel _ _ _ _ _ _ _ _ _ => exact rel.edits r live

theorem After.trace (h : After s a m) : a.trace.toList <+: m.trace.toList := by
  cases h with
  | ordinary rel => exact rel.trace
  | retry rel _ _ _ _ _ _ _ _ _ => exact rel.trace

theorem After.objects (h : After s a m) (o : ObjId) (changed : m.obj? o ≠ a.obj? o) :
    ∃ e ∈ stepEvents a m, o ∈ e.objects := by
  cases h with
  | ordinary rel => exact rel.objects o changed
  | retry rel _ _ _ _ _ _ _ _ _ => exact rel.objects o changed

/-- Recover the full ordinary relation whenever the source has no
reservation. In particular, this covers every step of a call-free guard. -/
theorem After.ordinary_of_absent (h : After s a m)
    (absent : ∀ x, a.strand? s = some x → x.attempt = none) : Rel s a m := by
  cases h with
  | ordinary rel => exact rel
  | retry _ found someGuard _ _ _ _ _ _ _ =>
    rw [absent _ found] at someGuard
    contradiction

/-- A missing member still has its record at the cleanup cut. Its
first private edge witnesses why it is no longer available for lookup. -/
theorem After.removed (h : After s a m) {y : StrandId × MemberKey}
    (old : y ∈ a.members) (gone : y ∉ m.members) :
    ∃ x g, a.strand? s = some x ∧ x.attempt = some g ∧
      ∃ i, g.base.started ≤ i ∧ g.origin ++ [i] <+: y.1 := by
  cases h with
  | ordinary rel => exact False.elim (gone (rel.members y old))
  | @retry u x st g rel found attempt _ _ _ _ _ _ _ =>
    refine ⟨x, g, found, attempt, (StepWalk.child_iff g y.1).mp ?_⟩
    cases hit : g.child y.1 with
    | true => rfl
    | false =>
      apply False.elim
      apply gone
      change y ∈ u.members.filter (fun z => !g.child z.1)
      exact List.mem_filter.mpr ⟨rel.members y old, by simp [hit]⟩

theorem After.otherCounts (h : After s a m) {t : StrandId} (ne : t ≠ a.originOf s)
    (changed : m.counts t ≠ a.counts t) :
    ∃ x g, a.strand? s = some x ∧ x.attempt = some g ∧
      ((g.child t = true ∧ m.counts t = {}) ∨ (t = g.origin ∧ m.counts t = g.base)) := by
  cases h with
  | ordinary rel => exact False.elim (changed (rel.counts t ne))
  | @retry u x st g rel found attempt _ _ _ _ _ _ _ =>
    refine ⟨x, g, found, attempt, ?_⟩
    change (g.retire u).counts t ≠ _ at changed
    have eq : ((g.retire u).setStrand st).counts t = (g.retire u).counts t := rfl
    rw [eq, StepWalk.counts_retire]
    rw [StepWalk.counts_retire, rel.counts t ne] at changed
    split at changed
    · rename_i hit
      exact .inl ⟨hit, ite_eq_left hit⟩
    · rename_i miss
      rw [ite_eq_right miss]
      split at changed
      · rename_i same
        exact .inr ⟨same, ite_eq_left same⟩
      · exact False.elim (changed rfl)

theorem Rel.guardReturn (h : Rel s a m) {g : GuardAttempt P} {f : Frame P}
    {order : List StrandId} {eff es : List Effect} (hs : a.strand? s = some x)
    (hid : st.id = s) (attempt : x.attempt = some g) (stack : x.frames = f :: st.frames)
    (origins : st.frames.map Frame.origin = g.frames.map Frame.origin)
    (ok : finishGuard order eff m st g = .next n es) : After s a n := by
  subst s
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads test
    have cleared := h.clearResult g reads
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      exact .ordinary ((cleared.emit _ _).set hs rfl (.tail stack))
    · let u := ({ m with store := m.store.setRoot g.result none } : Machine P).emit st.id
        (g.resultEvents reads)
      by_cases ready : g.canRetire u st.id = true
      · rw [ite_eq_left ready] at ok
        cases ok
        exact .retry cleared hs attempt rfl rfl rfl rfl rfl ready (by rw [stack]; exact origins.symm)
      · rw [ite_eq_right ready] at ok
        cases ok

/-! ## The walk -/

theorem frameWalk {C : Type} [Code C P] (c : C) (env : Env) (s : StrandId) : StepWalk c env s (Rel (P := P) s) (After s) where
  pending := by
    intro a n x st p es h hs ok hid _ hfr _ _ _
    cases p with
    | release q w =>
      cases hr : Kernel.release w a st.id q with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact .ordinary ((h.release hr).set hs hid (.of_eq hfr))
    | endOfLife o r =>
      cases hr : endOfLife a st.id o r with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact .ordinary ((h.life hr).set hs hid (.of_eq hfr))
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        exact .ordinary (((h.emit _ _).drop act).set hs hid (.of_eq hfr))
  row := fun h ok _ => h.row ok
  set := fun h hs hid _ fr _ _ _ _ => .ordinary (h.set hs hid fr)
  emit := fun h _ _ => h.emit _ _
  ended := fun h => h.congr rfl rfl rfl rfl rfl rfl rfl rfl
  drop := fun h _ _ => h.drop _
  write := fun h ok _ => h.write ok
  counts := fun h ho ha hs _ => h.setCounts ho _ (Nat.le_of_eq ha.symm) (Nat.le_of_eq hs.symm)
  call := fun h ho hx => h.call ho hx _ _
  start := fun h ho hx _ => h.start ho hx _ _ _ _ _
  launch := fun h ho hx => Rel.launch ho hx _ _ _ _ _ _ _ h
  inOrder := fun h ho hx => Rel.inOrder ho hx _ _ _ _ h
  create := fun h ho ok _ _ _ => (h.create ho.symm ok).setCounts ho _ (by simp [StepWalk.create_counts ok])
    (by simp [StepWalk.create_counts ok])
  share := fun h ok _ _ => h.share ok
  close := fun h ok hs hid _ fr _ _ _ _ _ _ => .ordinary ((h.close ok).set hs hid fr)
  begin := fun h ok _ => h.begin ok
  complete := fun h ok hs hid _ fr _ _ _ _ => .ordinary ((Rel.complete h ok).set hs hid fr)
  reduce := fun h ok _ => Rel.reduceAll h ok
  results := fun h ok _ => Rel.results h ok
  guardReturn := fun h hs hid attempt _ stack _ _ _ _ _ _ origins _ ok =>
    h.guardReturn hs hid attempt stack origins ok
  commit := fun h => h.committed _
  finish := fun h => .ordinary h
  note := fun h => h.congr rfl rfl rfl rfl rfl rfl rfl rfl

theorem inv_start {C : Type} [Code C P] (c : C) : Inv (Machine.start c : Machine P) where
  record := rfl
  bound := by
    intro act name h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    rcases Machine.start_root?_some hw with held | ⟨_, _, _, e, _⟩
    · exact held.act_mem rfl
    · cases e
  acts := by
    intro act hact
    obtain ⟨root, lt⟩ := Machine.start_acts hact
    exact ⟨lt, by rw [root]; exact reservedNil _⟩
  ids := by
    intro y hy
    simp [Machine.start, Machine.startAt] at hy
    subst hy
    exact reservedNil _
  frames := by
    intro y hy g hg
    simp [Machine.start, Machine.startAt] at hy
    subst hy
    simp at hg
    subst hg
    exact reservedNil _
  first := by
    exact Machine.start_acts_pos c true

/-! ## The host's steps -/

/-- The events of `m` from `a` on, marked as the host's. -/
theorem stepEvents_mark {a m : Machine P} (pre : a.trace.toList <+: m.trace.toList) :
    stepEvents a (m.markHost a.trace.size) = (stepEvents a m).map fun e => { e with byHost := true } := by
  obtain ⟨es, eq⟩ := pre
  unfold stepEvents
  rw [Machine.markHost_append eq.symm, ← eq, ← Array.length_toList, List.drop_left, List.drop_left]

/-- Marking the events since `a` as the host's keeps their kinds. -/
theorem Rel.mark (h : Rel s a m) : Rel s a (m.markHost a.trace.size) := by
  have ev := stepEvents_mark h.trace
  obtain ⟨es, eq⟩ := h.trace
  refine ⟨h.old, h.retired, h.now.congr rfl rfl rfl rfl, ⟨_, (Machine.markHost_append eq.symm).symm⟩, ?_, ?_,
    fun y hy => h.counts y hy, fun y => h.grow y, fun y hy => h.members y hy, ?_, h.numbered, h.walks,
    fun r live => ?_⟩
  · intro t ht hne
    obtain ⟨none, e, he, hk⟩ := h.strands t ht hne
    exact ⟨none, { e with byHost := true }, by rw [ev]; exact List.mem_map_of_mem he, hk⟩
  · intro o hne
    obtain ⟨e, he, ho⟩ := h.objects o hne
    exact ⟨{ e with byHost := true }, by rw [ev]; exact List.mem_map_of_mem he, ho⟩
  · intro q hne
    rcases h.store q hne with ⟨e, he, x, hk, hw, ho⟩ | right
    · exact .inl ⟨{ e with byHost := true }, by rw [ev]; exact List.mem_map_of_mem he, x, hk, hw, ho⟩
    · exact .inr right
  · rw [ev]
    exact (h.edits r live).mono fun p w ⟨e, he, rest⟩ => ⟨{ e with byHost := true }, List.mem_map_of_mem he, rest⟩

/-- The host's termination appends its event and changes nothing else the
relation reads. -/
theorem Rel.hostEnded (h : Rel s a m) (v : Held) :
    Rel s a { m with ended := some [v], endedByHost := true,
                     trace := if m.record then m.trace.push
                       { strand := [], kind := .hostTermination v, origin := [], byHost := true } else m.trace } := by
  refine h.extend [{ strand := [], kind := .hostTermination v, origin := [], byHost := true }] ?_
    (h.now.congr rfl rfl rfl rfl)
    (fun _ _ hne => absurd rfl hne) (fun _ hne => absurd rfl hne) (fun _ _ => rfl)
    (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun _ hy => hy) (fun _ ha => ha)
    (fun _ ha hm => absurd ha hm) (fun _ hq => absurd rfl hq) (walks := fun _ hne => absurd rfl hne)
  show (if m.record then m.trace.push _ else m.trace).toList = _
  rw [ite_eq_left h.now.record, Array.toList_push]

theorem frameHost (s : StrandId) : HostWalk s (Rel (P := P) s) where
  mark := fun h => h.mark
  produced := fun {_ _ x md} _ h hs _ _ =>
    h.set (st := { x with mode := md }) hs (by have hid := StepWalk.found_id hs; exact hid) (.of_eq rfl)
  hostEnded := fun h => h.hostEnded _

/-- A step of any source from a machine that keeps the invariant changes only
what the relation allows. -/
theorem stepAt_rel {C : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (h : Inv m) (step : stepAt c env m src = some m') : After src.concerns m m' :=
  (frameWalk c env src.concerns).source (frameHost src.concerns) (Rel.refl h) step

theorem inv_reaches {C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    (path : Reaches c env m n) (h : Inv m) : Inv n := by
  induction path with
  | refl => exact h
  | step m m' m'' src first _ ih => exact ih (stepAt_rel h first).now

end FrameStep

open FrameStep in
/-- A changed record of another strand is either freshly installed or
retired. Only a completed member with no pending work can disappear. -/
theorem StepRecords.other {P : Type} {a m : Machine P} {s t : StrandId}
    (h : StepRecords a m s) (ne : t ≠ s) (changed : m.strand? t ≠ a.strand? t) :
    (a.strand? t = none ∧ ∃ e ∈ stepEvents a m, e.kind = .start t) ∨
    (m.strand? t = none ∧ ∃ y, a.strand? t = some y ∧
      y.member = true ∧ y.completed = true ∧ y.pending = []) := by
  rcases h with rel | ⟨u, x, st, g, rel, _, _, ready, hid, _, _, _, _, rfl⟩
  · exact .inl (rel.1 t ne changed)
  have other : t ≠ st.id := by rwa [hid]
  have lookup := (strand?_setStrand_other (g.retire u) other).trans (StepWalk.strand_retire g u t)
  cases child : g.child t with
  | false =>
    rw [lookup, child, ite_eq_right (by decide : ¬ false = true)] at changed
    exact .inl (rel.1 t ne changed)
  | true =>
    rw [child, ite_eq_left rfl] at lookup
    rw [lookup] at changed
    obtain ⟨y, old⟩ := Option.ne_none_iff_exists'.mp (Ne.symm changed)
    have kept : u.strand? t = some y := by
      by_cases same : u.strand? t = a.strand? t
      · exact same.trans old
      · exact absurd (rel.1 t ne same).1 (Ne.symm changed)
    have free : g.usesPrivate y = false := by
      cases hit : g.usesPrivate y with
      | false => rfl
      | true =>
        have bad : u.strands.any g.usesPrivate = true :=
          List.any_eq_true.mpr ⟨y, List.mem_of_find?_eq_some kept, hit⟩
        simp [GuardAttempt.canRetire, bad] at ready
    have finished : y.member = true ∧ y.completed = true ∧ y.pending = [] := by
      simpa [GuardAttempt.usesPrivate, StepWalk.found_id old, child, and_assoc] using free
    exact .inr ⟨lookup, y, old, finished⟩

theorem StepRecords.started {P : Type} {a m : Machine P} {s t : StrandId} {y : Strand P}
    (h : StepRecords a m s) (ne : t ≠ s) (changed : m.strand? t ≠ a.strand? t)
    (present : m.strand? t = some y) :
    a.strand? t = none ∧ ∃ e ∈ stepEvents a m, e.kind = .start t :=
  (h.other ne changed).resolve_right fun gone => by rw [gone.1] at present; cases present

theorem StepRecords.active {P : Type} {a m : Machine P} {s t : StrandId} {y : Strand P}
    (h : StepRecords a m s) (ne : t ≠ s) (found : a.strand? t = some y)
    (live : y.completed = false) : m.strand? t = a.strand? t := by
  refine Classical.byContradiction fun changed => ?_
  rcases h.other ne changed with ⟨missing, _⟩ | ⟨_, z, old, _, done_, _⟩
  · rw [found] at missing
    cases missing
  · obtain rfl := Option.some.inj (old.symm.trans found)
    rw [live] at done_
    cases done_

open FrameStep in
/-- Removing a key also removes its strand. The retrying caller is
outside the retired subtree, even when the key was an ordered member. -/
theorem StepRecords.retiredKey {P : Type} {a m : Machine P} {s t : StrandId} {k : MemberKey}
    (h : StepRecords a m s) (old : (t, k) ∈ a.members) (gone : (t, k) ∉ m.members) :
    t ≠ s ∧ m.strand? t = none := by
  rcases h with rel | ⟨u, x, st, g, rel, _, _, ready, hid, _, _, _, _, rfl⟩
  · exact (gone (rel.2.2.2 _ old)).elim
  have child : g.child t = true := by
    cases hit : g.child t with
    | true => rfl
    | false =>
      apply False.elim
      apply gone
      change (t, k) ∈ u.members.filter (fun e => !g.child e.1)
      exact List.mem_filter.mpr ⟨rel.2.2.2 _ old, by simp [hit]⟩
  have ne : t ≠ s := by
    intro eq
    subst t
    simp [GuardAttempt.canRetire, child] at ready
  have other : t ≠ st.id := by rwa [hid]
  refine ⟨ne, ?_⟩
  simp only [strand?_setStrand_other _ other, StepWalk.strand_retire, child, ite_true]

/-- No origin with an object record is private to a retiring attempt. -/
theorem GuardAttempt.outsideObject {P : Type} {u : Machine P} {s : StrandId} {o : ObjId}
    {g : GuardAttempt P} (ready : g.canRetire u s = true) (present : u.obj? o ≠ none) :
    g.child o.1 = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  unfold Machine.obj? at present
  cases found : u.objects.find? (·.1 == o) with
  | none => simp [found] at present
  | some pair =>
    have eq : pair.1 = o := by simpa using List.find?_some found
    have bad : u.objects.any (fun e => g.privateObject e.1) = true := by
      refine List.any_eq_true.mpr ⟨pair, List.mem_of_find?_eq_some found, ?_⟩
      simp [eq, GuardAttempt.privateObject, hit]
    simp [GuardAttempt.canRetire, bad] at ready

theorem FrameStep.After.objectReserved {P : Type} {a m : Machine P} {s : StrandId}
    {o : ObjId} (h : FrameStep.After s a m) (old : Lineage.Reserved a o.1)
    (present : m.obj? o ≠ none) : Lineage.Reserved m o.1 := by
  cases h with
  | ordinary rel => exact FrameStep.reservedGrow old fun y => (rel.grow y).2
  | @retry u x st g rel _ _ _ _ _ _ _ ready _ =>
    have outside := GuardAttempt.outsideObject (o := o) ready present
    exact FrameStep.reserved_retire (m := u) (g := g)
      (FrameStep.reservedGrow old fun y => (rel.grow y).2) outside

/-- An object record, even for an ended object, prevents retirement of
any member above its origin. This also covers ordered members. -/
theorem StepRecords.objectKey {P : Type} {a m : Machine P} {s t : StrandId} {k : MemberKey}
    {o : ObjId} (h : StepRecords a m s) (old : (t, k) ∈ a.members)
    (below : t <+: o.1) (present : m.obj? o ≠ none) : (t, k) ∈ m.members := by
  rcases h with rel | ⟨u, _, st, g, rel, _, _, ready, _, _, _, _, _, rfl⟩
  · exact rel.2.2.2 _ old
  change (t, k) ∈ u.members.filter (fun e => !g.child e.1)
  refine List.mem_filter.mpr ⟨rel.2.2.2 _ old, ?_⟩
  change (!g.child t) = true
  cases hit : g.child t with
  | false => rfl
  | true =>
    have outside := GuardAttempt.outsideObject (o := o) ready present
    exact absurd (StepWalk.child_below hit below) (by simp [outside])

/-- An ordered member can be represented by a frame on its starter
rather than by a separate strand. A surviving frame excludes retirement
of its origin and every ancestor of that origin. -/
theorem StepRecords.frameKey {P : Type} {a m : Machine P} {s t : StrandId} {k : MemberKey}
    {z : Strand P} {f : Frame P} (h : StepRecords a m s) (old : (t, k) ∈ a.members)
    (present : z ∈ m.strands) (frame : f ∈ z.frames) (pre : t <+: f.origin) :
    (t, k) ∈ m.members := by
  rcases h with rel | ⟨u, x, st, g, rel, _, _, ready, _, saved, _, _, _, rfl⟩
  · exact rel.2.2.2 _ old
  change (t, k) ∈ u.members.filter (fun e => !g.child e.1)
  refine List.mem_filter.mpr ⟨rel.2.2.2 _ old, ?_⟩
  change (!g.child t) = true
  cases hit : g.child t with
  | false => rfl
  | true =>
    have inside := StepWalk.child_below hit pre
    simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp present
    split at eq
    · subst z
      rw [saved] at frame
      have bad : g.frames.any (fun q => g.child q.origin) = true :=
        List.any_eq_true.mpr ⟨f, frame, inside⟩
      rw [ready.1.1.2] at bad
      contradiction
    · subst z
      obtain ⟨mem, out⟩ := List.mem_filter.mp hw
      have outside : g.child w.id = false := by simpa using out
      have bad : u.strands.any g.usesPrivate = true := by
        refine List.any_eq_true.mpr ⟨w, mem, ?_⟩
        simp only [GuardAttempt.usesPrivate, outside, Bool.false_eq_true, ↓reduceIte]
        exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨f, frame, inside⟩))
      rw [ready.2] at bad
      contradiction

/-- The issuer cannot be one of the members retired by its own step. -/
theorem StepRecords.ownKey {P : Type} {a m : Machine P} {s : StrandId} {k : MemberKey}
    (h : StepRecords a m s) (old : (s, k) ∈ a.members) : (s, k) ∈ m.members :=
  Classical.byContradiction fun gone => (h.retiredKey old gone).1 rfl

/-- A running member keeps its launch record across every source,
including a retry by another strand. -/
theorem StepRecords.activeKey {P : Type} {a m : Machine P} {s t : StrandId}
    {k : MemberKey} {y : Strand P} (h : StepRecords a m s) (old : (t, k) ∈ a.members)
    (found : a.strand? t = some y) (live : y.completed = false) : (t, k) ∈ m.members := by
  refine Classical.byContradiction fun gone => ?_
  obtain ⟨ne, absent⟩ := h.retiredKey old gone
  rw [h.active ne found live, found] at absent
  cases absent

open FrameStep in
/-- A step changes only its own records and those it starts or names. -/
theorem frameRecords : FrameRecords := by
  intro C P _ c env m m' s reach step
  have h := stepAt_rel (inv_reaches reach (inv_start c)) step
  exact h.records

open FrameStep in
/-- A step changes what a place holds only under its footprint. -/
theorem frameWrites : FrameWrites := by
  intro C P _ c env m m' s q reach step hq
  exact (stepAt_rel (inv_reaches reach (inv_start c)) step).store q hq

/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m m' : Machine P}

omit [Code C P] in
/-- A turn changes the record of its strand alone. -/
theorem SeqRun.Turned.rel {s : StrandId} {x : Strand P} {f : Frame P} {rest : List (Frame P)} {pt : P}
    {origin : StrandId} (turn : R.Turned m s x f rest pt origin) (inv : FrameStep.Inv m) :
    FrameStep.Rel s m (m.setStrand (SeqRun.shiftedTo x f rest pt origin)) := by
  refine (FrameStep.Rel.refl inv).record turn.found
    (show x.id = s from StepWalk.found_id (m := m) turn.found) fun g hg => ?_
  rcases List.mem_cons.mp hg with rfl | hg
  · exact turn.used
  · exact inv.frames x (List.mem_of_find?_eq_some turn.found) g (by rw [turn.frames]; exact List.mem_cons_of_mem _ hg)

/-- A step of a run changes only what the relation allows. -/
theorem SeqRun.Steps.rel {src : StepSource} (inv : FrameStep.Inv m) (step : R.Steps m src m') :
    FrameStep.After src.concerns m m' :=
  StepWalk.goes (FrameStep.frameWalk R.code R.env src.concerns) (FrameStep.frameHost src.concerns)
    (FrameStep.Rel.refl inv) rfl rfl step (fun _ act k => k.drop act)
    fun _ _ _ _ _ turn => .ordinary (turn.rel inv)

theorem SeqRun.At.inv (h : R.At m) : FrameStep.Inv m :=
  h.invariant FrameStep.Inv (FrameStep.inv_start R.code) fun _ _ _ here inv goes => ((here.steps goes).rel inv).now

/-- What a step of a source leaves of the strands, objects, counts and members
that are not its own (`FrameRecords`). -/
theorem SeqRun.At.records {src : StepSource} (h : R.At m) (step : stepAt R.code R.env m src = some m') :
    StepRecords m m' src.concerns :=
  (FrameStep.stepAt_rel h.inv step).records

end

end Kernel

namespace Kernel

namespace ReplayTurn

variable {P : Type} {m : Machine P}

theorem none_of_absent (inv : FrameStep.Inv m) {act : ActId} (absent : act ∉ m.store.acts)
    (name : String) : m.store.root? (.binding act name) = none := by
  cases h : m.store.root? (.binding act name) with
  | none => rfl
  | some _ => exact absurd (inv.bound act name (by rw [h]; rfl)) absent

end ReplayTurn

end Kernel
