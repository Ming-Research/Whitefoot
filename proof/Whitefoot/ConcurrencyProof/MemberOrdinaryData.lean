module

public import Whitefoot.ConcurrencyProof.MemberOrdinaryMachine
public import Whitefoot.OwnProofs.Handles
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.StampedRow

/-! # Ordinary accesses within a step

A step can emit several groups of events before it replaces its strand.
Keep the original strand, its rights and the original object table fixed
throughout. A queued release either retains the permission of its scope
exit or follows the last handle end of the object it consumes.
-/

@[expose] public section


namespace Kernel.Ordinary

section
variable {P : Type}

theorem Local.under {m : Machine P} {y : StrandId} {p q : Place}
    (h : Local m y p) (cov : p.covers q = true) : Local m y q :=
  fun a n root => h a n ((ov_covers_iff.mp cov).1.symm.trans root)

theorem Local.part {m : Machine P} {y : StrandId} {c : CellPlaces} {q : Place} {sub : Path}
    (h : Local m y c.toPlace) (part : c.Part q sub) : Local m y q :=
  fun a n root => h a n (part.root.symm.trans root)

theorem Local.change {m : Machine P} {y z : StrandId} {p : Place}
    (h : Local m y p) (same : Same m z y) : Local m z p :=
  fun a n root => same.trans (h a n root)

def Copies (m : Machine P) (y : StrandId) (r : StrandReach) : Prop :=
  ∀ e ∈ r.redirect, Local m y e.2 ∧ e.2.outsideCopies = false

theorem Copies.redirect {m : Machine P} {y : StrandId} {r : StrandReach}
    (copies : Copies m y r) {p : Place} (h : Local m y p) : Local m y (p.redirectBy r.redirect) := by
  unfold Place.redirectBy
  split
  · rename_i c copy found
    exact fun act name eq => (copies (c, copy) (List.mem_of_find?_eq_some found)).1 act name eq
  · exact h

/-- Only a binding can hold a reference. The binding and each place
the reference selects belong to the same context. -/
def ValueAt (m : Machine P) (r : Root) (h : Held) : Prop :=
  ∀ p ∈ h.places, ∃ act name, r = .binding act name ∧ Local m act.1 p

def Refs (m : Machine P) (s : Store) : Prop :=
  ∀ r h, (r, h) ∈ s.roots → ValueAt m r h

section
variable {m u : Machine P} {s t : Store} {r : Root} {w : Option Held} {y : StrandId}

theorem ValueAt.owned (m : Machine P) (r : Root) (v : Owned) : ValueAt m r (.owned v) := by
  simp [ValueAt, Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem ValueAt.value {h : Held} (hv : h.targets = none) : ValueAt m r h := by
  cases h with
  | owned v => exact .owned _ _ v
  | ref | range => cases hv

theorem Refs.get (refs : Refs m s) {h : Held} (look : s.root? r = some h) : ValueAt m r h := by
  unfold Store.root? at look
  obtain ⟨⟨r', v⟩, found, rfl⟩ := Option.map_eq_some_iff.mp look
  have eq : r' = r := by simpa using List.find?_some found
  subst r'
  exact refs _ _ (List.mem_of_find?_eq_some found)

theorem Refs.selected {act : ActId} {reach : StrandReach} {p : Place}
    (refs : Refs m s) (same : Same m y act.1) (copies : Copies m y reach)
    (loc : LocalTo [s] act reach.redirect p) : Local m y p := by
  intro a n eq
  rcases loc a n eq with rfl | ⟨e, he, cover⟩ | ⟨t, ht, name, h, look, q, hq, cover⟩
  · exact same
  · exact (copies e he).1.under cover a n eq
  · cases List.mem_singleton.mp ht
    obtain ⟨a', n', root, sel⟩ := refs.get look q hq
    cases root
    exact (sel.change same).under cover a n eq

/-- A passed value names its places directly or through the binding that
holds the whole forwarded reference. Either source is local before the
row, so every place the value selects is local too. -/
theorem Refs.passed {act : ActId} {reach : StrandReach} {reads : List Access} {v : Held}
    (refs : Refs m s) (same : Same m y act.1) (copies : Copies m y reach)
    (loc : ∀ q ∈ Held.sources s reads v, LocalTo [s] act reach.redirect q) :
    ∀ p ∈ v.places, Local m y p := by
  unfold Held.sources at loc
  split at loc
  · exact fun p hp => refs.selected same copies (loc p hp)
  · rename_i a found
    have fw := List.find?_some found
    unfold forwardsRead at fw
    simp only [Bool.and_eq_true] at fw
    have look : s.root? a.place.root = some v := by simpa using fw.2
    have binding := refs.selected same copies (loc a.place List.mem_cons_self)
    intro p hp
    obtain ⟨act', name, root, sel⟩ := refs.get look p hp
    exact sel.change (binding act' name root)

theorem Refs.set (refs : Refs m s) (val : ∀ h, w = some h → ValueAt m r h) :
    Refs m (s.setRoot r w) := by
  intro q v hv
  cases w with
  | none => exact refs q v (List.mem_filter.mp hv).1
  | some h =>
    rcases List.mem_cons.mp hv with e | he
    · cases e
      exact val _ rfl
    · exact refs q v (List.mem_filter.mp he).1

theorem Refs.drop (refs : Refs m s) (a : ActId) : Refs m (s.dropActivation a) :=
  fun _ _ h => refs _ _ (List.mem_filter.mp h).1

theorem Refs.put (refs : Refs m s) {p : Place} (put : s.put p w = some t)
    (val : p.path = [] → ∀ h, w = some h → ValueAt m p.root h) :
    Refs m t ∧ t.acts = s.acts := by
  simp only [Store.put] at put
  split at put
  · rename_i empty
    cases put
    exact ⟨refs.set (val empty), by cases w <;> rfl⟩
  · split at put
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact ⟨refs.set (by rintro _ h; cases h; exact .owned _ _ _), rfl⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact ⟨refs.set (by rintro _ h; cases h; exact .owned _ _ _), rfl⟩
    · cases put

theorem Refs.bind (refs : Refs m s) (act : ActId) (args : List (String × Held))
    (loc : ∀ a ∈ args, ∀ p ∈ a.2.places, Local m act.1 p) :
    Refs m (bindArgs s act args) ∧ (bindArgs s act args).acts = act :: s.acts := by
  suffices ∀ u : Store, Refs m u →
      let result := args.foldl (fun z nv => z.setRoot (.binding act nv.1) (some nv.2)) u
      Refs m result ∧ result.acts = u.acts from this (s.beginActivation act) refs
  induction args with
  | nil => exact fun _ h => ⟨h, rfl⟩
  | cons nv rest ih =>
    intro u hu
    apply ih (fun a ha => loc a (List.mem_cons_of_mem _ ha))
      (u.setRoot (.binding act nv.1) (some nv.2))
    apply hu.set
    rintro h eq p hp
    cases eq
    exact ⟨act, nv.1, rfl, loc nv List.mem_cons_self p hp⟩

/-- A zero count cannot become positive again. Creation has a fresh
identity. A close and the release it queues can therefore only clean up
a state that no active statement holds. -/
def Zero (u : Machine P) (o : ObjId) : Prop :=
  ∃ ob, u.obj? o = some ob ∧ ob.handles = 0

structure Writable (m u : Machine P) (st : Strand P) (p : Place) : Prop where
  loc : Local m st.id p
  mutableRoot : ∀ n, p.root ≠ .constant n
  held : ∀ o, p.root = .state o → o ∈ st.reach.holding ∨ Zero u o

theorem Writable.admitted {st : Strand P} {a : Access}
    (loc : Local m st.id a.place) (write : a.writes = true)
    (ok : a.admitted st.writes = true) : Writable m u st a.place := by
  refine ⟨loc, ?_, ?_⟩
  · intro n root
    simp [Access.admitted, root] at ok
    simp [Access.writes, ok] at write
  · intro o root
    simp [Access.admitted, root, Strand.writes, StrandReach.writeHolding] at ok
    exact .inl (List.mem_of_mem_take ok.2)

/-- A place a statement of the strand may write: where it is an object's
state, the strand holds that object. -/
def Granted (m u : Machine P) (st : Strand P) (p : Place) : Prop :=
  Writable m u st p ∧ ∀ o, p.root = .state o → o ∈ st.reach.holding

theorem Granted.admitted {st : Strand P} {a : Access}
    (loc : Local m st.id a.place) (write : a.writes = true)
    (ok : a.admitted st.writes = true) : Granted m u st a.place := by
  refine ⟨.admitted loc write ok, fun o root => ?_⟩
  simp [Access.admitted, root, Strand.writes, StrandReach.writeHolding] at ok
  exact List.mem_of_mem_take ok.2

theorem Writable.object {st : Strand P} {o : ObjId} (zero : Zero u o) (k : ObjKind) :
    Writable m u st ⟨k.root o, []⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro a n eq
    cases k <;> cases eq
  · intro n eq
    cases k <;> cases eq
  · intro q eq
    cases k <;> cases eq
    exact .inr zero

end

/-- The predicate on accesses is fixed at the start of the step. This
also covers two emissions separated by changes of store or object count. -/
def Checks (W : Access → Prop) : EvKind → Prop
  | .access a => W a
  | _ => True

/-- The events between two traces are strand `s`'s, at origin `o`. -/
def Emits (s o : StrandId) (W : Access → Prop) (l r : Array Event) : Prop :=
  ∃ more, r.toList = l.toList ++ more ∧
    ∀ e ∈ more, e.strand = s ∧ e.origin = o ∧ Checks W e.kind

namespace Emits

variable {s o : StrandId} {W : Access → Prop} {l r t : Array Event}

theorem refl : Emits s o W l l := ⟨[], (List.append_nil _).symm, by simp⟩

theorem trans (h : Emits s o W l r) (g : Emits s o W r t) : Emits s o W l t := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := g
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc],
    fun e he => (List.mem_append.mp he).elim (ea e) (eb e)⟩

theorem emit (m : Machine P) (s : StrandId) (ks : List EvKind)
    (ok : ∀ k ∈ ks, Checks W k) : Emits s (m.originOf s) W m.trace (m.emit s ks).trace := by
  unfold Machine.emit
  split
  · refine ⟨ks.map (fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)),
      by simp, ?_⟩
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact ⟨rfl, rfl, ok k hk⟩
  · exact .refl

theorem events {u v : Machine P} (log : Emits s o W u.trace v.trace)
    {e : Event} (he : e ∈ stepEvents u v) : e.strand = s ∧ e.origin = o ∧ Checks W e.kind := by
  obtain ⟨more, eq, ok⟩ := log
  apply ok
  unfold stepEvents at he
  rw [eq, show u.trace.size = u.trace.toList.length by simp, List.drop_append_length] at he
  exact he

theorem keeps (log : Emits s o W l r) : ∀ e ∈ l.toList, e ∈ r.toList := by
  obtain ⟨more, eq, _⟩ := log
  rw [eq]
  exact fun _ h => List.mem_append_left _ h

/-- Marking the host's events changes neither their strands, their origins
nor their kinds. -/
theorem mark {u v : Machine P} (log : Emits s o W u.trace v.trace) :
    Emits s o W u.trace (v.markHost u.trace.size).trace := by
  obtain ⟨more, eq, ok⟩ := log
  refine ⟨more.map fun e => { e with byHost := true }, Machine.markHost_append eq, ?_⟩
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact ok x hx

end Emits

section
variable {m u : Machine P} {st : Strand P} {f : Frame P}

/-- In a row the complete event list tells us the original selection
even for a reference that the row overwrites later. -/
structure RowLocal (m : Machine P) (st : Strand P) (f : Frame P) (es : List RowEvent)
    (ctl : Control P) : Prop where
  frame : Same m st.id f.act.1
  valid : ∃ s, Refs m s ∧ ∀ e ∈ es, e.validOrigin s f.act = true
  places : ∀ p ∈ RowEvent.places es, Local m st.id p
  control : ∀ p ∈ ctl.places, Local m st.id p
  passing : ∀ v ∈ ctl.passes, ∀ p ∈ v.places, Local m st.id p

theorem RowLocal.ofSources {env : Env} {es : List RowEvent} {ctl : Control P}
    (src : RowSources env u st f es ctl) (refs : Refs m u.store)
    (frame : Same m st.id f.act.1) (copies : Copies m st.id st.reach) :
    RowLocal m st f es ctl := by
  obtain ⟨_, valid, _, _, loc⟩ := src
  refine ⟨frame, ⟨u.store, refs, List.all_eq_true.mp valid⟩, ?_, ?_, ?_⟩
  · exact fun p hp => refs.selected frame copies (loc p
      (List.mem_append_left _ (List.mem_append_left _ hp)))
  · exact fun p hp => refs.selected frame copies (loc p
      (List.mem_append_left _ (List.mem_append_right _ hp)))
  · exact fun v hv => refs.passed frame copies (fun q hq => loc q
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, hq⟩)))

variable {es : List RowEvent} {ctl : Control P}

theorem RowLocal.reference (loc : RowLocal m st f es ctl) {p : Place} {v : Held} {a : Access}
    (mem : ∀ e ∈ RowEvent.ofWrite a p v, e ∈ es) (empty : p.path = []) :
    ValueAt m p.root v := by
  cases hv : v.targets with
  | none => exact .value hv
  | some ts =>
    have h : RowEvent.refBind p.root ts v.support ∈ es := mem _ (by
      simp [RowEvent.ofWrite, empty, hv])
    obtain ⟨s, refs, valid⟩ := loc.valid
    have origin := valid _ h
    obtain ⟨b, name, root⟩ : ∃ b name, p.root = .binding b name := by
      cases eq : p.root <;> first | exact ⟨_, _, rfl⟩ | simp [RowEvent.validOrigin, eq] at origin
    rw [root] at origin
    intro q hq
    refine ⟨b, name, root, ?_⟩
    rcases RowEvent.validOrigin_bind origin with own | all
    · rw [own]
      refine Local.change (loc.places q ?_) loc.frame.symm
      exact List.mem_flatMap.mpr ⟨_, h, by simpa [Held.places, hv] using hq⟩
    · exact refs.selected (reach := { st.reach with redirect := [] }) .refl (fun _ he => nomatch he)
        (all q (by simpa [Held.places, hv] using hq))

theorem RowLocal.run (loc : RowLocal m st f es ctl) {s t : Store} {row : Row P}
    (refs : Refs m s) (run : execRow st.reach row s [] = .ok t es ctl) :
    Refs m t ∧ t.acts = s.acts ∧
      ∀ k ∈ es.map RowEvent.toEvKind, Checks (fun a =>
        Local m st.id a.place ∧ (a.writes = true → Granted m u st a.place)) k := by
  have data : Refs m t ∧ t.acts = s.acts ∧
      ∀ a ∈ RowEvent.accesses es, a.writes = true → a.admitted st.writes = true := by
    refine execRow_induction _ _ _ _ _ _ run (fun t events => Refs m t ∧ t.acts = s.acts ∧
      ∀ a ∈ RowEvent.accesses events, a.writes = true → a.admitted st.writes = true)
      ⟨refs, rfl, by simp [RowEvent.accesses]⟩ ?_
    rintro row' store acc a added next out _ move rest ⟨prior, acts, permissions⟩
    obtain ⟨more, all⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
    have mem : ∀ e ∈ added, e ∈ es := by
      rw [all]
      exact fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
    have result : Refs m out ∧ out.acts = store.acts := by
      cases move with
      | read => exact ⟨prior, rfl⟩
      | consume _ _ _ put => exact prior.put put (by simp)
      | write _ _ put =>
        apply prior.put put
        intro empty h eq
        cases eq
        exact loc.reference mem empty
      | @claim _ _ _ _ _ _ value _ ha _ _ _ put =>
        cases value with
        | none => cases put; exact ⟨prior, rfl⟩
        | some v =>
          obtain ⟨_, _, valid⟩ := loc.valid
          have valid := valid _ (mem _ List.mem_cons_self)
          have claim : a.claim = true := by rw [ha]
          apply prior.put put
          intro _ h eq
          cases eq
          cases aroot : a.place.root <;> cases v <;>
            first | exact .owned _ _ _ | simp [RowEvent.validOrigin, aroot, claim] at valid
    refine ⟨result.1, result.2.trans acts, ?_⟩
    have add : RowEvent.accesses (acc ++ added) = RowEvent.accesses acc ++ [a] := by
      rw [← move.one_access]
      simp [RowEvent.accesses]
    rw [add]
    intro d hd write
    rcases List.mem_append.mp hd with old | last
    · exact permissions d old write
    cases List.mem_singleton.mp last
    cases move with
    | read ha => rw [ha] at write; cases write
    | consume _ hd _ _ | write _ hd _ | claim _ hd _ _ _ => exact (Bool.and_eq_true_iff.mp hd).2
  refine ⟨data.1, data.2.1, ?_⟩
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  cases e with
  | refBind => trivial
  | access a val =>
    have h : a ∈ RowEvent.accesses es := List.mem_filterMap.mpr ⟨_, he, rfl⟩
    have selected := loc.places a.place (List.mem_flatMap.mpr ⟨_, he, List.mem_cons_self⟩)
    exact ⟨selected, fun write => Granted.admitted selected write (data.2.2 a h write)⟩

end

end

variable {P : Type} {m u v t : Machine P} {st : Strand P} {o : ObjId}
  {new : Option ObjId}

/-- The step strand `s` owes next consumes place `p`: it releases `p`, or it
ends the life of the object whose root `p` is. -/
def Cleans (u : Machine P) (s : StrandId) (p : Place) : Prop :=
  ∃ t head rest, u.strand? s = some t ∧ t.pending = head :: rest ∧
    ((∃ w, head = .release p w) ∨ ∃ (ob : Obj) (o : ObjId) (r : Option Place),
      u.obj? o = some ob ∧ head = .endOfLife o r ∧ p = ⟨ob.kind.root o, []⟩)

/-- Only the step a strand owes consumes the state of an object the strand
does not hold; the other case is the root of an object the step creates. -/
def Issued (m u : Machine P) (st : Strand P) (p : Place) : Prop :=
  (Writable m u st p ∧ ((∀ o, p.root = .state o → o ∈ st.reach.holding) ∨ Cleans u st.id p)) ∨
    ∃ k : ObjKind, ∃ o, p.root = k.root o ∧ u.obj? o = none

/-- A place the strand may write, now or once the work it owes drains, or the
root of an object no step has created. -/
def Issuable (m u : Machine P) (st : Strand P) (p : Place) : Prop :=
  Writable m u st p ∨ ∃ k : ObjKind, ∃ o, p.root = k.root o ∧ u.obj? o = none

theorem Issued.issuable {p : Place} (h : Issued m u st p) : Issuable m u st p :=
  Or.imp_left And.left h

/-- An access a step makes: a place on the strand's side of each context
boundary, which the strand may write where the access writes. -/
def Allowed (m u : Machine P) (st : Strand P) (a : Access) : Prop :=
  Local m st.id a.place ∧ (a.writes = true → Issued m u st a.place)

/-- A release or an end of life keeps the right it was queued with. The
activation a tail transfer replaced, or a returning context's last one,
has the strand's running origin until the pending work drains. -/
def Owed (m u : Machine P) (st : Strand P) : Pending → Prop
  | .release p _ => Writable m u st p
  | .endOfLife o r => Zero u o ∧ ∀ p, r = some p → Granted m u st p
  | .drop act => act.1 = st.origin

/-- What the data operations establish before control replaces the strand.
Only creation can extend the domain of the object table. -/
structure Built (m u : Machine P) (st : Strand P) (v : Machine P)
    (new : Option ObjId := none) : Prop where
  strands : v.strands = u.strands
  members : v.members = u.members
  origins : v.origins = u.origins
  refs : Refs m v.store
  acts : v.store.acts = u.store.acts
  log : Emits st.id (u.originOf st.id) (Allowed m u st) u.trace v.trace
  absent : ∀ o, new ≠ some o → u.obj? o = none → v.obj? o = none
  zero : ∀ o, Zero u o → Zero v o

namespace Built

theorem initial (h : Refs m u.store) : Built m u st u :=
  ⟨rfl, rfl, rfl, h, rfl, .refl, fun _ _ x => x, fun _ x => x⟩

theorem store (h : Built m u st v new) {s : Store} (refs : Refs m s)
    (acts : s.acts = v.store.acts) : Built m u st { v with store := s } new :=
  ⟨h.strands, h.members, h.origins, refs, acts.trans h.acts, h.log, h.absent, h.zero⟩

theorem origin (h : Built m u st v new) : v.originOf st.id = u.originOf st.id := by
  simp only [Machine.originOf, Machine.strand?, h.strands]

theorem emit (h : Built m u st v new) (ks : List EvKind)
    (ok : ∀ k ∈ ks, Checks (Allowed m u st) k) : Built m u st (v.emit st.id ks) new := by
  have tail := Emits.emit v st.id ks ok
  rw [h.origin] at tail
  have log := h.log.trans tail
  unfold Machine.emit at log ⊢
  by_cases recd : v.record = true <;> simp only [recd, ↓reduceIte] at log ⊢ <;>
    exact ⟨h.strands, h.members, h.origins, h.refs, h.acts, log, h.absent, h.zero⟩

theorem set (h : Built m u st v new) {ob : Obj} (look : v.obj? o = some ob) (ob' : Obj)
    (zero : ob.handles = 0 → ob'.handles = 0) :
    Built m u st (v.setObj o ob') new := by
  have key (q : ObjId) : (v.setObj o ob').obj? q =
      (v.obj? q).map (fun x => if q = o then ob' else x) :=
    ReleaseTrace.lookup_set _ _ _ _
  refine ⟨h.strands, h.members, h.origins, h.refs, h.acts, h.log, ?_, ?_⟩
  · intro q ne miss
    rw [key, h.absent q ne miss]
    rfl
  · intro q z
    obtain ⟨b, found, empty⟩ := h.zero q z
    unfold Zero
    rw [key, found]
    refine ⟨_, rfl, ?_⟩
    by_cases eq : q = o
    · subst q
      cases Option.some.inj (found.symm.trans look)
      simpa using zero empty
    · simpa [eq] using empty

theorem claims (h : Built m u st v) (as : List Access) : Built m u st (v.noteClaims as) := by
  induction as generalizing v with
  | nil => exact h
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> (try split) <;> try exact h
    rename_i ob found
    exact h.set found _ (fun z => z)

theorem row {f : Frame P} {s : Store} {es : List RowEvent} {ctl : Control P} {r : Row P}
    (refs : Refs m u.store) (loc : RowLocal m st f es ctl)
    (exec : execRow st.reach r u.store [] = .ok s es ctl) :
    Built m u st (u.afterRow st.id s es) := by
  obtain ⟨after, same, checks⟩ := loc.run (u := u) refs exec
  apply claims
  apply ((initial (st := st) refs).store after same).emit
  intro k hk
  have checked := checks k hk
  cases k <;> try trivial
  exact ⟨checked.1, fun write => .inl ⟨(checked.2 write).1, .inl (checked.2 write).2⟩⟩

/-- Attribution keeps the kind and the place of every access, and a
boundary record is no access. -/
theorem stampedRow {f : Frame P} {s : Store} {es : List RowEvent} {ctl : Control P} {r : Row P}
    (w : WindowStamp) (refs : Refs m u.store) (loc : RowLocal m st f es ctl)
    (exec : execRow st.reach r u.store [] = .ok s es ctl) :
    Built m u st (u.afterStampedRow st.id s es w) := by
  obtain ⟨after, same, checks⟩ := loc.run (u := u) refs exec
  rw [Machine.afterStampedRow_eq]
  apply claims
  apply ((initial (st := st) refs).store after same).emit
  intro k hk
  cases k <;> try trivial
  rename_i a
  obtain ⟨raw, mem, rfl⟩ := w.mem.mp hk
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp mem
  cases e <;> cases eq
  have checked := checks (.access raw) (List.mem_map.mpr ⟨_, he, rfl⟩)
  exact ⟨checked.1, fun write => .inl ⟨(checked.2 write).1, .inl (checked.2 write).2⟩⟩

theorem write (h : Built m u st v new) {p : Place} {val : Held}
    (loc : Local m st.id p) (owned : val.targets = none)
    (run : lifecycleWrite v st.id st.writes p val = .ok t) : Built m u st t new := by
  simp only [lifecycleWrite] at run
  split at run
  · rename_i store defined put
    cases run
    obtain ⟨refs, acts⟩ := h.refs.put put (by
      intro _ w eq
      cases eq
      exact .value owned)
    apply (h.store refs acts).emit
    intro k mem
    have keys : ∀ a, EvKind.ofWrite a p val = [.access a] := by
      intro a
      cases hp : p.path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, owned, hp, RowEvent.toEvKind]
    rw [keys, List.mem_singleton] at mem
    subst k
    have granted : Granted m u st p := Granted.admitted (a := { kind := .write, place := p })
      loc rfl (Bool.and_eq_true_iff.mp defined).2
    exact ⟨loc, fun _ => .inl ⟨granted.1, .inl granted.2⟩⟩
  · cases run

theorem share (h : Built m u st v) {p : Place}
    (loc : Local m st.id p) (run : Kernel.share v st.id st.writes o p = .ok t) :
    Built m u st t := by
  unfold Kernel.share at run
  split at run
  · rename_i ob found
    split at run
    · rename_i positive
      have ne : ob.handles ≠ 0 := by simpa using positive
      have next := h.set found { ob with handles := ob.handles + 1 }
        (fun empty => (ne empty).elim)
      exact (next.emit [.share o] (by simp [Checks])).write loc rfl run
    · cases run
  · cases run

theorem beginStatement (h : Built m u st v)
    (run : Kernel.beginStatement v st.id o = .ok t) : Built m u st t := by
  unfold Kernel.beginStatement at run
  split at run
  · rename_i ob found
    split at run
    · rename_i positive
      cases run
      have ne : ob.handles ≠ 0 := by simpa using positive
      have next := h.set found { ob with handles := ob.handles + 1 }
        (fun empty => (ne empty).elim)
      exact next.emit _ (by simp [Checks])
    · cases run
  · cases run

theorem beginStatements (h : Built m u st v) {os : List ObjId}
    (run : Kernel.beginStatements v st.id os = .ok t) : Built m u st t :=
  beginStatements_keeps (R := Built m u st) (fun _ kept one => kept.beginStatement one) h run

theorem create (h : Built m u st v) {k : ObjKind} {w : Owned → List ObjId}
    {val : Owned} {p : Place} (fresh : u.obj? o = none)
    (loc : Local m st.id p) (run : Kernel.create v st.id st.writes o k w val p = .ok t) :
    Built m u st t (some o) := by
  let next := { v with
    store := v.store.setRoot (k.root o) (some (.owned val))
    objects := v.objects ++ [(o, ({ kind := k, handles := 1 } : Obj))]
    walks := v.walks ++ [(o, w)] }
  have old (q : ObjId) (ne : some o ≠ some q) : next.obj? q = v.obj? q := by
    have neq : o ≠ q := fun e => ne (congrArg some e)
    simp [next, Machine.obj?, List.find?_append, neq]
  have extra : Built m u st next (some o) := by
    refine ⟨h.strands, h.members, h.origins, h.refs.set ?_, h.acts, h.log, ?_, ?_⟩
    · rintro _ eq
      cases eq
      exact .owned _ _ _
    · intro q ne miss
      rw [old q ne]
      exact h.absent q (by simp) miss
    · intro q z
      have ne : some o ≠ some q := by
        intro eq
        cases eq
        obtain ⟨_, found, _⟩ := z
        simp [fresh] at found
      unfold Zero
      rw [old q ne]
      exact h.zero q z
  have logged := extra.emit [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        · trivial
        · exact ⟨fun _ _ root => (by cases k <;> cases root), fun _ => .inr ⟨k, o, rfl, fresh⟩⟩)
  exact logged.write (val := .owned (.handle o)) loc rfl run

end Built

theorem Writable.move {p : Place} {st' : Strand P} (h : Writable m u st p)
    (zero : ∀ o, Zero u o → Zero v o) (id : st'.id = st.id) (reach : st'.reach = st.reach) :
    Writable m v st' p := by
  refine ⟨by rw [id]; exact h.loc, h.mutableRoot, ?_⟩
  intro o root
  rw [reach]
  exact (h.held o root).imp_right (zero o)

theorem Granted.move {p : Place} {st' : Strand P} (h : Granted m u st p)
    (zero : ∀ o, Zero u o → Zero v o) (id : st'.id = st.id) (reach : st'.reach = st.reach) :
    Granted m v st' p :=
  ⟨h.1.move zero id reach, by rw [reach]; exact h.2⟩

theorem Owed.move {p : Pending} {st' : Strand P} (h : Owed m u st p)
    (zero : ∀ o, Zero u o → Zero v o) (id : st'.id = st.id) (reach : st'.reach = st.reach)
    (origin : st'.origin = st.origin) : Owed m v st' p := by
  cases p with
  | release => exact Writable.move h zero id reach
  | endOfLife o r =>
    change Zero u o ∧ _ at h
    exact ⟨zero o h.1, fun _ eq => (h.2 _ eq).move zero id reach⟩
  | drop act =>
    change act.1 = st.origin at h
    exact h.trans origin.symm

namespace Built

variable {ps : List Pending}

private theorem zero_set {ob b : Obj} (look : v.obj? o = some ob) (empty : b.handles = 0)
    (s : StrandId) (ks : List EvKind) : Zero ((v.setObj o b).emit s ks) o := by
  have found : (v.setObj o b).obj? o = some b := by
    have lookup : (v.setObj o b).obj? o = (v.obj? o).map (fun x => if o = o then b else x) :=
      ReleaseTrace.lookup_set _ _ _ _
    simp [lookup, look]
  unfold Machine.emit
  split <;> exact ⟨b, found, empty⟩

theorem endHandle (h : Built m u st v) {r : Option Place}
    (recv : ∀ p, r = some p → Granted m u st p)
    (run : Kernel.endHandle v st.id o r = .ok (t, ps)) :
    Built m u st t ∧ ∀ x ∈ ps, Owed m t st x := by
  simp only [Kernel.endHandle] at run
  split at run
  · cases run
  rename_i ob found
  split at run
  · cases run
  let b := { ob with handles := ob.handles - 1, ended := ob.ended + 1 }
  have next := (h.set found b (by simp [b]; omega)).emit [.handleEnd o]
    (by simp [Checks])
  split at run
  · rename_i empty
    cases run
    refine ⟨next, ?_⟩
    intro x hx
    cases List.mem_singleton.mp hx
    refine ⟨zero_set (b := b) found (beq_iff_eq.mp empty) _ _, ?_⟩
    intro p eq
    split at eq
    · exact (recv p eq).move next.zero rfl rfl
    · cases eq
  · cases run
    exact ⟨next, by simp⟩

/-- The list of handle ends can be produced by either kind of release.
A zero count reached in its prefix is preserved by the rest. -/
private theorem finishEnds {os : List ObjId} (announce : Bool) (h : Built m u st v)
    (run : (if announce then Kernel.completeStatement v st.id os else
      Kernel.endHandles v st.id os) = .ok (t, ps)) :
    Built m u st t ∧ (∀ o, Zero v o → Zero t o) ∧ ∀ x ∈ ps, Owed m t st x := by
  induction os generalizing v t ps with
  | nil =>
    cases announce <;> simp only [↓reduceIte, Bool.false_eq_true, Kernel.completeStatement,
      Kernel.endHandles, Except.ok.injEq, Prod.mk.injEq] at run <;>
      obtain ⟨rfl, rfl⟩ := run <;> exact ⟨h, fun _ z => z, by simp⟩
  | cons o os ih =>
    let a := if announce then v.emit st.id [.atomicEnd o] else v
    have head : Built m u st a := by
      unfold a
      split
      · exact h.emit _ (by simp [Checks])
      · exact h
    have first : Built m v st a := by
      unfold a
      split
      · exact (initial h.refs).emit _ (by simp [Checks])
      · exact initial h.refs
    have step : (match Kernel.endHandle a st.id o none with
      | .error e => Except.error e
      | .ok (b, p) =>
        match (if announce then Kernel.completeStatement b st.id os else Kernel.endHandles b st.id os) with
        | .error e => Except.error e
        | .ok (c, q) => Except.ok (c, p ++ q)) = .ok (t, ps) := by
      cases announce <;> exact run
    split at step
    · cases step
    rename_i b p ended
    obtain ⟨middle, prefixOwed⟩ := head.endHandle (by simp) ended
    have zero := (first.endHandle (by simp) ended).1.zero
    split at step
    · cases step
    rename_i last q rest
    cases step
    obtain ⟨final, stays, suffixOwed⟩ := ih middle rest
    refine ⟨final, fun o z => stays o (zero o z), ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with left | right
    · exact (prefixOwed x left).move stays rfl rfl rfl
    · exact suffixOwed x right

theorem complete (h : Built m u st v) {os : List ObjId}
    (run : Kernel.completeStatement v st.id os = .ok (t, ps)) :
    Built m u st t ∧ ∀ x ∈ ps, Owed m t st x := by
  have done := h.finishEnds (os := os) true run
  exact ⟨done.1, done.2.2⟩

theorem close (h : Built m u st v) {p d : Place} (handle : Local m st.id p)
    (dest : Local m st.id d) (run : Kernel.close v st.id st.writes p d = .ok (t, ps)) :
    Built m u st t ∧ ∀ x ∈ ps, Owed m t st x := by
  simp only [Kernel.close] at run
  split at run
  · rename_i o s defined admitted _ put
    obtain ⟨refs, acts⟩ := h.refs.put put (by simp)
    have consume : Granted m u st p := Granted.admitted (a := { kind := .consume, place := p })
      handle rfl (Bool.and_eq_true_iff.mp defined).2
    have target : Granted m u st d := Granted.admitted (a := { kind := .write, place := d })
      dest rfl admitted
    have next := (h.store refs acts).emit [.access { kind := .consume, place := p }, .close o]
      (by
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact ⟨handle, fun _ => .inl ⟨consume.1, .inl consume.2⟩⟩
        · trivial)
    exact next.endHandle (by rintro _ eq; cases eq; exact target) run
  all_goals cases run

theorem release (h : Built m u st v) {p : Place} {w : Owned → List ObjId}
    (cleans : Cleans u st.id p) (permit : Writable m u st p)
    (run : Kernel.release w v st.id p = .ok (t, ps)) :
    Built m u st t ∧ ∀ x ∈ ps, Owed m t st x := by
  unfold Kernel.release at run
  split at run
  · rename_i value s _ put
    obtain ⟨refs, acts⟩ := h.refs.put put (by simp)
    have next := (h.store refs acts).emit [.access { kind := .consume, place := p }]
      (by simp [Checks, Allowed, Issued, permit, permit.loc, cleans])
    cases value with
    | ref | range =>
      cases run
      exact ⟨next, by simp⟩
    | owned val =>
      have logged : Built m u st (if val.allocations == 0 then
          ({ v with store := s } : Machine P).emit st.id [.access { kind := .consume, place := p }]
        else (({ v with store := s } : Machine P).emit st.id [.access { kind := .consume, place := p }]).emit
          st.id [.free val.allocations]) := by
        split
        · exact next
        · exact next.emit _ (by simp [Checks])
      have done := logged.finishEnds (os := w val) false run
      exact ⟨done.1, done.2.2⟩
  · cases run

theorem endOfLife (h : Built m u st v) {r : Option Place}
    (cleans : ∀ ob, v.obj? o = some ob → Cleans u st.id ⟨ob.kind.root o, []⟩) (z : Zero u o)
    (recv : ∀ p, r = some p → Granted m u st p)
    (run : Kernel.endOfLife v st.id o r = .ok (t, ps)) :
    Built m u st t ∧ ∀ x ∈ ps, Owed m t st x := by
  simp only [Kernel.endOfLife] at run
  split at run
  · cases run
  rename_i ob found
  split at run
  · cases run
  have next := (h.set found { ob with live := false } (fun x => x)).emit [.endOfLife o r.isSome] (by simp [Checks])
  cases r with
  | none =>
    dsimp only at run
    split at run
    · cases run
      refine ⟨next, ?_⟩
      intro x hx
      cases List.mem_singleton.mp hx
      exact Writable.object (next.zero o z) _
    · cases run
  | some d =>
    dsimp only at run
    split at run
    · cases run
    split at run
    · cases run
    rename_i value get
    split at run
    · cases run
    rename_i s put
    cases run
    have rootValue := next.refs.get (r := ob.kind.root o) (h := value) get
    have owned : value.targets = none := by
      cases value with
      | owned => rfl
      | ref p | range p _ =>
        obtain ⟨a, n, eq, _⟩ := rootValue p (by
          simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base])
        cases hk : ob.kind <;> rw [hk] at eq <;> cases eq
    have cut := next.refs.set (r := ob.kind.root o) (w := none) (by simp)
    obtain ⟨refs, acts⟩ := cut.put put (by
      intro _ _ eq
      cases eq
      exact .value ((Held.received_targets _).trans owned))
    have target := recv d rfl
    have root : Writable m u st ⟨ob.kind.root o, []⟩ := .object z _
    refine ⟨(next.store refs acts).emit _ ?_, by simp⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨root.loc, fun _ => .inl ⟨root, .inr (cleans ob found)⟩⟩
    · exact ⟨target.1.loc, fun _ => .inl ⟨target.1, .inl target.2⟩⟩

private theorem copyReads (acts : List ActId) (x : CellPart) (same : ∀ a ∈ acts, Same m st.id a.1) :
    ∀ k ∈ acts.map (fun a => EvKind.access { kind := .read, place := x.copy a }),
      Checks (Allowed m u st) k := by
  intro k hk
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
  refine ⟨?_, by simp [Access.writes]⟩
  intro act name eq
  change Root.binding a (copyName x.index) = .binding act name at eq
  cases eq
  exact same _ ha

theorem reduce (h : Built m u st v) {acts : List ActId} {cl : CellPart}
    (loc : Local m st.id (st.reached cl.cell)) (same : ∀ a ∈ acts, Same m st.id a.1)
    (run : reduceCell v st.id st.reach acts cl = .ok t) : Built m u st t := by
  have read := copyReads (u := u) acts cl same
  simp only [reduceCell] at run
  split at run
  · split at run
    · split at run
      · cases run
      · have ok := h.emit (.access { kind := .read, place := st.reached cl.cell } ::
            acts.map (fun a => EvKind.access { kind := .read, place := cl.copy a }))
            (by
              intro k hk
              rcases List.mem_cons.mp hk with rfl | mem
              · exact ⟨loc, by simp [Access.writes]⟩
              · exact read _ mem)
        exact ok.write loc rfl run
    · cases run
  · have ok := h.emit _ read
    split at run
    · exact ok.write loc rfl run
    · cases run
      exact ok

theorem reductions (h : Built m u st v) {acts : List ActId} {i : Nat} {cls : List Cell}
    (loc : ∀ cl ∈ cls, ∀ (x : CellPart) (j : Nat), x.Of j cl → Local m st.id (st.reached x.cell))
    (same : cls ≠ [] → ∀ a ∈ acts, Same m st.id a.1)
    (run : reduceCells v st.id st.reach acts i cls = .ok t) : Built m u st t := by
  by_cases none_ : cls = []
  · subst none_
    rw [reduceCells_nil] at run
    cases run
    exact h
  · have here := same none_
    refine reduceCells_keeps (R := Built m u st) run (fun ks reads => h.emit ks fun k mem => ?_) (fun a b x at_ g first => ?_)
    · obtain ⟨act, ha, j, rfl⟩ := reads k mem
      refine ⟨fun act' name eq => ?_, by simp [Access.writes]⟩
      change Root.binding act (copyName j) = .binding act' name at eq
      cases eq
      exact here _ ha
    · obtain ⟨j, c, at_, of_⟩ := at_
      exact g.reduce (loc c (List.mem_of_getElem? at_) x _ of_) here first

theorem results (h : Built m u st v) {ids : List StrandId}
    (loc : ∀ i ∈ ids, ∀ x, u.strand? i = some x → ∀ p val,
      x.resultTo = some p → x.result = some val →
      Local m st.id (st.reached p) ∧ val.targets = none)
    (run : joinResults v st.id st.reach ids = .ok t) : Built m u st t := by
  induction ids generalizing v with
  | nil => cases run; exact h
  | cons i ids ih =>
    have tail := fun j (mem : j ∈ ids) => loc j (List.mem_cons_of_mem _ mem)
    cases found : v.strand? i with
    | none => exact ih h tail (by simpa only [joinResults, found] using run)
    | some x =>
      have lookup : u.strand? i = some x := by
        simpa only [Machine.strand?, h.strands] using found
      cases dest : x.resultTo with
      | none =>
        cases result : x.result <;> simp only [joinResults, found, dest, result] at run <;>
          exact ih h tail run
      | some d =>
        cases result : x.result with
        | none => simp [joinResults, found, dest, result] at run
        | some val =>
          simp only [joinResults, found, dest, result] at run
          obtain ⟨localDest, owned⟩ := loc i List.mem_cons_self x lookup d val dest result
          split at run
          · rename_i v' step
            exact ih (h.write localDest owned step) tail run
          · cases run

/-- Ordered result delivery and the host's writes through arguments put
values at places the strand selected. -/
theorem pairs (h : Built m u st v new) {ws : List (Place × Held)}
    (ok : ∀ w ∈ ws, Local m st.id w.1 ∧ w.2.targets = none)
    (run : Kernel.writePairs v st.id st.writes ws = .ok t) : Built m u st t new := by
  induction ws generalizing v with
  | nil =>
    change (Except.ok v : Except String (Machine P)) = .ok t at run
    cases run
    exact h
  | cons w rest ih =>
    obtain ⟨p, val⟩ := w
    rw [Kernel.writePairs] at run
    split at run
    · rename_i mid write
      have here := ok (p, val) List.mem_cons_self
      exact ih (h.write here.1 here.2 write) (fun x hx => ok x (List.mem_cons_of_mem _ hx)) run
    · cases run

theorem mark (h : Built m u st v new) : Built m u st (v.markHost u.trace.size) new :=
  ⟨h.strands, h.members, h.origins, h.refs, h.acts, h.log.mark, h.absent, h.zero⟩

end Built

/-- A guard test contributes only reads, even if it used state that
ordinary row steps could write. -/
theorem testReads {holding : List ObjId} {test : Test} {s : Store}
    {b : Bool} {reads : List Access} (run : evalTest holding test s [] = .ok (b, reads)) :
    ∀ a ∈ reads, a.writes = false := by
  suffices walk : ∀ t acc, evalTest holding t s acc = .ok (b, reads) →
      (∀ a ∈ acc, a.writes = false) → ∀ a ∈ reads, a.writes = false from
    walk _ _ run (by simp)
  intro t
  induction t with
  | outside => intro _ bad; cases bad
  | result =>
    intro acc ok prior
    cases ok
    exact prior
  | read p k ih =>
    intro acc ok prior
    simp only [evalTest] at ok
    split at ok
    · cases ok
    · refine ih _ _ ok ?_
      intro a ha
      rcases List.mem_append.mp ha with old | last
      · exact prior a old
      · cases List.mem_singleton.mp last
        rfl
    · cases ok

end Kernel.Ordinary
